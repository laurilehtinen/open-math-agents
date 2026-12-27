import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Selection.RestrictedCoordinateMarks ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateData.countable_band_support
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) :
    {s | C.upper s - C.lower s ≠ 0}.Countable :=
  CircleDomainRigidity.countable_band_support C.width_summable
 public def MaskedCoordinateData.restrictMarks
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) (A : Set S) (hsing : C.singular ∈ A)
    (hsupport : ∀ s, C.upper s - C.lower s ≠ 0 → s ∈ A) :
    MaskedCoordinateData G U π (fun s : A => σ s.val) where
  graph := C.graph
  graph_closed := C.graph_closed
  mask := C.mask
  mask_closed := C.mask_closed
  mask_frontier := C.mask_frontier
  singular := ⟨C.singular, hsing⟩
  Index := C.Index
  patch := C.patch
  patch_open := C.patch_open
  cover := C.cover
  branch := C.branch
  bound := C.bound
  branch_bounded := C.branch_bounded
  physical := C.physical
  measurable := C.measurable
  gradient_measurable := C.gradient_measurable
  smooth := C.smooth
  energy := C.energy
  physical_graph := C.physical_graph
  branch_smooth := C.branch_smooth
  branch_projection := C.branch_projection
  lower := fun s => C.lower s.val
  upper := fun s => C.upper s.val
  width_nonneg := fun s => C.width_nonneg s
  width_summable := C.width_summable.subtype (· ∈ A)
  marked_fiber := fun s => C.marked_fiber s
  marked_branch := fun s => C.marked_branch s
  free_fiber := by
    intro x hx hxrange
    by_cases hxo : x ∈ range σ
    · obtain ⟨s, rfl⟩ := hxo
      have hsA : s ∉ A := by
        intro hs
        exact hxrange ⟨⟨s, hs⟩, rfl⟩
      have hz : C.upper s - C.lower s = 0 := by
        by_contra h
        exact hsA (hsupport s h)
      have hband := C.marked_fiber s
      rw [sub_eq_zero.mp hz, Icc_self, image_singleton] at hband
      intro a ha b hb
      exact (mem_singleton_iff.mp (hband ha)).trans (mem_singleton_iff.mp (hband hb)).symm
    · exact C.free_fiber x hx hxo
 theorem MaskedCoordinateData.restrictMarks_sourceStokesBudget_le
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) (A : Set S) (hsing : C.singular ∈ A)
    (hsupport : ∀ s, C.upper s - C.lower s ≠ 0 → s ∈ A)
    {R : ℝ} (hR : 0 ≤ R) :
    (C.restrictMarks A hsing hsupport).sourceStokesBudget R ≤ C.sourceStokesBudget R := by
  let D := C.restrictMarks A hsing hsupport
  let e : {t : A // t ≠ D.singular} → {s : S // s ≠ C.singular} :=
    fun t => ⟨t.val.val, fun h => t.property (Subtype.ext h)⟩
  have he : Injective e := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : {s : S // s ≠ C.singular} => s.val) h
  have hs : (∑' t : {t : A // t ≠ D.singular}, (D.upper t - D.lower t) ^ 2) ≤
      ∑' s : {s : S // s ≠ C.singular}, (C.upper s - C.lower s) ^ 2 := by
    exact (D.width_summable.subtype (· ≠ D.singular)).tsum_le_tsum_of_inj e he
      (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
      (C.width_summable.subtype (· ≠ C.singular))
  unfold sourceStokesBudget
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
  positivity
 theorem exists_common_countable_coordinate_marks
    {I S : Type*} [Countable I] {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : I → MaskedCoordinateData G U π σ) (B : Set S) (hB : B.Countable) :
    ∃ A : Set S, A.Countable ∧ B ⊆ A ∧
      (∀ i, (C i).singular ∈ A) ∧
      ∀ i s, (C i).upper s - (C i).lower s ≠ 0 → s ∈ A := by
  let A := B ∪ range (fun i => (C i).singular) ∪ ⋃ i, {s | (C i).upper s - (C i).lower s ≠ 0}
  refine ⟨A, (hB.union (countable_range _)).union
    (countable_iUnion fun i => (C i).countable_band_support), ?_, ?_, ?_⟩
  · intro s hs
    exact Or.inl (Or.inl hs)
  · intro i
    exact Or.inl (Or.inr (mem_range_self i))
  · intro i s hs
    exact Or.inr (mem_iUnion.mpr ⟨i, hs⟩)
 public def RealCoordinateSubfamily.restrictMarks
    {L J S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : L → MaskedCoordinateData G U π σ} {ι : J → L}
    (R : RealCoordinateSubfamily C ι) (A : Set S)
    (hsing : ∀ l, (C l).singular ∈ A)
    (hsupport : ∀ l s, (C l).upper s - (C l).lower s ≠ 0 → s ∈ A) :
    RealCoordinateSubfamily (fun l => (C l).restrictMarks A (hsing l) (hsupport l)) ι where
  physical := R.physical
  quotient := R.quotient
  bound := R.bound
  bounded := R.bounded
  full_mask := R.full_mask
  smooth := R.smooth
  energy := R.energy
  pullback := R.pullback
  projection := R.projection
  width := fun j s => R.width j s.val
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedLevelData ===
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
variable {G U B : Set Sphere} {π : Sphere → Sphere}
  (C : MaskedCoordinateData G U π (fun x : B => x.val))
public def dustWeight (x : Sphere) : ℝ≥0∞ := by
  classical
  exact if hx : x ∈ B then ENNReal.ofReal (C.upper ⟨x, hx⟩ - C.lower ⟨x, hx⟩) else 0
theorem dustWeight_square_sum : (∑' x, C.dustWeight x ^ 2) < ∞ := by
  classical
  have he : (∑' x, C.dustWeight x ^ 2) =
      ∑' s : B, ENNReal.ofReal ((C.upper s - C.lower s) ^ 2) := by
    have hsupp : support (fun x => C.dustWeight x ^ 2) ⊆ B := by
      intro x hx
      by_contra hn
      exact hx (by simp only [dustWeight, dif_neg hn, zero_pow (by decide : 2 ≠ 0)])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    apply tsum_congr
    intro s
    simp only [dustWeight, dif_pos s.property,
      ENNReal.ofReal_pow (C.width_nonneg s)]
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) C.width_summable]
  exact ENNReal.ofReal_lt_top
theorem incidence_le_dustWeight
    (hBU : Bᶜ ⊆ U)
    (hU : ∀ x ∈ U, {t : UnitAddCircle | (x, t) ∈ C.graph}.Subsingleton)
    (x : Sphere) : volume {t : UnitAddCircle | (x, t) ∈ C.graph} ≤ C.dustWeight x := by
  classical
  by_cases hx : x ∈ B
  · rw [dustWeight, dif_pos hx]
    exact (measure_mono (C.marked_fiber ⟨x, hx⟩)).trans
      ((volume_addCircle_image_Icc_le _ _).trans
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  · let : NullSingletonClass (volume : Measure UnitAddCircle) :=
      ⟨unitAddCircle_volume_singleton⟩
    rw [dustWeight, dif_neg hx, (hU x (hBU hx)).measure_zero volume]
theorem unique_of_dustWeight_eq_zero {x : Sphere} (hx : x ∈ B)
    (hw : C.dustWeight x = 0) : {t : UnitAddCircle | (x, t) ∈ C.graph}.Subsingleton := by
  have hle : C.upper ⟨x, hx⟩ - C.lower ⟨x, hx⟩ ≤ 0 := by
    apply ENNReal.ofReal_eq_zero.mp
    simpa only [dustWeight, dif_pos hx] using hw
  have he : C.lower ⟨x, hx⟩ = C.upper ⟨x, hx⟩ :=
    (sub_eq_zero.mp (le_antisymm hle (C.width_nonneg ⟨x, hx⟩))).symm
  have hb := C.marked_fiber ⟨x, hx⟩
  rw [he, Icc_self, image_singleton] at hb
  intro a ha b hb'
  exact (mem_singleton_iff.mp (hb ha)).trans (mem_singleton_iff.mp (hb hb')).symm
end FiniteTransfer.MaskedCoordinateData
variable [MeasurableSpace C(PathTime, Sphere)]
public def maskedLevelData (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (C : ℕ → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val)) : PathCodeData Sphere Sphere :=
  { d with
    levels := fun i => Prod.swap ⁻¹' (C i).graph
    levelWeights := fun i => (C i).dustWeight }
namespace maskedLevelData
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  (C : ℕ → MaskedCoordinateData d.physicalDomain d.quotientDomain π
    (fun x : d.dust => x.val))
theorem weight_finite (i : ℕ) : (∑' x, (maskedLevelData d π C).levelWeights i x ^ 2) < ∞ :=
  (C i).dustWeight_square_sum
theorem point_bound (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hU : ∀ i x, x ∈ d.quotientDomain →
      {t : UnitAddCircle | (x, t) ∈ (C i).graph}.Subsingleton) (i : ℕ) (x : Sphere) :
    volume {t | (t, x) ∈ (maskedLevelData d π C).levels i} ≤
      (maskedLevelData d π C).levelWeights i x :=
  (C i).incidence_le_dustWeight hBU (hU i) x
theorem unique_free_trace (flags : Set Sphere)
    (hflags : ∀ i, support ((maskedLevelData d π C).levelWeights i) ⊆ flags)
    (x : Sphere) (hx : x ∈ d.dust \ flags) (i : ℕ) (a b : UnitAddCircle)
    (ha : (a, x) ∈ (maskedLevelData d π C).levels i)
    (hb : (b, x) ∈ (maskedLevelData d π C).levels i) : a = b := by
  have hw : (C i).dustWeight x = 0 := by
    by_contra h
    exact hx.2 (hflags i h)
  exact (C i).unique_of_dustWeight_eq_zero hx.1 hw ha hb
theorem level_relation (i : ℕ) :
    levelRelation (maskedLevelData d π C).levels i = (C i).graph := by
  ext p
  rfl
theorem exists_countable_flags (B₀ : Set Sphere) (hB₀ : B₀.Countable)
    (hB₀B : B₀ ⊆ d.dust) :
    ∃ flags : Set Sphere, flags.Countable ∧ B₀ ⊆ flags ∧ flags ⊆ d.dust ∧
      (∀ i, ((C i).singular : Sphere) ∈ flags) ∧
      ∀ i, support ((maskedLevelData d π C).levelWeights i) ⊆ flags := by
  obtain ⟨A, hA, hBA, hs, hw⟩ := exists_common_countable_coordinate_marks C
    (Subtype.val ⁻¹' B₀) (hB₀.preimage Subtype.val_injective)
  refine ⟨Subtype.val '' A, hA.image _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hB₀B hx⟩, hBA hx, rfl⟩
  · rintro x ⟨s, _, rfl⟩
    exact s.property
  · intro i
    exact ⟨(C i).singular, hs i, rfl⟩
  · intro i x hx
    change (C i).dustWeight x ≠ 0 at hx
    by_cases hxB : x ∈ d.dust
    · refine ⟨⟨x, hxB⟩, hw i ⟨x, hxB⟩ ?_, rfl⟩
      intro he
      exact hx (by simp only [MaskedCoordinateData.dustWeight, dif_pos hxB, he,
        ENNReal.ofReal_zero])
    · exact (hx (by simp only [MaskedCoordinateData.dustWeight, dif_neg hxB])).elim
end maskedLevelData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ExactBandMeasure ===
section
open Set Function MeasureTheory Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem addCircle_image_Icc_eq_closedBall (a b : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Icc a b =
      closedBall (((a + b) / 2 : ℝ) : UnitAddCircle) ((b - a) / 2) := by
  apply Subset.antisymm (addCircle_image_Icc_subset_closedBall a b)
  intro θ hθ
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hy : y ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹'
      closedBall (((a + b) / 2 : ℝ) : UnitAddCircle) ((b - a) / 2) := hθ
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at hy
  obtain ⟨z, hz⟩ := mem_iUnion.mp hy
  rw [mem_closedBall, Real.dist_eq] at hz
  simp only [zsmul_eq_mul, mul_one] at hz
  refine ⟨y - (z : ℝ), ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := abs_le.mp hz
    constructor <;> linarith
  · apply unitAddCircle_eq_iff_exists_int.mpr
    refine ⟨-z, ?_⟩
    push_cast
    ring
 theorem volume_addCircle_image_Icc (a b : ℝ) :
    volume (((↑) : ℝ → UnitAddCircle) '' Icc a b) =
      ENNReal.ofReal (min 1 (b - a)) := by
  rw [addCircle_image_Icc_eq_closedBall, AddCircle.volume_closedBall]
  congr 2
  ring
 theorem band_width_le_of_fiber_subset
    {U : Set Sphere} {f : Sphere → ℝ} {M : ℝ}
    (hf : ∀ y ∈ U, |f y| ≤ M) {x : Sphere} (hx : x ∈ closure U)
    (hwidth : limsup f (𝓝[U] x) - liminf f (𝓝[U] x) ≤ 1)
    {lo hi : ℝ}
    (hsub : {θ : UnitAddCircle | (x, θ) ∈ circleBandGraph U f} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc lo hi) :
    ENNReal.ofReal (limsup f (𝓝[U] x) - liminf f (𝓝[U] x)) ≤
      ENNReal.ofReal (hi - lo) := by
  have hvol := measure_mono (μ := (volume : Measure UnitAddCircle)) hsub
  rw [circleBandGraph_fiber_eq_image_realFiber,
    intervalFiberHull_clusterGraph_eq_boundary_band hf hx,
    volume_addCircle_image_Icc, min_eq_right hwidth] at hvol
  exact hvol.trans ((volume_addCircle_image_Icc_le lo hi).trans
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawPhysicalOccupation ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem meanPhysicalOccupation_codePathLaw (d : PathCodeData Sphere Sphere)
    (hU : IsOpen d.quotientDomain) (P : ProbabilityMeasure (BasePathCode d)) :
    meanPhysicalOccupation d.domainEquiv d.basePoint (codePathLaw d P) =
      meanCodeOccupation d P := by
  apply Measure.ext
  intro S hS
  have hm : Measurable (fun γ => physicalOccupationCode d.domainEquiv d.basePoint γ S) :=
    (Measure.measurable_coe hS).comp (measurable_physicalOccupationCode d.domainEquiv hU d.basePoint)
  rw [meanPhysicalOccupation_apply _ hU _ _ hS, meanCodeOccupation_apply d hU P hS,
    codePathLaw, ProbabilityMeasure.toMeasure_map, lintegral_map hm (measurable_codePath d)]
  apply lintegral_congr
  intro Γ
  exact congrArg (fun ν : Measure Sphere => ν S)
    (physicalOccupationCode_eq d.domainEquiv d.basePoint (baseCodePhysicalPath d Γ))
theorem codePathLaw_collar_endpoints (d : PathCodeData Sphere Sphere)
    (hU : IsOpen d.quotientDomain) (P : ProbabilityMeasure (BasePathCode d))
    (V : Set Sphere) (hV : IsOpen V) (hanchor : Disjoint d.anchor V) (hb : d.target ∈ V) :
    ∀ᵐ γ : C(PathTime, Sphere) ∂(codePathLaw d P : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V ∧ γ ⊤ = d.target ∧ physicalDomainLength d.domainEquiv d.basePoint γ < ∞ := by
  change ∀ᵐ γ ∂(P : Measure (BasePathCode d)).map (codePath d), _
  apply (ae_map_iff (measurable_codePath d).aemeasurable ?_).mpr
  · exact Eventually.of_forall fun Γ =>
      ⟨fun hv => disjoint_left.mp hanchor Γ.property.2.1.1 hv,
       by change Γ.val.1 ⊤ ∈ V; rw [Γ.property.2.1.2.1]; exact hb,
       Γ.property.2.1.2.1, Γ.property.1.1⟩
  · exact (((continuous_eval_const ⊥).measurable hV.measurableSet).compl).inter
      (((continuous_eval_const ⊤).measurable hV.measurableSet).inter
        ((measurableSet_eq_fun (continuous_eval_const ⊤).measurable measurable_const).inter
          (measurableSet_finitePhysicalDomainLength d.domainEquiv hU d.basePoint)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalOccupationCost ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem lintegral_physicalOccupationCode (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ γ, ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ ∂(μ : Measure _)) =
      ∫⁻ y, g y ∂meanPhysicalOccupation e y₀ μ := by
  exact (Measure.lintegral_bind (measurable_physicalOccupationCode e hU y₀).aemeasurable
    hg.aemeasurable).symm
theorem lintegral_physical_cost_le_square_norms (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) (σ : Measure Y)
    (ρ g : Y → ℝ≥0∞) (hρ : Measurable ρ) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ μ = σ.withDensity ρ) :
    (∫⁻ γ, ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ ∂(μ : Measure _)) ≤
      (∫⁻ y, ρ y ^ 2 ∂σ) ^ (1 / 2 : ℝ) * (∫⁻ y, g y ^ 2 ∂σ) ^ (1 / 2 : ℝ) := by
  rw [lintegral_physicalOccupationCode e hU y₀ μ g hg, hocc,
    lintegral_withDensity_eq_lintegral_mul _ hρ hg]
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj hρ.aemeasurable hg.aemeasurable
theorem ae_physical_cost_finite (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) (σ : Measure Y)
    (ρ g : Y → ℝ≥0∞) (hρ : Measurable ρ) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ μ = σ.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂σ) < ∞) (hg2 : (∫⁻ y, g y ^ 2 ∂σ) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), (∫⁻ y, g y ∂physicalOccupationCode e y₀ γ) < ∞ := by
  apply ae_lt_top ((Measure.measurable_lintegral hg).comp
    (measurable_physicalOccupationCode e hU y₀))
  exact ((lintegral_physical_cost_le_square_norms e hU y₀ μ σ ρ g hρ hg hocc).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hρ2.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg2.ne))).ne
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem ae_physical_and_visit_cost_finite (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) (σ : Measure Y)
    (ρ g : Y → ℝ≥0∞) (hρ : Measurable ρ) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ μ = σ.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂σ) < ∞) (hg2 : (∫⁻ y, g y ^ 2 ∂σ) < ∞)
    (m : X → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _),
      (∫⁻ y, g y ∂physicalOccupationCode e y₀ γ) + boundaryToll γ m < ∞ := by
  filter_upwards [ae_physical_cost_finite e hU y₀ μ σ ρ g hρ hg hocc hρ2 hg2,
    ae_boundaryToll_finite μ m hm hweight hvisits] with γ hγ hγ'
  exact ENNReal.add_lt_top.mpr ⟨hγ, hγ'⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.IntervalPaymentNullImage ===
section
open Set MeasureTheory
open scoped ENNReal
namespace CircleDomainRigidity
private theorem locallyConnected_pathTime_ipni : LocallyConnectedSpace PathTime := by
  apply locallyConnectedSpace_of_connected_bases
    (fun x r => Metric.ball x r) (fun _ r => 0 < r)
    (fun _ => Metric.nhds_basis_ball)
  intro x r _
  apply (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
  rw [Subtype.image_ball, Real.ball_eq_Ioo]
  exact (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected
theorem path_time_null_image_of_interval_payment
    (κ : Measure PathTime) [IsFiniteMeasure κ] [κ.OuterRegular]
    {F V : Set PathTime} (hV : IsOpen V) (hF : κ (F ∩ V) = 0)
    (v : PathTime → ℝ)
    (hpay : ∀ r ∈ F ∩ V, ∀ s ∈ F ∩ V, r ≤ s → Icc r s ⊆ V →
      ENNReal.ofReal |v s - v r| ≤ κ (Icc r s)) :
    volume (v '' (F ∩ V)) = 0 := by
  let : LocallyConnectedSpace PathTime := locallyConnected_pathTime_ipni
  apply null_image_inter_open_of_connected_open_oscillation hV hF v (A := 1) zero_le_one
  intro U hUV _ hconn r hr s hs
  have hforward : ∀ p ∈ F ∩ U, ∀ q ∈ F ∩ U, p ≤ q →
      |v q - v p| ≤ κ.real U := by
    intro p hp q hq hpq
    have hi : Icc p q ⊆ U := hconn.isPreconnected.ordConnected.out hp.2 hq.2
    have h := hpay p ⟨hp.1, hUV hp.2⟩ q ⟨hq.1, hUV hq.2⟩ hpq (hi.trans hUV)
    have hreal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top κ (Icc p q))).mp h
    exact hreal.trans (measureReal_mono hi)
  rw [one_mul]
  rcases le_total r s with h | h
  · simpa only [abs_sub_comm] using hforward r hr s hs h
  · exact hforward s hs r hr h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.TagPaymentMeasure ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def boundaryTimeMeasure {X : Type*} (γ : PathTime → X) (m : X → ℝ≥0∞) :
    Measure PathTime :=
  Measure.sum (fun t => m (γ t) • Measure.dirac t)
theorem boundaryTimeMeasure_apply {X : Type*} (γ : PathTime → X) (m : X → ℝ≥0∞)
    {S : Set PathTime} (hS : MeasurableSet S) :
    boundaryTimeMeasure γ m S = ∑' t, m (γ t) * S.indicator 1 t := by
  simp only [boundaryTimeMeasure, Measure.sum_apply _ hS, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hS]
theorem boundaryTimeMeasure_univ {X : Type*} [MetricSpace X]
    (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    boundaryTimeMeasure γ m univ = boundaryToll γ m := by
  simp only [boundaryTimeMeasure_apply γ m MeasurableSet.univ, indicator_univ,
    Pi.one_apply, mul_one, boundaryToll]
public def tagPaymentMeasure {X : Type*} (μ : Measure PathTime) (g : PathTime → ℝ≥0∞)
    (γ : PathTime → X) (m : X → ℝ≥0∞) : Measure PathTime :=
  μ.withDensity g + boundaryTimeMeasure γ m
theorem tagPaymentMeasure_univ {X : Type*} [MetricSpace X]
    (μ : Measure PathTime) (g : PathTime → ℝ≥0∞)
    (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    tagPaymentMeasure μ g γ m univ = (∫⁻ t, g t ∂μ) + boundaryToll γ m := by
  rw [tagPaymentMeasure, Measure.add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, boundaryTimeMeasure_univ]
theorem tagPaymentMeasure_finite {X : Type*} [MetricSpace X]
    (μ : Measure PathTime) (g : PathTime → ℝ≥0∞)
    (γ : C(PathTime, X)) (m : X → ℝ≥0∞)
    (hcost : (∫⁻ t, g t ∂μ) + boundaryToll γ m < ∞) :
    IsFiniteMeasure (tagPaymentMeasure μ g γ m) := by
  constructor
  rwa [tagPaymentMeasure_univ]
theorem tagPaymentMeasure_null_free {X : Type*}
    (μ : Measure PathTime) (g : PathTime → ℝ≥0∞) (γ : PathTime → X) (m : X → ℝ≥0∞)
    {F : Set PathTime} (hF : MeasurableSet F) (hμ : μ F = 0)
    (hm : ∀ t ∈ F, m (γ t) = 0) :
    tagPaymentMeasure μ g γ m F = 0 := by
  rw [tagPaymentMeasure, Measure.add_apply, withDensity_apply _ hF,
    Measure.restrict_eq_zero.mpr hμ, lintegral_zero_measure, zero_add,
    boundaryTimeMeasure_apply γ m hF]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  by_cases ht : t ∈ F
  · rw [hm t ht, zero_mul]
  · simp only [indicator_of_notMem ht, mul_zero]
theorem boundaryTimeMeasure_image_le {X : Type*} (γ : PathTime → X) (m : X → ℝ≥0∞)
    {S : Set PathTime} (hS : MeasurableSet S) {A : Set X} (hA : A ⊆ γ '' S) :
    (∑' x : A, m x.val) ≤ boundaryTimeMeasure γ m S := by
  classical
  choose τ hτ hγ using fun x : A => hA x.property
  have hinj : Function.Injective τ := by
    intro x y hxy
    apply Subtype.ext
    exact (hγ x).symm.trans ((congrArg γ hxy).trans (hγ y))
  rw [boundaryTimeMeasure_apply γ m hS]
  calc
    (∑' x : A, m x.val) = ∑' x : A, m (γ (τ x)) * S.indicator 1 (τ x) := by
      apply tsum_congr
      intro x
      simp only [hγ x, indicator_of_mem (hτ x), Pi.one_apply, mul_one]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun t => m (γ t) * S.indicator 1 t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalTagPayment ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {G : Set Y} {U : Set X}
public def physicalTagPayment (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) : Measure PathTime :=
  tagPaymentMeasure (physicalTimeLength e y₀ γ)
    (fun t => g (physicalValue e y₀ (γ.val t))) γ.val m
theorem physicalTagPayment_univ (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (hg : Measurable g)
    (m : X → ℝ≥0∞) :
    physicalTagPayment e y₀ γ g m univ =
      (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ γ) + boundaryToll γ.val m := by
  rw [physicalTagPayment, tagPaymentMeasure_univ, physicalOccupation_integral e hU y₀ γ g hg]
theorem physicalTagPayment_finite (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (hg : Measurable g)
    (m : X → ℝ≥0∞)
    (hcost : (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ γ) + boundaryToll γ.val m < ∞) :
    IsFiniteMeasure (physicalTagPayment e y₀ γ g m) := by
  constructor
  rwa [physicalTagPayment_univ e hU y₀ γ g hg m]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem physicalTagPayment_null_free (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    {F : Set PathTime} (hF : MeasurableSet F) (hout : ∀ t ∈ F, γ.val t ∉ U)
    (hm : ∀ t ∈ F, m (γ.val t) = 0) :
    physicalTagPayment e y₀ γ g m F = 0 := by
  apply tagPaymentMeasure_null_free _ _ _ _ hF _ hm
  exact measure_mono_null hout (physicalTimeLength_compl e hU y₀ γ)
theorem physicalTagPayment_interval (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (hg : Measurable g)
    (m : X → ℝ≥0∞) {a b : PathTime} (hab : a < b) :
    physicalTagPayment e y₀ γ g m (Icc a b) =
      (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ (affineFinitePhysicalPath e hU y₀ γ hab)) +
      boundaryTimeMeasure γ.val m (Icc a b) := by
  rw [physicalTagPayment, tagPaymentMeasure, Measure.add_apply, withDensity_apply _ measurableSet_Icc,
    physicalCost_affine e hU y₀ γ hab g hg]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ThresholdImagePayment ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace CircleDomainRigidity
theorem interval_payment_of_ae_cover {I : Type*} [Countable I]
    (S : Set ℝ) (T : I → Set ℝ) (a b : ℝ)
    (hcover : ∀ᵐ t : ℝ ∂volume.restrict (Ioo a b),
      t ∈ S ∨ ∃ i, t ∈ T i) :
    ENNReal.ofReal (b - a) ≤ volume S + ∑' i, volume (T i) := by
  have hsub : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo a b → t ∈ S ∪ ⋃ i, T i := by
    have h := (ae_restrict_iff' measurableSet_Ioo).mp hcover
    filter_upwards [h] with t ht htab
    rcases ht htab with hs | ⟨i, hi⟩
    · exact Or.inl hs
    · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  calc
    ENNReal.ofReal (b - a) = volume (Ioo a b) := (Real.volume_Ioo).symm
    _ ≤ volume (S ∪ ⋃ i, T i) := measure_mono_ae hsub
    _ ≤ volume S + volume (⋃ i, T i) := measure_union_le _ _
    _ ≤ volume S + ∑' i, volume (T i) := add_le_add le_rfl (measure_iUnion_le _)
theorem real_band_fiber_volume
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [T2Space X]
    {D : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M)
    {x : X} (hx : x ∈ closure D) :
    volume {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph D f)} =
      ENNReal.ofReal (limsup f (𝓝[D] x) - liminf f (𝓝[D] x)) := by
  rw [intervalFiberHull_clusterGraph_eq_boundary_band hM hx, Real.volume_Icc]
theorem interval_band_payment_of_ae_cover
    {X I : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [T2Space X] [Countable I]
    {D : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M)
    (s : I → X) (hs : ∀ i, s i ∈ closure D) (S : Set ℝ) (a b : ℝ)
    (hcover : ∀ᵐ t : ℝ ∂volume.restrict (Ioo a b),
      t ∈ S ∨ ∃ i, (s i, t) ∈ intervalFiberHull (clusterGraph D f)) :
    ENNReal.ofReal (b - a) ≤ volume S +
      ∑' i, ENNReal.ofReal (limsup f (𝓝[D] (s i)) - liminf f (𝓝[D] (s i))) := by
  have h := interval_payment_of_ae_cover S
    (fun i => {t | (s i, t) ∈ intervalFiberHull (clusterGraph D f)}) a b hcover
  simpa only [real_band_fiber_volume hM (hs _)] using h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactBandCrossing ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
theorem compact_band_crossing
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set (X × ℝ)} (hK : IsCompact K) {C : Set X}
    (hC : IsPreconnected C)
    (hne : ∀ x ∈ C, {t : ℝ | (x, t) ∈ K}.Nonempty)
    (hinterval : ∀ x ∈ C, OrdConnected {t : ℝ | (x, t) ∈ K})
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {a b v : ℝ}
    (ha : (x, a) ∈ K) (hb : (y, b) ∈ K) (hav : a ≤ v) (hvb : v ≤ b) :
    ∃ z ∈ C, (z, v) ∈ K := by
  let L := Prod.fst '' (K ∩ {p : X × ℝ | p.2 ≤ v})
  let R := Prod.fst '' (K ∩ {p : X × ℝ | v ≤ p.2})
  have hL : IsClosed L :=
    ((hK.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed
  have hR : IsClosed R :=
    ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed
  have hcover : C ⊆ L ∪ R := by
    intro z hz
    obtain ⟨t, ht⟩ := hne z hz
    rcases le_total t v with h | h
    · exact Or.inl ⟨(z, t), ⟨ht, h⟩, rfl⟩
    · exact Or.inr ⟨(z, t), ⟨ht, h⟩, rfl⟩
  obtain ⟨z, hz, hzL, hzR⟩ := (isPreconnected_closed_iff.mp hC) L R hL hR hcover
    ⟨x, hx, (x, a), ⟨ha, hav⟩, rfl⟩ ⟨y, hy, (y, b), ⟨hb, hvb⟩, rfl⟩
  obtain ⟨⟨z₁, u⟩, ⟨hu, huv⟩, he₁⟩ := hzL
  obtain ⟨⟨z₂, w⟩, ⟨hw, hvw⟩, he₂⟩ := hzR
  change z₁ = z at he₁
  change z₂ = z at he₂
  subst z₁
  subst z₂
  exact ⟨z, hz, (hinterval z hz).out hu hw ⟨huv, hvw⟩⟩
theorem real_band_graph_crossing
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ z ∈ G, |f z| ≤ M)
    {C : Set X} (hC : IsPreconnected C) (hCG : C ⊆ closure G)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {a b v : ℝ}
    (ha : (x, a) ∈ intervalFiberHull (clusterGraph G f))
    (hb : (y, b) ∈ intervalFiberHull (clusterGraph G f))
    (hav : a ≤ v) (hvb : v ≤ b) :
    ∃ z ∈ C, (z, v) ∈ intervalFiberHull (clusterGraph G f) := by
  apply compact_band_crossing (isCompact_intervalFiberHull (isCompact_clusterGraph hM))
    hC ?_ ?_ hx hy ha hb hav hvb
  · intro z hz
    obtain ⟨t, ht⟩ := clusterGraph_fiber_nonempty_of_mem_closure hM (hCG hz)
    exact ⟨t, subset_intervalFiberHull _ ht⟩
  · intro z hz
    rw [intervalFiberHull_fiber_eq_Icc (isCompact_clusterGraph hM) z
      (clusterGraph_fiber_nonempty_of_mem_closure hM (hCG hz))]
    exact ordConnected_Icc
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathBoundaryDetour ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_first_closed_visit
    {X : Type*} [TopologicalSpace X] (γ : C(PathTime, X))
    {U : Set X} (hU : IsOpen U) (hstart : γ ⊥ ∉ closure U)
    (hvisit : (range γ ∩ U).Nonempty) :
    ∃ a : PathTime, γ a ∈ frontier U ∧ ∀ t ≤ a, γ t ∉ U := by
  let T : Set PathTime := γ ⁻¹' closure U
  have hT : IsCompact T := (isClosed_closure.preimage γ.continuous).isCompact
  have hne : T.Nonempty := by
    obtain ⟨z, ⟨t, rfl⟩, hz⟩ := hvisit
    exact ⟨t, subset_closure hz⟩
  let a := sInf T
  have ha : γ a ∈ closure U := hT.sInf_mem hne
  have hpos : ⊥ < a := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    exact hstart (he ▸ ha)
  have hbefore : MapsTo γ (Iio a) (closure U)ᶜ := by
    intro t ht hm
    exact ht.not_ge (sInf_le (show t ∈ T from hm))
  have hcl : a ∈ closure (Iio a) := by
    rw [closure_Iio' ⟨⊥, hpos⟩]
    exact (le_rfl : a ≤ a)
  have hnot : γ a ∉ U :=
    (closure_minimal (compl_subset_compl.mpr (subset_closure : U ⊆ closure U))
      hU.isClosed_compl) (hbefore.closure γ.continuous hcl)
  refine ⟨a, ?_, ?_⟩
  · rw [hU.frontier_eq]
    exact ⟨ha, hnot⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | hlt
    · exact hnot
    · exact fun hm => hbefore hlt (subset_closure hm)
private theorem joinedIn_initial_without_open
    {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (U : Set X) (a : PathTime) (ha : ∀ t ≤ a, γ t ∉ U) :
    JoinedIn (range γ \ U) x (γ a) := by
  have h0 : (0 : PathTime) = ⊥ := Subtype.ext rfl
  have h1 : (1 : PathTime) = ⊤ := Subtype.ext rfl
  let α : Path x (γ a) := {
    toFun := γ ∘ affinePathTime ⊥ a
    continuous_toFun := γ.continuous.comp (affinePathTime ⊥ a).continuous
    source' := by
      change γ (affinePathTime ⊥ a (0 : PathTime)) = x
      rw [h0, affinePathTime_zero, ← h0, Path.source]
    target' := by
      change γ (affinePathTime ⊥ a (1 : PathTime)) = γ a
      rw [h1, affinePathTime_one] }
  refine ⟨α, ?_⟩
  intro t
  exact ⟨mem_range_self _, ha _ (affinePathTime_mem_Icc bot_le t).2⟩
theorem exists_boundary_detour
    {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    {U : Set X} (hU : IsOpen U) (hx : x ∉ closure U) (hy : y ∉ closure U)
    (hboundary : IsPathConnected (frontier U)) :
    ∃ δ : Path x y, range δ ⊆ (range γ \ U) ∪ frontier U := by
  have h0 : (0 : PathTime) = ⊥ := Subtype.ext rfl
  by_cases hvisit : (range γ ∩ U).Nonempty
  · obtain ⟨a, haf, ha⟩ := exists_first_closed_visit γ.toContinuousMap hU
      (by change γ ⊥ ∉ closure U; rw [← h0, Path.source]; exact hx) hvisit
    have hvisit' : (range γ.symm ∩ U).Nonempty := by simpa only [Path.symm_range] using hvisit
    obtain ⟨b, hbf, hb⟩ := exists_first_closed_visit γ.symm.toContinuousMap hU
      (by change γ.symm ⊥ ∉ closure U; rw [← h0, Path.source]; exact hy) hvisit'
    have hleft : JoinedIn ((range γ \ U) ∪ frontier U) x (γ a) :=
      (joinedIn_initial_without_open γ U a ha).mono subset_union_left
    have hright : JoinedIn ((range γ \ U) ∪ frontier U) y (γ.symm b) := by
      apply (joinedIn_initial_without_open γ.symm U b hb).mono
      rw [Path.symm_range]
      exact subset_union_left
    have hmiddle : JoinedIn ((range γ \ U) ∪ frontier U) (γ a) (γ.symm b) :=
      (hboundary.joinedIn _ haf _ hbf).mono subset_union_right
    let h := (hleft.trans hmiddle).trans hright.symm
    exact ⟨h.somePath, by rintro z ⟨t, rfl⟩; exact h.somePath_mem t⟩
  · refine ⟨γ, ?_⟩
    intro z hz
    exact Or.inl ⟨hz, fun hu => hvisit ⟨z, hz, hu⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteBoundaryDetour ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem finite_boundary_detour_invariant
    {X I : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (H : Set X) (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hx : ∀ i, x ∉ closure (U i)) (hy : ∀ i, y ∉ closure (U i))
    (hb : ∀ i, IsPathConnected (frontier (U i)))
    (hmiss : ∀ i, Disjoint (frontier (U i)) H) (S : Finset I) :
    ∃ δ : Path x y,
      range δ ⊆ range γ ∪ (⋃ i ∈ S, frontier (U i)) ∧
      range δ ∩ H ⊆ (range γ ∩ H) \ (⋃ i ∈ S, U i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨γ, ?_, ?_⟩ <;> simp
  | @insert i S hi ih =>
    obtain ⟨δ, hδ, hδH⟩ := ih
    obtain ⟨ε, hε⟩ := exists_boundary_detour δ (hU i) (hx i) (hy i) (hb i)
    refine ⟨ε, ?_, ?_⟩
    · intro z hz
      rcases hε hz with hz | hz
      · rcases hδ hz.1 with hz | hz
        · exact Or.inl hz
        · right
          obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.mp hz
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hjS, hj⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hz⟩)
    · rintro z ⟨hz, hzH⟩
      rcases hε hz with hz | hz
      · obtain ⟨hzold, hzavoid⟩ := hδH ⟨hz.1, hzH⟩
        refine ⟨hzold, ?_⟩
        intro hzin
        obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.mp hzin
        rcases Finset.mem_insert.mp hjS with rfl | hjS
        · exact hz.2 hj
        · exact hzavoid (mem_iUnion₂.mpr ⟨j, hjS, hj⟩)
      · exact False.elim (Set.disjoint_left.mp (hmiss i) hz hzH)
theorem exists_finite_boundary_detour
    {X I : Type*} [TopologicalSpace X] [Fintype I] {x y : X} (γ : Path x y)
    (H : Set X) (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hx : ∀ i, x ∉ closure (U i)) (hy : ∀ i, y ∉ closure (U i))
    (hb : ∀ i, IsPathConnected (frontier (U i)))
    (hmiss : ∀ i, Disjoint (frontier (U i)) H)
    (hcover : range γ ∩ H ⊆ ⋃ i, U i) :
    ∃ δ : Path x y, range δ ⊆ range γ ∪ (⋃ i, frontier (U i)) ∧
      Disjoint (range δ) H := by
  classical
  obtain ⟨δ, hδ, hδH⟩ := finite_boundary_detour_invariant γ H U hU hx hy hb hmiss Finset.univ
  refine ⟨δ, ?_, Set.disjoint_left.mpr ?_⟩
  · simpa only [Finset.mem_univ, iUnion_true] using hδ
  · intro z hz hzH
    obtain ⟨hzold, hnot⟩ := hδH ⟨hz, hzH⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hzold)
    exact hnot (mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩)
theorem exists_path_avoiding_from_local_boundary_detours
    {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X} (γ : Path x y)
    {H V : Set X} (hH : IsClosed H) (hγV : range γ ⊆ V)
    (hlocal : ∀ z ∈ range γ ∩ H, ∃ U : Set X,
      IsOpen U ∧ z ∈ U ∧ closure U ⊆ V ∧ x ∉ closure U ∧ y ∉ closure U ∧
        IsPathConnected (frontier U) ∧ Disjoint (frontier U) H) :
    ∃ δ : Path x y, range δ ⊆ V ∧ Disjoint (range δ) H := by
  classical
  let K := range γ ∩ H
  have hK : IsCompact K := (isCompact_range γ.continuous).inter_right hH
  choose U hU hzU hUV hxU hyU hb hm using fun z : K => hlocal z.val z.property
  have hcover : K ⊆ ⋃ z : K, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hcover
  let W : S → Set X := fun i => U i.val
  have hcov : range γ ∩ H ⊆ ⋃ i : S, W i := by
    intro z hz
    obtain ⟨i, hiS, hzi⟩ := mem_iUnion₂.mp (hS hz)
    exact mem_iUnion.mpr ⟨⟨i, hiS⟩, hzi⟩
  obtain ⟨δ, hδ, hd⟩ := exists_finite_boundary_detour γ H W
    (fun i => hU i.val) (fun i => hxU i.val) (fun i => hyU i.val)
    (fun i => hb i.val) (fun i => hm i.val) hcov
  refine ⟨δ, ?_, hd⟩
  intro z hz
  rcases hδ hz with hz | hz
  · exact hγV hz
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact hUV i.val (frontier_subset_closure hi)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SingletonDetourNeighborhood ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_singleton_detour_neighborhood
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hsing : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ V ∧
      IsPathConnected (frontier U) ∧ Disjoint (frontier U) F := by
  obtain ⟨J, c, hcover, hJV, hc, _, hfront, hboundary⟩ :=
    exists_single_small_physical_disk hsard hsch G π hπ hclosed hsurj hr
      hF hx hsing hV hxV hVconn hinfty hbad
  let W : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior J
  let U : Set X := π '' W
  have hW : IsOpen W := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen J)
  have hU : IsOpen U := isOpen_image_jordanInterior_of_component_collapse
    G π hπ hclosed hsurj hr J (fun z hz => (hboundary z hz).1)
  have hcl : closure U = π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior J)) :=
    closure_image_jordanInterior π hπ hclosed J
  have hsat : π ⁻¹' U = W := preimage_image_jordanInterior_of_component_collapse
    G π hsurj hr J (fun z hz => (hboundary z hz).1)
  have hcW : IsCompact (closure W) := by
    rw [closure_sphere_image_jordanInterior]
    exact (isCompact_closure_jordanInterior J).image OnePoint.continuous_coe
  have hUF : frontier U = π '' (((↑) : ℂ → Sphere) '' range c) := by
    rw [frontier_image_of_saturated_open π hπ W hW hU
      (hcW.image hπ).isClosed hsat,
      frontier_sphere_image_jordanInterior, hfront]
  refine ⟨U, hU, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hsurj x
    cases p using OnePoint.rec with
    | infty => exact False.elim (hinfty (hp.symm ▸ subset_closure hxV))
    | coe z => exact ⟨z, ⟨z, hcover hp, rfl⟩, hp⟩
  · rw [hcl]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hJV hz
  · rw [hUF]
    exact ((isPathConnected_range hc.continuous).image OnePoint.continuous_coe).image hπ
  · rw [hUF]
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hmem
    exact (hboundary z (hfront.symm ▸ hz)).2 hmem
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SingletonPathDetour ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_path_avoiding_singleton_level
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B H V : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hH : IsClosed H) (hV : IsOpen V)
    (hinfty : π OnePoint.infty ∉ V)
    {x y : Sphere} (hx : x ∉ H) (hy : y ∉ H) (γ : Path x y)
    (hγV : range γ ⊆ V)
    (hsing : ∀ z ∈ range γ ∩ H, connectedComponentIn H z = {z}) :
    ∃ δ : Path x y, range δ ⊆ V ∧ Disjoint (range δ) H := by
  apply exists_path_avoiding_from_local_boundary_detours γ hH hγV
  intro z hz
  let W : Set Sphere := V ∩ ({x, y} : Set Sphere)ᶜ
  have hxy : IsClosed ({x, y} : Set Sphere) := by
    simpa only [singleton_union] using
      (isClosed_singleton.union isClosed_singleton : IsClosed ({x} ∪ {y} : Set Sphere))
  have hW : IsOpen W := hV.inter hxy.isOpen_compl
  have hzW : z ∈ W := by
    refine ⟨hγV hz.1, ?_⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun he => hx (he ▸ hz.2), fun he => hy (he ▸ hz.2)⟩
  obtain ⟨N, hN, hzN, hNW, hNc⟩ := exists_sphere_neighborhood_connected_compl hW hzW
  have hNinf : π OnePoint.infty ∉ closure N := fun hn => hinfty (hNW hn).1
  have hs : connectedComponentIn (H ∪ B) z = {z} :=
    component_union_dust_eq_singleton hH hB hTD (Or.inl hz.2) (fun _ => hsing z hz)
  obtain ⟨U, hU, hzU, hUN, hbU, hmU⟩ := exists_singleton_detour_neighborhood
    hsard hsch G π hπ hclosed hsurj hr (hH.union hB) (Or.inl hz.2)
    hs hN hzN hNc hNinf (fun p hp => Or.inr (hbad p hp))
  have hUW : closure U ⊆ W := hUN.trans (subset_closure.trans hNW)
  refine ⟨U, hU, hzU, fun a ha => (hUW ha).1, ?_, ?_, hbU,
    hmU.mono_right subset_union_left⟩
  · intro hxU
    exact (hUW hxU).2 (by simp)
  · intro hyU
    exact (hUW hyU).2 (by simp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SingletonBandCrossing ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_nonsingleton_band_contact
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B H V : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hH : IsClosed H) (hV : IsOpen V)
    (hinfty : π OnePoint.infty ∉ V)
    {K : Set (Sphere × ℝ)} (hK : IsCompact K)
    (hne : ∀ z ∈ V, {t : ℝ | (z, t) ∈ K}.Nonempty)
    (hinterval : ∀ z ∈ V, OrdConnected {t : ℝ | (z, t) ∈ K})
    {v : ℝ} (hlevel : ∀ z ∈ V, (z, v) ∈ K → z ∈ H)
    {x y : Sphere} (hx : x ∉ H) (hy : y ∉ H) (γ : Path x y)
    (hγV : range γ ⊆ V) {a b : ℝ}
    (ha : (x, a) ∈ K) (hb : (y, b) ∈ K) (hav : a ≤ v) (hvb : v ≤ b) :
    ∃ z ∈ range γ ∩ H, (connectedComponentIn H z).Nontrivial := by
  by_contra! hn
  have hs : ∀ z ∈ range γ ∩ H, connectedComponentIn H z = {z} := by
    intro z hz
    exact (hn z hz).eq_singleton_of_mem
      (mem_connectedComponentIn hz.2)
  obtain ⟨δ, hδV, hδH⟩ := exists_path_avoiding_singleton_level hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad hH hV hinfty hx hy γ hγV hs
  obtain ⟨z, hz, hzv⟩ := compact_band_crossing hK
    (isConnected_range δ.continuous).isPreconnected
    (fun z hz => hne z (hδV hz)) (fun z hz => hinterval z (hδV hz))
    ⟨0, δ.source⟩ ⟨1, δ.target⟩ ha hb hav hvb
  exact Set.disjoint_left.mp hδH hz (hlevel z (hδV hz) hzv)
theorem singleton_free_contacts_force_paid_level
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B H V Free Paid : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hH : IsClosed H) (hV : IsOpen V)
    (hinfty : π OnePoint.infty ∉ V)
    {K : Set (Sphere × ℝ)} (hK : IsCompact K)
    (hne : ∀ z ∈ V, {t : ℝ | (z, t) ∈ K}.Nonempty)
    (hinterval : ∀ z ∈ V, OrdConnected {t : ℝ | (z, t) ∈ K})
    {v : ℝ} (hlevel : ∀ z ∈ V, (z, v) ∈ K → z ∈ H)
    {x y : Sphere} (hx : x ∉ H) (hy : y ∉ H) (γ : Path x y)
    (hγV : range γ ⊆ V) {a b : ℝ}
    (ha : (x, a) ∈ K) (hb : (y, b) ∈ K) (hav : a ≤ v) (hvb : v ≤ b)
    (hcover : range γ ∩ H ⊆ Free ∪ Paid)
    (hfree : ∀ z ∈ range γ ∩ H, z ∈ Free →
      ¬ (connectedComponentIn H z).Nontrivial) :
    (range γ ∩ H ∩ Paid).Nonempty := by
  obtain ⟨z, hz, hnt⟩ := exists_nonsingleton_band_contact hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad hH hV hinfty hK hne hinterval
    hlevel hx hy γ hγV ha hb hav hvb
  rcases hcover hz with hf | hp
  · exact (hfree z hz hf hnt).elim
  · exact ⟨z, hz, hp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealBandPaidThreshold ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem real_band_paid_threshold
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b v : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hab : b - a < 1) (hav : a < v) (hvb : v < b)
    (hfree : ∀ z ∈ range γ ∩ {z | (z, (v : AddCircle (1 : ℝ))) ∈ circleBandGraph D f},
      z ∈ B \ Flags →
      ¬ (connectedComponentIn {z | (z, (v : AddCircle (1 : ℝ))) ∈ circleBandGraph D f} z).Nontrivial) :
    ∃ z ∈ range γ, (z ∈ D ∨ z ∈ Flags) ∧
      (z, (v : AddCircle (1 : ℝ))) ∈ circleBandGraph D f := by
  let H := {z | (z, (v : AddCircle (1 : ℝ))) ∈ circleBandGraph D f}
  have hva : (v : AddCircle (1 : ℝ)) ≠ (a : AddCircle (1 : ℝ)) := by
    intro he
    have hvi : v ∈ Ico a (a + 1) := ⟨hav.le, by linarith⟩
    have hai : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
    exact hav.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico hvi hai).mp he)
  have hvb' : (v : AddCircle (1 : ℝ)) ≠ (b : AddCircle (1 : ℝ)) := by
    intro he
    have hvi : v ∈ Ico a (a + 1) := ⟨hav.le, by linarith⟩
    have hbi : b ∈ Ico a (a + 1) := ⟨by linarith, by linarith⟩
    exact hvb.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico hvi hbi).mp he)
  have hxH : x ∉ H := by
    rintro ⟨⟨z, t⟩, ht, he⟩
    change (z, (t : AddCircle (1 : ℝ))) = (x, (v : AddCircle (1 : ℝ))) at he
    have hz : z = x := congrArg Prod.fst he
    have htEq : (t : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := congrArg Prod.snd he
    subst z
    exact hva (htEq.symm.trans (congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) ((ha t).mp ht)))
  have hyH : y ∉ H := by
    rintro ⟨⟨z, t⟩, ht, he⟩
    change (z, (t : AddCircle (1 : ℝ))) = (y, (v : AddCircle (1 : ℝ))) at he
    have hz : z = y := congrArg Prod.fst he
    have htEq : (t : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := congrArg Prod.snd he
    subst z
    exact hvb' (htEq.symm.trans (congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) ((hb t).mp ht)))
  have hcl (z : Sphere) : z ∈ closure D := by rw [hdense.closure_eq]; trivial
  obtain ⟨z, hz, hp⟩ := singleton_free_contacts_force_paid_level hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad
    (isCompact_circleBandLevel hM (v : AddCircle (1 : ℝ))).isClosed hV hinfty
    (isCompact_intervalFiberHull (isCompact_clusterGraph hM))
    (fun z _ => by
      obtain ⟨t, ht⟩ := clusterGraph_fiber_nonempty_of_mem_closure hM (hcl z)
      exact ⟨t, subset_intervalFiberHull _ ht⟩)
    (fun z _ => by
      rw [intervalFiberHull_fiber_eq_Icc (isCompact_clusterGraph hM) z
        (clusterGraph_fiber_nonempty_of_mem_closure hM (hcl z))]
      exact ordConnected_Icc)
    (fun z _ hz => ⟨(z, v), hz, rfl⟩)
    hxH hyH γ hγV ((ha a).mpr rfl) ((hb b).mpr rfl) hav.le hvb.le
    (Free := B \ Flags) (Paid := D ∪ Flags)
    (by
      intro z _
      by_cases hzB : z ∈ B
      · by_cases hzF : z ∈ Flags
        · exact Or.inr (Or.inr hzF)
        · exact Or.inl ⟨hzB, hzF⟩
      · exact Or.inr (Or.inl (hBD hzB))) hfree
  exact ⟨z, hz.1, hp, hz.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealBandPaidValues ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem real_band_paid_values
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f D)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b v c : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hav : a < v) (hvb : v < b) (hv : v ∈ Ico c (c + 1))
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ z ∈ range γ ∩ {z | (z, (v : AddCircle (1 : ℝ))) ∈ circleBandGraph D f},
      z ∈ B \ Flags →
      ¬ (connectedComponentIn {z | (z, (v : AddCircle (1 : ℝ))) ∈ circleBandGraph D f} z).Nontrivial) :
    v ∈ f '' (range γ ∩ D) ∨
      ∃ z ∈ range γ ∩ Flags, (z, v) ∈ intervalFiberHull (clusterGraph D f) := by
  have haV : x ∈ V := hγV ⟨0, γ.source⟩
  have hbV : y ∈ V := hγV ⟨1, γ.target⟩
  have hai := hbranch x haV a ((ha a).mpr rfl)
  have hbi := hbranch y hbV b ((hb b).mpr rfl)
  have hab : b - a < 1 := by linarith [hai.1, hbi.2]
  obtain ⟨z, hz, hp, hc⟩ := real_band_paid_threshold hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad hBD hdense hV hinfty hM γ hγV
    ha hb hab hav hvb hfree
  obtain ⟨⟨w, t⟩, ht, he⟩ := hc
  change (w, (t : AddCircle (1 : ℝ))) = (z, (v : AddCircle (1 : ℝ))) at he
  have hw : w = z := congrArg Prod.fst he
  have htv : (t : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := congrArg Prod.snd he
  subst w
  have htEq : t = v := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (hbranch z (hγV hz) t ht) hv).mp htv
  subst t
  rcases hp with hzD | hzF
  · exact Or.inl ⟨z, ⟨hz, hzD⟩,
      ((intervalFiberHull_clusterGraph_on_open hD hf hzD).mp ht).symm⟩
  · exact Or.inr ⟨z, ⟨hz, hzF⟩, ht⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBandPathPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem real_band_path_image_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f D)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b c : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ range γ ∩ {z | (z, θ) ∈ circleBandGraph D f}, z ∈ B \ Flags →
        ¬ (connectedComponentIn {z | (z, θ) ∈ circleBandGraph D f} z).Nontrivial) :
    ENNReal.ofReal (b - a) ≤ volume (f '' (range γ ∩ D)) +
      ∑' z : ↥(range γ ∩ Flags), ENNReal.ofReal
        (limsup f (𝓝[D] z.val) - liminf f (𝓝[D] z.val)) := by
  let : Countable ↥(range γ ∩ Flags) := (hFlags.mono inter_subset_right).to_subtype
  by_cases hab : a < b
  · have hai := hbranch x (hγV ⟨0, γ.source⟩) a ((ha a).mpr rfl)
    have hbi := hbranch y (hγV ⟨1, γ.target⟩) b ((hb b).mpr rfl)
    have hsub : Ioo a b ⊆ Ioc c (c + 1) := by
      intro t ht
      exact ⟨hai.1.trans_lt ht.1, (ht.2.trans hbi.2).le⟩
    have hreal := ae_restrict_of_ae_restrict_of_subset hsub
      (ae_real_interval_of_ae_circle _ hfree c)
    have hcover : ∀ᵐ t : ℝ ∂volume.restrict (Ioo a b),
        t ∈ f '' (range γ ∩ D) ∨ ∃ z : ↥(range γ ∩ Flags),
          (z.val, t) ∈ intervalFiberHull (clusterGraph D f) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hreal] with t ht hgood
      have hti : t ∈ Ico c (c + 1) := ⟨hai.1.trans ht.1.le, ht.2.trans hbi.2⟩
      rcases real_band_paid_values hsard hsch G π hπ hclosed hsurj hr
        hB hTD hbad hBD hdense hD hV hinfty hM hf γ hγV ha hb ht.1 ht.2 hti
        hbranch hgood with hdom | ⟨z, hz, hzt⟩
      · exact Or.inl hdom
      · exact Or.inr ⟨⟨z, hz⟩, hzt⟩
    exact interval_band_payment_of_ae_cover hM (fun z : ↥(range γ ∩ Flags) => z.val)
      (fun z => by rw [hdense.closure_eq]; trivial) (f '' (range γ ∩ D)) a b hcover
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hab))]
    exact bot_le
theorem real_band_path_abs_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f D)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b c : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ range γ ∩ {z | (z, θ) ∈ circleBandGraph D f}, z ∈ B \ Flags →
        ¬ (connectedComponentIn {z | (z, θ) ∈ circleBandGraph D f} z).Nontrivial) :
    ENNReal.ofReal |b - a| ≤ volume (f '' (range γ ∩ D)) +
      ∑' z : ↥(range γ ∩ Flags), ENNReal.ofReal
        (limsup f (𝓝[D] z.val) - liminf f (𝓝[D] z.val)) := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact real_band_path_image_payment hsard hsch G π hπ hclosed hsurj hr
      hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf γ hγV ha hb hbranch hfree
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    have hγ' : range γ.symm ⊆ V := by simpa only [Path.symm_range] using hγV
    have hf' : ∀ᵐ θ : UnitAddCircle ∂volume,
        ∀ z ∈ range γ.symm ∩ {z | (z, θ) ∈ circleBandGraph D f}, z ∈ B \ Flags →
          ¬ (connectedComponentIn {z | (z, θ) ∈ circleBandGraph D f} z).Nontrivial := by
      simpa only [Path.symm_range] using hfree
    have hp := real_band_path_image_payment hsard hsch G π hπ hclosed hsurj hr
      hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf γ.symm hγ' hb ha hbranch hf'
    have hset : range γ.symm ∩ Flags = range γ ∩ Flags := by rw [Path.symm_range]
    rw [hset] at hp
    simpa only [Path.symm_range] using hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBandIntervalPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem real_band_interval_image_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f D)
    (γ : C(PathTime, Sphere)) {r s : PathTime} (hrs : r < s)
    (hγV : γ '' Icc r s ⊆ V)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀ z ∈ Flags, ENNReal.ofReal
      (limsup f (𝓝[D] z) - liminf f (𝓝[D] z)) ≤ m z)
    {a b c : ℝ} (ha : ∀ t, (γ r, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (γ s, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ γ '' Icc r s ∩ {z | (z, θ) ∈ circleBandGraph D f}, z ∈ B \ Flags →
        ¬ (connectedComponentIn {z | (z, θ) ∈ circleBandGraph D f} z).Nontrivial) :
    ENNReal.ofReal |b - a| ≤ volume (f '' (γ '' Icc r s ∩ D)) + boundaryTimeMeasure γ m (Icc r s) := by
  let α := intervalPath γ r s
  have hrange : range α = γ '' Icc r s := intervalPath_range γ hrs
  have hp := real_band_path_abs_payment hsard hsch G π hπ hclosed hsurj hr
    hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf α
    (by simpa only [hrange] using hγV) ha hb hbranch
    (by simpa only [hrange] using hfree)
  have hset : range α ∩ Flags = γ '' Icc r s ∩ Flags := by rw [hrange]
  rw [hset, hrange] at hp
  apply hp.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑' z : ↥(γ '' Icc r s ∩ Flags), m z.val :=
      ENNReal.tsum_le_tsum (fun z => hm z.val z.property.2)
    _ ≤ _ := boundaryTimeMeasure_image_le γ m measurableSet_Icc inter_subset_left
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBandPhysicalPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem real_band_interval_physical_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f D)
    {U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Sphere) (hφ : Continuous φ) {A O : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAO : A ⊆ O) (hO : IsOpen O)
    (j : Sphere → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (L : ℝ≥0) (hL : LipschitzOnWith L j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {r s : PathTime} (hrs : r < s)
    (hγV : γ.val '' Icc r s ⊆ V)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v O)
    (hvf : ∀ z ∈ A, f (π (φ z)) = v z)
    (hcover : ∀ x ∈ γ.val '' Icc r s ∩ D, ∃ z ∈ A, π (φ z) = x)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀ z ∈ Flags, ENNReal.ofReal
      (limsup f (𝓝[D] z) - liminf f (𝓝[D] z)) ≤ m z)
    {a b c : ℝ} (ha : ∀ t, (γ.val r, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (γ.val s, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ γ.val '' Icc r s ∩ {z | (z, θ) ∈ circleBandGraph D f}, z ∈ B \ Flags →
        ¬ (connectedComponentIn {z | (z, θ) ∈ circleBandGraph D f} z).Nontrivial) :
    ENNReal.ofReal |b - a| ≤ physicalTagPayment e y₀ γ
      (fun y => (L : ℝ≥0∞) * (φ '' A).indicator
        (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) y) m (Icc r s) := by
  have hp := real_band_interval_image_payment hsard hsch G π hπ hclosed hsurj hr
    hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf γ.val hrs hγV m hm ha hb hbranch hfree
  have hi := quotient_smooth_interval_image_le_physical e hU y₀ π hπ he φ hφ hA hφA
    hAG hAO hO j hjm hj L hL γ hrs hv f D hvf hcover
  exact hp.trans (by
    change _ ≤ tagPaymentMeasure (physicalTimeLength e y₀ γ)
      (fun t => (L : ℝ≥0∞) * (φ '' A).indicator
        (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) (physicalValue e y₀ (γ.val t))) γ.val m (Icc r s)
    rw [tagPaymentMeasure, Measure.add_apply, withDensity_apply _ measurableSet_Icc]
    exact add_le_add hi le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RealBandTagNullTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem real_band_tag_null_trace
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f D)
    {U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Sphere) (hφ : Continuous φ) {A O : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAO : A ⊆ O) (hO : IsOpen O)
    (j : Sphere → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (L : ℝ≥0) (hL : LipschitzOnWith L j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {T : Set PathTime} (hT : IsOpen T)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v O)
    (hvf : ∀ z ∈ A, f (π (φ z)) = v z)
    (hcover : ∀ x ∈ range γ.val ∩ D ∩ V, ∃ z ∈ A, π (φ z) = x)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀ z ∈ Flags, ENNReal.ofReal
      (limsup f (𝓝[D] z) - liminf f (𝓝[D] z)) ≤ m z)
    (hmFree : ∀ z ∈ B \ Flags, m z = 0) (hBU : B ⊆ Uᶜ)
    (trace : Sphere → ℝ)
    (htrace : ∀ z ∈ (B \ Flags) ∩ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = trace z)
    {c : ℝ} (hbranch : ∀ z ∈ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph D f) → t ∈ Ico c (c + 1))
    (hgood : ∀ᵐ θ : UnitAddCircle ∂volume, ∀ t ∈ T,
      γ.val t ∈ B \ Flags → (γ.val t, θ) ∈ circleBandGraph D f →
      ¬ (connectedComponentIn {z | (z, θ) ∈ circleBandGraph D f} (γ.val t)).Nontrivial)
    (hcost : (∫⁻ y, (L : ℝ≥0∞) * (φ '' A).indicator
      (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) y ∂dyadicPhysicalOccupation e y₀ γ) +
      boundaryToll γ.val m < ∞) :
    volume ((trace ∘ γ.val) ''
      ((γ.val ⁻¹' (B \ Flags)) ∩ (T ∩ γ.val ⁻¹' V))) = 0 := by
  let g : Sphere → ℝ≥0∞ := fun y => (L : ℝ≥0∞) * (φ '' A).indicator
    (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) y
  have hg : Measurable g := measurable_const.mul
    ((((measurable_fderiv ℝ v).norm.ennreal_ofReal).comp hjm).indicator hφA)
  let κ := physicalTagPayment e y₀ γ g m
  let : IsFiniteMeasure κ := physicalTagPayment_finite e hU y₀ γ g hg m hcost
  have hF : MeasurableSet (γ.val ⁻¹' (B \ Flags)) :=
    γ.val.continuous.measurable (hB.measurableSet.diff hFlags.measurableSet)
  have hκF : κ (γ.val ⁻¹' (B \ Flags)) = 0 :=
    physicalTagPayment_null_free e hU y₀ γ g m hF
      (fun t ht => hBU ht.1) (fun t ht => hmFree (γ.val t) ht)
  apply path_time_null_image_of_interval_payment κ
    (hT.inter (hV.preimage γ.val.continuous))
    (measure_mono_null inter_subset_left hκF) (trace ∘ γ.val)
  intro r hr' s hs' hrs hI
  rcases hrs.eq_or_lt with hrs | hrs
  · subst s
    simp only [comp_apply, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hp := real_band_interval_physical_payment hsard hsch G π hπ hclosed hsurj hr
      hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf e hU y₀ he φ hφ hA hφA
      hAG hAO hO j hjm hj L hL γ hrs
      (by
        rintro x ⟨t, ht, rfl⟩
        exact (hI ht).2)
      hv hvf
      (by
        rintro x ⟨⟨t, ht, rfl⟩, hxD⟩
        exact hcover (γ.val t) ⟨⟨mem_range_self t, hxD⟩, (hI ht).2⟩)
      m hm (htrace (γ.val r) ⟨hr'.1, hr'.2.2⟩)
      (htrace (γ.val s) ⟨hs'.1, hs'.2.2⟩) hbranch ?_
    · exact hp
    · filter_upwards [hgood] with θ hθ
      rintro z ⟨⟨t, ht, htz⟩, hz⟩ hfree
      subst z
      exact hθ t (hI ht).1 hfree hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LawRealBandTagNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem ae_parameter_real_band_tag_null_trace
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {G U V Flags : Set Sphere} (hG : IsOpen G) (hU : IsOpen U) (hdense : Dense U)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (e : G ≃ₜ U) (y₀ : Sphere) (he : ∀ y : G, (e y).val = π y.val)
    (hTD : IsTotallyDisconnected Uᶜ) (hbad : ∀ p ∈ Gᶜ, π p ∈ Uᶜ)
    (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ closure V) (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ U, |f z| ≤ M) (hf : ContinuousOn f U)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' G))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z)
    (γmap : Z → C(PathTime, Sphere)) (hγmap : Measurable γmap)
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (hμ : P.map hγmap.aemeasurable = μ)
    (hfinite : ∀ᵐ z ∂(P : Measure Z), physicalDomainLength e y₀ (γmap z) < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞)
    (hband : ∀ z ∈ Flags, ENNReal.ofReal
      (limsup f (𝓝[U] z) - liminf f (𝓝[U] z)) ≤ m z)
    (hmFree : ∀ z ∈ Uᶜ \ Flags, m z = 0)
    (T : Z → Set PathTime) (hT : ∀ z, IsOpen (T z))
    (trace : Sphere → ℝ)
    (htrace : ∀ z ∈ (Uᶜ \ Flags) ∩ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph U f) ↔ t = trace z)
    {c : ℝ} (hbranch : ∀ z ∈ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph U f) → t ∈ Ico c (c + 1))
    (hgood : ∀ᵐ z ∂(P : Measure Z), ∀ᵐ θ : UnitAddCircle ∂volume, ∀ t ∈ T z,
      γmap z t ∈ Uᶜ \ Flags → (γmap z t, θ) ∈ circleBandGraph U f →
      ¬ (connectedComponentIn {x | (x, θ) ∈ circleBandGraph U f} (γmap z t)).Nontrivial) :
    ∀ᵐ z ∂(P : Measure Z), volume ((trace ∘ γmap z) ''
      ((γmap z ⁻¹' (Uᶜ \ Flags)) ∩ (T z ∩ γmap z ⁻¹' V))) = 0 := by
  let O := ((↑) : ℂ → Sphere) ⁻¹' G
  let A := O ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V
  let v : ℂ → ℝ := fun z => f (π (z : Sphere))
  let k : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ v z‖
  have hO : IsOpen O := hG.preimage OnePoint.continuous_coe
  have hA : MeasurableSet A := (hO.inter (hV.preimage (hπ.comp OnePoint.continuous_coe))).measurableSet
  obtain ⟨L, hL⟩ := finiteCoord_lipschitz_quotient_neighborhood π hπ G V hinfty
  let g := localizedSphericalChartWeight L A k
  have hk : Measurable k := (measurable_fderiv ℝ v).norm.ennreal_ofReal
  have hg : Measurable g := measurable_localizedSphericalChartWeight L hA hk
  have hg2 : (∫⁻ y, g y ^ 2 ∂sphericalArea) < ∞ :=
    localizedSphericalChartWeight_square_finite L hA hk
      ((lintegral_mono_set inter_subset_left).trans_lt henergy)
  have hcost := ae_physical_and_visit_cost_finite e hU y₀ μ sphericalArea ρ g hρ hg hocc
    hρ2 hg2 m hm hweight hvisits
  have hcostZ : ∀ᵐ z ∂(P : Measure Z),
      (∫⁻ y, g y ∂physicalOccupationCode e y₀ (γmap z)) + boundaryToll (γmap z) m < ∞ := by
    have hmap : (P : Measure Z).map γmap = (μ : Measure C(PathTime, Sphere)) := by
      rw [← ProbabilityMeasure.toMeasure_map (hf := hγmap.aemeasurable), hμ]
    exact ae_of_ae_map hγmap.aemeasurable (hmap.symm ▸ hcost)
  filter_upwards [hfinite, hcostZ, hgood] with z hγ hc hγgood
  let γp : FinitePhysicalPath e y₀ := ⟨γmap z, hγ⟩
  rw [physicalOccupationCode_eq e y₀ γp] at hc
  exact real_band_tag_null_trace (B := Uᶜ) (D := U) hsard hsch G π hπ hclosed hsurj hr
    hU.isClosed_compl hTD hbad (by simpa only [compl_compl] using (Subset.rfl : U ⊆ U)) hdense hU hV
    (fun h => hinfty (subset_closure h)) hFlags hM hf e hU y₀ he
    ((↑) : ℂ → Sphere) OnePoint.continuous_coe hA
    (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA)
    (fun _ hz => hz.1) inter_subset_left hO finiteCoord measurable_finiteCoord
    (fun z _ => finiteCoord_coe z) L hL γp (hT z) hv (fun _ _ => rfl)
    (fun x hx => quotient_neighborhood_chart_covers e π he
      (fun h => hinfty (subset_closure h)) x ⟨hx.1.2, hx.2⟩)
    m hband hmFree (fun _ hx => hx) trace htrace hbranch hγgood hc
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TagLevelSingleton ===
section
open Set Function
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity
public def singleLevelTuple (i : ℕ) (θ : UnitAddCircle) : LevelTuple :=
  ⟨0, (fun _ => i), fun _ => θ⟩
theorem active_tag_singleton_at_compatible_level
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (H : ℕ → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (Free : Set X) (γ : C(PathTime, X)) (q : TagData)
    (hshape : (γ, Sum.inr q) ∈ validTagShape)
    (hcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (t : PathTime) (hl : tagLeft (Sum.inr q) < t) (hr : t < tagRight (Sum.inr q))
    (hx : γ t ∈ Free)
    (hunique : ∀ i a b, (a, γ t) ∈ H i → (b, γ t) ∈ H i → a = b)
    (i : ℕ) (θ : UnitAddCircle) (hθ : (θ, γ t) ∈ H i)
    (hc : TuplePairCompatible H Free (tagDataTuple q) (singleLevelTuple i θ)) :
    ¬ (connectedComponentIn {x | (θ, x) ∈ H i} (γ t)).Nontrivial := by
  intro hnt
  apply tag_impossible_below_compatible_level H hH γ q hshape hcontain t hl hr i
  · intro k hk
    rcases lt_trichotomy (q.2.1 k) i with hlt | he | hgt
    · exact hlt
    · have heq : q.2.2.1 k = θ := hunique i _ _ (he ▸ hk) hθ
      exact (hc.1 k 0 he heq).elim
    · have hh := hc.2.2 k (Finset.univ : Finset (Fin 1))
        (fun _ _ => hgt) (γ t) hx hk
      apply False.elim
      have hset : (⋃ k ∈ (Finset.univ : Finset (Fin 1)), {y | (θ, y) ∈ H i}) =
          {y | (θ, y) ∈ H i} := by
        ext y
        constructor
        · intro hy
          obtain ⟨_, _, hy⟩ := mem_iUnion₂.mp hy
          exact hy
        · intro hy
          exact mem_iUnion₂.mpr ⟨0, Finset.mem_univ _, hy⟩
      change ¬ (connectedComponentIn
        (⋃ k ∈ (Finset.univ : Finset (Fin 1)), {y | (θ, y) ∈ H i}) (γ t)).Nontrivial at hh
      rw [hset] at hh
      exact hh hnt
  · intro A hA
    exact hc.2.1 0 A hA (γ t) hx hθ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.IndependentTagLevel ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem tupleReference_product_right_null
    {T : Type*} [MeasurableSpace T] (ω : TupleType → ℝ≥0∞)
    (ν : Measure T) [SFinite ν] (E : Set (LevelTuple × T))
    (hE : ∀ i : TupleType,
      ((volume : Measure (Fin (i.1 + 1) → UnitAddCircle)).prod ν)
        (Prod.map (tupleFiber i) id ⁻¹' E) = 0) :
    ((tupleReference ω).prod ν) E = 0 := by
  rw [tupleReference, Measure.prod_sum_left, Measure.sum_apply_eq_zero]
  intro i
  rw [Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul]
  have hm := Measure.map_prod_map
    (volume : Measure (Fin (i.1 + 1) → UnitAddCircle)) ν
    (measurable_tupleFiber i) (measurable_id (α := T))
  rw [Measure.map_id] at hm
  rw [hm, ((measurableEmbedding_tupleFiber i).prodMap MeasurableEmbedding.id).map_apply,
    hE, mul_zero]
theorem tupleReference_single_level_incompatible_null
    {X : Type*} [TopologicalSpace X]
    (H : ℕ → Set (UnitAddCircle × X)) (Free : Set X)
    (hP : OrderedLevelNullCompatibility H Free)
    (ω : TupleType → ℝ≥0∞) (i : ℕ) :
    ((tupleReference ω).prod (volume : Measure UnitAddCircle))
      {p | ¬ TuplePairCompatible H Free p.1 (singleLevelTuple i p.2)} = 0 := by
  apply tupleReference_product_right_null
  intro q
  let r : TupleType := ⟨0, fun _ => i⟩
  have hleft := ae_finite_tuple_ordered_compatibility H Free hP q.2 r.2
  have hright := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_finite_tuple_ordered_compatibility H Free hP r.2 q.2)
  have hg : ∀ᵐ p ∂((volume : Measure (Fin (q.1 + 1) → UnitAddCircle)).prod
      (volume : Measure (Fin 1 → UnitAddCircle))),
      TuplePairCompatible H Free (tupleFiber q p.1) (tupleFiber r p.2) := by
    filter_upwards [ae_torus_pair_distinct, hleft, hright] with p hp hl hr
    exact ⟨fun a b _ => hp a b, hl, hr⟩
  have he : MeasurePreserving
      (Prod.map (id : (Fin (q.1 + 1) → UnitAddCircle) → _)
        (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm)
      (volume.prod (volume : Measure UnitAddCircle)) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  have hh := he.quasiMeasurePreserving.ae hg
  exact ae_iff.mp hh
private def activeSlotParameterEvent {T : Type*} (E : Set (LevelTuple × T)) :
    Set (TagSlot × T) :=
  {p | ∃ q, p.1 = Sum.inr q ∧ (tagDataTuple q, p.2) ∈ E}
private theorem measurableSet_activeSlotParameterEvent
    {T : Type*} [MeasurableSpace T] (E : Set (LevelTuple × T)) (hE : MeasurableSet E) :
    MeasurableSet (activeSlotParameterEvent E) := by
  let : MeasurableSpace TagData := borel TagData
  let : BorelSpace TagData := ⟨rfl⟩
  have hme : MeasurableEmbedding activeTagSlot :=
    Topology.IsOpenEmbedding.measurableEmbedding (α := TagData) (β := TagSlot)
      Topology.IsOpenEmbedding.inr
  have he : activeSlotParameterEvent E =
      Prod.map activeTagSlot id '' (Prod.map tagDataTuple id ⁻¹' E) := by
    ext p
    constructor
    · rintro ⟨q, hq, hmem⟩
      exact ⟨(q, p.2), hmem, Prod.ext hq.symm rfl⟩
    · rintro ⟨⟨q, t⟩, hmem, rfl⟩
      exact ⟨q, rfl, hmem⟩
  rw [he]
  exact (hme.prodMap MeasurableEmbedding.id).measurableSet_image.mpr
    (hE.preimage (continuous_tagDataTuple.measurable.prodMap measurable_id))
theorem ae_active_slots_avoid_independent_null
    {X Y T : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace C(PathTime, X)] [MeasurableSpace T]
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (τ : Measure LevelTuple) [SFinite τ] (ν : Measure T) [SFinite ν]
    (hτ : meanCodeTuple d P ≪ τ) (E : Set (LevelTuple × T))
    (hzero : (τ.prod ν) E = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ t ∂ν,
      ∀ k q, Γ.val.2 k = Sum.inr q → (tagDataTuple q, t) ∉ E := by
  obtain ⟨E', hEE', hE', hz⟩ := exists_measurable_superset_of_null hzero
  have hsections : ∀ᵐ t ∂ν, τ ((fun q => (q, t)) ⁻¹' E') = 0 := by
    rw [Measure.prod_apply_symm hE'] at hz
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hE')).mp hz
  have hpair (k : ℕ) : ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod ν),
      (p.1.val.2 k, p.2) ∉ activeSlotParameterEvent E' := by
    have hm : MeasurableSet {p : BasePathCode d × T |
        (p.1.val.2 k, p.2) ∉ activeSlotParameterEvent E'} :=
      (measurableSet_activeSlotParameterEvent E' hE').compl.preimage
        (((measurable_pi_apply k).comp (measurable_snd.comp
          (measurable_subtype_coe.comp measurable_fst))).prodMk measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    have hreverse : ∀ᵐ t ∂ν, ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        (Γ.val.2 k, t) ∉ activeSlotParameterEvent E' := by
      filter_upwards [hsections] with t ht
      filter_upwards [ae_active_slots_avoid d P τ hτ
        ((fun q => (q, t)) ⁻¹' E')
        (hE'.preimage (measurable_id.prodMk measurable_const)) ht] with Γ hΓ
      rintro ⟨q, hq, hqt⟩
      exact hΓ k q hq hqt
    exact (Measure.ae_ae_comm hm).mpr hreverse
  have hall := ae_all_iff.mpr hpair
  have hfull : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ t ∂ν,
      ∀ k, (Γ.val.2 k, t) ∉ activeSlotParameterEvent E' :=
    Measure.ae_ae_of_ae_prod hall
  filter_upwards [hfull] with Γ hΓ
  filter_upwards [hΓ] with t ht
  intro k q hq hmem
  exact ht k ⟨q, hq, hEE' hmem⟩
theorem ae_tag_contacts_singleton_at_independent_level
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (hH : ∀ i, IsClosed (d.levels i))
    (Free : Set X) (hP : OrderedLevelNullCompatibility d.levels Free)
    (hunique : ∀ x ∈ Free, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    [SFinite (tupleReference ω)] (hτ : meanCodeTuple d P ≪ tupleReference ω) (i : ℕ) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ k q, Γ.val.2 k = Sum.inr q → ∀ t,
        tagLeft (Sum.inr q) < t → t < tagRight (Sum.inr q) →
        Γ.val.1 t ∈ Free → (θ, Γ.val.1 t) ∈ d.levels i →
        ¬ (connectedComponentIn {x | (θ, x) ∈ d.levels i} (Γ.val.1 t)).Nontrivial := by
  have hg := ae_active_slots_avoid_independent_null d P (tupleReference ω) volume hτ
    {p | ¬ TuplePairCompatible d.levels Free p.1 (singleLevelTuple i p.2)}
    (tupleReference_single_level_incompatible_null d.levels Free hP ω i)
  filter_upwards [hg] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  intro k q hq t hl hr hx hlevel
  have hcompat : TuplePairCompatible d.levels Free (tagDataTuple q) (singleLevelTuple i θ) :=
    not_not.mp (hθ k q hq)
  exact active_tag_singleton_at_compatible_level d.levels hH Free Γ.val.1 q
    (hq ▸ (Γ.property.1.2.1 k).1) (hq ▸ (Γ.property.1.2.1 k).2.1)
    t hl hr hx (hunique _ hx) i θ hlevel hcompat
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeRealBandTagNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem ae_code_real_level_singleton_on_tags
    (d : PathCodeData Sphere Sphere) (hH : ∀ i, IsClosed (d.levels i))
    (Free : Set Sphere) (hP : OrderedLevelNullCompatibility d.levels Free)
    (hunique : ∀ x ∈ Free, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    [SFinite (tupleReference ω)] (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (i : ℕ) (f : Sphere → ℝ)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ k t, t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) →
        Γ.val.1 t ∈ Free → (Γ.val.1 t, θ) ∈ circleBandGraph d.quotientDomain f →
        ¬ (connectedComponentIn {x | (x, θ) ∈ circleBandGraph d.quotientDomain f}
          (Γ.val.1 t)).Nontrivial := by
  filter_upwards [ae_tag_contacts_singleton_at_independent_level d hH Free hP hunique
    P ω hτ i] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  intro k t ht hx hxt
  cases hslot : Γ.val.2 k with
  | inl u =>
      have hn : ¬ tagLeft (Sum.inl u) < t := not_lt_of_ge le_top
      exact (hn (hslot ▸ ht.1)).elim
  | inr q =>
      have hs : {x | (θ, x) ∈ d.levels i} =
          {x | (x, θ) ∈ circleBandGraph d.quotientDomain f} := by
        ext x
        exact hlevel θ x
      have h := hθ k q hslot t (hslot ▸ ht.1) (hslot ▸ ht.2) hx
        ((hlevel θ _).mpr hxt)
      simpa only [hs] using h
theorem ae_code_real_band_tag_trace_null
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere)
    (hG : IsOpen d.physicalDomain) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hTD : IsTotallyDisconnected d.quotientDomainᶜ)
    (hbad : ∀ p ∈ d.physicalDomainᶜ, π p ∈ d.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ d.quotientDomainᶜ)
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support m => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤ m z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, m z = 0)
    (hH : ∀ i, IsClosed (d.levels i))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (i : ℕ)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume (realBoundaryTrace d.quotientDomain f ''
        (Γ.val.1 '' Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩
          (d.quotientDomainᶜ \ Flags))) = 0 := by
  let Free := d.quotientDomainᶜ \ Flags
  let a := realBoundaryTrace d.quotientDomain f
  have htrace : ∀ x ∈ Free, ∀ t,
      (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain f) ↔ t = a x := by
    intro x hx
    apply real_band_fiber_eq_trace_of_zero_width hM (by rw [hdense.closure_eq]; exact mem_univ x)
    exact ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp ((hband x hx.1).trans_eq (hmFree x hx)))
  obtain ⟨S, V, _, hSc, hcover, hV⟩ := countable_narrow_real_band_cover_closure
    (F := Free \ {π OnePoint.infty}) hM isClosed_singleton.isOpen_compl
    (fun _ hx => hx.2) (fun x hx t ht => (htrace x hx.1 t).mp ht)
  let : Countable S := hSc.to_subtype
  have hgood := ae_code_real_level_singleton_on_tags d hH Free hP hunique P ω hτ i f hlevel
  have hlocal : ∀ x : S, ∀ k : ℕ, ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume ((a ∘ Γ.val.1) ''
        ((Γ.val.1 ⁻¹' Free) ∩ (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩
          Γ.val.1 ⁻¹' V x.val))) = 0 := by
    intro x k
    have hx := hV x.val x.property
    apply ae_parameter_real_band_tag_null_trace hsard hsch hG hU hdense π hπ
      hclosed hsurj hr d.domainEquiv d.basePoint he hTD hbad hx.1
      (fun h => (hx.2.2.1 h) (mem_singleton _)) hFlags hM hf hv henergy P
      (codePath d) (measurable_codePath d) (codePathLaw d P) rfl
      (Eventually.of_forall fun Γ => Γ.property.1.1) ρ hρ
      ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2 m hm hweight hvisits
      (fun z hz => hband z (hFlagsB hz)) hmFree
      (fun Γ => Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)))
      (fun _ => isOpen_Ioo) a (fun z hz => htrace z hz.1) hx.2.2.2
    filter_upwards [hgood] with Γ hΓ
    filter_upwards [hΓ] with θ hθ
    exact fun t ht => hθ k t ht
  have hall : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ x : S, ∀ k : ℕ,
      volume ((a ∘ Γ.val.1) ''
        ((Γ.val.1 ⁻¹' Free) ∩ (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩
          Γ.val.1 ⁻¹' V x.val))) = 0 :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr (hlocal x)
  filter_upwards [hall] with Γ hΓ
  intro k
  apply measure_mono_null (t := {a (π OnePoint.infty)} ∪ ⋃ x : S,
    (a ∘ Γ.val.1) '' ((Γ.val.1 ⁻¹' Free) ∩
      (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩ Γ.val.1 ⁻¹' V x.val)))
  · rintro _ ⟨y, ⟨⟨t, ht, rfl⟩, hy⟩, rfl⟩
    by_cases heq : Γ.val.1 t = π OnePoint.infty
    · exact Or.inl (by simpa only [heq] using mem_singleton (a (π OnePoint.infty)))
    · obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hcover ⟨hy, heq⟩)
      exact Or.inr (mem_iUnion.mpr ⟨⟨x, hx⟩, t, ⟨hy, ht, htx⟩, rfl⟩)
  · exact measure_union_null (measure_singleton _) (measure_iUnion_null fun x => hΓ x k)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TaggedNullTrace ===
section
open Set MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem tagged_free_trace_null
    {X : Type*} [TopologicalSpace X] (B Free : Set X) (hFree : Free ⊆ B)
    (Γ : TaggedPath X) (w : X → UnitAddCircle)
    (hresidual : volume (w '' (Γ.1 '' residualTimes B Γ ∩ Free)) = 0)
    (htags : ∀ k, volume (w ''
      (Γ.1 '' Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k)) ∩ Free)) = 0) :
    volume (w '' (range Γ.1 ∩ Free)) = 0 := by
  apply measure_mono_null (t := (w '' (Γ.1 '' residualTimes B Γ ∩ Free)) ∪
    ⋃ k, w '' (Γ.1 '' Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k)) ∩ Free))
  · rintro _ ⟨x, ⟨⟨t, rfl⟩, hx⟩, rfl⟩
    by_cases ht : ∃ k, t ∈ Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k))
    · obtain ⟨k, hk⟩ := ht
      exact Or.inr (mem_iUnion.mpr ⟨k, Γ.1 t, ⟨⟨t, hk, rfl⟩, hx⟩, rfl⟩)
    · apply Or.inl
      refine ⟨Γ.1 t, ⟨⟨t, ?_, rfl⟩, hx⟩, rfl⟩
      rw [residualTimes_eq]
      exact ⟨hFree hx, fun h => ht (mem_iUnion.mp h)⟩
  · exact measure_union_null hresidual (measure_iUnion_null htags)
theorem free_level_incidence_null_of_trace
    {X T : Type*} [TopologicalSpace X] [MeasurableSpace T]
    (ν : Measure T) (γ : C(PathTime, X)) (Free : Set X) (w : X → T)
    (H : Set (T × X)) (hlevel : ∀ x ∈ Free, ∀ t, (t, x) ∈ H → w x = t)
    (htrace : ν (w '' (range γ ∩ Free)) = 0) :
    ν {t | ∃ x ∈ range γ ∩ Free, (t, x) ∈ H} = 0 := by
  apply measure_mono_null _ htrace
  rintro t ⟨x, hx, hxt⟩
  exact ⟨x, hx, hlevel x hx.2 t hxt⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CodeFreeTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_code_free_level_incidence_null
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) (i : ℕ)
    (Free : Set X) (hFree : Free ⊆ d.dust) (w : X → UnitAddCircle)
    (htrace : ∀ x ∈ Free, ∀ t, (t, x) ∈ d.levels i ↔ w x = t)
    (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdelete : ∀ n, Disjoint Free (d.flagDeletions n : Set X))
    (htags : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume (w '' (Γ.val.1 '' Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩ Free)) = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {t | ∃ x ∈ range Γ.val.1 ∩ Free, (t, x) ∈ d.levels i} = 0 := by
  filter_upwards [ae_code_level_envelope_null d P i hm hweight hvisits hcover, htags]
    with Γ hres htag
  have hresidual : volume (w '' (Γ.val.1 '' residualTimes d.dust Γ.val ∩ Free)) = 0 := by
    apply measure_mono_null (t := ⋂ n, {t | (Γ.val, t) ∈
      residualIncidence d.dust univ (d.levels i) (d.flagDeletions n)}) _ hres
    rintro _ ⟨x, ⟨⟨s, hs, rfl⟩, hx⟩, rfl⟩
    exact mem_iInter.mpr fun n => ⟨s, hs, mem_univ _,
      (htrace _ hx _).mpr rfl, fun hp => disjoint_left.mp (hdelete n) hx hp⟩
  exact free_level_incidence_null_of_trace volume Γ.val.1 Free w (d.levels i)
    (fun x hx t ht => (htrace x hx t).mp ht)
    (tagged_free_trace_null d.dust Free hFree Γ.val w hresidual htag)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CodeRealFreeTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem ae_code_real_free_level_incidence_null
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), volume
      {θ | ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i} = 0 := by
  let Free := d.quotientDomainᶜ \ Flags
  let w : Sphere → UnitAddCircle := fun x => (realBoundaryTrace d.quotientDomain f x : UnitAddCircle)
  have hzero (x : Sphere) (hx : x ∈ Free) :
      limsup f (𝓝[d.quotientDomain] x) - liminf f (𝓝[d.quotientDomain] x) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp ((hband x hx.1).trans_eq (hmFree x hx)))
  have htrace : ∀ x ∈ Free, ∀ t, (t, x) ∈ d.levels i ↔ w x = t := by
    intro x hx t
    rw [hlevel]
    exact circleBandGraph_of_trace hM (by rw [hdense.closure_eq]; exact mem_univ x)
      (tendsto_boundaryTrace_of_zero_band hM
        (by rw [hdense.closure_eq]; exact mem_univ x) (hzero x hx))
  have htags := ae_code_real_band_tag_trace_null hsard hsch d hG hU hdense π hπ
    hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy P ρ hρ hocc hρ2
    (d.levelWeights i) hm hweight hvisits hband hmFree hH hP hunique ω hτ i hlevel
  apply ae_code_free_level_incidence_null d P i Free
    (fun x hx => hdust.symm ▸ hx.1) w htrace hm hweight hvisits hcover
    (fun n => disjoint_left.mpr fun x hx hp => hx.2 (hdeletions n hp))
  filter_upwards [htags] with Γ hΓ
  intro k
  simpa only [w, image_image, Function.comp_def] using volume_addCircle_image_eq_zero (hΓ k)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MeanSmoothPhysicalCount ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem mean_smooth_physical_chart_circle_count_le
    (hcoarea : PlanarLipschitzFiberCoarea)
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A D : Set ℂ} (hA : IsCompact A)
    (hAG : MapsTo φ A G) (hAD : A ⊆ D) (hD : IsOpen D)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (K : Set C(PathTime, X)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K)
    (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t in Ico (0 : ℝ) 1, ∫⁻ γ : K,
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}))
        γ.val ∂(η : Measure K)) ≤
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖
        ∂meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) := by
  have hφA := (hA.image hφ).measurableSet
  let g : Y → ℝ≥0∞ := (φ '' A).indicator (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖)
  have hg : Measurable g :=
    (((measurable_fderiv ℝ f).norm.ennreal_ofReal).comp hjm).indicator hφA
  have hcount := measurable_compact_chart_circle_count (π ∘ φ) (hπ.comp hφ) hA f
    (hf.continuousOn.mono hAD) K hK
  have hm : Measurable (fun p : K × ℝ =>
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (p.2 : UnitAddCircle)}))
        p.1.val) := hcount.comp (measurable_fst.prodMk
          ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp measurable_snd))
  have hp (γ : K) : (∫⁻ t in Ico (0 : ℝ) 1,
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)})) γ.val) ≤
      (B : ℝ≥0∞) * ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ.val := by
    rw [show (∫⁻ y, g y ∂physicalOccupationCode e y₀ γ.val) =
      ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖ ∂physicalOccupationCode e y₀ γ.val
      from lintegral_indicator hφA _, physicalOccupationCode_eq e y₀ ⟨γ.val, hfinite γ.val γ.property⟩]
    exact smooth_physical_chart_circle_count_le hcoarea e hU y₀ π hπ he φ hφ hA.measurableSet
      hφA hAG hAD hD j hjm hj B hB ⟨γ.val, hfinite γ.val γ.property⟩ hf
  have hmean : (∫⁻ γ : K, ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ.val ∂(η : Measure K)) =
      ∫⁻ y, g y ∂meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) := by
    rw [← lintegral_physicalOccupationCode e hU y₀ (η.map measurable_subtype_coe.aemeasurable) g hg,
      ProbabilityMeasure.toMeasure_map, lintegral_map]
    · exact (Measure.measurable_lintegral hg).comp (measurable_physicalOccupationCode e hU y₀)
    · exact measurable_subtype_coe
  calc
    _ = ∫⁻ γ : K, ∫⁻ t in Ico (0 : ℝ) 1,
        pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}))
          γ.val ∂volume ∂(η : Measure K) :=
      lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ γ : K, (B : ℝ≥0∞) * ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ.val
        ∂(η : Measure K) := lintegral_mono hp
    _ = (B : ℝ≥0∞) * ∫⁻ y, g y ∂meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, hmean]
    _ = _ := by rw [show g = (φ '' A).indicator
      (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖) from rfl, lintegral_indicator hφA]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanSigmaCompactPhysicalCount ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem mean_sigmaCompact_physical_chart_circle_count_le
    (hcoarea : PlanarLipschitzFiberCoarea)
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A D : Set ℂ} (hA : IsSigmaCompact A)
    (hAG : MapsTo φ A G) (hAD : A ⊆ D) (hD : IsOpen D)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (μ : ProbabilityMeasure C(PathTime, X))
    (hfinite : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), physicalDomainLength e y₀ γ < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t in Ico (0 : ℝ) 1, ∫⁻ γ : C(PathTime, X),
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}))
        γ ∂(μ : Measure C(PathTime, X))) ≤
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖
        ∂meanPhysicalOccupation e y₀ μ := by
  have hAm : MeasurableSet A := by
    obtain ⟨K, hK, hcov⟩ := hA
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hφA : MeasurableSet (φ '' A) := by
    obtain ⟨K, hK, hcov⟩ := hA.image hφ
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  let g : Y → ℝ≥0∞ := (φ '' A).indicator (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖)
  have hg : Measurable g :=
    (((measurable_fderiv ℝ f).norm.ennreal_ofReal).comp hjm).indicator hφA
  have hcount := measurable_sigmaCompact_chart_circle_count (π ∘ φ) (hπ.comp hφ) hA f
    (hf.continuousOn.mono hAD)
  have hm : Measurable (fun p : C(PathTime, X) × ℝ =>
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (p.2 : UnitAddCircle)}))
        p.1) := hcount.comp (measurable_fst.prodMk
          ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp measurable_snd))
  have hp : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), (∫⁻ t in Ico (0 : ℝ) 1,
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)})) γ) ≤
      (B : ℝ≥0∞) * ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ := by
    filter_upwards [hfinite] with γ hγ
    rw [show (∫⁻ y, g y ∂physicalOccupationCode e y₀ γ) =
      ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖ ∂physicalOccupationCode e y₀ γ
      from lintegral_indicator hφA _, physicalOccupationCode_eq e y₀ ⟨γ, hγ⟩]
    exact smooth_physical_chart_circle_count_le hcoarea e hU y₀ π hπ he φ hφ hAm
      hφA hAG hAD hD j hjm hj B hB ⟨γ, hγ⟩ hf
  calc
    _ = ∫⁻ γ : C(PathTime, X), ∫⁻ t in Ico (0 : ℝ) 1,
        pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}))
          γ ∂volume ∂(μ : Measure C(PathTime, X)) :=
      lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ γ : C(PathTime, X), (B : ℝ≥0∞) * ∫⁻ y, g y ∂physicalOccupationCode e y₀ γ
        ∂(μ : Measure C(PathTime, X)) := lintegral_mono_ae hp
    _ = (B : ℝ≥0∞) * ∫⁻ y, g y ∂meanPhysicalOccupation e y₀ μ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_physicalOccupationCode e hU y₀ μ g hg]
    _ = _ := by rw [show g = (φ '' A).indicator
      (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖) from rfl, lintegral_indicator hφA]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FiniteRealChartIntersections ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem mean_real_chart_circle_count_finite
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {A D K : Set ℂ} (hA : IsSigmaCompact A) (hK : IsCompact K) (hAK : A ⊆ K)
    (hAG : ∀ z ∈ A, (z : Sphere) ∈ G) (hAD : A ⊆ D) (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (henergy : (∫⁻ z in D, ENNReal.ofReal ‖fderiv ℝ f z‖ ^ 2) < ∞)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hfinite : ∀ᵐ γ ∂(μ : Measure _), physicalDomainLength e y₀ γ < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻ t : UnitAddCircle, ∫⁻ γ,
      pathImageCount ((fun z : ℂ => π (z : Sphere)) '' (A ∩ {z | (f z : UnitAddCircle) = t}))
        γ ∂(μ : Measure _)) < ∞ := by
  obtain ⟨B, hB⟩ := finiteCoord_lipschitz_on_compact_chart hK
  have hAm : MeasurableSet A := by
    obtain ⟨Q, hQ, hcov⟩ := hA
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hQ n).measurableSet
  have hcoeA : MeasurableSet (((↑) : ℂ → Sphere) '' A) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hAm
  let k : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ f z‖
  let g := localizedSphericalChartWeight B A k
  have hk : Measurable k := (measurable_fderiv ℝ f).norm.ennreal_ofReal
  have hg : Measurable g := measurable_localizedSphericalChartWeight B hAm hk
  have hg2 : (∫⁻ y, g y ^ 2 ∂sphericalArea) < ∞ :=
    localizedSphericalChartWeight_square_finite B hAm hk
      ((lintegral_mono_set hAD).trans_lt henergy)
  have hcost : (∫⁻ y, g y ∂meanPhysicalOccupation e y₀ μ) < ∞ := by
    rw [← lintegral_physicalOccupationCode e hU y₀ μ g hg]
    exact (lintegral_physical_cost_le_square_norms e hU y₀ μ sphericalArea ρ g hρ hg hocc).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hρ2.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg2.ne))
  have hbound := mean_sigmaCompact_physical_chart_circle_count_le hcoarea e hU y₀ π hπ he
    ((↑) : ℂ → Sphere) OnePoint.continuous_coe hA hAG hAD hD finiteCoord
    measurable_finiteCoord (fun z _ => finiteCoord_coe z) B (hB.mono (image_mono hAK))
    μ hfinite hf
  have hi : (∫⁻ t in Ico (0 : ℝ) 1, ∫⁻ γ,
      pathImageCount ((fun z : ℂ => π (z : Sphere)) ''
        (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)})) γ ∂(μ : Measure _)) < ∞ := by
    apply hbound.trans_lt
    simpa only [g, localizedSphericalChartWeight, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_indicator hcoeA] using hcost
  have hc := measurable_sigmaCompact_chart_circle_count
    (fun z : ℂ => π (z : Sphere)) (hπ.comp OnePoint.continuous_coe) hA f
      (hf.continuousOn.mono hAD)
  have hm := (hc.comp measurable_swap).lintegral_prod_right' (ν := (μ : Measure _))
  have heq := (AddCircle.measurePreserving_mk (1 : ℝ) 0).lintegral_comp hm
  rw [restrict_Ico_eq_restrict_Ioc] at hi
  simp only [zero_add] at heq
  dsimp only [Function.comp_def, Prod.swap] at heq
  exact heq ▸ hi
theorem ae_real_chart_circle_count_finite
    (π : Sphere → Sphere) (hπ : Continuous π) {A : Set ℂ} (hA : IsSigmaCompact A)
    (f : ℂ → ℝ) (hf : ContinuousOn f A)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hmean : (∫⁻ t : UnitAddCircle, ∫⁻ γ,
      pathImageCount ((fun z : ℂ => π (z : Sphere)) '' (A ∩ {z | (f z : UnitAddCircle) = t}))
        γ ∂(μ : Measure _)) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount ((fun z : ℂ => π (z : Sphere)) '' (A ∩ {z | (f z : UnitAddCircle) = t})) γ < ∞ := by
  have hc := measurable_sigmaCompact_chart_circle_count
    (fun z : ℂ => π (z : Sphere)) (hπ.comp OnePoint.continuous_coe) hA f hf
  have hm := (hc.comp measurable_swap).lintegral_prod_right' (ν := (μ : Measure _))
  have hg : ∀ᵐ t : UnitAddCircle ∂volume, ∀ᵐ γ ∂(μ : Measure _),
      pathImageCount ((fun z : ℂ => π (z : Sphere)) '' (A ∩ {z | (f z : UnitAddCircle) = t})) γ < ∞ := by
    filter_upwards [ae_lt_top hm hmean.ne] with t ht
    exact ae_lt_top (hc.comp (measurable_id.prodMk measurable_const)) ht.ne
  have hmeas : MeasurableSet {p : C(PathTime, Sphere) × UnitAddCircle |
      pathImageCount ((fun z : ℂ => π (z : Sphere)) ''
        (A ∩ {z | (f z : UnitAddCircle) = p.2})) p.1 < ∞} :=
    measurableSet_lt hc measurable_const
  exact (Measure.ae_ae_comm hmeas).mpr hg
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Selection.RealDomainIntersections ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem real_domain_nonzero_level_subset
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U)
    (π : Sphere → Sphere) (he : ∀ y : G, (e y).val = π y.val)
    (f : Sphere → ℝ) (hf : ContinuousOn f U) {K : Set ℂ}
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ G → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ G → f (π OnePoint.infty) = 0)
    {t : UnitAddCircle} (ht0 : t ≠ 0) :
    U ∩ {x | (x, t) ∈ circleBandGraph U f} ⊆
      (fun z : ℂ => π (z : Sphere)) ''
        ((K ∩ ((↑) : ℂ → Sphere) ⁻¹' G) ∩
          {z | (f (π (z : Sphere)) : UnitAddCircle) = t}) := by
  intro x hx
  let y := e.symm ⟨x, hx.1⟩
  have hy : π y.val = x := by rw [← he y]; exact congrArg Subtype.val (e.apply_symm_apply _)
  have hft : (f x : UnitAddCircle) = t := (circleBandGraph_on_open hU hf hx.1).mp hx.2
  cases hp : y.val using OnePoint.rec with
  | infty =>
      have hz : f x = 0 := by rw [← hy, hp]; exact hinfty (hp ▸ y.property)
      exact (ht0 (by simpa only [hz, AddCircle.coe_zero] using hft.symm)).elim
  | coe z =>
      have hzG : (z : Sphere) ∈ G := hp ▸ y.property
      have hzK : z ∈ K := by
        by_contra hn
        have hz : f x = 0 := by rw [← hy, hp]; exact hzero z hzG hn
        exact ht0 (by simpa only [hz, AddCircle.coe_zero] using hft.symm)
      refine ⟨z, ⟨⟨hzK, hzG⟩, ?_⟩, ?_⟩
      · change (f (π (z : Sphere)) : UnitAddCircle) = t
        rwa [← hp, hy]
      · change π (z : Sphere) = x
        rw [← hp, hy]
theorem ae_real_domain_circle_count_finite
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (hG : IsOpen G) (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (f : Sphere → ℝ) (hf : ContinuousOn f U)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' G))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ G → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ G → f (π OnePoint.infty) = 0)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hfinite : ∀ᵐ γ ∂(μ : Measure _), physicalDomainLength e y₀ γ < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount (U ∩ {x | (x, t) ∈ circleBandGraph U f}) γ < ∞ := by
  let O := ((↑) : ℂ → Sphere) ⁻¹' G
  let A := K ∩ O
  let v : ℂ → ℝ := fun z => f (π (z : Sphere))
  have hO : IsOpen O := hG.preimage OnePoint.continuous_coe
  have hσ : IsSigmaCompact A := by
    let : LocallyCompactSpace O := hO.locallyCompactSpace
    have hσO : IsSigmaCompact O := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    obtain ⟨Q, hQ, hcov⟩ := hσO
    refine ⟨fun n => K ∩ Q n, fun n => (hQ n).inter_left hK.isClosed, ?_⟩
    rw [← inter_iUnion, hcov]
  have hm := mean_real_chart_circle_count_finite hcoarea e hU y₀ π hπ he hσ hK
    inter_subset_left (fun _ hz => hz.2) inter_subset_right hO hv henergy μ hfinite ρ hρ hocc hρ2
  have ha := ae_real_chart_circle_count_finite π hπ hσ v
    (hv.continuousOn.mono inter_subset_right) μ hm
  have hz : (volume : Measure UnitAddCircle) {0} = 0 := by
    simpa only [image_singleton, AddCircle.coe_zero] using
      (volume_addCircle_image_eq_zero (show (volume : Measure ℝ) {0} = 0 from measure_singleton 0))
  have ha0 : ∀ᵐ t : UnitAddCircle ∂volume, t ≠ 0 :=
    ae_iff.mpr (by simpa only [not_not, ofPred_eq_eq_singleton] using hz)
  filter_upwards [ha] with γ hγ
  filter_upwards [hγ, ha0] with t ht ht0
  have hsub := real_domain_nonzero_level_subset e hU π he f hf hzero hinfty ht0
  exact (pathImageCount_mono_target hsub γ).trans_lt ht
theorem mean_real_domain_circle_count_finite
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (hG : IsOpen G) (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (f : Sphere → ℝ) (hf : ContinuousOn f U)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' G))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ G → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ G → f (π OnePoint.infty) = 0)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hfinite : ∀ᵐ γ ∂(μ : Measure _), physicalDomainLength e y₀ γ < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻ t : UnitAddCircle, ∫⁻ γ,
      pathImageCount (U ∩ {x | (x, t) ∈ circleBandGraph U f}) γ ∂(μ : Measure _)) < ∞ := by
  let O := ((↑) : ℂ → Sphere) ⁻¹' G
  let A := K ∩ O
  let v : ℂ → ℝ := fun z => f (π (z : Sphere))
  have hO : IsOpen O := hG.preimage OnePoint.continuous_coe
  have hσ : IsSigmaCompact A := by
    let : LocallyCompactSpace O := hO.locallyCompactSpace
    have hσO : IsSigmaCompact O := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    obtain ⟨Q, hQ, hcov⟩ := hσO
    refine ⟨fun n => K ∩ Q n, fun n => (hQ n).inter_left hK.isClosed, ?_⟩
    rw [← inter_iUnion, hcov]
  have hm := mean_real_chart_circle_count_finite hcoarea e hU y₀ π hπ he hσ hK
    inter_subset_left (fun _ hz => hz.2) inter_subset_right hO hv henergy μ hfinite ρ hρ hocc hρ2
  have hz : (volume : Measure UnitAddCircle) {0} = 0 := by
    simpa only [image_singleton, AddCircle.coe_zero] using
      (volume_addCircle_image_eq_zero (show (volume : Measure ℝ) {0} = 0 from measure_singleton 0))
  have ha0 : ∀ᵐ t : UnitAddCircle ∂volume, t ≠ 0 :=
    ae_iff.mpr (by simpa only [not_not, ofPred_eq_eq_singleton] using hz)
  apply (show (∫⁻ t : UnitAddCircle, ∫⁻ γ,
      pathImageCount (U ∩ {x | (x, t) ∈ circleBandGraph U f}) γ ∂(μ : Measure _)) ≤
      (∫⁻ t : UnitAddCircle, ∫⁻ γ,
        pathImageCount ((fun z : ℂ => π (z : Sphere)) ''
          (A ∩ {z | (v z : UnitAddCircle) = t})) γ ∂(μ : Measure _)) from ?_).trans_lt hm
  apply lintegral_mono_ae
  filter_upwards [ha0] with t ht0
  apply lintegral_mono
  intro γ
  exact pathImageCount_mono_target
    (real_domain_nonzero_level_subset e hU π he f hf hzero hinfty ht0) γ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodeRealMeanIntersections ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem mean_code_real_level_intersections_finite
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ d.physicalDomain → f (π OnePoint.infty) = 0)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    (∫⁻ θ : UnitAddCircle, ∫⁻ Γ : BasePathCode d,
      pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1 ∂(P : Measure _)) < ∞ := by
  have hfree := ae_code_real_free_level_incidence_null hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy P ρ hρ hocc hρ2
    i hm hweight hvisits hband hmFree hcover hdeletions hH hP hunique ω hτ hlevel
  have hfinite : ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, Sphere)),
      physicalDomainLength d.domainEquiv d.basePoint γ < ∞ := by
    change ∀ᵐ γ ∂(P : Measure (BasePathCode d)).map (codePath d), _
    apply (ae_map_iff (measurable_codePath d).aemeasurable
      (measurableSet_finitePhysicalDomainLength d.domainEquiv hU d.basePoint)).mpr
    exact Eventually.of_forall fun Γ => Γ.property.1.1
  have hdom := mean_real_domain_circle_count_finite hcoarea hG d.domainEquiv hU d.basePoint π hπ he
    f hf hv henergy hK hzero hinfty (codePathLaw d P) hfinite ρ hρ
    ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2
  have hvol : ∀ x ∈ Flags, volume {θ : UnitAddCircle | (θ, x) ∈ d.levels i} ≤ d.levelWeights i x := by
    intro x hx
    have heq : {θ : UnitAddCircle | (θ, x) ∈ d.levels i} =
        {θ : UnitAddCircle | (x, θ) ∈ circleBandGraph d.quotientDomain f} :=
      Set.ext fun θ => hlevel θ x
    rw [heq]
    exact (volume_circleBandGraph_incidence_le_budget hM
      (by rw [hdense.closure_eq]; exact mem_univ x) le_rfl).trans (hband x (hFlagsB hx))
  have hflag := mean_flag_intersection_count_finite_of_support (hH i) Flags hFlags
    (d.levelWeights i) hvol (codePathLaw d P) hm hweight hvisits
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hfree' : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (codePath d Γ) ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
    filter_upwards [hfree] with Γ hΓ
    exact ae_iff.mpr (by simpa only [not_not, codePath] using hΓ)
  have hb := mean_parameter_level_count_le_of_no_free_hits (hH i)
    d.quotientDomain Flags hσU hFlags P (codePath d) (measurable_codePath d) hfree'
  have hDmeas := measurable_sigmaCompact_restricted_relation_path_count hσU
    ((hH i).preimage continuous_swap)
  have hFmeas := measurable_flag_intersection_count (hH i) Flags hFlags
  have hdint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hDmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  have hfint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hFmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  apply hb.trans_lt
  apply ENNReal.add_lt_top.mpr
  constructor
  · simp_rw [hdint]
    simpa only [hlevel] using hdom
  · simpa only [hfint] using hflag
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodeRealGenericLevels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem code_real_generic_levels
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ d.physicalDomain → f (π OnePoint.infty) = 0)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  have hmean := mean_code_real_level_intersections_finite hcoarea hsard hsch d
    hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy
    hK hzero hinfty P ρ hρ hocc hρ2 i hm hweight hvisits hband hmFree hcover hdeletions
    hH hP hunique ω hτ hlevel
  have hfree := ae_code_real_free_level_incidence_null hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy P ρ hρ hocc hρ2
    i hm hweight hvisits hband hmFree hcover hdeletions hH hP hunique ω hτ hlevel
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hfree' : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (codePath d Γ) ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
    filter_upwards [hfree] with Γ hΓ
    exact ae_iff.mpr (by simpa only [not_not, codePath] using hΓ)
  have hdisj : Disjoint d.quotientDomain Flags :=
    disjoint_left.mpr fun x hx hxf => hFlagsB hxf hx
  simpa only [codePath] using ae_level_parameter_free_avoidance (hH i)
    d.quotientDomain Flags hσU hFlags hdisj P (codePath d) (measurable_codePath d) hfree' hmean
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RankedTupleCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩
variable {X : Type*} [TopologicalSpace X]
public def RankedLevelNullCompatibility {L : Type*} [LT L] (rank : ℕ → L) (H : ℕ → Set (UnitAddCircle × X)) (F : Set X) : Prop :=
  ∀ (j n : ℕ) (l : Fin n → ℕ), (∀ k, rank (l k) < rank j) →
    ((volume : Measure UnitAddCircle).prod
      (volume : Measure (Fin n → UnitAddCircle)))
      (freeComponentFailure F (levelRelation H j) (levelRelation H) l) = 0
theorem ae_ranked_finite_tuple_ordered_compatibility
    {L : Type*} [LinearOrder L] (rank : ℕ → L)
    (H : ℕ → Set (UnitAddCircle × X)) (F : Set X)
    (hP : RankedLevelNullCompatibility rank H F) {n m : ℕ}
    (l : Fin n → ℕ) (r : Fin m → ℕ) :
    ∀ᵐ p ∂((volume : Measure (Fin n → UnitAddCircle)).prod
      (volume : Measure (Fin m → UnitAddCircle))),
      ∀ j : Fin m, ∀ A : Finset (Fin n), (∀ k ∈ A, rank (l k) < rank (r j)) →
        ∀ x ∈ F, (p.2 j, x) ∈ H (r j) →
          ¬ (connectedComponentIn (⋃ k ∈ A, {y | (p.1 k, y) ∈ H (l k)}) x).Nontrivial := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro A
  by_cases horder : ∀ k ∈ A, rank (l k) < rank (r j)
  · let e : Fin (Fintype.card A) → Fin n := fun k => ((Fintype.equivFin A).symm k).val
    have he : Injective e := Subtype.val_injective.comp (Fintype.equivFin A).symm.injective
    have hp := hP (r j) (Fintype.card A) (l ∘ e) (fun k =>
      horder (e k) ((Fintype.equivFin A).symm k).property)
    have hproj : MeasurePreserving
        (fun p : (Fin n → UnitAddCircle) × (Fin m → UnitAddCircle) => (p.2 j, p.1 ∘ e))
        (volume.prod volume) (volume.prod volume) := by
      exact Measure.measurePreserving_swap.comp
        ((torus_projection_measurePreserving e he).prod
          (measurePreserving_eval (fun _ : Fin m => (volume : Measure UnitAddCircle)) j))
    have hzero := hproj.quasiMeasurePreserving.preimage_null hp
    have hgood : ∀ᵐ p ∂((volume : Measure (Fin n → UnitAddCircle)).prod
        (volume : Measure (Fin m → UnitAddCircle))),
        (p.2 j, p.1 ∘ e) ∉ freeComponentFailure F (levelRelation H (r j))
          (levelRelation H) (l ∘ e) := by
      rw [ae_iff]
      simpa only [Set.preimage, not_not, ofPred_mem_eq] using hzero
    filter_upwards [hgood] with p hp
    intro _ x hx hj hnt
    apply hp
    have hset : {y | (y, p.1 ∘ e) ∈ finiteLevelUnionGraph (levelRelation H) (l ∘ e)} =
        ⋃ k ∈ A, {y | (p.1 k, y) ∈ H (l k)} := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := mem_iUnion.mp hy
        exact mem_iUnion₂.mpr ⟨e k, ((Fintype.equivFin A).symm k).property, hk⟩
      · intro hy
        obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
        refine mem_iUnion.mpr ⟨(Fintype.equivFin A) ⟨k, hk⟩, ?_⟩
        change (p.1 (e ((Fintype.equivFin A) ⟨k, hk⟩)), y) ∈
          H (l (e ((Fintype.equivFin A) ⟨k, hk⟩)))
        simpa only [e, Equiv.symm_apply_apply, mem_ofPred_eq] using hyk
    refine ⟨(x, p.2 j, p.1 ∘ e), ⟨hx, hj, ?_⟩, rfl⟩
    change (connectedComponentIn {y | (y, p.1 ∘ e) ∈
      finiteLevelUnionGraph (levelRelation H) (l ∘ e)} x).Nontrivial
    rwa [hset]
  · exact Eventually.of_forall fun _ h => (horder h).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RankedTuplePairs ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩
variable {X : Type*} [TopologicalSpace X]
public def RankedTuplePairCompatible {L : Type*} [LT L] (rank : ℕ → L) (H : ℕ → Set (UnitAddCircle × X)) (F : Set X)
    (q r : LevelTuple) : Prop :=
  (∀ i j, q.2.1 i = r.2.1 j → q.2.2 i ≠ r.2.2 j) ∧
  (∀ j (A : Finset (Fin (q.1 + 1))), (∀ k ∈ A, rank (q.2.1 k) < rank (r.2.1 j)) →
    ∀ x ∈ F, (r.2.2 j, x) ∈ H (r.2.1 j) →
      ¬ (connectedComponentIn (⋃ k ∈ A, {y | (q.2.2 k, y) ∈ H (q.2.1 k)}) x).Nontrivial) ∧
  (∀ i (A : Finset (Fin (r.1 + 1))), (∀ k ∈ A, rank (r.2.1 k) < rank (q.2.1 i)) →
    ∀ x ∈ F, (q.2.2 i, x) ∈ H (q.2.1 i) →
      ¬ (connectedComponentIn (⋃ k ∈ A, {y | (r.2.2 k, y) ∈ H (r.2.1 k)}) x).Nontrivial)
theorem tupleReference_ranked_pair_incompatible_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L)
    (H : ℕ → Set (UnitAddCircle × X)) (F : Set X)
    (hP : RankedLevelNullCompatibility rank H F) (ω : TupleType → ℝ≥0∞) :
    ((tupleReference ω).prod (tupleReference ω))
      {p | ¬ RankedTuplePairCompatible rank H F p.1 p.2} = 0 := by
  apply tupleReference_product_null
  intro i j
  have hleft := ae_ranked_finite_tuple_ordered_compatibility rank H F hP i.2 j.2
  have hright := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_ranked_finite_tuple_ordered_compatibility rank H F hP j.2 i.2)
  have hall : ∀ᵐ p ∂((volume : Measure (Fin (i.1 + 1) → UnitAddCircle)).prod
      (volume : Measure (Fin (j.1 + 1) → UnitAddCircle))),
      RankedTuplePairCompatible rank H F (tupleFiber i p.1) (tupleFiber j p.2) := by
    filter_upwards [ae_torus_pair_distinct, hleft, hright] with p hp hl hr
    exact ⟨fun a b _ => hp a b, hl, hr⟩
  exact ae_iff.mp hall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RankedTagTopology ===
section
open Set Function
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
theorem tag_impossible_below_ranked_level
    {I : Type*} [LinearOrder I] (rank : ℕ → I)
    (H : ℕ → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (γ : C(PathTime, X)) (q : TagData)
    (hshape : (γ, Sum.inr q) ∈ validTagShape)
    (hcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (t : PathTime) (hl : tagLeft (Sum.inr q) < t) (hr : t < tagRight (Sum.inr q))
    (j : ℕ)
    (hbelow : ∀ k, (q.2.2.1 k, γ t) ∈ H (q.2.1 k) → rank (q.2.1 k) < rank j)
    (hcompat : ∀ A : Finset (Fin (q.1 + 1)), (∀ k ∈ A, rank (q.2.1 k) < rank j) →
      ¬ (connectedComponentIn (⋃ k ∈ A, {x | (q.2.2.1 k, x) ∈ H (q.2.1 k)})
        (γ t)).Nontrivial) : False := by
  let L : Fin (q.1 + 1) → Set X := fun k => {x | (q.2.2.1 k, x) ∈ H (q.2.1 k)}
  let A : Finset (Fin (q.1 + 1)) := Finset.univ.filter (fun k => γ t ∈ L k)
  have hx : γ t ∈ ⋃ k, L k := mem_iUnion.mpr (hcontain t hl hr)
  have hxA : γ t ∈ ⋃ k ∈ A, L k := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, hk⟩
  have he : (⋃ k ∈ (Finset.univ : Finset (Fin (q.1 + 1))),
      ⋃ (_ : γ t ∈ L k), L k) = ⋃ k ∈ A, L k := by
    ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and, A, Finset.mem_filter]
  have hsmall : connectedComponentIn (⋃ k ∈ A, L k) (γ t) = {γ t} :=
    (Set.not_nontrivial_iff.mp (hcompat A (fun k hk =>
      hbelow k (Finset.mem_filter.mp hk).2))).eq_singleton_of_mem (mem_connectedComponentIn hxA)
  have hsingle : connectedComponentIn (⋃ k, L k) (γ t) = {γ t} := by
    have h := component_finite_union_eq_singleton Finset.univ L
      (fun k _ => (hH _).preimage (continuous_const.prodMk continuous_id))
      (by simpa only [Finset.mem_univ, iUnion_true] using hx)
      (by rw [he]; exact hsmall)
    simpa only [Finset.mem_univ, iUnion_true] using h
  have hn := active_tag_nontrivial_component H γ q hshape hcontain t hl hr
  rw [hsingle] at hn
  exact Set.not_nontrivial_singleton hn
theorem incompatible_ranked_tag_pair_at_point
    {I : Type*} [LinearOrder I] (rank : ℕ → I) (hrank : Injective rank)
    (H : ℕ → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (γ δ : C(PathTime, X)) (q r : TagData)
    (hqshape : (γ, Sum.inr q) ∈ validTagShape)
    (hrshape : (δ, Sum.inr r) ∈ validTagShape)
    (hqcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (hrcontain : (δ, Sum.inr r) ∈ tagContainment H)
    (t u : PathTime) (htl : tagLeft (Sum.inr q) < t) (htr : t < tagRight (Sum.inr q))
    (hul : tagLeft (Sum.inr r) < u) (hur : u < tagRight (Sum.inr r))
    (heq : δ u = γ t)
    (hunique : ∀ i a b, (a, γ t) ∈ H i → (b, γ t) ∈ H i → a = b)
    (hcross : ∀ i j, q.2.1 i = r.2.1 j → q.2.2.1 i ≠ r.2.2.1 j)
    (hleft : ∀ j, (r.2.2.1 j, γ t) ∈ H (r.2.1 j) →
      ∀ A : Finset (Fin (q.1 + 1)), (∀ k ∈ A, rank (q.2.1 k) < rank (r.2.1 j)) →
        ¬ (connectedComponentIn (⋃ k ∈ A, {x | (q.2.2.1 k, x) ∈ H (q.2.1 k)})
          (γ t)).Nontrivial)
    (hright : ∀ i, (q.2.2.1 i, δ u) ∈ H (q.2.1 i) →
      ∀ A : Finset (Fin (r.1 + 1)), (∀ k ∈ A, rank (r.2.1 k) < rank (q.2.1 i)) →
        ¬ (connectedComponentIn (⋃ k ∈ A, {x | (r.2.2.1 k, x) ∈ H (r.2.1 k)})
          (δ u)).Nontrivial) : False := by
  let L := Finset.univ.filter (fun i : Fin (q.1 + 1) => (q.2.2.1 i, γ t) ∈ H (q.2.1 i))
  let R := Finset.univ.filter (fun j : Fin (r.1 + 1) => (r.2.2.1 j, γ t) ∈ H (r.2.1 j))
  have hL : L.Nonempty := by
    obtain ⟨i, hi⟩ := hqcontain t htl htr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hR : R.Nonempty := by
    have hr' : ∃ j, (r.2.2.1 j, γ t) ∈ H (r.2.1 j) := by
      simpa only [heq, tagLevelGraph, activeTagLevelGraph, mem_ofPred_eq] using hrcontain u hul hur
    obtain ⟨j, hj⟩ := hr'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmaxi⟩ := L.exists_max_image (rank ∘ q.2.1) hL
  obtain ⟨j, hj, hmaxj⟩ := R.exists_max_image (rank ∘ r.2.1) hR
  have hqi : (q.2.2.1 i, γ t) ∈ H (q.2.1 i) := (Finset.mem_filter.mp hi).2
  have hrj : (r.2.2.1 j, γ t) ∈ H (r.2.1 j) := (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy (rank (q.2.1 i)) (rank (r.2.1 j)) with hlt | he | hgt
  · apply tag_impossible_below_ranked_level rank H hH γ q hqshape hqcontain t htl htr
      (r.2.1 j) _ (hleft j hrj)
    intro k hk
    exact (hmaxi k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)).trans_lt hlt
  · have heq := hrank he
    exact hcross i j heq (hunique (q.2.1 i) _ _ hqi (heq ▸ hrj))
  · apply tag_impossible_below_ranked_level rank H hH δ r hrshape hrcontain u hul hur
      (q.2.1 i) _ (hright i (heq ▸ hqi))
    intro k hk
    have hk' : (r.2.2.1 k, γ t) ∈ H (r.2.1 k) := heq ▸ hk
    exact (hmaxj k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)).trans_lt hgt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RankedIndependentLevel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem active_tag_singleton_at_ranked_level
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (H : ℕ → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (Free : Set X) (γ : C(PathTime, X)) (q : TagData)
    (hshape : (γ, Sum.inr q) ∈ validTagShape)
    (hcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (t : PathTime) (hl : tagLeft (Sum.inr q) < t) (hr : t < tagRight (Sum.inr q))
    (hx : γ t ∈ Free)
    (hunique : ∀ i a b, (a, γ t) ∈ H i → (b, γ t) ∈ H i → a = b)
    (i : ℕ) (θ : UnitAddCircle) (hθ : (θ, γ t) ∈ H i)
    (hc : RankedTuplePairCompatible rank H Free (tagDataTuple q) (singleLevelTuple i θ)) :
    ¬ (connectedComponentIn {x | (θ, x) ∈ H i} (γ t)).Nontrivial := by
  intro hnt
  apply tag_impossible_below_ranked_level rank H hH γ q hshape hcontain t hl hr i
  · intro k hk
    rcases lt_trichotomy (rank (q.2.1 k)) (rank i) with hlt | he | hgt
    · exact hlt
    · have hei := hrank he
      have heq : q.2.2.1 k = θ := hunique i _ _ (hei ▸ hk) hθ
      exact (hc.1 k 0 hei heq).elim
    · have hh := hc.2.2 k (Finset.univ : Finset (Fin 1))
        (fun _ _ => hgt) (γ t) hx hk
      apply False.elim
      have hset : (⋃ k ∈ (Finset.univ : Finset (Fin 1)), {y | (θ, y) ∈ H i}) =
          {y | (θ, y) ∈ H i} := by
        ext y
        constructor
        · intro hy
          obtain ⟨_, _, hy⟩ := mem_iUnion₂.mp hy
          exact hy
        · intro hy
          exact mem_iUnion₂.mpr ⟨0, Finset.mem_univ _, hy⟩
      change ¬ (connectedComponentIn
        (⋃ k ∈ (Finset.univ : Finset (Fin 1)), {y | (θ, y) ∈ H i}) (γ t)).Nontrivial at hh
      rw [hset] at hh
      exact hh hnt
  · intro A hA
    exact hc.2.1 0 A hA (γ t) hx hθ
theorem tupleReference_ranked_single_level_incompatible_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L)
    {X : Type*} [TopologicalSpace X]
    (H : ℕ → Set (UnitAddCircle × X)) (Free : Set X)
    (hP : RankedLevelNullCompatibility rank H Free)
    (ω : TupleType → ℝ≥0∞) (i : ℕ) :
    ((tupleReference ω).prod (volume : Measure UnitAddCircle))
      {p | ¬ RankedTuplePairCompatible rank H Free p.1 (singleLevelTuple i p.2)} = 0 := by
  apply tupleReference_product_right_null
  intro q
  let r : TupleType := ⟨0, fun _ => i⟩
  have hleft := ae_ranked_finite_tuple_ordered_compatibility rank H Free hP q.2 r.2
  have hright := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_ranked_finite_tuple_ordered_compatibility rank H Free hP r.2 q.2)
  have hg : ∀ᵐ p ∂((volume : Measure (Fin (q.1 + 1) → UnitAddCircle)).prod
      (volume : Measure (Fin 1 → UnitAddCircle))),
      RankedTuplePairCompatible rank H Free (tupleFiber q p.1) (tupleFiber r p.2) := by
    filter_upwards [ae_torus_pair_distinct, hleft, hright] with p hp hl hr
    exact ⟨fun a b _ => hp a b, hl, hr⟩
  have he : MeasurePreserving
      (Prod.map (id : (Fin (q.1 + 1) → UnitAddCircle) → _)
        (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm)
      (volume.prod (volume : Measure UnitAddCircle)) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  have hh := he.quasiMeasurePreserving.ae hg
  exact ae_iff.mp hh
theorem ae_ranked_tag_contacts_singleton_at_independent_level
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (hH : ∀ i, IsClosed (d.levels i))
    (Free : Set X) (hP : RankedLevelNullCompatibility rank d.levels Free)
    (hunique : ∀ x ∈ Free, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    [SFinite (tupleReference ω)] (hτ : meanCodeTuple d P ≪ tupleReference ω) (i : ℕ) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ k q, Γ.val.2 k = Sum.inr q → ∀ t,
        tagLeft (Sum.inr q) < t → t < tagRight (Sum.inr q) →
        Γ.val.1 t ∈ Free → (θ, Γ.val.1 t) ∈ d.levels i →
        ¬ (connectedComponentIn {x | (θ, x) ∈ d.levels i} (Γ.val.1 t)).Nontrivial := by
  have hg := ae_active_slots_avoid_independent_null d P (tupleReference ω) volume hτ
    {p | ¬ RankedTuplePairCompatible rank d.levels Free p.1 (singleLevelTuple i p.2)}
    (tupleReference_ranked_single_level_incompatible_null rank d.levels Free hP ω i)
  filter_upwards [hg] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  intro k q hq t hl hr hx hlevel
  have hcompat : RankedTuplePairCompatible rank d.levels Free (tagDataTuple q) (singleLevelTuple i θ) :=
    not_not.mp (hθ k q hq)
  exact active_tag_singleton_at_ranked_level rank hrank d.levels hH Free Γ.val.1 q
    (hq ▸ (Γ.property.1.2.1 k).1) (hq ▸ (Γ.property.1.2.1 k).2.1)
    t hl hr hx (hunique _ hx) i θ hlevel hcompat
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RankedRealCodeLevels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem ranked_ae_code_real_level_singleton_on_tags
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (d : PathCodeData Sphere Sphere) (hH : ∀ i, IsClosed (d.levels i))
    (Free : Set Sphere) (hP : RankedLevelNullCompatibility rank d.levels Free)
    (hunique : ∀ x ∈ Free, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    [SFinite (tupleReference ω)] (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (i : ℕ) (f : Sphere → ℝ)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ k t, t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) →
        Γ.val.1 t ∈ Free → (Γ.val.1 t, θ) ∈ circleBandGraph d.quotientDomain f →
        ¬ (connectedComponentIn {x | (x, θ) ∈ circleBandGraph d.quotientDomain f}
          (Γ.val.1 t)).Nontrivial := by
  filter_upwards [ae_ranked_tag_contacts_singleton_at_independent_level rank hrank d hH Free hP hunique
    P ω hτ i] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  intro k t ht hx hxt
  cases hslot : Γ.val.2 k with
  | inl u =>
      have hn : ¬ tagLeft (Sum.inl u) < t := not_lt_of_ge le_top
      exact (hn (hslot ▸ ht.1)).elim
  | inr q =>
      have hs : {x | (θ, x) ∈ d.levels i} =
          {x | (x, θ) ∈ circleBandGraph d.quotientDomain f} := by
        ext x
        exact hlevel θ x
      have h := hθ k q hslot t (hslot ▸ ht.1) (hslot ▸ ht.2) hx
        ((hlevel θ _).mpr hxt)
      simpa only [hs] using h
theorem ranked_ae_code_real_band_tag_trace_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere)
    (hG : IsOpen d.physicalDomain) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hTD : IsTotallyDisconnected d.quotientDomainᶜ)
    (hbad : ∀ p ∈ d.physicalDomainᶜ, π p ∈ d.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ d.quotientDomainᶜ)
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support m => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤ m z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, m z = 0)
    (hH : ∀ i, IsClosed (d.levels i))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (i : ℕ)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume (realBoundaryTrace d.quotientDomain f ''
        (Γ.val.1 '' Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩
          (d.quotientDomainᶜ \ Flags))) = 0 := by
  let Free := d.quotientDomainᶜ \ Flags
  let a := realBoundaryTrace d.quotientDomain f
  have htrace : ∀ x ∈ Free, ∀ t,
      (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain f) ↔ t = a x := by
    intro x hx
    apply real_band_fiber_eq_trace_of_zero_width hM (by rw [hdense.closure_eq]; exact mem_univ x)
    exact ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp ((hband x hx.1).trans_eq (hmFree x hx)))
  obtain ⟨S, V, _, hSc, hcover, hV⟩ := countable_narrow_real_band_cover_closure
    (F := Free \ {π OnePoint.infty}) hM isClosed_singleton.isOpen_compl
    (fun _ hx => hx.2) (fun x hx t ht => (htrace x hx.1 t).mp ht)
  let : Countable S := hSc.to_subtype
  have hgood := ranked_ae_code_real_level_singleton_on_tags rank hrank d hH Free hP hunique P ω hτ i f hlevel
  have hlocal : ∀ x : S, ∀ k : ℕ, ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume ((a ∘ Γ.val.1) ''
        ((Γ.val.1 ⁻¹' Free) ∩ (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩
          Γ.val.1 ⁻¹' V x.val))) = 0 := by
    intro x k
    have hx := hV x.val x.property
    apply ae_parameter_real_band_tag_null_trace hsard hsch hG hU hdense π hπ
      hclosed hsurj hr d.domainEquiv d.basePoint he hTD hbad hx.1
      (fun h => (hx.2.2.1 h) (mem_singleton _)) hFlags hM hf hv henergy P
      (codePath d) (measurable_codePath d) (codePathLaw d P) rfl
      (Eventually.of_forall fun Γ => Γ.property.1.1) ρ hρ
      ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2 m hm hweight hvisits
      (fun z hz => hband z (hFlagsB hz)) hmFree
      (fun Γ => Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)))
      (fun _ => isOpen_Ioo) a (fun z hz => htrace z hz.1) hx.2.2.2
    filter_upwards [hgood] with Γ hΓ
    filter_upwards [hΓ] with θ hθ
    exact fun t ht => hθ k t ht
  have hall : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ x : S, ∀ k : ℕ,
      volume ((a ∘ Γ.val.1) ''
        ((Γ.val.1 ⁻¹' Free) ∩ (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩
          Γ.val.1 ⁻¹' V x.val))) = 0 :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr (hlocal x)
  filter_upwards [hall] with Γ hΓ
  intro k
  apply measure_mono_null (t := {a (π OnePoint.infty)} ∪ ⋃ x : S,
    (a ∘ Γ.val.1) '' ((Γ.val.1 ⁻¹' Free) ∩
      (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩ Γ.val.1 ⁻¹' V x.val)))
  · rintro _ ⟨y, ⟨⟨t, ht, rfl⟩, hy⟩, rfl⟩
    by_cases heq : Γ.val.1 t = π OnePoint.infty
    · exact Or.inl (by simpa only [heq] using mem_singleton (a (π OnePoint.infty)))
    · obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hcover ⟨hy, heq⟩)
      exact Or.inr (mem_iUnion.mpr ⟨⟨x, hx⟩, t, ⟨hy, ht, htx⟩, rfl⟩)
  · exact measure_union_null (measure_singleton _) (measure_iUnion_null fun x => hΓ x k)
theorem ranked_ae_code_real_free_level_incidence_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), volume
      {θ | ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i} = 0 := by
  let Free := d.quotientDomainᶜ \ Flags
  let w : Sphere → UnitAddCircle := fun x => (realBoundaryTrace d.quotientDomain f x : UnitAddCircle)
  have hzero (x : Sphere) (hx : x ∈ Free) :
      limsup f (𝓝[d.quotientDomain] x) - liminf f (𝓝[d.quotientDomain] x) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp ((hband x hx.1).trans_eq (hmFree x hx)))
  have htrace : ∀ x ∈ Free, ∀ t, (t, x) ∈ d.levels i ↔ w x = t := by
    intro x hx t
    rw [hlevel]
    exact circleBandGraph_of_trace hM (by rw [hdense.closure_eq]; exact mem_univ x)
      (tendsto_boundaryTrace_of_zero_band hM
        (by rw [hdense.closure_eq]; exact mem_univ x) (hzero x hx))
  have htags := ranked_ae_code_real_band_tag_trace_null rank hrank hsard hsch d hG hU hdense π hπ
    hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy P ρ hρ hocc hρ2
    (d.levelWeights i) hm hweight hvisits hband hmFree hH hP hunique ω hτ i hlevel
  apply ae_code_free_level_incidence_null d P i Free
    (fun x hx => hdust.symm ▸ hx.1) w htrace hm hweight hvisits hcover
    (fun n => disjoint_left.mpr fun x hx hp => hx.2 (hdeletions n hp))
  filter_upwards [htags] with Γ hΓ
  intro k
  simpa only [w, image_image, Function.comp_def] using volume_addCircle_image_eq_zero (hΓ k)
theorem ranked_mean_code_real_level_intersections_finite
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ d.physicalDomain → f (π OnePoint.infty) = 0)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    (∫⁻ θ : UnitAddCircle, ∫⁻ Γ : BasePathCode d,
      pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1 ∂(P : Measure _)) < ∞ := by
  have hfree := ranked_ae_code_real_free_level_incidence_null rank hrank hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy P ρ hρ hocc hρ2
    i hm hweight hvisits hband hmFree hcover hdeletions hH hP hunique ω hτ hlevel
  have hfinite : ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, Sphere)),
      physicalDomainLength d.domainEquiv d.basePoint γ < ∞ := by
    change ∀ᵐ γ ∂(P : Measure (BasePathCode d)).map (codePath d), _
    apply (ae_map_iff (measurable_codePath d).aemeasurable
      (measurableSet_finitePhysicalDomainLength d.domainEquiv hU d.basePoint)).mpr
    exact Eventually.of_forall fun Γ => Γ.property.1.1
  have hdom := mean_real_domain_circle_count_finite hcoarea hG d.domainEquiv hU d.basePoint π hπ he
    f hf hv henergy hK hzero hinfty (codePathLaw d P) hfinite ρ hρ
    ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2
  have hvol : ∀ x ∈ Flags, volume {θ : UnitAddCircle | (θ, x) ∈ d.levels i} ≤ d.levelWeights i x := by
    intro x hx
    have heq : {θ : UnitAddCircle | (θ, x) ∈ d.levels i} =
        {θ : UnitAddCircle | (x, θ) ∈ circleBandGraph d.quotientDomain f} :=
      Set.ext fun θ => hlevel θ x
    rw [heq]
    exact (volume_circleBandGraph_incidence_le_budget hM
      (by rw [hdense.closure_eq]; exact mem_univ x) le_rfl).trans (hband x (hFlagsB hx))
  have hflag := mean_flag_intersection_count_finite_of_support (hH i) Flags hFlags
    (d.levelWeights i) hvol (codePathLaw d P) hm hweight hvisits
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hfree' : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (codePath d Γ) ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
    filter_upwards [hfree] with Γ hΓ
    exact ae_iff.mpr (by simpa only [not_not, codePath] using hΓ)
  have hb := mean_parameter_level_count_le_of_no_free_hits (hH i)
    d.quotientDomain Flags hσU hFlags P (codePath d) (measurable_codePath d) hfree'
  have hDmeas := measurable_sigmaCompact_restricted_relation_path_count hσU
    ((hH i).preimage continuous_swap)
  have hFmeas := measurable_flag_intersection_count (hH i) Flags hFlags
  have hdint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hDmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  have hfint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hFmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  apply hb.trans_lt
  apply ENNReal.add_lt_top.mpr
  constructor
  · simp_rw [hdint]
    simpa only [hlevel] using hdom
  · simpa only [hfint] using hflag
theorem ranked_code_real_generic_levels
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f d.quotientDomain)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → z ∉ K → f (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ d.physicalDomain → f (π OnePoint.infty) = 0)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ d.quotientDomainᶜ, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hlevel : ∀ θ x, (θ, x) ∈ d.levels i ↔ (x, θ) ∈ circleBandGraph d.quotientDomain f) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  have hmean := ranked_mean_code_real_level_intersections_finite rank hrank hcoarea hsard hsch d
    hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy
    hK hzero hinfty P ρ hρ hocc hρ2 i hm hweight hvisits hband hmFree hcover hdeletions
    hH hP hunique ω hτ hlevel
  have hfree := ranked_ae_code_real_free_level_incidence_null rank hrank hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB f hM hf hv henergy P ρ hρ hocc hρ2
    i hm hweight hvisits hband hmFree hcover hdeletions hH hP hunique ω hτ hlevel
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hfree' : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (codePath d Γ) ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
    filter_upwards [hfree] with Γ hΓ
    exact ae_iff.mpr (by simpa only [not_not, codePath] using hΓ)
  have hdisj : Disjoint d.quotientDomain Flags :=
    disjoint_left.mpr fun x hx hxf => hFlagsB hxf hx
  simpa only [codePath] using ae_level_parameter_free_avoidance (hH i)
    d.quotientDomain Flags hσU hFlags hdisj P (codePath d) (measurable_codePath d) hfree' hmean
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalRealCodeLevels ===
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
theorem PhysicalRealCoordinate.ranked_code_generic_levels
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (Q : PhysicalRealCoordinate d π)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (hgraph : C.graph = circleBandGraph d.quotientDomain Q.quotient)
    (hlevel : d.levels i = Prod.swap ⁻¹' C.graph)
    (hweights : d.levelWeights i = C.dustWeight)
    {K : Set ℂ} (hK : IsCompact K)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → z ∉ K → Q.quotient (π (z : Sphere)) = 0)
    (hinfty : OnePoint.infty ∈ d.physicalDomain → Q.quotient (π OnePoint.infty) = 0) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  let D := ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain
  let e := Complex.equivRealProdCLM
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hDc : D = e ⁻¹' realChartDomain d.physicalDomain := by
    ext z
    change (z : Sphere) ∈ d.physicalDomain ↔ (e.symm (e z) : Sphere) ∈ d.physicalDomain
    rw [e.symm_apply_apply]
  have hreal : IsOpen (realChartDomain d.physicalDomain) :=
    hG.preimage (OnePoint.continuous_coe.comp e.symm.continuous)
  have hs : ContDiffOn ℝ 1 Q.physical (realChartDomain d.physicalDomain) :=
    Q.physical_smooth.of_le (by simp)
  have hpc : ContDiffOn ℝ 1 (Q.physical ∘ e) D := by
    rw [hDc]
    exact hs.comp e.contDiff.contDiffOn (fun _ hx => hx)
  have heq : EqOn (fun z : ℂ => Q.quotient (π (z : Sphere))) (Q.physical ∘ e) D :=
    fun z hz => (Q.pullback z hz).symm
  have hv := hpc.congr heq
  have hEn : (∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ (Q.physical ∘ e) z‖ ^ 2)) < ∞ := by
    rw [hDc]
    exact complex_chart_differential_energy_finite hreal hs Q.physical_energy
  have henergy : (∫⁻ z in D, ENNReal.ofReal
      ‖fderiv ℝ (fun z : ℂ => Q.quotient (π (z : Sphere))) z‖ ^ 2) < ∞ := by
    have heD : ∀ᵐ z ∂volume.restrict D,
        fderiv ℝ (fun z : ℂ => Q.quotient (π (z : Sphere))) z =
          fderiv ℝ (Q.physical ∘ e) z := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
      have hev : (fun y : ℂ => Q.quotient (π (y : Sphere))) =ᶠ[𝓝 z] Q.physical ∘ e :=
        Filter.mem_of_superset (hD.mem_nhds hz) (fun _ hy => heq hy)
      exact hev.fderiv_eq
    have heD' : (∫⁻ z in D, ENNReal.ofReal
        ‖fderiv ℝ (fun z : ℂ => Q.quotient (π (z : Sphere))) z‖ ^ 2) =
        ∫⁻ z in D, ENNReal.ofReal ‖fderiv ℝ (Q.physical ∘ e) z‖ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards [heD] with z hz
      rw [hz]
    rw [heD']
    simpa only [ENNReal.ofReal_pow (norm_nonneg _)] using hEn
  have hbound (x : Sphere) (_ : x ∈ d.quotientDomain) : |Q.quotient x| ≤ 1 := by
    rw [abs_of_nonneg (Q.quotient_unit x).1]
    exact (Q.quotient_unit x).2
  have hband (x : Sphere) (hx : x ∈ d.quotientDomainᶜ) :
      ENNReal.ofReal (limsup Q.quotient (𝓝[d.quotientDomain] x) -
        liminf Q.quotient (𝓝[d.quotientDomain] x)) ≤ d.levelWeights i x := by
    have hcl : x ∈ closure d.quotientDomain := by rw [hdense.closure_eq]; trivial
    let : NeBot (𝓝[d.quotientDomain] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hlo : 0 ≤ liminf Q.quotient (𝓝[d.quotientDomain] x) :=
      le_liminf_of_le (isBoundedUnder_of_eventually_le
        (Eventually.of_forall fun y => (Q.quotient_unit y).2)).isCoboundedUnder_ge
        (Eventually.of_forall fun y => (Q.quotient_unit y).1)
    have hhi : limsup Q.quotient (𝓝[d.quotientDomain] x) ≤ 1 :=
      limsup_le_of_le (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun y => (Q.quotient_unit y).1)).isCoboundedUnder_le
        (Eventually.of_forall fun y => (Q.quotient_unit y).2)
    have hxB : x ∈ d.dust := hdust.symm ▸ hx
    rw [hweights, MaskedCoordinateData.dustWeight, dif_pos hxB]
    apply band_width_le_of_fiber_subset hbound hcl (by linarith)
    intro θ hθ
    apply C.marked_fiber ⟨x, hxB⟩
    rwa [hgraph]
  exact ranked_code_real_generic_levels rank hrank hcoarea hsard hsch d
    hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB
    Q.quotient hbound Q.quotient_continuous hv henergy hK hzero hinfty P ρ hρ hocc hρ2
    i hm hweight hvisits hband hmFree hcover hdeletions hH hP hunique ω hτ
    (fun θ x => by rw [hlevel, mem_preimage, Prod.swap_prod_mk, hgraph])
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CodeFreeIncidence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_code_free_level_incidence_null_of_tags
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) (i : ℕ)
    (Free : Set X) (hFree : Free ⊆ d.dust)
    (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdelete : ∀ n, Disjoint Free (d.flagDeletions n : Set X))
    (htags : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume {θ | ∃ t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)),
        Γ.val.1 t ∈ Free ∧ (θ, Γ.val.1 t) ∈ d.levels i} = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {θ | ∃ x ∈ range Γ.val.1 ∩ Free, (θ, x) ∈ d.levels i} = 0 := by
  filter_upwards [ae_code_level_envelope_null d P i hm hweight hvisits hcover, htags]
    with Γ hres htag
  apply measure_mono_null (t :=
    (⋂ n, {θ | (Γ.val, θ) ∈ residualIncidence d.dust univ (d.levels i) (d.flagDeletions n)}) ∪
    ⋃ k, {θ | ∃ t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)),
      Γ.val.1 t ∈ Free ∧ (θ, Γ.val.1 t) ∈ d.levels i}) _
    (measure_union_null hres (measure_iUnion_null htag))
  rintro θ ⟨x, ⟨⟨t, rfl⟩, hx⟩, hθ⟩
  by_cases ht : ∃ k, t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k))
  · obtain ⟨k, hk⟩ := ht
    exact Or.inr (mem_iUnion.mpr ⟨k, t, hk, hx, hθ⟩)
  · apply Or.inl
    apply mem_iInter.mpr
    intro n
    refine ⟨t, ?_, mem_univ _, hθ, fun hp => disjoint_left.mp (hdelete n) hx hp⟩
    rw [residualTimes_eq]
    exact ⟨hFree hx, fun h => ht (mem_iUnion.mp h)⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalBandPaidValues ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem local_band_paid_values
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M)
    (hf : ContinuousOn f (D ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph D f ↔ z ∈ H θ)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b v c : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hav : a < v) (hvb : v < b) (hv : v ∈ Ico c (c + 1))
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ z ∈ range γ ∩ H (v : UnitAddCircle), z ∈ B \ Flags →
      ¬ (connectedComponentIn (H (v : UnitAddCircle)) z).Nontrivial) :
    v ∈ f '' (range γ ∩ D) ∨
      ∃ z ∈ range γ ∩ Flags, (z, v) ∈ intervalFiberHull (clusterGraph D f) := by
  have hxV : x ∈ V := hγV ⟨0, γ.source⟩
  have hyV : y ∈ V := hγV ⟨1, γ.target⟩
  have hai := hbranch x hxV a ((ha a).mpr rfl)
  have hbi := hbranch y hyV b ((hb b).mpr rfl)
  have hxH : x ∉ H (v : UnitAddCircle) := by
    intro hx
    obtain ⟨⟨z, t⟩, ht, he⟩ := (hlevel x hxV _).mpr hx
    change (z, (t : UnitAddCircle)) = (x, (v : UnitAddCircle)) at he
    have hz : z = x := congrArg Prod.fst he
    subst z
    have htv := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (hbranch x hxV t ht) hv).mp (congrArg Prod.snd he)
    exact hav.ne' (htv.symm.trans ((ha t).mp ht))
  have hyH : y ∉ H (v : UnitAddCircle) := by
    intro hy
    obtain ⟨⟨z, t⟩, ht, he⟩ := (hlevel y hyV _).mpr hy
    change (z, (t : UnitAddCircle)) = (y, (v : UnitAddCircle)) at he
    have hz : z = y := congrArg Prod.fst he
    subst z
    have htv := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (hbranch y hyV t ht) hv).mp (congrArg Prod.snd he)
    exact hvb.ne (htv.symm.trans ((hb t).mp ht))
  have hcl (z : Sphere) : z ∈ closure D := by rw [hdense.closure_eq]; trivial
  obtain ⟨z, hz, hp⟩ := singleton_free_contacts_force_paid_level hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad (hH _) hV hinfty
    (isCompact_intervalFiberHull (isCompact_clusterGraph hM))
    (fun z _ => by
      obtain ⟨t, ht⟩ := clusterGraph_fiber_nonempty_of_mem_closure hM (hcl z)
      exact ⟨t, subset_intervalFiberHull _ ht⟩)
    (fun z _ => by
      rw [intervalFiberHull_fiber_eq_Icc (isCompact_clusterGraph hM) z
        (clusterGraph_fiber_nonempty_of_mem_closure hM (hcl z))]
      exact ordConnected_Icc)
    (fun z hz ht => (hlevel z hz _).mp ⟨(z, v), ht, rfl⟩)
    hxH hyH γ hγV ((ha a).mpr rfl) ((hb b).mpr rfl) hav.le hvb.le
    (Free := B \ Flags) (Paid := D ∪ Flags)
    (by
      intro z _
      by_cases hzB : z ∈ B
      · by_cases hzF : z ∈ Flags
        · exact Or.inr (Or.inr hzF)
        · exact Or.inl ⟨hzB, hzF⟩
      · exact Or.inr (Or.inl (hBD hzB))) hfree
  obtain ⟨⟨w, t⟩, ht, he⟩ := (hlevel z (hγV hz.1) _).mpr hz.2
  change (w, (t : UnitAddCircle)) = (z, (v : UnitAddCircle)) at he
  have hw : w = z := congrArg Prod.fst he
  subst w
  have htv := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (hbranch z (hγV hz.1) t ht) hv).mp (congrArg Prod.snd he)
  subst t
  rcases hp with hzD | hzF
  · have hcont : ContinuousAt f z := hf.continuousAt ((hD.inter hV).mem_nhds ⟨hzD, hγV hz.1⟩)
    obtain ⟨r, s, q, hr, hs, _, heq⟩ := mem_intervalFiberHull_iff.mp ht
    rw [clusterGraph_fiber_eq_of_continuousAt hcont hr,
      clusterGraph_fiber_eq_of_continuousAt hcont hs] at heq
    exact Or.inl ⟨z, ⟨hz.1, hzD⟩, by nlinarith [heq]⟩
  · exact Or.inr ⟨z, ⟨hz.1, hzF⟩, ht⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalBandPathPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem local_band_path_image_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f (D ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph D f ↔ z ∈ H θ)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b c : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ range γ ∩ (H θ), z ∈ B \ Flags →
        ¬ (connectedComponentIn (H θ) z).Nontrivial) :
    ENNReal.ofReal (b - a) ≤ volume (f '' (range γ ∩ D)) +
      ∑' z : ↥(range γ ∩ Flags), ENNReal.ofReal
        (limsup f (𝓝[D] z.val) - liminf f (𝓝[D] z.val)) := by
  let : Countable ↥(range γ ∩ Flags) := (hFlags.mono inter_subset_right).to_subtype
  by_cases hab : a < b
  · have hai := hbranch x (hγV ⟨0, γ.source⟩) a ((ha a).mpr rfl)
    have hbi := hbranch y (hγV ⟨1, γ.target⟩) b ((hb b).mpr rfl)
    have hsub : Ioo a b ⊆ Ioc c (c + 1) := by
      intro t ht
      exact ⟨hai.1.trans_lt ht.1, (ht.2.trans hbi.2).le⟩
    have hreal := ae_restrict_of_ae_restrict_of_subset hsub
      (ae_real_interval_of_ae_circle _ hfree c)
    have hcover : ∀ᵐ t : ℝ ∂volume.restrict (Ioo a b),
        t ∈ f '' (range γ ∩ D) ∨ ∃ z : ↥(range γ ∩ Flags),
          (z.val, t) ∈ intervalFiberHull (clusterGraph D f) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hreal] with t ht hgood
      have hti : t ∈ Ico c (c + 1) := ⟨hai.1.trans ht.1.le, ht.2.trans hbi.2⟩
      rcases local_band_paid_values hsard hsch G π hπ hclosed hsurj hr
        hB hTD hbad hBD hdense hD hV hinfty hM hf H hH hlevel γ hγV ha hb ht.1 ht.2 hti
        hbranch hgood with hdom | ⟨z, hz, hzt⟩
      · exact Or.inl hdom
      · exact Or.inr ⟨⟨z, hz⟩, hzt⟩
    exact interval_band_payment_of_ae_cover hM (fun z : ↥(range γ ∩ Flags) => z.val)
      (fun z => by rw [hdense.closure_eq]; trivial) (f '' (range γ ∩ D)) a b hcover
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hab))]
    exact bot_le
theorem local_band_path_abs_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f (D ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph D f ↔ z ∈ H θ)
    {x y : Sphere} (γ : Path x y) (hγV : range γ ⊆ V)
    {a b c : ℝ} (ha : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ range γ ∩ (H θ), z ∈ B \ Flags →
        ¬ (connectedComponentIn (H θ) z).Nontrivial) :
    ENNReal.ofReal |b - a| ≤ volume (f '' (range γ ∩ D)) +
      ∑' z : ↥(range γ ∩ Flags), ENNReal.ofReal
        (limsup f (𝓝[D] z.val) - liminf f (𝓝[D] z.val)) := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact local_band_path_image_payment hsard hsch G π hπ hclosed hsurj hr
      hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf H hH hlevel γ hγV ha hb hbranch hfree
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    have hγ' : range γ.symm ⊆ V := by simpa only [Path.symm_range] using hγV
    have hf' : ∀ᵐ θ : UnitAddCircle ∂volume,
        ∀ z ∈ range γ.symm ∩ (H θ), z ∈ B \ Flags →
          ¬ (connectedComponentIn (H θ) z).Nontrivial := by
      simpa only [Path.symm_range] using hfree
    have hp := local_band_path_image_payment hsard hsch G π hπ hclosed hsurj hr
      hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf H hH hlevel γ.symm hγ' hb ha hbranch hf'
    have hset : range γ.symm ∩ Flags = range γ ∩ Flags := by rw [Path.symm_range]
    rw [hset] at hp
    simpa only [Path.symm_range] using hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalBandIntervalPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem local_band_interval_image_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f (D ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph D f ↔ z ∈ H θ)
    (γ : C(PathTime, Sphere)) {r s : PathTime} (hrs : r < s)
    (hγV : γ '' Icc r s ⊆ V)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀ z ∈ Flags ∩ V, ENNReal.ofReal
      (limsup f (𝓝[D] z) - liminf f (𝓝[D] z)) ≤ m z)
    {a b c : ℝ} (ha : ∀ t, (γ r, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (γ s, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ γ '' Icc r s ∩ (H θ), z ∈ B \ Flags →
        ¬ (connectedComponentIn (H θ) z).Nontrivial) :
    ENNReal.ofReal |b - a| ≤ volume (f '' (γ '' Icc r s ∩ D)) + boundaryTimeMeasure γ m (Icc r s) := by
  let α := intervalPath γ r s
  have hrange : range α = γ '' Icc r s := intervalPath_range γ hrs
  have hp := local_band_path_abs_payment hsard hsch G π hπ hclosed hsurj hr
    hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf H hH hlevel α
    (by simpa only [hrange] using hγV) ha hb hbranch
    (by simpa only [hrange] using hfree)
  have hset : range α ∩ Flags = γ '' Icc r s ∩ Flags := by rw [hrange]
  rw [hset, hrange] at hp
  apply hp.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑' z : ↥(γ '' Icc r s ∩ Flags), m z.val :=
      ENNReal.tsum_le_tsum (fun z => hm z.val ⟨z.property.2, hγV z.property.1⟩)
    _ ≤ _ := boundaryTimeMeasure_image_le γ m measurableSet_Icc inter_subset_left
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalBandPhysicalPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem local_band_interval_physical_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f (D ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph D f ↔ z ∈ H θ)
    {U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Sphere) (hφ : Continuous φ) {A O : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAO : A ⊆ O) (hO : IsOpen O)
    (j : Sphere → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (L : ℝ≥0) (hL : LipschitzOnWith L j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {r s : PathTime} (hrs : r < s)
    (hγV : γ.val '' Icc r s ⊆ V)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v O)
    (hvf : ∀ z ∈ A, f (π (φ z)) = v z)
    (hcover : ∀ x ∈ γ.val '' Icc r s ∩ D, ∃ z ∈ A, π (φ z) = x)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀ z ∈ Flags ∩ V, ENNReal.ofReal
      (limsup f (𝓝[D] z) - liminf f (𝓝[D] z)) ≤ m z)
    {a b c : ℝ} (ha : ∀ t, (γ.val r, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = a)
    (hb : ∀ t, (γ.val s, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = b)
    (hbranch : ∀ z ∈ V, ∀ t, (z, t) ∈ intervalFiberHull (clusterGraph D f) →
      t ∈ Ico c (c + 1))
    (hfree : ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ z ∈ γ.val '' Icc r s ∩ (H θ), z ∈ B \ Flags →
        ¬ (connectedComponentIn (H θ) z).Nontrivial) :
    ENNReal.ofReal |b - a| ≤ physicalTagPayment e y₀ γ
      (fun y => (L : ℝ≥0∞) * (φ '' A).indicator
        (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) y) m (Icc r s) := by
  have hp := local_band_interval_image_payment hsard hsch G π hπ hclosed hsurj hr
    hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf H hH hlevel γ.val hrs hγV m hm ha hb hbranch hfree
  have hi := quotient_smooth_interval_image_le_physical e hU y₀ π hπ he φ hφ hA hφA
    hAG hAO hO j hjm hj L hL γ hrs hv f D hvf hcover
  exact hp.trans (by
    change _ ≤ tagPaymentMeasure (physicalTimeLength e y₀ γ)
      (fun t => (L : ℝ≥0∞) * (φ '' A).indicator
        (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) (physicalValue e y₀ (γ.val t))) γ.val m (Icc r s)
    rw [tagPaymentMeasure, Measure.add_apply, withDensity_apply _ measurableSet_Icc]
    exact add_le_add hi le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.LocalBandTagNullTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem local_band_tag_null_trace
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B D V Flags : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) (hBD : Bᶜ ⊆ D) (hdense : Dense D)
    (hD : IsOpen D) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ V)
    (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M) (hf : ContinuousOn f (D ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph D f ↔ z ∈ H θ)
    {U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Sphere) (hφ : Continuous φ) {A O : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAO : A ⊆ O) (hO : IsOpen O)
    (j : Sphere → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (L : ℝ≥0) (hL : LipschitzOnWith L j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {T : Set PathTime} (hT : IsOpen T)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v O)
    (hvf : ∀ z ∈ A, f (π (φ z)) = v z)
    (hcover : ∀ x ∈ range γ.val ∩ D ∩ V, ∃ z ∈ A, π (φ z) = x)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀ z ∈ Flags ∩ V, ENNReal.ofReal
      (limsup f (𝓝[D] z) - liminf f (𝓝[D] z)) ≤ m z)
    (hmFree : ∀ z ∈ B \ Flags, m z = 0) (hBU : B ⊆ Uᶜ)
    (trace : Sphere → ℝ)
    (htrace : ∀ z ∈ (B \ Flags) ∩ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = trace z)
    {c : ℝ} (hbranch : ∀ z ∈ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph D f) → t ∈ Ico c (c + 1))
    (hgood : ∀ᵐ θ : UnitAddCircle ∂volume, ∀ t ∈ T,
      γ.val t ∈ B \ Flags → γ.val t ∈ H θ →
      ¬ (connectedComponentIn (H θ) (γ.val t)).Nontrivial)
    (hcost : (∫⁻ y, (L : ℝ≥0∞) * (φ '' A).indicator
      (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) y ∂dyadicPhysicalOccupation e y₀ γ) +
      boundaryToll γ.val m < ∞) :
    volume ((trace ∘ γ.val) ''
      ((γ.val ⁻¹' (B \ Flags)) ∩ (T ∩ γ.val ⁻¹' V))) = 0 := by
  let g : Sphere → ℝ≥0∞ := fun y => (L : ℝ≥0∞) * (φ '' A).indicator
    (fun y => ENNReal.ofReal ‖fderiv ℝ v (j y)‖) y
  have hg : Measurable g := measurable_const.mul
    ((((measurable_fderiv ℝ v).norm.ennreal_ofReal).comp hjm).indicator hφA)
  let κ := physicalTagPayment e y₀ γ g m
  let : IsFiniteMeasure κ := physicalTagPayment_finite e hU y₀ γ g hg m hcost
  have hF : MeasurableSet (γ.val ⁻¹' (B \ Flags)) :=
    γ.val.continuous.measurable (hB.measurableSet.diff hFlags.measurableSet)
  have hκF : κ (γ.val ⁻¹' (B \ Flags)) = 0 :=
    physicalTagPayment_null_free e hU y₀ γ g m hF
      (fun t ht => hBU ht.1) (fun t ht => hmFree (γ.val t) ht)
  apply path_time_null_image_of_interval_payment κ
    (hT.inter (hV.preimage γ.val.continuous))
    (measure_mono_null inter_subset_left hκF) (trace ∘ γ.val)
  intro r hr' s hs' hrs hI
  rcases hrs.eq_or_lt with hrs | hrs
  · subst s
    simp only [comp_apply, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hp := local_band_interval_physical_payment hsard hsch G π hπ hclosed hsurj hr
      hB hTD hbad hBD hdense hD hV hinfty hFlags hM hf H hH hlevel e hU y₀ he φ hφ hA hφA
      hAG hAO hO j hjm hj L hL γ hrs
      (by
        rintro x ⟨t, ht, rfl⟩
        exact (hI ht).2)
      hv hvf
      (by
        rintro x ⟨⟨t, ht, rfl⟩, hxD⟩
        exact hcover (γ.val t) ⟨⟨mem_range_self t, hxD⟩, (hI ht).2⟩)
      m hm (htrace (γ.val r) ⟨hr'.1, hr'.2.2⟩)
      (htrace (γ.val s) ⟨hs'.1, hs'.2.2⟩) hbranch ?_
    · exact hp
    · filter_upwards [hgood] with θ hθ
      rintro z ⟨⟨t, ht, htz⟩, hz⟩ hfree
      subst z
      exact hθ t (hI ht).1 hfree hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LawLocalBandTagNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem ae_parameter_local_band_tag_null_trace
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {G U V Flags : Set Sphere} (hG : IsOpen G) (hU : IsOpen U) (hdense : Dense U)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (e : G ≃ₜ U) (y₀ : Sphere) (he : ∀ y : G, (e y).val = π y.val)
    (hTD : IsTotallyDisconnected Uᶜ) (hbad : ∀ p ∈ Gᶜ, π p ∈ Uᶜ)
    (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ closure V) (hFlags : Flags.Countable)
    {f : Sphere → ℝ} {M : ℝ} (hM : ∀ z ∈ U, |f z| ≤ M) (hf : ContinuousOn f (U ∩ V))
    (H : UnitAddCircle → Set Sphere) (hH : ∀ θ, IsClosed (H θ))
    (hlevel : ∀ z ∈ V, ∀ θ, (z, θ) ∈ circleBandGraph U f ↔ z ∈ H θ)
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere))) ((((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V)))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z)
    (γmap : Z → C(PathTime, Sphere)) (hγmap : Measurable γmap)
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (hμ : P.map hγmap.aemeasurable = μ)
    (hfinite : ∀ᵐ z ∂(P : Measure Z), physicalDomainLength e y₀ (γmap z) < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞)
    (hband : ∀ z ∈ Flags ∩ V, ENNReal.ofReal
      (limsup f (𝓝[U] z) - liminf f (𝓝[U] z)) ≤ m z)
    (hmFree : ∀ z ∈ Uᶜ \ Flags, m z = 0)
    (T : Z → Set PathTime) (hT : ∀ z, IsOpen (T z))
    (trace : Sphere → ℝ)
    (htrace : ∀ z ∈ (Uᶜ \ Flags) ∩ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph U f) ↔ t = trace z)
    {c : ℝ} (hbranch : ∀ z ∈ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph U f) → t ∈ Ico c (c + 1))
    (hgood : ∀ᵐ z ∂(P : Measure Z), ∀ᵐ θ : UnitAddCircle ∂volume, ∀ t ∈ T z,
      γmap z t ∈ Uᶜ \ Flags → γmap z t ∈ H θ →
      ¬ (connectedComponentIn (H θ) (γmap z t)).Nontrivial) :
    ∀ᵐ z ∂(P : Measure Z), volume ((trace ∘ γmap z) ''
      ((γmap z ⁻¹' (Uᶜ \ Flags)) ∩ (T z ∩ γmap z ⁻¹' V))) = 0 := by
  let O := ((↑) : ℂ → Sphere) ⁻¹' G
  let A := O ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V
  let v : ℂ → ℝ := fun z => f (π (z : Sphere))
  let k : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fderiv ℝ v z‖
  have hO : IsOpen O := hG.preimage OnePoint.continuous_coe
  have hA : MeasurableSet A := (hO.inter (hV.preimage (hπ.comp OnePoint.continuous_coe))).measurableSet
  obtain ⟨L, hL⟩ := finiteCoord_lipschitz_quotient_neighborhood π hπ G V hinfty
  let g := localizedSphericalChartWeight L A k
  have hk : Measurable k := (measurable_fderiv ℝ v).norm.ennreal_ofReal
  have hg : Measurable g := measurable_localizedSphericalChartWeight L hA hk
  have hg2 : (∫⁻ y, g y ^ 2 ∂sphericalArea) < ∞ :=
    localizedSphericalChartWeight_square_finite L hA hk
      henergy
  have hcost := ae_physical_and_visit_cost_finite e hU y₀ μ sphericalArea ρ g hρ hg hocc
    hρ2 hg2 m hm hweight hvisits
  have hcostZ : ∀ᵐ z ∂(P : Measure Z),
      (∫⁻ y, g y ∂physicalOccupationCode e y₀ (γmap z)) + boundaryToll (γmap z) m < ∞ := by
    have hmap : (P : Measure Z).map γmap = (μ : Measure C(PathTime, Sphere)) := by
      rw [← ProbabilityMeasure.toMeasure_map (hf := hγmap.aemeasurable), hμ]
    exact ae_of_ae_map hγmap.aemeasurable (hmap.symm ▸ hcost)
  filter_upwards [hfinite, hcostZ, hgood] with z hγ hc hγgood
  let γp : FinitePhysicalPath e y₀ := ⟨γmap z, hγ⟩
  rw [physicalOccupationCode_eq e y₀ γp] at hc
  exact local_band_tag_null_trace (B := Uᶜ) (D := U) hsard hsch G π hπ hclosed hsurj hr
    hU.isClosed_compl hTD hbad (by simpa only [compl_compl] using (Subset.rfl : U ⊆ U)) hdense hU hV
    (fun h => hinfty (subset_closure h)) hFlags hM hf H hH hlevel e hU y₀ he
    ((↑) : ℂ → Sphere) OnePoint.continuous_coe hA
    (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA)
    (fun _ hz => hz.1) (Subset.rfl : A ⊆ A)
    (hO.inter (hV.preimage (hπ.comp OnePoint.continuous_coe))) finiteCoord measurable_finiteCoord
    (fun z _ => finiteCoord_coe z) L hL γp (hT z) hv (fun _ _ => rfl)
    (fun x hx => quotient_neighborhood_chart_covers e π he
      (fun h => hinfty (subset_closure h)) x ⟨hx.1.2, hx.2⟩)
    m hband hmFree (fun _ hx => hx) trace htrace hbranch hγgood hc
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLocalBandTagNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem ae_code_level_singleton_on_tags
    (d : PathCodeData Sphere Sphere) (hH : ∀ i, IsClosed (d.levels i))
    (Free : Set Sphere) (hP : OrderedLevelNullCompatibility d.levels Free)
    (hunique : ∀ x ∈ Free, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    [SFinite (tupleReference ω)] (hτ : meanCodeTuple d P ≪ tupleReference ω) (i : ℕ) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ k t, t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) →
        Γ.val.1 t ∈ Free → (θ, Γ.val.1 t) ∈ d.levels i →
        ¬ (connectedComponentIn {x | (θ, x) ∈ d.levels i} (Γ.val.1 t)).Nontrivial := by
  filter_upwards [ae_tag_contacts_singleton_at_independent_level d hH Free hP hunique
    P ω hτ i] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  intro k t ht hx hxt
  cases hslot : Γ.val.2 k with
  | inl u =>
      have hn : ¬ tagLeft (Sum.inl u) < t := not_lt_of_ge le_top
      exact (hn (hslot ▸ ht.1)).elim
  | inr q => exact hθ k q hslot t (hslot ▸ ht.1) (hslot ▸ ht.2) hx hxt
theorem ae_code_local_band_tag_trace_null
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere)
    (hG : IsOpen d.physicalDomain) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hTD : IsTotallyDisconnected d.quotientDomainᶜ)
    (hbad : ∀ p ∈ d.physicalDomainᶜ, π p ∈ d.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable)
    (V : Set Sphere) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ closure V)
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f (d.quotientDomain ∩ V))
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support m => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ Flags ∩ V, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤ m z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, m z = 0)
    (hH : ∀ i, IsClosed (d.levels i))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω) (i : ℕ)
    (hlevel : ∀ z ∈ V, ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain f ↔ (θ, z) ∈ d.levels i)
    (trace : Sphere → ℝ)
    (htrace : ∀ z ∈ (d.quotientDomainᶜ \ Flags) ∩ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain f) ↔ t = trace z)
    {c : ℝ} (hbranch : ∀ z ∈ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain f) → t ∈ Ico c (c + 1)) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume ((trace ∘ Γ.val.1) '' ((Γ.val.1 ⁻¹' (d.quotientDomainᶜ \ Flags)) ∩
        (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩ Γ.val.1 ⁻¹' V))) = 0 := by
  apply ae_all_iff.mpr
  intro k
  apply ae_parameter_local_band_tag_null_trace hsard hsch hG hU hdense π hπ
    hclosed hsurj hr d.domainEquiv d.basePoint he hTD hbad hV hinfty hFlags hM hf
    (fun θ => {x | (θ, x) ∈ d.levels i})
    (fun θ => (hH i).preimage (continuous_const.prodMk continuous_id)) hlevel
    hv henergy P (codePath d) (measurable_codePath d) (codePathLaw d P) rfl
    (Eventually.of_forall fun Γ => Γ.property.1.1) ρ hρ
    ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2 m hm hweight hvisits
    hband hmFree (fun Γ => Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)))
    (fun _ => isOpen_Ioo) trace htrace hbranch
  filter_upwards [ae_code_level_singleton_on_tags d hH _ hP hunique P ω hτ i] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  exact fun t ht => hθ k t ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalBandIncidence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
theorem local_level_incidence_null_of_real_trace
    {X : Type*} [TopologicalSpace X]
    (D Free V : Set X) (H : Set (UnitAddCircle × X))
    (f trace : X → ℝ) (γ : C(PathTime, X)) (T : Set PathTime)
    (hlevel : ∀ x ∈ V, ∀ θ, (x, θ) ∈ circleBandGraph D f ↔ (θ, x) ∈ H)
    (htrace : ∀ x ∈ Free ∩ V, ∀ a,
      (x, a) ∈ intervalFiberHull (clusterGraph D f) ↔ a = trace x)
    (hnull : volume ((trace ∘ γ) '' (γ ⁻¹' Free ∩ (T ∩ γ ⁻¹' V))) = 0) :
    volume {θ | ∃ t ∈ T, γ t ∈ Free ∩ V ∧ (θ, γ t) ∈ H} = 0 := by
  apply measure_mono_null (t := ((↑) : ℝ → UnitAddCircle) ''
    ((trace ∘ γ) '' (γ ⁻¹' Free ∩ (T ∩ γ ⁻¹' V)))) _
    (volume_addCircle_image_eq_zero hnull)
  rintro θ ⟨t, ht, hx, hθ⟩
  obtain ⟨⟨x, a⟩, ha, he⟩ := (hlevel (γ t) hx.2 θ).mpr hθ
  change (x, (a : UnitAddCircle)) = (γ t, θ) at he
  have hxEq : x = γ t := congrArg Prod.fst he
  subst x
  have haEq : a = trace (γ t) := (htrace (γ t) hx a).mp ha
  refine ⟨trace (γ t), ⟨t, ⟨hx.1, ht, hx.2⟩, rfl⟩, ?_⟩
  simpa only [haEq] using congrArg Prod.snd he
theorem level_incidence_null_of_countable_cover
    {X I : Type*} [TopologicalSpace X] [Countable I]
    (Free : Set X) (H : Set (UnitAddCircle × X))
    (V : I → Set X) (γ : C(PathTime, X)) (T : Set PathTime)
    (hcover : ∀ x ∈ Free, ∀ θ, (θ, x) ∈ H → ∃ i, x ∈ V i)
    (hnull : ∀ i, volume {θ | ∃ t ∈ T, γ t ∈ Free ∩ V i ∧ (θ, γ t) ∈ H} = 0) :
    volume {θ | ∃ t ∈ T, γ t ∈ Free ∧ (θ, γ t) ∈ H} = 0 := by
  apply measure_mono_null (t := ⋃ i : I,
    {θ | ∃ t ∈ T, γ t ∈ Free ∩ V i ∧ (θ, γ t) ∈ H}) _ (measure_iUnion_null hnull)
  rintro θ ⟨t, ht, hx, hθ⟩
  obtain ⟨i, hi⟩ := hcover (γ t) hx θ hθ
  exact mem_iUnion.mpr ⟨i, t, ht, ⟨hx, hi⟩, hθ⟩
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem ae_code_free_incidence_null_of_local_real_traces
    [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
    (d : PathCodeData Sphere Sphere) (P : ProbabilityMeasure (BasePathCode d)) (i : ℕ)
    (Free : Set Sphere) (hFree : Free ⊆ d.dust)
    (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdelete : ∀ n, Disjoint Free (d.flagDeletions n : Set Sphere))
    {I : Type*} [Countable I] (V : I → Set Sphere) (f trace : I → Sphere → ℝ)
    (hcover : ∀ x ∈ Free, ∀ θ, (θ, x) ∈ d.levels i → ∃ j, x ∈ V j)
    (hlevel : ∀ j x, x ∈ V j → ∀ θ,
      (x, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, x) ∈ d.levels i)
    (htrace : ∀ j x, x ∈ Free ∩ V j → ∀ a,
      (x, a) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) ↔ a = trace j x)
    (hnull : ∀ j, ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume ((trace j ∘ Γ.val.1) '' (Γ.val.1 ⁻¹' Free ∩
        (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩ Γ.val.1 ⁻¹' V j))) = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {θ | ∃ x ∈ range Γ.val.1 ∩ Free, (θ, x) ∈ d.levels i} = 0 := by
  apply ae_code_free_level_incidence_null_of_tags d P i Free hFree hm hweight hvisits hdeleteCover hdelete
  filter_upwards [ae_all_iff.mpr hnull] with Γ hΓ
  intro k
  apply level_incidence_null_of_countable_cover Free (d.levels i) V Γ.val.1
    (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k))) hcover
  intro j
  exact local_level_incidence_null_of_real_trace d.quotientDomain Free (V j)
    (d.levels i) (f j) (trace j) Γ.val.1 _ (hlevel j) (htrace j) (hΓ j k)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CodeBranchFreeTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem ae_code_branch_free_level_incidence_null
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {I : Type*} [Countable I] (V : I → Set Sphere) (hV : ∀ j, IsOpen (V j))
    (hinfty : ∀ j, π OnePoint.infty ∉ closure (V j))
    (f : I → Sphere → ℝ) (bound : I → ℝ)
    (hbound : ∀ j z, z ∈ d.quotientDomain → |f j z| ≤ bound j)
    (hf : ∀ j, ContinuousOn (f j) (d.quotientDomain ∩ V j))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℂ => f j (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V j))
    (henergy : ∀ j, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V j,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f j (π (z : Sphere))) z‖ ^ 2) < ∞)
    (hband : ∀ j z, z ∈ d.quotientDomainᶜ ∩ V j → ENNReal.ofReal
      (limsup (f j) (𝓝[d.quotientDomain] z) - liminf (f j) (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (c : I → ℝ) (hbranch : ∀ j z, z ∈ V j → ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) → t ∈ Ico (c j) (c j + 1))
    (hlevel : ∀ j z, z ∈ V j → ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, z) ∈ d.levels i)
    (hcover : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ θ, (θ, x) ∈ d.levels i → ∃ j, x ∈ V j) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {θ | ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i} = 0 := by
  let trace (j : I) := realBoundaryTrace d.quotientDomain (f j)
  have htrace (j : I) (x : Sphere) (hx : x ∈ (d.quotientDomainᶜ \ Flags) ∩ V j) :
      ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) ↔ t = trace j x := by
    apply real_band_fiber_eq_trace_of_zero_width (hbound j)
      (by rw [hdense.closure_eq]; trivial)
    exact ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp
      ((hband j x ⟨hx.1.1, hx.2⟩).trans_eq (hmFree x hx.1)))
  apply ae_code_free_incidence_null_of_local_real_traces d P i (d.quotientDomainᶜ \ Flags)
    (fun x hx => hdust.symm ▸ hx.1) hm hweight hvisits hdeleteCover
    (fun n => disjoint_left.mpr fun x hx hxn => hx.2 (hdeletions n hxn))
    V f trace hcover hlevel htrace
  intro j
  exact ae_code_local_band_tag_trace_null hsard hsch d hG hU hdense π hπ
    hclosed hsurj hr he hTD hbad Flags hFlags (V j) (hV j) (hinfty j)
    (f j) (hbound j) (hf j) (hv j) (henergy j) P ρ hρ hocc hρ2
    (d.levelWeights i) hm hweight hvisits
    (fun z hz => hband j z ⟨hFlagsB hz.1, hz.2⟩) hmFree hH hP hunique ω hτ i
    (hlevel j) (trace j) (htrace j) (hbranch j)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CodePeriodFreeTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem ae_code_period_free_level_incidence_null
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {I : Type*} [Countable I] (V : I → Set Sphere) (hV : ∀ j, IsOpen (V j))
    (M : Set Sphere) (hinftyM : π OnePoint.infty ∉ M)
    (hboundary : M \ interior M ⊆ d.quotientDomain)
    (b : Sphere) (hb : b ∈ Flags)
    (hmask : ∀ θ x, (θ, x) ∈ d.levels i → x ∈ M)
    (hcoverM : M \ {b} ⊆ ⋃ j, V j)
    (f : I → Sphere → ℝ) (bound : I → ℝ)
    (hbound : ∀ j z, z ∈ d.quotientDomain → |f j z| ≤ bound j)
    (hf : ∀ j, ContinuousOn (f j) (d.quotientDomain ∩ V j))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℂ => f j (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V j))
    (henergy : ∀ j, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V j,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f j (π (z : Sphere))) z‖ ^ 2) < ∞)
    (hband : ∀ j z, z ∈ (d.quotientDomainᶜ ∩ M) ∩ V j → ENNReal.ofReal
      (limsup (f j) (𝓝[d.quotientDomain] z) - liminf (f j) (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hlevel : ∀ j z, z ∈ M ∩ V j → ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, z) ∈ d.levels i) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {θ | ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i} = 0 := by
  let Free := d.quotientDomainᶜ \ Flags
  let F (j : I) := Free ∩ (M ∩ V j)
  let a (j : I) := realBoundaryTrace d.quotientDomain (f j)
  have htrace (j : I) (x : Sphere) (hx : x ∈ F j) :
      ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) ↔ t = a j x := by
    apply real_band_fiber_eq_trace_of_zero_width (hbound j)
      (by rw [hdense.closure_eq]; trivial)
    exact ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp
      ((hband j x ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩).trans_eq (hmFree x hx.1)))
  have hinside (x : Sphere) (hx : x ∈ Free ∩ M) : x ∈ interior M := by
    by_contra hn
    exact hx.1.1 (hboundary ⟨hx.2, hn⟩)
  have hselect (j : I) := countable_narrow_real_band_cover_closure
    (F := F j) (a := a j) (hbound j) ((hV j).inter isOpen_interior)
    (fun x hx => ⟨hx.2.2, hinside x ⟨hx.1, hx.2.1⟩⟩)
    (fun x hx t ht => (htrace j x hx t).mp ht)
  choose S N hSF hSc hcov hN using hselect
  let : ∀ j, Countable (S j) := fun j => (hSc j).to_subtype
  let J := Σ j, S j
  have hNV (q : J) : N q.1 q.2.val ⊆ V q.1 :=
    fun x hx => ((hN q.1 q.2.val q.2.property).2.2.1 (subset_closure hx)).1
  have hNM (q : J) : N q.1 q.2.val ⊆ M :=
    fun x hx => interior_subset (((hN q.1 q.2.val q.2.property).2.2.1 (subset_closure hx)).2)
  apply ae_code_branch_free_level_incidence_null hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
    i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
    (fun q : J => N q.1 q.2.val)
    (fun q => (hN q.1 q.2.val q.2.property).1)
    (fun q hp => hinftyM (interior_subset
      (((hN q.1 q.2.val q.2.property).2.2.1 hp).2)))
    (fun q => f q.1) (fun q => bound q.1) (fun q => hbound q.1)
    (fun q => (hf q.1).mono (fun x hx => ⟨hx.1, hNV q hx.2⟩))
    (fun q => (hv q.1).mono (fun x hx => ⟨hx.1, hNV q hx.2⟩))
    (fun q => (lintegral_mono_set (show
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' N q.1 q.2.val) ⊆
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V q.1) from
        fun x hx => ⟨hx.1, hNV q hx.2⟩)).trans_lt (henergy q.1))
    (fun q z hz => hband q.1 z ⟨⟨hz.1, hNM q hz.2⟩, hNV q hz.2⟩)
    (fun q => a q.1 q.2.val - 1 / 2)
    (fun q => (hN q.1 q.2.val q.2.property).2.2.2)
    (fun q z hz => hlevel q.1 z ⟨hNM q hz, hNV q hz⟩)
  intro x hx θ hθ
  have hxM := hmask θ x hθ
  have hxb : x ≠ b := fun heq => hx.2 (heq ▸ hb)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcoverM ⟨hxM, hxb⟩)
  obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hcov j ⟨hx, hxM, hj⟩)
  exact ⟨⟨j, ⟨y, hyS⟩⟩, hxy⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteCircleChartIntersections ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem mean_circle_chart_count_finite
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {D K : Set ℂ} (hD : IsOpen D) (hK : IsCompact K)
    (hAG : ∀ z ∈ K ∩ D, (z : Sphere) ∈ G)
    {f : ℂ → UnitAddCircle} (hf : SmoothCircleOn f D)
    (henergy : (∫⁻ z in D, ENNReal.ofReal ‖circleFDeriv f z‖ ^ 2) < ∞)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hfinite : ∀ᵐ γ ∂(μ : Measure _), physicalDomainLength e y₀ γ < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (a b : ℝ) (hab : (a : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    (∫⁻ θ : UnitAddCircle, ∫⁻ γ,
      pathImageCount ((fun z : ℂ => π (z : Sphere)) '' ((K ∩ D) ∩ {z | f z = θ}))
        γ ∂(μ : Measure _)) < ∞ := by
  let O (c : ℝ) := D ∩ f ⁻¹' ({(c : UnitAddCircle)}ᶜ)
  let A (c : ℝ) := K ∩ O c
  let S (c : ℝ) (θ : UnitAddCircle) := (fun z : ℂ => π (z : Sphere)) ''
    (A c ∩ {z | (circleBranch f c z : UnitAddCircle) = θ})
  have hO (c : ℝ) : IsOpen (O c) :=
    hf.continuousOn.isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  have hσ (c : ℝ) : IsSigmaCompact (A c) := by
    let : LocallyCompactSpace (O c) := (hO c).locallyCompactSpace
    have hs : IsSigmaCompact (O c) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
    obtain ⟨Q, hQ, hcov⟩ := hs
    refine ⟨fun n => K ∩ Q n, fun n => (hQ n).inter_left hK.isClosed, ?_⟩
    rw [← inter_iUnion, hcov]
  have hcut (c : ℝ) : ∀ z ∈ O c, f z ≠ (c : UnitAddCircle) := fun _ hz => hz.2
  have hbranch (c : ℝ) := smooth_circleBranch hf c
    (show O c ⊆ D from inter_subset_left) (hcut c)
  have hmean (c : ℝ) : (∫⁻ θ : UnitAddCircle, ∫⁻ γ,
      pathImageCount (S c θ) γ ∂(μ : Measure _)) < ∞ :=
    mean_real_chart_circle_count_finite hcoarea e hU y₀ π hπ he (hσ c) hK
      inter_subset_left (fun z hz => hAG z ⟨hz.1, hz.2.1⟩) inter_subset_right (hO c)
      ((hbranch c).of_le (by norm_num))
      ((circleBranch_energy_le hf c (hO c).measurableSet inter_subset_left (hcut c) volume).trans_lt henergy)
      μ hfinite ρ hρ hocc hρ2
  have hmeas (c : ℝ) (θ : UnitAddCircle) : Measurable
      (fun γ : C(PathTime, Sphere) => pathImageCount (S c θ) γ) :=
    (measurable_sigmaCompact_chart_circle_count (fun z : ℂ => π (z : Sphere))
      (hπ.comp OnePoint.continuous_coe) (hσ c) (circleBranch f c)
      ((hbranch c).continuousOn.mono inter_subset_right)).comp
        (measurable_id.prodMk measurable_const)
  have hcover (θ : UnitAddCircle) (γ : C(PathTime, Sphere)) :
      pathImageCount ((fun z : ℂ => π (z : Sphere)) '' ((K ∩ D) ∩ {z | f z = θ})) γ ≤
        pathImageCount (S a θ) γ + pathImageCount (S b θ) γ := by
    apply pathImageCount_le_of_cover
    rintro x ⟨_, z, hz, rfl⟩
    by_cases hza : f z ≠ (a : UnitAddCircle)
    · exact Or.inl ⟨z, ⟨⟨hz.1.1, hz.1.2, hza⟩, by simpa only [coe_circleBranch] using hz.2⟩, rfl⟩
    · have hzb : f z ≠ (b : UnitAddCircle) := fun h => hab ((not_not.mp hza).symm.trans h)
      exact Or.inr ⟨z, ⟨⟨hz.1.1, hz.1.2, hzb⟩, by simpa only [coe_circleBranch] using hz.2⟩, rfl⟩
  calc
    _ ≤ ∫⁻ θ : UnitAddCircle, ∫⁻ γ,
        pathImageCount (S a θ) γ + pathImageCount (S b θ) γ ∂(μ : Measure _) :=
      lintegral_mono fun θ => lintegral_mono (hcover θ)
    _ = (∫⁻ θ : UnitAddCircle, ∫⁻ γ, pathImageCount (S a θ) γ ∂(μ : Measure _)) +
        (∫⁻ θ : UnitAddCircle, ∫⁻ γ, pathImageCount (S b θ) γ ∂(μ : Measure _)) := by
      simp_rw [lintegral_add_left (hmeas a _)]
      apply lintegral_add_left
      exact ((measurable_sigmaCompact_chart_circle_count (fun z : ℂ => π (z : Sphere))
        (hπ.comp OnePoint.continuous_coe) (hσ a) (circleBranch f a)
        ((hbranch a).continuousOn.mono inter_subset_right)).comp measurable_swap).lintegral_prod_right'
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hmean a, hmean b⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PeriodDomainIntersections ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem mean_masked_circle_domain_count_finite
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (M : Set Sphere) (hM : IsClosed M) (hinfty : π OnePoint.infty ∉ M)
    (H : UnitAddCircle → Set Sphere) (w : Sphere → UnitAddCircle)
    (hlevel : ∀ θ x, x ∈ U ∩ H θ → x ∈ M ∧ w x = θ)
    (D : Set ℂ) (hD : IsOpen D) (hDG : ∀ z ∈ D, (z : Sphere) ∈ G)
    (hcover : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ M → z ∈ D)
    (f : ℂ → UnitAddCircle) (hf : SmoothCircleOn f D)
    (hpullback : ∀ z ∈ D, f z = w (π (z : Sphere)))
    (henergy : (∫⁻ z in D, ENNReal.ofReal ‖circleFDeriv f z‖ ^ 2) < ∞)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hfinite : ∀ᵐ γ ∂(μ : Measure _), physicalDomainLength e y₀ γ < ∞)
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanPhysicalOccupation e y₀ μ = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻ θ : UnitAddCircle, ∫⁻ γ, pathImageCount (U ∩ H θ) γ ∂(μ : Measure _)) < ∞ := by
  let K := ((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' M)
  have hK : IsCompact K := isCompact_finite_preimage (hM.preimage hπ) hinfty
  have hcuts : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro heq
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    have hhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hhalf).mp heq
    norm_num at hh
  have hmean := mean_circle_chart_count_finite hcoarea e hU y₀ π hπ he hD hK
    (fun z hz => hDG z hz.2) hf henergy μ hfinite ρ hρ hocc hρ2 0 (1 / 2) hcuts
  apply lt_of_le_of_lt _ hmean
  apply lintegral_mono
  intro θ
  apply lintegral_mono
  intro γ
  apply pathImageCount_mono_target
  intro x hx
  have hxM := (hlevel θ x hx).1
  obtain ⟨z, hz, hzx⟩ := quotient_neighborhood_chart_covers e π he hinfty x ⟨hx.1, hxM⟩
  have hzD := hcover z hz.1 hz.2
  refine ⟨z, ⟨⟨hz.2, hzD⟩, ?_⟩, hzx⟩
  change f z = θ
  rw [hpullback z hzD, hzx]
  exact (hlevel θ x hx).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodePeriodGenericLevels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem code_period_generic_levels
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : OrderedLevelNullCompatibility d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {I : Type*} [Countable I] (V : I → Set Sphere) (hV : ∀ j, IsOpen (V j))
    (M : Set Sphere) (hM : IsClosed M) (hinftyM : π OnePoint.infty ∉ M)
    (hboundary : M \ interior M ⊆ d.quotientDomain)
    (b : Sphere) (hb : b ∈ Flags) (hbWeight : 1 ≤ d.levelWeights i b)
    (hmask : ∀ θ x, (θ, x) ∈ d.levels i → x ∈ M)
    (hcoverM : M \ {b} ⊆ ⋃ j, V j)
    (f : I → Sphere → ℝ) (bound : I → ℝ)
    (hbound : ∀ j z, z ∈ d.quotientDomain → |f j z| ≤ bound j)
    (hf : ∀ j, ContinuousOn (f j) (d.quotientDomain ∩ V j))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℂ => f j (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V j))
    (henergy : ∀ j, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V j,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f j (π (z : Sphere))) z‖ ^ 2) < ∞)
    (hband : ∀ j z, z ∈ (d.quotientDomainᶜ ∩ M) ∩ V j → ENNReal.ofReal
      (limsup (f j) (𝓝[d.quotientDomain] z) - liminf (f j) (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hlevel : ∀ j z, z ∈ M ∩ V j → ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, z) ∈ d.levels i)
    (w : Sphere → UnitAddCircle)
    (hw : ∀ j x, x ∈ d.quotientDomain ∩ V j → (f j x : UnitAddCircle) = w x)
    (D : Set ℂ) (hD : IsOpen D) (hDG : ∀ z ∈ D, (z : Sphere) ∈ d.physicalDomain)
    (hDcover : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → π (z : Sphere) ∈ M → z ∈ D)
    (F : ℂ → UnitAddCircle) (hF : FiniteTransfer.SmoothCircleOn F D)
    (hFpull : ∀ z ∈ D, F z = w (π (z : Sphere)))
    (hFenergy : (∫⁻ z in D, ENNReal.ofReal ‖FiniteTransfer.circleFDeriv F z‖ ^ 2) < ∞) :
    (∫⁻ θ : UnitAddCircle, ∫⁻ Γ : BasePathCode d,
      pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1 ∂(P : Measure _)) < ∞ ∧
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  have hfree := ae_code_period_free_level_incidence_null hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
    i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
    V hV M hinftyM hboundary b hb hmask hcoverM f bound hbound hf hv henergy hband hlevel
  have hfinite : ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, Sphere)),
      physicalDomainLength d.domainEquiv d.basePoint γ < ∞ := by
    change ∀ᵐ γ ∂(P : Measure (BasePathCode d)).map (codePath d), _
    apply (ae_map_iff (measurable_codePath d).aemeasurable
      (measurableSet_finitePhysicalDomainLength d.domainEquiv hU d.basePoint)).mpr
    exact Eventually.of_forall fun Γ => Γ.property.1.1
  have hdomLevel (θ : UnitAddCircle) (x : Sphere)
      (hx : x ∈ d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) : x ∈ M ∧ w x = θ := by
    have hxM := hmask θ x hx.2
    have hxb : x ≠ b := fun heq => hFlagsB hb (heq ▸ hx.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcoverM ⟨hxM, hxb⟩)
    have hcg := (hlevel j x ⟨hxM, hj⟩ θ).mpr hx.2
    have heq := (circleBandGraph_of_continuousAt
      ((hf j).continuousAt ((hU.inter (hV j)).mem_nhds ⟨hx.1, hj⟩)) hx.1 θ).mp hcg
    exact ⟨hxM, (hw j x ⟨hx.1, hj⟩).symm.trans heq⟩
  have hdom := mean_masked_circle_domain_count_finite hcoarea d.domainEquiv hU d.basePoint
    π hπ he M hM hinftyM (fun θ => {x | (θ, x) ∈ d.levels i}) w hdomLevel
    D hD hDG hDcover F hF hFpull hFenergy (codePathLaw d P) hfinite ρ hρ
    ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2
  have hvol : ∀ x ∈ Flags, volume {θ : UnitAddCircle | (θ, x) ∈ d.levels i} ≤ d.levelWeights i x := by
    intro x hx
    by_cases hxM : x ∈ M
    · by_cases hxb : x = b
      · subst x
        exact (measure_mono (subset_univ _)).trans (by simpa [AddCircle.measure_univ] using hbWeight)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcoverM ⟨hxM, hxb⟩)
        have heq : {θ : UnitAddCircle | (θ, x) ∈ d.levels i} =
            {θ | (x, θ) ∈ circleBandGraph d.quotientDomain (f j)} :=
          Set.ext fun θ => (hlevel j x ⟨hxM, hj⟩ θ).symm
        rw [heq]
        exact (volume_circleBandGraph_incidence_le_budget (hbound j)
          (by rw [hdense.closure_eq]; trivial) le_rfl).trans
            (hband j x ⟨⟨hFlagsB hx, hxM⟩, hj⟩)
    · have hempty : {θ : UnitAddCircle | (θ, x) ∈ d.levels i} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun θ hθ => hxM (hmask θ x hθ)
      rw [hempty, measure_empty]
      exact bot_le
  have hflag := mean_flag_intersection_count_finite_of_support (hH i) Flags hFlags
    (d.levelWeights i) hvol (codePathLaw d P) hm hweight hvisits
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hfree' : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (codePath d Γ) ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
    filter_upwards [hfree] with Γ hΓ
    exact ae_iff.mpr (by simpa only [not_not, codePath] using hΓ)
  have hbnd := mean_parameter_level_count_le_of_no_free_hits (hH i)
    d.quotientDomain Flags hσU hFlags P (codePath d) (measurable_codePath d) hfree'
  have hDmeas := measurable_sigmaCompact_restricted_relation_path_count hσU
    ((hH i).preimage continuous_swap)
  have hFmeas := measurable_flag_intersection_count (hH i) Flags hFlags
  have hdint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hDmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  have hfint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hFmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  have hmean : (∫⁻ θ : UnitAddCircle, ∫⁻ Γ : BasePathCode d,
      pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1 ∂(P : Measure _)) < ∞ := by
    apply hbnd.trans_lt
    apply ENNReal.add_lt_top.mpr
    constructor
    · simpa only [hdint] using hdom
    · simpa only [hfint] using hflag
  refine ⟨hmean, ?_⟩
  have hdisj : Disjoint d.quotientDomain Flags :=
    disjoint_left.mpr fun x hx hxf => hFlagsB hxf hx
  simpa only [codePath] using ae_level_parameter_free_avoidance (hH i)
    d.quotientDomain Flags hσU hFlags hdisj P (codePath d) (measurable_codePath d) hfree' hmean
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RankedCodeTraces ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem ranked_ae_code_level_singleton_on_tags
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (d : PathCodeData Sphere Sphere) (hH : ∀ i, IsClosed (d.levels i))
    (Free : Set Sphere) (hP : RankedLevelNullCompatibility rank d.levels Free)
    (hunique : ∀ x ∈ Free, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    [SFinite (tupleReference ω)] (hτ : meanCodeTuple d P ≪ tupleReference ω) (i : ℕ) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ∀ k t, t ∈ Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) →
        Γ.val.1 t ∈ Free → (θ, Γ.val.1 t) ∈ d.levels i →
        ¬ (connectedComponentIn {x | (θ, x) ∈ d.levels i} (Γ.val.1 t)).Nontrivial := by
  filter_upwards [ae_ranked_tag_contacts_singleton_at_independent_level rank hrank d hH Free hP hunique
    P ω hτ i] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  intro k t ht hx hxt
  cases hslot : Γ.val.2 k with
  | inl u =>
      have hn : ¬ tagLeft (Sum.inl u) < t := not_lt_of_ge le_top
      exact (hn (hslot ▸ ht.1)).elim
  | inr q => exact hθ k q hslot t (hslot ▸ ht.1) (hslot ▸ ht.2) hx hxt
theorem ranked_ae_code_local_band_tag_trace_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere)
    (hG : IsOpen d.physicalDomain) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hTD : IsTotallyDisconnected d.quotientDomainᶜ)
    (hbad : ∀ p ∈ d.physicalDomainᶜ, π p ∈ d.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable)
    (V : Set Sphere) (hV : IsOpen V) (hinfty : π OnePoint.infty ∉ closure V)
    (f : Sphere → ℝ) {M : ℝ} (hM : ∀ z ∈ d.quotientDomain, |f z| ≤ M)
    (hf : ContinuousOn f (d.quotientDomain ∩ V))
    (hv : ContDiffOn ℝ 1 (fun z : ℂ => f (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V))
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f (π (z : Sphere))) z‖ ^ 2) < ∞)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support m => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hband : ∀ z ∈ Flags ∩ V, ENNReal.ofReal
      (limsup f (𝓝[d.quotientDomain] z) - liminf f (𝓝[d.quotientDomain] z)) ≤ m z)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, m z = 0)
    (hH : ∀ i, IsClosed (d.levels i))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ i a b,
      (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω) (i : ℕ)
    (hlevel : ∀ z ∈ V, ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain f ↔ (θ, z) ∈ d.levels i)
    (trace : Sphere → ℝ)
    (htrace : ∀ z ∈ (d.quotientDomainᶜ \ Flags) ∩ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain f) ↔ t = trace z)
    {c : ℝ} (hbranch : ∀ z ∈ V, ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain f) → t ∈ Ico c (c + 1)) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k,
      volume ((trace ∘ Γ.val.1) '' ((Γ.val.1 ⁻¹' (d.quotientDomainᶜ \ Flags)) ∩
        (Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)) ∩ Γ.val.1 ⁻¹' V))) = 0 := by
  apply ae_all_iff.mpr
  intro k
  apply ae_parameter_local_band_tag_null_trace hsard hsch hG hU hdense π hπ
    hclosed hsurj hr d.domainEquiv d.basePoint he hTD hbad hV hinfty hFlags hM hf
    (fun θ => {x | (θ, x) ∈ d.levels i})
    (fun θ => (hH i).preimage (continuous_const.prodMk continuous_id)) hlevel
    hv henergy P (codePath d) (measurable_codePath d) (codePathLaw d P) rfl
    (Eventually.of_forall fun Γ => Γ.property.1.1) ρ hρ
    ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2 m hm hweight hvisits
    hband hmFree (fun Γ => Ioo (tagLeft (Γ.val.2 k)) (tagRight (Γ.val.2 k)))
    (fun _ => isOpen_Ioo) trace htrace hbranch
  filter_upwards [ranked_ae_code_level_singleton_on_tags rank hrank d hH _ hP hunique P ω hτ i] with Γ hΓ
  filter_upwards [hΓ] with θ hθ
  exact fun t ht => hθ k t ht
theorem ranked_ae_code_branch_free_level_incidence_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {I : Type*} [Countable I] (V : I → Set Sphere) (hV : ∀ j, IsOpen (V j))
    (hinfty : ∀ j, π OnePoint.infty ∉ closure (V j))
    (f : I → Sphere → ℝ) (bound : I → ℝ)
    (hbound : ∀ j z, z ∈ d.quotientDomain → |f j z| ≤ bound j)
    (hf : ∀ j, ContinuousOn (f j) (d.quotientDomain ∩ V j))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℂ => f j (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V j))
    (henergy : ∀ j, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V j,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f j (π (z : Sphere))) z‖ ^ 2) < ∞)
    (hband : ∀ j z, z ∈ d.quotientDomainᶜ ∩ V j → ENNReal.ofReal
      (limsup (f j) (𝓝[d.quotientDomain] z) - liminf (f j) (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (c : I → ℝ) (hbranch : ∀ j z, z ∈ V j → ∀ t,
      (z, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) → t ∈ Ico (c j) (c j + 1))
    (hlevel : ∀ j z, z ∈ V j → ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, z) ∈ d.levels i)
    (hcover : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ θ, (θ, x) ∈ d.levels i → ∃ j, x ∈ V j) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {θ | ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i} = 0 := by
  let trace (j : I) := realBoundaryTrace d.quotientDomain (f j)
  have htrace (j : I) (x : Sphere) (hx : x ∈ (d.quotientDomainᶜ \ Flags) ∩ V j) :
      ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) ↔ t = trace j x := by
    apply real_band_fiber_eq_trace_of_zero_width (hbound j)
      (by rw [hdense.closure_eq]; trivial)
    exact ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp
      ((hband j x ⟨hx.1.1, hx.2⟩).trans_eq (hmFree x hx.1)))
  apply ae_code_free_incidence_null_of_local_real_traces d P i (d.quotientDomainᶜ \ Flags)
    (fun x hx => hdust.symm ▸ hx.1) hm hweight hvisits hdeleteCover
    (fun n => disjoint_left.mpr fun x hx hxn => hx.2 (hdeletions n hxn))
    V f trace hcover hlevel htrace
  intro j
  exact ranked_ae_code_local_band_tag_trace_null rank hrank hsard hsch d hG hU hdense π hπ
    hclosed hsurj hr he hTD hbad Flags hFlags (V j) (hV j) (hinfty j)
    (f j) (hbound j) (hf j) (hv j) (henergy j) P ρ hρ hocc hρ2
    (d.levelWeights i) hm hweight hvisits
    (fun z hz => hband j z ⟨hFlagsB hz.1, hz.2⟩) hmFree hH hP hunique ω hτ i
    (hlevel j) (trace j) (htrace j) (hbranch j)
theorem ranked_ae_code_period_free_level_incidence_null
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {I : Type*} [Countable I] (V : I → Set Sphere) (hV : ∀ j, IsOpen (V j))
    (M : Set Sphere) (hinftyM : π OnePoint.infty ∉ M)
    (hboundary : M \ interior M ⊆ d.quotientDomain)
    (b : Sphere) (hb : b ∈ Flags)
    (hmask : ∀ θ x, (θ, x) ∈ d.levels i → x ∈ M)
    (hcoverM : M \ {b} ⊆ ⋃ j, V j)
    (f : I → Sphere → ℝ) (bound : I → ℝ)
    (hbound : ∀ j z, z ∈ d.quotientDomain → |f j z| ≤ bound j)
    (hf : ∀ j, ContinuousOn (f j) (d.quotientDomain ∩ V j))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℂ => f j (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V j))
    (henergy : ∀ j, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V j,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f j (π (z : Sphere))) z‖ ^ 2) < ∞)
    (hband : ∀ j z, z ∈ (d.quotientDomainᶜ ∩ M) ∩ V j → ENNReal.ofReal
      (limsup (f j) (𝓝[d.quotientDomain] z) - liminf (f j) (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hlevel : ∀ j z, z ∈ M ∩ V j → ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, z) ∈ d.levels i) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      volume {θ | ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i} = 0 := by
  let Free := d.quotientDomainᶜ \ Flags
  let F (j : I) := Free ∩ (M ∩ V j)
  let a (j : I) := realBoundaryTrace d.quotientDomain (f j)
  have htrace (j : I) (x : Sphere) (hx : x ∈ F j) :
      ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (f j)) ↔ t = a j x := by
    apply real_band_fiber_eq_trace_of_zero_width (hbound j)
      (by rw [hdense.closure_eq]; trivial)
    exact ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp
      ((hband j x ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩).trans_eq (hmFree x hx.1)))
  have hinside (x : Sphere) (hx : x ∈ Free ∩ M) : x ∈ interior M := by
    by_contra hn
    exact hx.1.1 (hboundary ⟨hx.2, hn⟩)
  have hselect (j : I) := countable_narrow_real_band_cover_closure
    (F := F j) (a := a j) (hbound j) ((hV j).inter isOpen_interior)
    (fun x hx => ⟨hx.2.2, hinside x ⟨hx.1, hx.2.1⟩⟩)
    (fun x hx t ht => (htrace j x hx t).mp ht)
  choose S N hSF hSc hcov hN using hselect
  let : ∀ j, Countable (S j) := fun j => (hSc j).to_subtype
  let J := Σ j, S j
  have hNV (q : J) : N q.1 q.2.val ⊆ V q.1 :=
    fun x hx => ((hN q.1 q.2.val q.2.property).2.2.1 (subset_closure hx)).1
  have hNM (q : J) : N q.1 q.2.val ⊆ M :=
    fun x hx => interior_subset (((hN q.1 q.2.val q.2.property).2.2.1 (subset_closure hx)).2)
  apply ranked_ae_code_branch_free_level_incidence_null rank hrank hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
    i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
    (fun q : J => N q.1 q.2.val)
    (fun q => (hN q.1 q.2.val q.2.property).1)
    (fun q hp => hinftyM (interior_subset
      (((hN q.1 q.2.val q.2.property).2.2.1 hp).2)))
    (fun q => f q.1) (fun q => bound q.1) (fun q => hbound q.1)
    (fun q => (hf q.1).mono (fun x hx => ⟨hx.1, hNV q hx.2⟩))
    (fun q => (hv q.1).mono (fun x hx => ⟨hx.1, hNV q hx.2⟩))
    (fun q => (lintegral_mono_set (show
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' N q.1 q.2.val) ⊆
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V q.1) from
        fun x hx => ⟨hx.1, hNV q hx.2⟩)).trans_lt (henergy q.1))
    (fun q z hz => hband q.1 z ⟨⟨hz.1, hNM q hz.2⟩, hNV q hz.2⟩)
    (fun q => a q.1 q.2.val - 1 / 2)
    (fun q => (hN q.1 q.2.val q.2.property).2.2.2)
    (fun q z hz => hlevel q.1 z ⟨hNM q hz, hNV q hz⟩)
  intro x hx θ hθ
  have hxM := hmask θ x hθ
  have hxb : x ≠ b := fun heq => hx.2 (heq ▸ hb)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcoverM ⟨hxM, hxb⟩)
  obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hcov j ⟨hx, hxM, hj⟩)
  exact ⟨⟨j, ⟨y, hyS⟩⟩, hxy⟩
theorem ranked_code_period_generic_levels
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {I : Type*} [Countable I] (V : I → Set Sphere) (hV : ∀ j, IsOpen (V j))
    (M : Set Sphere) (hM : IsClosed M) (hinftyM : π OnePoint.infty ∉ M)
    (hboundary : M \ interior M ⊆ d.quotientDomain)
    (b : Sphere) (hb : b ∈ Flags) (hbWeight : 1 ≤ d.levelWeights i b)
    (hmask : ∀ θ x, (θ, x) ∈ d.levels i → x ∈ M)
    (hcoverM : M \ {b} ⊆ ⋃ j, V j)
    (f : I → Sphere → ℝ) (bound : I → ℝ)
    (hbound : ∀ j z, z ∈ d.quotientDomain → |f j z| ≤ bound j)
    (hf : ∀ j, ContinuousOn (f j) (d.quotientDomain ∩ V j))
    (hv : ∀ j, ContDiffOn ℝ 1 (fun z : ℂ => f j (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V j))
    (henergy : ∀ j, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V j,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => f j (π (z : Sphere))) z‖ ^ 2) < ∞)
    (hband : ∀ j z, z ∈ (d.quotientDomainᶜ ∩ M) ∩ V j → ENNReal.ofReal
      (limsup (f j) (𝓝[d.quotientDomain] z) - liminf (f j) (𝓝[d.quotientDomain] z)) ≤
        d.levelWeights i z)
    (hlevel : ∀ j z, z ∈ M ∩ V j → ∀ θ,
      (z, θ) ∈ circleBandGraph d.quotientDomain (f j) ↔ (θ, z) ∈ d.levels i)
    (w : Sphere → UnitAddCircle)
    (hw : ∀ j x, x ∈ d.quotientDomain ∩ V j → (f j x : UnitAddCircle) = w x)
    (D : Set ℂ) (hD : IsOpen D) (hDG : ∀ z ∈ D, (z : Sphere) ∈ d.physicalDomain)
    (hDcover : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → π (z : Sphere) ∈ M → z ∈ D)
    (F : ℂ → UnitAddCircle) (hF : FiniteTransfer.SmoothCircleOn F D)
    (hFpull : ∀ z ∈ D, F z = w (π (z : Sphere)))
    (hFenergy : (∫⁻ z in D, ENNReal.ofReal ‖FiniteTransfer.circleFDeriv F z‖ ^ 2) < ∞) :
    (∫⁻ θ : UnitAddCircle, ∫⁻ Γ : BasePathCode d,
      pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1 ∂(P : Measure _)) < ∞ ∧
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  have hfree := ranked_ae_code_period_free_level_incidence_null rank hrank hsard hsch d hG hU hdense hdust
    π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
    i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
    V hV M hinftyM hboundary b hb hmask hcoverM f bound hbound hf hv henergy hband hlevel
  have hfinite : ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, Sphere)),
      physicalDomainLength d.domainEquiv d.basePoint γ < ∞ := by
    change ∀ᵐ γ ∂(P : Measure (BasePathCode d)).map (codePath d), _
    apply (ae_map_iff (measurable_codePath d).aemeasurable
      (measurableSet_finitePhysicalDomainLength d.domainEquiv hU d.basePoint)).mpr
    exact Eventually.of_forall fun Γ => Γ.property.1.1
  have hdomLevel (θ : UnitAddCircle) (x : Sphere)
      (hx : x ∈ d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) : x ∈ M ∧ w x = θ := by
    have hxM := hmask θ x hx.2
    have hxb : x ≠ b := fun heq => hFlagsB hb (heq ▸ hx.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcoverM ⟨hxM, hxb⟩)
    have hcg := (hlevel j x ⟨hxM, hj⟩ θ).mpr hx.2
    have heq := (circleBandGraph_of_continuousAt
      ((hf j).continuousAt ((hU.inter (hV j)).mem_nhds ⟨hx.1, hj⟩)) hx.1 θ).mp hcg
    exact ⟨hxM, (hw j x ⟨hx.1, hj⟩).symm.trans heq⟩
  have hdom := mean_masked_circle_domain_count_finite hcoarea d.domainEquiv hU d.basePoint
    π hπ he M hM hinftyM (fun θ => {x | (θ, x) ∈ d.levels i}) w hdomLevel
    D hD hDG hDcover F hF hFpull hFenergy (codePathLaw d P) hfinite ρ hρ
    ((meanPhysicalOccupation_codePathLaw d hU P).trans hocc) hρ2
  have hvol : ∀ x ∈ Flags, volume {θ : UnitAddCircle | (θ, x) ∈ d.levels i} ≤ d.levelWeights i x := by
    intro x hx
    by_cases hxM : x ∈ M
    · by_cases hxb : x = b
      · subst x
        exact (measure_mono (subset_univ _)).trans (by simpa [AddCircle.measure_univ] using hbWeight)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcoverM ⟨hxM, hxb⟩)
        have heq : {θ : UnitAddCircle | (θ, x) ∈ d.levels i} =
            {θ | (x, θ) ∈ circleBandGraph d.quotientDomain (f j)} :=
          Set.ext fun θ => (hlevel j x ⟨hxM, hj⟩ θ).symm
        rw [heq]
        exact (volume_circleBandGraph_incidence_le_budget (hbound j)
          (by rw [hdense.closure_eq]; trivial) le_rfl).trans
            (hband j x ⟨⟨hFlagsB hx, hxM⟩, hj⟩)
    · have hempty : {θ : UnitAddCircle | (θ, x) ∈ d.levels i} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun θ hθ => hxM (hmask θ x hθ)
      rw [hempty, measure_empty]
      exact bot_le
  have hflag := mean_flag_intersection_count_finite_of_support (hH i) Flags hFlags
    (d.levelWeights i) hvol (codePathLaw d P) hm hweight hvisits
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hfree' : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ᵐ θ : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (codePath d Γ) ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
    filter_upwards [hfree] with Γ hΓ
    exact ae_iff.mpr (by simpa only [not_not, codePath] using hΓ)
  have hbnd := mean_parameter_level_count_le_of_no_free_hits (hH i)
    d.quotientDomain Flags hσU hFlags P (codePath d) (measurable_codePath d) hfree'
  have hDmeas := measurable_sigmaCompact_restricted_relation_path_count hσU
    ((hH i).preimage continuous_swap)
  have hFmeas := measurable_flag_intersection_count (hH i) Flags hFlags
  have hdint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (d.quotientDomain ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hDmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  have hfint (θ : UnitAddCircle) :
      (∫⁻ Γ : BasePathCode d, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i})
        (codePath d Γ) ∂(P : Measure _)) =
      ∫⁻ γ, pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ
        ∂(codePathLaw d P : Measure _) := by
    have hmeas : Measurable (fun γ : C(PathTime, Sphere) =>
        pathImageCount (Flags ∩ {x | (θ, x) ∈ d.levels i}) γ) :=
      hFmeas.comp (measurable_id.prodMk measurable_const)
    rw [codePathLaw, ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map hmeas (measurable_codePath d)).symm
  have hmean : (∫⁻ θ : UnitAddCircle, ∫⁻ Γ : BasePathCode d,
      pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1 ∂(P : Measure _)) < ∞ := by
    apply hbnd.trans_lt
    apply ENNReal.add_lt_top.mpr
    constructor
    · simpa only [hdint] using hdom
    · simpa only [hfint] using hflag
  refine ⟨hmean, ?_⟩
  have hdisj : Disjoint d.quotientDomain Flags :=
    disjoint_left.mpr fun x hx hxf => hFlagsB hxf hx
  simpa only [codePath] using ae_level_parameter_free_avoidance (hH i)
    d.quotientDomain Flags hσU hFlags hdisj P (codePath d) (measurable_codePath d) hfree' hmean
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanBandWeight ===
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
 theorem SmoothMeanPeriodData.branch_width_le_dustWeight
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M B : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (hbS : b ∉ S) (hBU : B ⊆ Uᶜ)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hgraph : C.graph = periodBandGraph U M b Q.patch Q.branch)
    (i : Q.Index) {x : Sphere} (hx : x ∈ B ∩ M) (hxi : x ∈ Q.patch i) :
    ENNReal.ofReal (limsup (Q.branch i) (𝓝[U] x) -
      liminf (Q.branch i) (𝓝[U] x)) ≤ C.dustWeight x := by
  have hwidth : limsup (Q.branch i) (𝓝[U] x) -
      liminf (Q.branch i) (𝓝[U] x) ≤ 1 :=
    (Q.branch_width_le_hit hsch hsep A K hK hKS η F f hf hmap hdense h0 h1 hF i
      ⟨hx.2, hBU hx.1⟩ hxi).trans measureReal_le_one
  have hcompat : ∀ i j y, y ∈ Q.patch i → y ∈ Q.patch j → ∀ θ,
      (y, θ) ∈ circleBandGraph U (Q.branch i) ↔
        (y, θ) ∈ circleBandGraph U (Q.branch j) := by
    intro i j y hyi hyj θ
    obtain ⟨k, hk⟩ := Q.transition i j y hyi hyj
    exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hk) θ).symm
  have hsub : {θ : UnitAddCircle | (x, θ) ∈ circleBandGraph U (Q.branch i)} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (C.lower ⟨x, hx.1⟩) (C.upper ⟨x, hx.1⟩) := by
    intro θ hθ
    apply C.marked_fiber ⟨x, hx.1⟩
    rw [hgraph]
    exact (periodBandGraph_on_patch U M b Q.patch Q.branch
      (fun j hj => hbS (Q.patch_closure j (subset_closure hj))) hcompat hxi θ).mpr ⟨hx.2, hθ⟩
  simpa only [MaskedCoordinateData.dustWeight, dif_pos hx.1] using
    band_width_le_of_fiber_subset (fun y _ => Q.bounded i y)
      (show x ∈ closure U by rw [hdense.closure_eq]; trivial) hwidth hsub
 omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem masked_singular_weight_ge_one
    {G U M B : Set Sphere} {b : Sphere} {π : Sphere → Sphere}
    {I : Type*} (patch : I → Set Sphere) (branch : I → Sphere → ℝ)
    (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hgraph : C.graph = periodBandGraph U M b patch branch)
    (hb : b ∈ B) (hbM : b ∈ M) : 1 ≤ C.dustWeight b := by
  have hsub : (univ : Set UnitAddCircle) ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (C.lower ⟨b, hb⟩) (C.upper ⟨b, hb⟩) := by
    intro θ _
    apply C.marked_fiber ⟨b, hb⟩
    rw [hgraph]
    exact periodBandGraph_singular U M b patch branch hbM θ
  have h := (measure_mono (μ := (volume : Measure UnitAddCircle)) hsub).trans
    ((volume_addCircle_image_Icc_le _ _).trans
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  simpa only [MaskedCoordinateData.dustWeight, dif_pos hb, AddCircle.measure_univ, ENNReal.ofReal_one] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanCodeLevels ===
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
theorem SmoothMeanPeriodData.ranked_code_generic_levels
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (hsep : UnitDiskCrosscutSeparation)
    (S M : Set Sphere) (hS : IsOpen S) (hM : IsClosed M)
    (hinftyM : π OnePoint.infty ∉ M)
    (hboundary : M \ interior M ⊆ d.quotientDomain)
    (b : Sphere) (hb : b ∈ Flags) (hbM : b ∈ M) (hbS : b ∉ S)
    (hMS : M \ {b} ⊆ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hstrict : ∀ x ∈ M \ d.quotientDomain, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F
      d.physicalDomain d.quotientDomain S M b π)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (hgraph : C.graph = periodBandGraph d.quotientDomain M b Q.patch Q.branch)
    (hlevel : d.levels i = Prod.swap ⁻¹' C.graph)
    (hweights : d.levelWeights i = C.dustWeight) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  let : Countable Q.Index := Q.countableIndex
  let w : Sphere → UnitAddCircle := fun x =>
    diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x) + (Q.error x : UnitAddCircle)
  have hmiss (j : Q.Index) : b ∉ Q.patch j :=
    fun hj => hbS (Q.patch_closure j (subset_closure hj))
  have hcompat : ∀ j k x, x ∈ Q.patch j → x ∈ Q.patch k → ∀ θ,
      (x, θ) ∈ circleBandGraph d.quotientDomain (Q.branch j) ↔
        (x, θ) ∈ circleBandGraph d.quotientDomain (Q.branch k) := by
    intro j k x hj hk θ
    obtain ⟨m, hm⟩ := Q.transition j k x hj hk
    exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hm) θ).symm
  have hlocal (j : Q.Index) (x : Sphere) (hx : x ∈ M ∩ Q.patch j) (θ : UnitAddCircle) :
      (x, θ) ∈ circleBandGraph d.quotientDomain (Q.branch j) ↔
        (θ, x) ∈ d.levels i := by
    rw [hlevel, mem_preimage, Prod.swap_prod_mk, hgraph,
      periodBandGraph_on_patch _ _ _ _ _ hmiss hcompat hx.2]
    exact (and_iff_right hx.1).symm
  have hband (j : Q.Index) (x : Sphere)
      (hx : x ∈ (d.quotientDomainᶜ ∩ M) ∩ Q.patch j) :
      ENNReal.ofReal (limsup (Q.branch j) (𝓝[d.quotientDomain] x) -
        liminf (Q.branch j) (𝓝[d.quotientDomain] x)) ≤ d.levelWeights i x := by
    rw [hweights]
    exact Q.branch_width_le_dustWeight hsch hsep A K hK hKS η F f hf hmap hdense hbS
      (by rw [hdust]) h0 hstrict hF C hgraph j ⟨hdust.symm ▸ hx.1.1, hx.1.2⟩ hx.2
  have hw (j : Q.Index) (x : Sphere) (hx : x ∈ d.quotientDomain ∩ Q.patch j) :
      (Q.branch j x : UnitAddCircle) = w x := by
    have hxS := Q.patch_closure j (subset_closure hx.2)
    dsimp only [w]
    rw [Q.branch_value j x hx.2, AddCircle.coe_add]
    congr 1
    rw [← diskMeanCircle_projection hsch hsep K hK hKS (η.map hf.aemeasurable),
      upperHalfPlaneClamp_val (logarithmicCutChart_nonneg (Q.angle j) (h1 x hxS)),
      logarithmicCutChart_projection (Q.angle j) (h0 x hxS)]
  exact (ranked_code_period_generic_levels rank hrank hcoarea hsard hsch d
    hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
    i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
    Q.patch Q.patch_open M hM hinftyM hboundary b hb
    (by
      rw [hweights]
      exact masked_singular_weight_ge_one Q.patch Q.branch C hgraph
        (hdust.symm ▸ hFlagsB hb) hbM)
    (fun θ x hx => by
      rw [hlevel, mem_preimage, Prod.swap_prod_mk, hgraph] at hx
      exact hx.1)
    (hMS.trans Q.cover) Q.branch Q.bound (fun j x _ => Q.bounded j x)
    Q.continuous Q.branch_smooth Q.branch_energy hband hlocal w hw
    (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S)
    ((hG.preimage OnePoint.continuous_coe).inter
      (hS.preimage (hπ.comp OnePoint.continuous_coe)))
    (fun _ hz => hz.1)
    (fun z hzG hzM => ⟨hzG, hMS ⟨hzM, fun heq => hFlagsB hb (heq ▸
      (show π (z : Sphere) ∈ d.quotientDomain from
        (he ⟨z, hzG⟩) ▸ (d.domainEquiv ⟨z, hzG⟩).property))⟩⟩)
    Q.physical Q.physical_smooth
    (fun z hz => Q.physical_value z hz.1 hz.2) Q.physical_energy).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedLevelPresentation ===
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
public structure RealCoordinatePresentation (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val)) where
  coordinate : PhysicalRealCoordinate d π
  graph_eq : C.graph = circleBandGraph d.quotientDomain coordinate.quotient
  mask_eq_univ : C.mask = univ
  physical_eq : ∀ x, (coordinate.physical x : UnitAddCircle) = C.physical x
  band_width : ∀ s, C.upper s - C.lower s =
    limsup coordinate.quotient (𝓝[d.quotientDomain] s.val) -
      liminf coordinate.quotient (𝓝[d.quotientDomain] s.val)
  compactSupport : Set ℂ
  isCompact_support : IsCompact compactSupport
  zero_off : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → z ∉ compactSupport →
    coordinate.quotient (π (z : Sphere)) = 0
  zero_infty : OnePoint.infty ∈ d.physicalDomain → coordinate.quotient (π OnePoint.infty) = 0
public structure MeanCoordinatePresentation (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val)) where
  arcs : Set C(PathTime, Sphere)
  diskArcs : Set C(PathTime, ℂ)
  compact_diskArcs : IsCompact diskArcs
  terminal_diskArcs : diskArcs ⊆ diskTerminalArcSet
  law : ProbabilityMeasure arcs
  map : C(Sphere, ℂ)
  arcMap : arcs → diskArcs
  measurable_arcMap : Measurable arcMap
  arcMap_eq : ∀ γ : arcs, (arcMap γ).val = map.comp γ.val
  neighborhood : Set Sphere
  mask : Set Sphere
  open_neighborhood : IsOpen neighborhood
  closed_mask : IsClosed mask
  excludes_infty : π OnePoint.infty ∉ mask
  boundary_domain : mask \ interior mask ⊆ d.quotientDomain
  singular : Sphere
  singular_eq : (C.singular : Sphere) = singular
  singular_dust : singular ∈ d.dust
  singular_mask : singular ∈ mask
  singular_outside : singular ∉ neighborhood
  punctured_mask : mask \ {singular} ⊆ neighborhood
  nonzero : ∀ x ∈ neighborhood, map x ≠ 0
  unit_bound : ∀ x ∈ neighborhood, ‖map x‖ ≤ 1
  strict_bound : ∀ x ∈ mask \ d.quotientDomain, ‖map x‖ < 1
  injective_arcs : ∀ γ : arcs, InjOn map (range γ.val ∪ neighborhood)
  mean : SmoothMeanPeriodData hsch diskArcs terminal_diskArcs (law.map measurable_arcMap.aemeasurable) map
    d.physicalDomain d.quotientDomain neighborhood mask singular π
  graph_eq : C.graph = periodBandGraph d.quotientDomain mask singular mean.patch mean.branch
public abbrev SelectedLevelPresentation (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val)) :=
  Sum (RealCoordinatePresentation d π C) (MeanCoordinatePresentation hsch d π C)
variable [BorelSpace C(PathTime, Sphere)]
theorem SelectedLevelPresentation.generic_levels
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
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
    (i : ℕ) (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) => d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hmFree : ∀ z ∈ d.quotientDomainᶜ \ Flags, d.levelWeights i z = 0)
    (hdeleteCover : ∀ x ∈ support (d.levelWeights i), ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hH : ∀ j, IsClosed (d.levels j))
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (hsep : UnitDiskCrosscutSeparation)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (R : SelectedLevelPresentation hsch d π C)
    (hlevel : d.levels i = Prod.swap ⁻¹' C.graph)
    (hweights : d.levelWeights i = C.dustWeight)
    (hsingular : (C.singular : Sphere) ∈ Flags) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ Γ : BasePathCode d, pathImageCount {x | (θ, x) ∈ d.levels i} Γ.val.1
        ∂(P : Measure _)) < ∞ ∧
      ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
        ¬ ∃ x ∈ range Γ.val.1 ∩ (d.quotientDomainᶜ \ Flags), (θ, x) ∈ d.levels i := by
  cases R with
  | inl Q =>
      exact Q.coordinate.ranked_code_generic_levels rank hrank hcoarea hsard hsch d
        hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
        i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
        C Q.graph_eq hlevel hweights Q.isCompact_support Q.zero_off Q.zero_infty
  | inr Q =>
      exact Q.mean.ranked_code_generic_levels rank hrank hcoarea hsard hsch d
        hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
        i hm hweight hvisits hmFree hdeleteCover hdeletions hH hP hunique ω hτ
        Q.arcs Q.diskArcs Q.compact_diskArcs Q.terminal_diskArcs Q.law Q.map Q.arcMap
        Q.measurable_arcMap Q.arcMap_eq hsep Q.neighborhood Q.mask Q.open_neighborhood
        Q.closed_mask Q.excludes_infty Q.boundary_domain Q.singular (Q.singular_eq ▸ hsingular)
        Q.singular_mask Q.singular_outside Q.punctured_mask Q.nonzero Q.unit_bound Q.strict_bound
        Q.injective_arcs C Q.graph_eq hlevel hweights
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealSeedPresentation ===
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
 public def UngatedRealTest.levelPresentation
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    (R : UngatedRealTest d π EStar)
    (hπ : Continuous π) (hinfty : π OnePoint.infty ∈ interior EStar)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (hgraph : C.graph = circleBandGraph d.quotientDomain R.coordinate.quotient)
    (hmask : C.mask = univ)
    (hphysical : ∀ x, (R.coordinate.physical x : UnitAddCircle) = C.physical x)
    (hwidth : ∀ s, C.upper s - C.lower s =
      limsup R.coordinate.quotient (𝓝[d.quotientDomain] s.val) -
        liminf R.coordinate.quotient (𝓝[d.quotientDomain] s.val)) :
    RealCoordinatePresentation d π C where
  coordinate := R.coordinate
  graph_eq := hgraph
  mask_eq_univ := hmask
  physical_eq := hphysical
  band_width := hwidth
  compactSupport := ((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' interior EStar)ᶜ
  isCompact_support := isCompact_finite_preimage
    (isOpen_interior.preimage hπ).isClosed_compl (fun h => h hinfty)
  zero_off := by
    intro z _ hz
    apply R.zero
    apply interior_subset
    by_contra hn
    exact hz hn
  zero_infty := fun _ => R.zero _ (interior_subset hinfty)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SelectableMaskedCoordinate ===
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
public structure SelectableMaskedCoordinate (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere) where
  coordinate : MaskedCoordinateData d.physicalDomain d.quotientDomain π
    (fun x : d.dust => x.val)
  flags : Set Sphere
  flags_countable : flags.Countable
  flags_dust : flags ⊆ d.dust
  weight_support : support coordinate.dustWeight ⊆ flags
  singular_marked : (coordinate.singular : Sphere) ∈ flags
  domain_unique : ∀ x ∈ d.quotientDomain,
    {t : UnitAddCircle | (x, t) ∈ coordinate.graph}.Subsingleton
  weighted : ∀ (g : Sphere → ℝ≥0∞), Measurable g →
    (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞ →
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ p in d.physicalDomain ∩ π ⁻¹' {x | (x, θ) ∈ coordinate.graph},
        g p ∂(μH[1] : Measure Sphere)) < ∞
namespace SelectableMaskedCoordinate
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
public def CompatibleWith (c : SelectableMaskedCoordinate d π)
    (A : Set (SelectableMaskedCoordinate d π)) : Prop :=
  (∀ a ∈ A, a.flags ⊆ c.flags) ∧
  ∀ (n : ℕ) (q : Fin n → SelectableMaskedCoordinate d π), (∀ i, q i ∈ A) →
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (d.dust \ c.flags) c.coordinate.graph
        (fun i : Fin n => (q i).coordinate.graph) id) = 0
theorem CompatibleWith.mono {c : SelectableMaskedCoordinate d π}
    {A B : Set (SelectableMaskedCoordinate d π)}
    (h : c.CompatibleWith B) (hAB : A ⊆ B) : c.CompatibleWith A :=
  ⟨fun a ha => h.1 a (hAB ha), fun n q hq => h.2 n q (fun i => hAB (hq i))⟩
public def priorLevels (c : ℕ → SelectableMaskedCoordinate d π) :
    PriorLevelFamily d.physicalDomain π where
  graph i := (c i).coordinate.graph
  closed i := (c i).coordinate.graph_closed
  weighted i := (c i).weighted
public def pathData (c : ℕ → SelectableMaskedCoordinate d π) : PathCodeData Sphere Sphere :=
  maskedLevelData d π (fun i => (c i).coordinate)
theorem point_bound (c : ℕ → SelectableMaskedCoordinate d π)
    (hBU : d.dustᶜ ⊆ d.quotientDomain) (i : ℕ) (x : Sphere) :
    volume {t | (t, x) ∈ (pathData c).levels i} ≤ (pathData c).levelWeights i x :=
  maskedLevelData.point_bound _ hBU (fun i => (c i).domain_unique) i x
theorem weight_finite (c : ℕ → SelectableMaskedCoordinate d π) (i : ℕ) :
    (∑' x, (pathData c).levelWeights i x ^ 2) < ∞ :=
  maskedLevelData.weight_finite _ i
theorem common_flags (c : ℕ → SelectableMaskedCoordinate d π) :
    (⋃ i, (c i).flags).Countable ∧ (⋃ i, (c i).flags) ⊆ d.dust ∧
      ∀ i, support ((pathData c).levelWeights i) ⊆ ⋃ j, (c j).flags := by
  refine ⟨countable_iUnion (fun i => (c i).flags_countable), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (c i).flags_dust hi
  · intro i x hx
    exact mem_iUnion.mpr ⟨i, (c i).weight_support hx⟩
theorem unique_free_trace (c : ℕ → SelectableMaskedCoordinate d π)
    (x : Sphere) (hx : x ∈ d.dust \ ⋃ i, (c i).flags) (i : ℕ) (a b : UnitAddCircle)
    (ha : (a, x) ∈ (pathData c).levels i) (hb : (b, x) ∈ (pathData c).levels i) : a = b :=
  maskedLevelData.unique_free_trace _ _ (common_flags c).2.2 x hx i a b ha hb
end SelectableMaskedCoordinate
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem SmoothMeanPeriodData.domain_fiber_subsingleton
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} {b : Sphere} {π : Sphere → Sphere}
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (x : Sphere) (hx : x ∈ U) :
    {t : UnitAddCircle | (x, t) ∈ periodBandGraph U M b Q.patch Q.branch}.Subsingleton := by
  intro a ha b hb
  exact ((Q.domain_value x hx a).mp ha).2.symm.trans ((Q.domain_value x hx b).mp hb).2
namespace SelectableMaskedCoordinate
 theorem exists_of_mean
    (hcoarea : WeightedPlanarScalarCoarea) (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hG : IsOpen d.physicalDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ d.physicalDomain → π (z : Sphere) ∈ d.quotientDomain)
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    (S M : Set Sphere) (hS : IsOpen S) (b : Sphere) (hbU : b ∉ d.quotientDomain)
    (hMS : M \ {b} ⊆ S)
    (Q : SmoothMeanPeriodData hsch K hKS η F d.physicalDomain d.quotientDomain S M b π)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π (fun x : d.dust => x.val))
    (hgraph : C.graph = periodBandGraph d.quotientDomain M b Q.patch Q.branch)
    (flags : Set Sphere) (hflags : flags.Countable) (hflagsB : flags ⊆ d.dust) :
    ∃ c : SelectableMaskedCoordinate d π, c.coordinate = C ∧ flags ⊆ c.flags := by
  obtain ⟨Z, hZ, hfZ, hZB, hsing, hweights⟩ :=
    maskedLevelData.exists_countable_flags (fun _ => C) flags hflags hflagsB
  refine ⟨{
    coordinate := C
    flags := Z
    flags_countable := hZ
    flags_dust := hZB
    weight_support := hweights 0
    singular_marked := hsing 0
    domain_unique := ?_
    weighted := ?_ }, rfl, hfZ⟩
  · intro x hx
    rw [hgraph]
    exact Q.domain_fiber_subsingleton hsch K hKS η F x hx
  · intro g hg henergy
    rw [hgraph]
    exact Q.ae_finite_weighted_levels hcoarea hsch K hKS η F hG hS hbU hMS hπ hPU
      g hg henergy
 theorem exists_of_real
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (Q : PhysicalRealCoordinate d π)
    (C : MaskedCoordinateData d.physicalDomain d.quotientDomain π (fun x : d.dust => x.val))
    (hgraph : C.graph = circleBandGraph d.quotientDomain Q.quotient)
    (flags : Set Sphere) (hflags : flags.Countable) (hflagsB : flags ⊆ d.dust) :
    ∃ c : SelectableMaskedCoordinate d π, c.coordinate = C ∧ flags ⊆ c.flags := by
  obtain ⟨Z, hZ, hfZ, hZB, hsing, hweights⟩ :=
    maskedLevelData.exists_countable_flags (fun _ => C) flags hflags hflagsB
  refine ⟨{
    coordinate := C
    flags := Z
    flags_countable := hZ
    flags_dust := hZB
    weight_support := hweights 0
    singular_marked := hsing 0
    domain_unique := ?_
    weighted := ?_ }, rfl, hfZ⟩
  · intro x hx a ha b hb
    rw [hgraph] at ha hb
    exact ((circleBandGraph_on_open hU Q.quotient_continuous hx).mp ha).symm.trans
      ((circleBandGraph_on_open hU Q.quotient_continuous hx).mp hb)
  · intro g hg henergy
    rw [hgraph]
    exact physicalRealCoordinate_ae_finite_weighted_levels hcoarea d hU hG π
      (fun x => (he x).symm) Q g hg henergy
end SelectableMaskedCoordinate
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.OrderedMaskedSelection ===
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
 public def orderedSelectedCoordinates {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π) {T : Type*}
    (data : T → SelectableMaskedCoordinate d π) (q : ℕ → Option T) :
    ℕ ⊕ₗ ℕ → SelectableMaskedCoordinate d π :=
  fun j => match ofLex j with
    | .inl n => seed n
    | .inr n => (q n).elim (seed 0) data
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem freeComponentFailure_mono_free {X T I J : Type*} [TopologicalSpace X]
    {F K : Set X} (hFK : F ⊆ K) (N : Set (X × T)) (R : I → Set (X × T)) (labels : J → I) :
    freeComponentFailure F N R labels ⊆ freeComponentFailure K N R labels := by
  rintro _ ⟨⟨x, t, θ⟩, h, rfl⟩
  exact ⟨(x, t, θ), ⟨hFK h.1, h.2⟩, rfl⟩
 theorem orderedSelectedCoordinates_compatibility
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π)
    (hzero : (seed 0).coordinate.graph = circleBandGraph d.quotientDomain (fun _ => 0))
    (hseed : ∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
          (fun k => (seed k).coordinate.graph) labels) = 0)
    {T : Type*} (data : T → SelectableMaskedCoordinate d π)
    (A : ℕ → Set T) (q : ℕ → Option T)
    (hq : ∀ n c, q n = some c ↔ c ∈ A (n + 1) \ A n)
    (hpref : ∀ n c, c ∈ A n ↔ ∃ k < n, q k = some c)
    (hnew : ∀ n c, c ∈ A (n + 1) \ A n →
      (data c).CompatibleWith (range seed ∪ data '' A n)) :
    let D := orderedSelectedCoordinates seed data q
    ∀ (j : ℕ ⊕ₗ ℕ) (n : ℕ) (labels : Fin n → ℕ ⊕ₗ ℕ),
      (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
          (fun k => (D k).coordinate.graph) labels) = 0 := by
  let D := orderedSelectedCoordinates seed data q
  have hseedflags : (⋃ k, (seed k).flags) ⊆ ⋃ k, (D k).flags := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Sum.inlₗ k, hk⟩
  dsimp only
  intro j n labels hlt
  change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
    (freeComponentFailure (d.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
      (fun k => (D k).coordinate.graph) labels) = 0
  induction j using Lex.rec with
  | h j =>
    cases j with
    | inl j =>
      let inds (i : Fin n) : ℕ := (ofLex (labels i)).elim id (fun _ => 0)
      have hind (i : Fin n) : inds i < j ∧ D (labels i) = seed (inds i) := by
        cases h : ofLex (labels i) with
        | inl k =>
          have hlabel : labels i = Sum.inlₗ k := by
            simpa only [toLex_ofLex] using congrArg toLex h
          have hk : k < j := Sum.Lex.inl_lt_inl_iff.mp (by simpa only [hlabel] using hlt i)
          exact ⟨by simpa only [inds, h, Sum.elim_inl, id_eq] using hk, by simp only [D, orderedSelectedCoordinates, inds, hlabel, ofLex_toLex, Sum.elim_inl, id_eq]⟩
        | inr k =>
          have hlabel : labels i = Sum.inrₗ k := by
            simpa only [toLex_ofLex] using congrArg toLex h
          exact (Sum.Lex.not_inr_lt_inl (by simpa only [hlabel] using hlt i)).elim
      have hz := hseed j n inds (fun i => (hind i).1)
      rw [UngatedRealTest.freeComponentFailure_congr_selected
        (d.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
        (fun k => (seed k).coordinate.graph) (fun k => (D k).coordinate.graph)
        inds labels (fun i => congrArg (fun c => c.coordinate.graph) (hind i).2.symm)] at hz
      exact measure_mono_null (freeComponentFailure_mono_free
        (show d.dust \ (⋃ k, (D k).flags) ⊆ d.dust \ (⋃ k, (seed k).flags) from
          fun _ hx => ⟨hx.1, fun hm => hx.2 (hseedflags hm)⟩) _ _ labels) hz
    | inr j =>
      cases hj : q j with
      | none =>
        change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (d.dust \ ⋃ k, (D k).flags)
            ((q j).elim (seed 0) data).coordinate.graph (fun k => (D k).coordinate.graph) labels) = 0
        rw [hj, Option.elim_none, hzero]
        exact zero_coordinate_compatibility _ _ _ n labels
      | some b =>
        have hb := hnew j b ((hq j b).mp hj)
        have hprev (i : Fin n) : D (labels i) ∈ range seed ∪ data '' A j := by
          cases hi : ofLex (labels i) with
          | inl k =>
            have hlabel : labels i = Sum.inlₗ k := by
              simpa only [toLex_ofLex] using congrArg toLex hi
            exact Or.inl ⟨k, by simp only [D, orderedSelectedCoordinates, hlabel, ofLex_toLex]⟩
          | inr k =>
            have hlabel : labels i = Sum.inrₗ k := by
              simpa only [toLex_ofLex] using congrArg toLex hi
            have hk : k < j := Sum.Lex.inr_lt_inr_iff.mp (by simpa only [hlabel] using hlt i)
            cases hqk : q k with
            | none =>
              apply Or.inl
              exact ⟨0, by simp only [D, orderedSelectedCoordinates, hlabel, ofLex_toLex,
                hqk, Option.elim_none]⟩
            | some a =>
              apply Or.inr
              refine ⟨a, (hpref j a).mpr ⟨k, hk, hqk⟩, ?_⟩
              simp only [D, orderedSelectedCoordinates, hlabel, ofLex_toLex, hqk, Option.elim_some]
        have hz := hb.2 n (fun i => D (labels i)) hprev
        have hbf : (data b).flags ⊆ ⋃ k, (D k).flags := by
          intro x hx
          apply mem_iUnion.mpr
          refine ⟨Sum.inrₗ j, ?_⟩
          simpa only [D, orderedSelectedCoordinates, ofLex_toLex, hj, Option.elim_some] using hx
        change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (d.dust \ ⋃ k, (D k).flags)
            ((q j).elim (seed 0) data).coordinate.graph (fun k => (D k).coordinate.graph) labels) = 0
        rw [hj, Option.elim_some]
        apply measure_mono_null (freeComponentFailure_mono_free
          (show d.dust \ (⋃ k, (D k).flags) ⊆ d.dust \ (data b).flags from
            fun _ hx => ⟨hx.1, fun hm => hx.2 (hbf hm)⟩) _ _ labels)
        exact hz
 public def orderedSelectedCoordinates_realSubfamily
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π) {T : Type*}
    (data : T → SelectableMaskedCoordinate d π) (q : ℕ → Option T)
    (R : RealCoordinateSubfamily (fun i => (seed i).coordinate) id) :
    RealCoordinateSubfamily
      (fun j => (orderedSelectedCoordinates seed data q j).coordinate)
      (fun i : ℕ => (Sum.inlₗ i : ℕ ⊕ₗ ℕ)) where
  physical := R.physical
  quotient := R.quotient
  bound := R.bound
  bounded := R.bounded
  full_mask := R.full_mask
  smooth := R.smooth
  energy := R.energy
  pullback := R.pullback
  projection := R.projection
  width := R.width
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectableRealFamily ===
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
 theorem exists_selectable_real_family
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) (p : d.dust) (EStar : Set Sphere)
    (c : ℕ → UngatedRealTest d π EStar)
    (hc0 : (c 0).coordinate.quotient = fun _ => 0)
    (M : Set Sphere) (hM : M.Countable) (hMB : M ⊆ d.dust)
    (hcompat : OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M)) :
    ∃ seed : ℕ → SelectableMaskedCoordinate d π,
      (∀ i, M ⊆ (seed i).flags) ∧
      (∀ i, (seed i).coordinate.graph = circleBandGraph d.quotientDomain (c i).coordinate.quotient) ∧
      (∀ i x, (seed i).coordinate.physical x = ((c i).coordinate.physical x : UnitAddCircle)) ∧
      (∀ i s, (seed i).coordinate.lower s = liminf (c i).coordinate.quotient (𝓝[d.quotientDomain] s.val) ∧
        (seed i).coordinate.upper s = limsup (c i).coordinate.quotient (𝓝[d.quotientDomain] s.val)) ∧
      (seed 0).coordinate.graph = circleBandGraph d.quotientDomain (fun _ => 0) ∧
      (∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
        (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (d.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
            (fun k => (seed k).coordinate.graph) labels) = 0) ∧
      Nonempty (RealCoordinateSubfamily (fun i => (seed i).coordinate) id) := by
  have hempty (j n : ℕ) (labels : Fin n → ℕ) (_ : ∀ i, labels i < j) :
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ d.dust)
          (circleBandGraph d.quotientDomain (c j).coordinate.quotient)
          (fun k => circleBandGraph d.quotientDomain (c k).coordinate.quotient) labels) = 0 := by
    simp [freeComponentFailure]
  let F := realCoordinateFamily d hU hdense π he hB (fun i => (c i).coordinate)
    d.dust (Subset.refl _) (fun i => (c i).weight) (fun i => (c i).weight_finite)
    (fun _ _ hx _ => hx) (fun i => (c i).band_bound) hempty
  let C (i : ℕ) : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val) := F.maskedCoordinate hG p i
  have hex (i : ℕ) : ∃ q : SelectableMaskedCoordinate d π,
      q.coordinate = C i ∧ M ⊆ q.flags :=
    SelectableMaskedCoordinate.exists_of_real hcoarea d hU hG π he (c i).coordinate
      (C i) rfl M hM hMB
  let seed (i : ℕ) := (hex i).choose
  have hC (i : ℕ) : (seed i).coordinate = C i := (hex i).choose_spec.1
  have hmark (i : ℕ) : M ⊆ (seed i).flags := (hex i).choose_spec.2
  have hgraph (i : ℕ) : (seed i).coordinate.graph =
      circleBandGraph d.quotientDomain (c i).coordinate.quotient := by rw [hC]; rfl
  refine ⟨seed, hmark, hgraph, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    rw [hC]
    rfl
  · intro i s
    rw [hC]
    exact ⟨rfl, rfl⟩
  · rw [hgraph, hc0]
  · intro j n labels hlt
    have hz := hcompat j n labels hlt
    have hrel : levelRelation (realTestLevelData d c).levels =
        fun i => (seed i).coordinate.graph := by
      funext i
      rw [realTestLevelData.level_relation, hgraph]
    rw [hrel] at hz
    apply measure_mono_null (freeComponentFailure_mono_free ?_ _ _ labels) hz
    intro x hx
    exact ⟨hx.1, fun hm => hx.2 (mem_iUnion.mpr ⟨0, hmark 0 hm⟩)⟩
  · have heq : (fun i => (seed i).coordinate) = C := funext hC
    rw [heq]
    exact ⟨F.realSubfamily hG p⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PresentedRealSeed ===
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
 theorem exists_presented_real_seed
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) (p : d.dust) (EStar : Set Sphere)
    (hinfty : π OnePoint.infty ∈ interior EStar)
    (c : ℕ → UngatedRealTest d π EStar)
    (hc0 : (c 0).coordinate.quotient = fun _ => 0)
    (M : Set Sphere) (hM : M.Countable) (hMB : M ⊆ d.dust)
    (hcompat : OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M)) :
    ∃ seed : ℕ → SelectableMaskedCoordinate d π,
      (∀ i, M ⊆ (seed i).flags) ∧
      (seed 0).coordinate.graph = circleBandGraph d.quotientDomain (fun _ => 0) ∧
      (∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
        (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (d.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
            (fun k => (seed k).coordinate.graph) labels) = 0) ∧
      ∃ P : ∀ i, RealCoordinatePresentation d π (seed i).coordinate,
        ∀ i, (P i).coordinate = (c i).coordinate := by
  obtain ⟨seed, hflags, hgraph, hphysical, hbands, hzero, hcomp, ⟨hR⟩⟩ :=
    exists_selectable_real_family hcoarea d hU hG hdense π he hB p EStar c hc0 M hM hMB hcompat
  refine ⟨seed, hflags, hzero, hcomp, ?_⟩
  let P (i : ℕ) : RealCoordinatePresentation d π (seed i).coordinate :=
    (c i).levelPresentation hπ hinfty (seed i).coordinate (hgraph i) ?_
      (fun x => (hphysical i x).symm) ?_
  · refine ⟨P, fun _ => rfl⟩
  · exact hR.full_mask i
  · intro s
    rw [(hbands i s).1, (hbands i s).2]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SelectedBarrierRange ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace GradedRealTest
theorem exists_compatible_of_small_barrier
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (S : Set (UngatedRealTest d π EStar))
    (hselected : ∀ a ∈ S, ∃ i, c i = a)
    {regions : ℕ → Set Sphere}
    (hopen : ∀ n, IsOpen (regions n))
    (R : CompatibleRealBarrier (realTestLevelData d c) π
      (realTestLevelData.previous c) M EStar regions
      (fun _ => ((0 : ℂ) : Sphere)) univ)
    (k : ℕ) (hsmall : R.controlledSize < ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    ∃ b : GradedRealTest d π EStar,
      b.toUngatedRealTest.CompatibleWith S ∧ b.grade = k ∧ b.region = regions R.level := by
  classical
  let labels (a : UngatedRealTest d π EStar) : ℕ :=
    if h : ∃ i, c i = a then Classical.choose h else 0
  have hlabels (a) (ha : a ∈ S) : c (labels a) = a := by
    have h := hselected a ha
    dsimp only [labels]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let R' : CompatibleRealBarrier d π (fun i => (c i).coordinate) M EStar regions
      (fun _ => ((0 : ℂ) : Sphere)) univ :=
    R.rebase rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  let b : GradedRealTest d π EStar :=
    { toUngatedRealTest := UngatedRealTest.of_barrier R' (hopen R'.level)
      grade := k
      small := by
        rw [UngatedRealTest.size_of_barrier]
        exact hsmall }
  refine ⟨b, ?_, rfl, rfl⟩
  apply UngatedRealTest.of_barrier_compatible R' (hopen R'.level) _ labels
  · intro a ha
    rw [← hlabels a ha]
    exact hM (labels a)
  · intro a ha
    rw [hlabels a ha]
end GradedRealTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableUncoveredSeededEnds ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_uncovered_test_endpoints_of_range
    (hcross : UnitDiskAlternatingContinua)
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
    (P : Set Sphere) (hPB : P ⊆ d.dust)
    {g₀ : ℂ → ℝ≥0∞}
    (D : ∀ p : P, ℕ → WeightedCollar d.physicalDomain π d.dust p.val g₀)
    (hnest : ∀ p n, closure (D p (n + 1)).region ⊆ (D p n).region)
    (hshrink : ∀ p : P, ∀ V ∈ 𝓝 p.val, ∃ k : ℕ,
      ∀ n ≥ k, closure (D p n).region ⊆ V)
    (hED : ∀ p, Disjoint d.anchor (closure (D p 0).region))
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (A : Set (GradedRealTest d π EStar)) (k : ℕ)
    (hmiss : ∀ p ∈ P, p ∈ uncoveredTestEnds A k)
    (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere)
    (hcover : ∀ b : GradedRealTest d π EStar, b.toUngatedRealTest.CompatibleWith (range c) →
      ∀ x ∈ b.toUngatedRealTest.openEnds,
        ∃ a ∈ A, a.grade = b.grade ∧ x ∈ a.toUngatedRealTest.openEnds)
    (hMc : M.Countable) (hMB : M ⊆ d.dust)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (hcompat : OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M))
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
    : P.Countable := by
  let e := realTestLevelData d c
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  apply countable_unavailable_endpoints hcross hcoarea hLusin hsard hsch
    e hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad hinf
    EStar hE hEU hEStar hEStarE hinfE P hPB D hnest hshrink hED hfiber harcs
    (realTestLevelData.previous c) (fun _ => rfl)
    (realTestLevelData.weight_finite c) (realTestLevelData.point_bound c hU hdense hBU)
    M hMc hMB (realTestLevelData.marked_weights c M hM) hcompat
    (realTestLevelData.unique_free_trace c hdense M hM) C hC hderiv
    hstandard hpath ω hω hωsum hdual hlift (ENNReal.ofReal (1 / ((k : ℝ) + 1)))
    (ENNReal.ofReal_pos.mpr hk)
  intro p R
  by_contra h
  have hsmall : R.controlledSize < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    lt_of_not_ge h
  obtain ⟨b, hb, hbk, hbreg⟩ := GradedRealTest.exists_compatible_of_small_barrier
    c M hM (range c) (fun _ h => h) (fun n => (D p n).isOpen_region hπ hclosed hsurj hr) R k hsmall
  have hpreg : p.val ∈ (D p R.level).region :=
    (D p R.level).point_mem_region hsurj (fun hp => hinfty (hp ▸ hPB p.property))
  have hpopen : (⟨p.val, hPB p.property⟩ : d.dust) ∈ b.toUngatedRealTest.openEnds := by
    change p.val ∈ b.region
    rwa [hbreg]
  obtain ⟨a, ha, hak, hpa⟩ := hcover b hb _ hpopen
  exact (hmiss p.val p.property).2 a ha (hak.trans hbk) hpa
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SeededGradedRealSelection ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace GradedRealTest
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
public def AllowedWith (S : Set (UngatedRealTest d π EStar))
    (A : Set (GradedRealTest d π EStar)) (c : GradedRealTest d π EStar) : Prop :=
  c.toUngatedRealTest.CompatibleWith (S ∪ toUngatedRealTest '' A)
theorem AllowedWith.mono {S : Set (UngatedRealTest d π EStar)}
    {A B : Set (GradedRealTest d π EStar)} {c : GradedRealTest d π EStar}
    (h : AllowedWith S B c) (hAB : A ⊆ B) : AllowedWith S A c :=
  UngatedRealTest.CompatibleWith.mono h (union_subset_union_right _ (image_mono hAB))
theorem exists_countable_selection_with (S : Set (UngatedRealTest d π EStar)) :
    ∃ A : ℕ → Set (GradedRealTest d π EStar),
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧
      (∀ n, (A (n + 1) \ A n).Subsingleton) ∧
      (∀ n c, c ∈ A (n + 1) \ A n → AllowedWith S (A n) c) ∧
      (⋃ n, A n).Countable ∧
      ∀ c, AllowedWith S (⋃ n, A n) c → ∀ x ∈ c.toUngatedRealTest.openEnds,
        ∃ e ∈ ⋃ n, A n, e.grade = c.grade ∧ x ∈ e.toUngatedRealTest.openEnds := by
  apply exists_countable_graded_open_selection
    (fun c : GradedRealTest d π EStar => c.toUngatedRealTest.openEnds)
    (fun c => c.toUngatedRealTest.open_openEnds) grade (AllowedWith S)
  intro A B hAB c hc
  exact ⟨c, hc.mono hAB, rfl, Subset.rfl⟩
end GradedRealTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteSeededRealFamily ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def finiteSeededRealFamily
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    {m : ℕ} (seed : Fin (m + 1) → UngatedRealTest d π EStar)
    (q : ℕ → Option (GradedRealTest d π EStar)) (n : ℕ) : UngatedRealTest d π EStar :=
  if h : n < m + 1 then seed ⟨n, h⟩
  else (q (n - (m + 1))).elim (seed 0) GradedRealTest.toUngatedRealTest
theorem finiteSeededRealFamily_prefix
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    {m : ℕ} (seed : Fin (m + 1) → UngatedRealTest d π EStar)
    (q : ℕ → Option (GradedRealTest d π EStar)) (i : Fin (m + 1)) :
    finiteSeededRealFamily seed q i.val = seed i := by
  simp only [finiteSeededRealFamily, dif_pos i.isLt]
theorem finiteSeededRealFamily_tail
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    {m : ℕ} (seed : Fin (m + 1) → UngatedRealTest d π EStar)
    (q : ℕ → Option (GradedRealTest d π EStar)) (n : ℕ) :
    finiteSeededRealFamily seed q (n + (m + 1)) =
      (q n).elim (seed 0) GradedRealTest.toUngatedRealTest := by
  simp only [finiteSeededRealFamily, show ¬n + (m + 1) < m + 1 by omega,
    dite_false, Nat.add_sub_cancel]
theorem exists_finite_seeded_real_family
    (d : PathCodeData Sphere Sphere) {π : Sphere → Sphere} {EStar : Set Sphere}
    {m : ℕ} (seed : Fin (m + 1) → UngatedRealTest d π EStar)
    (hzero : seed 0 = UngatedRealTest.zeroTest d π EStar)
    (hseed : ∀ (j : Fin (m + 1)) (n : ℕ) (labels : Fin n → Fin (m + 1)),
      (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ i, (seed i).exclusions)
          (circleBandGraph d.quotientDomain (seed j).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (seed i).coordinate.quotient) labels) = 0)
    (A : ℕ → Set (GradedRealTest d π EStar)) (hA0 : A 0 = ∅)
    (hmono : Monotone A) (hsingle : ∀ n, (A (n + 1) \ A n).Subsingleton)
    (hnew : ∀ n b, b ∈ A (n + 1) \ A n →
      GradedRealTest.AllowedWith (range seed) (A n) b) :
    ∃ (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere),
      M.Countable ∧ M ⊆ d.dust ∧ c 0 = UngatedRealTest.zeroTest d π EStar ∧
      (∀ i : Fin (m + 1), c i.val = seed i) ∧
      (∀ i, (c i).exclusions ∩ d.dust ⊆ M) ∧
      (∀ b ∈ ⋃ n, A n, ∃ k, c k = b.toUngatedRealTest) ∧
      range c ⊆ range seed ∪ GradedRealTest.toUngatedRealTest '' (⋃ n, A n) ∧
      OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M) := by
  classical
  obtain ⟨q, hq, hpref⟩ := exists_ordered_selection_slots A hA0 hmono hsingle
  let c := finiteSeededRealFamily seed q
  have hpre (i : Fin (m + 1)) : c i.val = seed i := finiteSeededRealFamily_prefix seed q i
  have htail (n : ℕ) : c (n + (m + 1)) =
      (q n).elim (seed 0) GradedRealTest.toUngatedRealTest :=
    finiteSeededRealFamily_tail seed q n
  let M : Set Sphere := (⋃ n, (c n).exclusions) ∩ d.dust
  have hM (i : ℕ) : (c i).exclusions ∩ d.dust ⊆ M :=
    fun _ hx => ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩
  have hprevious {j i : ℕ} (hi : i < j + (m + 1)) :
      c i ∈ range seed ∪ GradedRealTest.toUngatedRealTest '' A j := by
    by_cases hip : i < m + 1
    · exact Or.inl ⟨⟨i, hip⟩, (hpre ⟨i, hip⟩).symm⟩
    · have hie : i = (i - (m + 1)) + (m + 1) := by omega
      rw [hie, htail]
      cases he : q (i - (m + 1)) with
      | none => exact Or.inl ⟨0, rfl⟩
      | some b =>
        exact Or.inr ⟨b, (hpref j b).mpr ⟨i - (m + 1), by omega, he⟩, rfl⟩
  refine ⟨c, M, (countable_iUnion fun i => (c i).exclusions_countable).mono
    inter_subset_left, inter_subset_right, (hpre 0).trans hzero, hpre, hM, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    obtain ⟨k, _, hk⟩ := (hpref n b).mp hn
    exact ⟨k + (m + 1), (htail k).trans (by rw [hk]; rfl)⟩
  · rintro a ⟨i, rfl⟩
    have hp := hprevious (j := i) (i := i) (by omega)
    exact (union_subset_union_right _ (image_mono (subset_iUnion A i))) hp
  · intro j n labels hlt
    simp only [realTestLevelData.level_relation]
    by_cases hj : j < m + 1
    · let labels' (i : Fin n) : Fin (m + 1) := ⟨labels i, lt_trans (hlt i) hj⟩
      have hz := hseed ⟨j, hj⟩ n labels' (fun i => hlt i)
      rw [UngatedRealTest.freeComponentFailure_congr_selected
        (d.dust \ ⋃ i, (seed i).exclusions)
        (circleBandGraph d.quotientDomain (seed ⟨j, hj⟩).coordinate.quotient)
        (fun i : Fin (m + 1) => circleBandGraph d.quotientDomain (seed i).coordinate.quotient)
        (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient)
        labels' labels (fun i => congrArg (fun a : UngatedRealTest d π EStar =>
          circleBandGraph d.quotientDomain a.coordinate.quotient) (hpre (labels' i)).symm)] at hz
      rw [hpre ⟨j, hj⟩]
      apply measure_mono_null _ hz
      rintro _ ⟨⟨x, t, θ⟩, hx, rfl⟩
      refine ⟨(x, t, θ), ⟨⟨hx.1.1, ?_⟩, hx.2⟩, rfl⟩
      intro hxseed
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxseed
      exact hx.1.2 (hM i.val ⟨(hpre i).symm ▸ hi, hx.1.1⟩)
    · have hjr : j = (j - (m + 1)) + (m + 1) := by omega
      have hcj := htail (j - (m + 1))
      rw [← hjr] at hcj
      cases he : q (j - (m + 1)) with
      | none =>
        rw [he] at hcj
        rw [hcj, hzero]
        exact zero_coordinate_compatibility d.quotientDomain (d.dust \ M)
          (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) n labels
      | some b =>
        rw [he] at hcj
        have hb := hnew (j - (m + 1)) b ((hq _ b).mp he)
        have hz := hb.2 n (fun i => c (labels i)) (fun i => hprevious (by have hi := hlt i; omega))
        rw [UngatedRealTest.freeComponentFailure_congr_selected
          (d.dust \ b.exclusions) (circleBandGraph d.quotientDomain b.coordinate.quotient)
          (fun i : Fin n => circleBandGraph d.quotientDomain (c (labels i)).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient)
          id labels (fun _ => rfl)] at hz
        rw [hcj]
        apply measure_mono_null _ hz
        rintro _ ⟨⟨x, t, θ⟩, hx, rfl⟩
        exact ⟨(x, t, θ), ⟨⟨hx.1.1, fun h => hx.1.2
          (hM j ⟨hcj.symm ▸ h, hx.1.1⟩)⟩, hx.2⟩, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SeededSmallRealTests ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_countable_small_real_tests_with_seed
    (hcross : UnitDiskAlternatingContinua)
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
    (_hBimage : d.dust = π '' d.physicalDomainᶜ)
    {g₀ : ℂ → ℝ≥0∞}
    (D : ∀ p : d.dust, ℕ → WeightedCollar d.physicalDomain π d.dust p.val g₀)
    (hnest : ∀ p n, closure (D p (n + 1)).region ⊆ (D p n).region)
    (hshrink : ∀ p : d.dust, ∀ V ∈ 𝓝 p.val, ∃ k : ℕ,
      ∀ n ≥ k, closure (D p n).region ⊆ V)
    (hED : ∀ p, Disjoint d.anchor (closure (D p 0).region))
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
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
    {m : ℕ} (seed : Fin (m + 1) → UngatedRealTest d π EStar)
    (hzero : seed 0 = UngatedRealTest.zeroTest d π EStar)
    (hseed : ∀ (j : Fin (m + 1)) (n : ℕ) (labels : Fin n → Fin (m + 1)),
      (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ i, (seed i).exclusions)
          (circleBandGraph d.quotientDomain (seed j).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (seed i).coordinate.quotient) labels) = 0)
    : ∃ (A : Set (GradedRealTest d π EStar)) (c : ℕ → UngatedRealTest d π EStar)
        (M : Set Sphere), M.Countable ∧ M ⊆ d.dust ∧ c 0 = UngatedRealTest.zeroTest d π EStar ∧
      (∀ i : Fin (m + 1), c i.val = seed i) ∧
      (∀ i, (c i).exclusions ∩ d.dust ⊆ M) ∧
      (∀ b ∈ A, ∃ i, c i = b.toUngatedRealTest) ∧
      OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M) ∧
      ∀ p ∈ d.dust \ M, ∀ k, ∃ b ∈ A, b.grade = k ∧ p ∈ b.region := by
  classical
  obtain ⟨A, hA0, _, hmono, hsingle, hnew, _, hcover⟩ :=
    GradedRealTest.exists_countable_selection_with (range seed)
  obtain ⟨c, M, hMc, hMB, hc0, hprefix, hM, hselected, _, hcompat⟩ :=
    exists_finite_seeded_real_family d seed hzero hseed A hA0 hmono hsingle hnew
  have hselected' : range seed ∪ GradedRealTest.toUngatedRealTest '' (⋃ n, A n) ⊆
      range c := by
    intro a ha
    rcases ha with ⟨i, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨i.val, hprefix i⟩
    · exact hselected b hb
  have hcover' : ∀ b : GradedRealTest d π EStar,
      b.toUngatedRealTest.CompatibleWith (range c) →
      ∀ x ∈ b.toUngatedRealTest.openEnds,
        ∃ a ∈ ⋃ n, A n, a.grade = b.grade ∧ x ∈ a.toUngatedRealTest.openEnds := by
    intro b hb
    exact hcover b (hb.mono hselected')
  have hcount (k : ℕ) : (uncoveredTestEnds (⋃ n, A n) k).Countable := by
    apply countable_uncovered_test_endpoints_of_range hcross hcoarea hLusin hsard hsch
      d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad hinf
      EStar hE hEU hEStar hEStarE hinfE (uncoveredTestEnds (⋃ n, A n) k)
      (fun _ hp => hp.1) (fun p => D ⟨p.val, p.property.1⟩)
      (fun p => hnest ⟨p.val, p.property.1⟩)
      (fun p => hshrink ⟨p.val, p.property.1⟩)
      (fun p => hED ⟨p.val, p.property.1⟩) hfiber harcs
      (⋃ n, A n) k (fun _ hp => hp) c M hcover' hMc hMB hM hcompat
      C hC hderiv hstandard hpath ω hω hωsum hdual hlift
  let N : Set Sphere := M ∪ ⋃ k, uncoveredTestEnds (⋃ n, A n) k
  have hMN : M ⊆ N := subset_union_left
  have hNB : N ⊆ d.dust := by
    intro p hp
    rcases hp with hp | hp
    · exact hMB hp
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hp
      exact hk.1
  refine ⟨⋃ n, A n, c, N, hMc.union (countable_iUnion hcount), hNB, hc0, hprefix,
    (fun i => (hM i).trans hMN), hselected, hcompat.mono ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1, fun h => hp.2 (hMN h)⟩
  · intro p hp k
    by_contra h
    apply hp.2
    right
    apply mem_iUnion.mpr
    refine ⟨k, hp.1, ?_⟩
    intro b hb hbk hpb
    exact h ⟨b, hb, hbk, hpb⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MapDiskExclusion ===
section
open Set Function Filter
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public abbrev FiniteSource (G : Set Sphere) := {z : ℂ // (z : Sphere) ∈ G}
public abbrev MapDiskData (G : Set Sphere) := C(FiniteSource G, ℂ) × (ℂ × ℝ≥0)
 theorem mapDiskData_secondCountable {G : Set Sphere} (hG : IsOpen G) :
    SecondCountableTopology (MapDiskData G) := by
  let : LocallyCompactSpace (FiniteSource G) :=
    (hG.preimage OnePoint.continuous_coe).locallyCompactSpace
  infer_instance
 public def circuitRestriction {G : Set Sphere} (γ : C(PathTime, FiniteSource G))
    (p : MapDiskData G) : BoundaryPairData := (p.1.comp γ, p.2)
 theorem continuous_circuitRestriction {G : Set Sphere} (γ : C(PathTime, FiniteSource G)) :
    Continuous (circuitRestriction γ) :=
  ((ContinuousMap.continuous_precomp γ).comp continuous_fst).prodMk continuous_snd
 public def mapDiskExclusion {G : Set Sphere} (γ : C(PathTime, FiniteSource G))
    (v : ℝ → ℝ) (budget : ℝ) : Set (MapDiskData G) :=
  circuitRestriction γ ⁻¹' boundaryExclusionSet v budget
 theorem isOpen_mapDiskExclusion {G : Set Sphere} (γ : C(PathTime, FiniteSource G))
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (budget : ℝ) :
    IsOpen (mapDiskExclusion γ v budget) :=
  (isOpen_boundaryExclusionSet v hv budget).preimage (continuous_circuitRestriction γ)
 public def sourceCircuit {G : Set Sphere} (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hG : ∀ t, (γ t : Sphere) ∈ G) : C(PathTime, FiniteSource G) :=
  ⟨fun t => ⟨γ t, hG t⟩, (hγ.comp continuous_subtype_val).subtype_mk _⟩
 public def finiteSourceMap {G : Set Sphere} (F : ℂ → ℂ)
    (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G)) : C(FiniteSource G, ℂ) :=
  ⟨fun z => F z, hF.domRestrict⟩
 theorem circuitRestriction_source {G : Set Sphere} (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hG : ∀ t, (γ t : Sphere) ∈ G) (F : ℂ → ℂ)
    (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G)) (c : ℂ) (r : ℝ≥0) :
    circuitRestriction (sourceCircuit γ hγ hG) (finiteSourceMap F hF, c, r) =
      (boundaryCurveTrace (F ∘ γ) (hF.comp_continuous hγ hG), c, r) := rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SeededMaskedSelection ===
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
 public def seededMaskedAllowed {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π) {T : Type*}
    (data : T → SelectableMaskedCoordinate d π) (A : Set T) (c : T) : Prop :=
  (data c).CompatibleWith (range seed ∪ data '' A)
 theorem seededMaskedAllowed_mono {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π) {T : Type*}
    (data : T → SelectableMaskedCoordinate d π) {A B : Set T} (hAB : A ⊆ B)
    {c : T} (h : seededMaskedAllowed seed data B c) : seededMaskedAllowed seed data A c :=
  h.mono (union_subset_union (Subset.refl _) (image_mono hAB))
 theorem exists_seeded_masked_selection
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π)
    (hzero : (seed 0).coordinate.graph = circleBandGraph d.quotientDomain (fun _ => 0))
    (hseed : ∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
          (fun k => (seed k).coordinate.graph) labels) = 0)
    {T X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (data : T → SelectableMaskedCoordinate d π) (V : T → Set X) (hV : ∀ c, IsOpen (V c)) :
    ∃ (A : ℕ → Set T) (q : ℕ → Option T),
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧ (⋃ n, A n).Countable ∧
      (∀ n c, q n = some c ↔ c ∈ A (n + 1) \ A n) ∧
      (∀ n c, c ∈ A n ↔ ∃ k < n, q k = some c) ∧
      (∀ c, seededMaskedAllowed seed data (⋃ n, A n) c →
        V c ⊆ ⋃ t ∈ ⋃ n, A n, V t) ∧
      (∀ c ∈ ⋃ n, A n, ∃ j : ℕ ⊕ₗ ℕ, orderedSelectedCoordinates seed data q j = data c) ∧
      let D := orderedSelectedCoordinates seed data q
      ∀ (j : ℕ ⊕ₗ ℕ) (n : ℕ) (labels : Fin n → ℕ ⊕ₗ ℕ), (∀ i, labels i < j) →
        (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (d.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
            (fun k => (D k).coordinate.graph) labels) = 0 := by
  obtain ⟨A, hA0, hfin, hmono, hsingle, hnew, hcount, hcover⟩ :=
    exists_countable_open_selection V hV (seededMaskedAllowed seed data)
      (fun hAB c hc => ⟨c, seededMaskedAllowed_mono seed data hAB hc, Subset.rfl⟩)
  obtain ⟨q, hq, hpref⟩ := exists_ordered_selection_slots A hA0 hmono hsingle
  refine ⟨A, q, hA0, hfin, hmono, hcount, hq, hpref, hcover, ?_, ?_⟩
  · intro c hc
    obtain ⟨n, hn⟩ := mem_iUnion.mp hc
    obtain ⟨k, _, hk⟩ := (hpref n c).mp hn
    refine ⟨Sum.inrₗ k, ?_⟩
    simp only [orderedSelectedCoordinates, ofLex_toLex, hk, Option.elim_some]
  · exact orderedSelectedCoordinates_compatibility seed hzero hseed data A q hq hpref hnew
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RealPresentationTransfer ===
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
 theorem PhysicalRealCoordinate.boundary_width_le_one
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (Q : PhysicalRealCoordinate d π) (hdense : Dense d.quotientDomain) (x : Sphere) :
    limsup Q.quotient (𝓝[d.quotientDomain] x) -
      liminf Q.quotient (𝓝[d.quotientDomain] x) ≤ 1 := by
  have hcl : x ∈ closure d.quotientDomain := by rw [hdense.closure_eq]; trivial
  let : NeBot (𝓝[d.quotientDomain] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlo : 0 ≤ liminf Q.quotient (𝓝[d.quotientDomain] x) :=
    le_liminf_of_le (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun y => (Q.quotient_unit y).2)).isCoboundedUnder_ge
      (Eventually.of_forall fun y => (Q.quotient_unit y).1)
  have hhi : limsup Q.quotient (𝓝[d.quotientDomain] x) ≤ 1 :=
    limsup_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun y => (Q.quotient_unit y).1)).isCoboundedUnder_le
      (Eventually.of_forall fun y => (Q.quotient_unit y).2)
  linarith
 theorem RealCoordinatePresentation.width_le
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {C : MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val)}
    (R : RealCoordinatePresentation d π C) (hdense : Dense d.quotientDomain) (s : d.dust) :
    limsup R.coordinate.quotient (𝓝[d.quotientDomain] s.val) -
      liminf R.coordinate.quotient (𝓝[d.quotientDomain] s.val) ≤ C.upper s - C.lower s := by
  apply (ENNReal.ofReal_le_ofReal_iff (C.width_nonneg s)).mp
  apply band_width_le_of_fiber_subset (M := 1)
    (fun x _ => by
      rw [abs_of_nonneg (R.coordinate.quotient_unit x).1]
      exact (R.coordinate.quotient_unit x).2)
    (by rw [hdense.closure_eq]; trivial) (R.coordinate.boundary_width_le_one hdense s.val)
  intro θ hθ
  apply C.marked_fiber s
  rwa [R.graph_eq]
 public def realSubfamily_of_presentations
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {L A : Type*}
    (C : L → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (ι : A → L) (R : ∀ j, RealCoordinatePresentation d π (C (ι j)))
    (hdense : Dense d.quotientDomain) : RealCoordinateSubfamily C ι where
  physical j := (R j).coordinate.physical
  quotient j := (R j).coordinate.quotient
  bound _ := 1
  bounded j x _ := by
    rw [abs_of_nonneg ((R j).coordinate.quotient_unit x).1]
    exact ((R j).coordinate.quotient_unit x).2
  full_mask j := (R j).mask_eq_univ
  smooth j := (R j).coordinate.physical_smooth
  energy j := (R j).coordinate.physical_energy
  pullback j x hx := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      ((R j).coordinate.pullback (Complex.equivRealProdCLM.symm x) hx).symm
  projection j x := (R j).physical_eq x
  width j s := (R j).width_le hdense s
 theorem exists_real_subfamily_covering_presentations
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {L : Type*} [Countable L]
    (C : L → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (hdense : Dense d.quotientDomain)
    (l₀ : L) (h₀ : Nonempty (RealCoordinatePresentation d π (C l₀))) :
    ∃ ι : ℕ → L, Nonempty (RealCoordinateSubfamily C ι) ∧
      ∀ l, Nonempty (RealCoordinatePresentation d π (C l)) → l ∈ range ι := by
  let S : Set L := {l | Nonempty (RealCoordinatePresentation d π (C l))}
  obtain ⟨ι, hι⟩ := (Set.to_countable S).exists_eq_range ⟨l₀, h₀⟩
  have hR (n : ℕ) : Nonempty (RealCoordinatePresentation d π (C (ι n))) := by
    change ι n ∈ S
    rw [hι]
    exact mem_range_self n
  let R (n : ℕ) := Classical.choice (hR n)
  refine ⟨ι, ⟨realSubfamily_of_presentations C ι R hdense⟩, ?_⟩
  intro l hl
  exact hι ▸ hl
 theorem exists_real_subfamily_of_selected_presentations
    (hsch : PlanarSchoenflies)
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {L : Type*} [Countable L]
    (C : L → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (presentation : ∀ l, SelectedLevelPresentation hsch d π (C l))
    (hdense : Dense d.quotientDomain)
    (l₀ : L) (r₀ : RealCoordinatePresentation d π (C l₀))
    (h₀ : presentation l₀ = Sum.inl r₀) :
    ∃ (ι : ℕ → L) (R : RealCoordinateSubfamily C ι),
      ∀ l (r : RealCoordinatePresentation d π (C l)), presentation l = Sum.inl r →
        ∃ n, ι n = l ∧ R.physical n = r.coordinate.physical ∧
          R.quotient n = r.coordinate.quotient := by
  let S : Set L := {l | ∃ r, presentation l = Sum.inl r}
  obtain ⟨ι, hι⟩ := (Set.to_countable S).exists_eq_range ⟨l₀, r₀, h₀⟩
  have hR (n : ℕ) : ∃ r, presentation (ι n) = Sum.inl r := by
    change ι n ∈ S
    rw [hι]
    exact mem_range_self n
  let r (n : ℕ) := Classical.choose (hR n)
  have hr (n : ℕ) : presentation (ι n) = Sum.inl (r n) := Classical.choose_spec (hR n)
  refine ⟨ι, realSubfamily_of_presentations C ι r hdense, ?_⟩
  intro l q hq
  have hl : l ∈ range ι := hι ▸ (show l ∈ S from ⟨q, hq⟩)
  obtain ⟨n, hn⟩ := hl
  subst l
  have heq : r n = q := Sum.inl.inj ((hr n).symm.trans hq)
  exact ⟨n, rfl, congrArg (fun t => t.coordinate.physical) heq,
    congrArg (fun t => t.coordinate.quotient) heq⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ExactRealSelections ===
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
 theorem infinite_real_presentations_of_seed
    {hsch : PlanarSchoenflies} {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {L : Type*}
    (C : L → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (presentation : ∀ l, SelectedLevelPresentation hsch d π (C l))
    (seed : ℕ → L) (hinj : Injective seed)
    (hseed : ∀ n, ∃ r, presentation (seed n) = Sum.inl r) :
    {l | ∃ r, presentation l = Sum.inl r}.Infinite := by
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact hseed n
 theorem exists_injective_real_presentations
    {hsch : PlanarSchoenflies} {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {L : Type*} [Countable L]
    (C : L → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (presentation : ∀ l, SelectedLevelPresentation hsch d π (C l))
    (hinfinite : {l | ∃ r, presentation l = Sum.inl r}.Infinite) :
    ∃ ι : ℕ → L, Injective ι ∧
      ∃ R : ∀ n, RealCoordinatePresentation d π (C (ι n)),
        (∀ n, presentation (ι n) = Sum.inl (R n)) ∧
        ∀ l (r : RealCoordinatePresentation d π (C l)), presentation l = Sum.inl r →
          ∃ n, ι n = l ∧ (R n).coordinate.physical = r.coordinate.physical ∧
            (R n).coordinate.quotient = r.coordinate.quotient := by
  let S : Set L := {l | ∃ r, presentation l = Sum.inl r}
  let : Infinite S := hinfinite.to_subtype
  let : Denumerable S := Classical.choice (nonempty_denumerable S)
  let e : ℕ ≃ S := (Denumerable.eqv S).symm
  let ι : ℕ → L := fun n => (e n).val
  have hR (n : ℕ) : ∃ r, presentation (ι n) = Sum.inl r := (e n).property
  let R (n : ℕ) := Classical.choose (hR n)
  have hp (n : ℕ) : presentation (ι n) = Sum.inl (R n) := Classical.choose_spec (hR n)
  refine ⟨ι, Subtype.val_injective.comp e.injective, R, hp, ?_⟩
  intro l r hr
  obtain ⟨n, hn⟩ := e.surjective ⟨l, r, hr⟩
  have hl : ι n = l := congrArg Subtype.val hn
  subst l
  have heq : R n = r := Sum.inl.inj ((hp n).symm.trans hr)
  exact ⟨n, rfl, congrArg (fun q => q.coordinate.physical) heq,
    congrArg (fun q => q.coordinate.quotient) heq⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SeededLevelPresentations ===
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
 public def orderedSelectedPresentations
    {hsch : PlanarSchoenflies} {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π)
    (seedPresentation : ∀ n, RealCoordinatePresentation d π (seed n).coordinate)
    {T : Type*} (data : T → SelectableMaskedCoordinate d π)
    (presentation : ∀ t, SelectedLevelPresentation hsch d π (data t).coordinate)
    (q : ℕ → Option T) : ∀ j : ℕ ⊕ₗ ℕ,
      SelectedLevelPresentation hsch d π (orderedSelectedCoordinates seed data q j).coordinate := by
  intro j
  induction j using Lex.rec with
  | h j =>
    cases j with
    | inl n => exact Sum.inl (seedPresentation n)
    | inr n =>
      change SelectedLevelPresentation hsch d π ((q n).elim (seed 0) data).coordinate
      exact match q n with
        | none => Sum.inl (seedPresentation 0)
        | some t => presentation t
 theorem orderedSelectedPresentations_some
    {hsch : PlanarSchoenflies} {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π)
    (seedPresentation : ∀ n, RealCoordinatePresentation d π (seed n).coordinate)
    {T : Type*} (data : T → SelectableMaskedCoordinate d π)
    (presentation : ∀ t, SelectedLevelPresentation hsch d π (data t).coordinate)
    (q : ℕ → Option T) (n : ℕ) (t : T) (h : q n = some t) :
    HEq (orderedSelectedPresentations seed seedPresentation data presentation q (Sum.inrₗ n))
      (presentation t) := by
  simp only [orderedSelectedPresentations, Lex.rec, ofLex_toLex, orderedSelectedCoordinates]
  generalize hopt : q n = opt at *
  cases opt with
  | none => cases h
  | some t' => cases Option.some.inj h; rfl
 theorem orderedSelectedPresentations_seed
    {hsch : PlanarSchoenflies} {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π)
    (seedPresentation : ∀ n, RealCoordinatePresentation d π (seed n).coordinate)
    {T : Type*} (data : T → SelectableMaskedCoordinate d π)
    (presentation : ∀ t, SelectedLevelPresentation hsch d π (data t).coordinate)
    (q : ℕ → Option T) (n : ℕ) :
    orderedSelectedPresentations seed seedPresentation data presentation q (Sum.inlₗ n) =
      Sum.inl (seedPresentation n) := rfl
 theorem orderedSelectedPresentations_infinite_real
    {hsch : PlanarSchoenflies} {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate d π)
    (seedPresentation : ∀ n, RealCoordinatePresentation d π (seed n).coordinate)
    {T : Type*} (data : T → SelectableMaskedCoordinate d π)
    (presentation : ∀ t, SelectedLevelPresentation hsch d π (data t).coordinate)
    (q : ℕ → Option T) :
    {j | ∃ r, orderedSelectedPresentations seed seedPresentation data presentation q j =
      Sum.inl r}.Infinite := by
  refine infinite_real_presentations_of_seed
    (fun j => (orderedSelectedCoordinates seed data q j).coordinate)
    (orderedSelectedPresentations seed seedPresentation data presentation q)
    (fun n => (Sum.inlₗ n : ℕ ⊕ₗ ℕ))
    (fun _ _ hij => Sum.inl.inj (congrArg ofLex hij)) ?_
  intro n
  exact ⟨seedPresentation n, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PresentedMixedExhaustion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
 theorem exists_mixed_model_exhaustion_of_real_subfamily
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (hG : IsOpen G) (hconn : IsConnected G) (hinfty : OnePoint.infty ∈ G)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) [Countable S]
    (d : CountableRealCoordinates G π σ) (hUB : d.source ⊆ (π '' Gᶜ)ᶜ)
    {C : Type*} [LinearOrder C] [Countable C]
    (data : C → MaskedCoordinateData G d.source π σ)
    (retained : ℕ → C) (hinj : Injective retained)
    (R₀ : RealCoordinateSubfamily data retained)
    (hphysical : ∀ j, R₀.physical j = d.physical j)
    (hwidth₀ : ∀ j s, (data (retained j)).upper s - (data (retained j)).lower s =
      d.upper j s - d.lower j s)
    (hcompat : ∀ (c : C) (k : ℕ) (labels : Fin k → C), (∀ i, labels i < c) →
      (volume.prod (Measure.pi (fun _ : Fin k => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (data c).graph
          (fun c => (data c).graph) labels) = 0)
    (O : ℕ → S → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (σ s))
    (ε ρ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) :
    Nonempty (MixedModelExhaustion d data retained O ε ρ) := by
  classical
  let R : RealCoordinateSubfamily data retained := {
    R₀ with
    physical := d.physical
    smooth := d.physical_smooth
    energy := d.physical_energy
    pullback := fun j x hx => by simpa only [hphysical] using R₀.pullback j x hx
    projection := fun j x => by simpa only [hphysical] using R₀.projection j x }
  obtain ⟨r, D, K, hrpos, hDo, hDc, hDm, _, hK, hDK, hcover, hext, _⟩ :=
    exists_sphere_connected_core_exhaustion hG hconn hinfty
  obtain ⟨size, label, slot, Flag, hslot, hretained, hcoords, hFlag, hFlagm, hFlagne, Q, hmarks⟩ :=
    exists_countable_mixed_stages hsard hsch hcompact hfinite hG hinfty
      π hπ hclosed hsurj hr hTD hUB d.source_map σ d.labels_injective d.labels_dust
      (fun s hs => hUB hs (d.labels_dust s)) data retained hinj R hcompat
      (fun n => realChartDomain (K n)) (fun n => isClosed_realChartDomain (hK n).1.isClosed)
      (fun n => preimage_mono (hK n).2) O hO ε ρ hε hρ
  let T (n : ℕ) := (Q n).realStage hG
    (fun j => by simpa only [hretained] using R.full_mask j)
    (fun j => d.physical_smooth j) (fun j => d.physical_energy j)
    (fun j x => by simpa only [hretained] using R.projection j x)
  have hwidth (n : ℕ) (j : Fin (n + 1)) (s : S) :
      (data (label n (slot n j))).upper s - (data (label n (slot n j))).lower s =
        d.upper j s - d.lower j s := by
    rw [hretained]
    exact hwidth₀ j s
  let T' (n : ℕ) : d.Stage n (Flag n) (O n) (realChartDomain (K n)) (ε n) :=
    (T n).withBands (fun j => d.lower j) (fun j => d.upper j) (hwidth n)
  have hplane (n : ℕ) : ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty} ⊆ K n :=
    (hDK n).trans interior_subset
  let M : RealModelExhaustion d O ε := {
    radius := 2 * r
    radius_pos := mul_pos (by norm_num) hrpos
    plane := D
    plane_open := hDo
    plane_connected := hDc
    plane_monotone := hDm
    cores := K
    core_compact := fun n => (hK n).1
    core_source := fun n => (hK n).2
    plane_core := hplane
    exhausts := by simpa only [image_iUnion, iUnion_union, iUnion_const] using hcover
    exterior_core := by
      intro n p hp
      apply hplane n
      cases p using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe z =>
        refine Or.inl ⟨z, hDm (Nat.zero_le n) (hext ?_), rfl⟩
        change 2 * r ≤ ‖z‖
        simpa only [mem_compl_iff, OnePoint.coe_injective.mem_set_image,
          mem_ball, dist_zero_right, not_lt] using hp
    exterior_plane := by
      intro z hz
      apply hext
      change 2 * r ≤ ‖z‖
      change 2 * (2 * r) ≤ ‖z‖ at hz
      linarith
    flags := Flag
    flags_finite := hFlag
    flags_monotone := hFlagm
    stages := T'
    indices_nonempty := fun n _ => (hFlagne n).mono (Q n).flags
    marks := hmarks }
  exact ⟨{
    real := M
    size := size
    label := label
    slot := slot
    slot_injective := hslot
    label_real := hretained
    coordinate_eventually := hcoords
    stages := Q
    same_indices := fun _ => rfl
    same_terminals := fun _ => HEq.rfl
    same_forward := fun _ => rfl
    same_inverse := fun _ => rfl
    same_domain := fun _ => rfl }⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PresentedRealCoordinates ===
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
 public def realCoordinatesFromPresentations
    (base : PathCodeData Sphere Sphere) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hB : base.dust = π '' base.physicalDomainᶜ)
    {L : Type*} (C : L → MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val)) (ι : ℕ → L)
    (R : ∀ n, RealCoordinatePresentation base π (C (ι n)))
    (A : Set base.dust)
    (hsupport : ∀ l s, (C l).upper s - (C l).lower s ≠ 0 → s ∈ A) :
    CountableRealCoordinates base.physicalDomain π (fun s : A => s.val.val) := by
  let lo (n : ℕ) (s : Sphere) := liminf (R n).coordinate.quotient (𝓝[base.quotientDomain] s)
  let hi (n : ℕ) (s : Sphere) := limsup (R n).coordinate.quotient (𝓝[base.quotientDomain] s)
  have hunit (n : ℕ) (x : Sphere) (_ : x ∈ base.quotientDomain) :
      |(R n).coordinate.quotient x| ≤ 1 := by
    rw [abs_of_nonneg ((R n).coordinate.quotient_unit x).1]
    exact ((R n).coordinate.quotient_unit x).2
  have hclosure (x : Sphere) : x ∈ closure base.quotientDomain := by
    rw [hdense.closure_eq]; trivial
  have hnn (n : ℕ) (s : Sphere) : 0 ≤ hi n s - lo n s :=
    boundary_width_nonneg (hunit n) (hclosure s)
  have hband (n : ℕ) (s : Sphere) :
      {t : ℝ | (s, t) ∈ intervalFiberHull
        (clusterGraph base.quotientDomain (R n).coordinate.quotient)} = Icc (lo n s) (hi n s) :=
    intervalFiberHull_clusterGraph_eq_boundary_band (hunit n) (hclosure s)
  refine {
    source := base.quotientDomain
    source_open := hU
    coordinate := fun n => (R n).coordinate.quotient
    coordinate_continuous := fun n => (R n).coordinate.quotient_continuous
    bound := fun _ => 1
    coordinate_bounded := hunit
    physical := fun n => (R n).coordinate.physical
    physical_measurable := fun n => (R n).coordinate.physical_measurable
    physical_smooth := fun n => (R n).coordinate.physical_smooth
    physical_energy := fun n => (R n).coordinate.physical_energy
    source_map := ?_
    pullback := fun n => (R n).coordinate.pullback
    labels_injective := Subtype.val_injective.comp Subtype.val_injective
    labels_dust := fun s => hB ▸ s.val.property
    labels_closure := fun s => hclosure s.val.val
    lower := fun n s => lo n s.val.val
    upper := fun n s => hi n s.val.val
    width_nonneg := fun n s => hnn n s.val.val
    width_summable := ?_
    band := fun n s => hband n s.val.val
    free_trace := ?_ }
  · intro z hz
    rw [← he ⟨(z : Sphere), hz⟩]
    exact (base.domainEquiv ⟨(z : Sphere), hz⟩).property
  · intro n
    apply ((C (ι n)).width_summable.subtype (· ∈ A)).congr
    intro s
    exact congrArg (fun t : ℝ => t ^ 2) ((R n).band_width s.val)
  · intro x hx hfree n
    have hxB : x ∈ base.dust := hB.symm ▸ hx
    have hnot : (⟨x, hxB⟩ : base.dust) ∉ A := by
      intro hxA
      exact hfree ⟨⟨⟨x, hxB⟩, hxA⟩, rfl⟩
    have hwidth : (C (ι n)).upper ⟨x, hxB⟩ - (C (ι n)).lower ⟨x, hxB⟩ = 0 := by
      by_contra hn
      exact hnot (hsupport _ _ hn)
    rw [(R n).band_width] at hwidth
    change hi n x - lo n x = 0 at hwidth
    refine ⟨lo n x, ?_⟩
    rw [hband, sub_eq_zero.mp hwidth, Icc_self]
 theorem exists_mixed_exhaustion_from_presentations
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (base : PathCodeData Sphere Sphere) (hU : IsOpen base.quotientDomain)
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hinfty : OnePoint.infty ∈ base.physicalDomain) (hdense : Dense base.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hB : base.dust = π '' base.physicalDomainᶜ)
    (hTD : IsTotallyDisconnected base.dust) (hUB : Disjoint base.quotientDomain base.dust)
    {L : Type*} [LinearOrder L] [Countable L]
    (C : L → MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val)) (ι : ℕ → L) (hinj : Injective ι)
    (R : ∀ n, RealCoordinatePresentation base π (C (ι n)))
    (A : Set base.dust) [Countable A] (hsing : ∀ l, (C l).singular ∈ A)
    (hsupport : ∀ l s, (C l).upper s - (C l).lower s ≠ 0 → s ∈ A)
    (hcompat : ∀ (l : L) (n : ℕ) (labels : Fin n → L), (∀ i, labels i < l) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' base.physicalDomainᶜ) \ range (fun s : A => s.val.val))
          (C l).graph (fun k => (C k).graph) labels) = 0)
    (O : ℕ → A → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (s.val.val))
    (ε ρ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) :
    Nonempty (MixedModelExhaustion
      (realCoordinatesFromPresentations base hU hdense π he hB C ι R A hsupport)
      (fun l => (C l).restrictMarks A (hsing l) (hsupport l)) ι O ε ρ) := by
  let d := realCoordinatesFromPresentations base hU hdense π he hB C ι R A hsupport
  let R' := (realSubfamily_of_presentations C ι R hdense).restrictMarks A hsing hsupport
  apply exists_mixed_model_exhaustion_of_real_subfamily hsard hsch hcompact hfinite
    hG hconn hinfty hπ hclosed hsurj hr (hB ▸ hTD) d
    (fun x hx hxb => Set.disjoint_left.mp hUB hx (hB.symm ▸ hxb))
    (fun l => (C l).restrictMarks A (hsing l) (hsupport l)) ι hinj R'
    (fun _ => rfl) ?_ hcompat O hO ε ρ hε hρ
  intro n s
  exact (R n).band_width s.val
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RestrictedSelectedFamily ===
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
 theorem exists_restricted_selected_family
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (hB : d.dust = π '' d.physicalDomainᶜ)
    {L : Type*} [LinearOrder L] [Countable L]
    (D : L → SelectableMaskedCoordinate d π)
    (hcompat : ∀ (j : L) (n : ℕ) (labels : Fin n → L), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
          (fun k => (D k).coordinate.graph) labels) = 0)
    (B₀ : Set d.dust) (hB₀ : B₀.Countable) :
    ∃ A : Set d.dust, A.Countable ∧ B₀ ⊆ A ∧
      (∀ i, (D i).coordinate.singular ∈ A) ∧
      ∃ C : L → MaskedCoordinateData d.physicalDomain d.quotientDomain π
          (fun s : A => s.val.val),
        (∀ i, (C i).graph = (D i).coordinate.graph ∧
          (C i).mask = (D i).coordinate.mask ∧
          (C i).physical = (D i).coordinate.physical) ∧
        (∀ (i : L) (R : ℝ), 0 ≤ R →
          (C i).sourceStokesBudget R ≤ (D i).coordinate.sourceStokesBudget R) ∧
        (∀ (j : L) (n : ℕ) (labels : Fin n → L), (∀ i, labels i < j) →
          (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
            (freeComponentFailure ((π '' d.physicalDomainᶜ) \ range (fun s : A => s.val.val))
              (C j).graph (fun k => (C k).graph) labels) = 0) ∧
        ∀ (ι : ℕ → L), RealCoordinateSubfamily (fun i => (D i).coordinate) ι →
          Nonempty (RealCoordinateSubfamily C ι) := by
  let flags : Set Sphere := ⋃ k, (D k).flags
  have hflags : flags.Countable := countable_iUnion (fun k => (D k).flags_countable)
  let A : Set d.dust := Subtype.val ⁻¹' flags ∪ B₀
  have hA : A.Countable := (hflags.preimage Subtype.val_injective).union hB₀
  have hsing (i : L) : (D i).coordinate.singular ∈ A :=
    Or.inl (mem_iUnion.mpr ⟨i, (D i).singular_marked⟩)
  have hsupp (i : L) (s : d.dust)
      (hs : (D i).coordinate.upper s - (D i).coordinate.lower s ≠ 0) : s ∈ A := by
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨i, (D i).weight_support ?_⟩
    change (D i).coordinate.dustWeight s.val ≠ 0
    rw [MaskedCoordinateData.dustWeight, dif_pos s.property]
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (lt_of_le_of_ne ((D i).coordinate.width_nonneg s) (Ne.symm hs))
  let C (i : L) := (D i).coordinate.restrictMarks A (hsing i) (hsupp i)
  refine ⟨A, hA, subset_union_right, hsing, C, (fun _ => ⟨rfl, rfl, rfl⟩), ?_, ?_, ?_⟩
  · intro i R hR
    exact (D i).coordinate.restrictMarks_sourceStokesBudget_le A (hsing i) (hsupp i) hR
  · intro j n labels hlt
    apply measure_mono_null (freeComponentFailure_mono_free ?_ _ _ labels) (hcompat j n labels hlt)
    intro x hx
    have hxB : x ∈ d.dust := hB.symm ▸ hx.1
    refine ⟨hxB, ?_⟩
    intro hxflag
    exact hx.2 ⟨⟨⟨x, hxB⟩, Or.inl hxflag⟩, rfl⟩
  · intro ι R
    exact ⟨R.restrictMarks A hsing hsupp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SelectedMixedModels ===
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
public structure SelectedMixedModels
    (hsch : PlanarSchoenflies) (base : PathCodeData Sphere Sphere)
    (hU : IsOpen base.quotientDomain) (hdense : Dense base.quotientDomain)
    (π : Sphere → Sphere)
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hB : base.dust = π '' base.physicalDomainᶜ)
    {L : Type*} [LinearOrder L]
    (D : L → SelectableMaskedCoordinate base π)
    (presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate)
    (B₀ : Set base.dust) where
  marks : Set base.dust
  marks_countable : marks.Countable
  mandatory : B₀ ⊆ marks
  flags : ∀ l x, x ∈ (D l).flags → x ∈ Subtype.val '' marks
  singular : ∀ l, (D l).coordinate.singular ∈ marks
  support : ∀ l s, (D l).coordinate.upper s - (D l).coordinate.lower s ≠ 0 → s ∈ marks
  realLabels : ℕ → L
  real_injective : Injective realLabels
  realPresentation : ∀ n, RealCoordinatePresentation base π (D (realLabels n)).coordinate
  real_selected : ∀ n, presentation (realLabels n) = Sum.inl (realPresentation n)
  real_cover : ∀ l (r : RealCoordinatePresentation base π (D l).coordinate),
    presentation l = Sum.inl r → ∃ n, realLabels n = l ∧
      (realPresentation n).coordinate.physical = r.coordinate.physical ∧
      (realPresentation n).coordinate.quotient = r.coordinate.quotient
  model : MixedModelExhaustion
    (realCoordinatesFromPresentations base hU hdense π he hB
      (fun l => (D l).coordinate) realLabels realPresentation marks support)
    (fun l => (D l).coordinate.restrictMarks marks (singular l) (support l)) realLabels
    (markedNeighborhoods (fun s : marks => s.val.val)) modelError modelError
 theorem exists_selected_mixed_models
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (base : PathCodeData Sphere Sphere) (hU : IsOpen base.quotientDomain)
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hinfty : OnePoint.infty ∈ base.physicalDomain) (hdense : Dense base.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hB : base.dust = π '' base.physicalDomainᶜ)
    (hTD : IsTotallyDisconnected base.dust) (hUB : Disjoint base.quotientDomain base.dust)
    {L : Type*} [LinearOrder L] [Countable L]
    (D : L → SelectableMaskedCoordinate base π)
    (presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate)
    (hinfinite : {l | ∃ r, presentation l = Sum.inl r}.Infinite)
    (hcompat : ∀ (j : L) (n : ℕ) (labels : Fin n → L), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (base.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
          (fun k => (D k).coordinate.graph) labels) = 0)
    (B₀ : Set base.dust) (hB₀ : B₀.Countable) :
    Nonempty (SelectedMixedModels hsch base hU hdense π he hB D presentation B₀) := by
  let marks : Set base.dust := Subtype.val ⁻¹' (⋃ k, (D k).flags) ∪ B₀
  have hmarks : marks.Countable :=
    ((countable_iUnion fun k => (D k).flags_countable).preimage Subtype.val_injective).union hB₀
  let : Countable marks := hmarks.to_subtype
  have hflags (l : L) (x : Sphere) (hx : x ∈ (D l).flags) : x ∈ Subtype.val '' marks :=
    ⟨⟨x, (D l).flags_dust hx⟩, Or.inl (mem_iUnion.mpr ⟨l, hx⟩), rfl⟩
  have hsing (l : L) : (D l).coordinate.singular ∈ marks :=
    Or.inl (mem_iUnion.mpr ⟨l, (D l).singular_marked⟩)
  have hsupp (l : L) (s : base.dust)
      (hs : (D l).coordinate.upper s - (D l).coordinate.lower s ≠ 0) : s ∈ marks := by
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨l, (D l).weight_support ?_⟩
    change (D l).coordinate.dustWeight s.val ≠ 0
    rw [MaskedCoordinateData.dustWeight, dif_pos s.property]
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (lt_of_le_of_ne ((D l).coordinate.width_nonneg s) (Ne.symm hs))
  obtain ⟨ι, hι, R, hR, hcover⟩ := exists_injective_real_presentations
    (fun l => (D l).coordinate) presentation hinfinite
  have hcomp (j : L) (n : ℕ) (labels : Fin n → L) (hlt : ∀ i, labels i < j) :
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' base.physicalDomainᶜ) \ range (fun s : marks => s.val.val))
          (D j).coordinate.graph (fun k => (D k).coordinate.graph) labels) = 0 := by
    apply measure_mono_null (freeComponentFailure_mono_free ?_ _ _ labels) (hcompat j n labels hlt)
    intro x hx
    refine ⟨hB.symm ▸ hx.1, ?_⟩
    intro hxflags
    obtain ⟨l, hl⟩ := mem_iUnion.mp hxflags
    obtain ⟨s, hs, hval⟩ := hflags l x hl
    exact hx.2 ⟨⟨s, hs⟩, hval⟩
  obtain ⟨M⟩ := exists_mixed_exhaustion_from_presentations hsard hsch hcompact hfinite
    base hU hG hconn hinfty hdense π hπ hclosed hsurj hr he hB hTD hUB
    (fun l => (D l).coordinate) ι hι R marks hsing hsupp hcomp
    (markedNeighborhoods (fun s : marks => s.val.val)) (markedNeighborhoods_nhds _)
    modelError modelError modelError_pos modelError_pos
  exact ⟨⟨marks, hmarks, subset_union_right, hflags, hsing, hsupp, ι, hι, R, hR, hcover, M⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedMixedSelection ===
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
 theorem exists_selected_mixed_selection
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (base : PathCodeData Sphere Sphere) (hU : IsOpen base.quotientDomain)
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hinfty : OnePoint.infty ∈ base.physicalDomain) (hdense : Dense base.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hB : base.dust = π '' base.physicalDomainᶜ)
    (hTD : IsTotallyDisconnected base.dust) (hUB : Disjoint base.quotientDomain base.dust)
    (seed : ℕ → SelectableMaskedCoordinate base π)
    (seedPresentation : ∀ n, RealCoordinatePresentation base π (seed n).coordinate)
    (hzero : (seed 0).coordinate.graph = circleBandGraph base.quotientDomain (fun _ => 0))
    (hseed : ∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (base.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
          (fun k => (seed k).coordinate.graph) labels) = 0)
    {T X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (data : T → SelectableMaskedCoordinate base π)
    (presentation : ∀ t, SelectedLevelPresentation hsch base π (data t).coordinate)
    (V : T → Set X) (hV : ∀ t, IsOpen (V t))
    (B₀ : Set base.dust) (hB₀ : B₀.Countable) :
    ∃ (A : ℕ → Set T) (q : ℕ → Option T),
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧ (⋃ n, A n).Countable ∧
      (∀ n c, q n = some c ↔ c ∈ A (n + 1) \ A n) ∧
      (∀ n c, c ∈ A n ↔ ∃ k < n, q k = some c) ∧
      (∀ c, seededMaskedAllowed seed data (⋃ n, A n) c →
        V c ⊆ ⋃ t ∈ ⋃ n, A n, V t) ∧
      (let D := orderedSelectedCoordinates seed data q
       ∀ (j : ℕ ⊕ₗ ℕ) (n : ℕ) (labels : Fin n → ℕ ⊕ₗ ℕ), (∀ i, labels i < j) →
         (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
           (freeComponentFailure (base.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
             (fun k => (D k).coordinate.graph) labels) = 0) ∧
      Nonempty (SelectedMixedModels hsch base hU hdense π he hB
        (orderedSelectedCoordinates seed data q)
        (orderedSelectedPresentations seed seedPresentation data presentation q) B₀) := by
  let : Countable (ℕ ⊕ₗ ℕ) := Function.Injective.countable
    (show Injective (ofLex : (ℕ ⊕ₗ ℕ) → ℕ ⊕ ℕ) from fun _ _ h => by
      simpa only [toLex_ofLex] using congrArg toLex h)
  obtain ⟨A, q, hA0, hfin, hmono, hcount, hq, hpref, hcover, _, hcompat⟩ :=
    exists_seeded_masked_selection seed hzero hseed data V hV
  refine ⟨A, q, hA0, hfin, hmono, hcount, hq, hpref, hcover, hcompat, ?_⟩
  exact exists_selected_mixed_models hsard hsch hcompact hfinite base hU hG hconn
    hinfty hdense π hπ hclosed hsurj hr he hB hTD hUB
    (orderedSelectedCoordinates seed data q)
    (orderedSelectedPresentations seed seedPresentation data presentation q)
    (orderedSelectedPresentations_infinite_real seed seedPresentation data presentation q)
    hcompat B₀ hB₀
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FullSelectedCompatibility ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem seed_and_selected_subset_ordered_range
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate base π) {T : Type*}
    (data : T → SelectableMaskedCoordinate base π)
    (S : ℕ → Set T) (q : ℕ → Option T)
    (hpref : ∀ n c, c ∈ S n ↔ ∃ k < n, q k = some c) :
    range seed ∪ data '' (⋃ n, S n) ⊆ range (orderedSelectedCoordinates seed data q) := by
  rintro c (⟨n, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact ⟨Sum.inlₗ n, rfl⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    obtain ⟨k, _, hk⟩ := (hpref n t).mp hn
    exact ⟨Sum.inrₗ k, by simp only [orderedSelectedCoordinates, ofLex_toLex, hk, Option.elim_some]⟩
 theorem seeded_allowed_of_ordered_compatible
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (seed : ℕ → SelectableMaskedCoordinate base π) {T : Type*}
    (data : T → SelectableMaskedCoordinate base π)
    (S : ℕ → Set T) (q : ℕ → Option T)
    (hpref : ∀ n c, c ∈ S n ↔ ∃ k < n, q k = some c)
    (t : T) (ht : (data t).CompatibleWith (range (orderedSelectedCoordinates seed data q))) :
    seededMaskedAllowed seed data (⋃ n, S n) t :=
  ht.mono (seed_and_selected_subset_ordered_range seed data S q hpref)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalizedCirclePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem parallel_line_payment_in_region
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    {W : Set ℂ} (hW : MeasurableSet W) (hWB : W ⊆ closedBall 0 L)
    (henergy : IntegrableOn (euclideanGradientEnergy v) W)
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ a ∈ diskLineDomain c r y ∧
      b ∈ diskLineDomain c r y ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ v (horizontalLine y a) = 0 ∧
      v (horizontalLine y b) = 1 ∧
      ∀ x ∈ Icc a b ∩ diskLineDomain c r y, horizontalLine y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in W, euclideanGradientEnergy v z) +
      ∑ i, 2 * r i * A i := by
  let U := (⋃ i, closedBall (c i) (r i))ᶜ
  let E := W
  let ρ := E.indicator (euclideanGradientNorm v)
  have hU : IsOpen U := (isClosed_iUnion_of_finite (fun i => isClosed_closedBall)).isOpen_compl
  have hE : MeasurableSet E := hW
  have hρ : MemLp ρ 2 volume := memLp_indicator_euclideanGradientNorm hE henergy
  have hρpos : ∀ z, 0 ≤ ρ z := fun _ => indicator_nonneg
    (fun z _ => Real.sqrt_nonneg (euclideanGradientEnergy v z)) _
  have hρsupport : support ρ ⊆ closedBall 0 L := by
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem (fun he : z ∈ E => h (hWB he)) _)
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
    obtain ⟨a, b, hab, haD, hbD, haB, hbB, hzero, hone, hsegment⟩ := hcross y hy
    have hf : ContDiffOn ℝ 1 (v ∘ horizontalLine y) (diskLineDomain c r y) :=
      hv.comp (contDiff_horizontalLine y).contDiffOn (fun _ hx => hx)
    apply line_payment_through_disks c r A hr hA hdisj hab haD hbD hf hzero hone hiy
      (fun x => hρpos _) _ _
    · intro x hx
      have hxE : horizontalLine y x ∈ E := hsegment x hx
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
theorem parallel_line_payment_in_region_square_norm
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    {W : Set ℂ} (hW : MeasurableSet W) (hWB : W ⊆ closedBall 0 L)
    (henergy : IntegrableOn (euclideanGradientEnergy v) W)
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ a ∈ diskLineDomain c r y ∧
      b ∈ diskLineDomain c r y ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ v (horizontalLine y a) = 0 ∧
      v (horizontalLine y b) = 1 ∧
      ∀ x ∈ Icc a b ∩ diskLineDomain c r y, horizontalLine y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in W, euclideanGradientEnergy v z) +
      2 * L * Real.sqrt (∑ i, A i ^ 2) := by
  have h := parallel_line_payment_in_region c r A hr hA hL hdisj hv hW hWB henergy
    hcluster hJ hcross
  have ht := parallel_disk_tolls_le_square_norm c r A hr hL hdisj hsub
  rw [integral_parallel_disk_tolls c r A hr] at ht
  exact h.trans (add_le_add le_rfl ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FlexibleCirclePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem line_payment_through_disks_one_zero
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {y a b : ℝ} (hab : a < b)
    (ha : a ∈ diskLineDomain c r y) (hb : b ∈ diskLineDomain c r y)
    {f ρ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (diskLineDomain c r y))
    (hone : f a = 1) (hzero : f b = 0)
    (hρ : Integrable ρ) (hpos : ∀ x, 0 ≤ ρ x)
    (hmajor : ∀ x ∈ Icc a b ∩ diskLineDomain c r y, |deriv f x| ≤ ρ x)
    (hcluster : ∀ i p q u v,
      (⟨p, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
      (⟨q, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[diskLineDomain c r y] p) f →
      MapClusterPt v (𝓝[diskLineDomain c r y] q) f → |v - u| ≤ A i) :
    1 ≤ (∫ x, ρ x) +
      ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y := by
  apply line_payment_through_disks c r A hr hA hdisj hab ha hb (f := fun x => 1 - f x)
    (contDiffOn_const.sub hf) (by simp [hone]) (by simp [hzero]) hρ hpos
  · intro x hx
    simpa only [deriv_const_sub, abs_neg] using hmajor x hx
  · intro i p q u v hp hq hu hv
    have hc : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    have hu' : MapClusterPt (1 - u) (𝓝[diskLineDomain c r y] p) f := by
      simpa only [Function.comp_def, sub_sub_cancel] using hu.continuousAt_comp hc.continuousAt
    have hv' : MapClusterPt (1 - v) (𝓝[diskLineDomain c r y] q) f := by
      simpa only [Function.comp_def, sub_sub_cancel] using hv.continuousAt_comp hc.continuousAt
    have h := hcluster i p q (1 - u) (1 - v) hp hq hu' hv'
    rw [show (1 - v) - (1 - u) = u - v by ring, abs_sub_comm] at h
    exact h
theorem parallel_line_payment_in_region_either_order
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    {W : Set ℂ} (hW : MeasurableSet W) (hWB : W ⊆ closedBall 0 L)
    (henergy : IntegrableOn (euclideanGradientEnergy v) W)
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ a ∈ diskLineDomain c r y ∧
      b ∈ diskLineDomain c r y ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ ((v (horizontalLine y a) = 0 ∧ v (horizontalLine y b) = 1) ∨
        (v (horizontalLine y a) = 1 ∧ v (horizontalLine y b) = 0)) ∧
      ∀ x ∈ Icc a b ∩ diskLineDomain c r y, horizontalLine y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in W, euclideanGradientEnergy v z) +
      ∑ i, 2 * r i * A i := by
  let U := (⋃ i, closedBall (c i) (r i))ᶜ
  let E := W
  let ρ := E.indicator (euclideanGradientNorm v)
  have hU : IsOpen U := (isClosed_iUnion_of_finite (fun i => isClosed_closedBall)).isOpen_compl
  have hE : MeasurableSet E := hW
  have hρ : MemLp ρ 2 volume := memLp_indicator_euclideanGradientNorm hE henergy
  have hρpos : ∀ z, 0 ≤ ρ z := fun _ => indicator_nonneg
    (fun z _ => Real.sqrt_nonneg (euclideanGradientEnergy v z)) _
  have hρsupport : support ρ ⊆ closedBall 0 L := by
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem (fun he : z ∈ E => h (hWB he)) _)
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
    obtain ⟨a, b, hab, haD, hbD, haB, hbB, hvalues, hsegment⟩ := hcross y hy
    have hf : ContDiffOn ℝ 1 (v ∘ horizontalLine y) (diskLineDomain c r y) :=
      hv.comp (contDiff_horizontalLine y).contDiffOn (fun _ hx => hx)
    have hmajor : ∀ x ∈ Icc a b ∩ diskLineDomain c r y,
        |deriv (v ∘ horizontalLine y) x| ≤ ρ (horizontalLine y x) := by
      intro x hx
      have hxE : horizontalLine y x ∈ E := hsegment x hx
      change |deriv (v ∘ horizontalLine y) x| ≤ E.indicator (euclideanGradientNorm v) (horizontalLine y x)
      rw [indicator_of_mem hxE]
      exact horizontal_derivative_le_gradient ((hv.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by norm_num))
    have hcl : ∀ i p q u w,
        (⟨p, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
        (⟨q, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
        MapClusterPt u (𝓝[diskLineDomain c r y] p) (v ∘ horizontalLine y) →
        MapClusterPt w (𝓝[diskLineDomain c r y] q) (v ∘ horizontalLine y) → |w - u| ≤ A i := by
      intro i p q u w hp hq hu hw
      exact hcluster i _ _ u w hp hq (horizontal_cluster_is_planar hu)
        (horizontal_cluster_is_planar hw)
    rcases hvalues with ⟨hzero, hone⟩ | ⟨hone, hzero⟩
    · exact line_payment_through_disks c r A hr hA hdisj hab haD hbD hf hzero hone hiy
        (fun x => hρpos _) hmajor hcl
    · exact line_payment_through_disks_one_zero c r A hr hA hdisj hab haD hbD hf hone hzero hiy
        (fun x => hρpos _) hmajor hcl
  have h := integrated_parallel_line_payment c r A hJfinite hr hA hL hρ hρpos hρsupport hpay
  have hsq : (fun z => ρ z ^ 2) = E.indicator (euclideanGradientEnergy v) := by
    funext z
    by_cases hz : z ∈ E
    · simp only [ρ, indicator_of_mem hz, euclideanGradientNorm_sq]
    · simp only [ρ, indicator_of_notMem hz, zero_pow (by norm_num : 2 ≠ 0)]
  rw [hsq, integral_indicator hE] at h
  exact h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RotatedRealEnergy ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
private theorem real_linear_complex_expansion (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
theorem euclideanGradientEnergy_rotation (a : Circle) {v : ℂ → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (rotation a z)) :
    euclideanGradientEnergy (v ∘ rotation a) z = euclideanGradientEnergy v (rotation a z) := by
  have hd := (hv.hasFDerivAt.comp z (rotation a).hasFDerivAt).fderiv
  unfold euclideanGradientEnergy
  rw [hd]
  change (fderiv ℝ v (rotation a z) (rotation a 1)) ^ 2 +
    (fderiv ℝ v (rotation a z) (rotation a Complex.I)) ^ 2 = _
  rw [real_linear_complex_expansion _ (rotation a 1),
    real_linear_complex_expansion _ (rotation a Complex.I)]
  simp only [rotation_apply, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero]
  have ha : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, Circle.normSq_coe, pow_two] using
      (Complex.normSq_apply (a : ℂ)).symm.trans (Circle.normSq_coe a)
  linear_combination ((fderiv ℝ v ((a : ℂ) * z) 1) ^ 2 +
    (fderiv ℝ v ((a : ℂ) * z) Complex.I) ^ 2) * ha
theorem integral_energy_rotation_on (a : Circle)
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v U)
    {s : Set ℂ} (hs : MeasurableSet s) (hsU : s ⊆ U)
    (hi : IntegrableOn (euclideanGradientEnergy v) s) :
    IntegrableOn (euclideanGradientEnergy (v ∘ rotation a)) (rotation a ⁻¹' s) ∧
      (∫ z in rotation a ⁻¹' s, euclideanGradientEnergy (v ∘ rotation a) z) =
        ∫ z in s, euclideanGradientEnergy v z := by
  have hm := (rotation a).measurePreserving.restrict_preimage_emb
    (rotation a).toMeasurableEquiv.measurableEmbedding s
  have hc : IntegrableOn (euclideanGradientEnergy v ∘ rotation a) (rotation a ⁻¹' s) :=
    (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : euclideanGradientEnergy (v ∘ rotation a) =ᵐ[volume.restrict (rotation a ⁻¹' s)]
      euclideanGradientEnergy v ∘ rotation a := by
    filter_upwards [ae_restrict_mem (hs.preimage (rotation a).continuous.measurable)] with z hz
    exact euclideanGradientEnergy_rotation a
      ((hv.contDiffAt (hU.mem_nhds (hsU hz))).differentiableAt (by norm_num))
  refine ⟨hc.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact (rotation a).measurePreserving.setIntegral_preimage_emb
    (rotation a).toMeasurableEquiv.measurableEmbedding (euclideanGradientEnergy v) s
theorem integral_energy_rotation (a : Circle)
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (hi : IntegrableOn (euclideanGradientEnergy v) U) :
    IntegrableOn (euclideanGradientEnergy (v ∘ rotation a)) (rotation a ⁻¹' U) ∧
      (∫ z in rotation a ⁻¹' U, euclideanGradientEnergy (v ∘ rotation a) z) =
        ∫ z in U, euclideanGradientEnergy v z := by
  have hm := (rotation a).measurePreserving.restrict_preimage_emb
    (rotation a).toMeasurableEquiv.measurableEmbedding U
  have hc : IntegrableOn (euclideanGradientEnergy v ∘ rotation a) (rotation a ⁻¹' U) :=
    (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : euclideanGradientEnergy (v ∘ rotation a) =ᵐ[volume.restrict (rotation a ⁻¹' U)]
      euclideanGradientEnergy v ∘ rotation a := by
    filter_upwards [ae_restrict_mem (hU.preimage (rotation a).continuous).measurableSet] with z hz
    exact euclideanGradientEnergy_rotation a
      ((hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
  refine ⟨hc.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact (rotation a).measurePreserving.setIntegral_preimage_emb
    (rotation a).toMeasurableEquiv.measurableEmbedding (euclideanGradientEnergy v) U
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RotatedLocalizedPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def rotatedLine (a : Circle) (y x : ℝ) : ℂ := rotation a (horizontalLine y x)
theorem rotated_line_payment_in_region
    (a : Circle) {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    {W : Set ℂ} (hW : MeasurableSet W) (hWU : W ⊆ (⋃ i, closedBall (c i) (r i))ᶜ)
    (hWB : W ⊆ closedBall 0 L) (henergy : IntegrableOn (euclideanGradientEnergy v) W)
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s ≠ t ∧
      rotatedLine a y s ∈ (⋃ i, closedBall (c i) (r i))ᶜ ∧
      rotatedLine a y t ∈ (⋃ i, closedBall (c i) (r i))ᶜ ∧
      rotatedLine a y s ∈ closedBall 0 L ∧ rotatedLine a y t ∈ closedBall 0 L ∧
      v (rotatedLine a y s) = 0 ∧ v (rotatedLine a y t) = 1 ∧
      ∀ x ∈ uIcc s t, rotatedLine a y x ∈ (⋃ i, closedBall (c i) (r i))ᶜ →
        rotatedLine a y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in W, euclideanGradientEnergy v z) + 2 * L * Real.sqrt (∑ i, A i ^ 2) := by
  let R := rotation a
  let U := (⋃ i, closedBall (c i) (r i))ᶜ
  let V := (⋃ i, closedBall (R.symm (c i)) (r i))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hVU : V = R ⁻¹' U := by
    simp only [V, U, preimage_compl, preimage_iUnion, R.preimage_closedBall]
  have hvV : ContDiffOn ℝ 1 (v ∘ R) V := by
    rw [hVU]
    exact hv.comp R.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  obtain ⟨hiV, heV⟩ := integral_energy_rotation_on a hU hv hW hWU henergy
  have hball (z : ℂ) : z ∈ R ⁻¹' closedBall (0 : ℂ) L ↔ z ∈ closedBall 0 L := by
    simp only [R.preimage_closedBall, map_zero]
  have hdV : Pairwise (Disjoint on fun i => closedBall (R.symm (c i)) (r i)) := by
    intro i j hij
    simpa only [R.preimage_closedBall] using (hdisj hij).preimage R
  have hclV : ∀ i p q u w, p ∈ closedBall (R.symm (c i)) (r i) →
      q ∈ closedBall (R.symm (c i)) (r i) →
      MapClusterPt u (𝓝[V] p) (v ∘ R) → MapClusterPt w (𝓝[V] q) (v ∘ R) →
      |w - u| ≤ A i := by
    intro i p q u w hp hq hu hw
    apply hcluster i (R p) (R q) u w
    · change p ∈ R ⁻¹' closedBall (c i) (r i)
      rwa [R.preimage_closedBall]
    · change q ∈ R ⁻¹' closedBall (c i) (r i)
      rwa [R.preimage_closedBall]
    · apply MapClusterPt.of_comp _ hu
      rw [hVU]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨R.continuous.continuousAt.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
    · apply MapClusterPt.of_comp _ hw
      rw [hVU]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨R.continuous.continuousAt.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hp : (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in R ⁻¹' W, euclideanGradientEnergy (v ∘ R) z) + ∑ i, 2 * r i * A i :=
    parallel_line_payment_in_region_either_order
      (fun i => R.symm (c i)) r A hr hA hL hdV hvV
      (hW.preimage R.continuous.measurable)
      (fun z hz => (hball z).mp (hWB hz)) hiV hclV hJ ?_
  · rw [heV] at hp
    have ht := parallel_disk_tolls_le_square_norm c r A hr hL hdisj hsub
    rw [integral_parallel_disk_tolls c r A hr] at ht
    exact hp.trans (add_le_add le_rfl ht)
  intro y hy
  obtain ⟨s, t, hst, hs, ht, hsB, htB, hs0, ht1, hseg⟩ := hcross y hy
  have hmem (x : ℝ) : horizontalLine y x ∈ V ↔ rotatedLine a y x ∈ U := by
    rw [hVU]
    rfl
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · refine ⟨s, t, hlt, (hmem s).mpr hs, (hmem t).mpr ht,
      (hball _).mp hsB, (hball _).mp htB, Or.inl ⟨hs0, ht1⟩, ?_⟩
    intro x hx
    exact hseg x (Icc_subset_uIcc hx.1) ((hmem x).mp hx.2)
  · refine ⟨t, s, hgt, (hmem t).mpr ht, (hmem s).mpr hs,
      (hball _).mp htB, (hball _).mp hsB, Or.inr ⟨ht1, hs0⟩, ?_⟩
    intro x hx
    exact hseg x (Icc_subset_uIcc' hx.1) ((hmem x).mp hx.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RealEndCorrespondence ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (L : AssignedRealModelLimit M)
theorem AssignedRealModelLimit.exists_source_end
    (hG : IsOpen G) {p : Sphere} (hp : p ∈ (extendAtInfinity L.function '' G)ᶜ) :
    ∃ q ∈ Gᶜ, ∃ E : RealTargetEnd L q, E.point = p := by
  obtain ⟨b, q, hq, hs, ht, hn⟩ := corresponding_source_end_of_target hG
    L.conformal.1 L.conformal.bijOn.injOn L.cores L.contours L.nested L.exhausts
    L.disjoint L.image_core L.boundary L.side hp
  have htn (n : ℕ) : closedTerminalCap (L.contours (n + 1) (b (n + 1))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (L.contours n (b n)) :=
    (matched_jordan_disk_subset_iff L.conformal.bijOn.injOn
      ((L.cores n).disk (b n)) ((L.cores (n + 1)).disk (b (n + 1)))
      (L.contours n (b n)) (L.contours (n + 1) (b (n + 1)))
      ((L.cores (n + 1)).boundary_subset_domain (b (n + 1)))
      (L.boundary (n + 1) (b (n + 1))) (L.side n (b n))).mp (hn n)
  exact ⟨q, hq, ⟨b, p, hp, hs, ht, htn⟩, rfl⟩
namespace RealTargetEnd
variable {L} {q : Sphere} (E : RealTargetEnd L q)
theorem marked_disk_subset
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {s : S} (hqs : π q = σ s) :
    ((↑) : ℂ → Sphere) '' Metric.closedBall (L.center s) (L.radius s) ⊆
      connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point := by
  obtain ⟨b, p, _, hs, ht, hdisk, _⟩ := L.marked s
  have hqm : q ∈ connectedComponentIn Gᶜ (d.sourceMark s) := by
    rw [d.sourceMark_component hr s]
    exact hqs
  have hqE : q ∈ ⋂ n, closedTerminalCap ((L.cores n).disk (E.address n)) :=
    E.source ▸ mem_connectedComponentIn hq
  have hqb : q ∈ ⋂ n, closedTerminalCap ((L.cores n).disk (b n)) := hs ▸ hqm
  have hb (n : ℕ) : b n = E.address n := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_closedTerminalCaps (L.cores n).disk
      (L.cores n).disjoint hne) (mem_iInter.mp hqb n) (mem_iInter.mp hqE n)
  have hbe : b = E.address := funext hb
  rw [hbe] at ht
  exact ht.trans E.target.symm ▸ hdisk
end RealTargetEnd
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionGeometry ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_frontier_point_outside_closedBall
    {K : Set ℂ} (hK : IsCompact K) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hnot : ¬ K ⊆ closedBall c r) :
    ∃ x ∈ frontier K, r < dist x c := by
  obtain ⟨y, hy, hyn⟩ := Set.not_subset.mp hnot
  have hyr : r < ‖y - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hyn
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨y, hy⟩
    ((continuous_id.sub continuous_const).norm.continuousOn)
  have hxr : r < ‖x - c‖ := hyr.trans_le (hmax hy)
  have hd : 0 < ‖x - c‖ := hr.trans_lt hxr
  refine ⟨x, ⟨subset_closure hx, ?_⟩, ?_⟩
  · intro hi
    obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    let t := δ / (2 * ‖x - c‖)
    have ht : 0 < t := div_pos hδ (mul_pos (by norm_num) hd)
    have htval : t * ‖x - c‖ = δ / 2 := by
      dsimp only [t]
      field_simp
    let z : ℂ := x + t • (x - c)
    have hzx : z - x = t • (x - c) := by dsimp only [z]; abel
    have hzc : z - c = (1 + t) • (x - c) := by dsimp only [z]; module
    have hzδ : z ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm, hzx, norm_smul, Real.norm_eq_abs, abs_of_pos ht, htval]
      linarith
    have hh : ‖z - c‖ ≤ ‖x - c‖ := hmax (hδK hzδ)
    rw [hzc, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t)] at hh
    nlinarith [mul_pos ht hd]
  · simpa only [dist_eq_norm] using hxr
theorem frontier_complement_component_subset_closure
    {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ Uᶜ) :
    frontier (connectedComponentIn Uᶜ q) ⊆ closure U := by
  have hK : IsClosed (connectedComponentIn Uᶜ q) := by
    rw [connectedComponentIn_eq_image hq]
    exact hU.isClosed_compl.isClosedMap_subtype_val _ isClosed_connectedComponent
  intro x hx
  have hxK : x ∈ connectedComponentIn Uᶜ q := hK.closure_eq ▸ hx.1
  by_contra hxc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hxc)
  have hballU : ball x δ ⊆ Uᶜ := by
    intro z hz hzu
    exact hball hz (subset_closure hzu)
  have hballK := (convex_ball x δ).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hδ) hballU
  rw [← connectedComponentIn_eq hxK] at hballK
  exact hx.2 (interior_maximal hballK isOpen_ball (mem_ball_self hδ))
theorem exists_domain_ball_near_component_frontier
    {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ Uᶜ)
    {x : ℂ} (hx : x ∈ frontier (connectedComponentIn Uᶜ q))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (a : ℂ) (s : ℝ), 0 < s ∧ closedBall a s ⊆ U ∩ ball x ρ := by
  have hxc := frontier_complement_component_subset_closure hU hq hx
  obtain ⟨a, ha, hax⟩ := Metric.mem_closure_iff.mp hxc ρ hρ
  have haB : a ∈ ball x ρ := by simpa only [mem_ball, dist_comm] using hax
  exact ⟨a, Metric.nhds_basis_closedBall.mem_iff.mp
    ((hU.inter isOpen_ball).mem_nhds ⟨ha, haB⟩)⟩
theorem exists_local_protrusion
    {K : Set ℂ} (hK : IsCompact K) (hconn : IsConnected K)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hDK : closedBall c r ⊆ K)
    (hne : K ≠ closedBall c r) :
    ∃ (x : ℂ) (ρ : ℝ) (Q : Set ℂ),
      0 < ρ ∧ x ∈ frontier K ∧
      Disjoint (closedBall x (2 * ρ)) (closedBall c r) ∧
      IsCompact Q ∧ IsConnected Q ∧ Q.Nontrivial ∧ x ∈ Q ∧
      Q ⊆ K ∩ ball x ρ := by
  have hnot : ¬ K ⊆ closedBall c r := fun h => hne (Subset.antisymm h hDK)
  obtain ⟨x, hx, hdist⟩ := exists_frontier_point_outside_closedBall hK hr hnot
  have hxD : x ∉ closedBall c r := by simpa only [mem_closedBall, not_le] using hdist
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closedBall.isOpen_compl.mem_nhds hxD)
  let ρ := δ / 4
  have hρ : 0 < ρ := div_pos hδ (by norm_num)
  have hd : Disjoint (closedBall x (2 * ρ)) (closedBall c r) := by
    apply Set.disjoint_left.mpr
    intro z hz hzD
    apply hball ?_ hzD
    have hz' : dist z x ≤ 2 * ρ := hz
    change dist z x < δ
    dsimp only [ρ] at hz'
    linarith
  have hnt : K.Nontrivial := by
    refine ⟨x, hK.isClosed.closure_eq ▸ hx.1, c, hDK (mem_closedBall_self hr), ?_⟩
    intro h
    subst x
    simp only [dist_self] at hdist
    linarith
  obtain ⟨Q, hQc, hQconn, hQnt, hxQ, hQsub⟩ := exists_nontrivial_subcontinuum_in_open
    hK hconn hnt (hK.isClosed.closure_eq ▸ hx.1) isOpen_ball (mem_ball_self hρ)
  exact ⟨x, ρ, Q, hρ, hx, hd, hQc, hQconn, hQnt, hxQ, hQsub⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionProjection ===
section
open Set Function Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
private def unitOfNonzero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz))⟩
private theorem one_add_im_ne_zero (t : ℝ) : (1 + (t : ℂ) * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
private def tiltedUnit (t : ℝ) : Circle :=
  unitOfNonzero (1 + (t : ℂ) * Complex.I) (one_add_im_ne_zero t)
private theorem continuous_tiltedUnit : Continuous (fun t : ℝ => (tiltedUnit t : ℂ)) := by
  change Continuous (fun t : ℝ => (1 + (t : ℂ) * Complex.I) /
    ((‖1 + (t : ℂ) * Complex.I‖ : ℝ) : ℂ))
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro t
    exact_mod_cast norm_ne_zero_iff.mpr (one_add_im_ne_zero t)
private theorem tiltedUnit_zero : (tiltedUnit 0 : ℂ) = 1 := by
  simp [tiltedUnit, unitOfNonzero]
theorem exists_transverse_rotation {v : ℂ} (hv : v ≠ 0) (w : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Circle, (rotation a v).im ≠ 0 ∧ |(rotation a w).im| < δ := by
  have hbase : ∃ b : Circle, ((b : ℂ) * w).im = 0 := by
    by_cases hw : w = 0
    · exact ⟨1, by simp [hw]⟩
    · refine ⟨unitOfNonzero (conj w) (by
        intro h
        apply hw
        simpa only [map_zero, Complex.conj_conj] using congrArg conj h), ?_⟩
      simp [unitOfNonzero, div_mul_eq_mul_div, Complex.div_im, Complex.mul_im]
      exact Or.inl (by ring)
  obtain ⟨b, hb⟩ := hbase
  let v' := (b : ℂ) * v
  let w' := (b : ℂ) * w
  have hv' : v' ≠ 0 := mul_ne_zero (Circle.coe_ne_zero b) hv
  have hw' : w'.im = 0 := hb
  have hcont : Continuous (fun t : ℝ => |((tiltedUnit t : ℂ) * w').im|) := by
    exact (Complex.continuous_im.comp (continuous_tiltedUnit.mul continuous_const)).abs
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |((tiltedUnit t : ℂ) * w').im| < δ := by
    apply (isOpen_lt hcont continuous_const).mem_nhds
    change |((tiltedUnit 0 : ℂ) * w').im| < δ
    simpa only [tiltedUnit_zero, one_mul, hw', abs_zero] using hδ
  by_cases him : v'.im = 0
  · have hre : v'.re ≠ 0 := by
      intro h
      apply hv'
      exact Complex.ext (by simpa using h) (by simpa using him)
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hsmall
    let t := ε / 2
    have ht : t ≠ 0 := ne_of_gt (half_pos hε)
    have htm : t ∈ ball (0 : ℝ) ε := by
      simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, t,
        abs_of_pos (half_pos hε)]
      linarith
    refine ⟨tiltedUnit t * b, ?_, ?_⟩
    · change (((tiltedUnit t : ℂ) * (b : ℂ)) * v).im ≠ 0
      rw [mul_assoc]
      change ((tiltedUnit t : ℂ) * v').im ≠ 0
      simp only [tiltedUnit, unitOfNonzero, div_mul_eq_mul_div, Complex.div_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_ofReal,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        zero_add, Complex.mul_re, Complex.I_re, Complex.I_im, mul_one, add_zero, him]
      simp only [zero_div, sub_zero]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero ht hre)
        (norm_ne_zero_iff.mpr (one_add_im_ne_zero t)))
        (mul_ne_zero (norm_ne_zero_iff.mpr (one_add_im_ne_zero t))
          (norm_ne_zero_iff.mpr (one_add_im_ne_zero t)))
    · simpa only [rotation_apply, Circle.coe_mul, mul_assoc, w'] using (show |((tiltedUnit t : ℂ) * w').im| < δ from he htm)
  · refine ⟨b, ?_, ?_⟩
    · exact him
    · simpa only [rotation_apply, hb, abs_zero] using hδ
theorem exists_transverse_interval {Q : Set ℂ} (hQ : IsConnected Q) (hnt : Q.Nontrivial)
    {x : ℂ} (hx : x ∈ Q) (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : Circle) (s t : ℝ), s < t ∧
      Icc s t ⊆ (fun z => (rotation a z).im) '' Q ∩
        Ioo ((rotation a c).im - δ) ((rotation a c).im + δ) := by
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  obtain ⟨a, hgap, hclose⟩ := exists_transverse_rotation (sub_ne_zero.mpr hyx) (x - c) hδ
  let p : ℂ → ℝ := fun z => (rotation a z).im
  have hp : Continuous p := Complex.continuous_im.comp (rotation a).continuous
  have hpQ := hQ.isPreconnected.image p hp.continuousOn
  have hpx : p x ∈ p '' Q := mem_image_of_mem _ hx
  have hpy : p y ∈ p '' Q := mem_image_of_mem _ hy
  have hne : p y ≠ p x := by
    intro he
    apply hgap
    simpa only [map_sub, Complex.sub_im, sub_eq_zero] using he
  have hxc : p c - δ < p x ∧ p x < p c + δ := by
    change |(rotation a (x - c)).im| < δ at hclose
    rw [map_sub, Complex.sub_im, abs_lt] at hclose
    constructor <;> linarith [hclose.1, hclose.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨s, hs, hsx⟩ := exists_between (max_lt hlt hxc.1)
    refine ⟨a, s, p x, hsx, ?_⟩
    intro z hz
    refine ⟨hpQ.Icc_subset hpy hpx ⟨(le_max_left _ _).trans (hs.le.trans hz.1), hz.2⟩, ?_⟩
    exact ⟨lt_of_lt_of_le ((le_max_right _ _).trans_lt hs) hz.1,
      lt_of_le_of_lt hz.2 hxc.2⟩
  · obtain ⟨t, hxt, ht⟩ := exists_between (lt_min hgt hxc.2)
    refine ⟨a, p x, t, hxt, ?_⟩
    intro z hz
    refine ⟨hpQ.Icc_subset hpx hpy ⟨hz.1, hz.2.trans (ht.le.trans (min_le_left _ _))⟩, ?_⟩
    exact ⟨lt_of_lt_of_le hxc.1 hz.1,
      lt_of_le_of_lt hz.2 (ht.trans_le (min_le_right _ _))⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactImageRetention ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem eventually_compact_subset_image_jordan_disk
    (hsch : PlanarSchoenflies)
    {G : Set ℂ} (hG : IsOpen G) {f : ℂ → ℂ} (hf : ContinuousOn f G)
    (hfo : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hfi : InjOn f G)
    (Gn : ℕ → Set ℂ) (hGn : ∀ n, IsOpen (Gn n)) (fn : ℕ → ℂ → ℂ)
    (hfn : ∀ n, ContinuousOn (fn n) (Gn n))
    (hfno : ∀ n S, IsOpen S → S ⊆ Gn n → IsOpen (fn n '' S))
    (hfni : ∀ n, InjOn (fn n) (Gn n))
    (hlim : TendstoLocallyUniformlyOn fn f atTop G)
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ G)
    (hretain : ∀ᶠ n in atTop, closure (jordanInterior H) ⊆ Gn n)
    {K : Set ℂ} (hK : IsCompact K) (hKf : K ⊆ f '' jordanInterior H) :
    ∀ᶠ n in atTop, K ⊆ fn n '' jordanInterior H := by
  classical
  obtain ⟨J, hJ, _, hJfront⟩ := exists_jordan_image_disk hsch hG hf hfo hfi H hHG
  have hex (n : ℕ) : ∃ Jn : ℂ ≃ₜ ℂ, closure (jordanInterior H) ⊆ Gn n →
      fn n '' jordanInterior H = jordanInterior Jn ∧
      frontier (jordanInterior Jn) = fn n '' frontier (jordanInterior H) := by
    by_cases hn : closure (jordanInterior H) ⊆ Gn n
    · obtain ⟨Jn, hJn, _, hJnf⟩ :=
        exists_jordan_image_disk hsch (hGn n) (hfn n) (hfno n) (hfni n) H hn
      exact ⟨Jn, fun _ => ⟨hJn, hJnf⟩⟩
    · exact ⟨J, fun h => (hn h).elim⟩
  choose Jn hJn using hex
  let γ : Circle → ℂ := fun t => f (H t)
  let γn : ℕ → Circle → ℂ := fun n t => fn n (H t)
  have hcircle (t : Circle) : H (t : ℂ) ∈ G := by
    apply hHG
    rw [closure_jordanInterior]
    exact ⟨(t : ℂ), by rw [Metric.mem_closedBall, dist_zero_right]; exact (Circle.norm_coe t).le, rfl⟩
  have hcurve : Continuous (fun t : Circle => H (t : ℂ)) :=
    H.continuous.comp continuous_subtype_val
  have hγ : Continuous γ := hf.comp_continuous hcurve hcircle
  have hrange : range (fun t : Circle => H (t : ℂ)) = frontier (jordanInterior H) := by
    rw [frontier_jordanInterior]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hγfront : range γ = frontier (jordanInterior J) := by
    rw [hJfront, ← hrange, ← range_comp]
    rfl
  have hγnfront : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (Jn n)) := by
    filter_upwards [hretain] with n hn
    rw [(hJn n hn).2, ← hrange, ← range_comp]
    rfl
  have hγlim : TendstoUniformly γn γ atTop := by
    apply tendstoUniformlyOn_univ.mp
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
    exact hlim.comp (fun t : Circle => H (t : ℂ)) (fun t _ => hcircle t) hcurve.continuousOn
  have hxH : H 0 ∈ jordanInterior H := ⟨0, by simp, rfl⟩
  have hxG := hHG (subset_closure hxH)
  have hxJ : f (H 0) ∈ jordanInterior J := hJ ▸ mem_image_of_mem f hxH
  have hxJn : ∀ᶠ n in atTop, fn n (H 0) ∈ jordanInterior (Jn n) := by
    filter_upwards [hretain] with n hn
    rw [← (hJn n hn).1]
    exact mem_image_of_mem _ hxH
  have hp := eventually_compact_subset_jordanInterior_of_anchor J Jn γ γn
    hγ hγfront hγnfront hγlim hxJ (hlim.tendsto_at hxG) hxJn hK (hJ ▸ hKf)
  filter_upwards [hp, hretain] with n hn hr
  rwa [← (hJn n hr).1] at hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FinitePlaneEmbedding ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
theorem IsSmoothSphereAt.continuousAt_finite_map
    {f : Sphere → Sphere} {z : ℂ} (hf : IsSmoothSphereAt f (z : Sphere))
    (hfinite : f (z : Sphere) ≠ OnePoint.infty) :
    ContinuousAt (fun w : ℂ => finiteCoord (f (w : Sphere))) z := by
  have he : sphereLocalMap f (z : Sphere) =
      fun w : ℂ => finiteCoord (f (w : Sphere)) := by
    funext w
    simp only [sphereLocalMap, chart, hfinite, ite_false, chartSymm_coe_apply]
  have hd := hf.2
  rw [he, chart_coe_self] at hd
  exact hd.continuousAt
theorem finite_part_image_eq {f : Sphere → Sphere} {S : Set ℂ}
    (hfinite : ∀ z ∈ S, f (z : Sphere) ≠ OnePoint.infty) :
    (fun z : ℂ => finiteCoord (f (z : Sphere))) '' S =
      ((↑) : ℂ → Sphere) ⁻¹' (f '' (((↑) : ℂ → Sphere) '' S)) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, (coe_finiteCoord (hfinite x hx)).symm⟩
  · rintro ⟨p, ⟨x, hx, rfl⟩, he⟩
    exact ⟨x, hx, by change finiteCoord (f (x : Sphere)) = z; rw [he, finiteCoord_coe]⟩
theorem IsSmoothSphereEquivalence.finite_open_embedding
    {f fi : Sphere → Sphere} {U V : Set Sphere} (h : IsSmoothSphereEquivalence f fi U V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) (hV : IsOpen V) :
    ContinuousOn (fun z : ℂ => finiteCoord (f (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' U) ∧
      (∀ S : Set ℂ, IsOpen S → S ⊆ ((↑) : ℂ → Sphere) ⁻¹' U →
        IsOpen ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' S)) ∧
      InjOn (fun z : ℂ => finiteCoord (f (z : Sphere))) (((↑) : ℂ → Sphere) ⁻¹' U) := by
  refine ⟨fun z hz => ((h.smooth _ hz).continuousAt_finite_map
    (h.finite_forward hinf hfix hz)).continuousWithinAt, ?_, ?_⟩
  · intro S hS hSU
    rw [finite_part_image_eq (fun z hz => h.finite_forward hinf hfix (hSU hz))]
    apply IsOpen.preimage OnePoint.continuous_coe
    apply h.isOpen_image hV (OnePoint.isOpen_image_coe.mpr hS)
    rintro _ ⟨z, hz, rfl⟩
    exact hSU hz
  · intro x hx y hy he
    apply OnePoint.coe_injective
    apply h.bijOn.injOn hx hy
    exact (coe_finiteCoord (h.finite_forward hinf hfix hx)).symm.trans
      ((congrArg ((↑) : ℂ → Sphere) he).trans (coe_finiteCoord (h.finite_forward hinf hfix hy)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealAnchorRetention ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (A : AssignedRealModelLimit M)
theorem plane_open_embedding (hG : IsOpen G) :
    ContinuousOn A.function (((↑) : ℂ → Sphere) ⁻¹' G) ∧
      (∀ S : Set ℂ, IsOpen S → S ⊆ ((↑) : ℂ → Sphere) ⁻¹' G →
        IsOpen (A.function '' S)) ∧
      InjOn A.function (((↑) : ℂ → Sphere) ⁻¹' G) := by
  have hinf : OnePoint.infty ∈ G := M.core_source 0 (M.plane_core 0 (Or.inr rfl))
  have hV : IsOpen (extendAtInfinity A.function '' G) :=
    A.conformal.1.isOpen_image hG hG (Subset.refl G)
  obtain ⟨fi, heq⟩ := A.conformal.exists_smooth_inverse hG hV
  simpa only [extendAtInfinity_coe, finiteCoord_coe] using
    heq.finite_open_embedding hinf (by simp) hV
theorem eventually_compact_subset_anchor_image
    (hsch : PlanarSchoenflies) (hG : IsOpen G) (H : ℂ ≃ₜ ℂ)
    (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    {K : Set ℂ} (hK : IsCompact K) (hKA : K ⊆ A.function '' jordanInterior H) :
    ∀ᶠ n in atTop, K ⊆
      (fun z : ℂ => finiteCoord ((M.stages (A.subsequence n)).forward z)) '' jordanInterior H := by
  let _ : ∀ n, Fintype (M.stages (A.subsequence n)).indices :=
    fun n => (M.stages (A.subsequence n)).finite_indices.fintype
  have hF := A.plane_open_embedding hG
  let Gn (n : ℕ) : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹'
    openCompletedRegion (M.stages (A.subsequence n)).terminals.H
  have hdata (n : ℕ) := (M.stages (A.subsequence n)).equivalence.finite_open_embedding
    (M.stages (A.subsequence n)).source_infty (M.stages (A.subsequence n)).principal.1
    (M.stages (A.subsequence n)).circle_domain.1
  apply eventually_compact_subset_image_jordan_disk hsch (hG.preimage OnePoint.continuous_coe)
    hF.1 hF.2.1 hF.2.2 Gn
    (fun n => (isOpen_openCompletedRegion (M.stages (A.subsequence n)).terminals.H).preimage
      OnePoint.continuous_coe)
    (fun n z => finiteCoord ((M.stages (A.subsequence n)).forward z))
    (fun n => (hdata n).1) (fun n => (hdata n).2.1) (fun n => (hdata n).2.2)
    A.converges H hHG ?_ hK hKA
  have hsourceG : ((↑) : ℂ → Sphere) '' closure (jordanInterior H) ⊆ G := by
    rintro _ ⟨z, hz, rfl⟩
    exact hHG hz
  filter_upwards [A.strict.tendsto_atTop (M.eventually_model_contains
    ((isCompact_closure_jordanInterior H).image OnePoint.continuous_coe) hsourceG)] with n hn
  exact fun z hz => hn (mem_image_of_mem _ hz)
theorem eventually_zero_on_anchor_image
    (hsch : PlanarSchoenflies) (hG : IsOpen G) (H : ℂ ≃ₜ ℂ)
    (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (l : ℕ) (hzero : ∀ z ∈ closure (jordanInterior H), d.physical l (Complex.equivRealProdCLM z) = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKA : K ⊆ A.function '' jordanInterior H) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      (z : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse z) = 0 := by
  have hsourceK := (isCompact_closure_jordanInterior H).image OnePoint.continuous_coe
  have hsourceG : ((↑) : ℂ → Sphere) '' closure (jordanInterior H) ⊆ G := by
    rintro _ ⟨z, hz, rfl⟩
    exact hHG hz
  filter_upwards [A.eventually_compact_subset_anchor_image hsch hG H hHG hK hKA,
    A.strict.tendsto_atTop (M.eventually_model_contains hsourceK hsourceG),
    A.strict.tendsto_atTop (M.eventually_test_eq hsourceK hsourceG l)] with n hn hM htest
  intro z hz
  obtain ⟨x, hx, he⟩ := hn hz
  have hxsource := hM (mem_image_of_mem ((↑) : ℂ → Sphere) (subset_closure hx))
  have hxfinite := (M.stages (A.subsequence n)).equivalence.finite_forward
    (M.stages (A.subsequence n)).source_infty (M.stages (A.subsequence n)).principal.1 hxsource
  change finiteCoord ((M.stages (A.subsequence n)).forward x) = z at he
  have he' : (M.stages (A.subsequence n)).forward x = (z : Sphere) := by
    rw [← coe_finiteCoord hxfinite, he]
  refine ⟨he' ▸ (M.stages (A.subsequence n)).equivalence.mapsTo hxsource, ?_⟩
  rw [← he', (M.stages (A.subsequence n)).equivalence.left_inv x hxsource]
  change (M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n))
    (Complex.equivRealProdCLM x) = 0
  exact (htest x (mem_image_of_mem ((↑) : ℂ → Sphere) (subset_closure hx))).trans
    (hzero x (subset_closure hx))
end CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealEndProtrusion ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd L q)
theorem plane_eq_component {x : ℂ} (hx : x ∈ E.plane) :
    E.plane = connectedComponentIn
      (((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity L.function '' G)ᶜ) x := by
  let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity L.function '' G)ᶜ
  have hED : E.plane ⊆ D := fun _ hz =>
    connectedComponentIn_subset (extendAtInfinity L.function '' G)ᶜ E.point hz
  apply Subset.antisymm
  · exact E.plane_connected.isPreconnected.subset_connectedComponentIn hx hED
  · have himage : IsPreconnected (((↑) : ℂ → Sphere) '' connectedComponentIn D x) :=
      isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    have hsub : ((↑) : ℂ → Sphere) '' connectedComponentIn D x ⊆
        connectedComponentIn (extendAtInfinity L.function '' G)ᶜ (x : Sphere) :=
      himage.subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn (hED hx)))
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact connectedComponentIn_subset D x hz)
    rw [← connectedComponentIn_eq hx] at hsub
    exact fun z hz => hsub (mem_image_of_mem _ hz)
theorem exists_protrusion_and_anchor
    (hG : IsOpen G)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {s : S} (hqs : π q = σ s)
    (hne : E.plane ≠ closedBall (L.center s) (L.radius s)) :
    ∃ (x : ℂ) (ρ : ℝ) (Q : Set ℂ) (a : ℂ) (δ : ℝ),
      0 < ρ ∧ x ∈ frontier E.plane ∧
      Disjoint (closedBall x (2 * ρ)) (closedBall (L.center s) (L.radius s)) ∧
      IsCompact Q ∧ IsConnected Q ∧ Q.Nontrivial ∧ x ∈ Q ∧
      Q ⊆ E.plane ∩ ball x ρ ∧ 0 < δ ∧
      closedBall a δ ⊆ (((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity L.function '' G)) ∩ ball x ρ := by
  have hD : closedBall (L.center s) (L.radius s) ⊆ E.plane := by
    intro z hz
    exact E.marked_disk_subset hr hq hqs (mem_image_of_mem _ hz)
  obtain ⟨x, ρ, Q, hρ, hx, hd, hQc, hQconn, hQnt, hxQ, hQsub⟩ :=
    exists_local_protrusion E.plane_compact E.plane_connected (L.bounds s).2.1 hD hne
  have hxE : x ∈ E.plane := E.plane_compact.isClosed.closure_eq ▸ hx.1
  have hU : IsOpen (((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity L.function '' G)) :=
    (L.conformal.1.isOpen_image hG hG (Subset.refl G)).preimage OnePoint.continuous_coe
  have hxfront : x ∈ frontier (connectedComponentIn
      ((((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity L.function '' G))ᶜ) x) := by
    simpa only [← preimage_compl, ← E.plane_eq_component hxE] using hx
  obtain ⟨a, δ, hδ, hanchor⟩ := exists_domain_ball_near_component_frontier hU
    (connectedComponentIn_subset (extendAtInfinity L.function '' G)ᶜ E.point hxE) hxfront hρ
  exact ⟨x, ρ, Q, a, δ, hρ, hx, hd, hQc, hQconn, hQnt, hxQ, hQsub, hδ, hanchor⟩
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionTestGeometry ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure LocalEndTestGeometry {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere}
    {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
    (E : RealTargetEnd A q) where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  continuum : Set ℂ
  compact : IsCompact continuum
  in_component : continuum ⊆ E.plane
  in_region : continuum ⊆ closedBall center radius
  sourceAnchor : ℂ ≃ₜ ℂ
  source_inside : closure (jordanInterior sourceAnchor) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G
  anchorCenter : ℂ
  anchorRadius : ℝ
  anchorRadius_pos : 0 < anchorRadius
  anchor_image : closedBall anchorCenter anchorRadius ⊆ A.function '' jordanInterior sourceAnchor
  anchor_region : closedBall anchorCenter anchorRadius ⊆ closedBall center radius
  direction : Circle
  lower : ℝ
  upper : ℝ
  width_pos : lower < upper
  projection : Icc lower upper ⊆
    (fun z => ((rotation direction).symm z).im) '' continuum ∩
      Ioo (((rotation direction).symm anchorCenter).im - anchorRadius)
        (((rotation direction).symm anchorCenter).im + anchorRadius)
namespace LocalEndTestGeometry
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
public def boundRadius : ℝ := max (3 * M.radius) (T.radius + ‖T.center‖)
theorem model_bound : 3 * M.radius ≤ T.boundRadius := le_max_left _ _
theorem region_bound : closedBall T.center T.radius ⊆ closedBall 0 T.boundRadius := by
  intro z hz
  rw [mem_closedBall]
  calc
    dist z 0 ≤ dist z T.center + dist T.center 0 := dist_triangle _ _ _
    _ ≤ T.radius + ‖T.center‖ := by
      rw [dist_zero_right]
      linarith [mem_closedBall.mp hz]
    _ ≤ T.boundRadius := le_max_right _ _
end LocalEndTestGeometry
namespace RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd A q)
theorem exists_local_test_geometry (hG : IsOpen G)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {s : S} (hqs : π q = σ s)
    (hne : E.plane ≠ closedBall (A.center s) (A.radius s)) :
    ∃ T : LocalEndTestGeometry E,
      Disjoint (closedBall T.center (2 * T.radius)) (closedBall (A.center s) (A.radius s)) := by
  obtain ⟨x, ρ, Q, a, δ, hρ, _, hsep, hQc, hQconn, hQnt, hxQ, hQsub, hδ, hball⟩ :=
    E.exists_protrusion_and_anchor hG hr hq hqs hne
  have ha := hball (mem_closedBall_self hδ.le)
  have haimage : a ∈ A.function '' (((↑) : ℂ → Sphere) ⁻¹' G) := by
    obtain ⟨p, hp, he⟩ := ha.1
    cases p using OnePoint.rec with
    | infty => simp only [extendAtInfinity_infty] at he; exact (OnePoint.coe_ne_infty a he.symm).elim
    | coe z => exact ⟨z, hp, OnePoint.coe_injective he⟩
  obtain ⟨H, η, hη, hHG, hηsub⟩ := exists_source_jordan_anchor
    (hG.preimage OnePoint.continuous_coe) (A.plane_open_embedding hG).2.1
    isOpen_ball haimage ha.2
  obtain ⟨rot, lo, hi, hlt, hproj⟩ := exists_transverse_interval hQconn hQnt hxQ a hη
  refine ⟨{
    center := x
    radius := ρ
    radius_pos := hρ
    continuum := Q
    compact := hQc
    in_component := fun z hz => (hQsub hz).1
    in_region := fun z hz => ball_subset_closedBall (hQsub hz).2
    sourceAnchor := H
    source_inside := hHG
    anchorCenter := a
    anchorRadius := η
    anchorRadius_pos := hη
    anchor_image := fun z hz => (hηsub hz).1
    anchor_region := fun z hz => ball_subset_closedBall (hηsub hz).2
    direction := rot⁻¹
    lower := lo
    upper := hi
    width_pos := hlt
    projection := by simpa only [rotation_symm, inv_inv] using hproj
  }, hsep⟩
end RealTargetEnd
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AnchoredMeanCollars ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
 theorem exists_anchored_shrinking_weighted_collars
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G U B E : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hB : IsClosed B) (hTD : IsTotallyDisconnected B) (hdisj : Disjoint U B)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B) (hE : IsClosed E) (hEU : E ⊆ U)
    (hinfty : π OnePoint.infty ∉ B) {p : Sphere} (hpB : p ∈ B) (hp : p ≠ OnePoint.infty) :
    ∃ D : ℕ → WeightedCollar G π B p (fun _ => 0),
      (∀ n, closure (D (n+1)).region ⊆ (D n).region) ∧
      (∀ W ∈ 𝓝 p, ∃ k : ℕ, ∀ n ≥ k, closure (D n).region ⊆ W) ∧
      Disjoint E (closure (D 0).region) ∧ OnePoint.infty ∉ closure (D 0).region := by
  have hpE : p ∉ E := fun hx => disjoint_left.mp hdisj (hEU hx) hpB
  have hpi : p ≠ π OnePoint.infty := fun h => hinfty (h ▸ hpB)
  obtain ⟨D, hD, hnest, _, hshrink⟩ := exists_shrinking_weighted_collars
    hcoarea hsard hsch G π hπ hclosed hsurj hr hB hTD hbad hpB hpi
    (hE.isOpen_compl.inter isClosed_singleton.isOpen_compl) ⟨hpE, hp⟩
    (fun _ => 0) measurable_const (by simp)
  refine ⟨D, hnest, (fun W hW => by
    obtain ⟨k, hk⟩ := hshrink W hW
    exact ⟨k, fun n hn => (hk n hn).1⟩), disjoint_left.mpr ?_, ?_⟩
  · intro x hxE hxD
    exact (hD hxD).1 hxE
  · intro hx
    exact (hD hx).2 rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionAnchors ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem FiniteTransfer.LocalEndTestGeometry.exists_endpoint_anchors
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
    {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
    (hU : IsOpen U) (hπ : Continuous π) (e : G ≃ₜ U)
    (he : ∀ x : G, (e x).val = π x.val) :
    ∃ EStar Anchor : Set Sphere, IsCompact EStar ∧ IsClosed Anchor ∧
      EStar ⊆ interior Anchor ∧ Anchor ⊆ U ∧
      π OnePoint.infty ∈ interior EStar ∧
      (∀ z ∈ closure (jordanInterior T.sourceAnchor), π (z : Sphere) ∈ EStar) := by
  have hinfty : OnePoint.infty ∈ G := M.core_source 0 (M.plane_core 0 (Or.inr rfl))
  let K : Set Sphere := {π OnePoint.infty} ∪
    π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior T.sourceAnchor))
  have hK : IsCompact K := isCompact_singleton.union
    (((isCompact_closure_jordanInterior T.sourceAnchor).image OnePoint.continuous_coe).image hπ)
  have hKU : K ⊆ U := by
    rintro x (hx | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · rw [mem_singleton_iff] at hx
      rw [hx, ← he ⟨_, hinfty⟩]
      exact (e ⟨_, hinfty⟩).property
    · rw [← he ⟨_, T.source_inside hz⟩]
      exact (e ⟨_, T.source_inside hz⟩).property
  obtain ⟨EStar, hcompact, _, hKE, hEU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨Anchor, _, hclosed, hEA, hAU⟩ := exists_compact_closed_between hcompact hU hEU
  refine ⟨EStar, Anchor, hcompact, hclosed, hEA, hAU, hKE (Or.inl rfl), ?_⟩
  intro z hz
  exact interior_subset (hKE (Or.inr ⟨_, ⟨z, hz, rfl⟩, rfl⟩))
 theorem FiniteTransfer.LocalEndTestGeometry.exists_endpoint_anchors_retaining
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
    {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
    (hU : IsOpen U) (hπ : Continuous π) (e : G ≃ₜ U)
    (he : ∀ x : G, (e x).val = π x.val)
    (E₀ : Set Sphere) (hE₀ : IsCompact E₀) (hE₀U : E₀ ⊆ U) :
    ∃ EStar Anchor : Set Sphere, IsCompact EStar ∧ IsClosed Anchor ∧
      EStar ⊆ interior Anchor ∧ Anchor ⊆ U ∧
      E₀ ⊆ interior EStar ∧ π OnePoint.infty ∈ interior EStar ∧
      (∀ z ∈ closure (jordanInterior T.sourceAnchor), π (z : Sphere) ∈ EStar) := by
  obtain ⟨E₁, A₁, hE₁, _, hE₁A₁, hA₁U, hinfty1, hsource⟩ :=
    T.exists_endpoint_anchors hU hπ e he
  have hE₁U : E₁ ⊆ U := fun x hx => hA₁U (interior_subset (hE₁A₁ hx))
  obtain ⟨EStar, hcompact, _, hKE, hEU⟩ :=
    exists_compact_closed_between (hE₀.union hE₁) hU (union_subset hE₀U hE₁U)
  obtain ⟨Anchor, _, hclosed, hEA, hAU⟩ := exists_compact_closed_between hcompact hU hEU
  refine ⟨EStar, Anchor, hcompact, hclosed, hEA, hAU,
    (fun _ hx => hKE (Or.inl hx)), hKE (Or.inr (interior_subset hinfty1)), ?_⟩
  intro z hz
  exact interior_subset (hKE (Or.inr (hsource z hz)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorRawCompatibility ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem raw_barrier_compatibility_with_prior_levels
    [MeasurableSpace C(PathTime, Sphere)]
    (hLusin : FiniteTorusAnalyticMeasurability)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {B F : Set Sphere} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hbad : π '' d.physicalDomainᶜ ⊆ B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hBclosure : B ⊆ closure d.quotientDomain)
    (hF : MeasurableSet F) (hFB : F ⊆ B)
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (Q : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      Q.graph i)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (∑'x, m x ^ 2) ≠ ∞) (hmF : ∀x ∈ F, m x = 0)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (ν : Measure Sphere)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : Sphere → ℝ) (hu : ∀x ∈ d.quotientDomain, u x ∈ Icc 0 1)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hband : ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
      liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s)
    (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (hN : (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))
      (N n labels) = 0) :
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle))))
      (freeComponentFailure F (circleBandGraph d.quotientDomain u)
        (fun i => Q.graph i) labels) = 0 := by
  have htrace := (boundaryTrace_of_ennreal_budget hu hBclosure hm hband).2
  apply raw_barrier_compatibility_of_finite_level_payments hLusin d hU hG hdisj
    π hπ hsurj hfiber he hB hTD hbad hBU hUB hF hFB (hFB.trans hBclosure) harcs
    (fun i => Q.graph i)
    Q.closed
    (fun i x t => by rw [hlevels]; rfl) g m
    Q.length
    (fun i => Q.weighted i g hg henergy) hm hmF hweights
    (fun i x => by simpa only [hlevels, mem_preimage, Prod.swap_prod_mk] using hpoint i x)
    ν N u (realBoundaryTrace d.quotientDomain u)
    (fun x hx => by rw [abs_of_nonneg (hu x hx).1]; exact (hu x hx).2)
    hpay (fun x hx => htrace x (hFB hx) (hmF x hx)) n labels hN
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PriorSmoothedCompatibility ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem smoothed_barrier_compatibility_with_prior_levels
    [MeasurableSpace C(PathTime, Sphere)]
    (hLusin : FiniteTorusAnalyticMeasurability)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {B F : Set Sphere} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hbad : π '' d.physicalDomainᶜ ⊆ B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hBclosure : B ⊆ closure d.quotientDomain)
    (hF : MeasurableSet F) (hFB : F ⊆ B)
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (Q : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      Q.graph i)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : (∑'x, m x ^ 2) ≠ ∞) (hmF : ∀x ∈ F, m x = 0)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (ν : Measure Sphere)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : Sphere → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hband : ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
      liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s)
    (v : PhysicalRealCoordinate d π)
    (hcontract : ∀s ∈ B,
      liminf u (𝓝[d.quotientDomain] s) ≤ liminf v.quotient (𝓝[d.quotientDomain] s) ∧
      limsup v.quotient (𝓝[d.quotientDomain] s) ≤ limsup u (𝓝[d.quotientDomain] s))
    (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (hN : (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))
      (N n labels) = 0) :
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle))))
      (freeComponentFailure F (circleBandGraph d.quotientDomain v.quotient)
        (fun i => Q.graph i) labels) = 0 := by
  apply band_contraction_preserves_compatibility
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))) F
    (circleBandGraph d.quotientDomain v.quotient) (circleBandGraph d.quotientDomain u)
    (fun i => Q.graph i) labels
  · intro x hx
    apply circle_band_subset_of_real_band
    apply real_band_subset_of_liminf_limsup d.quotientDomain u v.quotient
      hu v.quotient_unit (hBclosure (hFB hx)) (hcontract x (hFB hx)).1 (hcontract x (hFB hx)).2
  · exact raw_barrier_compatibility_with_prior_levels hLusin d hU hG hdisj
      π hπ hsurj hfiber he hB hTD hbad hBU hUB hBclosure hF hFB harcs Q hlevels
      g hg henergy m hm hmF hweights hpoint ν N u (fun x _ => hu x) hpay hband n labels hN
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CompatibleLevelBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure CompatibleLevelBarrier (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (previous : PriorLevelFamily d.physicalDomain π) (flags EStar : Set Sphere)
    (regions : ℕ → Set Sphere) (f : d.quotientDomain → Sphere) (W₁ : Set Sphere) where
  coordinate : PhysicalRealCoordinate d π
  level : ℕ
  penalty : Set Sphere
  penalty_open : IsOpen penalty
  penalty_inside : closure penalty ⊆ d.quotientDomain
  penalty_disjoint : Disjoint d.anchor (closure penalty)
  penalty_avoids : ∀x : d.quotientDomain, x.val ∈ closure penalty → f x ∉ W₁
  zero : ∀x ∈ EStar, coordinate.quotient x = 0
  one : ∀x ∈ closure (regions level) ∩ d.quotientDomain, coordinate.quotient x = 1
  exclusions : Set Sphere
  exclusions_countable : exclusions.Countable
  prior_flags : flags ⊆ exclusions
  weight : Sphere → ℝ≥0∞
  weight_finite : (∑'s, weight s ^ 2) < ∞
  weight_support : support weight ⊆ exclusions
  band_bound : ∀s ∈ d.dust, ENNReal.ofReal
    (limsup coordinate.quotient (𝓝[d.quotientDomain] s) -
      liminf coordinate.quotient (𝓝[d.quotientDomain] s)) ≤ weight s
  compatible : ∀n labels, (volume.prod (Measure.pi (fun _ : Fin (n + 1) =>
    (volume : Measure UnitAddCircle))))
    (freeComponentFailure (d.dust \ exclusions)
      (circleBandGraph d.quotientDomain coordinate.quotient)
      (fun i => previous.graph i) labels) = 0
namespace CompatibleLevelBarrier
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {previous : PriorLevelFamily d.physicalDomain π} {flags EStar : Set Sphere}
  {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere} {W₁ : Set Sphere}
public def controlledSize (B : CompatibleLevelBarrier d π previous flags EStar regions f W₁) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∫x in FiniteTransfer.realChartDomain d.physicalDomain \
    (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' B.penalty,
      FiniteTransfer.gradientEnergy B.coordinate.physical
        (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x)) +
    countingSquareNorm B.weight
theorem finite_compatibility
    (B : CompatibleLevelBarrier d π previous flags EStar regions f W₁)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (d.dust \ B.exclusions)
        (circleBandGraph d.quotientDomain B.coordinate.quotient)
        (fun i => previous.graph i) labels) = 0 := by
  cases n with
  | zero => simp only [freeComponentFailure_empty_labels, measure_empty]
  | succ n => exact B.compatible n labels
theorem controlledSize_le_of_partial_bounds
    (B : CompatibleLevelBarrier d π previous flags EStar regions f W₁)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hbound : ∀i : Fin 2, eLpNorm (fun x => (fderiv ℝ B.coordinate.physical x)
      (if i = 0 then (1, 0) else (0, 1))) 2
      (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain \
        (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' B.penalty)) ≤ A) :
    B.controlledSize ≤ 2 * A + countingSquareNorm B.weight := by
  refine add_le_add ?_ le_rfl
  have hb := physical_coordinate_gradient_size_le d π B.coordinate
    (fun _ hx => hx.1) hA hbound
  have h := ENNReal.ofReal_le_ofReal hb
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hA] using h
end CompatibleLevelBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SelectableLevelBarrier ===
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
 theorem exists_selectable_level_barrier
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) (p : d.dust)
    (previous : PriorLevelFamily d.physicalDomain π)
    (flags EStar : Set Sphere) (hinfty : π OnePoint.infty ∈ interior EStar)
    (regions : ℕ → Set Sphere) (f : d.quotientDomain → Sphere) (W : Set Sphere)
    (R : CompatibleLevelBarrier d π previous flags EStar regions f W)
    (A : Set (SelectableMaskedCoordinate d π))
    (label : SelectableMaskedCoordinate d π → ℕ)
    (hflags : ∀ a ∈ A, a.flags ⊆ flags)
    (hgraphs : ∀ a ∈ A, a.coordinate.graph = previous.graph (label a)) :
    ∃ c : SelectableMaskedCoordinate d π, c.CompatibleWith A ∧
      c.coordinate.graph = circleBandGraph d.quotientDomain R.coordinate.quotient ∧
      ∃ P : RealCoordinatePresentation d π c.coordinate, P.coordinate = R.coordinate := by
  have hempty (j n : ℕ) (labels : Fin n → ℕ) (_ : ∀ i, labels i < j) :
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ d.dust)
          (circleBandGraph d.quotientDomain R.coordinate.quotient)
          (fun _ => circleBandGraph d.quotientDomain R.coordinate.quotient) labels) = 0 := by
    simp [freeComponentFailure]
  let F := realCoordinateFamily d hU hdense π he hB (fun _ => R.coordinate)
    d.dust (Subset.refl _) (fun _ => R.weight) (fun _ => R.weight_finite)
    (fun _ _ hx _ => hx) (fun _ => R.band_bound) hempty
  let C := F.maskedCoordinate hG p 0
  obtain ⟨c, hc, hmark⟩ := SelectableMaskedCoordinate.exists_of_real hcoarea d hU hG π he
    R.coordinate C rfl (R.exclusions ∩ d.dust)
    (R.exclusions_countable.mono inter_subset_left) inter_subset_right
  have hgraph : c.coordinate.graph = circleBandGraph d.quotientDomain R.coordinate.quotient := by
    rw [hc]
    rfl
  refine ⟨c, ⟨?_, ?_⟩, hgraph, ?_⟩
  · intro a ha x hx
    exact hmark ⟨R.prior_flags (hflags a ha hx), a.flags_dust hx⟩
  · intro n q hq
    rw [hgraph]
    have hz := R.finite_compatibility n (label ∘ q)
    rw [UngatedRealTest.freeComponentFailure_congr_selected (d.dust \ R.exclusions)
      (circleBandGraph d.quotientDomain R.coordinate.quotient) previous.graph
      (fun i : Fin n => (q i).coordinate.graph) (label ∘ q) id
      (fun i => (hgraphs (q i) (hq i)).symm)] at hz
    apply measure_mono_null (freeComponentFailure_mono_free ?_ _ _ id) hz
    intro x hx
    exact ⟨hx.1, fun hr => hx.2 (hmark ⟨hr, hx.1⟩)⟩
  · refine ⟨{
      coordinate := R.coordinate
      graph_eq := hgraph
      mask_eq_univ := by rw [hc]; rfl
      physical_eq := by intro x; rw [hc]; rfl
      band_width := by intro s; rw [hc]; rfl
      compactSupport := ((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' interior EStar)ᶜ
      isCompact_support := isCompact_finite_preimage
        (isOpen_interior.preimage hπ).isClosed_compl (fun h => h hinfty)
      zero_off := ?_
      zero_infty := fun _ => R.zero _ (interior_subset hinfty) }, rfl⟩
    intro z _ hz
    apply R.zero
    apply interior_subset
    by_contra hn
    exact hz hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LevelBarrierLocalizedNorm ===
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
namespace CompatibleLevelBarrier
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {previous : PriorLevelFamily d.physicalDomain π} {flags EStar : Set Sphere}
  {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere} {W : Set Sphere}
  (R : CompatibleLevelBarrier d π previous flags EStar regions f W)
 theorem controlledSize_ne_top : R.controlledSize ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) R.weight_finite.ne⟩
 theorem localized_norm_le_controlledSize
    {P : Set ℂ}
    (hP : (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' R.penalty ⊆
      Complex.equivRealProdCLM '' P) :
    Real.sqrt (∫ x in realChartDomain d.physicalDomain \ (Complex.equivRealProdCLM '' P),
      gradientEnergy R.coordinate.physical (fun z => sphericalMetricFactor z • 1) x) +
      (countingSquareNorm R.weight).toReal ≤ R.controlledSize.toReal := by
  let E := (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' R.penalty
  have hsub : realChartDomain d.physicalDomain \ (Complex.equivRealProdCLM '' P) ⊆
      realChartDomain d.physicalDomain \ E := by
    intro x hx
    exact ⟨hx.1, fun he => hx.2 (hP he)⟩
  have henergy := integrable_gradientEnergy_spherical_of_memLp
    (R.coordinate.physical_energy.mono_measure
      (Measure.restrict_mono_set volume (show realChartDomain d.physicalDomain \ E ⊆
        realChartDomain d.physicalDomain from sdiff_subset)))
  have hi := setIntegral_mono_set henergy
    (Eventually.of_forall fun x => by rw [gradientEnergy_spherical]; positivity)
    (Eventually.of_forall fun x hx => hsub hx)
  change _ ≤ (ENNReal.ofReal _ + countingSquareNorm R.weight).toReal
  have hw : countingSquareNorm R.weight ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) R.weight_finite.ne
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hw,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact add_le_add (Real.sqrt_le_sqrt hi) le_rfl
 theorem real_band_norm_le
    (hclosure : d.dust ⊆ closure d.quotientDomain)
    {A : Type*} (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust) :
    Real.sqrt (∑' s, (limsup R.coordinate.quotient (𝓝[d.quotientDomain] (a s)) -
      liminf R.coordinate.quotient (𝓝[d.quotientDomain] (a s))) ^ 2) ≤
      (countingSquareNorm R.weight).toReal := by
  have hunit (x : Sphere) (_ : x ∈ d.quotientDomain) : |R.coordinate.quotient x| ≤ 1 := by
    rw [abs_of_nonneg (R.coordinate.quotient_unit x).1]
    exact (R.coordinate.quotient_unit x).2
  exact real_square_norm_le_counting _ R.weight a ha
    (fun s => boundary_width_nonneg hunit (hclosure (haB (mem_range_self s))))
    (fun s => R.band_bound (a s) (haB (mem_range_self s))) R.weight_finite
end CompatibleLevelBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalizedTerminalPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem TerminalComponentAssignment.parallel_line_payment_in_region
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
    {W : Set ℂ} (hW : MeasurableSet W) (hWB : W ⊆ closedBall 0 L)
    (henergy : IntegrableOn
      (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))) W)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ V ∧ (horizontalLine y t : Sphere) ∈ V ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction w (fi (horizontalLine y s)) = 0 ∧
      sphereRealFunction w (fi (horizontalLine y t)) = 1 ∧
      ∀ x ∈ Icc s t, (horizontalLine y x : Sphere) ∈ V → horizontalLine y x ∈ W) :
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
  apply parallel_line_payment_in_region_square_norm c r A hr
    (fun _ => Metric.diam_nonneg) hL hd hsub hv' hW hWB henergy hcl hJ
  intro y hy
  obtain ⟨s, t, hst, hsV, htV, hsB, htB, hs0, ht1, hsegment⟩ := hcross y hy
  refine ⟨s, t, hst, ?_, ?_, hsB, htB, hs0, ht1, ?_⟩
  · change horizontalLine y s ∈ (⋃ j, closedBall (c j) (r j))ᶜ
    rw [← hU]
    exact hsV
  · change horizontalLine y t ∈ (⋃ j, closedBall (c j) (r j))ᶜ
    rw [← hU]
    exact htV
  · intro x hx
    apply hsegment x hx.1
    change horizontalLine y x ∈ ((↑) : ℂ → Sphere) ⁻¹' V
    have hz : horizontalLine y x ∈ (⋃ j, closedBall (c j) (r j))ᶜ := hx.2
    simpa only [hU] using hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.TransportedRealLocalization ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem transported_real_energy_on_source_set
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (w : (ℝ × ℝ) → ℝ) (hw : ContDiffOn ℝ ∞ w (realChartDomain U))
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p)
    (hg : ∀ x ∈ realChartDomain U, (g x).PosDef)
    (hi : IntegrableOn (gradientEnergy w g) (realChartDomain U))
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsU : s ⊆ realChartDomain U) :
    IntegrableOn (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
      (Complex.equivRealProdCLM ⁻¹' (sphereRealMap f '' s)) ∧
    (∫ z in Complex.equivRealProdCLM ⁻¹' (sphereRealMap f '' s),
      euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) z) =
      ∫ x in s, gradientEnergy w g x := by
  have hO := isOpen_realChartDomain hU
  obtain ⟨hW, hv, _⟩ := transported_real_coordinate heq hV hUinf hfix hO (Subset.refl _) w hw
  have himage : MeasurableSet (sphereRealMap f '' s) :=
    hs.image_of_continuousOn_injOn
      (fun x hx => (heq.real_smooth hUinf hfix (hsU hx)).continuousAt.continuousWithinAt)
      ((heq.real_bijOn hUinf hfix).injOn.mono hsU)
  have htarget := (integrable_transported_real_coordinate_iff heq hV hUinf hfix
    hO (Subset.refl _) w hw hs hsU hf (fun x hx => hg x (hsU hx))).mpr (hi.mono_set hsU)
  obtain ⟨hc, he⟩ := real_gradient_energy_in_complex_coordinates hW himage (image_mono hsU)
    (hv.of_le (by norm_num)) htarget
  rw [← transported_sphereRealFunction_eq] at hc he
  exact ⟨hc, he.trans (integral_transported_real_coordinate heq hV hUinf hfix
    hO (Subset.refl _) w hw hs hsU hf (fun x hx => hg x (hsU hx)))⟩
namespace FiniteTransfer.RealTransferStage
variable {S : Type*} {n : ℕ} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {u : Fin n → (ℝ × ℝ) → ℝ} {a b : Fin n → S → ℝ}
  {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε : ℝ}
  (M : RealTransferStage G π σ u a b Flag O K₀ ε)
theorem transported_energy_away_lt (l : Fin n)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEc : E ⊆ M.core)
    {W : Set ℂ} (hW : W ⊆ Complex.equivRealProdCLM ⁻¹'
      (sphereRealMap M.forward '' (realChartDomain (openCompletedRegion M.terminals.H) \ E))) :
    IntegrableOn (euclideanGradientEnergy
      ((sphereRealFunction (M.functions l) ∘ M.inverse) ∘ ((↑) : ℂ → Sphere))) W ∧
    (∫ z in W, euclideanGradientEnergy
      ((sphereRealFunction (M.functions l) ∘ M.inverse) ∘ ((↑) : ℂ → Sphere)) z) <
      (∫ x in realChartDomain G \ E,
        gradientEnergy (u l) (fun z => sphericalMetricFactor z • 1) x) + ε := by
  let _ : Fintype M.indices := M.finite_indices.fintype
  let A := realChartDomain (openCompletedRegion M.terminals.H)
  have hA : IsOpen A := isOpen_realChartDomain (isOpen_openCompletedRegion M.terminals.H)
  obtain ⟨hi, he⟩ := transported_real_energy_on_source_set M.equivalence
    (isOpen_openCompletedRegion M.terminals.H) M.circle_domain.1 M.source_infty M.principal.1
    (M.functions l) (M.functions_smooth_source l) M.metric_conformal
    (fun x _ => M.metric_pos x) (M.functions_integrable_source l)
    (hA.measurableSet.diff hE) sdiff_subset
  refine ⟨hi.mono_set hW, lt_of_le_of_lt ?_ (M.source_energy l E hE hEc)⟩
  apply le_trans (setIntegral_mono_set hi
    (ae_of_all _ (fun z => euclideanGradientEnergy_nonneg _ z))
    (Eventually.of_forall fun _ hz => hW hz))
  rw [he]
  exact setIntegral_mono_set ((M.integrable l).mono_set sdiff_subset)
    (ae_of_all _ (fun x => gradientEnergy_nonneg _ M.metric_pos x))
    (Eventually.of_forall fun _ hx =>
      ⟨openCompletedRegion_subset_completedRegion M.terminals.H hx.1, hx.2⟩)
end FiniteTransfer.RealTransferStage
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalizedRealStage ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTransferStage
variable {S : Type*} {n : ℕ} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {u : Fin n → (ℝ × ℝ) → ℝ} {a b : Fin n → S → ℝ}
  {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε : ℝ}
  (M : RealTransferStage G π σ u a b Flag O K₀ ε)
theorem localized_line_payment
    (T : TerminalComponentAssignment M.terminals.H M.forward M.domain)
    (l : Fin n) {L : ℝ} (hL : 0 ≤ L)
    (hbound : M.domainᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEc : E ⊆ M.core)
    {W : Set ℂ} (hW : MeasurableSet W) (hWB : W ⊆ closedBall 0 L)
    (hWsrc : W ⊆ Complex.equivRealProdCLM ⁻¹'
      (sphereRealMap M.forward '' (realChartDomain (openCompletedRegion M.terminals.H) \ E)))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ M.domain ∧ (horizontalLine y t : Sphere) ∈ M.domain ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction (M.functions l) (M.inverse (horizontalLine y s)) = 0 ∧
      sphereRealFunction (M.functions l) (M.inverse (horizontalLine y t)) = 1 ∧
      ∀ x ∈ Icc s t, (horizontalLine y x : Sphere) ∈ M.domain → horizontalLine y x ∈ W) :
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
  have hp := T.parallel_line_payment_in_region M.equivalence M.circle_domain
    (M.equivalence.infty_mem_target M.source_infty M.principal.1) hL hbound
    (M.functions l) M.extension_open M.terminal_frontier_extension
    (M.functions_smooth l).continuousOn hv hW hWB hi hJ hcross
  have hosc : Real.sqrt (∑ i : M.indices,
      diam (M.functions l '' frontier (realJordanInterior (M.terminals.H i))) ^ 2) ≤
      Real.sqrt (∑' s, (b l s - a l s) ^ 2) + ε := by
    simpa only [terminalOscillation, tsum_fintype] using (M.oscillation l).le
  exact hp.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy.le)
      (mul_nonneg (Real.sqrt_nonneg _) hL))
    (mul_le_mul_of_nonneg_left hosc (mul_nonneg (by norm_num) hL)))
end CircleDomainRigidity.FiniteTransfer.RealTransferStage
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.LocalizedRealLimit ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (A : AssignedRealModelLimit M)
theorem localized_line_payment
    (harea : ExteriorCoefficientAreaTheorem) (hε : Tendsto ε atTop (𝓝 0))
    (l : ℕ) {L : ℝ} (hL : 3 * M.radius ≤ L)
    {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEK : E ⊆ realChartDomain K)
    (W : ℕ → Set ℂ) (hW : ∀ n, MeasurableSet (W n))
    (hWB : ∀ n, W n ⊆ closedBall 0 L)
    (hWsrc : ∀ᶠ n in atTop, W n ⊆ Complex.equivRealProdCLM ⁻¹'
      (sphereRealMap (M.stages (A.subsequence n)).forward ''
        (realChartDomain (openCompletedRegion (M.stages (A.subsequence n)).terminals.H) \ E)))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      (horizontalLine y t : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (horizontalLine y s)) = 0 ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (horizontalLine y t)) = 1 ∧
      ∀ x ∈ Icc s t, (horizontalLine y x : Sphere) ∈ (M.stages (A.subsequence n)).domain →
        horizontalLine y x ∈ W n) :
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
    have hp := (M.stages (A.subsequence n)).localized_line_payment
      (A.assignment (A.subsequence n)) (prefixIndex l (A.subsequence n)) hL0 (hbound n)
      hE hec (hW n) (hWB n) hsrc hJ hcr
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
end CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedRegionAvoidance ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem eventually_image_compact_avoids_closed
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {K W : Set ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hW : IsClosed W)
    (hd : Disjoint (F '' K) W) (hlim : TendstoUniformlyOn f F atTop K) :
    ∀ᶠ n in atTop, Disjoint (f n '' K) W := by
  have hsub : F '' K ⊆ Wᶜ := fun _ hx hw => Set.disjoint_left.mp hd hx hw
  obtain ⟨δ, hδ, hsmall⟩ := (hK.image_of_continuousOn hF).exists_thickening_subset_open
    hW.isOpen_compl hsub
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ hz
  apply hsmall ?_ hz
  exact mem_thickening_iff.mpr ⟨F x, mem_image_of_mem _ hx, by simpa only [dist_comm] using hn x hx⟩
namespace FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (A : AssignedRealModelLimit M)
theorem eventually_avoids_closed
    {K W : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hW : IsClosed W) (hd : Disjoint (A.function '' K) W) :
    ∀ᶠ n in atTop, Disjoint
      ((fun z : ℂ => finiteCoord ((M.stages (A.subsequence n)).forward z)) '' K) W := by
  have hF : ContinuousOn A.function K := by
    intro z hz
    have h := continuousAt_finite_part_of_conformalAt (A.conformal.1 _ (hKG hz))
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using h.continuousWithinAt
  exact eventually_image_compact_avoids_closed hK hF hW hd
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (A.converges.mono hKG))
theorem eventually_region_over_source_complement
    {K W : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hW : IsClosed W) (hd : Disjoint (A.function '' K) W) :
    ∀ᶠ n in atTop,
      ((((↑) : ℂ → Sphere) ⁻¹' (M.stages (A.subsequence n)).domain) ∩ W) ⊆
        Complex.equivRealProdCLM ⁻¹'
          (sphereRealMap (M.stages (A.subsequence n)).forward ''
            (realChartDomain (openCompletedRegion (M.stages (A.subsequence n)).terminals.H) \
              (Complex.equivRealProdCLM '' K))) := by
  filter_upwards [A.eventually_avoids_closed hK hKG hW hd] with n hn
  intro z hz
  have hzreal : Complex.equivRealProdCLM z ∈ realChartDomain (M.stages (A.subsequence n)).domain := by
    simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz.1
  have hbij := (M.stages (A.subsequence n)).equivalence.real_bijOn
    (M.stages (A.subsequence n)).source_infty (M.stages (A.subsequence n)).principal.1
  have himage := hbij.surjOn hzreal
  obtain ⟨x, hx, hxe⟩ := himage
  refine ⟨x, ⟨hx, fun hxB => ?_⟩, hxe⟩
  obtain ⟨w, hw, rfl⟩ := hxB
  have hweq : finiteCoord ((M.stages (A.subsequence n)).forward w) = z := by
    apply Complex.equivRealProdCLM.injective
    simpa only [sphereRealMap, ContinuousLinearEquiv.symm_apply_apply] using hxe
  exact Set.disjoint_left.mp hn ⟨w, hw, hweq⟩ hz.2
end FiniteTransfer.AssignedRealModelLimit
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalizedGeometricPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (A : AssignedRealModelLimit M)
theorem line_payment_away_from_compact
    (harea : ExteriorCoefficientAreaTheorem) (hε : Tendsto ε atTop (𝓝 0))
    (l : ℕ) {L : ℝ} (hL : 3 * M.radius ≤ L)
    {K W : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hW : IsClosed W) (hWB : W ⊆ closedBall 0 L)
    (hd : Disjoint (A.function '' K) W)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      (horizontalLine y t : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (horizontalLine y s)) = 0 ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (horizontalLine y t)) = 1 ∧
      ∀ x ∈ Icc s t, (horizontalLine y x : Sphere) ∈ (M.stages (A.subsequence n)).domain →
        horizontalLine y x ∈ W) :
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
  apply A.localized_line_payment harea hε l hL (hK.image OnePoint.continuous_coe)
    (by rintro _ ⟨z, hz, rfl⟩; exact hKG hz)
    (hK.image Complex.equivRealProdCLM.continuous).measurableSet hEK V
    (fun n => (((M.stages (A.subsequence n)).circle_domain.1.preimage
      OnePoint.continuous_coe).measurableSet.inter hW.measurableSet))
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


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m17 : Prop := ∀ (a b : ℝ), MeasureTheory.MeasureSpace.volume (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a b) = ENNReal.ofReal (Min.min 1 (b - a))
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m17
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
