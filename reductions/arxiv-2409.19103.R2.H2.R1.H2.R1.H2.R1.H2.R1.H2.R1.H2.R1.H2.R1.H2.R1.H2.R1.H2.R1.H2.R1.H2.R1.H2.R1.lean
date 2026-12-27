import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierTrialMetric ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def barrierConstructionConstant (C : ℝ) : ℝ≥0∞ :=
  max (2 * ENNReal.ofReal (4 * (9 * C))) 4
theorem barrierConstructionConstant_ne_top (C : ℝ) : barrierConstructionConstant C ≠ ∞ := by
  apply ne_of_lt
  exact max_lt_iff.mpr ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, by norm_num⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem trial_metric_norm_lower_bound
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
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
    (hno : ∀R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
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
  obtain ⟨R, hR⟩ := exists_controlled_compatible_real_barrier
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


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ConstrainedCostCodes ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
public abbrev ConstrainedCostCode (d : PathCodeData X Y) (p : D → X)
    (c : D → ℝ≥0∞) (ν : Measure X) :=
  {Γ : FiniteCostCode d p c // ν (residualImage d.dust Γ.val.val) = 0}
omit [BorelSpace D] [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [Countable D] in
theorem measurableSet_constrainedCostCode (d : PathCodeData X Y) (p : D → X)
    (c : D → ℝ≥0∞) (ν : Measure X) [SFinite ν] (hB : IsClosed d.dust) :
    MeasurableSet {Γ : FiniteCostCode d p c | ν (residualImage d.dust Γ.val.val) = 0} :=
  (measurableSet_residualImageMass_zero hB ν).preimage
    (measurable_subtype_coe.comp measurable_subtype_coe)
omit [BorelSpace D] [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [Countable D] in
theorem standardBorel_constrainedCostCode (d : PathCodeData X Y) (p : D → X)
    (c : D → ℝ≥0∞) (ν : Measure X) [SFinite ν] (hB : IsClosed d.dust)
    [StandardBorelSpace (FiniteCostCode d p c)] :
    StandardBorelSpace (ConstrainedCostCode d p c ν) :=
  (measurableSet_constrainedCostCode d p c ν hB).standardBorel
public def finiteCodeMeasure (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : FiniteCostCode d p c) : FiniteMeasure (PathCostSpace Y D) :=
  ⟨pathCostMeasure d p c Γ.val, inferInstance⟩
theorem measurable_finiteCodeMeasure (d : PathCodeData X Y) (p : D → X)
    (c : D → ℝ≥0∞) (hU : IsOpen d.quotientDomain) :
    Measurable (finiteCodeMeasure d p c) :=
  ((measurable_pathCostMeasure d hU p c).comp measurable_subtype_coe).subtype_mk
public def constrainedCodeMeasure (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (ν : Measure X) (Γ : ConstrainedCostCode d p c ν) : FiniteMeasure (PathCostSpace Y D) :=
  finiteCodeMeasure d p c Γ.val
theorem measurable_constrainedCodeMeasure (d : PathCodeData X Y) (p : D → X)
    (c : D → ℝ≥0∞) (ν : Measure X) (hU : IsOpen d.quotientDomain) :
    Measurable (constrainedCodeMeasure d p c ν) :=
  (measurable_finiteCodeMeasure d p c hU).comp measurable_subtype_coe
public def sparseConstrainedCostCode (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (ν : Measure X) (e : ℕ ↪ ℕ) (Γ : ConstrainedCostCode d p c ν) :
    ConstrainedCostCode d p c ν :=
  ⟨sparseFiniteCostCode d p c e Γ.val, by
    change ν (residualImage d.dust (sparseTaggedPath e Γ.val.val.val)) = 0
    rw [residualImage_sparse]
    exact Γ.property⟩
omit [BorelSpace X] [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D] in
theorem measurable_sparseConstrainedCostCode (d : PathCodeData X Y) (p : D → X)
    (c : D → ℝ≥0∞) (ν : Measure X) (e : ℕ ↪ ℕ) :
    Measurable (sparseConstrainedCostCode d p c ν e) :=
  ((measurable_sparseFiniteCostCode d p c e).comp measurable_subtype_coe).subtype_mk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ConstrainedCodeLaws ===
section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
public def constrainedCodeToBase (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (ν : Measure X) (Γ : ConstrainedCostCode d p c ν) : BasePathCode d := Γ.val.val
omit [BorelSpace X] [BorelSpace D] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D] in
theorem measurable_constrainedCodeToBase (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X) :
    Measurable (constrainedCodeToBase d p c ν) :=
  measurable_subtype_coe.comp measurable_subtype_coe
public def constrainedCodeLaw (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (ν : Measure X) (P : ProbabilityMeasure (ConstrainedCostCode d p c ν)) :
    ProbabilityMeasure (BasePathCode d) := P.map (measurable_constrainedCodeToBase d p c ν).aemeasurable
omit [BorelSpace D] [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [Countable D] in
theorem constrainedCodeLaw_residual_null (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X) [SFinite ν]
    (hB : IsClosed d.dust) (P : ProbabilityMeasure (ConstrainedCostCode d p c ν)) :
    ∀ᵐ Γ ∂(constrainedCodeLaw d p c ν P : Measure (BasePathCode d)),
      ν (residualImage d.dust Γ.val) = 0 := by
  apply (ae_map_iff (measurable_constrainedCodeToBase d p c ν).aemeasurable
    ((measurableSet_residualImageMass_zero hB ν).preimage measurable_subtype_coe)).mpr
  exact Eventually.of_forall fun Γ => Γ.property
theorem constrainedCodeLaw_finite (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X)
    (P : ProbabilityMeasure (ConstrainedCostCode d p c ν)) :
    ∀ᵐ Γ ∂(constrainedCodeLaw d p c ν P : Measure (BasePathCode d)),
      pathCostMeasure d p c Γ univ < ∞ := by
  apply (ae_map_iff (measurable_constrainedCodeToBase d p c ν).aemeasurable
    (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_pathCostMeasure d hU p c)) measurable_const)).mpr
  exact Eventually.of_forall fun Γ => Γ.val.property
theorem mean_constrainedCodeLaw (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X)
    (P : ProbabilityMeasure (ConstrainedCostCode d p c ν)) {A : Set (PathCostSpace Y D)}
    (hA : MeasurableSet A) :
    meanCodeCost d p c (constrainedCodeLaw d p c ν P) A =
      ∫⁻ Γ, (constrainedCodeMeasure d p c ν Γ : Measure (PathCostSpace Y D)) A
        ∂(P : Measure (ConstrainedCostCode d p c ν)) := by
  rw [meanCodeCost_apply d hU p c _ hA]
  exact lintegral_map ((Measure.measurable_coe hA).comp
    (measurable_pathCostMeasure d hU p c)) (measurable_constrainedCodeToBase d p c ν)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CodeModulusExtraction ===
section
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
omit [BorelSpace X] [BorelSpace D] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D] in
theorem costAdmissible_iff_constrained (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X)
    (h : PathCostSpace Y D → ℝ≥0∞) :
    CostAdmissible d p c ν h ↔
      ∀ Γ : ConstrainedCostCode d p c ν,
        1 ≤ ∫⁻ z, h z ∂(constrainedCodeMeasure d p c ν Γ : Measure (PathCostSpace Y D)) := by
  constructor
  · intro hadm Γ
    exact hadm Γ.val.val Γ.val.property Γ.property
  · intro hadm Γ hfinite hres
    exact hadm ⟨⟨Γ, hfinite⟩, hres⟩
variable [PolishSpace Y] [PolishSpace D]
theorem positive_modulus_code_law (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X) [SFinite ν]
    [StandardBorelSpace (ConstrainedCostCode d p c ν)]
    (μ : Measure Y) [IsFiniteMeasure μ] (τ : Measure LevelTuple) [IsFiniteMeasure τ]
    (hc : (∑' s, c s ^ 2) < ∞)
    (hdual : MeasureImageDuality (ConstrainedCostCode d p c ν) (PathCostSpace Y D))
    (hlift : MeasurePlanLifting (ConstrainedCostCode d p c ν) (PathCostSpace Y D))
    (r : ℝ≥0) (hr : 0 < r)
    (hmod : (r : ℝ≥0∞) < measureFamilyModulus (ConstrainedCostCode d p c ν)
      (PathCostSpace Y D) (pathCostReference μ c τ) (constrainedCodeMeasure d p c ν)) :
    ∃ (P : ProbabilityMeasure (BasePathCode d)) (q : PathCostSpace Y D → ℝ≥0∞),
      Measurable q ∧
      meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q ∧
      (∫⁻ z, q z ^ 2 ∂pathCostReference μ c τ) ≤ (r : ℝ≥0∞)⁻¹ ∧
      (∀ᵐ Γ ∂(P : Measure (BasePathCode d)), pathCostMeasure d p c Γ univ < ∞) ∧
      (∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ν (residualImage d.dust Γ.val) = 0) := by
  let : IsFiniteMeasure (pathCostReference μ c τ) := finite_pathCostReference μ c hc τ
  obtain ⟨P, q, hq, hbar, he⟩ := indexed_measure_duality _ _ hdual hlift
    (constrainedCodeMeasure d p c ν) (measurable_constrainedCodeMeasure d p c ν hU)
    (pathCostReference μ c τ) r hr hmod
  refine ⟨constrainedCodeLaw d p c ν P, q, hq, ?_, he,
    constrainedCodeLaw_finite d hU p c ν P, constrainedCodeLaw_residual_null d p c ν hB P⟩
  ext E hE
  rw [mean_constrainedCodeLaw d hU p c ν P hE]
  exact hbar E hE
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierModulus ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem barrier_modulus_lower_bound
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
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
    (hno : ∀R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      β ≤ R.controlledSize) :
    (β / (2 * barrierConstructionConstant C)) ^ 2 ≤
      measureFamilyModulus (ConstrainedCostCode d a c ν) (PathCostSpace Sphere A)
        (pathCostReference sphericalArea c (tupleReference ω)) (constrainedCodeMeasure d a c ν) := by
  apply le_modulus_of_admissible_norm_bound
  intro h hh hadm
  by_cases heh : (∫⁻z, h z ^ 2 ∂pathCostReference sphericalArea c (tupleReference ω)) < ∞
  · apply ENNReal.div_le_of_le_mul'
    exact trial_metric_norm_lower_bound hcoarea hLusin hsard hsch d hU hG hdisj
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


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableLawExtraction ===
section
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D] [PolishSpace Y] [PolishSpace D]
theorem prescribed_countable_law_of_positive_modulus (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i))
    (p : D → X) (hp : Function.Injective p) (c : D → ℝ≥0∞)
    (hc0 : ∀ s, c s ≠ 0) (hct : ∀ s, c s ≠ ∞) (hc : (∑' s, c s ^ 2) < ∞)
    (ν : Measure X) [IsFiniteMeasure ν] [NullSingletonClass ν]
    [StandardBorelSpace (ConstrainedCostCode d p c ν)]
    (flags : Set X) (hflags : flags.Countable) (hν : ν d.dustᶜ = 0)
    (hunique : ∀ x ∈ d.dust \ flags, ∀ i t u,
      (t, x) ∈ d.levels i → (u, x) ∈ d.levels i → t = u)
    (μ : Measure Y) [IsFiniteMeasure μ]
    (ω : TupleType → ℝ≥0∞) (hω : (∑' i, ω i) < ∞)
    (hdual : MeasureImageDuality (ConstrainedCostCode d p c ν) (PathCostSpace Y D))
    (hlift : MeasurePlanLifting (ConstrainedCostCode d p c ν) (PathCostSpace Y D))
    (r : ℝ≥0) (hr : 0 < r)
    (hmod : (r : ℝ≥0∞) < measureFamilyModulus (ConstrainedCostCode d p c ν)
      (PathCostSpace Y D) (pathCostReference μ c (tupleReference ω))
        (constrainedCodeMeasure d p c ν)) :
    ∃ (P : ProbabilityMeasure (BasePathCode d)) (g : Y → ℝ≥0∞) (q : LevelTuple → ℝ≥0∞),
      Measurable g ∧ Measurable q ∧
      meanCodeOccupation d P = μ.withDensity g ∧
      (∫⁻ y, g y ^ 2 ∂μ) ≤ (r : ℝ≥0∞)⁻¹ ∧
      countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (p s)) ≤
        (r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1 ∧
      meanCodeTuple d P = (tupleReference ω).withDensity q ∧
      (∫⁻ t, q t ^ 2 ∂tupleReference ω) ≤ (r : ℝ≥0∞)⁻¹ ∧
      (∀ k, slotLaw d P k ≪ tupleReference ω) ∧
      (∫⁻ x, pathHitProbability (codePathLaw d P) x ∂ν) = 0 ∧
      (∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ν (residualImage d.dust Γ.val) = 0) := by
  let : IsFiniteMeasure (tupleReference ω) := finite_tupleReference hω
  obtain ⟨P, Q, hQ, hbar, henergy, _, hres⟩ := positive_modulus_code_law d hU hB
    p c ν μ (tupleReference ω) hc hdual hlift r hr hmod
  have hd := codeLaw_component_densities d hU p c P μ (tupleReference ω) Q hQ hbar
  have he := codeReference_component_energies μ c (tupleReference ω) Q hQ
  refine ⟨P, Q ∘ costPhysical, Q ∘ costTuple, hQ.comp measurable_costPhysical,
    hQ.comp measurable_costTuple, hd.1, he.1.trans henergy, ?_, hd.2.2,
    he.2.trans henergy, ?_, ?_, hres⟩
  · exact (meanVisitCount_codePathLaw_budget d hU p hp c hc0 hct P μ
      (tupleReference ω) Q hQ hbar).trans
      (add_le_add (ENNReal.rpow_le_rpow henergy (by norm_num)) le_rfl)
  · exact codeLaw_slot_absolutelyContinuous d hU p c P μ (tupleReference ω) Q hbar
  · simp_rw [pathHitProbability_codePathLaw]
    exact codeLaw_whole_image_test d hU hB hH p c P μ ω Q hbar ν
      (ae_free_level_sections d.levels d.dust flags ν hflags hν hunique) hres
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.BarrierCodeLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_positive_barrier_duality_parameter (C : ℝ) {β : ℝ≥0∞} (hβ : 0 < β) :
    ∃r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < (β / (2 * barrierConstructionConstant C)) ^ 2 := by
  have hden : 2 * barrierConstructionConstant C ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (barrierConstructionConstant_ne_top C)
  have hpos : 0 < (β / (2 * barrierConstructionConstant C)) ^ 2 :=
    pos_iff_ne_zero.mpr (pow_ne_zero 2 (ENNReal.div_pos hβ.ne' hden).ne')
  obtain ⟨r, hr, hrb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  exact ⟨r, ENNReal.coe_pos.mp hr, hrb⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem code_law_of_no_small_compatible_barrier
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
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
    (hno : ∀R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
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
  have hmod := hrbound.trans_le (barrier_modulus_lower_bound hcoarea hLusin hsard hsch
    d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν hinf
    EStar hE hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED f hf W₁ W₂
    hW₁ hW₂ hW₁₂ hfiber harcs previous hlevels hweights hpoint flags hflags C hC hderiv
    htarget hcontours hgates a ha haB c hc ω hω β hno)
  exact positive_modulus_code_law d hU hB a c ν sphericalArea (tupleReference ω)
    hc hdual hlift r hrpos hmod
theorem prescribed_countable_law_of_no_small_barrier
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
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
    (hno : ∀R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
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
  have hmod := hrbound.trans_le (barrier_modulus_lower_bound hcoarea hLusin hsard hsch
    d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν hinf
    EStar hE hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED f hf W₁ W₂
    hW₁ hW₂ hW₁₂ hfiber harcs previous hlevels hweights hpoint flags hflags C hC hderiv
    htarget hcontours hgates a ha haB c hc ω hω β hno)
  have hH (i : ℕ) : IsClosed (d.levels i) := by
    rw [hlevels]
    exact (isCompact_circleBandGraph (fun x _ => by
      rw [abs_of_nonneg ((previous i).quotient_unit x).1]
      exact ((previous i).quotient_unit x).2)).isClosed.preimage continuous_swap
  exact prescribed_countable_law_of_positive_modulus d hU hB hH a ha c hc0 hct hc ν
    flags hflags hν hunique sphericalArea ω hωsum hdual hlift r hrpos hmod
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedHitLaws ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace C(PathTime, Y)]
  (ι : C(X, Y))
public def pathHitProbability (μ : ProbabilityMeasure C(PathTime, Y)) (x : X) : ℝ≥0∞ :=
  CircleDomainRigidity.pathHitProbability μ (ι x)
public def pathHitReal (μ : ProbabilityMeasure C(PathTime, Y)) (x : X) : ℝ :=
  (pathHitProbability ι μ x).toReal
theorem pathHitProbability_le_one (μ : ProbabilityMeasure C(PathTime, Y)) (x : X) :
    pathHitProbability ι μ x ≤ 1 :=
  CircleDomainRigidity.pathHitProbability_le_one μ (ι x)
theorem pathHitReal_nonneg (μ : ProbabilityMeasure C(PathTime, Y)) (x : X) :
    0 ≤ pathHitReal ι μ x := ENNReal.toReal_nonneg
theorem pathHitReal_le_one (μ : ProbabilityMeasure C(PathTime, Y)) (x : X) :
    pathHitReal ι μ x ≤ 1 :=
  CircleDomainRigidity.pathHitReal_le_one μ (ι x)
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [BorelSpace C(PathTime, Y)]
theorem measurable_pathHitProbability_point (μ : ProbabilityMeasure C(PathTime, Y)) :
    Measurable (pathHitProbability ι μ) :=
  (CircleDomainRigidity.measurable_pathHitProbability_point μ).comp ι.continuous.measurable
omit [MeasurableSpace X] [BorelSpace X] in
theorem pathHitReal_upperSemicontinuous :
    UpperSemicontinuous (fun p : ProbabilityMeasure C(PathTime, Y) × X =>
      pathHitReal ι p.1 p.2) :=
  CircleDomainRigidity.pathHitReal_upperSemicontinuous.comp
    (continuous_fst.prodMk (ι.continuous.comp continuous_snd))
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] in
theorem integrable_pathHitReal {Z : Type*} [MeasurableSpace Z]
    (P : ProbabilityMeasure Z) {law : Z → ProbabilityMeasure C(PathTime, Y)}
    (hlaw : Measurable law) (x : X) :
    Integrable (fun z => pathHitReal ι (law z) x) (P : Measure Z) :=
  CircleDomainRigidity.integrable_pathHitReal P hlaw (ι x)
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] in
theorem pathHitReal_mixture {Z : Type*} [MeasurableSpace Z]
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure C(PathTime, Y))
    (hlaw : Measurable law) (x : X) :
    pathHitReal ι (probabilityMixture P law hlaw) x =
      ∫ z, pathHitReal ι (law z) x ∂(P : Measure Z) :=
  CircleDomainRigidity.pathHitReal_mixture P law hlaw (ι x)
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MarkedConfigurations ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace C(PathTime, Y)] (ι : C(X, Y))
public def weightedConfigurationHits (law : Z → ProbabilityMeasure C(PathTime, Y))
    {n : ℕ} {r : ℝ} (z : Z) (p : HitConfiguration X n r) : ℝ :=
  ∑ i, (p.val.2 i : ℝ) * pathHitReal ι (law z) (p.val.1 i)
theorem weightedConfigurationHits_nonneg (law : Z → ProbabilityMeasure C(PathTime, Y))
    {n : ℕ} {r : ℝ} (z : Z) (p : HitConfiguration X n r) :
    0 ≤ weightedConfigurationHits ι law z p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.val.2 i).property.1 (pathHitReal_nonneg ι _ _)
theorem weightedConfigurationHits_le_card (law : Z → ProbabilityMeasure C(PathTime, Y))
    {n : ℕ} {r : ℝ} (z : Z) (p : HitConfiguration X n r) :
    weightedConfigurationHits ι law z p ≤ n := by
  calc
    ∑ i, (p.val.2 i : ℝ) * pathHitReal ι (law z) (p.val.1 i) ≤ ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul (p.val.2 i).property.2 (pathHitReal_le_one ι _ _)
        (pathHitReal_nonneg ι _ _) (by norm_num)).trans_eq (one_mul 1)
    _ = n := by simp
variable [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace C(PathTime, Y)] [TopologicalSpace Z]
theorem weightedConfigurationHits_upperSemicontinuous
    {law : Z → ProbabilityMeasure C(PathTime, Y)} (hlaw : Continuous law) (n : ℕ) (r : ℝ) :
    UpperSemicontinuous (fun q : Z × HitConfiguration X n r =>
      weightedConfigurationHits ι law q.1 q.2) := by
  apply upperSemicontinuous_sum
  intro i _
  have hw : Continuous (fun q : Z × HitConfiguration X n r => (q.2.val.2 i : ℝ)) :=
    by fun_prop
  have hh : UpperSemicontinuous (fun q : Z × HitConfiguration X n r =>
      pathHitReal ι (law q.1) (q.2.val.1 i)) :=
    (pathHitReal_upperSemicontinuous ι).comp
      ((hlaw.comp continuous_fst).prodMk (by fun_prop))
  exact upperSemicontinuous_nonnegative_mul hw.upperSemicontinuous hh
    (fun q => (q.2.val.2 i).property.1) (fun _ => pathHitReal_nonneg ι _ _)
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MarkedConfigurationNorm ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace C(PathTime, Y)]
  (ι : C(X, Y)) (μ : ProbabilityMeasure C(PathTime, Y)) {B : ℝ}
public def HasHitNormBound (B : ℝ) : Prop :=
  ∀ F : Finset X, ∑ x ∈ F, pathHitReal ι μ x ^ 2 ≤ B ^ 2
theorem HasHitNormBound.summable_sq (h : HasHitNormBound ι μ B) :
    Summable (fun x => pathHitReal ι μ x ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) h
theorem HasHitNormBound.countable_positive_support (h : HasHitNormBound ι μ B) :
    {x | 0 < pathHitProbability ι μ x}.Countable := by
  apply h.summable_sq.countable_support.mono
  intro x hx
  change pathHitReal ι μ x ^ 2 ≠ 0
  apply pow_ne_zero
  exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt hx)
    (ne_of_lt (lt_of_le_of_lt (pathHitProbability_le_one ι μ x) (by simp))))
public def HasConfigurationBounds (B : ℝ) : Prop :=
  ∀ n m : ℕ, ∀ p : HitConfiguration X n (1 / ((m : ℝ) + 1)),
    weightedConfigurationHits ι (fun _ : Unit => μ) () p ≤ B
theorem configuration_bound_of_injective
    (h : HasConfigurationBounds ι μ B) {n : ℕ} (x : Fin n → X) (hx : Injective x)
    (w : Fin n → Icc (0 : ℝ) 1) (hw : (∑ i, (w i : ℝ) ^ 2) ≤ 1) :
    ∑ i, (w i : ℝ) * pathHitReal ι μ (x i) ≤ B := by
  obtain ⟨m, hm⟩ := exists_reciprocal_separation x hx
  exact h n m ⟨(x, w), hw, hm⟩
theorem configuration_square_sum_le
    (h : HasConfigurationBounds ι μ B) (hB : 0 ≤ B)
    {n : ℕ} (x : Fin n → X) (hx : Injective x) :
    ∑ i, pathHitReal ι μ (x i) ^ 2 ≤ B ^ 2 := by
  let v : Fin n → ℝ := fun i => pathHitReal ι μ (x i)
  let s : ℝ := Real.sqrt (∑ i, v i ^ 2)
  have hv (i) : 0 ≤ v i := pathHitReal_nonneg ι _ _
  have hsum : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : s ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt hsum
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  by_cases hsz : s = 0
  · have hz : (∑ i, v i ^ 2) = 0 := by nlinarith
    change (∑ i, v i ^ 2) ≤ B ^ 2
    rw [hz]
    positivity
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  have hvi (i) : v i ≤ s := by
    have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  let w : Fin n → Icc (0 : ℝ) 1 := fun i =>
    ⟨v i / s, div_nonneg (hv i) hs0, (div_le_one hsp).mpr (hvi i)⟩
  have hw : (∑ i, (w i : ℝ) ^ 2) ≤ 1 := by
    change (∑ i, (v i / s) ^ 2) ≤ 1
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← hs, div_self (pow_ne_zero 2 hsz)]
  have hb := configuration_bound_of_injective ι μ h x hx w hw
  have heq : (∑ i, (w i : ℝ) * pathHitReal ι μ (x i)) = s := by
    change (∑ i, (v i / s) * v i) = s
    calc
      _ = (∑ i, v i ^ 2) / s := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = s := by rw [← hs]; field_simp
  rw [heq] at hb
  change (∑ i, v i ^ 2) ≤ B ^ 2
  nlinarith
theorem hasHitNormBound_of_configuration_bounds
    (h : HasConfigurationBounds ι μ B) (hB : 0 ≤ B) : HasHitNormBound ι μ B := by
  classical
  change ∀ F : Finset X, ∑ x ∈ F, pathHitReal ι μ x ^ 2 ≤ B ^ 2
  intro F
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  have he : Injective (fun i : Fin (Fintype.card F) => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hb := configuration_square_sum_le ι μ h hB (fun i => (e i).val) he
  rw [e.sum_comp (fun a : F => pathHitReal ι μ a.val ^ 2)] at hb
  rw [Finset.sum_coe_sort F (fun x : X => pathHitReal ι μ x ^ 2)] at hb
  exact hb
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ContinuousLawMeasurable ===
section
open Set MeasureTheory TopologicalSpace
noncomputable section
namespace CircleDomainRigidity
theorem measurable_of_continuous_probability
    {Z Ω : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
    {law : Z → ProbabilityMeasure Ω} (hlaw : Continuous law) : Measurable law := by
  have hm : Measurable (fun z => (law z : Measure Ω)) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      BorelSpace.measurable_eq isPiSystem_isOpen
    intro U hU
    have h : LowerSemicontinuous (fun z => (law z : Measure Ω) U) := by
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro z
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlaw.continuousAt hU
    exact h.measurable
  exact hm.subtype_mk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FiniteChoiceLaw ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def finiteChoiceLaw (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : (∑ i, w i) = 1) : ProbabilityMeasure ℕ :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac i.val, by
    constructor
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hw1, ENNReal.ofReal_one]⟩
theorem integrable_finiteChoiceLaw (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : (∑ i, w i) = 1) (f : ℕ → ℝ) :
    Integrable f (finiteChoiceLaw k w hw hw1 : Measure ℕ) := by
  change Integrable f (∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac i.val)
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
theorem integral_finiteChoiceLaw (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : (∑ i, w i) = 1) (f : ℕ → ℝ) :
    ∫ a, f a ∂(finiteChoiceLaw k w hw hw1 : Measure ℕ) = ∑ i, w i * f i.val := by
  change ∫ a, f a ∂(∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac i.val) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _),
      smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FusionTrajectory ===
section
open Set MeasureTheory ProbabilityTheory Function Preorder
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
namespace FusionTrajectory
public abbrev History (n : ℕ) := ↥(Finset.Iic n) → ℕ
public def history (n : ℕ) (h : History n) : List ℕ :=
  PiNat.res (fun i => h ⟨min (i + 1) n, Finset.mem_Iic.mpr (Nat.min_le_right (i + 1) n)⟩) n
public def branch (x : ℕ → ℕ) (i : ℕ) : ℕ := x (i + 1)
theorem history_restrict (n : ℕ) (x : ℕ → ℕ) :
    history n (frestrictLe n x) = PiNat.res (branch x) n := by
  apply PiNat.res_eq_res.mpr
  intro i hi
  simp only [frestrictLe_apply, branch]
  congr 1
  exact Nat.min_eq_left (by omega)
variable (step : List ℕ → ProbabilityMeasure ℕ)
public def transition (n : ℕ) : Kernel (History n) ℕ where
  toFun h := (step (history n h) : Measure ℕ)
  measurable' := measurable_of_countable _
public instance (n : ℕ) : IsMarkovKernel (transition step n) :=
  ⟨fun h => (step (history n h)).prop⟩
public def measure : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (Measure.dirac 0) (transition step)
public instance : IsProbabilityMeasure (measure step) := by
  unfold measure
  infer_instance
theorem measurable_branch : Measurable branch := by
  unfold branch
  fun_prop
theorem integral_next (n : ℕ) (g : List ℕ → ℕ → ℝ)
    (M : ℝ) (hM : ∀ l a, |g l a| ≤ M) :
    ∫ x, g (PiNat.res (branch x) n) (x (n + 1)) ∂measure step =
      ∫ h : History n, ∫ a, g (history n h) a ∂(step (history n h) : Measure ℕ)
        ∂(measure step).map (frestrictLe n) := by
  let f : History n × ℕ → ℝ := fun q => g (history n q.1) q.2
  have hfm : Measurable f := measurable_of_countable _
  have hf : Integrable f (((measure step).map (frestrictLe n)) ⊗ₘ transition step n) :=
    Integrable.of_bound hfm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hM _ _)
  have heq := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => ℕ) (μ₀ := Measure.dirac (0 : ℕ)) (κ := transition step) (a := n)
  change _ = ∫ h : History n, ∫ a, f (h, a) ∂transition step n h
    ∂(measure step).map (frestrictLe n)
  rw [← Measure.integral_compProd hf]
  change _ = ∫ q, f q ∂(((measure step).map (frestrictLe n)) ⊗ₘ transition step n)
  rw [show ((measure step).map (frestrictLe n)) ⊗ₘ transition step n =
    (measure step).map (fun x => (frestrictLe n x, x (n + 1))) from heq]
  rw [integral_map (by fun_prop) hfm.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp only [f, history_restrict]
end FusionTrajectory
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ClosedFusionScheme ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public structure ClosedFusionScheme (Z : Type*) [MetricSpace Z] where
  carrier : List ℕ → Set Z
  closed : ∀ l, IsClosed (carrier l)
  nonempty : ∀ l, (carrier l).Nonempty
  child_subset : ∀ l a, carrier (a :: l) ⊆ carrier l
  child_dist : ∀ l a, ∀ x ∈ carrier (a :: l), ∀ y ∈ carrier (a :: l),
    dist x y ≤ 1 / ((l.length : ℝ) + 1)
namespace ClosedFusionScheme
variable {Z : Type*} [MetricSpace Z] (S : ClosedFusionScheme Z)
theorem vanishingDiam : CantorScheme.VanishingDiam S.carrier := by
  intro x
  have hb (n : ℕ) : Metric.ediam (S.carrier (PiNat.res x (n + 1))) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [PiNat.res_succ]
    apply Metric.ediam_le_of_forall_dist_le
    intro z hz w hw
    simpa only [PiNat.res_length] using S.child_dist (PiNat.res x n) (x n) z hz w hw
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs : Tendsto (fun n : ℕ => Metric.ediam (S.carrier (PiNat.res x (n + 1))))
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => bot_le) hb
  exact (tendsto_add_atTop_iff_nat 1).mp hs
variable [CompleteSpace Z]
theorem total : (CantorScheme.inducedMap S.carrier).1 = univ :=
  CantorScheme.ClosureAntitone.map_of_vanishingDiam S.vanishingDiam
    (CantorScheme.Antitone.closureAntitone S.child_subset S.closed) S.nonempty
public def limit (x : ℕ → ℕ) : Z :=
  (CantorScheme.inducedMap S.carrier).2 ⟨x, S.total.symm ▸ mem_univ x⟩
theorem limit_mem (x : ℕ → ℕ) (n : ℕ) : S.limit x ∈ S.carrier (PiNat.res x n) :=
  CantorScheme.map_mem _ n
theorem continuous_limit : Continuous S.limit :=
  S.vanishingDiam.map_continuous.comp (continuous_id.subtype_mk _)
end ClosedFusionScheme
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FusionSmallSets ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_finite_atomless_dominating {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    [∀ n, NullSingletonClass (μ n)] :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ NullSingletonClass ν ∧ ∀ n, μ n ≪ ν := by
  obtain ⟨ν, hν, hsumν, hνsum⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (Measure.sum μ)
  refine ⟨ν, hν, ⟨fun x => hνsum ?_⟩, fun n =>
    (Measure.absolutelyContinuous_sum_right n (Measure.AbsolutelyContinuous.refl _)).trans hsumν⟩
  simp [Measure.sum_apply_of_countable]
variable {X Z : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def PassesHitTests (C : ℝ) (μ : ProbabilityMeasure C(PathTime, X))
    (D : Set X) (ν : Measure X) : Prop :=
  (∀ F : Finset X, (↑F : Set X) ⊆ D → ∑ x ∈ F, pathHitReal μ x ^ 2 ≤ C ^ 2) ∧
    ∫⁻ x, pathHitProbability μ x ∂ν = 0
theorem PassesHitTests.mono {C : ℝ} {μ : ProbabilityMeasure C(PathTime, X)}
    {D E : Set X} {ν ρ : Measure X} (h : PassesHitTests C μ D ν)
    (hED : E ⊆ D) (hρν : ρ ≪ ν) : PassesHitTests C μ E ρ := by
  refine ⟨fun F hF => h.1 F (hF.trans hED), ?_⟩
  apply (lintegral_eq_zero_iff (measurable_pathHitProbability_point μ)).mpr
  exact hρν.ae_le ((lintegral_eq_zero_iff (measurable_pathHitProbability_point μ)).mp h.2)
public def HitTestSmall (law : Z → ProbabilityMeasure C(PathTime, X)) (C : ℝ) (A : Set Z) : Prop :=
  ∃ D : Set X, D.Countable ∧ ∃ ν : Measure X, IsFiniteMeasure ν ∧
    NullSingletonClass ν ∧ ∀ z ∈ A, ¬PassesHitTests C (law z) D ν
omit [SecondCountableTopology X] [BorelSpace X] [BorelSpace C(PathTime, X)] in
theorem HitTestSmall.mono {law : Z → ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    {A B : Set Z} (hB : HitTestSmall law C B) (hAB : A ⊆ B) : HitTestSmall law C A := by
  obtain ⟨D, hD, ν, hν, hnull, hfail⟩ := hB
  exact ⟨D, hD, ν, hν, hnull, fun z hz => hfail z (hAB hz)⟩
omit [SecondCountableTopology X] [BorelSpace X] [BorelSpace C(PathTime, X)] in
theorem hitTestSmall_empty (law : Z → ProbabilityMeasure C(PathTime, X)) (C : ℝ) :
    HitTestSmall law C ∅ :=
  ⟨∅, countable_empty, 0, inferInstance, ⟨by simp⟩, by simp⟩
theorem hitTestSmall_iUnion {law : Z → ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    {A : ℕ → Set Z} (hA : ∀ n, HitTestSmall law C (A n)) :
    HitTestSmall law C (⋃ n, A n) := by
  classical
  choose D hD ν hν hnull hfail using hA
  let (n : ℕ) : IsFiniteMeasure (ν n) := hν n
  let (n : ℕ) : NullSingletonClass (ν n) := hnull n
  obtain ⟨ρ, hρ, hnullρ, hdom⟩ := exists_finite_atomless_dominating ν
  refine ⟨⋃ n, D n, countable_iUnion hD, ρ, hρ, hnullρ, ?_⟩
  intro z hz hpass
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  exact hfail n z hn (hpass.mono (subset_iUnion D n) (hdom n))
theorem HitTestSmall.union {law : Z → ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    {A B : Set Z} (hA : HitTestSmall law C A) (hB : HitTestSmall law C B) :
    HitTestSmall law C (A ∪ B) := by
  classical
  have h := hitTestSmall_iUnion (A := fun n : ℕ => if n = 0 then A else B)
    (fun n => by split <;> assumption)
  apply h.mono
  intro z hz
  rcases hz with hz | hz
  · exact mem_iUnion.mpr ⟨0, by simpa using hz⟩
  · exact mem_iUnion.mpr ⟨1, by simpa using hz⟩
omit [SecondCountableTopology X] [BorelSpace X] [BorelSpace C(PathTime, X)] in
theorem not_hitTestSmall_univ {law : Z → ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    (htest : ∀ D : Set X, D.Countable → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ∃ z, PassesHitTests C (law z) D ν) :
    ¬HitTestSmall law C univ := by
  rintro ⟨D, hD, ν, hν, hnull, hfail⟩
  obtain ⟨z, hz⟩ := htest D hD ν hν hnull
  exact hfail z (mem_univ z) hz
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedFusionSmallSets ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y Z : Type*} [MetricSpace X]
  [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  (ι : C(X, Y))
public def PassesHitTests (C : ℝ) (μ : ProbabilityMeasure C(PathTime, Y))
    (D : Set X) (ν : Measure X) : Prop :=
  (∀ F : Finset X, (↑F : Set X) ⊆ D → ∑ x ∈ F, pathHitReal ι μ x ^ 2 ≤ C ^ 2) ∧
    ∫⁻ x, pathHitProbability ι μ x ∂ν = 0
theorem PassesHitTests.mono {C : ℝ} {μ : ProbabilityMeasure C(PathTime, Y)}
    {D E : Set X} {ν ρ : Measure X} (h : PassesHitTests ι C μ D ν)
    (hED : E ⊆ D) (hρν : ρ ≪ ν) : PassesHitTests ι C μ E ρ := by
  refine ⟨fun F hF => h.1 F (hF.trans hED), ?_⟩
  apply (lintegral_eq_zero_iff (measurable_pathHitProbability_point ι μ)).mpr
  exact hρν.ae_le ((lintegral_eq_zero_iff (measurable_pathHitProbability_point ι μ)).mp h.2)
public def HitTestSmall (law : Z → ProbabilityMeasure C(PathTime, Y)) (C : ℝ) (A : Set Z) : Prop :=
  ∃ D : Set X, D.Countable ∧ ∃ ν : Measure X, IsFiniteMeasure ν ∧
    NullSingletonClass ν ∧ ∀ z ∈ A, ¬PassesHitTests ι C (law z) D ν
omit [BorelSpace X] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [BorelSpace C(PathTime, Y)] in
theorem HitTestSmall.mono {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
    {A B : Set Z} (hB : HitTestSmall ι law C B) (hAB : A ⊆ B) : HitTestSmall ι law C A := by
  obtain ⟨D, hD, ν, hν, hnull, hfail⟩ := hB
  exact ⟨D, hD, ν, hν, hnull, fun z hz => hfail z (hAB hz)⟩
omit [BorelSpace X] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [BorelSpace C(PathTime, Y)] in
theorem hitTestSmall_empty (law : Z → ProbabilityMeasure C(PathTime, Y)) (C : ℝ) :
    HitTestSmall ι law C ∅ :=
  ⟨∅, countable_empty, 0, inferInstance, ⟨by simp⟩, by simp⟩
theorem hitTestSmall_iUnion {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
    {A : ℕ → Set Z} (hA : ∀ n, HitTestSmall ι law C (A n)) :
    HitTestSmall ι law C (⋃ n, A n) := by
  classical
  choose D hD ν hν hnull hfail using hA
  let (n : ℕ) : IsFiniteMeasure (ν n) := hν n
  let (n : ℕ) : NullSingletonClass (ν n) := hnull n
  obtain ⟨ρ, hρ, hnullρ, hdom⟩ := exists_finite_atomless_dominating ν
  refine ⟨⋃ n, D n, countable_iUnion hD, ρ, hρ, hnullρ, ?_⟩
  intro z hz hpass
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  exact hfail n z hn (PassesHitTests.mono ι hpass (subset_iUnion D n) (hdom n))
theorem HitTestSmall.union {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
    {A B : Set Z} (hA : HitTestSmall ι law C A) (hB : HitTestSmall ι law C B) :
    HitTestSmall ι law C (A ∪ B) := by
  classical
  have h := hitTestSmall_iUnion ι (A := fun n : ℕ => if n = 0 then A else B)
    (fun n => by split <;> assumption)
  apply HitTestSmall.mono ι h
  intro z hz
  rcases hz with hz | hz
  · exact mem_iUnion.mpr ⟨0, by simpa using hz⟩
  · exact mem_iUnion.mpr ⟨1, by simpa using hz⟩
omit [BorelSpace X] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [BorelSpace C(PathTime, Y)] in
theorem not_hitTestSmall_univ {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
    (htest : ∀ D : Set X, D.Countable → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ∃ z, PassesHitTests ι C (law z) D ν) :
    ¬HitTestSmall ι law C univ := by
  rintro ⟨D, hD, ν, hν, hnull, hfail⟩
  obtain ⟨z, hz⟩ := htest D hD ν hν hnull
  exact hfail z (mem_univ z) hz
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedFusionKernel ===
section
open Set MeasureTheory
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] (ι : C(X, Y))
  [TopologicalSpace Z] [SecondCountableTopology Z]
omit [SecondCountableTopology X] in
theorem exists_closed_hit_test_kernel
    (law : Z → ProbabilityMeasure C(PathTime, Y)) (C : ℝ)
    {A : Set Z} (hA : IsClosed A) (hAn : ¬HitTestSmall ι law C A) :
    ∃ K : Set Z, K ⊆ A ∧ IsClosed K ∧ ¬HitTestSmall ι law C K ∧
      K.Nonempty ∧ ∀ z ∈ K, ∀ V : Set Z, IsOpen V → z ∈ V →
        ¬HitTestSmall ι law C (K ∩ V) := by
  classical
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis Z
  let V : ℕ → Set Z := fun n => if HitTestSmall ι law C (A ∩ B n) then B n else ∅
  let U : Set Z := ⋃ n, V n
  let K : Set Z := A \ U
  have hVo (n : ℕ) : IsOpen (V n) := by
    dsimp only [V]
    split
    · exact hB.isOpen (mem_range_self n)
    · exact isOpen_empty
  have hUo : IsOpen U := isOpen_iUnion hVo
  have hdel : HitTestSmall ι law C (A ∩ U) := by
    rw [show A ∩ U = ⋃ n, A ∩ V n from inter_iUnion A V]
    apply hitTestSmall_iUnion ι
    intro n
    dsimp only [V]
    split
    · assumption
    · simpa using hitTestSmall_empty ι law C
  have hKsub : K ⊆ A := sdiff_subset
  have hKn : ¬HitTestSmall ι law C K := by
    intro hK
    apply hAn
    apply HitTestSmall.mono ι (HitTestSmall.union ι hK hdel)
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inr ⟨hz, hzU⟩
    · exact Or.inl ⟨hz, hzU⟩
  have hKne : K.Nonempty := by
    by_contra h
    exact hKn ((not_nonempty_iff_eq_empty.mp h).symm ▸ hitTestSmall_empty ι law C)
  refine ⟨K, hKsub, hA.sdiff hUo, hKn, hKne, ?_⟩
  intro z hz W hWo hzW hsmall
  have hAW : HitTestSmall ι law C (A ∩ W) := by
    apply HitTestSmall.mono ι (HitTestSmall.union ι hsmall hdel)
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inr ⟨hy.1, hyU⟩
    · exact Or.inl ⟨⟨hy.1, hyU⟩, hy.2⟩
  obtain ⟨B', hB', hzB', hB'W⟩ := hB.exists_subset_of_mem_open hzW hWo
  obtain ⟨n, rfl⟩ := hB'
  have hn : HitTestSmall ι law C (A ∩ B n) :=
    HitTestSmall.mono ι hAW (inter_subset_inter_right _ hB'W)
  apply hz.2
  exact mem_iUnion.mpr ⟨n, by simpa only [V, if_pos hn] using hzB'⟩
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ConfigurationMeasures ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {r : ℝ}
public def configurationMeasure (p : HitConfiguration X n r) : Measure X :=
  ∑ i, ENNReal.ofReal (p.val.2 i : ℝ) • Measure.dirac (p.val.1 i)
theorem measurable_configurationMeasure :
    Measurable (configurationMeasure (X := X) (n := n) (r := r)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [configurationMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · exact (by fun_prop : Continuous (fun p : HitConfiguration X n r => (p.val.2 i : ℝ))).measurable.ennreal_ofReal
  · exact (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp (by fun_prop : Continuous (fun p : HitConfiguration X n r => p.val.1 i)).measurable)
omit [SecondCountableTopology X] [BorelSpace X] in
theorem lintegral_configurationMeasure (p : HitConfiguration X n r)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂configurationMeasure p =
      ∑ i, ENNReal.ofReal (p.val.2 i : ℝ) * f (p.val.1 i) := by
  rw [configurationMeasure, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]
omit [SecondCountableTopology X] [BorelSpace X] in
theorem configurationMeasure_mass_le (p : HitConfiguration X n r) :
    configurationMeasure p univ ≤ n := by
  have h := lintegral_configurationMeasure p measurable_const
    (f := fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_one, mul_one] at h
  rw [h]
  calc
    ∑ i : Fin n, ENNReal.ofReal (p.val.2 i : ℝ) ≤ ∑ _i : Fin n, (1 : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (p.val.2 i).property.2
    _ = n := by simp
public def meanConfigurationMeasure (P : ProbabilityMeasure (HitConfiguration X n r)) : Measure X :=
  (P : Measure (HitConfiguration X n r)).bind configurationMeasure
theorem lintegral_meanConfigurationMeasure (P : ProbabilityMeasure (HitConfiguration X n r))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂meanConfigurationMeasure P =
      ∫⁻ p : HitConfiguration X n r, ∑ i, ENNReal.ofReal (p.val.2 i : ℝ) * f (p.val.1 i)
        ∂(P : Measure (HitConfiguration X n r)) := by
  rw [meanConfigurationMeasure, Measure.lintegral_bind
    measurable_configurationMeasure.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun p => lintegral_configurationMeasure p hf
public instance (P : ProbabilityMeasure (HitConfiguration X n r)) :
    IsFiniteMeasure (meanConfigurationMeasure P) := by
  constructor
  rw [meanConfigurationMeasure, Measure.bind_apply MeasurableSet.univ
    (measurable_configurationMeasure (X := X) (n := n) (r := r)).aemeasurable]
  apply lt_of_le_of_lt (lintegral_mono fun p => configurationMeasure_mass_le p)
  simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AtomicHitTests ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def positiveAtoms (ν : Measure X) : Set X := {x | 0 < ν {x}}
omit [SecondCountableTopology X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem countable_positiveAtoms (ν : Measure X) [SFinite ν] : (positiveAtoms ν).Countable := by
  simpa [positiveAtoms] using
    (Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id)
omit [SecondCountableTopology X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem nullSingleton_restrict_compl_positiveAtoms (ν : Measure X) :
    NullSingletonClass (ν.restrict (positiveAtoms ν)ᶜ) := by
  constructor
  intro x
  by_cases hx : x ∈ positiveAtoms ν
  · rw [Measure.restrict_apply (measurableSet_singleton x)]
    simp [hx]
  · have hzero : ν {x} = 0 := le_antisymm (not_lt.mp hx) bot_le
    exact le_antisymm ((Measure.restrict_le_self {x}).trans hzero.le) bot_le
public def HasAtomicSquareBound (ν : Measure X) : Prop :=
  ∀ F : Finset X, ∑ x ∈ F, (ν {x}).toReal ^ 2 ≤ 1
omit [BorelSpace C(PathTime, X)] in
theorem PassesHitTests.lintegral_le_of_atomic_square_bound
    {ν : Measure X} [IsFiniteMeasure ν] {μ : ProbabilityMeasure C(PathTime, X)}
    {C : ℝ} (hC : 0 ≤ C) (hν : HasAtomicSquareBound ν)
    (htest : PassesHitTests C μ (positiveAtoms ν) (ν.restrict (positiveAtoms ν)ᶜ)) :
    ∫⁻ x, pathHitProbability μ x ∂ν ≤ ENNReal.ofReal C := by
  classical
  let D := positiveAtoms ν
  have hD : D.Countable := countable_positiveAtoms ν
  rw [← lintegral_add_compl _ hD.measurableSet, htest.2, add_zero,
    lintegral_countable _ hD, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have hF : (↑(F.image (fun x : D => (x : X))) : Set X) ⊆ D := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have heq (a : X → ℝ) :
      ∑ x ∈ F.image (fun x : D => (x : X)), a x = ∑ x ∈ F, a x.val :=
    Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)
  have hp : (∑ x ∈ F, pathHitReal μ x.val ^ 2) ≤ C ^ 2 := by
    simpa only [heq] using htest.1 _ hF
  have ha : (∑ x ∈ F, (ν {x.val}).toReal ^ 2) ≤ 1 := by
    simpa only [heq] using hν (F.image (fun x : D => (x : X)))
  have hpr : Real.sqrt (∑ x ∈ F, pathHitReal μ x.val ^ 2) ≤ C :=
    Real.sqrt_le_iff.mpr ⟨hC, hp⟩
  have har : Real.sqrt (∑ x ∈ F, (ν {x.val}).toReal ^ 2) ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using ha⟩
  have hsum : (∑ x ∈ F, pathHitReal μ x.val * (ν {x.val}).toReal) ≤ C := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt F
      (fun x : D => pathHitReal μ x.val) (fun x : D => (ν {x.val}).toReal)
    exact hcs.trans ((mul_le_mul hpr har (Real.sqrt_nonneg _) hC).trans_eq (mul_one C))
  calc
    ∑ x ∈ F, pathHitProbability μ x.val * ν {x.val} =
        ENNReal.ofReal (∑ x ∈ F, pathHitReal μ x.val * (ν {x.val}).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg (pathHitReal_nonneg _ _) ENNReal.toReal_nonneg)]
      apply Finset.sum_congr rfl
      intro x _
      rw [ENNReal.ofReal_mul (pathHitReal_nonneg _ _)]
      rw [pathHitReal, ENNReal.ofReal_toReal (ne_of_lt
        (lt_of_le_of_lt (pathHitProbability_le_one _ _) (by simp))),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hsum
theorem exists_test_law_for_atomic_measure
    {Z : Type*} (law : Z → ProbabilityMeasure C(PathTime, X))
    {A : Set Z} {C : ℝ} (hC : 0 ≤ C) (hA : ¬HitTestSmall law C A)
    (ν : Measure X) [IsFiniteMeasure ν] (hν : HasAtomicSquareBound ν) :
    ∃ z ∈ A, ∫ x, pathHitReal (law z) x ∂ν ≤ C := by
  classical
  have hnull := nullSingleton_restrict_compl_positiveAtoms ν
  obtain ⟨z, hz, htest⟩ : ∃ z ∈ A,
      PassesHitTests C (law z) (positiveAtoms ν) (ν.restrict (positiveAtoms ν)ᶜ) := by
    by_contra h
    apply hA
    refine ⟨positiveAtoms ν, countable_positiveAtoms ν,
      ν.restrict (positiveAtoms ν)ᶜ, inferInstance, hnull, ?_⟩
    intro z hz hpass
    exact h ⟨z, hz, hpass⟩
  have hi := htest.lintegral_le_of_atomic_square_bound hC hν
  have he := integral_toReal (μ := ν) (measurable_pathHitProbability_point (law z)).aemeasurable
    (Eventually.of_forall fun x => lt_of_le_of_lt
      (pathHitProbability_le_one (law z) x) (by simp))
  refine ⟨z, hz, ?_⟩
  change (∫ x, (pathHitProbability (law z) x).toReal ∂ν) ≤ C
  rw [he]
  simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ConfigurationAtomicNorm ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
private theorem sum_sq_fibers_le {I X : Type*} [Fintype I] [DecidableEq X]
    (p : I → X) (hp : Injective p) (w : I → ℝ) (F : Finset X) :
    ∑ x ∈ F, (∑ i, if p i = x then w i else 0) ^ 2 ≤ ∑ i, w i ^ 2 := by
  classical
  have he (x : X) : (∑ i, if p i = x then w i else 0) ^ 2 =
      ∑ i, if p i = x then w i ^ 2 else 0 := by
    by_cases hx : ∃ i, p i = x
    · obtain ⟨i, hi⟩ := hx
      have heq (j : I) : p j = x ↔ j = i := by
        constructor
        · intro h; exact hp (h.trans hi.symm)
        · rintro rfl; exact hi
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hn (i : I) : p i ≠ x := fun hi => hx ⟨i, hi⟩
      simp [hn]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact sq_nonneg _
private theorem sum_sq_integrals_le_one {I T : Type*} [Fintype I] [MeasurableSpace T]
    (P : ProbabilityMeasure T) (h : I → T → ℝ)
    (hi : ∀ i, Integrable (h i) (P : Measure T))
    (hbound : ∀ t, ∑ i, h i t ^ 2 ≤ 1) :
    ∑ i, (∫ t, h i t ∂(P : Measure T)) ^ 2 ≤ 1 := by
  let v : I → ℝ := fun i => ∫ t, h i t ∂(P : Measure T)
  let S := ∑ i, v i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (t : T) : ∑ i, v i * h i t ≤ Real.sqrt S := by
    have hh : Real.sqrt (∑ i, h i t ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hbound t⟩
    exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (fun i => h i t)).trans
      (by simpa only [S, mul_one] using mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg S))
  have hsi : Integrable (fun t => ∑ i, v i * h i t) (P : Measure T) :=
    integrable_finsetSum _ fun i _ => (hi i).const_mul (v i)
  have he : ∫ t, ∑ i, v i * h i t ∂(P : Measure T) = S := by
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (v i))]
    simp only [integral_const_mul, S, v, sq]
  have hle : S ≤ Real.sqrt S := by
    calc
      S = ∫ t, ∑ i, v i * h i t ∂(P : Measure T) := he.symm
      _ ≤ Real.sqrt S := by
        simpa only [integral_const, probReal_univ, one_smul] using
          integral_mono_ae hsi (integrable_const (Real.sqrt S)) (Eventually.of_forall hb)
  have hsq := Real.sq_sqrt hS0
  change S ≤ 1
  nlinarith [Real.sqrt_nonneg S]
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {r : ℝ}
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem HitConfiguration.points_injective (hr : 0 < r) (p : HitConfiguration X n r) :
    Injective p.val.1 := by
  intro i j hij
  by_contra hne
  have h := p.property.2 i j hne
  rw [hij, dist_self] at h
  exact (not_le.mpr hr) h
theorem configurationMeasure_atom_real [DecidableEq X] (p : HitConfiguration X n r) (x : X) :
    (configurationMeasure p {x}).toReal =
      ∑ i, if p.val.1 i = x then (p.val.2 i : ℝ) else 0 := by
  classical
  simp only [configurationMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
    mem_singleton_iff, Pi.one_apply]
  rw [ENNReal.toReal_sum (fun i _ => by split_ifs <;> simp)]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [ENNReal.toReal_ofReal (p.val.2 i).property.1]
theorem configurationMeasure_hasAtomicSquareBound (hr : 0 < r)
    (p : HitConfiguration X n r) : HasAtomicSquareBound (configurationMeasure p) := by
  classical
  intro F
  simp_rw [configurationMeasure_atom_real]
  exact (sum_sq_fibers_le p.val.1 (HitConfiguration.points_injective hr p) (fun i => (p.val.2 i : ℝ)) F).trans
    p.property.1
public instance (p : HitConfiguration X n r) : IsFiniteMeasure (configurationMeasure p) :=
  ⟨lt_of_le_of_lt (configurationMeasure_mass_le p) (by simp)⟩
theorem meanConfigurationMeasure_atom_real
    (P : ProbabilityMeasure (HitConfiguration X n r)) (x : X) :
    (meanConfigurationMeasure P {x}).toReal =
      ∫ p, (configurationMeasure p {x}).toReal ∂(P : Measure (HitConfiguration X n r)) := by
  rw [meanConfigurationMeasure, Measure.bind_apply (measurableSet_singleton x)
    measurable_configurationMeasure.aemeasurable]
  exact (integral_toReal
    ((Measure.measurable_coe (measurableSet_singleton x)).comp
      measurable_configurationMeasure).aemeasurable
    (Eventually.of_forall fun p => measure_lt_top (configurationMeasure p) {x})).symm
theorem integrable_configuration_atom
    (P : ProbabilityMeasure (HitConfiguration X n r)) (x : X) :
    Integrable (fun p => (configurationMeasure p {x}).toReal)
      (P : Measure (HitConfiguration X n r)) := by
  apply Integrable.of_bound
    (((Measure.measurable_coe (measurableSet_singleton x)).comp
      measurable_configurationMeasure).ennreal_toReal.aestronglyMeasurable) n
  apply Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  change (configurationMeasure p {x}).toReal ≤ (n : ℝ)
  have hle : configurationMeasure p {x} ≤ n :=
    (measure_mono (subset_univ _)).trans (configurationMeasure_mass_le p)
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hle
theorem meanConfigurationMeasure_hasAtomicSquareBound (hr : 0 < r)
    (P : ProbabilityMeasure (HitConfiguration X n r)) :
    HasAtomicSquareBound (meanConfigurationMeasure P) := by
  classical
  intro F
  let a : F → HitConfiguration X n r → ℝ := fun x p => (configurationMeasure p {x.val}).toReal
  have hi (x : F) : Integrable (a x) (P : Measure (HitConfiguration X n r)) :=
    integrable_configuration_atom P x.val
  have hb (p : HitConfiguration X n r) : ∑ x : F, a x p ^ 2 ≤ 1 := by
    exact (Finset.sum_coe_sort F (fun x : X => (configurationMeasure p {x}).toReal ^ 2)).le.trans
      (configurationMeasure_hasAtomicSquareBound hr p F)
  have h := sum_sq_integrals_le_one P a hi hb
  simp_rw [meanConfigurationMeasure_atom_real]
  exact (Finset.sum_coe_sort F (fun x : X =>
    (∫ p, (configurationMeasure p {x}).toReal ∂(P : Measure (HitConfiguration X n r))) ^ 2)).symm.le.trans h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteConvexSplit ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
theorem finite_nonnegative_separator {I : Type*} [Fintype I] [Nonempty I]
    {V : Set (I → ℝ)} (hV : Convex ℝ V) (hVne : V.Nonempty) (b : ℝ)
    (hmiss : ∀ v ∈ V, ∃ i, v i ≤ b) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ v ∈ V, ∑ i, w i * v i ≤ b := by
  classical
  let U : Set (I → ℝ) := {v | ∀ i, b < v i}
  have hUopen : IsOpen U := by
    rw [show U = ⋂ i, {v : I → ℝ | b < v i} by ext v; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hUconvex : Convex ℝ U := by
    rw [show U = Set.univ.pi (fun _ : I => Ioi b) by ext v; simp [U]]
    exact convex_pi fun _ _ => convex_Ioi b
  have hdis : Disjoint U V := by
    apply disjoint_left.mpr
    intro v hv hvV
    obtain ⟨i, hi⟩ := hmiss v hvV
    exact (hv i).not_ge hi
  obtain ⟨f, t, hUf, hVf⟩ := geometric_hahn_banach_open hUconvex hUopen hV hdis
  let base : I → ℝ := fun _ => b + 1
  have hbase : base ∈ U := fun _ => by dsimp [base]; linarith
  have hfne : f ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := hVne
    have h1 := hUf base hbase
    have h2 := hVf v hv
    simp only [hz, zero_apply] at h1 h2
    linarith
  have hexp (v : I → ℝ) : f v = ∑ i, v i * f (Pi.single i 1) := by
    have hv : (∑ i, Pi.single i (v i)) = v := by ext i; simp
    conv_lhs => rw [← hv]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    rw [he, map_smul]
    rfl
  have hsign (i : I) : f (Pi.single i 1) ≤ 0 := by
    by_contra h
    have hpos : 0 < f (Pi.single i 1) := lt_of_not_ge h
    obtain ⟨n, hn'⟩ := exists_nat_gt ((t - f base) / f (Pi.single i 1))
    have hn : t - f base < (n : ℝ) * f (Pi.single i 1) :=
      (div_lt_iff₀ hpos).mp hn'
    have hmem : base + (n : ℝ) • Pi.single i 1 ∈ U := by
      intro j
      change b < b + 1 + (n : ℝ) * (Pi.single i (1 : ℝ) : I → ℝ) j
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      by_cases hji : j = i <;> simp [hji]
      linarith
    have hlt := hUf _ hmem
    rw [map_add, map_smul] at hlt
    change f base + (n : ℝ) * f (Pi.single i 1) < t at hlt
    linarith
  let a : I → ℝ := fun i => -f (Pi.single i 1)
  let S : ℝ := ∑ i, a i
  have ha (i : I) : 0 ≤ a i := neg_nonneg.mpr (hsign i)
  have hS : 0 < S := by
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
    apply lt_of_le_of_ne hS0
    intro hzero
    have hai : ∀ i, a i = 0 := by
      have hz : ∑ i, a i = 0 := hzero.symm
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hz i
        (Finset.mem_univ i)
    apply hfne
    ext v
    rw [hexp]
    simp only [zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : f (Pi.single i 1) = 0 := neg_eq_zero.mp (hai i)
    simp [hi]
  have hbound (v : I → ℝ) (hv : v ∈ V) : ∑ i, a i * v i ≤ b * S := by
    by_contra h
    have hgap : 0 < (∑ i, a i * v i) - b * S := sub_pos.mpr (lt_of_not_ge h)
    let δ := ((∑ i, a i * v i) - b * S) / (2 * S)
    have hδ : 0 < δ := div_pos hgap (by positivity)
    have hu : (fun _ : I => b + δ) ∈ U := fun _ => by dsimp [U]; linarith
    have hlt := lt_of_lt_of_le (hUf _ hu) (hVf v hv)
    rw [hexp, hexp] at hlt
    have he1 : (∑ i, (b + δ) * f (Pi.single i 1)) = -(b + δ) * S := by
      dsimp only [S, a]
      rw [← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    have he2 : (∑ i, v i * f (Pi.single i 1)) = -(∑ i, a i * v i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [a]
      ring
    rw [he1, he2] at hlt
    have hδeq : δ * (2 * S) = (∑ i, a i * v i) - b * S :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨fun i => a i / S, fun i => div_nonneg (ha i) hS.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · intro v hv
    have he : (∑ i, a i / S * v i) = (∑ i, a i * v i) / S := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact (div_le_iff₀ hS).mpr (hbound v hv)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedUpperIntegral ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
public def unitIntervalProbability : ProbabilityMeasure I := ⟨volume, inferInstance⟩
omit [SecondCountableTopology X] in
private theorem hypograph_probability_eq_lintegral
    {f : X → ℝ} (hf : UpperSemicontinuous f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (μ : ProbabilityMeasure X) :
    ((μ.prod unitIntervalProbability : ProbabilityMeasure (X × I)) : Measure (X × I))
      {p | (p.2 : ℝ) ≤ f p.1} = ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X) := by
  have hH : IsClosed {p : X × I | (p.2 : ℝ) ≤ f p.1} :=
    hf.IsClosed_hypograph.preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  change (μ : Measure X).prod (volume : Measure I) _ = _
  rw [Measure.prod_apply hH.measurableSet]
  apply lintegral_congr
  intro x
  have he : (Prod.mk x ⁻¹' {p : X × I | (p.2 : ℝ) ≤ f p.1}) =
      Iic (⟨f x, hf0 x, hf1 x⟩ : I) := rfl
  rw [he, unitInterval.volume_Iic]
theorem upperSemicontinuous_integral_unit_bounded
    {f : X → ℝ} (hf : UpperSemicontinuous f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) := by
  let H : Set (X × I) := {p | (p.2 : ℝ) ≤ f p.1}
  have hH : IsClosed H := hf.IsClosed_hypograph.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hprod : Continuous (fun μ : ProbabilityMeasure X => μ.prod unitIntervalProbability) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  have hupper : UpperSemicontinuous (fun μ : ProbabilityMeasure X =>
      ((μ.prod unitIntervalProbability : ProbabilityMeasure (X × I)) : Measure (X × I)) H) := by
    apply upperSemicontinuous_iff_limsup_le.mpr
    intro μ
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprod.continuousAt hH
  have heq (μ : ProbabilityMeasure X) :
      ∫ x, f x ∂(μ : Measure X) =
        (((μ.prod unitIntervalProbability : ProbabilityMeasure (X × I)) : Measure (X × I)) H).toReal := by
    rw [hypograph_probability_eq_lintegral hf hf0 hf1]
    have he := integral_toReal (hf.measurable.ennreal_ofReal.aemeasurable (μ := (μ : Measure X)))
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
    simpa only [ENNReal.toReal_ofReal (hf0 _)] using he
  intro μ c hc
  change (∫ x, f x ∂(μ : Measure X)) < c at hc
  change ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ, (∫ x, f x ∂(ν : Measure X)) < c
  rw [heq] at hc
  have hfin : ((μ.prod unitIntervalProbability : Measure (X × I)) H) ≠ ∞ := measure_ne_top _ _
  filter_upwards [hupper μ (ENNReal.ofReal c)
    ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hc)] with ν hν
  rw [heq]
  exact ENNReal.toReal_lt_of_lt_ofReal hν
theorem upperSemicontinuous_integral_bounded
    {f : X → ℝ} (hf : UpperSemicontinuous f) (hf0 : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M) (hfM : ∀ x, f x ≤ M) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) := by
  let g : X → ℝ := fun x => f x / M
  have hg : UpperSemicontinuous g :=
    (continuous_id.div_const M).comp_upperSemicontinuous hf
      (fun _ _ h => div_le_div_of_nonneg_right h hM.le)
  have hg0 (x : X) : 0 ≤ g x := div_nonneg (hf0 x) hM.le
  have hg1 (x : X) : g x ≤ 1 := (div_le_one hM).mpr (hfM x)
  have hu := upperSemicontinuous_integral_unit_bounded hg hg0 hg1
  have heq : (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) =
      fun μ : ProbabilityMeasure X => M * ∫ x, g x ∂(μ : Measure X) := by
    funext μ
    rw [← integral_const_mul]
    congr 1
    funext x
    dsimp only [g]
    field_simp
  rw [heq]
  exact (continuous_const.mul continuous_id).comp_upperSemicontinuous hu
    (fun _ _ h => mul_le_mul_of_nonneg_left h hM.le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactLawSplit ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def probabilityConvexCombination {T : Type*} [MeasurableSpace T]
    (μ ν : ProbabilityMeasure T) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ProbabilityMeasure T :=
  ⟨ENNReal.ofReal a • (μ : Measure T) + ENNReal.ofReal b • (ν : Measure T), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
theorem integral_probabilityConvexCombination {T : Type*} [MeasurableSpace T]
    (μ ν : ProbabilityMeasure T) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {f : T → ℝ}
    (hμ : Integrable f (μ : Measure T)) (hν : Integrable f (ν : Measure T)) :
    ∫ t, f t ∂(probabilityConvexCombination μ ν a b ha hb hab : Measure T) =
      a * (∫ t, f t ∂(μ : Measure T)) + b * ∫ t, f t ∂(ν : Measure T) := by
  change ∫ t, f t ∂(ENNReal.ofReal a • (μ : Measure T) +
    ENNReal.ofReal b • (ν : Measure T)) = _
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul]
theorem convex_integral_vectors {I T : Type*} [MeasurableSpace T]
    (f : I → T → ℝ) (hf : ∀ i (μ : ProbabilityMeasure T), Integrable (f i) (μ : Measure T)) :
    Convex ℝ (Set.range (fun μ : ProbabilityMeasure T => fun i => ∫ t, f i t ∂(μ : Measure T))) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  refine ⟨probabilityConvexCombination μ ν a b ha hb hab, ?_⟩
  funext i
  exact integral_probabilityConvexCombination μ ν a b ha hb hab (hf i μ) (hf i ν)
theorem exists_finite_compact_law_split
    {T Z : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    (f : Z → T → ℝ) (A : Set Z)
    (hf : ∀ z ∈ A, UpperSemicontinuous (f z))
    (hf0 : ∀ z ∈ A, ∀ t, 0 ≤ f z t)
    {M : ℝ} (hM : 0 < M) (hfM : ∀ z ∈ A, ∀ t, f z t ≤ M)
    {b ε : ℝ} (hε : 0 < ε)
    (htest : ∀ μ : ProbabilityMeasure T, ∃ z ∈ A, ∫ t, f z t ∂(μ : Measure T) ≤ b) :
    ∃ (n : ℕ) (z : Fin n → Z) (w : Fin n → ℝ),
      (∀ i, z i ∈ A) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ t, ∑ i, w i * f (z i) t ≤ b + ε := by
  classical
  let U : A → Set (ProbabilityMeasure T) := fun z =>
    {μ | (∫ t, f z.val t ∂(μ : Measure T)) < b + ε}
  have hU (z : A) : IsOpen (U z) :=
    (upperSemicontinuous_integral_bounded (hf z.val z.property)
      (hf0 z.val z.property) hM (hfM z.val z.property)).isOpen_preimage _
  have hcover : (univ : Set (ProbabilityMeasure T)) ⊆ ⋃ z : A, U z := by
    intro μ _
    obtain ⟨z, hz, hzt⟩ := htest μ
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, lt_of_le_of_lt hzt (by linarith)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hFne : F.Nonempty := by
    by_contra h
    have hm := hF (mem_univ (diracProba (Classical.arbitrary T)))
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hm
  let I := {z : A // z ∈ F}
  let : Fintype I := inferInstanceAs (Fintype F)
  let : Nonempty I := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
  let g : I → T → ℝ := fun i => f i.val.val
  have hg (i : I) (μ : ProbabilityMeasure T) : Integrable (g i) (μ : Measure T) := by
    apply Integrable.of_bound (hf i.val.val i.val.property).measurable.aestronglyMeasurable M
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _ i.val.property t)]
      exact hfM _ i.val.property t
  let V : Set (I → ℝ) := Set.range (fun μ : ProbabilityMeasure T =>
    fun i => ∫ t, g i t ∂(μ : Measure T))
  have hV : Convex ℝ V := convex_integral_vectors g hg
  have hVne : V.Nonempty := ⟨_, Set.mem_range_self (diracProba (Classical.arbitrary T))⟩
  have hmiss : ∀ v ∈ V, ∃ i, v i ≤ b + ε := by
    rintro v ⟨μ, rfl⟩
    obtain ⟨z, hz, hzμ⟩ := mem_iUnion₂.mp (hF (mem_univ μ))
    exact ⟨⟨z, hz⟩, le_of_lt hzμ⟩
  obtain ⟨w, hw, hw1, hwV⟩ := finite_nonnegative_separator hV hVne (b + ε) hmiss
  have hpoints (t : T) : ∑ i, w i * f i.val.val t ≤ b + ε := by
    have h := hwV _ (Set.mem_range_self (diracProba t))
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (integral_dirac' (g i) t (hf i.val.val i.val.property).measurable.stronglyMeasurable).symm
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => (e i).val.val, fun i => w (e i),
    fun i => (e i).val.property, fun i => hw (e i), ?_, ?_⟩
  · exact (e.sum_comp w).trans hw1
  · intro t
    exact (e.sum_comp (fun i => w i * f i.val.val t)).le.trans (hpoints t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MarkedAtomicHitTests ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  (ι : C(X, Y))
omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace C(PathTime, Y)] in
theorem PassesHitTests.lintegral_le_of_atomic_square_bound
    {ν : Measure X} [IsFiniteMeasure ν] {μ : ProbabilityMeasure C(PathTime, Y)}
    {C : ℝ} (hC : 0 ≤ C) (hν : HasAtomicSquareBound ν)
    (htest : PassesHitTests ι C μ (positiveAtoms ν) (ν.restrict (positiveAtoms ν)ᶜ)) :
    ∫⁻ x, pathHitProbability ι μ x ∂ν ≤ ENNReal.ofReal C := by
  classical
  let D := positiveAtoms ν
  have hD : D.Countable := countable_positiveAtoms ν
  rw [← lintegral_add_compl _ hD.measurableSet, htest.2, add_zero,
    lintegral_countable _ hD, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have hF : (↑(F.image (fun x : D => (x : X))) : Set X) ⊆ D := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have heq (a : X → ℝ) :
      ∑ x ∈ F.image (fun x : D => (x : X)), a x = ∑ x ∈ F, a x.val :=
    Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)
  have hp : (∑ x ∈ F, pathHitReal ι μ x.val ^ 2) ≤ C ^ 2 := by
    simpa only [heq] using htest.1 _ hF
  have ha : (∑ x ∈ F, (ν {x.val}).toReal ^ 2) ≤ 1 := by
    simpa only [heq] using hν (F.image (fun x : D => (x : X)))
  have hpr : Real.sqrt (∑ x ∈ F, pathHitReal ι μ x.val ^ 2) ≤ C :=
    Real.sqrt_le_iff.mpr ⟨hC, hp⟩
  have har : Real.sqrt (∑ x ∈ F, (ν {x.val}).toReal ^ 2) ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using ha⟩
  have hsum : (∑ x ∈ F, pathHitReal ι μ x.val * (ν {x.val}).toReal) ≤ C := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt F
      (fun x : D => pathHitReal ι μ x.val) (fun x : D => (ν {x.val}).toReal)
    exact hcs.trans ((mul_le_mul hpr har (Real.sqrt_nonneg _) hC).trans_eq (mul_one C))
  calc
    ∑ x ∈ F, pathHitProbability ι μ x.val * ν {x.val} =
        ENNReal.ofReal (∑ x ∈ F, pathHitReal ι μ x.val * (ν {x.val}).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg (pathHitReal_nonneg ι _ _) ENNReal.toReal_nonneg)]
      apply Finset.sum_congr rfl
      intro x _
      rw [ENNReal.ofReal_mul (pathHitReal_nonneg ι _ _)]
      rw [pathHitReal, ENNReal.ofReal_toReal (ne_of_lt
        (lt_of_le_of_lt (pathHitProbability_le_one ι _ _) (by simp))),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hsum
theorem exists_test_law_for_atomic_measure
    {Z : Type*} (law : Z → ProbabilityMeasure C(PathTime, Y))
    {A : Set Z} {C : ℝ} (hC : 0 ≤ C) (hA : ¬HitTestSmall ι law C A)
    (ν : Measure X) [IsFiniteMeasure ν] (hν : HasAtomicSquareBound ν) :
    ∃ z ∈ A, ∫ x, pathHitReal ι (law z) x ∂ν ≤ C := by
  classical
  have hnull := nullSingleton_restrict_compl_positiveAtoms ν
  obtain ⟨z, hz, htest⟩ : ∃ z ∈ A,
      PassesHitTests ι C (law z) (positiveAtoms ν) (ν.restrict (positiveAtoms ν)ᶜ) := by
    by_contra h
    apply hA
    refine ⟨positiveAtoms ν, countable_positiveAtoms ν,
      ν.restrict (positiveAtoms ν)ᶜ, inferInstance, hnull, ?_⟩
    intro z hz hpass
    exact h ⟨z, hz, hpass⟩
  have hi := PassesHitTests.lintegral_le_of_atomic_square_bound ι hC hν htest
  have he := integral_toReal (μ := ν) (measurable_pathHitProbability_point ι (law z)).aemeasurable
    (Eventually.of_forall fun x => lt_of_le_of_lt
      (pathHitProbability_le_one ι (law z) x) (by simp))
  refine ⟨z, hz, ?_⟩
  change (∫ x, (pathHitProbability ι (law z) x).toReal ∂ν) ≤ C
  rw [he]
  simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MarkedConfigurationIntegral ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  {n : ℕ} {r : ℝ} (ι : C(X, Y))
theorem integral_meanConfigurationMeasure_hit
    (P : ProbabilityMeasure (HitConfiguration X n r)) (μ : ProbabilityMeasure C(PathTime, Y)) :
    ∫ x, pathHitReal ι μ x ∂meanConfigurationMeasure P =
      ∫ p, ∑ i, (p.val.2 i : ℝ) * pathHitReal ι μ (p.val.1 i)
        ∂(P : Measure (HitConfiguration X n r)) := by
  let v : HitConfiguration X n r → ℝ := fun p =>
    ∑ i, (p.val.2 i : ℝ) * pathHitReal ι μ (p.val.1 i)
  have hv0 (p : HitConfiguration X n r) : 0 ≤ v p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p.val.2 i).property.1 (pathHitReal_nonneg ι _ _)
  have hvm : Measurable v := by
    apply Finset.measurable_sum
    intro i _
    exact (by fun_prop : Continuous (fun p : HitConfiguration X n r => (p.val.2 i : ℝ))).measurable.mul
      (((measurable_pathHitProbability_point ι μ).comp
        (by fun_prop : Continuous (fun p : HitConfiguration X n r => p.val.1 i)).measurable).ennreal_toReal)
  have hpoint (p : HitConfiguration X n r) :
      (∑ i, ENNReal.ofReal (p.val.2 i : ℝ) * pathHitProbability ι μ (p.val.1 i)) =
        ENNReal.ofReal (v p) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (p.val.2 i).property.1 (pathHitReal_nonneg ι _ _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul (p.val.2 i).property.1, pathHitReal,
      ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (pathHitProbability_le_one ι _ _) (by simp)))]
  calc
    ∫ x, pathHitReal ι μ x ∂meanConfigurationMeasure P =
        (∫⁻ x, pathHitProbability ι μ x ∂meanConfigurationMeasure P).toReal :=
      integral_toReal (measurable_pathHitProbability_point ι μ).aemeasurable
        (Eventually.of_forall fun x => lt_of_le_of_lt (pathHitProbability_le_one ι _ _) (by simp))
    _ = (∫⁻ p, ENNReal.ofReal (v p) ∂(P : Measure (HitConfiguration X n r))).toReal := by
      rw [lintegral_meanConfigurationMeasure P (measurable_pathHitProbability_point ι μ)]
      simp_rw [hpoint]
    _ = ∫ p, v p ∂(P : Measure (HitConfiguration X n r)) := by
      have he := integral_toReal (μ := (P : Measure (HitConfiguration X n r)))
        hvm.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      simpa only [ENNReal.toReal_ofReal (hv0 _)] using he.symm
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MarkedFiniteHitSplit ===
section
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.MarkedHit
theorem exists_finite_hit_configuration_split
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] (ι : C(X, Y))
    [TopologicalSpace Z] (law : Z → ProbabilityMeasure C(PathTime, Y))
    (hlaw : Continuous law) {A : Set Z} {C ε r : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hr : 0 < r) (n : ℕ) [Nonempty (HitConfiguration X n r)]
    (hA : ¬HitTestSmall ι law C A) :
    ∃ (k : ℕ) (z : Fin k → Z) (w : Fin k → ℝ),
      (∀ i, z i ∈ A) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ p : HitConfiguration X n r, ∑ i, w i * weightedConfigurationHits ι law (z i) p ≤ C + ε := by
  have hfixed (z : Z) : UpperSemicontinuous (weightedConfigurationHits ι law z : HitConfiguration X n r → ℝ) :=
    (weightedConfigurationHits_upperSemicontinuous ι hlaw n r).comp
      (continuous_const.prodMk continuous_id)
  apply exists_finite_compact_law_split (fun z p => weightedConfigurationHits ι law z p) A
    (fun z _ => hfixed z) (fun z _ p => weightedConfigurationHits_nonneg ι law z p)
    (M := (n : ℝ) + 1) (by positivity)
    (fun z _ p => (weightedConfigurationHits_le_card ι law z p).trans (by linarith)) hε
  intro P
  obtain ⟨z, hz, hb⟩ := exists_test_law_for_atomic_measure ι law hC hA
    (meanConfigurationMeasure P) (meanConfigurationMeasure_hasAtomicSquareBound hr P)
  refine ⟨z, hz, ?_⟩
  rwa [integral_meanConfigurationMeasure_hit ι P (law z)] at hb
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MarkedClosedHitSplit ===
section
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.MarkedHit
theorem exists_closed_nonsmall_hit_split
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] (ι : C(X, Y))
    [MetricSpace Z] [SecondCountableTopology Z]
    (law : Z → ProbabilityMeasure C(PathTime, Y)) (hlaw : Continuous law)
    {A : Set Z} (hAclosed : IsClosed A) {C ε η r : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r)
    (n : ℕ) [Nonempty (HitConfiguration X n r)] (hA : ¬HitTestSmall ι law C A) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (D : Fin k → Set Z),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, IsClosed (D i) ∧ D i ⊆ A ∧ ¬HitTestSmall ι law C (D i) ∧
        ∀ x ∈ D i, ∀ y ∈ D i, dist x y ≤ η) ∧
      ∀ z : Fin k → Z, (∀ i, z i ∈ D i) →
        ∀ p : HitConfiguration X n r,
          ∑ i, w i * weightedConfigurationHits ι law (z i) p < C + ε := by
  obtain ⟨K, hKA, hKclosed, hKn, _, hKlocal⟩ :=
    exists_closed_hit_test_kernel ι law C hAclosed hA
  obtain ⟨k, z, w, hzK, hw, hw1, hbound⟩ :=
    exists_finite_hit_configuration_split ι law hlaw hC (by positivity : 0 < ε / 2) hr n hKn
  let F : (Fin k → Z) × HitConfiguration X n r → ℝ := fun q =>
    ∑ i, w i * weightedConfigurationHits ι law (q.1 i) q.2
  have hF : UpperSemicontinuous F := by
    apply upperSemicontinuous_sum
    intro i _
    have hc : Continuous (fun q : (Fin k → Z) × HitConfiguration X n r =>
        (q.1 i, q.2)) :=
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
    have hi := (weightedConfigurationHits_upperSemicontinuous ι hlaw n r).comp hc
    exact upperSemicontinuous_nonnegative_mul upperSemicontinuous_const hi
      (fun _ => hw i) (fun _ => weightedConfigurationHits_nonneg ι law _ _)
  have hU : IsOpen {y : Fin k → Z | ∀ p, F (y, p) < C + ε} :=
    isOpen_forall_compact_upper_bound hF (C + ε)
  have hzU : z ∈ {y : Fin k → Z | ∀ p, F (y, p) < C + ε} := by
    intro p
    exact lt_of_le_of_lt (hbound p) (by linarith)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU z hzU
  let δ := min (ρ / 2) (η / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let D : Fin k → Set Z := fun i => K ∩ closedBall (z i) δ
  refine ⟨k, w, D, hw, hw1, ?_, ?_⟩
  · intro i
    refine ⟨hKclosed.inter isClosed_closedBall, inter_subset_left.trans hKA, ?_, ?_⟩
    · intro hs
      apply hKlocal (z i) (hzK i) (ball (z i) δ) isOpen_ball (mem_ball_self hδ)
      exact HitTestSmall.mono ι hs (inter_subset_inter_right K ball_subset_closedBall)
    · intro x hx y hy
      have hxδ := mem_closedBall.mp hx.2
      have hyδ := mem_closedBall.mp hy.2
      have hdη : δ ≤ η / 2 := min_le_right _ _
      have ht := dist_triangle x (z i) y
      rw [dist_comm (z i) y] at ht
      linarith
  · intro y hy p
    have hdist : dist y z ≤ δ := (dist_pi_le_iff hδ.le).mpr fun i => mem_closedBall.mp (hy i).2
    have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
    exact hρU (mem_ball.mpr (hdist.trans_lt hδρ)) p
theorem exists_closed_nonsmall_hit_split_all
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] (ι : C(X, Y))
    [MetricSpace Z] [SecondCountableTopology Z]
    (law : Z → ProbabilityMeasure C(PathTime, Y)) (hlaw : Continuous law)
    {A : Set Z} (hAclosed : IsClosed A) {C ε η r : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r)
    (n : ℕ) (hA : ¬HitTestSmall ι law C A) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (D : Fin k → Set Z),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, IsClosed (D i) ∧ D i ⊆ A ∧ ¬HitTestSmall ι law C (D i) ∧
        ∀ x ∈ D i, ∀ y ∈ D i, dist x y ≤ η) ∧
      ∀ z : Fin k → Z, (∀ i, z i ∈ D i) →
        ∀ p : HitConfiguration X n r,
          ∑ i, w i * weightedConfigurationHits ι law (z i) p < C + ε := by
  classical
  cases isEmpty_or_nonempty (HitConfiguration X n r) with
  | inr hn => exact exists_closed_nonsmall_hit_split ι law hlaw hAclosed hC hε hη hr n hA
  | inl hn =>
    obtain ⟨K, hKA, hKclosed, _, ⟨z, hz⟩, hKlocal⟩ :=
      exists_closed_hit_test_kernel ι law C hAclosed hA
    let D := K ∩ closedBall z (η / 2)
    have hD : ¬HitTestSmall ι law C D := by
      intro hs
      apply hKlocal z hz (ball z (η / 2)) isOpen_ball (mem_ball_self (by positivity))
      exact HitTestSmall.mono ι hs (inter_subset_inter_right K ball_subset_closedBall)
    refine ⟨1, fun _ => 1, fun _ => D, by simp, by simp, ?_, ?_⟩
    · intro i
      refine ⟨hKclosed.inter isClosed_closedBall, inter_subset_left.trans hKA, hD, ?_⟩
      intro x hx y hy
      have hx' := mem_closedBall.mp hx.2
      have hy' := mem_closedBall.mp hy.2
      have ht := dist_triangle x z y
      rw [dist_comm z y] at ht
      linarith
    · intro y hy p
      exact isEmptyElim p
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedHitFusionTree ===
section
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] (ι : C(X, Y))
  [MetricSpace Z] [SecondCountableTopology Z]
  (law : Z → ProbabilityMeasure C(PathTime, Y)) (C : ℝ)
public structure ClosedHitCandidate where
  carrier : Set Z
  closed : IsClosed carrier
  nonsmall : ¬HitTestSmall ι law C carrier
namespace ClosedHitCandidate
variable {ι law C}
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem nonempty (A : ClosedHitCandidate ι law C) : A.carrier.Nonempty := by
  by_contra h
  exact A.nonsmall ((not_nonempty_iff_eq_empty.mp h).symm ▸ hitTestSmall_empty ι law C)
end ClosedHitCandidate
public structure HitFusionSplit (A : ClosedHitCandidate ι law C) (n : ℕ) (r ε η : ℝ) where
  count : ℕ
  count_pos : 0 < count
  weight : Fin count → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : (∑ i, weight i) = 1
  child : Fin count → ClosedHitCandidate ι law C
  child_subset : ∀ i, (child i).carrier ⊆ A.carrier
  child_dist : ∀ i, ∀ x ∈ (child i).carrier, ∀ y ∈ (child i).carrier, dist x y ≤ η
  bound : ∀ z : Fin count → Z, (∀ i, z i ∈ (child i).carrier) →
    ∀ p : HitConfiguration X n r,
      ∑ i, weight i * weightedConfigurationHits ι law (z i) p < C + ε
variable {law C}
theorem nonempty_hitFusionSplit [CompactSpace X]
    (hlaw : Continuous law) (hC : 0 ≤ C) (A : ClosedHitCandidate ι law C)
    (n : ℕ) {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η) :
    Nonempty (HitFusionSplit ι law C A n r ε η) := by
  obtain ⟨k, w, D, hw, hw1, hD, hb⟩ := exists_closed_nonsmall_hit_split_all ι law hlaw
    A.closed hC hε hη hr n A.nonsmall
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    subst k
    simp at hw1
  exact ⟨⟨k, hk, w, hw, hw1, fun i => ⟨D i, (hD i).1, (hD i).2.2.1⟩,
    fun i => (hD i).2.1, fun i => (hD i).2.2.2, hb⟩⟩
namespace HitFusionSplit
variable {ι}
variable {A : ClosedHitCandidate ι law C} {n : ℕ} {r ε η : ℝ}
public def index (S : HitFusionSplit ι law C A n r ε η) (a : ℕ) : Fin S.count :=
  ⟨a % S.count, Nat.mod_lt a S.count_pos⟩
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
@[simp] theorem index_val (S : HitFusionSplit ι law C A n r ε η) (i : Fin S.count) :
    S.index i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
end HitFusionSplit
variable (ns : ℕ → ℕ) (rs : ℕ → ℝ) (ε : ℝ)
  (split : ∀ d (A : ClosedHitCandidate ι law C),
    HitFusionSplit ι law C A (ns d) (rs d) ε (1 / ((d : ℝ) + 1)))
  (root : ClosedHitCandidate ι law C)
public def hitFusionNode : List ℕ → ClosedHitCandidate ι law C
  | [] => root
  | a :: l => (split l.length (hitFusionNode l)).child
      ((split l.length (hitFusionNode l)).index a)
public def hitFusionScheme : ClosedFusionScheme Z where
  carrier l := (hitFusionNode ι ns rs ε split root l).carrier
  closed l := (hitFusionNode ι ns rs ε split root l).closed
  nonempty l := (hitFusionNode ι ns rs ε split root l).nonempty
  child_subset l _a := (split l.length (hitFusionNode ι ns rs ε split root l)).child_subset _
  child_dist l _a := (split l.length (hitFusionNode ι ns rs ε split root l)).child_dist _
public structure HitFusionData where
  sizes : ℕ → ℕ
  separations : ℕ → ℝ
  error : ℝ
  initial : ClosedHitCandidate ι law C
  split : ∀ d (A : ClosedHitCandidate ι law C),
    HitFusionSplit ι law C A (sizes d) (separations d) error (1 / ((d : ℝ) + 1))
namespace HitFusionData
variable {ι}
variable (T : HitFusionData (ι := ι) (law := law) (C := C))
public def node (l : List ℕ) : ClosedHitCandidate ι law C :=
  hitFusionNode ι T.sizes T.separations T.error T.split T.initial l
public def scheme : ClosedFusionScheme Z :=
  hitFusionScheme ι T.sizes T.separations T.error T.split T.initial
public def splitAt (l : List ℕ) := T.split l.length (T.node l)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
@[simp] theorem node_cons (a : ℕ) (l : List ℕ) :
    T.node (a :: l) = (T.splitAt l).child ((T.splitAt l).index a) := rfl
end HitFusionData
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteSupBound ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
theorem finite_weighted_sup_le {I Z : Type*} [Fintype I]
    (D : I → Set Z) (f : I → Z → ℝ) (w : I → ℝ)
    (hne : ∀ i, (D i).Nonempty)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) {b : ℝ}
    (hbound : ∀ z : I → Z, (∀ i, z i ∈ D i) → ∑ i, w i * f i (z i) ≤ b) :
    ∑ i, w i * sSup (f i '' D i) ≤ b := by
  classical
  by_contra h
  let δ := ((∑ i, w i * sSup (f i '' D i)) - b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hnear (i : I) : ∃ z ∈ D i, sSup (f i '' D i) - δ < f i z := by
    obtain ⟨v, ⟨z, hz, rfl⟩, hv⟩ := exists_lt_of_lt_csSup ((hne i).image (f i))
      (sub_lt_self _ hδ)
    exact ⟨z, hz, hv⟩
  choose z hzD hz using hnear
  have hs : (∑ i, w i * sSup (f i '' D i)) - δ ≤ b := calc
    (∑ i, w i * sSup (f i '' D i)) - δ =
        ∑ i, w i * (sSup (f i '' D i) - δ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, w i * f i (z i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).le (hw i)
    _ ≤ b := hbound z hzD
  dsimp [δ] at hs
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedHitFusionCaps ===
section
open Set MeasureTheory
noncomputable section
namespace CircleDomainRigidity.MarkedHit
namespace HitFusionSplit
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] {ι : C(X, Y)}
  [MetricSpace Z] [SecondCountableTopology Z]
  {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
  {A : ClosedHitCandidate ι law C} {n : ℕ} {r ε η : ℝ}
  (S : HitFusionSplit ι law C A n r ε η)
public def hitCap (a : ℕ) (p : HitConfiguration X n r) : ℝ :=
  sSup ((fun z => weightedConfigurationHits ι law z p) '' (S.child (S.index a)).carrier)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem hitCap_bddAbove (a : ℕ) (p : HitConfiguration X n r) :
    BddAbove ((fun z => weightedConfigurationHits ι law z p) ''
      (S.child (S.index a)).carrier) :=
  ⟨n, by rintro _ ⟨z, _, rfl⟩; exact weightedConfigurationHits_le_card ι law z p⟩
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem le_hitCap (a : ℕ) (p : HitConfiguration X n r) {z : Z}
    (hz : z ∈ (S.child (S.index a)).carrier) :
    weightedConfigurationHits ι law z p ≤ S.hitCap a p :=
  le_csSup (S.hitCap_bddAbove a p) ⟨z, hz, rfl⟩
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem hitCap_nonneg (a : ℕ) (p : HitConfiguration X n r) : 0 ≤ S.hitCap a p := by
  obtain ⟨z, hz⟩ := (S.child (S.index a)).nonempty
  exact (weightedConfigurationHits_nonneg ι law z p).trans (S.le_hitCap a p hz)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem hitCap_le_card (a : ℕ) (p : HitConfiguration X n r) : S.hitCap a p ≤ n := by
  apply csSup_le ((S.child (S.index a)).nonempty.image _)
  rintro _ ⟨z, _, rfl⟩
  exact weightedConfigurationHits_le_card ι law z p
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem weighted_hitCap_le (p : HitConfiguration X n r) :
    ∑ i : Fin S.count, S.weight i * S.hitCap i.val p ≤ C + ε := by
  have h := finite_weighted_sup_le (fun i => (S.child i).carrier)
    (fun _ z => weightedConfigurationHits ι law z p) S.weight
    (fun i => (S.child i).nonempty) S.weight_nonneg S.weight_sum
    (fun z hz => (S.bound z hz p).le)
  simpa only [hitCap, index_val] using h
end HitFusionSplit
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedHitFusionLaw ===
section
open Set Filter MeasureTheory ProbabilityTheory Preorder
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity.MarkedHit
namespace HitFusionData
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] {ι : C(X, Y)}
  [MetricSpace Z] [SecondCountableTopology Z]
  {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
  (T : HitFusionData (ι := ι) (law := law) (C := C))
public def step (l : List ℕ) : ProbabilityMeasure ℕ :=
  finiteChoiceLaw (T.splitAt l).count (T.splitAt l).weight (T.splitAt l).weight_nonneg (T.splitAt l).weight_sum
public def childCap {n : ℕ} {r : ℝ} (l : List ℕ) (a : ℕ) (p : HitConfiguration X n r) : ℝ :=
  sSup ((fun z => weightedConfigurationHits ι law z p) '' (T.node (a :: l)).carrier)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem childCap_bddAbove {n : ℕ} {r : ℝ} (l : List ℕ) (a : ℕ)
    (p : HitConfiguration X n r) :
    BddAbove ((fun z => weightedConfigurationHits ι law z p) '' (T.node (a :: l)).carrier) :=
  ⟨n, by rintro _ ⟨z, _, rfl⟩; exact weightedConfigurationHits_le_card ι law z p⟩
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem le_childCap {n : ℕ} {r : ℝ} (l : List ℕ) (a : ℕ)
    (p : HitConfiguration X n r) {z : Z} (hz : z ∈ (T.node (a :: l)).carrier) :
    weightedConfigurationHits ι law z p ≤ T.childCap l a p :=
  le_csSup (T.childCap_bddAbove l a p) ⟨z, hz, rfl⟩
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem childCap_nonneg {n : ℕ} {r : ℝ} (l : List ℕ) (a : ℕ)
    (p : HitConfiguration X n r) : 0 ≤ T.childCap l a p := by
  obtain ⟨z, hz⟩ := (T.node (a :: l)).nonempty
  exact (weightedConfigurationHits_nonneg ι law z p).trans (T.le_childCap l a p hz)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem childCap_le_card {n : ℕ} {r : ℝ} (l : List ℕ) (a : ℕ)
    (p : HitConfiguration X n r) : T.childCap l a p ≤ n := by
  apply csSup_le ((T.node (a :: l)).nonempty.image _)
  rintro _ ⟨z, _, rfl⟩
  exact weightedConfigurationHits_le_card ι law z p
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem integral_childCap_le (l : List ℕ)
    (p : HitConfiguration X (T.sizes l.length) (T.separations l.length)) :
    ∫ a, T.childCap l a p ∂(T.step l : Measure ℕ) ≤ C + T.error := by
  rw [step, integral_finiteChoiceLaw]
  exact (T.splitAt l).weighted_hitCap_le p
variable [CompleteSpace Z]
public def endpoint (x : ℕ → ℕ) : Z := T.scheme.limit (FusionTrajectory.branch x)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem continuous_endpoint : Continuous T.endpoint :=
  T.scheme.continuous_limit.comp (by unfold FusionTrajectory.branch; fun_prop)
omit [SecondCountableTopology X] [BorelSpace X]
    [BorelSpace C(PathTime, Y)] [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem endpoint_mem (x : ℕ → ℕ) (n : ℕ) :
    T.endpoint x ∈ (T.node (PiNat.res (FusionTrajectory.branch x) n)).carrier :=
  T.scheme.limit_mem _ _
public def addressLaw : ProbabilityMeasure (ℕ → ℕ) :=
  ⟨FusionTrajectory.measure T.step, inferInstance⟩
omit [SecondCountableTopology Z] [SecondCountableTopology X] [BorelSpace X] in
theorem integral_endpoint_hits_le (hlaw : Continuous law) (d : ℕ)
    (p : HitConfiguration X (T.sizes d) (T.separations d)) :
    ∫ x, weightedConfigurationHits ι law (T.endpoint x) p
      ∂(T.addressLaw : Measure (ℕ → ℕ)) ≤ C + T.error := by
  let g : List ℕ → ℕ → ℝ := fun l a => T.childCap l a p
  have hg : ∀ l a, |g l a| ≤ T.sizes d := fun l a => by
    rw [abs_of_nonneg (T.childCap_nonneg l a p)]
    exact T.childCap_le_card l a p
  have hgm : Measurable (fun x : ℕ → ℕ =>
      g (PiNat.res (FusionTrajectory.branch x) d) (x (d + 1))) := by
    have hm : Measurable (fun q : FusionTrajectory.History d × ℕ =>
        g (FusionTrajectory.history d q.1) q.2) := measurable_of_countable _
    have hc : Measurable (fun x : ℕ → ℕ => (frestrictLe d x, x (d + 1))) :=
      (measurable_frestrictLe d).prodMk (measurable_pi_apply (d + 1))
    simpa only [Function.comp_def, FusionTrajectory.history_restrict] using hm.comp hc
  have hgi : Integrable
      (fun x => g (PiNat.res (FusionTrajectory.branch x) d) (x (d + 1)))
      (T.addressLaw : Measure (ℕ → ℕ)) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (T.sizes d) ?_
    exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hg _ _
  have hfi : Integrable (fun x => weightedConfigurationHits ι law (T.endpoint x) p)
      (T.addressLaw : Measure (ℕ → ℕ)) := by
    refine Integrable.of_bound ?_ (T.sizes d) ?_
    · exact ((weightedConfigurationHits_upperSemicontinuous ι hlaw _ _).comp
        (T.continuous_endpoint.prodMk continuous_const)).measurable.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (weightedConfigurationHits_nonneg ι law _ p)]
        exact weightedConfigurationHits_le_card ι law _ p
  calc
    ∫ x, weightedConfigurationHits ι law (T.endpoint x) p ∂(T.addressLaw : Measure (ℕ → ℕ)) ≤
        ∫ x, g (PiNat.res (FusionTrajectory.branch x) d) (x (d + 1))
          ∂(T.addressLaw : Measure (ℕ → ℕ)) := by
      apply integral_mono hfi hgi
      intro x
      exact T.le_childCap _ _ p (T.endpoint_mem x (d + 1))
    _ = ∫ h : FusionTrajectory.History d,
        ∫ a, g (FusionTrajectory.history d h) a
          ∂(T.step (FusionTrajectory.history d h) : Measure ℕ)
        ∂(FusionTrajectory.measure T.step).map (frestrictLe d) :=
      FusionTrajectory.integral_next T.step d g (T.sizes d) hg
    _ ≤ C + T.error := by
      have hnonneg (h : FusionTrajectory.History d) :
          0 ≤ ∫ a, g (FusionTrajectory.history d h) a
            ∂(T.step (FusionTrajectory.history d h) : Measure ℕ) :=
        integral_nonneg fun a => T.childCap_nonneg _ a p
      have hbound (l : List ℕ) (hl : l.length = d) :
          ∫ a, g l a ∂(T.step l : Measure ℕ) ≤ C + T.error := by
        subst d
        exact T.integral_childCap_le l p
      calc
        _ ≤ ∫ _ : FusionTrajectory.History d, C + T.error
            ∂(FusionTrajectory.measure T.step).map (frestrictLe d) :=
          integral_mono_of_nonneg (Eventually.of_forall hnonneg) (integrable_const _)
            (Eventually.of_forall fun h => hbound _ (by
              simp only [FusionTrajectory.history, PiNat.res_length]))
        _ = C + T.error := by rw [integral_const, Measure.real_def, Measure.map_apply (measurable_frestrictLe d) MeasurableSet.univ, preimage_univ, measure_univ, ENNReal.toReal_one, one_smul]
end HitFusionData
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MarkedHitFusion ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.MarkedHit
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] (ι : C(X, Y))
  [MetricSpace Z] [SecondCountableTopology Z] [CompleteSpace Z]
  {law : Z → ProbabilityMeasure C(PathTime, Y)} {C : ℝ}
namespace HitFusionData
variable {ι}
variable (T : HitFusionData (ι := ι) (law := law) (C := C)) (hlaw : Continuous law)
public def fusedLaw : ProbabilityMeasure C(PathTime, Y) :=
  probabilityMixture T.addressLaw (law ∘ T.endpoint) (measurable_of_continuous_probability (hlaw.comp T.continuous_endpoint))
omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [SecondCountableTopology Z] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] in
theorem weighted_fusedLaw {n : ℕ} {r : ℝ} (p : HitConfiguration X n r) :
    weightedConfigurationHits ι (fun _ : Unit => T.fusedLaw hlaw) () p =
      ∫ x, weightedConfigurationHits ι law (T.endpoint x) p
        ∂(T.addressLaw : Measure (ℕ → ℕ)) := by
  unfold weightedConfigurationHits
  simp_rw [fusedLaw, pathHitReal_mixture ι]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact (integral_const_mul _ _).symm
  · intro i _
    exact (integrable_pathHitReal ι T.addressLaw
      (measurable_of_continuous_probability (hlaw.comp T.continuous_endpoint)) (p.val.1 i)).const_mul _
omit [CompactSpace X] [SecondCountableTopology Z] [SecondCountableTopology X]
    [BorelSpace X] in
theorem fusedLaw_configuration_bound (d : ℕ)
    (p : HitConfiguration X (T.sizes d) (T.separations d)) :
    weightedConfigurationHits ι (fun _ : Unit => T.fusedLaw hlaw) () p ≤ C + T.error := by
  rw [T.weighted_fusedLaw hlaw p]
  exact T.integral_endpoint_hits_le hlaw d p
end HitFusionData
public def standardHitFusion (hlaw : Continuous law) (hC : 0 ≤ C)
    (root : ClosedHitCandidate ι law C) (ε : ℝ) (hε : 0 < ε) :
    HitFusionData (ι := ι) (law := law) (C := C) where
  sizes d := (Nat.unpair d).1
  separations d := 1 / (((Nat.unpair d).2 : ℝ) + 1)
  error := ε
  initial := root
  split d A := Classical.choice (nonempty_hitFusionSplit ι hlaw hC A (Nat.unpair d).1
    (by positivity) hε (by positivity))
theorem standardHitFusion_norm_bound (hlaw : Continuous law) (hC : 0 ≤ C)
    (root : ClosedHitCandidate ι law C) {ε : ℝ} (hε : 0 < ε) :
    HasHitNormBound ι ((standardHitFusion ι hlaw hC root ε hε).fusedLaw hlaw) (C + ε) := by
  apply hasHitNormBound_of_configuration_bounds ι _ ?_ (by positivity)
  intro n m
  have hb := (standardHitFusion ι hlaw hC root ε hε).fusedLaw_configuration_bound hlaw
    (Nat.pair n m)
  have hs : (standardHitFusion ι hlaw hC root ε hε).sizes (Nat.pair n m) = n := by
    change (Nat.unpair (Nat.pair n m)).1 = n
    rw [Nat.unpair_pair]
  have hr : (standardHitFusion ι hlaw hC root ε hε).separations (Nat.pair n m) =
      1 / ((m : ℝ) + 1) := by
    change 1 / (((Nat.unpair (Nat.pair n m)).2 : ℝ) + 1) = _
    rw [Nat.unpair_pair]
  rw [hs, hr] at hb
  exact hb
theorem exists_hit_norm_mixture_of_nonsmall (hlaw : Continuous law) (hC : 0 ≤ C)
    {A : Set Z} (hAclosed : IsClosed A) (hA : ¬HitTestSmall ι law C A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ProbabilityMeasure (ℕ → ℕ)) (e : C(ℕ → ℕ, Z)),
      (∀ x, e x ∈ A) ∧
      HasHitNormBound ι (probabilityMixture P (law ∘ e) (measurable_of_continuous_probability (hlaw.comp e.continuous)))
        (C + ε) := by
  let root : ClosedHitCandidate ι law C := ⟨A, hAclosed, hA⟩
  let T := standardHitFusion ι hlaw hC root ε hε
  refine ⟨T.addressLaw, ⟨T.endpoint, T.continuous_endpoint⟩, ?_, ?_⟩
  · intro x
    exact T.endpoint_mem x 0
  · exact standardHitFusion_norm_bound ι hlaw hC root hε
theorem exists_hit_norm_mixture_of_countable_tests
    (hlaw : Continuous law) (hC : 0 ≤ C)
    (htest : ∀ D : Set X, D.Countable → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ∃ z, PassesHitTests ι C (law z) D ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ProbabilityMeasure (ℕ → ℕ)) (e : C(ℕ → ℕ, Z)),
      HasHitNormBound ι (probabilityMixture P (law ∘ e)
        (measurable_of_continuous_probability (hlaw.comp e.continuous))) (C + ε) := by
  obtain ⟨P, e, _, hb⟩ := exists_hit_norm_mixture_of_nonsmall ι hlaw hC isClosed_univ
    (not_hitTestSmall_univ ι htest) hε
  exact ⟨P, e, hb⟩
end CircleDomainRigidity.MarkedHit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ClosedSubsetHitFusion ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Z : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MetricSpace Z] [SecondCountableTopology Z] [CompleteSpace Z]
theorem exists_hit_norm_mixture_on_closed_subset
    (B : Set X) (hB : IsClosed B)
    (law : Z → ProbabilityMeasure C(PathTime, X)) (hlaw : Continuous law)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ D : Set X, D.Countable → D ⊆ B → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ν Bᶜ = 0 →
        ∃ z, PassesHitTests C (law z) D ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ProbabilityMeasure (ℕ → ℕ)) (e : C(ℕ → ℕ, Z)),
      let μ := probabilityMixture P (law ∘ e)
        (measurable_of_continuous_probability (hlaw.comp e.continuous))
      (∀ F : Finset B, ∑ x ∈ F, pathHitReal μ x.val ^ 2 ≤ (C + ε) ^ 2) ∧
        {x : X | x ∈ B ∧ 0 < pathHitProbability μ x}.Countable := by
  classical
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have htest' : ∀ D : Set B, D.Countable → ∀ ν : Measure B,
      IsFiniteMeasure ν → NullSingletonClass ν →
        ∃ z, MarkedHit.PassesHitTests ι C (law z) D ν := by
    intro D hD ν hν hnull
    let : IsFiniteMeasure ν := hν
    let : NullSingletonClass ν := hnull
    let ρ : Measure X := ν.map (Subtype.val : B → X)
    have hρ : IsFiniteMeasure ρ := inferInstance
    have hρnull : NullSingletonClass ρ := by
      constructor
      intro x
      rw [show ρ = ν.map (Subtype.val : B → X) from rfl,
        Measure.map_apply continuous_subtype_val.measurable (measurableSet_singleton x)]
      by_cases hx : x ∈ B
      · have he : (Subtype.val : B → X) ⁻¹' {x} = {⟨x, hx⟩} := by
          ext y
          simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
        rw [he]
        exact measure_singleton _
      · have he : (Subtype.val : B → X) ⁻¹' {x} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hx ((mem_singleton_iff.mp hy) ▸ y.property)
        rw [he, measure_empty]
    have hρB : ρ Bᶜ = 0 := by
      rw [show ρ = ν.map (Subtype.val : B → X) from rfl,
        Measure.map_apply continuous_subtype_val.measurable hB.measurableSet.compl]
      simp
    obtain ⟨z, hz⟩ := htest (Subtype.val '' D) (hD.image _) (by
      rintro x ⟨y, _, rfl⟩
      exact y.property) ρ hρ hρnull hρB
    refine ⟨z, ?_, ?_⟩
    · intro F hF
      have hb := hz.1 (F.image (Subtype.val : B → X)) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact mem_image_of_mem _ (hF hy))
      simpa only [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h),
        MarkedHit.pathHitReal, MarkedHit.pathHitProbability, pathHitReal, ι,
        ContinuousMap.coe_mk] using hb
    · change ∫⁻ x, pathHitProbability (law z) (x : X) ∂ν = 0
      rw [← lintegral_map (measurable_pathHitProbability_point (law z))
        continuous_subtype_val.measurable]
      exact hz.2
  obtain ⟨P, e, hb⟩ := MarkedHit.exists_hit_norm_mixture_of_countable_tests ι hlaw hC htest' hε
  refine ⟨P, e, hb, ?_⟩
  have hcount := hb.countable_positive_support
  have heq : Subtype.val '' {x : B | 0 < MarkedHit.pathHitProbability ι
      (probabilityMixture P (law ∘ e)
        (measurable_of_continuous_probability (hlaw.comp e.continuous))) x} =
      {x : X | x ∈ B ∧ 0 < pathHitProbability
        (probabilityMixture P (law ∘ e)
          (measurable_of_continuous_probability (hlaw.comp e.continuous))) x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hh⟩
      exact ⟨⟨x, hx⟩, hh, rfl⟩
  rw [← heq]
  exact hcount.image _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.BorelFamilyHitFusion ===
section
open Set Function MeasureTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Ω : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace Ω]
theorem exists_law_in_borel_family_with_hit_bound
    (hstandard : StandardBorelProbabilityLaws Ω)
    (hpath : PolishProbabilityLaws C(PathTime, X))
    (A : Set (ProbabilityMeasure Ω)) (hA : MeasurableSet A)
    (f : Ω → C(PathTime, X)) (hf : Measurable f)
    (hmix : ∀ (P : ProbabilityMeasure (ℕ → ℕ))
      (law : (ℕ → ℕ) → ProbabilityMeasure Ω) (hlaw : Measurable law),
      (∀ z, law z ∈ A) → probabilityMixture P law hlaw ∈ A)
    (B : Set X) (hB : IsClosed B) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ D : Set X, D.Countable → D ⊆ B → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ν Bᶜ = 0 →
        ∃ μ ∈ A, PassesHitTests C (μ.map hf.aemeasurable) D ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ A,
      (∀ F : Finset B, ∑ x ∈ F, pathHitReal (μ.map hf.aemeasurable) x.val ^ 2 ≤ (C + ε) ^ 2) ∧
      {x : X | x ∈ B ∧ 0 < pathHitProbability (μ.map hf.aemeasurable) x}.Countable := by
  let : StandardBorelSpace (ProbabilityMeasure Ω) := hstandard
  let : PolishSpace (ProbabilityMeasure C(PathTime, X)) := hpath.1
  let : BorelSpace (ProbabilityMeasure C(PathTime, X)) := hpath.2
  let : StandardBorelSpace A := hA.standardBorel
  let := upgradeStandardBorel A
  let law : A → ProbabilityMeasure C(PathTime, X) := fun μ => μ.val.map hf.aemeasurable
  have hm : Measurable law := (measurable_probability_pushforward f hf).comp
    measurable_subtype_coe
  obtain ⟨t, hle, hc, ht⟩ := hm.exists_continuous
  have hbe : @BorelSpace A t inferInstance := by
    constructor
    rw [eq_borel_upgradeStandardBorel A, borel_eq_borel_of_le ht _ hle]
    infer_instance
  let : TopologicalSpace A := t
  let : PolishSpace A := ht
  let : BorelSpace A := hbe
  let := upgradeIsCompletelyMetrizable A
  have htest' : ∀ D : Set X, D.Countable → D ⊆ B → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ν Bᶜ = 0 →
        ∃ μ : A, PassesHitTests C (law μ) D ν := by
    intro D hD hDB ν hν hn hs
    obtain ⟨μ, hμ, hh⟩ := htest D hD hDB ν hν hn hs
    exact ⟨⟨μ, hμ⟩, hh⟩
  obtain ⟨P, e, hF, hcount⟩ :=
    exists_hit_norm_mixture_on_closed_subset B hB law hc hC htest' hε
  let codeLaw : (ℕ → ℕ) → ProbabilityMeasure Ω := fun z => (e z).val
  have hcode : Measurable codeLaw := measurable_subtype_coe.comp e.continuous.measurable
  let μ : ProbabilityMeasure Ω := probabilityMixture P codeLaw hcode
  have hmap : μ.map hf.aemeasurable = probabilityMixture P (law ∘ e)
      (measurable_of_continuous_probability (hc.comp e.continuous)) := by
    exact probabilityMixture_map P codeLaw hcode f hf
  refine ⟨μ, hmix P codeLaw hcode (fun z => (e z).property), ?_, ?_⟩
  · simpa only [hmap] using hF
  · simpa only [hmap] using hcount
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PositiveCodeLawFusion ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y S : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] [Countable S]
theorem exists_codeLawCandidate_with_hit_bound
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hstandard : StandardBorelProbabilityLaws (BasePathCode d))
    (hpath : PolishProbabilityLaws C(PathTime, X))
    (a : S → X) (μ : Measure Y) [IsFiniteMeasure μ]
    (τ : Measure LevelTuple) [IsFiniteMeasure τ]
    (M N E V : ℝ≥0∞) (hM : M < ∞) (hN : N < ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ D : Set X, D.Countable → D ⊆ d.dust → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ν d.dustᶜ = 0 →
        ∃ P, CodeLawCandidate d a μ τ M N E V P ∧
          PassesHitTests C (codePathLaw d P) D ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P, CodeLawCandidate d a μ τ M N E V P ∧
      (∀ F : Finset d.dust,
        ∑ x ∈ F, pathHitReal (codePathLaw d P) x.val ^ 2 ≤ (C + ε) ^ 2) ∧
      {x : X | x ∈ d.dust ∧ 0 < pathHitProbability (codePathLaw d P) x}.Countable := by
  exact exists_law_in_borel_family_with_hit_bound hstandard hpath
    {P | CodeLawCandidate d a μ τ M N E V P}
    (measurableSet_codeLawCandidate d hU a μ τ M N E V hM hN)
    (codePath d) (measurable_codePath d)
    (fun P law hlaw h => CodeLawCandidate.mixture d hU a μ τ M N E V hM hN
      P law hlaw h) d.dust hB hC htest hε
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableHitTests ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X A : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem finite_hit_square_sum_le_of_counting_norm
    (μ : ProbabilityMeasure C(PathTime, X)) (a : A → X)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : countingSquareNorm (fun s => meanVisitCount μ (a s)) ≤ ENNReal.ofReal C)
    (F : Finset X) (hF : (↑F : Set X) ⊆ range a) :
    ∑ x ∈ F, pathHitReal μ x ^ 2 ≤ C ^ 2 := by
  classical
  have hs : (∑' s, meanVisitCount μ (a s) ^ 2) ≤ (ENNReal.ofReal C) ^ 2 := by
    have he : countingSquareNorm (fun s => meanVisitCount μ (a s)) ^ 2 =
        ∑' s, meanVisitCount μ (a s) ^ 2 := by
      rw [countingSquareNorm, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    rw [← he]
    exact pow_le_pow_left' hb 2
  let lift : F → A := fun x => Classical.choose (hF x.property)
  have hlift (x : F) : a (lift x) = x.val := Classical.choose_spec (hF x.property)
  have hinj : Injective lift := by
    intro x y h
    apply Subtype.ext
    rw [← hlift x, ← hlift y, h]
  have hsum : (∑ x : F, pathHitProbability μ x.val ^ 2) ≤ (ENNReal.ofReal C) ^ 2 := by
    calc
      _ ≤ ∑ x : F, meanVisitCount μ (a (lift x)) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [hlift]
        exact pow_le_pow_left' (pathHitProbability_le_meanVisitCount μ x.val) 2
      _ ≤ ∑' s, meanVisitCount μ (a s) ^ 2 :=
        calc
          _ = ∑ x ∈ Finset.univ.image lift, meanVisitCount μ (a x) ^ 2 := by
            rw [Finset.sum_image]
            exact fun _ _ _ _ h => hinj h
          _ ≤ _ := ENNReal.sum_le_tsum _
      _ ≤ _ := hs
  have hof : ENNReal.ofReal (∑ x ∈ F, pathHitReal μ x ^ 2) =
      ∑ x : F, pathHitProbability μ x.val ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [← Finset.sum_coe_sort F]
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.ofReal_pow (pathHitReal_nonneg μ x.val), pathHitReal,
      ENNReal.ofReal_toReal (ne_of_lt ((pathHitProbability_le_one μ x.val).trans_lt (by simp)))]
  rw [← hof] at hsum
  have hsumreal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hsum
  simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hC] using hsumreal
omit [SecondCountableTopology X] [BorelSpace X] in
theorem passesHitTests_of_counting_norm
    (μ : ProbabilityMeasure C(PathTime, X)) (a : A → X)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : countingSquareNorm (fun s => meanVisitCount μ (a s)) ≤ ENNReal.ofReal C)
    (ν : Measure X) (hν : ∫⁻ x, pathHitProbability μ x ∂ν = 0) :
    PassesHitTests C μ (range a) ν :=
  ⟨finite_hit_square_sum_le_of_counting_norm μ a hC hb, hν⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableSetPresentation ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
theorem countableSetPresentation {X : Type*} (D : Set X) (hD : D.Countable) :
    ∃ (I : Set ℕ) (p : I → X), IsClosed I ∧ Injective p ∧ range p = D := by
  let : Countable D := hD.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat D
  let e : D ≃ range f := Equiv.ofInjective f hf
  let p : range f → X := fun i => (e.symm i).val
  refine ⟨range f, p, isClosed_discrete _, Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · intro hx
    exact ⟨e ⟨x, hx⟩, by simp [p]⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableExtractionFusion ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y S : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] [Countable S]
theorem positive_code_law_of_countable_extraction
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hstandard : StandardBorelProbabilityLaws (BasePathCode d))
    (hpath : PolishProbabilityLaws C(PathTime, X))
    (a : S → X) (ha : Injective a) (haB : range a ⊆ d.dust)
    (μ : Measure Y) [IsFiniteMeasure μ] (τ : Measure LevelTuple) [IsFiniteMeasure τ]
    (E : ℝ≥0∞) (hE : E < ∞) {C : ℝ} (hC : 0 ≤ C)
    (hextract : ∀ (I : Set ℕ), IsClosed I → ∀ b : I → X, Injective b →
      range b ⊆ d.dust → ∀ ν : Measure X,
      IsFiniteMeasure ν → NullSingletonClass ν → ν d.dustᶜ = 0 →
        ∃ (P : ProbabilityMeasure (BasePathCode d)) (g : Y → ℝ≥0∞)
          (q : LevelTuple → ℝ≥0∞),
          Measurable g ∧ Measurable q ∧ meanCodeOccupation d P = μ.withDensity g ∧
          (∫⁻ y, g y ^ 2 ∂μ) ≤ E ∧
          countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (b s)) ≤
            ENNReal.ofReal C ∧
          meanCodeTuple d P = τ.withDensity q ∧ (∫⁻ t, q t ^ 2 ∂τ) ≤ E ∧
          (∫⁻ x, pathHitProbability (codePathLaw d P) x ∂ν) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P, CodeLawCandidate d a μ τ (densityMassBound μ E) (densityMassBound τ E)
        E ((ENNReal.ofReal C) ^ 2) P ∧
      (∀ F : Finset d.dust,
        ∑ x ∈ F, pathHitReal (codePathLaw d P) x.val ^ 2 ≤ (C + ε) ^ 2) ∧
      {x : X | x ∈ d.dust ∧ 0 < pathHitProbability (codePathLaw d P) x}.Countable := by
  apply exists_codeLawCandidate_with_hit_bound d hU hB hstandard hpath a μ τ
    (densityMassBound μ E) (densityMassBound τ E) E ((ENNReal.ofReal C) ^ 2)
    (densityMassBound_lt_top μ hE) (densityMassBound_lt_top τ hE) hC _ hε
  intro D hD hDB ν hν hn hνB
  obtain ⟨I, b, hI, hb, hbD⟩ :=
    countableSetPresentation (D ∪ range a) (hD.union (countable_range a))
  have hbB : range b ⊆ d.dust := by
    rw [hbD]
    exact union_subset hDB haB
  obtain ⟨P, g, q, hg, hq, hocc, hgE, hv, htuple, hqE, hhit⟩ :=
    hextract I hI b hb hbB ν hν hn hνB
  have hab : range a ⊆ range b := by rw [hbD]; exact subset_union_right
  have hva : countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (a s)) ≤
      ENNReal.ofReal C :=
    (countingSquareNorm_restrict_range (meanVisitCount (codePathLaw d P)) a b ha hab).trans hv
  refine ⟨P, codeLawCandidate_of_extracted_bounds d a μ τ P hg hq hocc htuple hgE hqE hva,
    ?_, hhit⟩
  intro F hF
  exact finite_hit_square_sum_le_of_counting_norm (codePathLaw d P) b hC hv F
    (hF.trans (by rw [hbD]; exact subset_union_left))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PositiveBarrierLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem positive_code_law_of_no_small_barrier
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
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
    (hno : ∀ R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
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
    prescribed_countable_law_of_no_small_barrier hcoarea hLusin hsard hsch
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


-- === MOD: OAI.Analysis.CircleDomains.Probability.RecursiveLawConstruction ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
public def endpointCodeData (base : PathCodeData Sphere Sphere) (p : Sphere)
    {flags : Set Sphere} {μ : ℕ → Measure C(PathTime, Sphere)}
    (R : PriorLawPresentation base.dust flags μ) (contours gates : ℕ → Set Sphere) :
    PathCodeData Sphere Sphere :=
  { base with
    target := p
    priorLaws := μ
    priorDeletions := R.priorDeletions
    flagDeletions := R.flagDeletions
    gateContours := contours
    gateSets := gates }
public def RecursiveCodeGeometry.of_presentation
    (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (he : ∀ y : base.physicalDomain, (base.domainEquiv y).val = π y.val)
    (p : Sphere) (hp : p ∈ base.dust)
    {flags : Set Sphere} {μ : ℕ → Measure C(PathTime, Sphere)}
    (R : PriorLawPresentation base.dust flags μ) (contours gates : ℕ → Set Sphere) :
    RecursiveCodeGeometry base π flags where
  data := endpointCodeData base p R contours gates
  physical_eq := rfl
  quotient_eq := rfl
  dust_eq := rfl
  anchor_eq := rfl
  levels_eq := rfl
  weights_eq := rfl
  domain_agrees := he
  target_dust := hp
  presentation := R
  prior_deletions_eq := rfl
  flag_deletions_eq := rfl
public def positiveRecursiveBudgets (ω : TupleType → ℝ≥0∞) (r : ℝ≥0) (hr : 0 < r) :
    RecursiveLawBudgets where
  occupationMass := densityMassBound sphericalArea (r : ℝ≥0∞)⁻¹
  tupleMass := densityMassBound (tupleReference ω) (r : ℝ≥0∞)⁻¹
  energy := (r : ℝ≥0∞)⁻¹
  visitConstant := (r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1
  occupationMass_finite := densityMassBound_lt_top sphericalArea
    (ENNReal.inv_lt_top.mpr (ENNReal.coe_pos.mpr hr))
  energy_finite := ENNReal.inv_lt_top.mpr (ENNReal.coe_pos.mpr hr)
  visitConstant_finite := ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hr.ne')), by simp⟩
public def RecursiveCodeLaw.of_positive_candidate
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {flags : Set Sphere}
    (G : RecursiveCodeGeometry base π flags) (ω : TupleType → ℝ≥0∞)
    (r : ℝ≥0) (hr : 0 < r) (ε : ℝ)
    (P : ProbabilityMeasure (BasePathCode G.data))
    (hP : CodeLawCandidate G.data (fun x : G.presentation.marks => x.val)
      sphericalArea (tupleReference ω)
      (densityMassBound sphericalArea (r : ℝ≥0∞)⁻¹)
      (densityMassBound (tupleReference ω) (r : ℝ≥0∞)⁻¹)
      (r : ℝ≥0∞)⁻¹ (((r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1) ^ 2) P)
    (hfinite : ∀ F : Finset G.data.dust,
      ∑ x ∈ F, pathHitReal (codePathLaw G.data P) x.val ^ 2 ≤
        (((r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1).toReal + ε) ^ 2)
    (hcount : {x : Sphere | x ∈ G.data.dust ∧
      0 < pathHitProbability (codePathLaw G.data P) x}.Countable) :
    RecursiveCodeLaw base π flags ω :=
  ⟨G, ⟨positiveRecursiveBudgets ω r hr, P, hP,
    ((r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1).toReal + ε, hfinite,
    by simpa only [pathHitProbability_codePathLaw] using hcount⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountablePriorRecursion ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
theorem exists_prior_compatible_family {I A : Type*} [LinearOrder I] [WellFoundedLT I]
    (P : ∀ i : I, (Iio i → A) → A → Prop)
    (hP : ∀ (i : I) (g : Iio i → A), ∃ a, P i g a) :
    ∃ f : I → A, ∀ i, P i (fun j => f j.val) (f i) := by
  let F (i : I) (g : ∀ j : I, j < i → A) : A :=
    Classical.choose (hP i (fun j => g j.val j.property))
  let f : I → A := WellFounded.fix wellFounded_lt F
  refine ⟨f, ?_⟩
  intro i
  have he : f i = F i (fun j _ => f j) := WellFounded.fix_eq wellFounded_lt F i
  rw [he]
  exact Classical.choose_spec (hP i (fun j => f j.val))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstUncountableRecursion ===
section
open Set Function Cardinal Ordinal
open scoped Cardinal Ordinal
noncomputable section
namespace CircleDomainRigidity
public abbrev FirstUncountable := (ω₁ : Ordinal.{0}).ToType
theorem firstUncountable_not_countable : ¬Countable FirstUncountable := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
  simp
public instance (i : FirstUncountable) : Countable (Iio i) := by
  let f : Iio i → i.toOrd.val.ToType := fun j =>
    Ordinal.ToType.mk ⟨j.val.toOrd.val, (Ordinal.ToType.mk.symm.lt_iff_lt).mpr j.property⟩
  have hf : Injective f := by
    intro j k h
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    exact congrArg (fun z : Iio i.toOrd.val => z.val) (Ordinal.ToType.mk.injective h)
  have hlt : i.toOrd.val.card < ℵ₁ := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]
    exact i.toOrd.property
  rw [← Cardinal.succ_aleph0] at hlt
  have : Countable i.toOrd.val.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact Order.le_of_lt_succ hlt
  exact Function.Injective.countable hf
theorem exists_injective_firstUncountable {X : Type} (S : Set X)
    (hS : ¬S.Countable) : ∃ f : FirstUncountable → X,
      Injective f ∧ range f ⊆ S := by
  have hc : ℵ₁ ≤ Cardinal.mk S := by
    rw [Cardinal.aleph_one_le_iff, Cardinal.aleph0_lt_mk_iff]
    exact not_countable_iff.mp (Set.countable_coe_iff.not.mpr hS)
  have hcard : Cardinal.mk FirstUncountable ≤ Cardinal.mk S := by
    simpa only [FirstUncountable, Cardinal.mk_toType, Ordinal.card_omega] using hc
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hcard
  exact ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective,
    by rintro x ⟨i, rfl⟩; exact (f i).property⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RecursiveLawSelection ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem exists_recursive_code_laws {I : Type*} [LinearOrder I] [WellFoundedLT I]
    [∀ i : I, Countable (Iio i)]
    (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (flags : Set Sphere) (ω : TupleType → ℝ≥0∞) (p : I → Sphere)
    (hfull : ∀ L : RecursiveCodeLaw base π flags ω,
      (support (priorHitMass (codePathLaw L.data L.law : Measure C(PathTime, Sphere)))).Countable)
    (hselect : ∀ (i : I) (μ : ℕ → Measure C(PathTime, Sphere)),
      (∀ n, IsFiniteMeasure (μ n)) →
      (∀ n, (support (priorHitMass (μ n))).Countable) →
      ∃ L : RecursiveCodeLaw base π flags ω,
        L.data.target = p i ∧ L.data.priorLaws = μ) :
    ∃ L : I → RecursiveCodeLaw base π flags ω,
      (∀ i, (L i).data.target = p i) ∧
      ∀ i j, i < j → ∃ n,
        (L j).data.priorLaws n = (codePathLaw (L i).data (L i).law : Measure C(PathTime, Sphere)) := by
  let P (i : I) (g : Iio i → RecursiveCodeLaw base π flags ω)
      (L : RecursiveCodeLaw base π flags ω) : Prop :=
    L.data.target = p i ∧ ∀ j : Iio i, ∃ n,
      L.data.priorLaws n = (codePathLaw (g j).data (g j).law : Measure C(PathTime, Sphere))
  have hP (i : I) (g : Iio i → RecursiveCodeLaw base π flags ω) : ∃ L, P i g L := by
    obtain ⟨μ, hmem, hμ⟩ := exists_countable_enumeration_with_default
      (fun j => (codePathLaw (g j).data (g j).law : Measure C(PathTime, Sphere))) 0
    have hc (n : ℕ) : (support (priorHitMass (μ n))).Countable := by
      rcases hμ n with hn | ⟨j, hn⟩
      · rw [hn]
        have hz : support (priorHitMass (0 : Measure C(PathTime, Sphere))) = ∅ := by
          ext x
          simp [priorHitMass, mem_support]
        rw [hz]
        exact countable_empty
      · rw [hn]
        exact hfull (g j)
    have hf (n : ℕ) : IsFiniteMeasure (μ n) := by
      rcases hμ n with hn | ⟨j, hn⟩
      · rw [hn]
        infer_instance
      · rw [hn]
        infer_instance
    obtain ⟨L, ht, hL⟩ := hselect i μ hf hc
    refine ⟨L, ht, ?_⟩
    intro j
    obtain ⟨n, hn⟩ := hmem j
    exact ⟨n, by rw [hL]; exact hn⟩
  obtain ⟨L, hL⟩ := exists_prior_compatible_family P hP
  exact ⟨L, fun i => (hL i).1, fun i j hij => (hL j).2 ⟨i, hij⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveEndpointCountability ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_endpoints_of_recursive_selection
    (hcross : UnitDiskAlternatingContinua)
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdisj : Disjoint base.quotientDomain base.dust) (hBU : base.dustᶜ ⊆ base.quotientDomain)
    (hB : IsClosed base.dust) (hTD : IsTotallyDisconnected base.dust)
    (hE : IsClosed base.anchor) (hEU : base.anchor ⊆ base.quotientDomain)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hbad : ∀ x ∈ base.physicalDomainᶜ, π x ∈ base.dust)
    (hinf : π OnePoint.infty ∉ base.dust)
    (flags : Set Sphere) (hflags : flags.Countable)
    (hH : ∀ i, IsClosed (base.levels i))
    (hweights : ∀ i, (∑' x, base.levelWeights i x ^ 2) < ∞)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ flags)
    (hcompat : OrderedLevelNullCompatibility base.levels (base.dust \ flags))
    (hunique : ∀ x ∈ base.dust \ flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (S : Set Sphere) (hS : S ⊆ base.dust \ {OnePoint.infty})
    (hselect : ∀ (p : Sphere), p ∈ S → ∀ (μ : ℕ → Measure C(PathTime, Sphere)),
      (∀ n, IsFiniteMeasure (μ n)) →
      (∀ n, (support (priorHitMass (μ n))).Countable) →
      ∃ L : RecursiveCodeLaw base π flags ω,
        L.data.target = p ∧ L.data.priorLaws = μ) : S.Countable := by
  by_contra hunc
  obtain ⟨p, hp, hpS⟩ := exists_injective_firstUncountable S hunc
  obtain ⟨L, htarget, hprior⟩ := exists_recursive_code_laws base π flags ω p
    (fun L => L.full_hit_support_countable hU hG hBU hdisj hπ hclosed hsurj hr)
    (fun i μ hf hμ => hselect (p i) (hpS (mem_range_self i)) μ hf hμ)
  have hc : Countable FirstUncountable := countable_recursive_code_laws
    hcross hcoarea hsard hsch base π hG hU hdisj hBU hB hTD hE hEU
    hπ hclosed hsurj hr hbad hinf flags hflags hH hweights hmarked hcompat hunique ω L
    (fun i => by rw [htarget i]; exact (hS (hpS (mem_range_self i))).2)
    (by intro i j hij; apply hp; simpa only [htarget] using hij) hprior
  exact firstUncountable_not_countable hc
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.UngatedCodes ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurableSet_endpointCode_of_vacuous_gates (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) [∀ i, SFinite (d.priorLaws i)]
    (hprior : ∀ i, (support (priorHitMass (d.priorLaws i))).Countable)
    (hlevel : ∀ i, (support (d.levelWeights i)).Countable)
    (hE : MeasurableSet d.anchor)
    (hgate : ∀ i, d.gateContours i ⊆ d.gateSets i)
    (dustMeasure : Measure X) [SFinite dustMeasure]
    {N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (hN : ∀ n l, MeasurableSet (N n l)) :
    MeasurableSet {Γ | EndpointCode d dustMeasure N Γ} := by
  have hg (γ : C(PathTime, X)) : GateRules d.gateContours d.gateSets γ :=
    fun i _ ht => hgate i ht
  have heq : {Γ | EndpointCode d dustMeasure N Γ} =
      {Γ | AllowedTaggedPath d dustMeasure N Γ} ∩
      {Γ : TaggedPath X | Γ.1 ⊥ ∈ d.anchor ∧ FirstArrival d.target Γ.1} := by
    ext Γ
    simp only [EndpointCode, mem_ofPred_eq, mem_inter_iff, hg, and_true]
  rw [heq]
  exact (measurableSet_allowedTaggedPath d hU hB hH hprior hlevel dustMeasure hN).inter
    (measurableSet_endpointCodes hE d.target)
theorem standardBorel_basePathCode_of_vacuous_gates [CompleteSpace X]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) [∀ i, SFinite (d.priorLaws i)]
    (hprior : ∀ i, (support (priorHitMass (d.priorLaws i))).Countable)
    (hlevel : ∀ i, (support (d.levelWeights i)).Countable)
    (hE : MeasurableSet d.anchor)
    (hgate : ∀ i, d.gateContours i ⊆ d.gateSets i) :
    StandardBorelSpace (BasePathCode d) :=
  (measurableSet_endpointCode_of_vacuous_gates d hU hB hH hprior hlevel hE hgate 0
    (fun _ _ => MeasurableSet.empty)).standardBorel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableUnavailableEndpoints ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_unavailable_endpoints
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀ i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
    (hweights : ∀ i, (∑' x, d.levelWeights i x ^ 2) < ∞)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable) (hflagsB : flags ⊆ d.dust)
    (hmarked : ∀ i, support (d.levelWeights i) ⊆ flags)
    (hcompat : OrderedLevelNullCompatibility d.levels (d.dust \ flags))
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
    (hno : ∀ p : P, ∀ R : CompatibleRealBarrier d π previous flags EStar
      (fun j => (D p j).region) (fun _ => ((0 : ℂ) : Sphere)) univ,
      β ≤ R.controlledSize) : P.Countable := by
  obtain ⟨r, hrpos, hrbound⟩ := exists_positive_barrier_duality_parameter C hβ
  have hH (i : ℕ) : IsClosed (d.levels i) := by
    rw [hlevels i]
    apply (isCompact_circleBandGraph (M := 1) (fun x _ => ?_)).isClosed.preimage continuous_swap
    rw [abs_of_nonneg ((previous i).quotient_unit x).1]
    exact ((previous i).quotient_unit x).2
  let : IsFiniteMeasure (tupleReference ω) := finite_tupleReference hωsum
  have hsmall : (P \ {OnePoint.infty}).Countable := by
    apply countable_endpoints_of_recursive_selection hcross hcoarea hsard hsch
      d π hG hU hdisj hBU hB hTD hE hEU hπ hclosed hsurj hr hbad hinfty
      flags hflags hH hweights hmarked hcompat hunique ω (P \ {OnePoint.infty})
      (fun _ hx => ⟨hPB hx.1, hx.2⟩)
    intro p hp μ hfinite hμ
    let p' : P := ⟨p, hp.1⟩
    let R := Classical.choice (nonempty_priorLawPresentation d.dust flags μ hflags hflagsB hμ)
    let G := RecursiveCodeGeometry.of_presentation d π he p (hPB hp.1) R
      (fun j => frontier (D p' j).region) (fun _ => d.quotientDomain)
    let e := G.data
    let prev : ℕ → PhysicalRealCoordinate e π := fun i => (previous i).rebase rfl rfl
    let : ∀ n, IsFiniteMeasure (e.priorLaws n) := hfinite
    let : Countable R.marks := R.marks_countable.to_subtype
    have hgate : ∀ i, e.gateContours i ⊆ e.gateSets i := by
      intro i
      exact (D p' i).frontier_region_subset_quotient d π hπ he
        ((D p' i).isOpen_region hπ hclosed hsurj hr)
    let : StandardBorelSpace (BasePathCode e) := standardBorel_basePathCode_of_vacuous_gates
      e hU hB hH hμ (fun i => hflags.mono (hmarked i)) hE.measurableSet hgate
    have hno' (Q : CompatibleRealBarrier e π prev flags EStar
        (fun j => (D p' j).region) (fun _ => ((0 : ℂ) : Sphere)) univ) :
        β ≤ Q.controlledSize := by
      have hb := hno p' (Q.rebase rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl))
      change β ≤ Q.controlledSize at hb
      exact hb
    obtain ⟨Q, hQ, htest, hcount⟩ := positive_code_law_of_no_small_barrier
      hcoarea hLusin hsard hsch e hU hG hdisj π hπ hclosed hsurj hr he
      hB hTD hBU hdense hinfty hbad hinf EStar hE hEU hEStar hEStarE hinfE
      p (hPB hp.1) (fun h => hinfty (h ▸ hPB hp.1)) (D p') (hnest p') (hshrink p')
      (hED p') (fun _ => ((0 : ℂ) : Sphere)) continuous_const
      univ univ isClosed_univ isOpen_univ (Subset.rfl) hfiber harcs prev hlevels
      (fun i => (hweights i).ne) hpoint flags hflags C hC hderiv rfl rfl
      (by ext i x; simp [e, G, RecursiveCodeGeometry.of_presentation, endpointCodeData])
      (fun x : R.marks => x.val) Subtype.val_injective
      (by rintro _ ⟨x, rfl⟩; exact R.marks_dust x.property)
      (hstandard e) hpath ω hω hωsum β hno' (hdual e) (hlift e)
      r hrpos hrbound hunique (by norm_num : (0 : ℝ) < 1)
    exact ⟨RecursiveCodeLaw.of_positive_candidate G ω r hrpos 1 Q hQ htest hcount, rfl, rfl⟩
  apply ((hsmall.insert OnePoint.infty)).mono
  intro p hp
  by_cases hi : p = OnePoint.infty
  · exact Or.inl hi
  · exact Or.inr ⟨hp, hi⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedRealFamily ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_selected_real_family
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) (EStar : Set Sphere)
    (A : ℕ → Set (GradedRealTest d π EStar)) (hzero : A 0 = ∅) (hone : A 1 = ∅)
    (hmono : Monotone A) (hsingle : ∀ n, (A (n + 1) \ A n).Subsingleton)
    (hnew : ∀ n b, b ∈ A (n + 1) \ A n → GradedRealTest.Allowed (A n) b) :
    ∃ c : ℕ → UngatedRealTest d π EStar, ∃ M : Set Sphere,
      M.Countable ∧ M ⊆ d.dust ∧ c 0 = UngatedRealTest.zeroTest d π EStar ∧
      (∀ i, (c i).exclusions ∩ d.dust ⊆ M) ∧
      (∀ b ∈ ⋃ n, A n, ∃ k, c k = b.toUngatedRealTest) ∧
      ∃ F : FiniteTransfer.CountableRealCoordinates d.physicalDomain π (fun x : M => x.val),
        F.source = d.quotientDomain ∧ F.NaturalCompatibility ∧
        (∀ k, F.coordinate k = (c k).coordinate.quotient ∧
          F.physical k = (c k).coordinate.physical) ∧
        ∀ k (x : M),
          F.lower k x = liminf (c k).coordinate.quotient (𝓝[d.quotientDomain] x.val) ∧
          F.upper k x = limsup (c k).coordinate.quotient (𝓝[d.quotientDomain] x.val) := by
  classical
  obtain ⟨q, hq, hpref⟩ := exists_ordered_selection_slots A hzero hmono hsingle
  let c (n : ℕ) : UngatedRealTest d π EStar :=
    (q n).elim (UngatedRealTest.zeroTest d π EStar) GradedRealTest.toUngatedRealTest
  have hc0 : c 0 = UngatedRealTest.zeroTest d π EStar := by
    cases h : q 0 with
    | none => simp [c, h]
    | some b =>
        have hb : b ∈ A 1 := ((hq 0 b).mp h).1
        rw [hone] at hb
        exact hb.elim
  let M : Set Sphere := (⋃ n, (c n).exclusions) ∩ d.dust
  have hMc : M.Countable := (countable_iUnion fun n => (c n).exclusions_countable).mono
    inter_subset_left
  have hMB : M ⊆ d.dust := inter_subset_right
  have hsupp (n : ℕ) (x : Sphere) (hx : x ∈ d.dust) (hw : (c n).weight x ≠ 0) : x ∈ M :=
    ⟨mem_iUnion.mpr ⟨n, (c n).weight_support hw⟩, hx⟩
  have hcompat (j n : ℕ) (labels : Fin n → ℕ) (hlt : ∀ i, labels i < j) :
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ M)
          (circleBandGraph d.quotientDomain (c j).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) labels) = 0 := by
    cases hj : q j with
    | none =>
        simpa only [c, hj, Option.elim_none, UngatedRealTest.zeroTest,
          PhysicalRealCoordinate.zero] using
          zero_coordinate_compatibility d.quotientDomain (d.dust \ M)
            (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) n labels
    | some b =>
        have hcj : c j = b.toUngatedRealTest := by simp [c, hj]
        have hb := hnew j b ((hq j b).mp hj)
        change b.toUngatedRealTest.CompatibleWith
          (insert (UngatedRealTest.zeroTest d π EStar)
            (GradedRealTest.toUngatedRealTest '' A j)) at hb
        have hprev (i : Fin n) : c (labels i) ∈
            insert (UngatedRealTest.zeroTest d π EStar)
              (GradedRealTest.toUngatedRealTest '' A j) := by
          cases hi : q (labels i) with
          | none => simp [c, hi]
          | some e =>
              have heA : e ∈ A j := (hpref j e).mpr ⟨labels i, hlt i, hi⟩
              exact Or.inr ⟨e, heA, by simp [c, hi]⟩
        have hz := hb.2 n (fun i => c (labels i)) hprev
        rw [UngatedRealTest.freeComponentFailure_congr_selected
          (d.dust \ b.exclusions) (circleBandGraph d.quotientDomain b.coordinate.quotient)
          (fun i : Fin n => circleBandGraph d.quotientDomain (c (labels i)).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient)
          id labels (fun _ => rfl)] at hz
        rw [hcj]
        apply measure_mono_null _ hz
        rintro _ ⟨⟨x, t, θ⟩, hx, rfl⟩
        refine ⟨(x, t, θ), ⟨⟨hx.1.1, ?_⟩, hx.2⟩, rfl⟩
        intro hxb
        apply hx.1.2
        exact ⟨mem_iUnion.mpr ⟨j, hcj.symm ▸ hxb⟩, hx.1.1⟩
  let F := realCoordinateFamily d hU hdense π he hB (fun n => (c n).coordinate) M hMB
    (fun n => (c n).weight) (fun n => (c n).weight_finite) hsupp
    (fun n => (c n).band_bound) hcompat
  have hFcompat : F.NaturalCompatibility := realCoordinateFamily_naturalCompatibility
    d hU hdense π he hB (fun n => (c n).coordinate) M hMB
      (fun n => (c n).weight) (fun n => (c n).weight_finite) hsupp
      (fun n => (c n).band_bound) hcompat
  refine ⟨c, M, hMc, hMB, hc0, ?_, ?_, F, rfl, hFcompat,
    (fun _ => ⟨rfl, rfl⟩), ?_⟩
  · intro i x hx
    exact ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩
  · intro b hb
    obtain ⟨m, hm⟩ := mem_iUnion.mp hb
    obtain ⟨k, _, hk⟩ := (hpref m b).mp hm
    exact ⟨k, by simp [c, hk]⟩
  · intro k x
    exact ⟨rfl, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableUncoveredTestEnds ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
public def uncoveredTestEnds {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {EStar : Set Sphere} (A : Set (GradedRealTest d π EStar)) (k : ℕ) : Set Sphere :=
  {p | p ∈ d.dust ∧ ∀ b ∈ A, b.grade = k → p ∉ b.region}
theorem countable_uncovered_test_endpoints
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
    (hcover : ∀ b, GradedRealTest.Allowed A b → ∀ x ∈ b.toUngatedRealTest.openEnds,
      ∃ a ∈ A, a.grade = b.grade ∧ x ∈ a.toUngatedRealTest.openEnds)
    (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere)
    (hMc : M.Countable) (hMB : M ⊆ d.dust)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (hselected : ∀ a ∈ insert (UngatedRealTest.zeroTest d π EStar)
      (GradedRealTest.toUngatedRealTest '' A), ∃ i, c i = a)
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
  obtain ⟨b, hb, hbk, hbreg⟩ := GradedRealTest.exists_allowed_of_small_barrier
    c M hM A hselected (fun n => (D p n).isOpen_region hπ hclosed hsurj hr) R k hsmall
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


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableSmallRealTests ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_countable_small_real_tests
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
    (hBimage : d.dust = π '' d.physicalDomainᶜ)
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
    : ∃ (A : Set (GradedRealTest d π EStar)) (c : ℕ → UngatedRealTest d π EStar)
        (M : Set Sphere), M.Countable ∧ M ⊆ d.dust ∧ c 0 = UngatedRealTest.zeroTest d π EStar ∧
      (∀ i, (c i).exclusions ∩ d.dust ⊆ M) ∧
      (∀ b ∈ A, ∃ i, c i = b.toUngatedRealTest) ∧
      OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M) ∧
      ∀ p ∈ d.dust \ M, ∀ k, ∃ b ∈ A, b.grade = k ∧ p ∈ b.region := by
  classical
  obtain ⟨A, hzero, hone, hmono, hsingle, hnew, _, hcover⟩ :=
    GradedRealTest.exists_delayed_countable_selection (d := d) (π := π) (EStar := EStar)
  obtain ⟨c, M, hMc, hMB, hc0, hM, hselected, F, hsource, hFcompat, hcoordinate, _⟩ :=
    exists_selected_real_family d hU hdense π he hBimage EStar A hzero hone hmono hsingle hnew
  have hselected' : ∀ a ∈ insert (UngatedRealTest.zeroTest d π EStar)
      (GradedRealTest.toUngatedRealTest '' (⋃ n, A n)), ∃ i, c i = a := by
    intro a ha
    rcases ha with ha | ⟨b, hb, rfl⟩
    · exact ⟨0, hc0.trans ha.symm⟩
    · exact hselected b hb
  have hcompat := realTestLevelData.compatibility c hBimage F hFcompat hsource
    (fun i => (hcoordinate i).1)
  have hcount (k : ℕ) : (uncoveredTestEnds (⋃ n, A n) k).Countable := by
    apply countable_uncovered_test_endpoints hcross hcoarea hLusin hsard hsch
      d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad hinf
      EStar hE hEU hEStar hEStarE hinfE (uncoveredTestEnds (⋃ n, A n) k)
      (fun _ hp => hp.1) (fun p => D ⟨p.val, p.property.1⟩)
      (fun p => hnest ⟨p.val, p.property.1⟩)
      (fun p => hshrink ⟨p.val, p.property.1⟩)
      (fun p => hED ⟨p.val, p.property.1⟩) hfiber harcs
      (⋃ n, A n) k (fun _ hp => hp) hcover c M hMc hMB hM hselected' hcompat
      C hC hderiv hstandard hpath ω hω hωsum hdual hlift
  let N : Set Sphere := M ∪ ⋃ k, uncoveredTestEnds (⋃ n, A n) k
  have hMN : M ⊆ N := subset_union_left
  have hNB : N ⊆ d.dust := by
    intro p hp
    rcases hp with hp | hp
    · exact hMB hp
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hp
      exact hk.1
  refine ⟨⋃ n, A n, c, N, hMc.union (countable_iUnion hcount), hNB, hc0,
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


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleBranchEnergy ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem circleBranch_mem_Ico {X : Type*} (f : X → UnitAddCircle) (a : ℝ) (x : X) :
    circleBranch f a x ∈ Ico a (a + 1) := (AddCircle.equivIco 1 a (f x)).property
theorem circleBranch_abs_le {X : Type*} (f : X → UnitAddCircle) (a : ℝ) (x : X) :
    |circleBranch f a x| ≤ |a| + 1 := by
  have h := circleBranch_mem_Ico f a x
  have ha := neg_abs_le a
  have ha' := le_abs_self a
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
theorem continuousOn_circleBranch {X : Type*} [TopologicalSpace X]
    {f : X → UnitAddCircle} {U : Set X} (hf : ContinuousOn f U) (a : ℝ)
    (hcut : ∀ x ∈ U, f x ≠ (a : UnitAddCircle)) :
    ContinuousOn (circleBranch f a) U := by
  intro x hx
  exact continuous_subtype_val.continuousAt.comp_continuousWithinAt
    ((AddCircle.continuousAt_equivIco 1 a (hcut x hx)).comp_continuousWithinAt (hf x hx))
theorem smooth_circleBranch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} (hf : SmoothCircleOn f U)
    (a : ℝ) {A : Set E} (hA : A ⊆ U)
    (hcut : ∀ x ∈ A, f x ≠ (a : UnitAddCircle)) :
    ContDiffOn ℝ ∞ (circleBranch f a) A :=
  fun x hx => (hf x (hA hx) a (hcut x hx)).contDiffWithinAt
theorem fderiv_circleBranch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} (hf : SmoothCircleOn f U)
    (a : ℝ) {x : E} (hx : x ∈ U) (hcut : f x ≠ (a : UnitAddCircle)) :
    fderiv ℝ (circleBranch f a) x = circleFDeriv f x := by
  have hb := (hf x hx a hcut).continuousAt
  have hc : ContinuousAt f x := by
    have hp := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hb
    change ContinuousAt (fun y => (circleBranch f a y : UnitAddCircle)) x at hp
    exact hp.congr (Eventually.of_forall (coe_circleBranch f a))
  exact (circleFDeriv_eq_lift hc hb (Eventually.of_forall (coe_circleBranch f a))).symm
theorem circleBranch_energy_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {f : E → UnitAddCircle} {U A : Set E} (hf : SmoothCircleOn f U)
    (a : ℝ) (hAm : MeasurableSet A) (hA : A ⊆ U)
    (hcut : ∀ x ∈ A, f x ≠ (a : UnitAddCircle))
    (μ : Measure E) :
    (∫⁻ x in A, ENNReal.ofReal ‖fderiv ℝ (circleBranch f a) x‖ ^ 2 ∂μ) ≤
      ∫⁻ x in U, ENNReal.ofReal ‖circleFDeriv f x‖ ^ 2 ∂μ := by
  calc
    _ = ∫⁻ x in A, ENNReal.ofReal ‖circleFDeriv f x‖ ^ 2 ∂μ := by
      apply setLIntegral_congr_fun hAm
      intro x hx
      dsimp only
      rw [fderiv_circleBranch hf a (hA hx) (hcut x hx)]
    _ ≤ _ := lintegral_mono_set hA
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleWeightedCoarea ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem ae_finite_spherical_circle_weighted_levels
    (hcoarea : WeightedPlanarScalarCoarea)
    {D : Set ℂ} (hD : IsOpen D) {u : ℂ → UnitAddCircle} (hu : SmoothCircleOn u D)
    (henergy : (∫⁻ z in D, ENNReal.ofReal ‖circleFDeriv u z‖ ^ 2) < ∞)
    (A : UnitAddCircle → Set Sphere)
    (hA : ∀ θ, ((↑) : ℂ → Sphere) ⁻¹' A θ ⊆ D ∩ {z | u z = θ})
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hg2 : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ p in A θ, g p ∂(μH[1] : Measure Sphere)) < ∞ := by
  let O (a : ℝ) := D ∩ u ⁻¹' ({(a : UnitAddCircle)}ᶜ)
  let S (a : ℝ) (θ : UnitAddCircle) : Set Sphere :=
    ((↑) : ℂ → Sphere) '' (O a ∩ {z | (circleBranch u a z : UnitAddCircle) = θ})
  have hO (a : ℝ) : IsOpen (O a) :=
    hu.continuousOn.isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  have hcut (a : ℝ) : ∀ z ∈ O a, u z ≠ (a : UnitAddCircle) := fun _ hz => hz.2
  have hs (a : ℝ) : ContDiffOn ℝ 1 (circleBranch u a) (O a) :=
    (smooth_circleBranch hu a inter_subset_left (hcut a)).of_le (by simp)
  have he (a : ℝ) : (∫⁻ z in O a, ENNReal.ofReal (‖fderiv ℝ (circleBranch u a) z‖ ^ 2)) < ∞ := by
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
    exact (circleBranch_energy_le hu a (hO a).measurableSet inter_subset_left (hcut a) volume).trans_lt henergy
  have hpre (a : ℝ) (θ : UnitAddCircle) : ((↑) : ℂ → Sphere) ⁻¹' S a θ =
      O a ∩ {z | (circleBranch u a z : UnitAddCircle) = θ} :=
    Set.preimage_image_eq _ OnePoint.coe_injective
  obtain ⟨C, hC, hderiv⟩ := finite_sphere_chart_derivative_decay
  have hfinite (a : ℝ) := ae_finite_spherical_weighted_levels hcoarea hC hderiv
    (hO a) (hs a) (he a) (S a) (hpre a) g hg hg2
  have hneq : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro h
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    have hh : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hh).mp h
    norm_num at heq
  have hsub (θ : UnitAddCircle) : A θ ⊆ S 0 θ ∪ S (1 / 2) θ ∪ {OnePoint.infty} := by
    intro p hp
    cases p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      have hz : z ∈ D ∧ u z = θ := hA θ hp
      by_cases h0 : u z ≠ (0 : UnitAddCircle)
      · exact Or.inl (Or.inl ⟨z, ⟨⟨hz.1, h0⟩, by simpa only [Set.mem_ofPred_eq, coe_circleBranch] using hz.2⟩, rfl⟩)
      · have hh : u z ≠ ((1 / 2 : ℝ) : UnitAddCircle) :=
          fun h => hneq ((not_not.mp h0).symm.trans h)
        exact Or.inl (Or.inr ⟨z, ⟨⟨hz.1, hh⟩, by simpa only [Set.mem_ofPred_eq, coe_circleBranch] using hz.2⟩, rfl⟩)
  filter_upwards [hfinite 0, hfinite (1 / 2)] with θ h0 hh
  apply lt_of_le_of_lt (lintegral_mono_set (hsub θ))
  apply lt_of_le_of_lt (lintegral_union_le g _ _)
  let := Measure.nullSingletonClass_hausdorff Sphere (by norm_num : (0 : ℝ) < 1)
  have hz : (∫⁻ p in ({OnePoint.infty} : Set Sphere), g p ∂(μH[1] : Measure Sphere)) = 0 := by
    simp
  rw [hz, add_zero]
  exact (lintegral_union_le g _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h0, hh⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PeriodicFilling ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def CircleLiftCover {X : Type*} (f : X → UnitAddCircle) :=
  {p : X × ℝ // (p.2 : UnitAddCircle) = f p.1}
public instance {X : Type*} [TopologicalSpace X] (f : X → UnitAddCircle) :
    TopologicalSpace (CircleLiftCover f) :=
  inferInstanceAs (TopologicalSpace {p : X × ℝ // (p.2 : UnitAddCircle) = f p.1})
public def CircleLiftCover.base {X : Type*} {f : X → UnitAddCircle}
    (p : CircleLiftCover f) : X := p.1.1
public def CircleLiftCover.height {X : Type*} {f : X → UnitAddCircle}
    (p : CircleLiftCover f) : ℝ := p.1.2
@[simp] theorem CircleLiftCover.height_projects {X : Type*} {f : X → UnitAddCircle}
    (p : CircleLiftCover f) : (p.height : UnitAddCircle) = f p.base := p.2
public def CircleLiftCover.translate {X : Type*} {f : X → UnitAddCircle}
    (m : ℤ) (p : CircleLiftCover f) : CircleLiftCover f :=
  ⟨(p.base, p.height + (m : ℝ)), ((addCircle_eq_iff_exists_int 1 _ _).mpr
    ⟨m, by simp only [mul_one]⟩).trans p.height_projects⟩
@[simp] theorem CircleLiftCover.base_translate {X : Type*} {f : X → UnitAddCircle}
    (m : ℤ) (p : CircleLiftCover f) : (p.translate m).base = p.base := rfl
@[simp] theorem CircleLiftCover.height_translate {X : Type*} {f : X → UnitAddCircle}
    (m : ℤ) (p : CircleLiftCover f) : (p.translate m).height = p.height + (m : ℝ) := rfl
@[simp] theorem CircleLiftCover.translate_zero {X : Type*} {f : X → UnitAddCircle}
    (p : CircleLiftCover f) : p.translate 0 = p := by
  apply Subtype.ext
  simp only [CircleLiftCover.translate, CircleLiftCover.base, CircleLiftCover.height,
    Int.cast_zero, add_zero]
theorem CircleLiftCover.translate_add {X : Type*} {f : X → UnitAddCircle}
    (m n : ℤ) (p : CircleLiftCover f) : (p.translate m).translate n = p.translate (m + n) := by
  apply Subtype.ext
  simp only [CircleLiftCover.translate, CircleLiftCover.base, CircleLiftCover.height,
    Int.cast_add, add_assoc]
theorem CircleLiftCover.continuous_base {X : Type*} [TopologicalSpace X]
    (f : X → UnitAddCircle) : Continuous (CircleLiftCover.base (f := f)) :=
  continuous_fst.comp continuous_subtype_val
theorem CircleLiftCover.continuous_height {X : Type*} [TopologicalSpace X]
    (f : X → UnitAddCircle) : Continuous (CircleLiftCover.height (f := f)) :=
  continuous_snd.comp continuous_subtype_val
theorem CircleLiftCover.continuous_translate {X : Type*} [TopologicalSpace X]
    (f : X → UnitAddCircle) (m : ℤ) :
    Continuous (fun p : CircleLiftCover f => p.translate m) := by
  apply Continuous.subtype_mk
  exact (CircleLiftCover.continuous_base f).prodMk
    ((CircleLiftCover.continuous_height f).add_const (m : ℝ))
public def CircleLiftCover.cutoffLift {X : Type*} {f : X → UnitAddCircle}
    (χ : X → ℝ) (P : ℝ → ℝ) (hP : ∀ r, P (r + 1) = P r + 1)
    (p : CircleLiftCover f) : CircleLiftCover (circleCutoff f χ P) :=
  ⟨(p.base, p.height + χ p.base * (P p.height - p.height)),
    (circleCutoff_eq_lift f χ hP (u := fun _ => p.height) p.height_projects).symm⟩
@[simp] theorem CircleLiftCover.base_cutoffLift {X : Type*} {f : X → UnitAddCircle}
    (χ : X → ℝ) (P : ℝ → ℝ) (hP : ∀ r, P (r + 1) = P r + 1)
    (p : CircleLiftCover f) : (p.cutoffLift χ P hP).base = p.base := rfl
theorem CircleLiftCover.cutoffLift_translate {X : Type*} {f : X → UnitAddCircle}
    (χ : X → ℝ) (P : ℝ → ℝ) (hP : ∀ r, P (r + 1) = P r + 1)
    (p : CircleLiftCover f) (m : ℤ) :
    (p.translate m).cutoffLift χ P hP = (p.cutoffLift χ P hP).translate m := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change p.height + (m : ℝ) + χ p.base *
        (P (p.height + (m : ℝ)) - (p.height + (m : ℝ))) =
      p.height + χ p.base * (P p.height - p.height) + (m : ℝ)
    rw [map_add_int_of_add_one hP]
    ring
theorem CircleLiftCover.continuous_cutoffLift {X : Type*} [TopologicalSpace X]
    {f : X → UnitAddCircle} (χ : X → ℝ) (P : ℝ → ℝ)
    (hP : ∀ r, P (r + 1) = P r + 1) (hχ : Continuous χ) (hPc : Continuous P) :
    Continuous (fun p : CircleLiftCover f => p.cutoffLift χ P hP) := by
  apply Continuous.subtype_mk
  exact (CircleLiftCover.continuous_base f).prodMk ((CircleLiftCover.continuous_height f).add
    ((hχ.comp (CircleLiftCover.continuous_base f)).mul
      ((hPc.comp (CircleLiftCover.continuous_height f)).sub (CircleLiftCover.continuous_height f))))
public def fillingCorrection {X I : Type*} (D : I → Set X) (u g : I → X → ℝ) : X → ℝ :=
  patchOpenRegions D (fun i x => g i x - u i x) (fun _ => 0)
public def periodicFilledValue {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ) (p : CircleLiftCover f) : ℝ :=
  p.height + fillingCorrection D u g p.base
theorem periodicFilledValue_translate {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ) (p : CircleLiftCover f) (m : ℤ) :
    periodicFilledValue f D u g (p.translate m) =
      periodicFilledValue f D u g p + (m : ℝ) := by
  simp only [periodicFilledValue, CircleLiftCover.height_translate,
    CircleLiftCover.base_translate]
  ring
theorem periodicCutoffFilledValue_translate {X I : Type*} (f : X → UnitAddCircle)
    (χ : X → ℝ) (P : ℝ → ℝ) (hP : ∀ r, P (r + 1) = P r + 1)
    (D : I → Set X) (u g : I → X → ℝ) (p : CircleLiftCover f) (m : ℤ) :
    periodicFilledValue (circleCutoff f χ P) D u g ((p.translate m).cutoffLift χ P hP) =
      periodicFilledValue (circleCutoff f χ P) D u g (p.cutoffLift χ P hP) + (m : ℝ) := by
  rw [CircleLiftCover.cutoffLift_translate, periodicFilledValue_translate]
theorem periodicFilledValue_inside {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ) (hdisj : Pairwise (Disjoint on D))
    {i : I} {p : CircleLiftCover f} (hp : p.base ∈ D i) :
    periodicFilledValue f D u g p = g i p.base + (p.height - u i p.base) := by
  rw [periodicFilledValue, fillingCorrection,
    patchOpenRegions_eq_of_mem D _ _ hdisj hp]
  ring
theorem periodicFilledValue_outside {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ) {p : CircleLiftCover f}
    (hp : ∀ i, p.base ∉ D i) : periodicFilledValue f D u g p = p.height := by
  rw [periodicFilledValue, fillingCorrection,
    patchOpenRegions_eq_of_notMem D _ _ hp, add_zero]
theorem periodicFilledValue_inside_integer {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ) (hdisj : Pairwise (Disjoint on D))
    (hu : ∀ i x, x ∈ D i → (u i x : UnitAddCircle) = f x)
    {i : I} {p : CircleLiftCover f} (hp : p.base ∈ D i) :
    ∃ m : ℤ, periodicFilledValue f D u g p = g i p.base + (m : ℝ) := by
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 p.height (u i p.base)).mp
    (p.height_projects.trans (hu i p.base hp).symm)
  refine ⟨m, ?_⟩
  rw [periodicFilledValue_inside f D u g hdisj hp]
  linarith [hm]
theorem periodicFilledValue_projects {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ) (hdisj : Pairwise (Disjoint on D))
    (hu : ∀ i x, x ∈ D i → (u i x : UnitAddCircle) = f x)
    (p : CircleLiftCover f) :
    (periodicFilledValue f D u g p : UnitAddCircle) =
      patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) f p.base := by
  by_cases hp : ∃ i, p.base ∈ D i
  · obtain ⟨i, hi⟩ := hp
    rw [patchOpenRegions_eq_of_mem D _ _ hdisj hi]
    obtain ⟨m, hm⟩ := periodicFilledValue_inside_integer f D u g hdisj hu hi
    apply (addCircle_eq_iff_exists_int 1 _ _).mpr
    exact ⟨m, by simpa only [mul_one] using hm⟩
  · rw [periodicFilledValue_outside f D u g (not_exists.mp hp),
      patchOpenRegions_eq_of_notMem D _ _ (not_exists.mp hp)]
    exact p.height_projects
theorem periodicCutoffFilledValue_projects {X I : Type*} (f : X → UnitAddCircle)
    (χ : X → ℝ) (P : ℝ → ℝ) (hP : ∀ r, P (r + 1) = P r + 1)
    (D : I → Set X) (u g : I → X → ℝ) (hdisj : Pairwise (Disjoint on D))
    (hu : ∀ i x, x ∈ D i → (u i x : UnitAddCircle) = f x) (p : CircleLiftCover f) :
    (periodicFilledValue (circleCutoff f χ P) D
      (fun i => cutoffStaircase (u i) χ P) g (p.cutoffLift χ P hP) : UnitAddCircle) =
      patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) (circleCutoff f χ P) p.base := by
  apply periodicFilledValue_projects _ _ _ _ hdisj
  intro i x hx
  exact (circleCutoff_eq_lift f χ hP (hu i x hx)).symm
theorem contDiff_fillingCorrection
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (D : I → Set E) (hD : ∀ i, IsOpen (D i)) (hdisj : Pairwise (Disjoint on D))
    (u g : I → E → ℝ) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (D i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (D i))
    (hagree : ∀ i x, x ∈ frontier (D i) → g i =ᶠ[𝓝 x] u i) :
    ContDiff ℝ ∞ (fillingCorrection D u g) := by
  rw [← contDiffOn_univ]
  apply contDiffOn_patchOpenRegions D _ _ hD hdisj
  · intro x _ _
    exact contDiffAt_const
  · intro i x hx
    exact ((hg i).sub (hu i)).contDiffAt ((hD i).mem_nhds hx.2)
  · intro i x hx
    exact (hagree i x hx.2).mono (fun y hy => sub_eq_zero.mpr hy)
theorem eventually_filledBranch_eq_add_int
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → Set E) (hD : ∀ i, IsOpen (D i)) (hdisj : Pairwise (Disjoint on D))
    (u g : I → E → ℝ) {v : E → ℝ} {i : I} {x : E} (hx : x ∈ D i)
    (hv : ContinuousAt v x) (hu : ContinuousAt (u i) x)
    (hproj : (fun y => (v y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (u i y : UnitAddCircle)) :
    ∃ m : ℤ, (fun y => v y + fillingCorrection D u g y) =ᶠ[𝓝 x]
      fun y => g i y + (m : ℝ) := by
  obtain ⟨m, hm⟩ := eventually_lifts_differ_by_integer hv hu hproj
  refine ⟨m, ?_⟩
  filter_upwards [hm, (hD i).mem_nhds hx] with y hy hyD
  rw [fillingCorrection, patchOpenRegions_eq_of_mem D _ _ hdisj hyD, hy]
  ring
theorem fderiv_filledBranch_inside
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → Set E) (hD : ∀ i, IsOpen (D i)) (hdisj : Pairwise (Disjoint on D))
    (u g : I → E → ℝ) {v : E → ℝ} {i : I} {x : E} (hx : x ∈ D i)
    (hv : ContinuousAt v x) (hu : ContinuousAt (u i) x)
    (hproj : (fun y => (v y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (u i y : UnitAddCircle)) :
    fderiv ℝ (fun y => v y + fillingCorrection D u g y) x = fderiv ℝ (g i) x := by
  obtain ⟨m, hm⟩ := eventually_filledBranch_eq_add_int D hD hdisj u g hx hv hu hproj
  rw [hm.fderiv_eq (𝕜 := ℝ), fderiv_add_const]
theorem planarGradient_filledBranch_inside
    {I : Type*} (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on D)) (u g : I → (ℝ × ℝ) → ℝ)
    {v : (ℝ × ℝ) → ℝ} {i : I} {x : ℝ × ℝ} (hx : x ∈ D i)
    (hv : ContinuousAt v x) (hu : ContinuousAt (u i) x)
    (hproj : (fun y => (v y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (u i y : UnitAddCircle)) :
    planarGradient (fun y => v y + fillingCorrection D u g y) x = planarGradient (g i) x := by
  simp only [planarGradient, fderiv_filledBranch_inside D hD hdisj u g hx hv hu hproj]
theorem wedge_filledBranches_inside
    {I : Type*} (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on D)) (u g u' g' : I → (ℝ × ℝ) → ℝ)
    {v w : (ℝ × ℝ) → ℝ} {i : I} {x : ℝ × ℝ} (hx : x ∈ D i)
    (hv : ContinuousAt v x) (hw : ContinuousAt w x)
    (hu : ContinuousAt (u i) x) (hu' : ContinuousAt (u' i) x)
    (hvproj : (fun y => (v y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (u i y : UnitAddCircle))
    (hwproj : (fun y => (w y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (u' i y : UnitAddCircle)) :
    planarWedge (planarGradient (fun y => v y + fillingCorrection D u g y) x)
      (planarGradient (fun y => w y + fillingCorrection D u' g' y) x) =
        planarWedge (planarGradient (g i) x) (planarGradient (g' i) x) := by
  rw [planarGradient_filledBranch_inside D hD hdisj u g hx hv hu hvproj,
    planarGradient_filledBranch_inside D hD hdisj u' g' hx hw hu' hwproj]
theorem periodicFilledValue_circuit_increment {X I : Type*} (f : X → UnitAddCircle)
    (D : I → Set X) (u g : I → X → ℝ)
    (γ : unitInterval → CircleLiftCover f) (m : ℤ)
    (hγ : γ 1 = (γ 0).translate m) :
    periodicFilledValue f D u g (γ 1) - periodicFilledValue f D u g (γ 0) = (m : ℝ) := by
  rw [hγ, periodicFilledValue_translate]
  ring
theorem isLocallyConstant_real_lift_difference
    {X : Type*} [TopologicalSpace X] {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hproj : ∀ x, (u x : UnitAddCircle) = (v x : UnitAddCircle)) :
    IsLocallyConstant (fun x => u x - v x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨m, hm⟩ := eventually_lifts_differ_by_integer (x := x) hu.continuousAt hv.continuousAt
    (Filter.Eventually.of_forall hproj)
  have hmx := hm.self_of_nhds
  exact hm.mono (fun y hy => by linarith)
theorem real_lift_path_increment_eq (u v : C(unitInterval, ℝ))
    (hproj : ∀ t, (u t : UnitAddCircle) = (v t : UnitAddCircle)) :
    u 1 - u 0 = v 1 - v 0 := by
  have h := IsLocallyConstant.apply_eq_of_preconnectedSpace
    (isLocallyConstant_real_lift_difference u.continuous v.continuous hproj) (1 : unitInterval) 0
  linarith
public def realCirclePathLift (γ : C(unitInterval, UnitAddCircle)) : C(unitInterval, ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ (circleRepresentative (γ 0))
    (coe_circleRepresentative (γ 0)).symm
theorem realCirclePathLift_projects (γ : C(unitInterval, UnitAddCircle)) (t : unitInterval) :
    (realCirclePathLift γ t : UnitAddCircle) = γ t :=
  congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts γ
    (circleRepresentative (γ 0)) (coe_circleRepresentative (γ 0)).symm) t
public def circlePathIncrement (γ : C(unitInterval, UnitAddCircle)) : ℝ :=
  realCirclePathLift γ 1 - realCirclePathLift γ 0
theorem circlePathIncrement_eq_lift (γ : C(unitInterval, UnitAddCircle))
    (u : C(unitInterval, ℝ)) (hu : ∀ t, (u t : UnitAddCircle) = γ t) :
    circlePathIncrement γ = u 1 - u 0 := by
  apply real_lift_path_increment_eq
  intro t
  exact (realCirclePathLift_projects γ t).trans (hu t).symm
theorem circlePathIncrement_integer (γ : C(unitInterval, UnitAddCircle))
    (hloop : γ 1 = γ 0) : ∃ m : ℤ, circlePathIncrement γ = (m : ℝ) := by
  have heq : (realCirclePathLift γ 1 : UnitAddCircle) =
      (realCirclePathLift γ 0 : UnitAddCircle) :=
    (realCirclePathLift_projects γ 1).trans (hloop.trans (realCirclePathLift_projects γ 0).symm)
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 _ _).mp heq
  refine ⟨m, ?_⟩
  dsimp [circlePathIncrement]
  linarith
theorem circlePathIncrement_zero_of_closed_lift (γ : C(unitInterval, UnitAddCircle))
    (u : C(unitInterval, ℝ)) (hu : ∀ t, (u t : UnitAddCircle) = γ t)
    (hclosed : u 1 = u 0) : circlePathIncrement γ = 0 := by
  rw [circlePathIncrement_eq_lift γ u hu, hclosed, sub_self]
theorem circlePathIncrement_zero_of_branch
    {X : Type*} [TopologicalSpace X] (c : C(unitInterval, X)) (hc : c 1 = c 0)
    {O : Set X} (u : X → ℝ) (hu : ContinuousOn u O) (hO : ∀ t, c t ∈ O)
    (γ : C(unitInterval, UnitAddCircle)) (hproj : ∀ t, (u (c t) : UnitAddCircle) = γ t) :
    circlePathIncrement γ = 0 := by
  let v : C(unitInterval, ℝ) := ⟨u ∘ c, hu.comp_continuous c.continuous hO⟩
  apply circlePathIncrement_zero_of_closed_lift γ v hproj
  exact congrArg u hc
theorem circlePathIncrement_eq_integral_deriv (γ : C(unitInterval, UnitAddCircle))
    (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (uIcc (0 : ℝ) 1))
    (hproj : ∀ t : unitInterval, (u t : UnitAddCircle) = γ t) :
    circlePathIncrement γ = ∫ t in (0 : ℝ)..1, deriv u t := by
  let v : C(unitInterval, ℝ) := ⟨fun t => u t,
    hu.continuousOn.comp_continuous continuous_subtype_val
      (fun t => by simpa only [uIcc_of_le zero_le_one] using t.property)⟩
  rw [intervalIntegral.integral_deriv_of_contDiffOn_uIcc hu]
  exact circlePathIncrement_eq_lift γ v hproj
theorem exists_filled_circle_circuit_with_increment
    {X I : Type*} [TopologicalSpace X]
    (f : X → UnitAddCircle) (D : I → Set X) (u g : I → X → ℝ)
    (hdisj : Pairwise (Disjoint on D))
    (hu : ∀ i x, x ∈ D i → (u i x : UnitAddCircle) = f x)
    (hcorr : Continuous (fillingCorrection D u g))
    (c : C(unitInterval, CircleLiftCover f)) (m : ℤ)
    (hc : c 1 = (c 0).translate m) :
    ∃ γ : C(unitInterval, UnitAddCircle),
      (∀ t, γ t = patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) f (c t).base) ∧
      γ 1 = γ 0 ∧ circlePathIncrement γ = (m : ℝ) := by
  let v : C(unitInterval, ℝ) :=
    ⟨fun t => periodicFilledValue f D u g (c t),
      ((CircleLiftCover.continuous_height f).comp c.continuous).add
        (hcorr.comp ((CircleLiftCover.continuous_base f).comp c.continuous))⟩
  let γ : C(unitInterval, UnitAddCircle) :=
    ⟨fun t => (v t : UnitAddCircle), (AddCircle.continuous_mk' (1 : ℝ)).comp v.continuous⟩
  have hv : v 1 - v 0 = (m : ℝ) := periodicFilledValue_circuit_increment f D u g c m hc
  refine ⟨γ, fun t => periodicFilledValue_projects f D u g hdisj hu (c t), ?_, ?_⟩
  · apply (addCircle_eq_iff_exists_int 1 _ _).mpr
    exact ⟨m, by linarith⟩
  · rw [circlePathIncrement_eq_lift γ v (fun _ => rfl)]
    exact hv
theorem exists_cutoff_filled_circle_circuit_with_increment
    {X I : Type*} [TopologicalSpace X]
    (f : X → UnitAddCircle) (χ : X → ℝ) (P : ℝ → ℝ)
    (hP : ∀ r, P (r + 1) = P r + 1) (hχ : Continuous χ) (hPc : Continuous P)
    (D : I → Set X) (u g : I → X → ℝ) (hdisj : Pairwise (Disjoint on D))
    (hu : ∀ i x, x ∈ D i → (u i x : UnitAddCircle) = f x)
    (hcorr : Continuous (fillingCorrection D (fun i => cutoffStaircase (u i) χ P) g))
    (c : C(unitInterval, CircleLiftCover f)) (m : ℤ)
    (hc : c 1 = (c 0).translate m) :
    ∃ γ : C(unitInterval, UnitAddCircle),
      (∀ t, γ t = patchOpenRegions D (fun i x => (g i x : UnitAddCircle))
        (circleCutoff f χ P) (c t).base) ∧
      γ 1 = γ 0 ∧ circlePathIncrement γ = (m : ℝ) := by
  let c' : C(unitInterval, CircleLiftCover (circleCutoff f χ P)) :=
    ⟨fun t => (c t).cutoffLift χ P hP,
      (CircleLiftCover.continuous_cutoffLift χ P hP hχ hPc).comp c.continuous⟩
  have hend : c' 1 = (c' 0).translate m := by
    change (c 1).cutoffLift χ P hP = ((c 0).cutoffLift χ P hP).translate m
    rw [hc, CircleLiftCover.cutoffLift_translate]
  exact exists_filled_circle_circuit_with_increment (circleCutoff f χ P) D
    (fun i => cutoffStaircase (u i) χ P) g hdisj
    (fun i x hx => (circleCutoff_eq_lift f χ hP (hu i x hx)).symm) hcorr c' m hend
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleIncrementContinuity ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem continuous_family_circle_increment
    {A : Type*} [TopologicalSpace A]
    (γ : A → C(unitInterval, UnitAddCircle)) (hγ : Continuous γ)
    (a : A → ℝ) (ha : Continuous a)
    (hproj : ∀ x, (a x : UnitAddCircle) = γ x 0) :
    Continuous (fun x => circlePathIncrement (γ x)) := by
  let H : C(unitInterval × A, UnitAddCircle) :=
    ⟨fun p => γ p.2 p.1, continuous_eval.comp ((hγ.comp continuous_snd).prodMk continuous_fst)⟩
  let L := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy H ⟨a, ha⟩ (fun x => (hproj x).symm)
  have he (x : A) : circlePathIncrement (γ x) = L (1, x) - a x := by
    let u : C(unitInterval, ℝ) := L.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ x))
    have hu (t : unitInterval) : (u t : UnitAddCircle) = γ x t :=
      congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts H ⟨a, ha⟩
        (fun x => (hproj x).symm)) (t, x)
    rw [circlePathIncrement_eq_lift (γ x) u hu]
    change L (1, x) - L (0, x) = _
    rw [show L (0, x) = a x from
      (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_zero H ⟨a, ha⟩ (fun x => (hproj x).symm) x]
  exact ((L.continuous.comp (continuous_const.prodMk continuous_id)).sub ha).congr
    (fun x => (he x).symm)
theorem continuous_circlePathIncrement :
    Continuous (circlePathIncrement : C(unitInterval, UnitAddCircle) → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro γ
  let a := circleCut (fun δ : C(unitInterval, UnitAddCircle) => δ 0) γ
  let O : Set C(unitInterval, UnitAddCircle) := {δ | δ 0 ≠ (a : UnitAddCircle)}
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage (continuous_eval_const 0)
  have hγ : γ ∈ O := circleCut_ne (fun δ : C(unitInterval, UnitAddCircle) => δ 0) γ
  let u : O → ℝ := fun δ => (AddCircle.equivIco (1 : ℝ) a (δ.val 0)).val
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro δ
    have heval : ContinuousAt (fun ε : O => ε.val (0 : unitInterval)) δ :=
      ((continuous_eval_const (0 : unitInterval)).comp continuous_subtype_val).continuousAt
    have hchart : ContinuousAt
        (fun ε : O => AddCircle.equivIco (1 : ℝ) a (ε.val 0)) δ :=
      (AddCircle.continuousAt_equivIco (1 : ℝ) a δ.property).comp
        (f := fun ε : O => ε.val 0) heval
    exact continuous_subtype_val.continuousAt.comp hchart
  have hloc : ContinuousOn circlePathIncrement O := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_family_circle_increment (fun δ : O => δ.val) continuous_subtype_val u hu
      (fun _ => AddCircle.coe_equivIco)
  exact hloc.continuousAt (hO.mem_nhds hγ)
theorem compact_circle_increment_bounded
    (K : Set C(unitInterval, UnitAddCircle)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ γ ∈ K, |circlePathIncrement γ| ≤ M := by
  obtain ⟨M, hM⟩ := (hK.image continuous_circlePathIncrement).isBounded.exists_norm_le
  exact ⟨M, fun γ hγ => by simpa only [Real.norm_eq_abs] using hM _ (mem_image_of_mem _ hγ)⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CirclePathPrefixes ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def circlePathPrefix (γ : C(unitInterval, UnitAddCircle)) (t : unitInterval) :
    C(unitInterval, UnitAddCircle) :=
  γ.comp ⟨fun s => s * t, continuous_id.mul continuous_const⟩
theorem continuous_circlePathPrefix :
    Continuous (fun p : C(unitInterval, UnitAddCircle) × unitInterval =>
      circlePathPrefix p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.mul (continuous_snd.comp continuous_fst)))
theorem circlePathIncrement_prefix (γ : C(unitInterval, UnitAddCircle)) (t : unitInterval) :
    circlePathIncrement (circlePathPrefix γ t) =
      realCirclePathLift γ t - realCirclePathLift γ 0 := by
  let u := (realCirclePathLift γ).comp
    (⟨fun s : unitInterval => s * t, continuous_id.mul continuous_const⟩ :
      C(unitInterval, unitInterval))
  rw [circlePathIncrement_eq_lift (circlePathPrefix γ t) u
    (fun s => realCirclePathLift_projects γ (s * t))]
  simp only [u, ContinuousMap.comp_apply, ContinuousMap.coe_mk, one_mul, zero_mul]
theorem compact_circle_path_lifts_bounded
    (K : Set C(unitInterval, UnitAddCircle)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ γ ∈ K, ∀ t : unitInterval, |realCirclePathLift γ t| ≤ M := by
  obtain ⟨M, hM⟩ := compact_circle_increment_bounded _
    ((hK.prod isCompact_univ).image continuous_circlePathPrefix)
  refine ⟨M + 1, fun γ hγ t => ?_⟩
  have hb : |realCirclePathLift γ t - realCirclePathLift γ 0| ≤ M := by
    rw [← circlePathIncrement_prefix]
    exact hM _ ⟨(γ, t), ⟨hγ, mem_univ _⟩, rfl⟩
  have hstart : realCirclePathLift γ 0 = circleRepresentative (γ 0) := by
    exact (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero _ _ _
  have hr := (AddCircle.equivIco (1 : ℝ) 0 (γ 0)).property
  have hs : |realCirclePathLift γ 0| ≤ 1 := by
    rw [hstart]
    change |((AddCircle.equivIco (1 : ℝ) 0 (γ 0)).val)| ≤ 1
    rw [abs_of_nonneg hr.1]
    simpa only [zero_add] using hr.2.le
  calc
    |realCirclePathLift γ t| =
        |(realCirclePathLift γ t - realCirclePathLift γ 0) + realCirclePathLift γ 0| := by
          congr 1; ring
    _ ≤ |realCirclePathLift γ t - realCirclePathLift γ 0| + |realCirclePathLift γ 0| := abs_add_le _ _
    _ ≤ M + 1 := add_le_add hb hs
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedArgument ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public abbrev AvoidingPathPoint := {p : C(PathTime, ℂ) × ℂ // p ∉ pathHitSet}
public def pathArgument (p : AvoidingPathPoint) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => normalizedArgument (p.val.1 t - p.val.2), by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (continuousAt_normalizedArgument (sub_ne_zero.mpr
      (fun h => p.property ⟨t, h⟩))).comp (f := fun t => p.val.1 t - p.val.2)
        ((p.val.1.continuous.sub continuous_const).continuousAt)⟩
theorem continuous_pathArgument : Continuous pathArgument := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  intro p
  have hn : p.1.val.1 p.2 - p.1.val.2 ≠ 0 :=
    sub_ne_zero.mpr (fun h => p.1.property ⟨p.2, h⟩)
  exact (continuousAt_normalizedArgument hn).comp (f := fun q : AvoidingPathPoint × unitInterval =>
    q.1.val.1 q.2 - q.1.val.2)
    (((continuous_eval.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)).sub
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).continuousAt)
public def pathArgumentIncrement (p : AvoidingPathPoint) : ℝ := circlePathIncrement (pathArgument p)
theorem continuous_pathArgumentIncrement : Continuous pathArgumentIncrement :=
  continuous_circlePathIncrement.comp continuous_pathArgument
theorem pathArgumentIncrement_projects (p : AvoidingPathPoint) :
    (pathArgumentIncrement p : UnitAddCircle) =
      normalizedArgument (p.val.1 1 - p.val.2) - normalizedArgument (p.val.1 0 - p.val.2) := by
  unfold pathArgumentIncrement circlePathIncrement
  rw [AddCircle.coe_sub, realCirclePathLift_projects, realCirclePathLift_projects]
  rfl
theorem pathArgumentIncrement_integer_of_closed (p : AvoidingPathPoint)
    (hp : p.val.1 1 = p.val.1 0) :
    ∃ n : ℤ, pathArgumentIncrement p = (n : ℝ) := by
  apply circlePathIncrement_integer
  change normalizedArgument (p.val.1 1 - p.val.2) = normalizedArgument (p.val.1 0 - p.val.2)
  rw [hp]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskArcIndex ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def diskInitialArgument (a z : ℂ) : ℝ :=
  circleRepresentative (normalizedArgument a) + Complex.arg (1 - z / a) / (2 * Real.pi)
theorem diskInitialArgument_projects {a z : ℂ} (ha : a ≠ 0) (haz : a ≠ z) :
    (diskInitialArgument a z : UnitAddCircle) = normalizedArgument (a - z) := by
  have he : a * (1 - z / a) = a - z := by field_simp
  have hn : 1 - z / a ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr haz
    rw [← he, h, mul_zero]
  rw [diskInitialArgument, AddCircle.coe_add, coe_circleRepresentative,
    ← normalizedArgument_eq, ← normalizedArgument_mul ha hn, he]
theorem continuousAt_diskInitialArgument {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ < 1) :
    ContinuousAt (diskInitialArgument a) z := by
  have hre : 0 < (1 - z / a).re := by
    have hnorm : ‖z / a‖ < 1 := by simpa only [norm_div, ha, div_one] using hz
    have hle := Complex.re_le_norm (z / a)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact continuousAt_const.add
    (((Complex.continuousAt_arg (Or.inl hre)).comp
      (f := fun w : ℂ => 1 - w / a)
      ((continuous_const.sub (continuous_id.div_const a)).continuousAt)).div_const _)
public def diskArcIndex (p : AvoidingPathPoint) (θ : ℝ) : ℝ :=
  θ + 1 / 2 - diskInitialArgument (p.val.1 0) p.val.2 - pathArgumentIncrement p - 1
theorem diskArcIndex_integer (p : AvoidingPathPoint) (θ : ℝ)
    (hstart : ‖p.val.1 0‖ = 1) (hend : p.val.1 1 = 0)
    (hθ : (θ : UnitAddCircle) = normalizedArgument p.val.2) :
    ∃ n : ℤ, diskArcIndex p θ = (n : ℝ) := by
  have ha : p.val.1 0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hstart
    exact zero_ne_one hstart
  have haz : p.val.1 0 ≠ p.val.2 := fun h => p.property ⟨0, h⟩
  have hz : p.val.2 ≠ 0 := by
    intro h
    exact p.property ⟨1, hend.trans h.symm⟩
  have hp : (diskArcIndex p θ : UnitAddCircle) = 0 := by
    simp only [diskArcIndex, AddCircle.coe_sub, AddCircle.coe_add,
      diskInitialArgument_projects ha haz, pathArgumentIncrement_projects, hθ, hend,
      zero_sub, normalizedArgument_neg hz]
    have hone : ((1 : ℝ) : UnitAddCircle) = 0 := by
      exact (addCircle_eq_iff_exists_int 1 1 0).mpr ⟨1, by norm_num⟩
    rw [hone]
    abel
  obtain ⟨n, hn⟩ := (addCircle_eq_iff_exists_int 1 (diskArcIndex p θ) 0).mp hp
  exact ⟨n, by simpa only [zero_add, mul_one] using hn⟩
theorem diskArcIndex_translate (p : AvoidingPathPoint) (θ : ℝ) (n : ℤ) :
    diskArcIndex p (θ + (n : ℝ)) = diskArcIndex p θ + (n : ℝ) := by
  unfold diskArcIndex
  ring
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskArcIndexLocal ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem isLocallyConstant_of_continuous_circle_zero
    {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f)
    (hzero : ∀ x, (f x : UnitAddCircle) = 0) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro x
  obtain ⟨m, hm⟩ := eventually_lifts_differ_by_integer hf.continuousAt
    (continuousAt_const (y := (0 : ℝ))) (Eventually.of_forall hzero)
  have hx : f x = (m : ℝ) := by simpa only [zero_add] using hm.self_of_nhds
  simpa only [zero_add, ← hx] using hm
public abbrev DiskArcIndexDomain (γ : C(PathTime, ℂ)) :=
  {p : CircleLiftCover normalizedArgument // ‖p.base‖ < 1 ∧ (γ, p.base) ∉ pathHitSet}
public def diskArcIndexValue (γ : C(PathTime, ℂ)) (p : DiskArcIndexDomain γ) : ℝ :=
  diskArcIndex ⟨(γ, p.val.base), p.property.2⟩ p.val.height
theorem continuous_diskArcIndexValue (γ : C(PathTime, ℂ)) (hstart : ‖γ 0‖ = 1) :
    Continuous (diskArcIndexValue γ) := by
  have hb : Continuous (fun p : DiskArcIndexDomain γ => p.val.base) :=
    (CircleLiftCover.continuous_base normalizedArgument).comp continuous_subtype_val
  have hh : Continuous (fun p : DiskArcIndexDomain γ => p.val.height) :=
    (CircleLiftCover.continuous_height normalizedArgument).comp continuous_subtype_val
  have hi : Continuous (fun p : DiskArcIndexDomain γ =>
      diskInitialArgument (γ 0) p.val.base) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (continuousAt_diskInitialArgument hstart p.property.1).comp
      (f := fun q : DiskArcIndexDomain γ => q.val.base) hb.continuousAt
  have ha : Continuous (fun p : DiskArcIndexDomain γ =>
      (⟨(γ, p.val.base), p.property.2⟩ : AvoidingPathPoint)) :=
    (continuous_const.prodMk hb).subtype_mk _
  exact (((hh.add continuous_const).sub hi).sub
    (continuous_pathArgumentIncrement.comp ha)).sub continuous_const
theorem isLocallyConstant_diskArcIndexValue (γ : C(PathTime, ℂ))
    (hstart : ‖γ 0‖ = 1) (hend : γ 1 = 0) :
    IsLocallyConstant (diskArcIndexValue γ) := by
  apply isLocallyConstant_of_continuous_circle_zero _ (continuous_diskArcIndexValue γ hstart)
  intro p
  obtain ⟨n, hn⟩ := diskArcIndex_integer ⟨(γ, p.val.base), p.property.2⟩ p.val.height
    hstart hend p.val.height_projects
  change (diskArcIndex ⟨(γ, p.val.base), p.property.2⟩ p.val.height : UnitAddCircle) = 0
  rw [hn]
  exact (addCircle_eq_iff_exists_int 1 (n : ℝ) 0).mpr ⟨n, by simp⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurableArcIndex ===
section
open Set Function Filter MeasureTheory
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public instance {X : Type*} [TopologicalSpace X] (f : X → UnitAddCircle) :
    MeasurableSpace (CircleLiftCover f) := borel _
public instance {X : Type*} [TopologicalSpace X] (f : X → UnitAddCircle) :
    BorelSpace (CircleLiftCover f) := ⟨rfl⟩
public instance instMeasurableSpacePathC : MeasurableSpace C(PathTime, ℂ) := borel _
public instance instBorelSpacePathC : BorelSpace C(PathTime, ℂ) := ⟨rfl⟩
theorem measurable_normalizedArgument : Measurable normalizedArgument := by
  have h : Measurable (fun z : ℂ =>
      ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
      (Complex.measurable_arg.div_const _)
  convert h using 1
  funext z
  exact normalizedArgument_eq z
theorem measurable_diskInitialArgument :
    Measurable (fun p : ℂ × ℂ => diskInitialArgument p.1 p.2) := by
  unfold diskInitialArgument
  exact (measurable_circleRepresentative.comp
    (measurable_normalizedArgument.comp measurable_fst)).add
      ((Complex.measurable_arg.comp
        (measurable_const.sub (measurable_snd.div measurable_fst))).div_const _)
public def totalPathArgumentIncrement (p : C(PathTime, ℂ) × ℂ) : ℝ :=
  if h : p ∉ pathHitSet then pathArgumentIncrement ⟨p, h⟩ else 0
theorem measurable_totalPathArgumentIncrement : Measurable totalPathArgumentIncrement := by
  have hm := Measurable.dite (s := (pathHitSet (X := ℂ))ᶜ)
    continuous_pathArgumentIncrement.measurable
    (measurable_const (a := (0 : ℝ))) isClosed_pathHitSet.measurableSet.compl
  convert hm using 1
  funext p
  unfold totalPathArgumentIncrement
  simp only [mem_compl_iff]
theorem totalPathArgumentIncrement_of_avoids (p : AvoidingPathPoint) :
    totalPathArgumentIncrement p.val = pathArgumentIncrement p := by
  unfold totalPathArgumentIncrement
  rw [dif_pos p.property]
theorem continuousOn_totalPathArgumentIncrement :
    ContinuousOn totalPathArgumentIncrement (pathHitSet (X := ℂ))ᶜ := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_pathArgumentIncrement.congr
    (fun p => (totalPathArgumentIncrement_of_avoids p).symm)
public def totalDiskArcIndex (γ : C(PathTime, ℂ)) (p : CircleLiftCover normalizedArgument) : ℝ :=
  p.height + 1 / 2 - diskInitialArgument (γ 0) p.base -
    totalPathArgumentIncrement (γ, p.base) - 1
theorem measurable_totalDiskArcIndex :
    Measurable (fun p : C(PathTime, ℂ) × CircleLiftCover normalizedArgument =>
      totalDiskArcIndex p.1 p.2) := by
  have hb : Measurable (fun p : C(PathTime, ℂ) × CircleLiftCover normalizedArgument => p.2.base) :=
    (CircleLiftCover.continuous_base normalizedArgument).measurable.comp measurable_snd
  have hh : Measurable (fun p : C(PathTime, ℂ) × CircleLiftCover normalizedArgument => p.2.height) :=
    (CircleLiftCover.continuous_height normalizedArgument).measurable.comp measurable_snd
  exact (((hh.add measurable_const).sub (measurable_diskInitialArgument.comp
    (((continuous_eval_const 0).measurable.comp measurable_fst).prodMk hb))).sub
      (measurable_totalPathArgumentIncrement.comp (measurable_fst.prodMk hb))).sub measurable_const
theorem totalDiskArcIndex_of_avoids (γ : C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) (hp : (γ, p.base) ∉ pathHitSet) :
    totalDiskArcIndex γ p = diskArcIndex ⟨(γ, p.base), hp⟩ p.height := by
  unfold totalDiskArcIndex totalPathArgumentIncrement diskArcIndex
  rw [dif_pos hp]
theorem totalDiskArcIndex_translate (γ : C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) (n : ℤ) :
    totalDiskArcIndex γ (p.translate n) = totalDiskArcIndex γ p + (n : ℝ) := by
  simp only [totalDiskArcIndex, CircleLiftCover.base_translate, CircleLiftCover.height_translate]
  ring
theorem continuousAt_totalDiskArcIndex (γ : C(PathTime, ℂ))
    (hstart : ‖γ 0‖ = 1) (p : CircleLiftCover normalizedArgument)
    (hp : ‖p.base‖ < 1) (hmiss : (γ, p.base) ∉ pathHitSet) :
    ContinuousAt (totalDiskArcIndex γ) p := by
  have hb : Continuous (CircleLiftCover.base (f := normalizedArgument)) :=
    CircleLiftCover.continuous_base normalizedArgument
  have hi : ContinuousAt (fun q : CircleLiftCover normalizedArgument =>
      diskInitialArgument (γ 0) q.base) p :=
    (continuousAt_diskInitialArgument hstart hp).comp
      (f := CircleLiftCover.base) hb.continuousAt
  have ht : ContinuousAt totalPathArgumentIncrement (γ, p.base) :=
    continuousOn_totalPathArgumentIncrement.continuousAt
      (isClosed_pathHitSet.isOpen_compl.mem_nhds hmiss)
  exact ((((CircleLiftCover.continuous_height normalizedArgument).continuousAt.add
    continuousAt_const).sub hi).sub
      (ht.comp (f := fun q : CircleLiftCover normalizedArgument => (γ, q.base))
        (continuous_const.prodMk hb).continuousAt)).sub continuousAt_const
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CrosscutSeparationInput ===
section
open Set Function
namespace CircleDomainRigidity
public def UnitDiskCrosscutSeparation : Prop :=
  ∀ p : C(PathTime, ℂ), Injective p → ‖p 0‖ = 1 → ‖p 1‖ = 1 →
    (∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) →
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = Metric.ball 0 1 \ range p ∧
      frontier U ∩ Metric.ball 0 1 = range p ∩ Metric.ball 0 1 ∧
      frontier V ∩ Metric.ball 0 1 = range p ∩ Metric.ball 0 1
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathSelectionInput ===
section
open Set MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
public def BorelPathRelationSelection : Prop :=
  ∀ (μ : ProbabilityMeasure C(PathTime, Sphere))
    (R : Set (C(PathTime, Sphere) × C(PathTime, Sphere))),
    MeasurableSet R → (∀ γ, ∃ α, (γ, α) ∈ R) →
    ∃ f : C(PathTime, Sphere) → C(PathTime, Sphere),
      NullMeasurable f (μ : Measure C(PathTime, Sphere)) ∧ ∀ γ, (γ, f γ) ∈ R
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SimpleArcMeasurability ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def pathsWithSeparatedCollision (r : ℝ) : Set C(PathTime, X) :=
  {γ | ∃ s t : PathTime, r ≤ dist s t ∧ γ s = γ t}
theorem isClosed_pathsWithSeparatedCollision (r : ℝ) :
    IsClosed (pathsWithSeparatedCollision (X := X) r) := by
  let K : Set (C(PathTime, X) × (PathTime × PathTime)) :=
    {p | r ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2}
  have hK : IsClosed K :=
    (isClosed_le continuous_const
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).inter
      (isClosed_eq
        (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have he : Prod.fst '' K = pathsWithSeparatedCollision (X := X) r := by
    ext γ
    constructor
    · rintro ⟨⟨δ, s, t⟩, h, rfl⟩
      exact ⟨s, t, h⟩
    · rintro ⟨s, t, h⟩
      exact ⟨(γ, s, t), h, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace K hK
theorem injective_path_iff_no_separated_collision (γ : C(PathTime, X)) :
    Injective γ ↔ ∀ n : ℕ, γ ∉ pathsWithSeparatedCollision (1 / ((n : ℝ) + 1)) := by
  constructor
  · intro h n ⟨s, t, hst, he⟩
    rw [h he, dist_self] at hst
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hp.not_ge hst
  · intro h s t he
    by_contra hn
    have hd : 0 < dist s t := dist_pos.mpr hn
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)).exists
    exact h n ⟨s, t, hn.le, he⟩
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_injective_paths : MeasurableSet {γ : C(PathTime, X) | Injective γ} := by
  have he : {γ : C(PathTime, X) | Injective γ} =
      ⋂ n : ℕ, (pathsWithSeparatedCollision (1 / ((n : ℝ) + 1)))ᶜ := by
    ext γ
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff,
      injective_path_iff_no_separated_collision]
  rw [he]
  exact MeasurableSet.iInter fun n => (isClosed_pathsWithSeparatedCollision _).measurableSet.compl
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem isClosed_path_image_containment :
    IsClosed {p : C(PathTime, X) × C(PathTime, X) | range p.2 ⊆ range p.1} := by
  have he : {p : C(PathTime, X) × C(PathTime, X) | range p.2 ⊆ range p.1} =
      ⋂ t : PathTime, {p | (p.1, p.2 t) ∈ pathHitSet} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, range_subset_iff, pathHitSet, mem_range]
  rw [he]
  exact isClosed_iInter fun t => isClosed_pathHitSet.preimage
    (continuous_fst.prodMk ((continuous_eval_const t).comp continuous_snd))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.TerminalPathMeasurability ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def terminalPath (γ : C(PathTime, X)) (a : PathTime) : C(PathTime, X) :=
  γ.comp (affinePathTime a ⊤)
theorem continuous_terminalPath :
    Continuous (fun p : C(PathTime, X) × PathTime => terminalPath p.1 p.2) := by
  have ht : Continuous (fun p : PathTime × PathTime => affinePathTime p.1 ⊤ p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : PathTime × PathTime =>
      (1 - (p.2 : ℝ)) * (p.1 : ℝ) + (p.2 : ℝ) * 1)
    fun_prop
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (ht.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_lastEntryPath (V : Set X) (hV : IsOpen V) :
    Measurable (fun γ : C(PathTime, X) => terminalPath γ (lastEntryTime γ V)) :=
  continuous_terminalPath.measurable.comp (measurable_id.prodMk (measurable_lastEntryTime V hV))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SimpleSubarcRelation ===
section
open Set Function MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def simpleSubarcRelation : Set (C(PathTime, X) × C(PathTime, X)) :=
  {p | Injective p.2 ∧ p.2 ⊥ = p.1 ⊥ ∧ p.2 ⊤ = p.1 ⊤ ∧ range p.2 ⊆ range p.1}
variable [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_simpleSubarcRelation :
    MeasurableSet (simpleSubarcRelation (X := X)) := by
  have hs : IsClosed {p : C(PathTime, X) × C(PathTime, X) | p.2 ⊥ = p.1 ⊥} :=
    isClosed_eq ((continuous_eval_const ⊥).comp continuous_snd)
      ((continuous_eval_const ⊥).comp continuous_fst)
  have ht : IsClosed {p : C(PathTime, X) × C(PathTime, X) | p.2 ⊤ = p.1 ⊤} :=
    isClosed_eq ((continuous_eval_const ⊤).comp continuous_snd)
      ((continuous_eval_const ⊤).comp continuous_fst)
  exact (measurableSet_injective_paths.preimage measurable_snd).inter
    (hs.measurableSet.inter (ht.measurableSet.inter isClosed_path_image_containment.measurableSet))
theorem measurableSet_simpleTerminalArcRelation (V : Set X) (hV : IsOpen V) :
    MeasurableSet {p : C(PathTime, X) × C(PathTime, X) |
      (terminalPath p.1 (lastEntryTime p.1 V), p.2) ∈ simpleSubarcRelation} :=
  measurableSet_simpleSubarcRelation.preimage
    (((measurable_lastEntryPath V hV).comp measurable_fst).prodMk measurable_snd)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathImageSimpleArc ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem locallyConnected_pathTime : LocallyConnectedSpace PathTime := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_, hsub⟩
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' Metric.ball x r =
      Icc (0 : ℝ) 1 ∩ Metric.ball x.val r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hd⟩
      exact ⟨⟨y, hy⟩, hd, rfl⟩
  rw [he]
  exact (convex_Icc (0 : ℝ) 1 |>.inter (convex_ball x.val r)).isPreconnected
theorem exists_simple_subarc
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (γ : C(PathTime, Sphere)) (hne : γ ⊥ ≠ γ ⊤) :
    ∃ α : C(PathTime, Sphere), Injective α ∧ α ⊥ = γ ⊥ ∧ α ⊤ = γ ⊤ ∧
      range α ⊆ range γ := by
  let f : PathTime → range γ := fun t => ⟨γ t, mem_range_self t⟩
  have hf : Continuous f := γ.continuous.subtype_mk _
  have hsurj : Surjective f := by
    rintro ⟨x, t, rfl⟩
    exact ⟨t, rfl⟩
  let : LocallyConnectedSpace PathTime := locallyConnected_pathTime
  let : LocallyConnectedSpace (range γ) :=
    (Topology.IsQuotientMap.of_surjective_continuous hsurj hf).isCoinducing.locallyConnectedSpace
  have hc : IsCompact (range γ) := isCompact_range γ.continuous
  let : ConnectedSpace (range γ) := Subtype.connectedSpace (isConnected_range γ.continuous)
  have hconn : IsConnected (univ : Set (range γ)) :=
    isConnected_univ
  have hne' : f ⊥ ≠ f ⊤ := fun h => hne (congrArg Subtype.val h)
  obtain ⟨a, ha, _⟩ := harcs (range γ) hc inferInstance univ isOpen_univ hconn
    (f ⊥) (by trivial) (f ⊤) (by trivial) hne'
  refine ⟨⟨fun t => (a t).val, continuous_subtype_val.comp a.continuous⟩,
    Subtype.val_injective.comp ha, congrArg Subtype.val a.source,
    congrArg Subtype.val a.target, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (a t).property
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TerminalSimpleArc ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem exists_terminal_simple_arc
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (γ : C(PathTime, Sphere)) {V : Set Sphere} (hV : IsOpen V)
    (hstart : γ ⊥ ∉ V) (hend : γ ⊤ ∈ V) :
    ∃ α : C(PathTime, Sphere), Injective α ∧
      α ⊥ = γ (lastEntryTime γ V) ∧ α ⊤ = γ ⊤ ∧
      range α ⊆ lastEntryTail γ V ∧ α ⊥ ∈ frontier V ∧
      ∀ t ∈ Ioo (⊥ : PathTime) ⊤, α t ∈ V \ {γ ⊤} := by
  have hfront := lastEntry_frontier γ hV hstart hend
  have hne : γ (lastEntryTime γ V) ≠ γ ⊤ := by
    intro h
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (h ▸ hfront) hend
  have hlt : lastEntryTime γ V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    exact hne (congrArg γ h)
  let δ : C(PathTime, Sphere) := γ.comp (affinePathTime (lastEntryTime γ V) ⊤)
  have hδ0 : δ ⊥ = γ (lastEntryTime γ V) := by
    exact congrArg γ (affinePathTime_zero _ _)
  have hδ1 : δ ⊤ = γ ⊤ := by exact congrArg γ (affinePathTime_one _ _)
  obtain ⟨α, hinj, hα0, hα1, hsub⟩ := exists_simple_subarc harcs δ
    (by simpa only [hδ0, hδ1] using hne)
  have hα0' := hα0.trans hδ0
  have hα1' := hα1.trans hδ1
  have htail : range α ⊆ lastEntryTail γ V := by
    intro x hx
    obtain ⟨t, rfl⟩ := hsub hx
    exact ⟨affinePathTime (lastEntryTime γ V) ⊤ t,
      (affinePathTime_mem_Icc hlt.le t).1, rfl⟩
  refine ⟨α, hinj, hα0', hα1', htail, ?_, ?_⟩
  · simpa only [hα0'] using hfront
  intro t ht
  constructor
  · by_contra hn
    have he := lastEntryTail_outside γ V (htail (mem_range_self t)) hn
    have he' : α t = α ⊥ := he.trans hα0'.symm
    exact ht.1.ne' (hinj he')
  · intro he
    exact ht.2.ne (hinj (he.trans hα1'.symm))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurableTerminalArcs ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_measurable_terminal_arc_selector
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (V : Set Sphere) (hV : IsOpen V) :
    ∃ f : C(PathTime, Sphere) → C(PathTime, Sphere), AEMeasurable f (μ : Measure _) ∧
      ∀ γ, γ ⊥ ∉ V → γ ⊤ ∈ V →
        (terminalPath γ (lastEntryTime γ V), f γ) ∈ simpleSubarcRelation := by
  let δ (γ : C(PathTime, Sphere)) := terminalPath γ (lastEntryTime γ V)
  have hδ : Measurable δ := measurable_lastEntryPath V hV
  let R : Set (C(PathTime, Sphere) × C(PathTime, Sphere)) :=
    {p | (δ p.1) ⊥ = (δ p.1) ⊤} ∪ {p | (δ p.1, p.2) ∈ simpleSubarcRelation}
  have hR : MeasurableSet R := by
    apply MeasurableSet.union
    · exact measurableSet_eq_fun
        ((continuous_eval_const ⊥).measurable.comp (hδ.comp measurable_fst))
        ((continuous_eval_const ⊤).measurable.comp (hδ.comp measurable_fst))
    · exact measurableSet_simpleSubarcRelation.preimage
        ((hδ.comp measurable_fst).prodMk measurable_snd)
  have hnon (γ : C(PathTime, Sphere)) : ∃ α, (γ, α) ∈ R := by
    by_cases he : δ γ ⊥ = δ γ ⊤
    · exact ⟨γ, Or.inl he⟩
    · obtain ⟨α, ha, h0, h1, hr⟩ := exists_simple_subarc harcs (δ γ) he
      exact ⟨α, Or.inr ⟨ha, h0, h1, hr⟩⟩
  obtain ⟨f, hfm, hf⟩ := hselect μ R hR hnon
  refine ⟨f, hfm.aemeasurable, ?_⟩
  intro γ hstart hend
  rcases hf γ with he | he
  · have hfront := lastEntry_frontier γ hV hstart hend
    change δ γ ⊥ = δ γ ⊤ at he
    have he' : γ (lastEntryTime γ V) = γ ⊤ := by
      simpa only [δ, terminalPath, ContinuousMap.comp_apply,
        affinePathTime_zero, affinePathTime_one] using he
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV)
      (he' ▸ hfront) hend).elim
  · exact he
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem terminal_arc_selector_properties
    {f : C(PathTime, Sphere) → C(PathTime, Sphere)} {V : Set Sphere} (hV : IsOpen V)
    (hf : ∀ γ, γ ⊥ ∉ V → γ ⊤ ∈ V →
      (terminalPath γ (lastEntryTime γ V), f γ) ∈ simpleSubarcRelation)
    (γ : C(PathTime, Sphere)) (hstart : γ ⊥ ∉ V) (hend : γ ⊤ ∈ V) :
    Injective (f γ) ∧ (f γ) ⊥ = γ (lastEntryTime γ V) ∧ (f γ) ⊤ = γ ⊤ ∧
      range (f γ) ⊆ lastEntryTail γ V ∧ (f γ) ⊥ ∈ frontier V ∧
      ∀ t ∈ Ioo (⊥ : PathTime) ⊤, (f γ) t ∈ V \ {γ ⊤} := by
  obtain ⟨hinj, h0, h1, hsub⟩ := hf γ hstart hend
  have h0' : (f γ) ⊥ = γ (lastEntryTime γ V) := by
    simpa only [terminalPath, ContinuousMap.comp_apply, affinePathTime_zero] using h0
  have h1' : (f γ) ⊤ = γ ⊤ := by
    simpa only [terminalPath, ContinuousMap.comp_apply, affinePathTime_one] using h1
  have htail : range (f γ) ⊆ lastEntryTail γ V := by
    intro x hx
    obtain ⟨t, rfl⟩ := hsub hx
    exact ⟨affinePathTime (lastEntryTime γ V) ⊤ t,
      (affinePathTime_mem_Icc le_top t).1, rfl⟩
  refine ⟨hinj, h0', h1', htail, ?_, ?_⟩
  · simpa only [h0'] using lastEntry_frontier γ hV hstart hend
  · intro t ht
    constructor
    · by_contra hn
      have he := lastEntryTail_outside γ V (htail (mem_range_self t)) hn
      exact ht.1.ne' (hinj (he.trans h0'.symm))
    · intro he
      exact ht.2.ne (hinj (he.trans h1'.symm))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.TerminalArcLaw ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
variable (μ : ProbabilityMeasure C(PathTime, Sphere))
  (V : Set Sphere) (hV : IsOpen V)
  (f : C(PathTime, Sphere) → C(PathTime, Sphere))
  (hfm : AEMeasurable f (μ : Measure C(PathTime, Sphere)))
  (hf : ∀ γ, γ ⊥ ∉ V → γ ⊤ ∈ V →
    (terminalPath γ (lastEntryTime γ V), f γ) ∈ simpleSubarcRelation)
  (hends : ∀ᵐ γ ∂(μ : Measure C(PathTime, Sphere)), γ ⊥ ∉ V ∧ γ ⊤ ∈ V)
include hV hfm hf hends
theorem terminalArcLaw_hit_le (x : Sphere) :
    pathHitProbability (μ.map hfm) x ≤ pathHitProbability μ x := by
  rw [pathHitProbability, ProbabilityMeasure.map_apply' μ hfm
    (isClosed_paths_hitting x).measurableSet]
  apply measure_mono_ae
  filter_upwards [hends] with γ hγ
  rintro ⟨t, ht⟩
  have hs := (terminal_arc_selector_properties hV hf γ hγ.1 hγ.2).2.2.2.1
  obtain ⟨s, _, he⟩ := hs (ht ▸ mem_range_self (f := f γ) t)
  exact ⟨s, he⟩
theorem terminalArcLaw_hit_eq_zero {x : Sphere} (hx : x ∉ closure V) :
    pathHitProbability (μ.map hfm) x = 0 := by
  rw [pathHitProbability, ProbabilityMeasure.map_apply' μ hfm
    (isClosed_paths_hitting x).measurableSet]
  apply measure_mono_null (t := {γ | ¬ (γ ⊥ ∉ V ∧ γ ⊤ ∈ V)})
  · intro γ hhit hγ
    obtain ⟨t, ht⟩ := hhit
    have hs := (terminal_arc_selector_properties hV hf γ hγ.1 hγ.2).2.2.2.1
    exact hx (lastEntryTail_subset_closure γ hV hγ.1 hγ.2
      (hs (ht ▸ mem_range_self (f := f γ) t)))
  · exact ae_iff.mp hends
theorem terminalArcLaw_injective :
    ∀ᵐ α : C(PathTime, Sphere) ∂(μ.map hfm : Measure C(PathTime, Sphere)), Injective α := by
  rw [ProbabilityMeasure.toMeasure_map μ]
  apply (ae_map_iff hfm measurableSet_injective_paths).mpr
  filter_upwards [hends] with γ hγ
  exact (terminal_arc_selector_properties hV hf γ hγ.1 hγ.2).1
theorem terminalArcLaw_start_distribution :
    (μ.map hfm).map (continuous_eval_const ⊥).measurable.aemeasurable = lastEntryLaw μ V := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun α : C(PathTime, Sphere) => α ⊥) (μ.map hfm : Measure C(PathTime, Sphere)) = _
  rw [ProbabilityMeasure.toMeasure_map μ, AEMeasurable.map_map_of_aemeasurable
    ((continuous_eval_const ⊥).measurable.aemeasurable) hfm]
  change (μ : Measure C(PathTime, Sphere)).map ((fun α : C(PathTime, Sphere) => α ⊥) ∘ f) = _
  rw [lastEntryLaw, pMap_eq μ (measurable_lastEntryLocation V hV).aemeasurable, ProbabilityMeasure.toMeasure_map μ]
  apply Measure.map_congr
  filter_upwards [hends] with γ hγ
  exact (terminal_arc_selector_properties hV hf γ hγ.1 hγ.2).2.1
theorem terminalArcLaw_endpoint_distribution :
    (μ.map hfm).map (continuous_eval_const ⊤).measurable.aemeasurable = μ.map (continuous_eval_const ⊤).measurable.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map μ,
    AEMeasurable.map_map_of_aemeasurable (continuous_eval_const ⊤).measurable.aemeasurable hfm,
    ProbabilityMeasure.toMeasure_map μ]
  apply Measure.map_congr
  filter_upwards [hends] with γ hγ
  exact (terminal_arc_selector_properties hV hf γ hγ.1 hγ.2).2.2.1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TerminalArcSet ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
lemma measurableSet_pathsInsideOpenTime (V : Set Sphere) (hV : IsOpen V)
    (T : Set PathTime) (hT : IsOpen T) :
    MeasurableSet {α : C(PathTime, Sphere) | MapsTo α T V} := by
  have he : {α : C(PathTime, Sphere) | MapsTo α T V} =
      ⋂ p : DyadicInside T, pathsInsideOn V
        (dyadicLeft p.val.1 p.val.2) (dyadicRight p.val.1 p.val.2) := by
    ext α
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h p
      exact h.mono_left p.property
    · intro h t ht
      obtain ⟨p, hp⟩ := mem_iUnion.mp ((iUnion_insideDyadicCell hT).symm ▸ ht)
      exact h p hp
  rw [he]
  exact MeasurableSet.iInter fun p => (isOpen_pathsInsideOn hV _ _).measurableSet
public def terminalArcSet (V : Set Sphere) (b : Sphere) : Set C(PathTime, Sphere) :=
  {α | Injective α ∧ α ⊥ ∈ frontier V ∧ α ⊤ = b ∧
    MapsTo α (Ioo ⊥ ⊤) V}
lemma measurableSet_terminalArcSet (V : Set Sphere) (hV : IsOpen V) (b : Sphere) :
    MeasurableSet (terminalArcSet V b) := by
  exact measurableSet_injective_paths.inter
    (((continuous_eval_const ⊥).measurable isClosed_frontier.measurableSet).inter
      ((measurableSet_eq_fun (continuous_eval_const ⊤).measurable measurable_const).inter
        (measurableSet_pathsInsideOpenTime V hV (Ioo ⊥ ⊤) isOpen_Ioo)))
theorem terminalArcLaw_mem (μ : ProbabilityMeasure C(PathTime, Sphere))
    (V : Set Sphere) (hV : IsOpen V) (b : Sphere)
    (f : C(PathTime, Sphere) → C(PathTime, Sphere))
    (hfm : AEMeasurable f (μ : Measure C(PathTime, Sphere)))
    (hf : ∀ γ, γ ⊥ ∉ V → γ ⊤ ∈ V →
      (terminalPath γ (lastEntryTime γ V), f γ) ∈ simpleSubarcRelation)
    (hends : ∀ᵐ γ ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V ∧ γ ⊤ = b) :
    ∀ᵐ α : C(PathTime, Sphere) ∂(μ.map hfm : Measure C(PathTime, Sphere)),
      α ∈ terminalArcSet V b := by
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hfm (measurableSet_terminalArcSet V hV b)).mpr
  filter_upwards [hends] with γ hγ
  obtain ⟨hi, h0, h1, hs, hfront, hinterior⟩ :=
    terminal_arc_selector_properties hV hf γ hγ.1 hγ.2.1
  exact ⟨hi, hfront, h1.trans hγ.2.2, fun t ht => (hinterior t ht).1⟩
theorem exists_compact_terminal_arc_core
    (η : ProbabilityMeasure C(PathTime, Sphere)) (V : Set Sphere)
    (hV : IsOpen V) (b : Sphere)
    (hη : ∀ᵐ α : C(PathTime, Sphere) ∂(η : Measure C(PathTime, Sphere)),
      α ∈ terminalArcSet V b) :
    ∃ K : Set C(PathTime, Sphere), K ⊆ terminalArcSet V b ∧ IsCompact K ∧
      (1 / 2 : ℝ≥0∞) < (η : Measure C(PathTime, Sphere)) K := by
  have hm : (η : Measure C(PathTime, Sphere)) (terminalArcSet V b) = 1 := by
    rw [← measure_univ (μ := (η : Measure C(PathTime, Sphere)))]
    exact measure_congr (ae_eq_univ.mpr hη)
  exact (measurableSet_terminalArcSet V hV b).exists_lt_isCompact
    (by rw [hm]; norm_num)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactArcLaw ===
section
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
section Restriction
variable {Ω : Type*} [MeasurableSpace Ω]
public def restrictProbability (μ : ProbabilityMeasure Ω) (K : Set Ω)
    (hK : (μ : Measure Ω) K ≠ 0) : ProbabilityMeasure Ω :=
  ⟨cond (μ : Measure Ω) K, cond_isProbabilityMeasure hK⟩
theorem restrictProbability_le_two (μ : ProbabilityMeasure Ω) (K : Set Ω)
    (hK : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure Ω) K) :
    (restrictProbability μ K (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1/2).trans_le hK)) : Measure Ω) ≤
      (2 : ℝ≥0∞) • (μ : Measure Ω) := by
  apply Measure.le_iff.mpr
  intro S hS
  change cond (μ : Measure Ω) K S ≤ _
  rw [cond_apply' hS, Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul' ?_ (measure_mono inter_subset_right)
  have hi := ENNReal.inv_le_inv.mpr hK
  norm_num at hi ⊢
  exact hi
theorem restrictProbability_ae_mem (μ : ProbabilityMeasure Ω) (K : Set Ω)
    (hK : (μ : Measure Ω) K ≠ 0) (hm : MeasurableSet K) :
    ∀ᵐ x ∂(restrictProbability μ K hK : Measure Ω), x ∈ K := ae_cond_mem hm
end Restriction
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_compact_terminal_arc_law
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (V : Set Sphere) (hV : IsOpen V)
    (b : Sphere) (hμ : ∀ᵐ α : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      α ∈ terminalArcSet V b) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere)),
      IsCompact K ∧ K ⊆ terminalArcSet V b ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      (η : Measure C(PathTime, Sphere)) ≤ (2 : ℝ≥0∞) • (μ : Measure C(PathTime, Sphere)) := by
  obtain ⟨K, hKS, hK, hmass⟩ := exists_compact_terminal_arc_core μ V hV b hμ
  have hpos : (μ : Measure C(PathTime, Sphere)) K ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1/2).trans hmass)
  exact ⟨K, restrictProbability μ K hpos, hK, hKS,
    restrictProbability_ae_mem μ K hpos hK.measurableSet,
    restrictProbability_le_two μ K hmass.le⟩
theorem exists_compact_selected_arc_law
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (V : Set Sphere) (hV : IsOpen V)
    (b : Sphere) (hμ : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V ∧ γ ⊤ = b) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere)),
      IsCompact K ∧ K ⊆ terminalArcSet V b ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability μ x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) := by
  obtain ⟨f, hfm, hf⟩ := exists_measurable_terminal_arc_selector hselect harcs μ V hV
  obtain ⟨K, η, hK, hKS, hη, hbound⟩ := exists_compact_terminal_arc_law (μ.map hfm) V hV b
    (terminalArcLaw_mem μ V hV b f hfm hf hμ)
  have hends : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V := hμ.mono fun _ h => ⟨h.1, h.2.1⟩
  refine ⟨K, η, hK, hKS, hη, ?_, ?_⟩
  · intro x
    exact (hbound _).trans (mul_le_mul' le_rfl
      (terminalArcLaw_hit_le μ V hV f hfm hf hends x))
  · intro x hx
    apply le_antisymm ?_ bot_le
    have h := hbound {α | ∃ t : PathTime, α t = x}
    change pathHitProbability η x ≤ 2 * pathHitProbability (μ.map hfm) x at h
    rw [terminalArcLaw_hit_eq_zero μ V hV f hfm hf hends hx, mul_zero] at h
    exact h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskCentering ===
section
open Set Function Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
public def diskCentering (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)
theorem diskCentering_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  have hnorm : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg a)).trans_lt (by simpa using ha)
  intro h
  rw [(sub_eq_zero.mp h).symm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem diskCentering_normSq_identity (a z : ℂ) :
    Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring
theorem diskCentering_norm_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖diskCentering a z‖ ≤ 1 := by
  have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hi := diskCentering_normSq_identity a z
  simp only [← Complex.sq_norm] at hi
  have hsq : ‖z - a‖ ^ 2 ≤ ‖1 - conj a * z‖ ^ 2 := by
    nlinarith [mul_nonneg ha2 hz2]
  have hn : ‖z - a‖ ≤ ‖1 - conj a * z‖ := by
    nlinarith [norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
  rw [diskCentering, norm_div]
  exact (div_le_one (norm_pos_iff.mpr (diskCentering_den_ne_zero ha hz))).mpr hn
theorem diskCentering_norm_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskCentering a z‖ < 1 := by
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hi := diskCentering_normSq_identity a z
  simp only [← Complex.sq_norm] at hi
  have hsq : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
    nlinarith [mul_pos ha2 hz2]
  have hn : ‖z - a‖ < ‖1 - conj a * z‖ := by
    nlinarith [norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
  rw [diskCentering, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (diskCentering_den_ne_zero ha hz.le))).mpr hn
theorem diskCentering_norm_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖diskCentering a z‖ = 1 := by
  have hi := diskCentering_normSq_identity a z
  simp only [← Complex.sq_norm, hz, one_pow, sub_self, mul_zero] at hi
  have hn : ‖z - a‖ = ‖1 - conj a * z‖ := by
    nlinarith [norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
  rw [diskCentering, norm_div, hn, div_self (norm_ne_zero_iff.mpr (diskCentering_den_ne_zero ha hz.le))]
@[simp] theorem diskCentering_self (a : ℂ) : diskCentering a a = 0 := by
  simp only [diskCentering, sub_self, zero_div]
theorem continuousOn_diskCentering {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (diskCentering a) (closedBall (0 : ℂ) 1) := by
  apply (continuous_id.sub continuous_const).continuousOn.div
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  intro z hz
  exact diskCentering_den_ne_zero ha (by simpa only [mem_closedBall_zero_iff, id_eq] using hz)
theorem diskCentering_inverse {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskCentering (-a) (diskCentering a z) = z := by
  have hden := diskCentering_den_ne_zero ha hz
  have haa := diskCentering_den_ne_zero ha ha.le
  have hneg : ‖-a‖ < 1 := by simpa only [norm_neg] using ha
  have hout := diskCentering_den_ne_zero hneg (diskCentering_norm_le ha hz)
  unfold diskCentering at hout ⊢
  simp only [map_neg, neg_mul, sub_neg_eq_add] at hout ⊢
  have haux : 1 + conj a * ((z - a) / (1 - conj a * z)) =
      (1 - conj a * a) / (1 - conj a * z) := by
    field_simp
    ring
  rw [haux]
  have hden' : 1 - z * conj a ≠ 0 := by simpa only [mul_comm] using hden
  have haa' : 1 - a * conj a ≠ 0 := by simpa only [mul_comm] using haa
  field_simp [hden, hden', haa, haa']
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskCenteringHomeomorph ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def diskCenteringHomeomorph (a : ℂ) (ha : ‖a‖ < 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨diskCentering a z.val, by
    simpa only [mem_closedBall_zero_iff] using
      diskCentering_norm_le ha (mem_closedBall_zero_iff.mp z.property)⟩
  invFun z := ⟨diskCentering (-a) z.val, by
    simpa only [mem_closedBall_zero_iff] using
      diskCentering_norm_le (by simpa only [norm_neg] using ha)
        (mem_closedBall_zero_iff.mp z.property)⟩
  left_inv z := Subtype.ext (diskCentering_inverse ha (mem_closedBall_zero_iff.mp z.property))
  right_inv z := Subtype.ext (by
    simpa only [neg_neg] using diskCentering_inverse
      (a := -a) (by simpa only [norm_neg] using ha) (mem_closedBall_zero_iff.mp z.property))
  continuous_toFun := ((continuousOn_diskCentering ha).comp_continuous continuous_subtype_val
    (fun z => z.property)).subtype_mk _
  continuous_invFun := ((continuousOn_diskCentering (by simpa only [norm_neg] using ha)).comp_continuous
    continuous_subtype_val (fun z => z.property)).subtype_mk _
theorem diskCentering_injOn (a : ℂ) (ha : ‖a‖ < 1) :
    InjOn (diskCentering a) (closedBall (0 : ℂ) 1) := by
  intro z hz w hw h
  have he := congrArg (diskCentering (-a)) h
  rwa [diskCentering_inverse ha (mem_closedBall_zero_iff.mp hz),
    diskCentering_inverse ha (mem_closedBall_zero_iff.mp hw)] at he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CenteredJordanCoordinate ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
public def centeredJordanCoordinate (K : ℂ ≃ₜ ℂ) (b x : Sphere) : ℂ :=
  diskCentering (sphereJordanCoordinate K b) (sphereJordanCoordinate K x)
theorem sphereJordanCoordinate_norm_lt (K : ℂ ≃ₜ ℂ) {x : Sphere}
    (hx : x ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) :
    ‖sphereJordanCoordinate K x‖ < 1 := by
  obtain ⟨z, ⟨w, hw, rfl⟩, rfl⟩ := hx
  simpa only [sphereJordanCoordinate, finiteCoord_coe, K.symm_apply_apply,
    mem_ball_zero_iff] using hw
theorem sphereJordanCoordinate_norm_boundary (K : ℂ ≃ₜ ℂ) {x : Sphere}
    (hx : x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K)) :
    ‖sphereJordanCoordinate K x‖ = 1 := by
  rw [← range_sphereJordanBoundary] at hx
  obtain ⟨θ, rfl⟩ := hx
  change ‖K.symm (K (standardCirclePoint θ))‖ = 1
  rw [K.symm_apply_apply]
  exact Circle.norm_coe _
theorem centeredJordanCoordinate_continuousOn (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) :
    ContinuousOn (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)) :=
  (continuousOn_diskCentering (sphereJordanCoordinate_norm_lt K hb)).comp
    (sphereJordanCoordinate_continuousOn K) (sphereJordanCoordinate_mapsTo K)
theorem centeredJordanCoordinate_injOn (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) :
    InjOn (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)) := by
  intro x hx y hy he
  apply sphereJordanCoordinate_injOn K hx hy
  exact diskCentering_injOn _ (sphereJordanCoordinate_norm_lt K hb)
    (sphereJordanCoordinate_mapsTo K hx) (sphereJordanCoordinate_mapsTo K hy) he
@[simp] theorem centeredJordanCoordinate_self (K : ℂ ≃ₜ ℂ) (b : Sphere) :
    centeredJordanCoordinate K b b = 0 := diskCentering_self _
theorem centeredJordanCoordinate_norm_le (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) {x : Sphere}
    (hx : x ∈ closure (((↑) : ℂ → Sphere) '' jordanInterior K)) :
    ‖centeredJordanCoordinate K b x‖ ≤ 1 :=
  diskCentering_norm_le (sphereJordanCoordinate_norm_lt K hb)
    (mem_closedBall_zero_iff.mp (sphereJordanCoordinate_mapsTo K hx))
theorem centeredJordanCoordinate_norm_boundary (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) {x : Sphere}
    (hx : x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K)) :
    ‖centeredJordanCoordinate K b x‖ = 1 :=
  diskCentering_norm_eq_one (sphereJordanCoordinate_norm_lt K hb)
    (sphereJordanCoordinate_norm_boundary K hx)
theorem exists_centeredJordanExtension (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) :
    ∃ F : C(Sphere, ℂ), EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)) := by
  let : TietzeExtension ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let S := closure (((↑) : ℂ → Sphere) '' jordanInterior K)
  let f : C(S, ℂ) := ⟨fun x => centeredJordanCoordinate K b x.val,
    continuousOn_iff_continuous_domRestrict.mp (centeredJordanCoordinate_continuousOn K hb)⟩
  obtain ⟨F, hF⟩ := f.exists_restrict_eq isClosed_closure
  refine ⟨F, fun x hx => ?_⟩
  exact congrArg (fun g : C(S, ℂ) => g ⟨x, hx⟩) hF
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskArcBoundary ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
lemma re_one_sub_pos_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    0 < (1 - w).re := by
  have hle : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have hlt : w.re < 1 := by
    by_contra hn
    have hr : w.re = 1 := le_antisymm hle (not_lt.mp hn)
    have hn : ‖w‖ = 1 := le_antisymm hw (hr ▸ Complex.re_le_norm w)
    have hi : w.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hr, hn, abs_one])
    exact hne (Complex.ext (by simpa using hr) (by simpa using hi))
  simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hlt
lemma re_one_sub_div_pos {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ = 1) (hne : w ≠ z) :
    0 < (1 - w / z).re := by
  apply re_one_sub_pos_of_norm_le
  · simpa only [norm_div, hz, div_one] using hw
  · intro he
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact zero_ne_one hz
    exact hne ((div_eq_one_iff_eq hz0).mp he)
lemma abs_argument_turns_lt_quarter {w : ℂ} (hw : 0 < w.re) :
    |Complex.arg w / (2 * Real.pi)| < 1 / 4 := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  linarith
theorem boundary_pathArgumentIncrement (p : AvoidingPathPoint)
    (hz : ‖p.val.2‖ = 1) (hend : p.val.1 1 = 0)
    (hclosed : ∀ t, ‖p.val.1 t‖ ≤ 1) :
    pathArgumentIncrement p = -Complex.arg (1 - p.val.1 0 / p.val.2) / (2 * Real.pi) := by
  have hz0 : p.val.2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hpos (t : PathTime) : 0 < (1 - p.val.1 t / p.val.2).re :=
    re_one_sub_div_pos (hclosed t) hz (fun h => p.property ⟨t, h⟩)
  let u : C(unitInterval, ℝ) :=
    ⟨fun t => circleRepresentative (normalizedArgument (-p.val.2)) +
      Complex.arg (1 - p.val.1 t / p.val.2) / (2 * Real.pi), by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact continuousAt_const.add
        (((Complex.continuousAt_arg (Or.inl (hpos t))).comp
          (f := fun t => 1 - p.val.1 t / p.val.2)
          ((continuous_const.sub (p.val.1.continuous.div_const p.val.2)).continuousAt)).div_const _)⟩
  have hproj (t : unitInterval) : (u t : UnitAddCircle) = pathArgument p t := by
    change ((circleRepresentative (normalizedArgument (-p.val.2)) +
      Complex.arg (1 - p.val.1 t / p.val.2) / (2 * Real.pi) : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, coe_circleRepresentative, ← normalizedArgument_eq,
      ← normalizedArgument_mul (neg_ne_zero.mpr hz0)
        (ne_of_apply_ne Complex.re (ne_of_gt (hpos t)))]
    congr 1
    change -p.val.2 * (1 - p.val.1 t / p.val.2) = p.val.1 t - p.val.2
    field_simp
    ring
  rw [pathArgumentIncrement, circlePathIncrement_eq_lift _ u hproj]
  simp only [u, ContinuousMap.coe_mk, hend, zero_div, sub_zero, Complex.arg_one, zero_div,
    add_zero]
  ring
theorem diskArcIndex_boundary_floor (p : AvoidingPathPoint) (θ : ℝ)
    (hstart : ‖p.val.1 0‖ = 1) (hz : ‖p.val.2‖ = 1) (hend : p.val.1 1 = 0)
    (hclosed : ∀ t, ‖p.val.1 t‖ ≤ 1)
    (hθ : (θ : UnitAddCircle) = normalizedArgument p.val.2) :
    diskArcIndex p θ = (⌊θ - circleRepresentative (normalizedArgument (p.val.1 0))⌋ : ℤ) := by
  obtain ⟨n, hn⟩ := diskArcIndex_integer p θ hstart hend hθ
  have hne : p.val.1 0 ≠ p.val.2 := fun h => p.property ⟨0, h⟩
  have hα := abs_argument_turns_lt_quarter (re_one_sub_div_pos hz.le hstart hne.symm)
  have hβ := abs_argument_turns_lt_quarter (re_one_sub_div_pos hstart.le hz hne)
  have hi := boundary_pathArgumentIncrement p hz hend hclosed
  have hform : diskArcIndex p θ =
      θ - circleRepresentative (normalizedArgument (p.val.1 0)) - 1 / 2 -
        Complex.arg (1 - p.val.2 / p.val.1 0) / (2 * Real.pi) +
        Complex.arg (1 - p.val.1 0 / p.val.2) / (2 * Real.pi) := by
    rw [diskArcIndex, diskInitialArgument, hi]
    ring
  have hn' : ⌊θ - circleRepresentative (normalizedArgument (p.val.1 0))⌋ = n :=
    Int.floor_eq_iff.mpr ⟨by linarith [(abs_lt.mp hα).1, (abs_lt.mp hβ).2],
      by linarith [(abs_lt.mp hα).2, (abs_lt.mp hβ).1]⟩
  rw [hn, hn']
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryIndexMean ===
section
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def boundaryIndexMean (β : ProbabilityMeasure UnitAddCircle) (x : ℝ) : ℝ :=
  ∫ a, (⌊x - unitCircleCut a⌋ : ℝ) ∂(β : Measure UnitAddCircle)
lemma measurable_boundaryIndex (x : ℝ) :
    Measurable (fun a : UnitAddCircle => (⌊x - unitCircleCut a⌋ : ℝ)) :=
  (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
    (measurable_const.sub measurable_unitCircleCut).floor
lemma boundaryIndex_bound (x : ℝ) (a : UnitAddCircle) :
    |(⌊x - unitCircleCut a⌋ : ℝ)| ≤ |x| + 2 := by
  have ha := unitCircleCut_mem a
  have hlo := Int.floor_le (x - unitCircleCut a)
  have hhi := Int.lt_floor_add_one (x - unitCircleCut a)
  apply abs_le.mpr
  constructor <;> linarith [ha.1, ha.2, le_abs_self x, neg_abs_le x]
lemma integrable_boundaryIndex (β : ProbabilityMeasure UnitAddCircle) (x : ℝ) :
    Integrable (fun a : UnitAddCircle => (⌊x - unitCircleCut a⌋ : ℝ))
      (β : Measure UnitAddCircle) :=
  Integrable.of_bound (measurable_boundaryIndex x).aestronglyMeasurable (|x| + 2)
    (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using boundaryIndex_bound x a)
lemma continuousAt_boundaryIndex (a : UnitAddCircle) (x : ℝ) (ha : a ≠ (x : UnitAddCircle)) :
    ContinuousAt (fun y : ℝ => (⌊y - unitCircleCut a⌋ : ℝ)) x := by
  let y := x - unitCircleCut a
  have hne : (⌊y⌋ : ℝ) ≠ y := by
    intro h
    have hx : x = unitCircleCut a + (⌊y⌋ : ℝ) := by dsimp [y] at h; linarith
    apply ha
    rw [hx, AddCircle.coe_add]
    have hn : ((⌊y⌋ : ℝ) : UnitAddCircle) = 0 :=
      (addCircle_eq_iff_exists_int 1 (⌊y⌋ : ℝ) 0).mpr ⟨⌊y⌋, by simp⟩
    rw [hn, add_zero]
    exact AddCircle.coe_equivIco.symm
  have hy : (⌊y⌋ : ℝ) < y := lt_of_le_of_ne (Int.floor_le y) hne
  have hn : Ico (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) ∈ 𝓝 y :=
    mem_of_superset (Ioo_mem_nhds hy (Int.lt_floor_add_one y)) Ioo_subset_Ico_self
  exact ((continuousOn_floor ⌊y⌋).continuousAt hn).comp
    (f := fun z : ℝ => z - unitCircleCut a) (continuous_id.sub continuous_const).continuousAt
theorem continuous_boundaryIndexMean (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] : Continuous (boundaryIndexMean β) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_dominated (bound := fun _ => |x| + 3)
  · exact Eventually.of_forall fun y => (measurable_boundaryIndex y).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    apply Eventually.of_forall
    intro a
    have hd : |y - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hb := boundaryIndex_bound y a
    have ha : |y| ≤ |y - x| + |x| := by
      simpa only [sub_add_cancel] using abs_add_le (y - x) x
    simpa only [Real.norm_eq_abs] using (show |(⌊y - unitCircleCut a⌋ : ℝ)| ≤ |x| + 3 by linarith)
  · exact integrable_const _
  · have ha : ∀ᵐ a ∂(β : Measure UnitAddCircle), a ≠ (x : UnitAddCircle) := by
      exact ae_iff.mpr (by simp)
    exact ha.mono fun a h => continuousAt_boundaryIndex a x h
theorem boundaryIndexMean_add_one (β : ProbabilityMeasure UnitAddCircle) (x : ℝ) :
    boundaryIndexMean β (x + 1) = boundaryIndexMean β x + 1 := by
  have he : (fun a : UnitAddCircle => (⌊x + 1 - unitCircleCut a⌋ : ℝ)) =
      fun a => (⌊x - unitCircleCut a⌋ : ℝ) + 1 := by
    funext a
    rw [show x + 1 - unitCircleCut a = (x - unitCircleCut a) + 1 by ring,
      Int.floor_add_one, Int.cast_add, Int.cast_one]
  simp only [boundaryIndexMean, he, integral_add (integrable_boundaryIndex β x)
    (integrable_const 1), integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]
theorem boundaryIndexMean_eq_cdf_sub_one (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    boundaryIndexMean β x = cdf (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ) x - 1 := by
  let S : Set UnitAddCircle := {a | unitCircleCut a ≤ x}
  have hS : MeasurableSet S := measurable_unitCircleCut measurableSet_Iic
  have hpos : ∀ᵐ a ∂(β : Measure UnitAddCircle), 0 < unitCircleCut a := by
    have ha : ∀ᵐ a ∂(β : Measure UnitAddCircle), a ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [ha] with a ha
    apply lt_of_le_of_ne (unitCircleCut_mem a).1
    intro he
    apply ha
    have hp : (unitCircleCut a : UnitAddCircle) = a := AddCircle.coe_equivIco
    simpa only [he.symm, AddCircle.coe_zero] using hp.symm
  have he : (fun a : UnitAddCircle => (⌊x - unitCircleCut a⌋ : ℝ)) =ᵐ[(β : Measure UnitAddCircle)]
      fun a => S.indicator (fun _ => (1 : ℝ)) a - 1 := by
    filter_upwards [hpos] with a ha
    have hlt := (unitCircleCut_mem a).2
    by_cases hax : unitCircleCut a ≤ x
    · have hf : ⌊x - unitCircleCut a⌋ = (0 : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by simp only [Int.cast_zero]; linarith,
          by simp only [Int.cast_zero]; linarith [hx.2]⟩
      simp [S, hax, hf]
    · have hf : ⌊x - unitCircleCut a⌋ = (-1 : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1],
          by norm_num; linarith [lt_of_not_ge hax]⟩
      simp [S, hax, hf]
  calc
    boundaryIndexMean β x = ∫ a, S.indicator (fun _ => (1 : ℝ)) a - 1 ∂(β : Measure UnitAddCircle) :=
      integral_congr_ae he
    _ = (β : Measure UnitAddCircle).real S - 1 := by
      rw [integral_sub ((integrable_const 1).indicator hS) (integrable_const 1)]
      change (∫ a, S.indicator (1 : UnitAddCircle → ℝ) a ∂(β : Measure UnitAddCircle)) -
        (∫ _a : UnitAddCircle, (1 : ℝ) ∂(β : Measure UnitAddCircle)) = _
      rw [integral_indicator_one hS, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    _ = cdf (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ) x - 1 := by
      rw [cdf_eq_real]
      simp only [measureReal_def]
      rw [ProbabilityMeasure.map_apply' β
        measurable_unitCircleCut.aemeasurable measurableSet_Iic]
      rfl
theorem boundaryIndexMean_increment_measure (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (boundaryIndexMean β y - boundaryIndexMean β x) =
      (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ) (Ioc x y) := by
  rw [boundaryIndexMean_eq_cdf_sub_one β hx, boundaryIndexMean_eq_cdf_sub_one β hy]
  simp only [sub_sub_sub_cancel_right]
  calc
    _ = (cdf (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ)).measure (Ioc x y) :=
      ((cdf (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ)).measure_Ioc x y).symm
    _ = _ := by rw [measure_cdf]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryStieltjes ===
section
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem monotone_boundaryIndexMean (β : ProbabilityMeasure UnitAddCircle) :
    Monotone (boundaryIndexMean β) := by
  intro x y hxy
  apply integral_mono (integrable_boundaryIndex β x) (integrable_boundaryIndex β y)
  intro a
  change (⌊x - unitCircleCut a⌋ : ℝ) ≤ (⌊y - unitCircleCut a⌋ : ℝ)
  exact_mod_cast Int.floor_mono (sub_le_sub_right hxy (unitCircleCut a))
public def boundaryIndexStieltjes (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] : StieltjesFunction ℝ where
  toFun := boundaryIndexMean β
  mono' := monotone_boundaryIndexMean β
  right_continuous' := fun _ => (continuous_boundaryIndexMean β).continuousAt.continuousWithinAt
theorem boundaryIndexStieltjes_unit_mass (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] (x : ℝ) :
    (boundaryIndexStieltjes β).measure (Ioc x (x + 1)) = 1 := by
  rw [StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (boundaryIndexMean β (x + 1) - boundaryIndexMean β x) = 1
  rw [boundaryIndexMean_add_one]
  simp
theorem boundaryIndexStieltjes_restrict (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] :
    (boundaryIndexStieltjes β).measure.restrict (Ioc (0 : ℝ) 1) =
      (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ) := by
  have heq : (boundaryIndexStieltjes β).measure.restrict (Ioc (0 : ℝ) 1) =
      (β.map measurable_unitCircleCut.aemeasurable : Measure ℝ).restrict (Ioc (0 : ℝ) 1) := by
    apply Measure.ext_of_Ioc
    intro a b _hab
    simp only [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
    by_cases h : min b 1 ≤ max a 0
    · simp only [Ioc_eq_empty_of_le h, measure_empty]
    · have hx : max a 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, ((not_le.mp h).trans_le (min_le_right _ _)).le⟩
      have hy : min b 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_max_right _ _).trans (not_le.mp h).le, min_le_right _ _⟩
      rw [StieltjesFunction.measure_Ioc]
      exact boundaryIndexMean_increment_measure β hx hy
  rw [heq]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_unitCircleCut.aemeasurable measurableSet_Ioc).mpr
  have ha : ∀ᵐ a ∂(β : Measure UnitAddCircle), a ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [ha] with a ha
  refine ⟨lt_of_le_of_ne (unitCircleCut_mem a).1 ?_, (unitCircleCut_mem a).2.le⟩
  intro h
  apply ha
  have hp : (unitCircleCut a : UnitAddCircle) = a := AddCircle.coe_equivIco
  simpa only [h.symm, AddCircle.coe_zero] using hp.symm
theorem boundaryIndexStieltjes_integral (β : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (β : Measure UnitAddCircle)] (φ : ℝ → ℝ) :
    ∫ x in Ioc (0 : ℝ) 1, φ x ∂(boundaryIndexStieltjes β).measure =
      ∫ x, φ x ∂(β.map measurable_unitCircleCut.aemeasurable : Measure ℝ) := by
  rw [boundaryIndexStieltjes_restrict]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanArcIndex ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def meanDiskArcIndex (η : ProbabilityMeasure C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) : ℝ :=
  ∫ γ, totalDiskArcIndex γ p ∂(η : Measure C(PathTime, ℂ))
theorem meanDiskArcIndex_translate (η : ProbabilityMeasure C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) (n : ℤ)
    (hi : Integrable (fun γ => totalDiskArcIndex γ p) (η : Measure C(PathTime, ℂ))) :
    meanDiskArcIndex η (p.translate n) = meanDiskArcIndex η p + (n : ℝ) := by
  simp only [meanDiskArcIndex, totalDiskArcIndex_translate,
    integral_add hi (integrable_const (n : ℝ)), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
theorem measurable_arcStartingAngle :
    Measurable (fun γ : C(PathTime, ℂ) => normalizedArgument (γ 0)) :=
  measurable_normalizedArgument.comp (continuous_eval_const 0).measurable
public def arcStartingAngleLaw (η : ProbabilityMeasure C(PathTime, ℂ)) : ProbabilityMeasure UnitAddCircle :=
  η.map measurable_arcStartingAngle.aemeasurable
theorem totalDiskArcIndex_boundary_ae (η : ProbabilityMeasure C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) (hp : ‖p.base‖ = 1)
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)),
      ‖γ 0‖ = 1 ∧ γ 1 = 0 ∧ ∀ t, ‖γ t‖ ≤ 1)
    (hmiss : pathHitProbability η p.base = 0) :
    (fun γ => totalDiskArcIndex γ p) =ᵐ[(η : Measure C(PathTime, ℂ))]
      fun γ => (⌊p.height - unitCircleCut (normalizedArgument (γ 0))⌋ : ℝ) := by
  have hav : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)), (γ, p.base) ∉ pathHitSet := by
    apply ae_iff.mpr
    simpa only [pathHitProbability, pathHitSet, mem_ofPred_eq, not_not] using hmiss
  filter_upwards [hη, hav] with γ hγ ha
  rw [totalDiskArcIndex_of_avoids γ p ha]
  exact diskArcIndex_boundary_floor ⟨(γ, p.base), ha⟩ p.height hγ.1 hp hγ.2.1 hγ.2.2 p.height_projects
theorem integrable_totalDiskArcIndex_boundary (η : ProbabilityMeasure C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) (hp : ‖p.base‖ = 1)
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)),
      ‖γ 0‖ = 1 ∧ γ 1 = 0 ∧ ∀ t, ‖γ t‖ ≤ 1)
    (hmiss : pathHitProbability η p.base = 0) :
    Integrable (fun γ => totalDiskArcIndex γ p) (η : Measure C(PathTime, ℂ)) := by
  apply Integrable.of_bound
    (measurable_totalDiskArcIndex.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (|p.height| + 2)
  filter_upwards [totalDiskArcIndex_boundary_ae η p hp hη hmiss] with γ hγ
  change ‖totalDiskArcIndex γ p‖ ≤ |p.height| + 2
  simpa only [hγ, Real.norm_eq_abs] using boundaryIndex_bound p.height (normalizedArgument (γ 0))
theorem meanDiskArcIndex_boundary (η : ProbabilityMeasure C(PathTime, ℂ))
    (p : CircleLiftCover normalizedArgument) (hp : ‖p.base‖ = 1)
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)),
      ‖γ 0‖ = 1 ∧ γ 1 = 0 ∧ ∀ t, ‖γ t‖ ≤ 1)
    (hmiss : pathHitProbability η p.base = 0) :
    meanDiskArcIndex η p = boundaryIndexMean (arcStartingAngleLaw η) p.height := by
  rw [meanDiskArcIndex, integral_congr_ae (totalDiskArcIndex_boundary_ae η p hp hη hmiss)]
  symm
  rw [boundaryIndexMean, arcStartingAngleLaw, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_arcStartingAngle.aemeasurable
      (measurable_boundaryIndex p.height).aestronglyMeasurable]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CenteredArcLaw ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
lemma terminalArcSet_mapsTo_closure {V : Set Sphere} {b : Sphere}
    {γ : C(PathTime, Sphere)} (hγ : γ ∈ terminalArcSet V b) (hb : b ∈ V) :
    MapsTo γ univ (closure V) := by
  intro t _
  by_cases h0 : t = ⊥
  · exact h0 ▸ frontier_subset_closure hγ.2.1
  by_cases h1 : t = ⊤
  · exact h1 ▸ hγ.2.2.1.symm ▸ subset_closure hb
  exact subset_closure (hγ.2.2.2 ⟨lt_of_le_of_ne bot_le (Ne.symm h0),
    lt_of_le_of_ne le_top h1⟩)
public def diskTerminalArcSet : Set C(PathTime, ℂ) :=
  {γ | Injective γ ∧ ‖γ 0‖ = 1 ∧ γ 1 = 0 ∧
    ∀ t ∈ Ioo (0 : PathTime) 1, ‖γ t‖ < 1}
theorem centeredJordanPath_mem (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)))
    {γ : C(PathTime, Sphere)}
    (hγ : γ ∈ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b) :
    F.comp γ ∈ diskTerminalArcSet := by
  have hcl := terminalArcSet_mapsTo_closure hγ hb
  have he (t : PathTime) : (F.comp γ) t = centeredJordanCoordinate K b (γ t) :=
    hF (hcl (mem_univ t))
  refine ⟨fun s t h => hγ.1 ?_, ?_, ?_, ?_⟩
  · exact centeredJordanCoordinate_injOn K hb (hcl (mem_univ s))
      (hcl (mem_univ t)) ((he s).symm.trans (h.trans (he t)))
  · rw [he]
    exact centeredJordanCoordinate_norm_boundary K hb hγ.2.1
  · rw [he]
    change centeredJordanCoordinate K b (γ ⊤) = 0
    rw [hγ.2.2.1, centeredJordanCoordinate_self]
  · intro t ht
    rw [he]
    exact diskCentering_norm_lt (sphereJordanCoordinate_norm_lt K hb)
      (sphereJordanCoordinate_norm_lt K (hγ.2.2.2 ht))
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
public def centeredArcLaw (η : ProbabilityMeasure C(PathTime, Sphere)) (F : C(Sphere, ℂ)) :
    ProbabilityMeasure C(PathTime, ℂ) := η.map F.continuous_postcomp.measurable.aemeasurable
theorem centeredArcLaw_hit (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)))
    (η : ProbabilityMeasure C(PathTime, Sphere))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, Sphere)),
      γ ∈ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b)
    {x : Sphere} (hx : x ∈ closure (((↑) : ℂ → Sphere) '' jordanInterior K)) :
    pathHitProbability (centeredArcLaw η F) (centeredJordanCoordinate K b x) =
      pathHitProbability η x := by
  rw [pathHitProbability, centeredArcLaw, ProbabilityMeasure.map_apply' η
    F.continuous_postcomp.measurable.aemeasurable (isClosed_paths_hitting _).measurableSet]
  apply measure_congr
  filter_upwards [hη] with γ hγ
  apply propext
  change (∃ t, F (γ t) = centeredJordanCoordinate K b x) ↔ ∃ t, γ t = x
  constructor
  · rintro ⟨t, ht⟩
    have hcl := terminalArcSet_mapsTo_closure hγ hb (mem_univ t)
    exact ⟨t, centeredJordanCoordinate_injOn K hb hcl hx ((hF hcl).symm.trans ht)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, hF (terminalArcSet_mapsTo_closure hγ hb (mem_univ t))⟩
theorem exists_centered_compact_arc_law (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (A : Set C(PathTime, Sphere)) (hA : IsCompact A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b)
    (η : ProbabilityMeasure C(PathTime, Sphere))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, Sphere)), γ ∈ A) :
    ∃ (L : Set C(PathTime, ℂ)) (ν : ProbabilityMeasure C(PathTime, ℂ)),
      IsCompact L ∧ L ⊆ diskTerminalArcSet ∧
      (∀ᵐ γ ∂(ν : Measure C(PathTime, ℂ)), γ ∈ L) ∧
      ∀ x ∈ closure (((↑) : ℂ → Sphere) '' jordanInterior K),
        pathHitProbability ν (centeredJordanCoordinate K b x) = pathHitProbability η x := by
  obtain ⟨F, hF⟩ := exists_centeredJordanExtension K hb
  let L := F.comp '' A
  have hL : IsCompact L := hA.image F.continuous_postcomp
  refine ⟨L, centeredArcLaw η F, hL, ?_, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact centeredJordanPath_mem K hb F hF (hAS hγ)
  · rw [centeredArcLaw, ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff F.continuous_postcomp.measurable.aemeasurable hL.measurableSet).mpr
    exact hη.mono fun γ hγ => mem_image_of_mem F.comp hγ
  · intro x hx
    exact centeredArcLaw_hit K hb F hF η (hη.mono fun _ h => hAS h) hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DiskStartLaw ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem normalizedArgument_injOn_unit_sphere :
    InjOn normalizedArgument {z : ℂ | ‖z‖ = 1} := by
  intro z hz w hw h
  apply Complex.ext_norm_arg (hz.trans hw.symm)
  apply Complex.arg_coe_angle_eq_iff.mp
  exact (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective h
theorem diskStartingAngleLaw_atomless (η : ProbabilityMeasure C(PathTime, ℂ))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)), ‖γ 0‖ = 1)
    (havoid : ∀ z : ℂ, ‖z‖ = 1 → pathHitProbability η z = 0) :
    NullSingletonClass (arcStartingAngleLaw η : Measure UnitAddCircle) := by
  constructor
  intro θ
  rw [arcStartingAngleLaw, ProbabilityMeasure.map_apply' η
    measurable_arcStartingAngle.aemeasurable (measurableSet_singleton θ)]
  by_cases hz : ∃ z : ℂ, ‖z‖ = 1 ∧ normalizedArgument z = θ
  · obtain ⟨z, hz, hθ⟩ := hz
    apply le_antisymm ?_ bot_le
    calc
      (η : Measure C(PathTime, ℂ))
          ((fun γ => normalizedArgument (γ 0)) ⁻¹' {θ}) ≤ pathHitProbability η z := by
        apply measure_mono_ae
        filter_upwards [hη] with γ hγ he
        exact ⟨0, normalizedArgument_injOn_unit_sphere hγ hz (he.trans hθ.symm)⟩
      _ = 0 := havoid z hz
  · apply measure_mono_null (t := {γ : C(PathTime, ℂ) | ¬ ‖γ 0‖ = 1})
    · intro γ he hγ
      exact hz ⟨γ 0, hγ, he⟩
    · exact ae_iff.mp hη
theorem diskTerminalArc_norm_le {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet)
    (t : PathTime) : ‖γ t‖ ≤ 1 := by
  by_cases h0 : t = 0
  · simpa only [h0, hγ.2.1] using (le_refl (1 : ℝ))
  by_cases h1 : t = 1
  · simp only [h1, hγ.2.2.1, norm_zero, zero_le_one]
  exact (hγ.2.2.2 t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
    lt_of_le_of_ne (unitInterval.le_one t) h1⟩).le
theorem diskArcLaw_boundary_data (η : ProbabilityMeasure C(PathTime, ℂ))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)), γ ∈ diskTerminalArcSet)
    (havoid : ∀ z : ℂ, ‖z‖ = 1 → pathHitProbability η z = 0) :
    NullSingletonClass (arcStartingAngleLaw η : Measure UnitAddCircle) ∧
    ∀ p : CircleLiftCover normalizedArgument, ‖p.base‖ = 1 →
      Integrable (fun γ => totalDiskArcIndex γ p) (η : Measure C(PathTime, ℂ)) ∧
      meanDiskArcIndex η p = boundaryIndexMean (arcStartingAngleLaw η) p.height := by
  refine ⟨diskStartingAngleLaw_atomless η (hη.mono fun _ h => h.2.1) havoid, ?_⟩
  intro p hp
  have hg : ∀ᵐ γ ∂(η : Measure C(PathTime, ℂ)),
      ‖γ 0‖ = 1 ∧ γ 1 = 0 ∧ ∀ t, ‖γ t‖ ≤ 1 :=
    hη.mono fun _ h => ⟨h.2.1, h.2.2.1, diskTerminalArc_norm_le h⟩
  exact ⟨integrable_totalDiskArcIndex_boundary η p hp hg (havoid _ hp),
    meanDiskArcIndex_boundary η p hp hg (havoid _ hp)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CenteredBoundary ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem standardCirclePoint_normalizedArgument {z : ℂ} (hz : ‖z‖ = 1) :
    standardCirclePoint (normalizedArgument z) = z := by
  change (Circle.exp (Complex.arg z * ((2 * Real.pi)⁻¹ * 1) *
    ((1 : ℝ)⁻¹ * (2 * Real.pi))) : ℂ) = z
  have he : Complex.arg z * ((2 * Real.pi)⁻¹ * 1) *
      ((1 : ℝ)⁻¹ * (2 * Real.pi)) = Complex.arg z := by
    field_simp
  rw [he]
  exact congrArg ((↑) : Circle → ℂ)
    (Circle.exp_arg ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩)
@[simp] theorem normalizedArgument_standardCirclePoint (θ : UnitAddCircle) :
    normalizedArgument (standardCirclePoint θ) = θ := by
  apply standardCirclePoint_injective
  exact standardCirclePoint_normalizedArgument (Circle.norm_coe _)
public def centeredJordanBoundary (K : ℂ ≃ₜ ℂ) (b : Sphere) (θ : UnitAddCircle) : Sphere :=
  ((K (diskCentering (-sphereJordanCoordinate K b) (standardCirclePoint θ)) : ℂ) : Sphere)
theorem continuous_centeredJordanBoundary (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) :
    Continuous (centeredJordanBoundary K b) := by
  have ha : ‖-sphereJordanCoordinate K b‖ < 1 := by
    simpa only [norm_neg] using sphereJordanCoordinate_norm_lt K hb
  apply OnePoint.continuous_coe.comp
  apply K.continuous.comp
  apply (continuousOn_diskCentering ha).comp_continuous
    (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous)
  intro θ
  exact mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le
theorem centeredJordanBoundary_mem_frontier (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) (θ : UnitAddCircle) :
    centeredJordanBoundary K b θ ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K) := by
  rw [frontier_sphere_image_jordanInterior, frontier_jordanInterior]
  refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
  apply mem_sphere_zero_iff_norm.mpr
  apply diskCentering_norm_eq_one
  · simpa only [norm_neg] using sphereJordanCoordinate_norm_lt K hb
  · exact Circle.norm_coe _
theorem centeredJordanCoordinate_boundary (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) (θ : UnitAddCircle) :
    centeredJordanCoordinate K b (centeredJordanBoundary K b θ) = standardCirclePoint θ := by
  change diskCentering (sphereJordanCoordinate K b)
    (K.symm (K (diskCentering (-sphereJordanCoordinate K b) (standardCirclePoint θ)))) = _
  rw [K.symm_apply_apply]
  have h := diskCentering_inverse
    (a := -sphereJordanCoordinate K b) (z := standardCirclePoint θ)
    (by simpa only [norm_neg] using sphereJordanCoordinate_norm_lt K hb)
    (Circle.norm_coe _).le
  simpa only [neg_neg] using h
theorem centeredJordanBoundary_inverse (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K) {x : Sphere}
    (hx : x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K)) :
    centeredJordanBoundary K b (normalizedArgument (centeredJordanCoordinate K b x)) = x := by
  apply centeredJordanCoordinate_injOn K hb
    (frontier_subset_closure (centeredJordanBoundary_mem_frontier K hb _))
    (frontier_subset_closure hx)
  rw [centeredJordanCoordinate_boundary K hb,
    standardCirclePoint_normalizedArgument (centeredJordanCoordinate_norm_boundary K hb hx)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SimpleLoopCircle ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def circleOfClosedPath {a : ℂ} (p : Path a a) : C(UnitAddCircle, ℂ) :=
  ⟨AddCircle.liftIco 1 0 p.extend,
    AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
theorem circleOfClosedPath_apply {a : ℂ} (p : Path a a) (θ : UnitAddCircle) :
    circleOfClosedPath p θ = p ⟨unitCircleCut θ,
      (unitCircleCut_mem θ).1, (unitCircleCut_mem θ).2.le⟩ := by
  exact p.extend_apply ⟨(unitCircleCut_mem θ).1, (unitCircleCut_mem θ).2.le⟩
theorem circleOfClosedPath_injective {a : ℂ} (p : Path a a)
    (hp : ∀ s t : PathTime, s < 1 → t < 1 → p s = p t → s = t) :
    Injective (circleOfClosedPath p) := by
  intro θ φ h
  rw [circleOfClosedPath_apply, circleOfClosedPath_apply] at h
  have he := hp _ _ (unitCircleCut_mem θ).2 (unitCircleCut_mem φ).2 h
  apply unitCircleCut_injective
  exact congrArg (fun t : PathTime => (t : ℝ)) he
theorem circleOfClosedPath_range {a : ℂ} (p : Path a a) :
    range (circleOfClosedPath p) = range p := by
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    rw [circleOfClosedPath_apply]
    exact mem_range_self _
  · rintro _ ⟨t, rfl⟩
    by_cases ht : t < 1
    · refine ⟨((t : ℝ) : UnitAddCircle), ?_⟩
      rw [circleOfClosedPath_apply]
      congr 1
      apply Subtype.ext
      change unitCircleCut ((t : ℝ) : UnitAddCircle) = (t : ℝ)
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
        (show (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) from ⟨t.property.1, by simpa using ht⟩))
    · have ht1 : t = 1 := le_antisymm le_top (not_lt.mp ht)
      refine ⟨0, ?_⟩
      rw [ht1, p.target, circleOfClosedPath_apply]
      have hc : unitCircleCut (0 : UnitAddCircle) = 0 := by
        exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
          (show (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) by constructor <;> norm_num))
      have he : (⟨unitCircleCut (0 : UnitAddCircle),
          (unitCircleCut_mem 0).1, (unitCircleCut_mem 0).2.le⟩ : PathTime) = 0 :=
        Subtype.ext hc
      rw [he, p.source]
theorem exists_schoenflies_of_simple_closed_path (hsch : PlanarSchoenflies)
    {a : ℂ} (p : Path a a)
    (hp : ∀ s t : PathTime, s < 1 → t < 1 → p s = p t → s = t) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle,
      H z = circleOfClosedPath p ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) := by
  exact hsch _ ((circleOfClosedPath p).continuous.comp
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous)
    ((circleOfClosedPath_injective p hp).comp
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TwoArcSimpleLoop ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem two_arc_loop_injective_before_end {a b : ℂ} (p : Path a b) (q : Path b a)
    (hp : Injective p) (hq : Injective q)
    (hmeet : ∀ s t : PathTime, p s = q t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) :
    ∀ s t : PathTime, s < 1 → t < 1 → (p.trans q) s = (p.trans q) t → s = t := by
  intro s t hs1 ht1 he
  have hs' : (s : ℝ) < 1 := hs1
  have ht' : (t : ℝ) < 1 := ht1
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with hs ht
  · have h := congrArg Subtype.val (hp he)
    apply Subtype.ext
    change 2 * (s : ℝ) = 2 * (t : ℝ) at h
    linarith
  · rcases hmeet _ _ he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h := congrArg Subtype.val hb
      change 2 * (t : ℝ) - 1 = 0 at h
      linarith
    · have h := congrArg Subtype.val hb
      change 2 * (t : ℝ) - 1 = 1 at h
      linarith
  · rcases hmeet _ _ he.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h := congrArg Subtype.val hb
      change 2 * (s : ℝ) - 1 = 0 at h
      linarith
    · have h := congrArg Subtype.val hb
      change 2 * (s : ℝ) - 1 = 1 at h
      linarith
  · have h := congrArg Subtype.val (hq he)
    apply Subtype.ext
    change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at h
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryClosingArc ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
@[simp] theorem standardCirclePoint_zero : standardCirclePoint 0 = 1 := by
  simp only [standardCirclePoint, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero, Circle.coe_one]
theorem boundary_angle_pos {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    0 < unitCircleCut (normalizedArgument a) := by
  apply lt_of_le_of_ne (unitCircleCut_mem _).1
  intro h
  apply ha1
  rw [← standardCirclePoint_normalizedArgument ha]
  have he : normalizedArgument a = 0 := by
    have hc : (unitCircleCut (normalizedArgument a) : UnitAddCircle) = normalizedArgument a :=
      AddCircle.coe_equivIco
    rw [← h] at hc
    exact hc.symm
  rw [he, standardCirclePoint_zero]
theorem boundary_arc_parameter_mem {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) (t : PathTime) :
    unitCircleCut (normalizedArgument a) * (t : ℝ) ∈ Ico (0 : ℝ) 1 := by
  have hpos := boundary_angle_pos ha ha1
  exact ⟨mul_nonneg hpos.le t.property.1,
    (mul_le_of_le_one_right hpos.le t.property.2).trans_lt (unitCircleCut_mem _).2⟩
public def boundaryClosingArc (a : ℂ) (ha : ‖a‖ = 1) : Path 1 a where
  toFun t := standardCirclePoint ((unitCircleCut (normalizedArgument a) * (t : ℝ) : ℝ) : UnitAddCircle)
  continuous_toFun :=
    (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous).comp
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source' := by
    change standardCirclePoint ((unitCircleCut (normalizedArgument a) * 0 : ℝ) : UnitAddCircle) = 1
    simp only [mul_zero, AddCircle.coe_zero, standardCirclePoint_zero]
  target' := by
    change standardCirclePoint ((unitCircleCut (normalizedArgument a) * 1 : ℝ) : UnitAddCircle) = a
    simp only [mul_one]
    rw [show (unitCircleCut (normalizedArgument a) : UnitAddCircle) = normalizedArgument a from
      AddCircle.coe_equivIco]
    exact standardCirclePoint_normalizedArgument ha
theorem boundaryClosingArc_norm (a : ℂ) (ha : ‖a‖ = 1) (t : PathTime) :
    ‖boundaryClosingArc a ha t‖ = 1 := Circle.norm_coe _
theorem boundaryClosingArc_injective {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    Injective (boundaryClosingArc a ha) := by
  intro s t he
  have hc := standardCirclePoint_injective he
  have hs : unitCircleCut (normalizedArgument a) * (s : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
    simpa only [zero_add] using boundary_arc_parameter_mem ha ha1 s
  have ht : unitCircleCut (normalizedArgument a) * (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
    simpa only [zero_add] using boundary_arc_parameter_mem ha ha1 t
  have hst := (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).mp hc
  apply Subtype.ext
  exact mul_left_cancel₀ (ne_of_gt (boundary_angle_pos ha ha1)) hst
theorem crosscut_boundary_intersections {a : ℂ} (p : Path a 1)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    ∀ s t : PathTime, p s = boundaryClosingArc a ha t →
      (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  intro s t he
  have hi := boundaryClosingArc_injective ha ha1
  by_cases hs0 : s = 0
  · right
    refine ⟨hs0, hi ?_⟩
    simpa only [hs0, p.source, (boundaryClosingArc a ha).target] using he.symm
  by_cases hs1 : s = 1
  · left
    refine ⟨hs1, hi ?_⟩
    simpa only [hs1, p.target, (boundaryClosingArc a ha).source] using he.symm
  have hh := hp s ⟨lt_of_le_of_ne bot_le (Ne.symm hs0), lt_of_le_of_ne le_top hs1⟩
  rw [he, boundaryClosingArc_norm] at hh
  exact (lt_irrefl _ hh).elim
theorem exists_schoenflies_of_disk_crosscut (hsch : PlanarSchoenflies)
    {a : ℂ} (p : Path a 1) (hi : Injective p)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle,
      H z = circleOfClosedPath (p.trans (boundaryClosingArc a ha))
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) := by
  apply exists_schoenflies_of_simple_closed_path hsch
  exact two_arc_loop_injective_before_end p (boundaryClosingArc a ha) hi
    (boundaryClosingArc_injective ha ha1) (crosscut_boundary_intersections p hp ha ha1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HalfPlaneDisk ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def halfPlaneDisk (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)
theorem halfPlaneDisk_den_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at hi
  linarith
theorem halfPlaneDisk_normSq (z : ℂ) :
    Complex.normSq (z + Complex.I) - Complex.normSq (z - Complex.I) = 4 * z.im := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring
theorem halfPlaneDisk_norm_le {z : ℂ} (hz : 0 ≤ z.im) : ‖halfPlaneDisk z‖ ≤ 1 := by
  have hn := halfPlaneDisk_normSq z
  simp only [← Complex.sq_norm] at hn
  have hb : ‖z - Complex.I‖ ≤ ‖z + Complex.I‖ := by
    nlinarith [norm_nonneg (z - Complex.I), norm_nonneg (z + Complex.I)]
  rw [halfPlaneDisk, norm_div]
  exact (div_le_one (norm_pos_iff.mpr (halfPlaneDisk_den_ne_zero hz))).mpr hb
theorem halfPlaneDisk_norm_lt {z : ℂ} (hz : 0 < z.im) : ‖halfPlaneDisk z‖ < 1 := by
  have hn := halfPlaneDisk_normSq z
  simp only [← Complex.sq_norm] at hn
  have hb : ‖z - Complex.I‖ < ‖z + Complex.I‖ := by
    nlinarith [norm_nonneg (z - Complex.I), norm_nonneg (z + Complex.I)]
  rw [halfPlaneDisk, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (halfPlaneDisk_den_ne_zero hz.le))).mpr hb
theorem halfPlaneDisk_norm_eq {z : ℂ} (hz : z.im = 0) : ‖halfPlaneDisk z‖ = 1 := by
  have hn := halfPlaneDisk_normSq z
  simp only [← Complex.sq_norm, hz, mul_zero] at hn
  have hb : ‖z - Complex.I‖ = ‖z + Complex.I‖ := by
    nlinarith [norm_nonneg (z - Complex.I), norm_nonneg (z + Complex.I)]
  rw [halfPlaneDisk, norm_div, hb,
    div_self (norm_ne_zero_iff.mpr (halfPlaneDisk_den_ne_zero hz.ge))]
theorem continuousOn_halfPlaneDisk : ContinuousOn halfPlaneDisk {z : ℂ | 0 ≤ z.im} :=
  (continuous_id.sub continuous_const).continuousOn.div
    (continuous_id.add continuous_const).continuousOn (fun _ h => halfPlaneDisk_den_ne_zero h)
theorem halfPlaneDisk_injOn : InjOn halfPlaneDisk {z : ℂ | 0 ≤ z.im} := by
  intro z hz w hw he
  have hc := (div_eq_div_iff (halfPlaneDisk_den_ne_zero hz)
    (halfPlaneDisk_den_ne_zero hw)).mp he
  have h : (z - w) * (2 * Complex.I) = 0 := by
    calc
      _ = (z - Complex.I) * (w + Complex.I) - (w - Complex.I) * (z + Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by simp))
theorem halfPlaneDisk_sub_one {z : ℂ} (hz : 0 ≤ z.im) :
    halfPlaneDisk z - 1 = (-2 * Complex.I) / (z + Complex.I) := by
  unfold halfPlaneDisk
  field_simp [halfPlaneDisk_den_ne_zero hz]
  ring
theorem halfPlaneDisk_ne_one {z : ℂ} (hz : 0 ≤ z.im) : halfPlaneDisk z ≠ 1 := by
  intro h
  have he := halfPlaneDisk_sub_one hz
  rw [h, sub_self, eq_comm, div_eq_zero_iff] at he
  rcases he with he | he
  · simp at he
  · exact halfPlaneDisk_den_ne_zero hz he
theorem halfPlaneDisk_dist_one_le {z : ℂ} (hz : 0 ≤ z.im) :
    dist (halfPlaneDisk z) 1 ≤ 2 / (z.im + 1) := by
  rw [dist_eq_norm, halfPlaneDisk_sub_one hz, norm_div, norm_mul]
  have hd : z.im + 1 ≤ ‖z + Complex.I‖ := by
    simpa only [Complex.add_im, Complex.I_im] using Complex.im_le_norm (z + Complex.I)
  have hp : 0 < z.im + 1 := by linarith
  simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hp hd
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.CayleyBoundaryOrder ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def cayleyBoundaryAngle (x : ℝ) : ℝ := unitCircleCut (normalizedArgument (halfPlaneDisk x))
theorem cayleyBoundary_norm (x : ℝ) : ‖halfPlaneDisk x‖ = 1 :=
  halfPlaneDisk_norm_eq (by simp)
theorem cayleyBoundary_ne_one (x : ℝ) : halfPlaneDisk x ≠ 1 :=
  halfPlaneDisk_ne_one (by simp)
theorem continuous_cayleyBoundaryAngle : Continuous cayleyBoundaryAngle := by
  have hM : Continuous (fun x : ℝ => halfPlaneDisk x) :=
    continuousOn_halfPlaneDisk.comp_continuous Complex.continuous_ofReal (by intro x; simp)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hn : halfPlaneDisk (x : ℂ) ≠ 0 := by
    intro he
    have hh := cayleyBoundary_norm x
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  have hzero : normalizedArgument (halfPlaneDisk x) ≠ (0 : ℝ) := by
    intro he
    apply cayleyBoundary_ne_one x
    rw [← standardCirclePoint_normalizedArgument (cayleyBoundary_norm x), he,
      AddCircle.coe_zero, standardCirclePoint_zero]
  exact continuous_subtype_val.continuousAt.comp
    ((AddCircle.continuousAt_equivIco (1 : ℝ) 0 hzero).comp
      (f := fun y : ℝ => normalizedArgument (halfPlaneDisk y))
      ((continuousAt_normalizedArgument hn).comp (f := fun y : ℝ => halfPlaneDisk y) hM.continuousAt))
theorem cayleyBoundaryAngle_injective : Injective cayleyBoundaryAngle := by
  intro x y he
  have ha := normalizedArgument_injOn_unit_sphere (cayleyBoundary_norm x)
    (cayleyBoundary_norm y) (unitCircleCut_injective he)
  exact Complex.ofReal_injective (halfPlaneDisk_injOn (by simp) (by simp) ha)
theorem cayleyBoundaryAngle_zero : cayleyBoundaryAngle 0 = 1 / 2 := by
  have hM : halfPlaneDisk 0 = -1 := by simp [halfPlaneDisk]
  have hπ : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp
  unfold cayleyBoundaryAngle
  rw [Complex.ofReal_zero, hM, normalizedArgument_eq, Complex.arg_neg_one, hπ]
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
    (show (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) by constructor <;> norm_num))
theorem cayleyBoundaryAngle_one : cayleyBoundaryAngle 1 = 3 / 4 := by
  have hM : halfPlaneDisk 1 = -Complex.I := by
    unfold halfPlaneDisk
    apply (div_eq_iff (halfPlaneDisk_den_ne_zero (z := 1) (by simp))).mpr
    rw [mul_add]
    simp only [neg_mul, mul_one, Complex.I_mul_I, neg_neg]
    ring
  have hπ : -(Real.pi / 2) / (2 * Real.pi) = -(1 / 4) := by field_simp; ring
  have hc : ((-(1 / 4) : ℝ) : UnitAddCircle) = ((3 / 4 : ℝ) : UnitAddCircle) :=
    (addCircle_eq_iff_exists_int 1 _ _).mpr ⟨-1, by norm_num⟩
  unfold cayleyBoundaryAngle
  rw [Complex.ofReal_one, hM, normalizedArgument_eq, Complex.arg_neg_I, hπ, hc]
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
    (show (3 / 4 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) by constructor <;> norm_num))
theorem strictMono_cayleyBoundaryAngle : StrictMono cayleyBoundaryAngle := by
  rcases continuous_cayleyBoundaryAngle.strictMono_of_inj cayleyBoundaryAngle_injective with h | h
  · exact h
  · have hh := h (show (0 : ℝ) < 1 by norm_num)
    rw [cayleyBoundaryAngle_zero, cayleyBoundaryAngle_one] at hh
    norm_num at hh
theorem cayleyBoundary_mem_closingArc (a x : ℝ) :
    halfPlaneDisk x ∈ range (boundaryClosingArc (halfPlaneDisk a) (cayleyBoundary_norm a)) ↔ x ≤ a := by
  let A := cayleyBoundaryAngle a
  have hA : 0 < A := boundary_angle_pos (cayleyBoundary_norm a) (cayleyBoundary_ne_one a)
  constructor
  · rintro ⟨t, ht⟩
    have hc := congrArg normalizedArgument ht
    change normalizedArgument (standardCirclePoint ((A * (t : ℝ) : ℝ) : UnitAddCircle)) =
      normalizedArgument (halfPlaneDisk x) at hc
    rw [normalizedArgument_standardCirclePoint] at hc
    have hb := boundary_arc_parameter_mem (cayleyBoundary_norm a) (cayleyBoundary_ne_one a) t
    change A * (t : ℝ) ∈ Ico (0 : ℝ) 1 at hb
    have hqx : cayleyBoundaryAngle x = A * (t : ℝ) := by
      unfold cayleyBoundaryAngle unitCircleCut
      rw [← hc]
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
        (show A * (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) by simpa only [zero_add] using hb))
    apply strictMono_cayleyBoundaryAngle.le_iff_le.mp
    rw [hqx]
    exact mul_le_of_le_one_right hA.le t.property.2
  · intro hxa
    have hqx : cayleyBoundaryAngle x ≤ A := strictMono_cayleyBoundaryAngle.monotone hxa
    let t : PathTime := ⟨cayleyBoundaryAngle x / A,
      div_nonneg (unitCircleCut_mem _).1 hA.le, (div_le_one hA).mpr hqx⟩
    refine ⟨t, ?_⟩
    change standardCirclePoint ((A * (cayleyBoundaryAngle x / A) : ℝ) : UnitAddCircle) = _
    rw [mul_div_cancel₀ _ hA.ne']
    change standardCirclePoint ((unitCircleCut (normalizedArgument (halfPlaneDisk x)) : ℝ) : UnitAddCircle) = _
    rw [show ((unitCircleCut (normalizedArgument (halfPlaneDisk x)) : ℝ) : UnitAddCircle) =
      normalizedArgument (halfPlaneDisk x) from AddCircle.coe_equivIco]
    exact standardCirclePoint_normalizedArgument (cayleyBoundary_norm x)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactArcWinding ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def initialArcAngles {b : ℂ}
    (q : C({x : ℂ // x ≠ b}, UnitAddCircle))
    (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = b)
    (c : PathTime) (hc : c < ⊤) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => q ⟨γ (t * c), fun h => by
    have ht : t * c = ⊤ := hi (h.trans he.symm)
    exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
    q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
theorem compact_initial_arc_lifts_bounded
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (b : ℂ)
    (hinj : ∀ γ ∈ K, Injective γ) (hend : ∀ γ ∈ K, γ ⊤ = b)
    (q : C({x : ℂ // x ≠ b}, UnitAddCircle)) (c : PathTime) (hc : c < ⊤) :
    ∃ M : ℝ, ∀ γ : K, ∀ t : unitInterval,
      |realCirclePathLift (initialArcAngles q γ.val (hinj _ γ.property)
        (hend _ γ.property) c hc) t| ≤ M := by
  let F : K → C(unitInterval, UnitAddCircle) := fun γ =>
    initialArcAngles q γ.val (hinj _ γ.property) (hend _ γ.property) c hc
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply q.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.mul continuous_const))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M, hM⟩ := compact_circle_path_lifts_bounded (range F) (isCompact_range hF)
  exact ⟨M, fun γ t => hM (F γ) (mem_range_self γ) t⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactDiskRayBounds ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def puncturedArgument : C({z : ℂ // z ≠ 0}, UnitAddCircle) :=
  ⟨fun z => normalizedArgument z.val, by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (continuousAt_normalizedArgument z.property).comp continuous_subtype_val.continuousAt⟩
theorem compact_disk_rays_uniform_tail
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hend : ∀ γ ∈ K, γ 1 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ c : PathTime, 0 < c ∧ c < 1 ∧
      ∀ γ ∈ K, ∀ t, c ≤ t → ‖γ t‖ < r := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let E : K × PathTime → ℂ := fun p => p.1.val p.2
  have hE : Continuous E := continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hE) r hr
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  let c : PathTime := ⟨1 - d / 2, by constructor <;> linarith⟩
  have hc0 : (0 : PathTime) < c := by
    change (0 : ℝ) < 1 - d / 2
    linarith
  have hc1 : c < 1 := by
    change 1 - d / 2 < (1 : ℝ)
    linarith
  refine ⟨c, hc0, hc1, ?_⟩
  intro γ hγ t ht
  have htd : dist t (1 : PathTime) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - 1| < δ
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    have hct : 1 - d / 2 ≤ (t : ℝ) := ht
    have hdδ : d ≤ δ := min_le_left _ _
    change -((t : ℝ) - 1) < δ
    linarith
  have hp : dist ((⟨γ, hγ⟩ : K), t) ((⟨γ, hγ⟩ : K), (1 : PathTime)) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using htd
  simpa only [E, hend γ hγ, dist_zero_right] using hmod hp
theorem compact_disk_rays_initial_angle_bound
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) {r : ℝ} (hr : 0 < r) :
    ∃ (c : PathTime) (hc : c < ⊤) (M : ℝ),
      0 < c ∧
      (∀ γ ∈ K, ∀ t, r ≤ ‖γ t‖ → t < c) ∧
      ∀ γ : K, ∀ t : unitInterval,
        |realCirclePathLift (initialArcAngles puncturedArgument γ.val
          (hKS γ.property).1 (hKS γ.property).2.2.1 c hc) t| ≤ M := by
  obtain ⟨c, hc0, hc1, htail⟩ := compact_disk_rays_uniform_tail K hK
    (fun γ hγ => (hKS hγ).2.2.1) hr
  have hc : c < ⊤ := hc1
  obtain ⟨M, hM⟩ := compact_initial_arc_lifts_bounded K hK 0
    (fun γ hγ => (hKS hγ).1) (fun γ hγ => (hKS hγ).2.2.1)
    puncturedArgument c hc
  refine ⟨c, hc, M, hc0, ?_, hM⟩
  intro γ hγ t ht
  by_contra! hct
  exact (not_lt_of_ge ht) (htail γ hγ t hct)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRayLift ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public abbrev DiskRayTime := {t : PathTime // t < ⊤}
public def diskRayAngle (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (t : DiskRayTime) : ℝ :=
  realCirclePathLift (initialArcAngles puncturedArgument γ hi he t.val t.property) 1
theorem diskRayAngle_eq_increment (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (t : DiskRayTime) :
    diskRayAngle γ hi he t = circleRepresentative (normalizedArgument (γ 0)) +
      circlePathIncrement (initialArcAngles puncturedArgument γ hi he t.val t.property) := by
  have h0 : realCirclePathLift (initialArcAngles puncturedArgument γ hi he t.val t.property) 0 =
      circleRepresentative (normalizedArgument (γ 0)) := by
    rw [realCirclePathLift, (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero]
    simp only [initialArcAngles, ContinuousMap.coe_mk, zero_mul, puncturedArgument]
  unfold diskRayAngle circlePathIncrement
  rw [h0]
  ring
theorem continuous_diskRayAngle (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    Continuous (diskRayAngle γ hi he) := by
  let A : DiskRayTime → C(unitInterval, UnitAddCircle) := fun t =>
    initialArcAngles puncturedArgument γ hi he t.val t.property
  have hA : Continuous A := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply puncturedArgument.continuous.comp
    apply Continuous.subtype_mk
    exact γ.continuous.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))
  have hc := (continuous_const (y := circleRepresentative (normalizedArgument (γ 0)))).add
    (continuous_circlePathIncrement.comp hA)
  exact hc.congr (fun t => (diskRayAngle_eq_increment γ hi he t).symm)
theorem diskRayAngle_projects (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (t : DiskRayTime) :
    (diskRayAngle γ hi he t : UnitAddCircle) = normalizedArgument (γ t.val) := by
  simpa only [diskRayAngle, initialArcAngles, puncturedArgument, ContinuousMap.coe_mk, one_mul] using
    realCirclePathLift_projects (initialArcAngles puncturedArgument γ hi he t.val t.property) 1
theorem diskRayAngle_mul_prefix (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (c : DiskRayTime) (u : unitInterval) :
    diskRayAngle γ hi he ⟨u * c.val, (unitInterval.mul_le_right.trans_lt c.property)⟩ =
      realCirclePathLift (initialArcAngles puncturedArgument γ hi he c.val c.property) u := by
  let A := initialArcAngles puncturedArgument γ hi he c.val c.property
  have hp : initialArcAngles puncturedArgument γ hi he (u * c.val)
      (unitInterval.mul_le_right.trans_lt c.property) = circlePathPrefix A u := by
    ext s
    change normalizedArgument (γ (s * (u * c.val))) = normalizedArgument (γ ((s * u) * c.val))
    rw [mul_assoc]
  rw [diskRayAngle_eq_increment, hp, circlePathIncrement_prefix]
  have h0 : realCirclePathLift A 0 = circleRepresentative (normalizedArgument (γ 0)) := by
    rw [realCirclePathLift, (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero]
    simp only [A, initialArcAngles, puncturedArgument, ContinuousMap.coe_mk, zero_mul]
  rw [h0]
  ring
theorem diskRay_nonzero (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (t : DiskRayTime) : γ t.val ≠ 0 := by
  intro h
  have ht := hi (h.trans he.symm)
  exact (ne_of_lt t.property) ht
public def diskRayDepth (γ : C(PathTime, ℂ)) (t : DiskRayTime) : ℝ := -Real.log ‖γ t.val‖
theorem continuous_diskRayDepth (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    Continuous (diskRayDepth γ) :=
  ((γ.continuous.comp continuous_subtype_val).norm.log
    (fun t => norm_ne_zero_iff.mpr (diskRay_nonzero γ hi he t))).neg
public def diskRayLift (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    C(DiskRayTime, ℝ × ℝ) :=
  ⟨fun t => (diskRayAngle γ hi he t, diskRayDepth γ t),
    (continuous_diskRayAngle γ hi he).prodMk (continuous_diskRayDepth γ hi he)⟩
theorem diskRayLift_injective (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    Injective (diskRayLift γ hi he) := by
  intro s t h
  apply Subtype.ext
  apply hi
  apply Complex.ext_norm_arg
  · have hd : Real.log ‖γ s.val‖ = Real.log ‖γ t.val‖ :=
      neg_injective (congrArg Prod.snd h)
    have hexp := congrArg Real.exp hd
    simpa only [Real.exp_log (norm_pos_iff.mpr (diskRay_nonzero γ hi he s)),
      Real.exp_log (norm_pos_iff.mpr (diskRay_nonzero γ hi he t))] using hexp
  · apply Complex.arg_coe_angle_eq_iff.mp
    apply (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective
    exact (diskRayAngle_projects γ hi he s).symm.trans
      ((congrArg (fun x : ℝ => (x : UnitAddCircle)) (congrArg Prod.fst h)).trans
        (diskRayAngle_projects γ hi he t))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRayProper ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem compact_disk_rays_depth_escape
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (Y : ℝ) :
    ∃ c : PathTime, 0 < c ∧ c < 1 ∧
      ∀ γ ∈ K, ∀ t : DiskRayTime, c ≤ t.val → Y < diskRayDepth γ t := by
  obtain ⟨c, hc0, hc1, htail⟩ := compact_disk_rays_uniform_tail K hK
    (fun γ hγ => (hKS hγ).2.2.1) (Real.exp_pos (-Y))
  refine ⟨c, hc0, hc1, fun γ hγ t ht => ?_⟩
  have hp : 0 < ‖γ t.val‖ := norm_pos_iff.mpr
    (diskRay_nonzero γ (hKS hγ).1 (hKS hγ).2.2.1 t)
  have hh : Real.log ‖γ t.val‖ < -Y := (Real.log_lt_iff_lt_exp hp).mpr (htail γ hγ t.val ht)
  change Y < -Real.log ‖γ t.val‖
  linarith
theorem compact_disk_rays_angle_bound_on_strip
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (Y : ℝ) :
    ∃ M : ℝ, ∀ γ : K, ∀ t : DiskRayTime, diskRayDepth γ.val t ≤ Y →
      |diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 t| ≤ M := by
  obtain ⟨c, hc, M, hc0, htime, hM⟩ :=
    compact_disk_rays_initial_angle_bound K hK hKS (Real.exp_pos (-Y))
  refine ⟨M, fun γ t ht => ?_⟩
  have hp : 0 < ‖γ.val t.val‖ := norm_pos_iff.mpr
    (diskRay_nonzero γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 t)
  have hnorm : Real.exp (-Y) ≤ ‖γ.val t.val‖ := by
    apply (Real.le_log_iff_exp_le hp).mp
    change -Real.log ‖γ.val t.val‖ ≤ Y at ht
    linarith
  have htc := htime γ.val γ.property t.val hnorm
  have hcp : (0 : ℝ) < c := hc0
  let u : unitInterval := ⟨(t.val : ℝ) / (c : ℝ),
    div_nonneg t.val.property.1 hcp.le, (div_le_one hcp).mpr htc.le⟩
  have hut : u * c = t.val := by
    apply Subtype.ext
    exact div_mul_cancel₀ _ hcp.ne'
  have he : (⟨u * c, unitInterval.mul_le_right.trans_lt hc⟩ : DiskRayTime) = t :=
    Subtype.ext hut
  have ha := diskRayAngle_mul_prefix γ.val (hKS γ.property).1
    (hKS γ.property).2.2.1 (⟨c, hc⟩ : DiskRayTime) u
  have hat : diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 t =
      realCirclePathLift (initialArcAngles puncturedArgument γ.val
        (hKS γ.property).1 (hKS γ.property).2.2.1 c hc) u := by
    simpa only [he] using ha
  exact (congrArg abs hat).symm ▸ hM γ u
theorem diskRayDepth_nonneg {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet)
    (t : DiskRayTime) : 0 ≤ diskRayDepth γ t := by
  have hp : 0 < ‖γ t.val‖ := norm_pos_iff.mpr (diskRay_nonzero γ hγ.1 hγ.2.2.1 t)
  have hle := (Real.log_le_iff_le_exp hp).mpr
    (show ‖γ t.val‖ ≤ Real.exp 0 by simpa only [Real.exp_zero] using diskTerminalArc_norm_le hγ t.val)
  exact neg_nonneg.mpr hle
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRayTranslates ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem diskRayTime_eq_of_coordinates (γ : C(PathTime, ℂ))
    (hi : Injective γ) (he : γ ⊤ = 0) (s t : DiskRayTime)
    (hangle : (diskRayAngle γ hi he s : UnitAddCircle) = diskRayAngle γ hi he t)
    (hdepth : diskRayDepth γ s = diskRayDepth γ t) : s = t := by
  apply Subtype.ext
  apply hi
  apply Complex.ext_norm_arg
  · have hd : Real.log ‖γ s.val‖ = Real.log ‖γ t.val‖ := neg_injective hdepth
    have hexp := congrArg Real.exp hd
    simpa only [Real.exp_log (norm_pos_iff.mpr (diskRay_nonzero γ hi he s)),
      Real.exp_log (norm_pos_iff.mpr (diskRay_nonzero γ hi he t))] using hexp
  · apply Complex.arg_coe_angle_eq_iff.mp
    apply (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective
    exact (diskRayAngle_projects γ hi he s).symm.trans
      (hangle.trans (diskRayAngle_projects γ hi he t))
public def translatedDiskRay (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (k : ℤ) : C(DiskRayTime, ℝ × ℝ) :=
  ⟨fun t => (diskRayAngle γ hi he t + (k : ℝ), diskRayDepth γ t),
    ((continuous_diskRayAngle γ hi he).add continuous_const).prodMk
      (continuous_diskRayDepth γ hi he)⟩
theorem translatedDiskRay_eq_iff (γ : C(PathTime, ℂ))
    (hi : Injective γ) (he : γ ⊤ = 0) (k l : ℤ) (s t : DiskRayTime) :
    translatedDiskRay γ hi he k s = translatedDiskRay γ hi he l t ↔ k = l ∧ s = t := by
  constructor
  · intro h
    have ha : diskRayAngle γ hi he s + (k : ℝ) = diskRayAngle γ hi he t + (l : ℝ) :=
      congrArg Prod.fst h
    have hd : diskRayDepth γ s = diskRayDepth γ t := congrArg Prod.snd h
    have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
      (addCircle_eq_iff_exists_int 1 (k : ℝ) 0).mpr ⟨k, by simp⟩
    have hl : ((l : ℝ) : UnitAddCircle) = 0 :=
      (addCircle_eq_iff_exists_int 1 (l : ℝ) 0).mpr ⟨l, by simp⟩
    have hs : s = t := diskRayTime_eq_of_coordinates γ hi he s t (by
      have hc := congrArg (fun x : ℝ => (x : UnitAddCircle)) ha
      simpa only [AddCircle.coe_add, hk, hl, add_zero] using hc) hd
    subst t
    exact ⟨Int.cast_injective (add_left_cancel ha), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl
theorem pairwise_disjoint_translatedDiskRays (γ : C(PathTime, ℂ))
    (hi : Injective γ) (he : γ ⊤ = 0) :
    Pairwise (Disjoint on fun k : ℤ => range (translatedDiskRay γ hi he k)) := by
  intro k l hkl
  apply disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hkl ((translatedDiskRay_eq_iff γ hi he l k t s).mp ht).1.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRayClosed ===
section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem isProperMap_diskRayLift {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    IsProperMap (diskRayLift γ hγ.1 hγ.2.2.1) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(diskRayLift γ hγ.1 hγ.2.2.1).continuous, ?_⟩
  intro Q hQ
  obtain ⟨Y, hY⟩ := (hQ.image continuous_snd).bddAbove
  obtain ⟨c, _, hc, htail⟩ := compact_disk_rays_depth_escape {γ} isCompact_singleton
    (by simpa only [singleton_subset_iff] using hγ) Y
  let E : {t : PathTime // t ≤ c} → DiskRayTime :=
    fun t => ⟨t.val, t.property.trans_lt hc⟩
  have hE : Continuous E := continuous_subtype_val.subtype_mk _
  let : CompactSpace {t : PathTime // t ≤ c} := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  have hcomp : IsCompact (range E) := isCompact_range hE
  apply hcomp.of_isClosed_subset
    (hQ.isClosed.preimage (diskRayLift γ hγ.1 hγ.2.2.1).continuous)
  intro t ht
  have hd : diskRayDepth γ t ≤ Y := hY (mem_image_of_mem Prod.snd ht)
  have htc : t.val ≤ c := by
    by_contra! hh
    exact (not_lt_of_ge hd) (htail γ (mem_singleton γ) t hh.le)
  exact ⟨⟨t.val, htc⟩, rfl⟩
theorem isClosedEmbedding_diskRayLift {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    IsClosedEmbedding (diskRayLift γ hγ.1 hγ.2.2.1) :=
  .of_continuous_injective_isClosedMap (diskRayLift γ hγ.1 hγ.2.2.1).continuous
    (diskRayLift_injective γ hγ.1 hγ.2.2.1) (isProperMap_diskRayLift hγ).isClosedMap
theorem isClosed_range_diskRayLift {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    IsClosed (range (diskRayLift γ hγ.1 hγ.2.2.1)) :=
  (isClosedEmbedding_diskRayLift hγ).isClosed_range
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactifiedDiskRay ===
section
open Set Function Filter Metric
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity
public def diskRayComplex (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    C(DiskRayTime, ℂ) :=
  ⟨fun t => (diskRayAngle γ hi he t : ℂ) + (diskRayDepth γ t : ℂ) * Complex.I,
    ((Complex.continuous_ofReal.comp (continuous_diskRayAngle γ hi he)).add
      ((Complex.continuous_ofReal.comp (continuous_diskRayDepth γ hi he)).mul continuous_const))⟩
@[simp] theorem diskRayComplex_im (γ : C(PathTime, ℂ)) (hi : Injective γ)
    (he : γ ⊤ = 0) (t : DiskRayTime) :
    (diskRayComplex γ hi he t).im = diskRayDepth γ t := by
  simp [diskRayComplex]
public def compactifiedDiskRay (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0)
    (t : PathTime) : ℂ :=
  if ht : t < ⊤ then halfPlaneDisk (diskRayComplex γ hi he ⟨t, ht⟩) else 1
@[simp] theorem compactifiedDiskRay_top (γ : C(PathTime, ℂ)) (hi : Injective γ)
    (he : γ ⊤ = 0) : compactifiedDiskRay γ hi he ⊤ = 1 := by
  simp only [compactifiedDiskRay, lt_self_iff_false, dite_false]
theorem continuousOn_compactifiedDiskRay {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    ContinuousOn (compactifiedDiskRay γ hγ.1 hγ.2.2.1) (Iio ⊤) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := continuousOn_halfPlaneDisk.comp_continuous
    (diskRayComplex γ hγ.1 hγ.2.2.1).continuous
    (fun t => by
      change 0 ≤ (diskRayComplex γ hγ.1 hγ.2.2.1 t).im
      rw [diskRayComplex_im]
      exact diskRayDepth_nonneg hγ t)
  apply h.congr
  intro t
  change halfPlaneDisk (diskRayComplex γ hγ.1 hγ.2.2.1 t) =
    compactifiedDiskRay γ hγ.1 hγ.2.2.1 t.val
  symm
  unfold compactifiedDiskRay
  rw [dif_pos t.property]
theorem continuousAt_compactifiedDiskRay_top {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    ContinuousAt (compactifiedDiskRay γ hγ.1 hγ.2.2.1) ⊤ := by
  rw [ContinuousAt, compactifiedDiskRay_top]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, _, hc, htail⟩ := compact_disk_rays_depth_escape {γ} isCompact_singleton
    (by simpa only [singleton_subset_iff] using hγ) (2 / ε)
  filter_upwards [Ioi_mem_nhds (show c < (⊤ : PathTime) from hc)] with t ht
  by_cases htt : t < ⊤
  · rw [compactifiedDiskRay, dif_pos htt]
    have hy : 2 / ε < diskRayDepth γ ⟨t, htt⟩ :=
      htail γ (mem_singleton γ) ⟨t, htt⟩ ht.le
    have hpos : 0 < diskRayDepth γ ⟨t, htt⟩ + 1 :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (diskRayDepth_nonneg hγ _))
    apply (halfPlaneDisk_dist_one_le (by
      simpa only [diskRayComplex_im] using diskRayDepth_nonneg hγ ⟨t, htt⟩)).trans_lt
    rw [diskRayComplex_im]
    apply (div_lt_iff₀ hpos).mpr
    have hy' : 2 < diskRayDepth γ ⟨t, htt⟩ * ε := (div_lt_iff₀ hε).mp hy
    nlinarith
  · simp only [compactifiedDiskRay, htt, dite_false, dist_self, hε]
theorem continuous_compactifiedDiskRay {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    Continuous (compactifiedDiskRay γ hγ.1 hγ.2.2.1) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t < ⊤
  · exact (continuousOn_compactifiedDiskRay hγ).continuousAt (isOpen_Iio.mem_nhds ht)
  · have he : t = ⊤ := top_le_iff.mp (not_lt.mp ht)
    subst t
    exact continuousAt_compactifiedDiskRay_top hγ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRayCrosscut ===
section
open Set Function
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem diskRayComplex_injective (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    Injective (diskRayComplex γ hi he) := by
  intro s t h
  apply diskRayLift_injective γ hi he
  apply Prod.ext
  · simpa [diskRayComplex, diskRayLift] using congrArg Complex.re h
  · simpa only [diskRayLift, ContinuousMap.coe_mk, diskRayComplex_im] using congrArg Complex.im h
theorem compactifiedDiskRay_injective {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    Injective (compactifiedDiskRay γ hγ.1 hγ.2.2.1) := by
  intro s t h
  have hnonneg (u : DiskRayTime) : 0 ≤ (diskRayComplex γ hγ.1 hγ.2.2.1 u).im := by
    simpa only [diskRayComplex_im] using diskRayDepth_nonneg hγ u
  by_cases hs : s < ⊤
  · by_cases ht : t < ⊤
    · rw [compactifiedDiskRay, dif_pos hs, compactifiedDiskRay, dif_pos ht] at h
      have he := halfPlaneDisk_injOn (hnonneg ⟨s, hs⟩) (hnonneg ⟨t, ht⟩) h
      exact congrArg Subtype.val (diskRayComplex_injective γ hγ.1 hγ.2.2.1 he)
    · rw [compactifiedDiskRay, dif_pos hs, compactifiedDiskRay, dif_neg ht] at h
      exact (halfPlaneDisk_ne_one (hnonneg ⟨s, hs⟩) h).elim
  · by_cases ht : t < ⊤
    · rw [compactifiedDiskRay, dif_neg hs, compactifiedDiskRay, dif_pos ht] at h
      exact (halfPlaneDisk_ne_one (hnonneg ⟨t, ht⟩) h.symm).elim
    · exact (top_le_iff.mp (not_lt.mp hs)).trans (top_le_iff.mp (not_lt.mp ht)).symm
theorem compactifiedDiskRay_start_norm {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    ‖compactifiedDiskRay γ hγ.1 hγ.2.2.1 ⊥‖ = 1 := by
  rw [compactifiedDiskRay, dif_pos bot_lt_top]
  apply halfPlaneDisk_norm_eq
  simp only [diskRayComplex_im, diskRayDepth]
  change -Real.log ‖γ 0‖ = 0
  rw [hγ.2.1, Real.log_one, neg_zero]
theorem compactifiedDiskRay_start_ne_one {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) :
    compactifiedDiskRay γ hγ.1 hγ.2.2.1 ⊥ ≠ 1 := by
  rw [← compactifiedDiskRay_top γ hγ.1 hγ.2.2.1]
  exact fun h => bot_ne_top ((compactifiedDiskRay_injective hγ) h)
theorem compactifiedDiskRay_interior {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet)
    (t : PathTime) (ht : t ∈ Ioo ⊥ ⊤) :
    ‖compactifiedDiskRay γ hγ.1 hγ.2.2.1 t‖ < 1 := by
  rw [compactifiedDiskRay, dif_pos ht.2]
  apply halfPlaneDisk_norm_lt
  rw [diskRayComplex_im]
  have hp : 0 < ‖γ t‖ := norm_pos_iff.mpr
    (diskRay_nonzero γ hγ.1 hγ.2.2.1 ⟨t, ht.2⟩)
  have hn : ‖γ t‖ < 1 := hγ.2.2.2 t ht
  have hl := Real.log_lt_log hp hn
  rw [Real.log_one] at hl
  exact neg_pos.mpr hl
public def compactifiedRayPath (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) : C(PathTime, ℂ) :=
  ⟨compactifiedDiskRay γ hγ.1 hγ.2.2.1, continuous_compactifiedDiskRay hγ⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRayJordan ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def diskRayCrosscut (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) :
    Path (compactifiedDiskRay γ hγ.1 hγ.2.2.1 ⊥) 1 where
  toFun := compactifiedDiskRay γ hγ.1 hγ.2.2.1
  continuous_toFun := continuous_compactifiedDiskRay hγ
  source' := rfl
  target' := compactifiedDiskRay_top γ hγ.1 hγ.2.2.1
public def diskRayLoop (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) :
    Path (compactifiedDiskRay γ hγ.1 hγ.2.2.1 ⊥)
      (compactifiedDiskRay γ hγ.1 hγ.2.2.1 ⊥) :=
  (diskRayCrosscut γ hγ).trans (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ))
theorem diskRayLoop_injective_before_end (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) :
    ∀ s t : PathTime, s < 1 → t < 1 → diskRayLoop γ hγ s = diskRayLoop γ hγ t → s = t := by
  exact two_arc_loop_injective_before_end _ _ (compactifiedDiskRay_injective hγ)
    (boundaryClosingArc_injective (compactifiedDiskRay_start_norm hγ)
      (compactifiedDiskRay_start_ne_one hγ))
    (crosscut_boundary_intersections _ (compactifiedDiskRay_interior hγ)
      (compactifiedDiskRay_start_norm hγ) (compactifiedDiskRay_start_ne_one hγ))
theorem exists_diskRayJordan (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) :
    ∃ H : ℂ ≃ₜ ℂ,
      frontier (jordanInterior H) = range (diskRayCrosscut γ hγ) ∪
        range (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ)) := by
  obtain ⟨H, hH⟩ := exists_schoenflies_of_simple_closed_path hsch
    (diskRayLoop γ hγ) (diskRayLoop_injective_before_end γ hγ)
  refine ⟨H, ?_⟩
  rw [frontier_jordanInterior_eq_circle_range H _ hH]
  have hr : range (fun z : Circle => circleOfClosedPath (diskRayLoop γ hγ)
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)) =
      range (circleOfClosedPath (diskRayLoop γ hγ)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_range_self _
    · rintro ⟨w, rfl⟩
      exact ⟨(AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) w, by simp⟩
  rw [hr, circleOfClosedPath_range]
  exact Path.trans_range _ _
theorem diskRayCrosscut_norm_le (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (t : PathTime) : ‖diskRayCrosscut γ hγ t‖ ≤ 1 := by
  by_cases ht0 : t = 0
  · rw [ht0, (diskRayCrosscut γ hγ).source]
    exact (compactifiedDiskRay_start_norm hγ).le
  by_cases ht1 : t = 1
  · rw [ht1, (diskRayCrosscut γ hγ).target, norm_one]
  exact (compactifiedDiskRay_interior hγ t
    ⟨lt_of_le_of_ne bot_le (Ne.symm ht0), lt_of_le_of_ne le_top ht1⟩).le
theorem jordan_fill_subset_closed_unitDisk (H : ℂ ≃ₜ ℂ)
    (hf : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 1) :
    closure (jordanInterior H) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  apply closed_jordanInterior_subset_of_unbounded_connected_compl H
  · simpa only [jordanInterior, Homeomorph.refl_apply, image_id,
      closure_ball _ one_ne_zero]
      using (isConnected_exterior_jordanInterior (Homeomorph.refl ℂ)).isPreconnected
  · intro hb
    apply NormedSpace.unbounded_univ ℝ ℂ
    have h := (isCompact_closedBall (0 : ℂ) 1).isBounded.union hb
    simpa only [union_compl_self] using h
  · intro z hz
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hf z hz)
theorem diskRayJordan_filling_subset (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range (diskRayCrosscut γ hγ) ∪
      range (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ))) :
    closure (jordanInterior H) ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      jordanInterior H ⊆ Metric.ball (0 : ℂ) 1 := by
  have hcl : closure (jordanInterior H) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    apply jordan_fill_subset_closed_unitDisk
    intro z hz
    rw [hf] at hz
    rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact diskRayCrosscut_norm_le γ hγ t
    · exact (boundaryClosingArc_norm _ _ t).le
  refine ⟨hcl, ?_⟩
  have hi := interior_mono hcl
  rw [interior_closure_jordanInterior, interior_closedBall _ one_ne_zero] at hi
  exact hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRaySides ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem diskRayJordan_subset_complement (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range (diskRayCrosscut γ hγ) ∪
      range (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ))) :
    jordanInterior H ⊆ Metric.ball 0 1 \ range (diskRayCrosscut γ hγ) := by
  intro z hz
  refine ⟨(diskRayJordan_filling_subset γ hγ H hf).2 hz, ?_⟩
  intro hp
  have hfront : z ∈ frontier (jordanInterior H) := hf ▸ Or.inl hp
  have hi : z ∈ interior (jordanInterior H) := by
    simpa only [(jordanInterior_isOpen H).interior_eq] using hz
  exact Set.disjoint_left.mp disjoint_interior_frontier hi hfront
theorem diskRay_component_in_or_out (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range (diskRayCrosscut γ hγ) ∪
      range (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ)))
    {V : Set ℂ} (hV : IsPreconnected V)
    (hsub : V ⊆ Metric.ball 0 1 \ range (diskRayCrosscut γ hγ)) :
    V ⊆ jordanInterior H ∨ V ⊆ (closure (jordanInterior H))ᶜ := by
  apply hV.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
  · exact disjoint_compl_right.mono_left subset_closure
  · intro z hz
    by_cases hin : z ∈ jordanInterior H
    · exact Or.inl hin
    · right
      intro hcl
      have hfront : z ∈ frontier (jordanInterior H) := by
        rw [(jordanInterior_isOpen H).frontier_eq]
        exact ⟨hcl, hin⟩
      rw [hf] at hfront
      rcases hfront with hp | ⟨t, rfl⟩
      · exact (hsub hz).2 hp
      · have hn : ‖boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ) t‖ < 1 := by
          simpa only [Metric.mem_ball, dist_zero_right] using (hsub hz).1
        rw [boundaryClosingArc_norm] at hn
        exact lt_irrefl _ hn
theorem diskRay_exterior_connected (hsep : UnitDiskCrosscutSeparation)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range (diskRayCrosscut γ hγ) ∪
      range (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ))) :
    IsConnected (Metric.ball 0 1 \ closure (jordanInterior H)) := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hd, hcover, _, _⟩ :=
    hsep (diskRayCrosscut γ hγ).toContinuousMap (compactifiedDiskRay_injective hγ)
      (compactifiedDiskRay_start_norm hγ) (by simp)
      (compactifiedDiskRay_interior hγ)
  have hJsub := diskRayJordan_subset_complement γ hγ H hf
  have hJUorV : jordanInterior H ⊆ U ∨ jordanInterior H ⊆ V := by
    apply (isConnected_jordanInterior H).isPreconnected.subset_or_subset hUo hVo hd
    exact fun z hz => hcover ▸ hJsub hz
  have hcase (A B : Set ℂ) (hAc : IsConnected A) (hBc : IsConnected B)
      (hAB : Disjoint A B) (hc : A ∪ B = Metric.ball 0 1 \ range (diskRayCrosscut γ hγ))
      (hJA : jordanInterior H ⊆ A) :
      Metric.ball 0 1 \ closure (jordanInterior H) = B := by
    have hAsub : A ⊆ Metric.ball 0 1 \ range (diskRayCrosscut γ hγ) := hc ▸ subset_union_left
    have hBsub : B ⊆ Metric.ball 0 1 \ range (diskRayCrosscut γ hγ) := hc ▸ subset_union_right
    have hAJ : A ⊆ jordanInterior H := by
      rcases diskRay_component_in_or_out γ hγ H hf hAc.isPreconnected hAsub with h | h
      · exact h
      · obtain ⟨z, hz⟩ := (isConnected_jordanInterior H).nonempty
        exact (h (hJA hz) (subset_closure hz)).elim
    have hBout : B ⊆ (closure (jordanInterior H))ᶜ := by
      rcases diskRay_component_in_or_out γ hγ H hf hBc.isPreconnected hBsub with h | h
      · obtain ⟨z, hz⟩ := hBc.nonempty
        exact (Set.disjoint_left.mp hAB (hJA (h hz)) hz).elim
      · exact h
    apply Subset.antisymm
    · intro z hz
      have hn : z ∉ range (diskRayCrosscut γ hγ) := by
        intro hp
        exact hz.2 (frontier_subset_closure (hf ▸ Or.inl hp))
      have hu : z ∈ A ∪ B := hc ▸ ⟨hz.1, hn⟩
      rcases hu with hA | hB
      · exact (hz.2 (subset_closure (hAJ hA))).elim
      · exact hB
    · intro z hz
      exact ⟨(hBsub hz).1, hBout hz⟩
  rcases hJUorV with h | h
  · rw [hcase U V hUc hVc hd hcover h]
    exact hVc
  · rw [hcase V U hVc hUc hd.symm (union_comm U V ▸ hcover) h]
    exact hUc
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskBoundarySide ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem closed_disk_neighborhood_in_filling
    (H : ℂ ≃ₜ ℂ) (hU : jordanInterior H ⊆ Metric.ball 0 1)
    {x : ℂ} (hx : x ∈ frontier (jordanInterior H))
    {ε : ℝ} (hε : 0 < ε)
    (hfront : Metric.ball x ε ∩ frontier (jordanInterior H) ⊆ Metric.sphere 0 1) :
    Metric.ball x ε ∩ Metric.closedBall 0 1 ⊆ closure (jordanInterior H) := by
  have hC : IsPreconnected (Metric.ball x ε ∩ Metric.ball (0 : ℂ) 1) :=
    ((convex_ball x ε).inter (convex_ball (0 : ℂ) 1)).isPreconnected
  have hmiss : Disjoint (Metric.ball x ε ∩ Metric.ball (0 : ℂ) 1)
      (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    intro z hz hf
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (hfront ⟨hz.1, hf⟩)
    have hl : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    exact (ne_of_lt hl) hn
  have hsplit : Metric.ball x ε ∩ Metric.ball (0 : ℂ) 1 ⊆ jordanInterior H ∨
      Metric.ball x ε ∩ Metric.ball (0 : ℂ) 1 ⊆ (closure (jordanInterior H))ᶜ := by
    apply hC.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
    · exact disjoint_compl_right.mono_left subset_closure
    · intro z hz
      by_cases hi : z ∈ jordanInterior H
      · exact Or.inl hi
      · right
        intro hc
        apply Set.disjoint_left.mp hmiss hz
        rw [(jordanInterior_isOpen H).frontier_eq]
        exact ⟨hc, hi⟩
  have hinside : Metric.ball x ε ∩ Metric.ball (0 : ℂ) 1 ⊆ jordanInterior H := by
    rcases hsplit with hi | ho
    · exact hi
    · obtain ⟨z, hzB, hzU⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx)
        (Metric.ball x ε) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
      exact (ho ⟨hzB, hU hzU⟩ (subset_closure hzU)).elim
  intro z hz
  apply closure_mono hinside
  apply Metric.isOpen_ball.inter_closure
  simpa only [closure_ball _ one_ne_zero] using hz
theorem diskRay_left_boundary_neighborhood (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range (diskRayCrosscut γ hγ) ∪
      range (boundaryClosingArc _ (compactifiedDiskRay_start_norm hγ)))
    {x : ℂ} (hx : x ∈ frontier (jordanInterior H))
    (hmiss : x ∉ range (diskRayCrosscut γ hγ)) :
    ∃ ε > 0, Metric.ball x ε ∩ Metric.closedBall 0 1 ⊆ closure (jordanInterior H) := by
  have hclosed : IsClosed (range (diskRayCrosscut γ hγ)) :=
    (isCompact_range (diskRayCrosscut γ hγ).continuous).isClosed
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hmiss
  refine ⟨ε, hε, closed_disk_neighborhood_in_filling H
    (diskRayJordan_filling_subset γ hγ H hf).2 hx hε ?_⟩
  rintro z ⟨hzB, hzf⟩
  rw [hf] at hzf
  rcases hzf with hp | ⟨t, rfl⟩
  · exact (hB hzB hp).elim
  · exact mem_sphere_zero_iff_norm.mpr (boundaryClosingArc_norm _ _ t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HalfPlaneRay ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public structure HalfPlaneRay where
  curve : C(DiskRayTime, ℂ)
  injective : Injective curve
  nonneg : ∀ t, 0 ≤ (curve t).im
  start : (curve ⟨0, bot_lt_top⟩).im = 0
  positive : ∀ t : DiskRayTime, 0 < t.val → 0 < (curve t).im
  escape : ∀ Y : ℝ, ∃ c : PathTime, c < 1 ∧ ∀ t : DiskRayTime, c ≤ t.val → Y < (curve t).im
public def HalfPlaneRay.compactify (R : HalfPlaneRay) (t : PathTime) : ℂ :=
  if ht : t < ⊤ then halfPlaneDisk (R.curve ⟨t, ht⟩) else 1
@[simp] theorem HalfPlaneRay.compactify_top (R : HalfPlaneRay) : R.compactify ⊤ = 1 := by
  simp only [HalfPlaneRay.compactify, lt_self_iff_false, dite_false]
theorem HalfPlaneRay.continuousOn_compactify (R : HalfPlaneRay) :
    ContinuousOn R.compactify (Iio ⊤) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc := continuousOn_halfPlaneDisk.comp_continuous R.curve.continuous R.nonneg
  apply hc.congr
  intro t
  change halfPlaneDisk (R.curve t) = R.compactify t.val
  simp only [HalfPlaneRay.compactify, dif_pos t.property]
theorem HalfPlaneRay.continuousAt_compactify_top (R : HalfPlaneRay) :
    ContinuousAt R.compactify ⊤ := by
  rw [ContinuousAt, R.compactify_top]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, hc, htail⟩ := R.escape (2 / ε)
  filter_upwards [Ioi_mem_nhds (show c < (⊤ : PathTime) from hc)] with t ht
  by_cases htt : t < ⊤
  · rw [HalfPlaneRay.compactify, dif_pos htt]
    have hy := htail ⟨t, htt⟩ ht.le
    apply (halfPlaneDisk_dist_one_le (R.nonneg ⟨t, htt⟩)).trans_lt
    apply (div_lt_iff₀ (show 0 < (R.curve ⟨t, htt⟩).im + 1 by linarith [R.nonneg ⟨t, htt⟩])).mpr
    have hy' : 2 < (R.curve ⟨t, htt⟩).im * ε := (div_lt_iff₀ hε).mp hy
    nlinarith
  · simp only [HalfPlaneRay.compactify, htt, dite_false, dist_self, hε]
theorem HalfPlaneRay.continuous_compactify (R : HalfPlaneRay) : Continuous R.compactify := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t < ⊤
  · exact R.continuousOn_compactify.continuousAt (isOpen_Iio.mem_nhds ht)
  · have he : t = ⊤ := top_le_iff.mp (not_lt.mp ht)
    subst t
    exact R.continuousAt_compactify_top
theorem HalfPlaneRay.compactify_injective (R : HalfPlaneRay) : Injective R.compactify := by
  intro s t h
  by_cases hs : s < ⊤
  · by_cases ht : t < ⊤
    · rw [HalfPlaneRay.compactify, dif_pos hs, HalfPlaneRay.compactify, dif_pos ht] at h
      exact congrArg Subtype.val (R.injective (halfPlaneDisk_injOn (R.nonneg _) (R.nonneg _) h))
    · rw [HalfPlaneRay.compactify, dif_pos hs, HalfPlaneRay.compactify, dif_neg ht] at h
      exact (halfPlaneDisk_ne_one (R.nonneg _) h).elim
  · by_cases ht : t < ⊤
    · rw [HalfPlaneRay.compactify, dif_neg hs, HalfPlaneRay.compactify, dif_pos ht] at h
      exact (halfPlaneDisk_ne_one (R.nonneg _) h.symm).elim
    · exact (top_le_iff.mp (not_lt.mp hs)).trans (top_le_iff.mp (not_lt.mp ht)).symm
public def HalfPlaneRay.crosscut (R : HalfPlaneRay) : Path (R.compactify 0) 1 where
  toFun := R.compactify
  continuous_toFun := R.continuous_compactify
  source' := rfl
  target' := R.compactify_top
theorem HalfPlaneRay.crosscut_start_norm (R : HalfPlaneRay) : ‖R.compactify 0‖ = 1 := by
  have ht : (0 : PathTime) < ⊤ := bot_lt_top
  rw [HalfPlaneRay.compactify, dif_pos ht]
  exact halfPlaneDisk_norm_eq R.start
theorem HalfPlaneRay.crosscut_start_ne (R : HalfPlaneRay) : R.compactify 0 ≠ 1 := by
  rw [← R.compactify_top]
  exact fun h => zero_ne_one (R.compactify_injective h)
theorem HalfPlaneRay.crosscut_interior (R : HalfPlaneRay) (t : PathTime)
    (ht : t ∈ Ioo 0 1) : ‖R.crosscut t‖ < 1 := by
  change ‖R.compactify t‖ < 1
  have ht' : t < ⊤ := ht.2
  rw [HalfPlaneRay.compactify, dif_pos ht']
  exact halfPlaneDisk_norm_lt (R.positive ⟨t, ht.2⟩ ht.1)
theorem HalfPlaneRay.exists_schoenflies (R : HalfPlaneRay) (hsch : PlanarSchoenflies) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle,
      H z = circleOfClosedPath (R.crosscut.trans
        (boundaryClosingArc _ R.crosscut_start_norm))
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) :=
  exists_schoenflies_of_disk_crosscut hsch R.crosscut R.compactify_injective
    R.crosscut_interior R.crosscut_start_norm R.crosscut_start_ne
public def translatedHalfPlaneRay (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (k : ℤ) : HalfPlaneRay where
  curve := ⟨fun t => diskRayComplex γ hγ.1 hγ.2.2.1 t + (k : ℂ),
    (diskRayComplex γ hγ.1 hγ.2.2.1).continuous.add continuous_const⟩
  injective := fun _ _ h => diskRayComplex_injective γ hγ.1 hγ.2.2.1 (add_right_cancel h)
  nonneg := by
    intro t
    simpa only [ContinuousMap.coe_mk, Complex.add_im, Complex.intCast_im, add_zero, diskRayComplex_im] using diskRayDepth_nonneg hγ t
  start := by
    simp only [ContinuousMap.coe_mk, Complex.add_im, Complex.intCast_im, add_zero, diskRayComplex_im,
      diskRayDepth]
    rw [hγ.2.1, Real.log_one, neg_zero]
  positive := by
    intro t ht
    simp only [ContinuousMap.coe_mk, Complex.add_im, Complex.intCast_im, add_zero, diskRayComplex_im]
    have hp : 0 < ‖γ t.val‖ := norm_pos_iff.mpr (diskRay_nonzero γ hγ.1 hγ.2.2.1 t)
    have hlt := Real.log_lt_log hp (hγ.2.2.2 t.val ⟨ht, t.property⟩)
    rw [Real.log_one] at hlt
    exact neg_pos.mpr hlt
  escape := by
    intro Y
    obtain ⟨c, _, hc, hh⟩ := compact_disk_rays_depth_escape {γ} isCompact_singleton
      (by simpa only [singleton_subset_iff] using hγ) Y
    refine ⟨c, hc, fun t ht => ?_⟩
    simpa only [ContinuousMap.coe_mk, Complex.add_im, Complex.intCast_im, add_zero, diskRayComplex_im]
      using hh γ (mem_singleton γ) t ht
theorem translatedHalfPlaneRay_meet_iff (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k l : ℤ) (s t : DiskRayTime) :
    (translatedHalfPlaneRay γ hγ k).curve s = (translatedHalfPlaneRay γ hγ l).curve t ↔
      k = l ∧ s = t := by
  have he : ((translatedHalfPlaneRay γ hγ k).curve s = (translatedHalfPlaneRay γ hγ l).curve t) ↔
      translatedDiskRay γ hγ.1 hγ.2.2.1 k s = translatedDiskRay γ hγ.1 hγ.2.2.1 l t := by
    constructor
    · intro h
      apply Prod.ext
      · simpa [translatedHalfPlaneRay, diskRayComplex, translatedDiskRay, diskRayLift] using congrArg Complex.re h
      · simpa [translatedHalfPlaneRay, diskRayComplex, translatedDiskRay, diskRayLift] using congrArg Complex.im h
    · intro h
      apply Complex.ext
      · simpa [translatedHalfPlaneRay, diskRayComplex, translatedDiskRay, diskRayLift] using congrArg Prod.fst h
      · simpa [translatedHalfPlaneRay, diskRayComplex, translatedDiskRay, diskRayLift] using congrArg Prod.snd h
  exact he.trans (translatedDiskRay_eq_iff γ hγ.1 hγ.2.2.1 k l s t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RayJordanSides ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace HalfPlaneRay
public def IsJordan (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ) : Prop :=
  frontier (jordanInterior H) = range R.crosscut ∪ range (boundaryClosingArc _ R.crosscut_start_norm)
theorem exists_jordan (R : HalfPlaneRay) (hsch : PlanarSchoenflies) :
    ∃ H : ℂ ≃ₜ ℂ, R.IsJordan H := by
  obtain ⟨H, hH⟩ := R.exists_schoenflies hsch
  refine ⟨H, ?_⟩
  unfold IsJordan
  rw [frontier_jordanInterior_eq_circle_range H _ hH]
  have hr := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.surjective.range_comp
    (circleOfClosedPath (R.crosscut.trans (boundaryClosingArc _ R.crosscut_start_norm)))
  rw [show (fun z : Circle => circleOfClosedPath (R.crosscut.trans
      (boundaryClosingArc _ R.crosscut_start_norm))
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)) =
      (circleOfClosedPath (R.crosscut.trans (boundaryClosingArc _ R.crosscut_start_norm))) ∘
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm from rfl,
    hr, circleOfClosedPath_range, Path.trans_range]
theorem crosscut_norm_le (R : HalfPlaneRay) (t : PathTime) : ‖R.crosscut t‖ ≤ 1 := by
  by_cases ht : t < ⊤
  · change ‖R.compactify t‖ ≤ 1
    rw [compactify, dif_pos ht]
    exact halfPlaneDisk_norm_le (R.nonneg _)
  · have he : t = ⊤ := top_le_iff.mp (not_lt.mp ht)
    subst t
    change ‖R.compactify ⊤‖ ≤ 1
    rw [R.compactify_top, norm_one]
theorem filling_subset (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) :
    closure (jordanInterior H) ⊆ Metric.closedBall 0 1 ∧
      jordanInterior H ⊆ Metric.ball 0 1 := by
  have hcl : closure (jordanInterior H) ⊆ Metric.closedBall 0 1 := by
    apply jordan_fill_subset_closed_unitDisk
    intro z hz
    rw [hH] at hz
    rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact R.crosscut_norm_le t
    · exact (boundaryClosingArc_norm _ _ t).le
  refine ⟨hcl, ?_⟩
  have hi := interior_mono hcl
  rwa [interior_closure_jordanInterior, interior_closedBall _ one_ne_zero] at hi
public abbrev CutDomain (R : HalfPlaneRay) := {z : ℂ // z ∈ Metric.closedBall 0 1 \ range R.crosscut}
public def side (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ) (z : R.CutDomain) : Bool :=
  if z.val ∈ closure (jordanInterior H) then false else true
theorem isLocallyConstant_side (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) :
    IsLocallyConstant (R.side H) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  by_cases hz : z.val ∈ closure (jordanInterior H)
  · have hn : ∃ ε > 0, Metric.ball z.val ε ∩ Metric.closedBall 0 1 ⊆
        closure (jordanInterior H) := by
      by_cases hi : z.val ∈ jordanInterior H
      · obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp (jordanInterior_isOpen H) z.val hi
        exact ⟨ε, hε, fun _ h => subset_closure (hB h.1)⟩
      · have hf : z.val ∈ frontier (jordanInterior H) := by
          rw [(jordanInterior_isOpen H).frontier_eq]
          exact ⟨hz, hi⟩
        obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp
          (isCompact_range R.crosscut.continuous).isClosed.isOpen_compl z.val z.property.2
        refine ⟨ε, hε, closed_disk_neighborhood_in_filling H (R.filling_subset hH).2 hf hε ?_⟩
        rintro w ⟨hw, hwf⟩
        rw [hH] at hwf
        rcases hwf with hwc | ⟨t, rfl⟩
        · exact (hB hw hwc).elim
        · exact mem_sphere_zero_iff_norm.mpr (boundaryClosingArc_norm _ _ t)
    obtain ⟨ε, hε, hB⟩ := hn
    have hnear : ∀ᶠ w : R.CutDomain in 𝓝 z, w.val ∈ Metric.ball z.val ε :=
      continuous_subtype_val.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
    filter_upwards [hnear] with w hw
    simp only [side, if_pos hz, if_pos (hB ⟨hw, w.property.1⟩)]
  · have hnear : ∀ᶠ w : R.CutDomain in 𝓝 z, w.val ∈ (closure (jordanInterior H))ᶜ :=
      continuous_subtype_val.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hz)
    filter_upwards [hnear] with w hw
    simp only [side, if_neg hz, if_neg hw]
theorem start_eq_real (R : HalfPlaneRay) :
    R.compactify 0 = halfPlaneDisk ((R.curve ⟨0, bot_lt_top⟩).re : ℂ) := by
  have ht : (0 : PathTime) < ⊤ := bot_lt_top
  rw [compactify, dif_pos ht]
  congr 1
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using R.start
theorem side_boundary (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H)
    (x : ℝ) (hmiss : halfPlaneDisk x ∉ range R.crosscut) :
    R.side H ⟨halfPlaneDisk x, Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using (cayleyBoundary_norm x).le), hmiss⟩ =
      if x ≤ (R.curve ⟨0, bot_lt_top⟩).re then false else true := by
  have hnot : halfPlaneDisk x ∉ jordanInterior H := by
    intro hi
    have hl : ‖halfPlaneDisk x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using (R.filling_subset hH).2 hi
    rw [cayleyBoundary_norm] at hl
    exact lt_irrefl _ hl
  have hc : halfPlaneDisk x ∈ closure (jordanInterior H) ↔ x ≤ (R.curve ⟨0, bot_lt_top⟩).re := by
    have he : halfPlaneDisk x ∈ closure (jordanInterior H) ↔ halfPlaneDisk x ∈ frontier (jordanInterior H) := by
      rw [(jordanInterior_isOpen H).frontier_eq]
      simp only [Set.mem_sdiff, hnot, not_false_eq_true, and_true]
    rw [he, hH, mem_union, or_iff_right hmiss]
    have hb := cayleyBoundary_mem_closingArc (R.curve ⟨0, bot_lt_top⟩).re x
    have heq : (fun t : PathTime => boundaryClosingArc (R.compactify 0) R.crosscut_start_norm t) =
        (fun t : PathTime => boundaryClosingArc
          (halfPlaneDisk ((R.curve ⟨0, bot_lt_top⟩).re : ℂ))
          (cayleyBoundary_norm (R.curve ⟨0, bot_lt_top⟩).re) t) := by
      funext t
      change standardCirclePoint _ = standardCirclePoint _
      rw [R.start_eq_real]
    change halfPlaneDisk x ∈ range (fun t : PathTime =>
      boundaryClosingArc (R.compactify 0) R.crosscut_start_norm t) ↔ _
    rw [heq]
    exact hb
  simp only [side, hc]
end HalfPlaneRay
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RaySideConnectivity ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.HalfPlaneRay
theorem subset_complement (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ)
    (hf : R.IsJordan H) :
    jordanInterior H ⊆ Metric.ball 0 1 \ range R.crosscut := by
  intro z hz
  refine ⟨(R.filling_subset hf).2 hz, ?_⟩
  intro hp
  have hfront : z ∈ frontier (jordanInterior H) := hf ▸ Or.inl hp
  have hi : z ∈ interior (jordanInterior H) := by
    simpa only [(jordanInterior_isOpen H).interior_eq] using hz
  exact Set.disjoint_left.mp disjoint_interior_frontier hi hfront
theorem component_in_or_out (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ)
    (hf : R.IsJordan H)
    {V : Set ℂ} (hV : IsPreconnected V)
    (hsub : V ⊆ Metric.ball 0 1 \ range R.crosscut) :
    V ⊆ jordanInterior H ∨ V ⊆ (closure (jordanInterior H))ᶜ := by
  apply hV.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
  · exact disjoint_compl_right.mono_left subset_closure
  · intro z hz
    by_cases hin : z ∈ jordanInterior H
    · exact Or.inl hin
    · right
      intro hcl
      have hfront : z ∈ frontier (jordanInterior H) := by
        rw [(jordanInterior_isOpen H).frontier_eq]
        exact ⟨hcl, hin⟩
      rw [hf] at hfront
      rcases hfront with hp | ⟨t, rfl⟩
      · exact (hsub hz).2 hp
      · have hn : ‖boundaryClosingArc _ R.crosscut_start_norm t‖ < 1 := by
          simpa only [Metric.mem_ball, dist_zero_right] using (hsub hz).1
        rw [boundaryClosingArc_norm] at hn
        exact lt_irrefl _ hn
theorem exterior_connected (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ)
    (hf : R.IsJordan H) :
    IsConnected (Metric.ball 0 1 \ closure (jordanInterior H)) := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hd, hcover, _, _⟩ :=
    hsep R.crosscut.toContinuousMap R.compactify_injective
      R.crosscut_start_norm (by
        change ‖R.compactify ⊤‖ = 1
        rw [R.compactify_top, norm_one])
      R.crosscut_interior
  have hJsub := subset_complement R H hf
  have hJUorV : jordanInterior H ⊆ U ∨ jordanInterior H ⊆ V := by
    apply (isConnected_jordanInterior H).isPreconnected.subset_or_subset hUo hVo hd
    exact fun z hz => hcover ▸ hJsub hz
  have hcase (A B : Set ℂ) (hAc : IsConnected A) (hBc : IsConnected B)
      (hAB : Disjoint A B) (hc : A ∪ B = Metric.ball 0 1 \ range R.crosscut)
      (hJA : jordanInterior H ⊆ A) :
      Metric.ball 0 1 \ closure (jordanInterior H) = B := by
    have hAsub : A ⊆ Metric.ball 0 1 \ range R.crosscut := hc ▸ subset_union_left
    have hBsub : B ⊆ Metric.ball 0 1 \ range R.crosscut := hc ▸ subset_union_right
    have hAJ : A ⊆ jordanInterior H := by
      rcases component_in_or_out R H hf hAc.isPreconnected hAsub with h | h
      · exact h
      · obtain ⟨z, hz⟩ := (isConnected_jordanInterior H).nonempty
        exact (h (hJA hz) (subset_closure hz)).elim
    have hBout : B ⊆ (closure (jordanInterior H))ᶜ := by
      rcases component_in_or_out R H hf hBc.isPreconnected hBsub with h | h
      · obtain ⟨z, hz⟩ := hBc.nonempty
        exact (Set.disjoint_left.mp hAB (hJA (h hz)) hz).elim
      · exact h
    apply Subset.antisymm
    · intro z hz
      have hn : z ∉ range R.crosscut := by
        intro hp
        exact hz.2 (frontier_subset_closure (hf ▸ Or.inl hp))
      have hu : z ∈ A ∪ B := hc ▸ ⟨hz.1, hn⟩
      rcases hu with hA | hB
      · exact (hz.2 (subset_closure (hAJ hA))).elim
      · exact hB
    · intro z hz
      exact ⟨(hBsub hz).1, hBout hz⟩
  rcases hJUorV with h | h
  · rw [hcase U V hUc hVc hd hcover h]
    exact hVc
  · rw [hcase V U hVc hUc hd.symm (union_comm U V ▸ hcover) h]
    exact hUc
theorem leftSide_connected (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ) (hf : R.IsJordan H) :
    IsConnected (closure (jordanInterior H) \ range R.crosscut) := by
  apply (isConnected_jordanInterior H).subset_closure
  · intro z hz
    exact ⟨subset_closure hz, (R.subset_complement H hf hz).2⟩
  · exact sdiff_subset
theorem rightSide_connected (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) (H : ℂ ≃ₜ ℂ) (hf : R.IsJordan H) :
    IsConnected (Metric.closedBall 0 1 \ closure (jordanInterior H)) := by
  apply (R.exterior_connected hsep H hf).subset_closure
  · exact sdiff_subset_sdiff_left Metric.ball_subset_closedBall
  · intro z hz
    have hh : z ∈ (closure (jordanInterior H))ᶜ ∩ closure (Metric.ball (0 : ℂ) 1) := by
      refine ⟨hz.2, ?_⟩
      simpa only [closure_ball _ one_ne_zero] using hz.1
    have hi := isClosed_closure.isOpen_compl.inter_closure hh
    change z ∈ closure (Metric.ball 0 1 ∩ (closure (jordanInterior H))ᶜ)
    simpa only [inter_comm] using hi
end CircleDomainRigidity.HalfPlaneRay
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VerticalRayAvoidance ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
private theorem vertical_im_nonneg (x y : ℝ) (hy : 0 ≤ y) (t : PathTime) :
    0 ≤ ((x : ℂ) + ((t : ℝ) * y : ℝ) * Complex.I).im := by
  simpa using mul_nonneg t.property.1 hy
public def verticalCayleyPath (x y : ℝ) (hy : 0 ≤ y) : C(PathTime, ℂ) :=
  ⟨fun t => halfPlaneDisk ((x : ℂ) + ((t : ℝ) * y : ℝ) * Complex.I),
    continuousOn_halfPlaneDisk.comp_continuous
      (continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.mul_const y)).mul continuous_const))
      (vertical_im_nonneg x y hy)⟩
theorem verticalCayleyPath_norm_le (x y : ℝ) (hy : 0 ≤ y) (t : PathTime) :
    ‖verticalCayleyPath x y hy t‖ ≤ 1 := halfPlaneDisk_norm_le (vertical_im_nonneg x y hy t)
@[simp] theorem verticalCayleyPath_zero (x y : ℝ) (hy : 0 ≤ y) :
    verticalCayleyPath x y hy 0 = halfPlaneDisk x := by simp [verticalCayleyPath]
@[simp] theorem verticalCayleyPath_one (x y : ℝ) (hy : 0 ≤ y) :
    verticalCayleyPath x y hy 1 = halfPlaneDisk ((x : ℂ) + (y : ℂ) * Complex.I) := by
  simp [verticalCayleyPath]
theorem verticalCayleyPath_common_strip_bound
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (Y : ℝ) :
    ∃ M : ℝ, ∀ x y : ℝ, ∀ hy : 0 ≤ y, y ≤ Y → ∀ γ : K, ∀ k : ℤ,
      ¬ Disjoint (range (verticalCayleyPath x y hy))
        (range (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut) →
      |x - (k : ℝ)| ≤ M := by
  obtain ⟨M, hM⟩ := compact_disk_rays_angle_bound_on_strip K hK hKS Y
  refine ⟨M, ?_⟩
  intro x y hy hyY γ k hh
  obtain ⟨z, ⟨s, hs⟩, ⟨t, ht⟩⟩ := Set.not_disjoint_iff.mp hh
  have he : verticalCayleyPath x y hy s =
      (translatedHalfPlaneRay γ.val (hKS γ.property) k).compactify t := hs.trans ht.symm
  have hnonneg := vertical_im_nonneg x y hy s
  have htop : t < ⊤ := by
    by_contra hn
    have het : t = ⊤ := top_le_iff.mp (not_lt.mp hn)
    rw [het, HalfPlaneRay.compactify_top] at he
    exact halfPlaneDisk_ne_one hnonneg he
  rw [HalfPlaneRay.compactify, dif_pos htop] at he
  have hc := halfPlaneDisk_injOn hnonneg
    ((translatedHalfPlaneRay γ.val (hKS γ.property) k).nonneg ⟨t, htop⟩) he
  have hdep : diskRayDepth γ.val ⟨t, htop⟩ = (s : ℝ) * y := by
    have hi := congrArg Complex.im hc
    simpa only [verticalCayleyPath, ContinuousMap.coe_mk, translatedHalfPlaneRay,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Complex.intCast_im, diskRayComplex_im] using hi.symm
  have hdle : diskRayDepth γ.val ⟨t, htop⟩ ≤ y := by
    rw [hdep]
    exact mul_le_of_le_one_left hy s.property.2
  have hre : x = diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 ⟨t, htop⟩ + (k : ℝ) := by
    have hr := congrArg Complex.re hc
    simpa [verticalCayleyPath, translatedHalfPlaneRay, diskRayComplex] using hr
  have hb := hM γ ⟨t, htop⟩ (hdle.trans hyY)
  have hsub : x - (k : ℝ) =
      diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 ⟨t, htop⟩ := by linarith
  rwa [hsub]
theorem verticalCayleyPath_ray_intersection_strip_bound
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (x y Y : ℝ) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    ∃ M : ℝ, ∀ γ : K, ∀ k : ℤ,
      ¬ Disjoint (range (verticalCayleyPath x y hy))
        (range (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut) →
      |x - (k : ℝ)| ≤ M := by
  obtain ⟨M, hM⟩ := verticalCayleyPath_common_strip_bound K hK hKS Y
  exact ⟨M, hM x y hy hyY⟩
theorem verticalCayleyPath_ray_intersection_bound
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (x y : ℝ) (hy : 0 ≤ y) :
    ∃ M : ℝ, ∀ γ : K, ∀ k : ℤ,
      ¬ Disjoint (range (verticalCayleyPath x y hy))
        (range (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut) →
      |x - (k : ℝ)| ≤ M :=
  verticalCayleyPath_ray_intersection_strip_bound K hK hKS x y y hy le_rfl
theorem far_translates_miss_verticalCayleyPath
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (x y : ℝ) (hy : 0 ≤ y) :
    ∃ M : ℝ, ∀ γ : K, ∀ k : ℤ, M < |x - (k : ℝ)| →
      Disjoint (range (verticalCayleyPath x y hy))
        (range (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut) := by
  obtain ⟨M, hM⟩ := verticalCayleyPath_ray_intersection_bound K hK hKS x y hy
  refine ⟨M, ?_⟩
  intro γ k hk
  by_contra hh
  exact (not_le_of_gt hk) (hM γ k hh)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FarRaySides ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace HalfPlaneRay
theorem side_eq_boundary_of_vertical_avoidance (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ}
    (hH : R.IsJordan H) (x y : ℝ) (hy : 0 ≤ y)
    (hmiss : Disjoint (range (verticalCayleyPath x y hy)) (range R.crosscut)) :
    (if halfPlaneDisk ((x : ℂ) + (y : ℂ) * Complex.I) ∈ closure (jordanInterior H)
      then false else true) = if x ≤ (R.curve ⟨0, bot_lt_top⟩).re then false else true := by
  have hm (t : PathTime) : verticalCayleyPath x y hy t ∉ range R.crosscut :=
    Set.disjoint_left.mp hmiss (mem_range_self t)
  let f : PathTime → R.CutDomain := fun t =>
    ⟨verticalCayleyPath x y hy t, Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using verticalCayleyPath_norm_le x y hy t), hm t⟩
  have hc : Continuous f := (verticalCayleyPath x y hy).continuous.subtype_mk _
  have he := ((R.isLocallyConstant_side hH).comp_continuous hc).apply_eq_of_preconnectedSpace
    (1 : PathTime) 0
  have h0 : halfPlaneDisk x ∉ range R.crosscut := by simpa only [verticalCayleyPath_zero] using hm 0
  have hb := R.side_boundary hH x h0
  have he' : (if halfPlaneDisk ((x : ℂ) + (y : ℂ) * Complex.I) ∈ closure (jordanInterior H)
      then false else true) = (if halfPlaneDisk x ∈ closure (jordanInterior H) then false else true) := by
    simpa only [Function.comp_apply, side, f, verticalCayleyPath_zero, verticalCayleyPath_one] using he
  exact he'.trans hb
end HalfPlaneRay
theorem translated_sides_eventually_fixed
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∃ N : ℝ, 0 < N ∧ ∀ (γ : K) (x y : ℝ), |x| ≤ X → ∀ _hy : 0 ≤ y, y ≤ Y →
      ∀ (k : ℤ) (H : ℂ ≃ₜ ℂ), (translatedHalfPlaneRay γ.val (hKS γ.property) k).IsJordan H →
      (N < (k : ℝ) → halfPlaneDisk ((x : ℂ) + (y : ℂ) * Complex.I) ∈ closure (jordanInterior H)) ∧
      ((k : ℝ) < -N → halfPlaneDisk ((x : ℂ) + (y : ℂ) * Complex.I) ∉ closure (jordanInterior H)) := by
  obtain ⟨M, hM⟩ := verticalCayleyPath_common_strip_bound K hK hKS Y
  obtain ⟨A, hA⟩ := compact_disk_rays_angle_bound_on_strip K hK hKS Y
  let N := |M| + |A| + X + 2
  refine ⟨N, by dsimp [N]; positivity, ?_⟩
  intro γ x y hx hy hyY k H hH
  have hzero : diskRayDepth γ.val ⟨0, bot_lt_top⟩ = 0 := by
    simp only [diskRayDepth, (hKS γ.property).2.1, Real.log_one, neg_zero]
  have ha := hA γ ⟨0, bot_lt_top⟩ (by simpa only [hzero] using hY)
  have hlo : -|A| ≤ diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 ⟨0, bot_lt_top⟩ :=
    (abs_le.mp ha).1.trans' (neg_le_neg (le_abs_self A))
  have hhi : diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 ⟨0, bot_lt_top⟩ ≤ |A| :=
    (abs_le.mp ha).2.trans (le_abs_self A)
  have hstart : ((translatedHalfPlaneRay γ.val (hKS γ.property) k).curve ⟨0, bot_lt_top⟩).re =
      diskRayAngle γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 ⟨0, bot_lt_top⟩ + (k : ℝ) := by
    simp [translatedHalfPlaneRay, diskRayComplex]
  have hside (hk : M < |x - (k : ℝ)|) := by
    have hmiss : Disjoint (range (verticalCayleyPath x y hy))
        (range (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut) := by
      by_contra hn
      exact (not_le_of_gt hk) (hM x y hy hyY γ k hn)
    exact HalfPlaneRay.side_eq_boundary_of_vertical_avoidance _ hH x y hy hmiss
  constructor
  · intro hk
    have hlarge : M < |x - (k : ℝ)| := by
      have hab := neg_le_abs (x - (k : ℝ))
      have hm := le_abs_self M
      have hx' := (abs_le.mp hx).2
      dsimp [N] at hk
      linarith [abs_nonneg A]
    have hs := hside hlarge
    have hle : x ≤ ((translatedHalfPlaneRay γ.val (hKS γ.property) k).curve ⟨0, bot_lt_top⟩).re := by
      rw [hstart]
      have hx' := (abs_le.mp hx).2
      dsimp [N] at hk
      linarith [abs_nonneg M]
    simp only [if_pos hle] at hs
    by_contra hn
    simp only [if_neg hn] at hs
    cases hs
  · intro hk
    have hlarge : M < |x - (k : ℝ)| := by
      have hab := le_abs_self (x - (k : ℝ))
      have hm := le_abs_self M
      have hx' := (abs_le.mp hx).1
      dsimp [N] at hk
      linarith [abs_nonneg A]
    have hs := hside hlarge
    have hlt : ((translatedHalfPlaneRay γ.val (hKS γ.property) k).curve ⟨0, bot_lt_top⟩).re < x := by
      rw [hstart]
      have hx' := (abs_le.mp hx).1
      dsimp [N] at hk
      linarith [abs_nonneg M]
    simp only [if_neg (not_le_of_gt hlt)] at hs
    intro hin
    simp only [if_pos hin] at hs
    cases hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GeometricRayIndex ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def rayJordan (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) : ℂ ≃ₜ ℂ :=
  Classical.choose ((translatedHalfPlaneRay γ hγ k).exists_jordan hsch)
theorem rayJordan_spec (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) :
    (translatedHalfPlaneRay γ hγ k).IsJordan (rayJordan hsch γ hγ k) :=
  Classical.choose_spec ((translatedHalfPlaneRay γ hγ k).exists_jordan hsch)
public def rayRightIndices (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (z : ℂ) : Set ℤ :=
  {k | halfPlaneDisk z ∉ closure (jordanInterior (rayJordan hsch γ hγ k))}
public def geometricRayIndex (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (z : ℂ) : ℤ := sSup (rayRightIndices hsch γ hγ z)
theorem compact_ray_indices_bounded (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∃ B : ℤ, 0 < B ∧ ∀ (γ : K) (x y : ℝ), |x| ≤ X → 0 ≤ y → y ≤ Y →
      (-B ∈ rayRightIndices hsch γ.val (hKS γ.property) ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
      B ∈ upperBounds (rayRightIndices hsch γ.val (hKS γ.property) ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  obtain ⟨N, hN, hfixed⟩ := translated_sides_eventually_fixed K hK hKS X Y hX hY
  obtain ⟨B, hB⟩ := exists_int_gt N
  have hBpos : 0 < B := by exact_mod_cast hN.trans hB
  refine ⟨B, hBpos, ?_⟩
  intro γ x y hx hy hyY
  have hneg : ((-B : ℤ) : ℝ) < -N := by rw [Int.cast_neg]; linarith
  constructor
  · exact (hfixed γ x y hx hy hyY (-B) (rayJordan hsch γ.val (hKS γ.property) (-B))
      (rayJordan_spec hsch γ.val (hKS γ.property) (-B))).2 hneg
  · intro k hk
    by_contra hnot
    have hBk : B < k := lt_of_not_ge hnot
    have hNk : N < (k : ℝ) := hB.trans (by exact_mod_cast hBk)
    exact hk ((hfixed γ x y hx hy hyY k (rayJordan hsch γ.val (hKS γ.property) k)
      (rayJordan_spec hsch γ.val (hKS γ.property) k)).1 hNk)
theorem rayRightIndices_nonempty_bddAbove (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (z : ℂ) (hz : 0 ≤ z.im) :
    (rayRightIndices hsch γ hγ z).Nonempty ∧ BddAbove (rayRightIndices hsch γ hγ z) := by
  obtain ⟨B, _, hb⟩ := compact_ray_indices_bounded hsch {γ} isCompact_singleton
    (by simpa only [singleton_subset_iff] using hγ) |z.re| z.im (abs_nonneg _) hz
  have h := hb ⟨γ, mem_singleton γ⟩ z.re z.im le_rfl hz le_rfl
  have he : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  simpa only [he] using And.intro (show (rayRightIndices hsch γ hγ
    ((z.re : ℂ) + (z.im : ℂ) * Complex.I)).Nonempty from ⟨-B, h.1⟩)
    (show BddAbove (rayRightIndices hsch γ hγ ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) from ⟨B, h.2⟩)
theorem geometricRayIndex_isGreatest (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (z : ℂ) (hz : 0 ≤ z.im) :
    IsGreatest (rayRightIndices hsch γ hγ z) (geometricRayIndex hsch γ hγ z) := by
  obtain ⟨hne, hbdd⟩ := rayRightIndices_nonempty_bddAbove hsch γ hγ z hz
  exact ⟨Int.csSup_mem hne hbdd, fun _ hk => le_csSup hbdd hk⟩
theorem compact_geometricRayIndex_bound (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∃ M : ℝ, ∀ (γ : K) (x y : ℝ), |x| ≤ X → 0 ≤ y → y ≤ Y →
      |(geometricRayIndex hsch γ.val (hKS γ.property) ((x : ℂ) + (y : ℂ) * Complex.I) : ℝ)| ≤ M := by
  obtain ⟨B, _, hB⟩ := compact_ray_indices_bounded hsch K hK hKS X Y hX hY
  refine ⟨(B : ℝ), ?_⟩
  intro γ x y hx hy hyY
  obtain ⟨hlow, hupp⟩ := hB γ x y hx hy hyY
  have hnon : (rayRightIndices hsch γ.val (hKS γ.property) ((x : ℂ) + (y : ℂ) * Complex.I)).Nonempty :=
    ⟨-B, hlow⟩
  have hbdd : BddAbove (rayRightIndices hsch γ.val (hKS γ.property) ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    ⟨B, hupp⟩
  have hsup := Int.csSup_mem hnon hbdd
  have hl := le_csSup hbdd hlow
  have hu := hupp hsup
  apply abs_le.mpr
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GeometricIndexBoundary ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem diskRayAngle_zero (γ : C(PathTime, ℂ)) (hi : Injective γ) (he : γ ⊤ = 0) :
    diskRayAngle γ hi he ⟨0, bot_lt_top⟩ = circleRepresentative (normalizedArgument (γ 0)) := by
  have h := diskRayAngle_mul_prefix γ hi he (⟨0, bot_lt_top⟩ : DiskRayTime) 0
  simpa only [zero_mul, realCirclePathLift,
    (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero,
    initialArcAngles, ContinuousMap.coe_mk, puncturedArgument] using h
theorem HalfPlaneRay.boundary_hit_iff (R : HalfPlaneRay) (x : ℝ) :
    halfPlaneDisk x ∈ range R.crosscut ↔ x = (R.curve ⟨0, bot_lt_top⟩).re := by
  constructor
  · rintro ⟨t, ht⟩
    have htlt : t < ⊤ := by
      by_contra hn
      have he : t = ⊤ := top_le_iff.mp (not_lt.mp hn)
      subst t
      change R.compactify ⊤ = halfPlaneDisk x at ht
      rw [R.compactify_top] at ht
      exact cayleyBoundary_ne_one x ht.symm
    change R.compactify t = halfPlaneDisk x at ht
    rw [HalfPlaneRay.compactify, dif_pos htlt] at ht
    have hc := halfPlaneDisk_injOn (R.nonneg ⟨t, htlt⟩) (by simp) ht
    have hzero : t = 0 := by
      by_contra hn
      have hp := R.positive ⟨t, htlt⟩ (lt_of_le_of_ne bot_le (Ne.symm hn))
      have hi := congrArg Complex.im hc
      simp only [Complex.ofReal_im] at hi
      exact (ne_of_gt hp) hi
    subst t
    exact (congrArg Complex.re hc).symm
  · intro hx
    refine ⟨0, ?_⟩
    change R.compactify 0 = halfPlaneDisk x
    rw [R.start_eq_real, hx]
theorem rayRightIndices_boundary_iff (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (x : ℝ)
    (hx : ∀ k : ℤ, x ≠ circleRepresentative (normalizedArgument (γ 0)) + (k : ℝ)) (k : ℤ) :
    k ∈ rayRightIndices hsch γ hγ (x : ℂ) ↔
      (k : ℝ) < x - circleRepresentative (normalizedArgument (γ 0)) := by
  let R := translatedHalfPlaneRay γ hγ k
  have hstart : (R.curve ⟨0, bot_lt_top⟩).re =
      circleRepresentative (normalizedArgument (γ 0)) + (k : ℝ) := by
    simp only [R, translatedHalfPlaneRay, ContinuousMap.coe_mk, Complex.add_re, Complex.intCast_re]
    simp only [diskRayComplex, ContinuousMap.coe_mk, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, diskRayAngle_zero]
  have hmiss : halfPlaneDisk x ∉ range R.crosscut := by
    rw [R.boundary_hit_iff, hstart]
    exact hx k
  have hb := R.side_boundary (rayJordan_spec hsch γ hγ k) x hmiss
  change (if halfPlaneDisk x ∈ closure (jordanInterior (rayJordan hsch γ hγ k)) then false else true) = _ at hb
  rw [hstart] at hb
  by_cases hc : halfPlaneDisk x ∈ closure (jordanInterior (rayJordan hsch γ hγ k))
  · have hle : x ≤ circleRepresentative (normalizedArgument (γ 0)) + (k : ℝ) := by
      by_contra hn
      simp only [if_pos hc, if_neg hn] at hb
      cases hb
    exact iff_of_false (fun h => h hc) (by linarith)
  · have hlt : circleRepresentative (normalizedArgument (γ 0)) + (k : ℝ) < x := by
      by_contra hn
      have hle := le_of_not_gt hn
      simp only [if_neg hc, if_pos hle] at hb
      cases hb
    exact iff_of_true hc (by linarith)
theorem geometricRayIndex_boundary_floor (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (x : ℝ)
    (hx : ∀ k : ℤ, x ≠ circleRepresentative (normalizedArgument (γ 0)) + (k : ℝ)) :
    geometricRayIndex hsch γ hγ (x : ℂ) =
      ⌊x - circleRepresentative (normalizedArgument (γ 0))⌋ := by
  let a := circleRepresentative (normalizedArgument (γ 0))
  have hfloor : (⌊x - a⌋ : ℝ) < x - a := by
    apply lt_of_le_of_ne (Int.floor_le _)
    intro he
    exact hx ⌊x - a⌋ (by linarith)
  have hmem : ⌊x - a⌋ ∈ rayRightIndices hsch γ hγ (x : ℂ) :=
    (rayRightIndices_boundary_iff hsch γ hγ x hx _).mpr hfloor
  have hJ := geometricRayIndex_isGreatest hsch γ hγ (x : ℂ) (by simp)
  apply le_antisymm
  · apply Int.le_floor.mpr
    exact ((rayRightIndices_boundary_iff hsch γ hγ x hx _).mp hJ.1).le
  · exact hJ.2 hmem
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TranslatedRayOrder ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem translated_curve_avoids_crosscut (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) {k l : ℤ} (hkl : k ≠ l) (t : DiskRayTime) :
    halfPlaneDisk ((translatedHalfPlaneRay γ hγ l).curve t) ∉
      range (translatedHalfPlaneRay γ hγ k).crosscut := by
  let R := translatedHalfPlaneRay γ hγ k
  let S := translatedHalfPlaneRay γ hγ l
  rintro ⟨s, hs⟩
  have hst : s < ⊤ := by
    by_contra hn
    have he : s = ⊤ := top_le_iff.mp (not_lt.mp hn)
    subst s
    change R.compactify ⊤ = halfPlaneDisk (S.curve t) at hs
    rw [R.compactify_top] at hs
    exact halfPlaneDisk_ne_one (S.nonneg t) hs.symm
  change R.compactify s = halfPlaneDisk (S.curve t) at hs
  rw [HalfPlaneRay.compactify, dif_pos hst] at hs
  have hc := halfPlaneDisk_injOn (R.nonneg ⟨s, hst⟩) (S.nonneg t) hs
  exact hkl ((translatedHalfPlaneRay_meet_iff γ hγ k l ⟨s, hst⟩ t).mp hc).1
theorem translated_ray_side_value (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) {k l : ℤ} (hkl : k ≠ l)
    (H : ℂ ≃ₜ ℂ) (hH : (translatedHalfPlaneRay γ hγ k).IsJordan H) (t : DiskRayTime) :
    (if halfPlaneDisk ((translatedHalfPlaneRay γ hγ l).curve t) ∈ closure (jordanInterior H)
      then false else true) = if l ≤ k then false else true := by
  let R := translatedHalfPlaneRay γ hγ k
  let S := translatedHalfPlaneRay γ hγ l
  let f : DiskRayTime → R.CutDomain := fun u => ⟨halfPlaneDisk (S.curve u),
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using halfPlaneDisk_norm_le (S.nonneg u)),
    translated_curve_avoids_crosscut γ hγ hkl u⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    exact continuousOn_halfPlaneDisk.comp_continuous S.curve.continuous S.nonneg
  let : PreconnectedSpace DiskRayTime := Subtype.preconnectedSpace
    (isPreconnected_Iio (a := (⊤ : PathTime)))
  have he := ((R.isLocallyConstant_side hH).comp_continuous hc).apply_eq_of_preconnectedSpace
    t (⟨0, bot_lt_top⟩ : DiskRayTime)
  have hs0 : S.curve ⟨0, bot_lt_top⟩ = ((S.curve ⟨0, bot_lt_top⟩).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using S.start
  have hm : halfPlaneDisk ((S.curve ⟨0, bot_lt_top⟩).re : ℂ) ∉ range R.crosscut := by
    rw [← hs0]
    exact translated_curve_avoids_crosscut γ hγ hkl ⟨0, bot_lt_top⟩
  have hb := R.side_boundary hH (S.curve ⟨0, bot_lt_top⟩).re hm
  have he' : (if halfPlaneDisk (S.curve t) ∈ closure (jordanInterior H) then false else true) =
      (if halfPlaneDisk ((S.curve ⟨0, bot_lt_top⟩).re : ℂ) ∈ closure (jordanInterior H) then false else true) := by
    change (if halfPlaneDisk (S.curve t) ∈ closure (jordanInterior H) then false else true) =
      (if halfPlaneDisk (S.curve ⟨0, bot_lt_top⟩) ∈ closure (jordanInterior H) then false else true) at he
    rw [hs0] at he
    exact he
  have hle : (S.curve ⟨0, bot_lt_top⟩).re ≤ (R.curve ⟨0, bot_lt_top⟩).re ↔ l ≤ k := by
    simp only [S, R, translatedHalfPlaneRay, ContinuousMap.coe_mk, Complex.add_re,
      diskRayComplex, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.intCast_re,
      add_le_add_iff_left, Int.cast_le]
  exact he'.trans (hb.trans (by simp only [hle]))
theorem later_ray_right (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    {k l : ℤ} (hkl : k < l) (H : ℂ ≃ₜ ℂ)
    (hH : (translatedHalfPlaneRay γ hγ k).IsJordan H) (t : DiskRayTime) :
    halfPlaneDisk ((translatedHalfPlaneRay γ hγ l).curve t) ∉ closure (jordanInterior H) := by
  have h := translated_ray_side_value γ hγ hkl.ne H hH t
  rw [if_neg (not_le_of_gt hkl)] at h
  intro hi
  rw [if_pos hi] at h
  cases h
theorem earlier_ray_left (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    {k l : ℤ} (hlk : l < k) (H : ℂ ≃ₜ ℂ)
    (hH : (translatedHalfPlaneRay γ hγ k).IsJordan H) (t : DiskRayTime) :
    halfPlaneDisk ((translatedHalfPlaneRay γ hγ l).curve t) ∈ closure (jordanInterior H) := by
  have h := translated_ray_side_value γ hγ hlk.ne' H hH t
  rw [if_pos hlk.le] at h
  by_contra hi
  rw [if_neg hi] at h
  cases h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TranslatedSideNesting ===
section
open Set Function Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem HalfPlaneRay.boundary_right (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ}
    (hH : R.IsJordan H) {x : ℝ} (hx : (R.curve ⟨0, bot_lt_top⟩).re < x) :
    halfPlaneDisk x ∉ closure (jordanInterior H) := by
  have hm : halfPlaneDisk x ∉ range R.crosscut := by
    rw [R.boundary_hit_iff]
    exact ne_of_gt hx
  have hb := R.side_boundary hH x hm
  change (if halfPlaneDisk x ∈ closure (jordanInterior H) then false else true) = _ at hb
  rw [if_neg (not_le_of_gt hx)] at hb
  intro hi
  rw [if_pos hi] at hb
  cases hb
 theorem earlier_crosscut_in_later_filling (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) {k l : ℤ} (hkl : k < l)
    (H : ℂ ≃ₜ ℂ) (hH : (translatedHalfPlaneRay γ hγ l).IsJordan H) :
    range (translatedHalfPlaneRay γ hγ k).crosscut ⊆ closure (jordanInterior H) := by
  rintro z ⟨t, rfl⟩
  by_cases ht : t < ⊤
  · change (translatedHalfPlaneRay γ hγ k).compactify t ∈ _
    rw [HalfPlaneRay.compactify, dif_pos ht]
    exact earlier_ray_left γ hγ hkl H hH ⟨t, ht⟩
  · have he : t = ⊤ := top_le_iff.mp (not_lt.mp ht)
    subst t
    have hf : (1 : ℂ) ∈ frontier (jordanInterior H) := by
      rw [hH]
      left
      exact ⟨⊤, (translatedHalfPlaneRay γ hγ l).compactify_top⟩
    change (translatedHalfPlaneRay γ hγ k).compactify ⊤ ∈ _
    rw [HalfPlaneRay.compactify_top]
    exact frontier_subset_closure hf
 theorem translated_rightSide_antitone (hsep : UnitDiskCrosscutSeparation)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    {k l : ℤ} (hkl : k < l) (Hk Hl : ℂ ≃ₜ ℂ)
    (hk : (translatedHalfPlaneRay γ hγ k).IsJordan Hk)
    (hl : (translatedHalfPlaneRay γ hγ l).IsJordan Hl) :
    Metric.closedBall 0 1 \ closure (jordanInterior Hl) ⊆
      Metric.closedBall 0 1 \ closure (jordanInterior Hk) := by
  let R := translatedHalfPlaneRay γ hγ k
  let S := translatedHalfPlaneRay γ hγ l
  let A := Metric.closedBall (0 : ℂ) 1 \ closure (jordanInterior Hl)
  have havoid : ∀ z : A, z.val ∉ range R.crosscut := by
    intro z hz
    exact z.property.2 (earlier_crosscut_in_later_filling γ hγ hkl Hl hl hz)
  let f : A → R.CutDomain := fun z => ⟨z.val, z.property.1, havoid z⟩
  have hc : Continuous f := continuous_subtype_val.subtype_mk _
  let : PreconnectedSpace A := Subtype.preconnectedSpace
    (S.rightSide_connected hsep Hl hl).isPreconnected
  let x : ℝ := max (R.curve ⟨0, bot_lt_top⟩).re (S.curve ⟨0, bot_lt_top⟩).re + 1
  have hkx : (R.curve ⟨0, bot_lt_top⟩).re < x := by
    exact lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hlx : (S.curve ⟨0, bot_lt_top⟩).re < x := by
    exact lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  let z₀ : A := ⟨halfPlaneDisk x, Metric.mem_closedBall.mpr
    (by simpa only [dist_zero_right] using (cayleyBoundary_norm x).le), S.boundary_right hl hlx⟩
  intro z hz
  let w : A := ⟨z, hz⟩
  have he := ((R.isLocallyConstant_side hk).comp_continuous hc).apply_eq_of_preconnectedSpace w z₀
  have he' : (if z ∈ closure (jordanInterior Hk) then false else true) = true := by
    simpa only [Function.comp_apply, HalfPlaneRay.side, f, w, z₀,
      if_neg (R.boundary_right hk hkx)] using he
  refine ⟨hz.1, ?_⟩
  intro hi
  rw [if_pos hi] at he'
  cases he'
 theorem rayRightIndices_downward (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (z : ℂ) (hz : 0 ≤ z.im)
    {k l : ℤ} (hkl : k ≤ l) (hl : l ∈ rayRightIndices hsch γ hγ z) :
    k ∈ rayRightIndices hsch γ hγ z := by
  rcases hkl.eq_or_lt with rfl | hlt
  · exact hl
  · exact (translated_rightSide_antitone hsep γ hγ hlt
      (rayJordan hsch γ hγ k) (rayJordan hsch γ hγ l)
      (rayJordan_spec hsch γ hγ k) (rayJordan_spec hsch γ hγ l)
      ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using halfPlaneDisk_norm_le hz), hl⟩).2
 theorem mem_rayRightIndices_iff_le (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (z : ℂ) (hz : 0 ≤ z.im) (k : ℤ) :
    k ∈ rayRightIndices hsch γ hγ z ↔ k ≤ geometricRayIndex hsch γ hγ z := by
  have hg := geometricRayIndex_isGreatest hsch γ hγ z hz
  exact ⟨fun hk => hg.2 hk, fun hk => rayRightIndices_downward hsch hsep γ hγ z hz hk hg.1⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RayProjection ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def diskRayProjection (z : ℂ) : ℂ :=
  (Real.exp (-z.im) : ℂ) * standardCirclePoint (z.re : UnitAddCircle)
theorem continuous_diskRayProjection : Continuous diskRayProjection := by
  apply Continuous.mul
  · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp Complex.continuous_im.neg)
  · exact continuous_subtype_val.comp
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp Complex.continuous_re))
theorem diskRayProjection_norm (z : ℂ) : ‖diskRayProjection z‖ = Real.exp (-z.im) := by
  rw [diskRayProjection, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hn : ‖standardCirclePoint (z.re : UnitAddCircle)‖ = 1 := Circle.norm_coe _
  rw [hn, mul_one]
theorem diskRayProjection_argument (z : ℂ) :
    normalizedArgument (diskRayProjection z) = (z.re : UnitAddCircle) := by
  rw [diskRayProjection, normalizedArgument,
    Complex.arg_real_mul _ (Real.exp_pos _)]
  exact normalizedArgument_standardCirclePoint _
theorem diskRayProjection_translated (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) (t : DiskRayTime) :
    diskRayProjection ((translatedHalfPlaneRay γ hγ k).curve t) = γ t.val := by
  apply Complex.ext_norm_arg
  · rw [diskRayProjection_norm]
    change Real.exp (-((diskRayComplex γ hγ.1 hγ.2.2.1 t + (k : ℂ)).im)) = _
    rw [Complex.add_im, Complex.intCast_im, add_zero, diskRayComplex_im,
      diskRayDepth, neg_neg, Real.exp_log (norm_pos_iff.mpr (diskRay_nonzero γ hγ.1 hγ.2.2.1 t))]
  · apply Complex.arg_coe_angle_eq_iff.mp
    apply (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective
    change normalizedArgument (diskRayProjection ((translatedHalfPlaneRay γ hγ k).curve t)) = _
    rw [diskRayProjection_argument]
    have hr : ((translatedHalfPlaneRay γ hγ k).curve t).re =
        diskRayAngle γ hγ.1 hγ.2.2.1 t + (k : ℝ) := by
      simp only [translatedHalfPlaneRay, ContinuousMap.coe_mk, Complex.add_re,
        Complex.intCast_re, diskRayComplex, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hr]
    have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
      (addCircle_eq_iff_exists_int 1 (k : ℝ) 0).mpr ⟨k, by simp⟩
    rw [AddCircle.coe_add, hk, add_zero]
    exact diskRayAngle_projects γ hγ.1 hγ.2.2.1 t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathImageCount ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def pathImageCount (H : Set X) (γ : C(PathTime, X)) : ℝ≥0∞ :=
  ∑' x : X, if x ∈ range γ ∩ H then (1 : ℝ≥0∞) else 0
public def imageHitAtLeast (H : Set X) (n : ℕ) : Set C(PathTime, X) :=
  {γ | ∃ t : Fin n → PathTime, Injective (γ ∘ t) ∧ ∀ i, γ (t i) ∈ H}
public def separatedImageHits (H : Set X) (n : ℕ) (r : ℝ) : Set C(PathTime, X) :=
  {γ | ∃ t : Fin n → PathTime,
    (∀ i j, i ≠ j → r ≤ dist (γ (t i)) (γ (t j))) ∧ ∀ i, γ (t i) ∈ H}
theorem isClosed_separatedImageHits {H : Set X} (hH : IsClosed H) (n : ℕ) (r : ℝ) :
    IsClosed (separatedImageHits H n r) := by
  let E : Set (C(PathTime, X) × (Fin n → PathTime)) :=
    {p | (∀ i j, i ≠ j → r ≤ dist (p.1 (p.2 i)) (p.1 (p.2 j))) ∧
      ∀ i, p.1 (p.2 i) ∈ H}
  have he (i : Fin n) : Continuous (fun p : C(PathTime, X) × (Fin n → PathTime) =>
      p.1 (p.2 i)) := continuous_eval.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hE : IsClosed E := by
    have hsep : IsClosed {p : C(PathTime, X) × (Fin n → PathTime) |
        ∀ i j, i ≠ j → r ≤ dist (p.1 (p.2 i)) (p.1 (p.2 j))} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((he i).dist (he j))
    have hmem : IsClosed {p : C(PathTime, X) × (Fin n → PathTime) |
        ∀ i, p.1 (p.2 i) ∈ H} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => hH.preimage (he i)
    exact hsep.inter hmem
  have hp : Prod.fst '' E = separatedImageHits H n r := by
    ext γ
    constructor
    · rintro ⟨⟨_, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(γ, t), ht, rfl⟩
  rw [← hp]
  exact isClosedMap_fst_of_compactSpace E hE
theorem imageHitAtLeast_eq_iUnion (H : Set X) (n : ℕ) :
    imageHitAtLeast H n = ⋃ m : ℕ, separatedImageHits H n (1 / ((m : ℝ) + 1)) := by
  ext γ
  constructor
  · rintro ⟨t, ht, hH⟩
    obtain ⟨m, hm⟩ := exists_reciprocal_separation (γ ∘ t) ht
    exact mem_iUnion.mpr ⟨m, t, hm, hH⟩
  · intro h
    obtain ⟨m, t, ht, hH⟩ := mem_iUnion.mp h
    refine ⟨t, ?_, hH⟩
    intro i j he
    by_contra hij
    have hd := ht i j hij
    change γ (t i) = γ (t j) at he
    rw [he, dist_self] at hd
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
theorem pathImageCount_eq_iSup (H : Set X) (γ : C(PathTime, X)) :
    pathImageCount H γ = ⨆ n : ℕ,
      if γ ∈ imageHitAtLeast H n then (n : ℝ≥0∞) else 0 := by
  apply le_antisymm
  · rw [pathImageCount, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    let E := F.filter (fun x => x ∈ range γ ∩ H)
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    have hE (i : Fin (Fintype.card E)) : (e i).val ∈ range γ ∩ H :=
      (Finset.mem_filter.mp (e i).property).2
    choose t ht using fun i => (hE i).1
    have he : γ ∈ imageHitAtLeast H (Fintype.card E) := by
      refine ⟨t, ?_, fun i => (ht i).symm ▸ (hE i).2⟩
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact (ht i).symm.trans (hij.trans (ht j))
    have hn : (Fintype.card E : ℝ≥0∞) ≤ ⨆ n : ℕ,
        if γ ∈ imageHitAtLeast H n then (n : ℝ≥0∞) else 0 := by
      exact (if_pos he).symm.le.trans (le_iSup
        (fun n : ℕ => if γ ∈ imageHitAtLeast H n then (n : ℝ≥0∞) else 0) _)
    simpa only [Finset.sum_boole, Fintype.card_coe] using hn
  · apply iSup_le
    intro n
    split
    · rename_i hn
      obtain ⟨t, ht, hH⟩ := hn
      have hm (i : Fin n) : γ (t i) ∈ range γ ∩ H := ⟨mem_range_self _, hH i⟩
      calc
        (n : ℝ≥0∞) = ∑' i : Fin n,
            if γ (t i) ∈ range γ ∩ H then (1 : ℝ≥0∞) else 0 := by
          simp only [hm, ite_true, tsum_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ pathImageCount H γ := ENNReal.tsum_comp_le_tsum_of_injective ht
          (fun x => if x ∈ range γ ∩ H then (1 : ℝ≥0∞) else 0)
    · exact bot_le
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_pathImageCount {H : Set X} (hH : IsClosed H) :
    Measurable (pathImageCount H) := by
  change Measurable (fun γ => pathImageCount H γ)
  simp_rw [pathImageCount_eq_iSup]
  apply Measurable.iSup
  intro n
  apply measurable_const.piecewise _ measurable_const
  rw [imageHitAtLeast_eq_iUnion]
  exact MeasurableSet.iUnion fun m =>
    (isClosed_separatedImageHits hH n (1 / ((m : ℝ) + 1))).measurableSet
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RayIndexCrossings ===
section
open Set Function Classical
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem HalfPlaneRay.cayley_mem_crosscut_iff (R : HalfPlaneRay) {z : ℂ} (hz : 0 ≤ z.im) :
    halfPlaneDisk z ∈ range R.crosscut ↔ z ∈ range R.curve := by
  constructor
  · rintro ⟨t, ht⟩
    have hlt : t < ⊤ := by
      by_contra hn
      have he : t = ⊤ := top_le_iff.mp (not_lt.mp hn)
      subst t
      change R.compactify ⊤ = halfPlaneDisk z at ht
      rw [R.compactify_top] at ht
      exact halfPlaneDisk_ne_one hz ht.symm
    refine ⟨⟨t, hlt⟩, ?_⟩
    change R.compactify t = halfPlaneDisk z at ht
    rw [HalfPlaneRay.compactify, dif_pos hlt] at ht
    exact halfPlaneDisk_injOn (R.nonneg _) hz ht
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, by change R.compactify t.val = _; rw [HalfPlaneRay.compactify, dif_pos t.property]⟩
theorem translated_ray_hit_between_indices (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (δ : C(PathTime, ℂ)) (hδ : ∀ t, 0 ≤ (δ t).im)
    (k : ℤ) (h0 : geometricRayIndex hsch γ hγ (δ 0) < k)
    (h1 : k ≤ geometricRayIndex hsch γ hγ (δ 1)) :
    ∃ s : PathTime, ∃ t : DiskRayTime, δ s = (translatedHalfPlaneRay γ hγ k).curve t := by
  let R := translatedHalfPlaneRay γ hγ k
  let H := rayJordan hsch γ hγ k
  have ha : halfPlaneDisk (δ 0) ∈ closure (jordanInterior H) := by
    by_contra hn
    have hm : k ∈ rayRightIndices hsch γ hγ (δ 0) := hn
    exact (not_le_of_gt h0) ((mem_rayRightIndices_iff_le hsch hsep γ hγ (δ 0) (hδ 0) k).mp hm)
  have hb : halfPlaneDisk (δ 1) ∉ closure (jordanInterior H) :=
    (mem_rayRightIndices_iff_le hsch hsep γ hγ (δ 1) (hδ 1) k).mpr h1
  by_contra hn
  have hmiss : ∀ s, halfPlaneDisk (δ s) ∉ range R.crosscut := by
    intro s hs
    obtain ⟨t, ht⟩ := (R.cayley_mem_crosscut_iff (hδ s)).mp hs
    exact hn ⟨s, t, ht.symm⟩
  let f : PathTime → R.CutDomain := fun s => ⟨halfPlaneDisk (δ s),
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using halfPlaneDisk_norm_le (hδ s)), hmiss s⟩
  have hc : Continuous f := (continuousOn_halfPlaneDisk.comp_continuous δ.continuous hδ).subtype_mk _
  have he := ((R.isLocallyConstant_side (rayJordan_spec hsch γ hγ k)).comp_continuous hc).apply_eq_of_preconnectedSpace
    (0 : PathTime) 1
  change (if halfPlaneDisk (δ 0) ∈ closure (jordanInterior H) then false else true) =
    (if halfPlaneDisk (δ 1) ∈ closure (jordanInterior H) then false else true) at he
  rw [if_pos ha, if_neg hb] at he
  cases he
theorem geometric_index_interval_count (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (δ : C(PathTime, ℂ)) (hδ : ∀ t, 0 ≤ (δ t).im)
    (hinj : Injective (diskRayProjection ∘ δ)) :
    ((Finset.Ioc (geometricRayIndex hsch γ hγ (δ 0))
      (geometricRayIndex hsch γ hγ (δ 1))).card : ℝ≥0∞) ≤
      pathImageCount (diskRayProjection '' range δ) γ := by
  let F := Finset.Ioc (geometricRayIndex hsch γ hγ (δ 0)) (geometricRayIndex hsch γ hγ (δ 1))
  have hex : ∀ k : F, ∃ s : PathTime, ∃ t : DiskRayTime,
      δ s = (translatedHalfPlaneRay γ hγ k.val).curve t := by
    intro k
    have hk := Finset.mem_Ioc.mp k.property
    exact translated_ray_hit_between_indices hsch hsep γ hγ δ hδ k.val hk.1 hk.2
  choose s t ht using hex
  let x : F → ℂ := fun k => diskRayProjection (δ (s k))
  have hx (k : F) : x k ∈ range γ ∩ diskRayProjection '' range δ := by
    refine ⟨⟨(t k).val, ?_⟩, δ (s k), mem_range_self _, rfl⟩
    dsimp [x]
    rw [ht k, diskRayProjection_translated]
  have hxi : Injective x := by
    intro k l hkl
    have hs : s k = s l := hinj hkl
    have hh : (translatedHalfPlaneRay γ hγ k.val).curve (t k) =
        (translatedHalfPlaneRay γ hγ l.val).curve (t l) := (ht k).symm.trans (hs ▸ ht l)
    exact Subtype.ext ((translatedHalfPlaneRay_meet_iff γ hγ k.val l.val (t k) (t l)).mp hh).1
  calc
    (F.card : ℝ≥0∞) = ∑' k : F, if x k ∈ range γ ∩ diskRayProjection '' range δ then (1 : ℝ≥0∞) else 0 := by
      simp only [hx, ite_true, tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_one]
    _ ≤ pathImageCount (diskRayProjection '' range δ) γ :=
      ENNReal.tsum_comp_le_tsum_of_injective hxi
        (fun z => if z ∈ range γ ∩ diskRayProjection '' range δ then (1 : ℝ≥0∞) else 0)
theorem geometric_index_difference_le_intersections (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (δ : C(PathTime, ℂ)) (hδ : ∀ t, 0 ≤ (δ t).im)
    (hinj : Injective (diskRayProjection ∘ δ)) :
    ENNReal.ofReal |(geometricRayIndex hsch γ hγ (δ 1) : ℝ) -
      (geometricRayIndex hsch γ hγ (δ 0) : ℝ)| ≤
      pathImageCount (diskRayProjection '' range δ) γ := by
  have hforward (ε : C(PathTime, ℂ)) (hε : ∀ t, 0 ≤ (ε t).im)
      (hi : Injective (diskRayProjection ∘ ε))
      (hle : geometricRayIndex hsch γ hγ (ε 0) ≤ geometricRayIndex hsch γ hγ (ε 1)) :
      ENNReal.ofReal ((geometricRayIndex hsch γ hγ (ε 1) : ℝ) -
        (geometricRayIndex hsch γ hγ (ε 0) : ℝ)) ≤
        pathImageCount (diskRayProjection '' range ε) γ := by
    have hcard := Int.card_Ioc_of_le _ _ hle
    have hr : ((Finset.Ioc (geometricRayIndex hsch γ hγ (ε 0))
        (geometricRayIndex hsch γ hγ (ε 1))).card : ℝ) =
        (geometricRayIndex hsch γ hγ (ε 1) : ℝ) -
        (geometricRayIndex hsch γ hγ (ε 0) : ℝ) := by exact_mod_cast hcard
    rw [← hr, ENNReal.ofReal_natCast]
    exact geometric_index_interval_count hsch hsep γ hγ ε hε hi
  by_cases hle : geometricRayIndex hsch γ hγ (δ 0) ≤ geometricRayIndex hsch γ hγ (δ 1)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    exact hforward δ hδ hinj hle
  · let ε : C(PathTime, ℂ) := ⟨δ ∘ unitInterval.symm, δ.continuous.comp unitInterval.continuous_symm⟩
    have hε0 : ε 0 = δ 1 := congrArg δ unitInterval.symm_zero
    have hε1 : ε 1 = δ 0 := congrArg δ unitInterval.symm_one
    have hrange : range ε = range δ := unitInterval.symmHomeomorph.surjective.range_comp δ
    have hi : Injective (diskRayProjection ∘ ε) := hinj.comp unitInterval.symmHomeomorph.injective
    have hh := hforward ε (fun t => hδ _) hi (by rw [hε0, hε1]; exact le_of_not_ge hle)
    rw [hε0, hε1, hrange] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hle))), neg_sub]
    exact hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RayFamilyMeasurable ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
variable (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
theorem continuous_initialArcAngles_family (c : PathTime) (hc : c < ⊤) :
    Continuous (fun γ : K => initialArcAngles puncturedArgument γ.val
      (hKS γ.property).1 (hKS γ.property).2.2.1 c hc) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply puncturedArgument.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_snd.mul continuous_const))
theorem measurable_diskRayAngle_family (t : DiskRayTime) :
    Measurable (fun γ : K => diskRayAngle γ.val (hKS γ.property).1
      (hKS γ.property).2.2.1 t) := by
  have hs : Measurable (fun γ : K => circleRepresentative (normalizedArgument (γ.val 0))) :=
    measurable_circleRepresentative.comp (measurable_normalizedArgument.comp
      ((continuous_eval_const 0).comp continuous_subtype_val).measurable)
  have hi := continuous_circlePathIncrement.comp (continuous_initialArcAngles_family K hKS t.val t.property)
  convert hs.add hi.measurable using 1
  funext γ
  exact diskRayAngle_eq_increment _ _ _ t
theorem measurable_translatedRay_family (k : ℤ) (t : DiskRayTime) :
    Measurable (fun γ : K => (translatedHalfPlaneRay γ.val (hKS γ.property) k).curve t) := by
  have ha := measurable_diskRayAngle_family K hKS t
  have hd : Measurable (fun γ : K => diskRayDepth γ.val t) :=
    (((continuous_eval_const t.val).comp continuous_subtype_val).measurable.norm.log).neg
  exact ((Complex.continuous_ofReal.measurable.comp ha).add
    ((Complex.continuous_ofReal.measurable.comp hd).mul_const Complex.I)).add_const (k : ℂ)
theorem measurable_translatedCrosscut_family (k : ℤ) :
    Measurable (fun γ : K => (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut.toContinuousMap) := by
  let Φ : K → C(PathTime, ℂ) :=
    fun γ => (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut.toContinuousMap
  suffices heval : ∀ t : PathTime, Measurable (fun γ : K => Φ γ t) by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense PathTime
    have hball : ∀ (g : C(PathTime, ℂ)) (r : ℝ), 0 ≤ r →
        MeasurableSet (Φ ⁻¹' Metric.closedBall g r) := fun g r hr => by
      have heq : Φ ⁻¹' Metric.closedBall g r =
          ⋂ t ∈ D, {γ : K | dist (Φ γ t) (g t) ≤ r} := by
        ext γ
        simp only [mem_preimage, Metric.mem_closedBall, mem_iInter, mem_ofPred_eq]
        constructor
        · intro h t _
          exact (ContinuousMap.dist_apply_le_dist t).trans h
        · intro h
          rw [ContinuousMap.dist_le hr]
          intro t
          have hcl : IsClosed {s : PathTime | dist (Φ γ s) (g s) ≤ r} :=
            isClosed_le ((Φ γ).continuous.dist g.continuous) continuous_const
          exact closure_minimal (fun s hs => h s hs) hcl (hDd t)
      rw [heq]
      exact MeasurableSet.biInter hDc fun t _ =>
        measurableSet_le ((heval t).dist measurable_const) measurable_const
    change @Measurable _ _ _ (MeasurableSpace.generateFrom {s | IsOpen s}) Φ
    refine measurable_generateFrom fun U hU => ?_
    change IsOpen U at hU
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense C(PathTime, ℂ)
    have hEq : U = ⋃ p : {p : C(PathTime, ℂ) × ℚ // p.1 ∈ S ∧ 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ U},
        Metric.closedBall p.val.1 p.val.2 := by
      ext f; constructor
      · intro hf
        obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU f hf
        obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
        obtain ⟨g, hgS, hfg⟩ := Metric.mem_closure_iff.mp (hSd f) q (by exact_mod_cast hq0)
        refine mem_iUnion.mpr ⟨⟨(g, q), hgS, by exact_mod_cast hq0, fun y hy => hballU ?_⟩, ?_⟩
        · have hd : dist y f < ε := calc
            dist y f ≤ dist y g + dist g f := dist_triangle y g f
            _ ≤ (q : ℝ) + (q : ℝ) := add_le_add hy (by rw [dist_comm]; exact hfg.le)
            _ < ε / 2 + ε / 2 := add_lt_add hqε hqε
            _ = ε := add_halves ε
          exact hd
        · exact hfg.le
      · rintro ⟨_, ⟨p, rfl⟩, hy⟩
        exact p.property.2.2 hy
    have : Countable S := hSc.to_subtype
    have : Countable {p : C(PathTime, ℂ) × ℚ // p.1 ∈ S ∧ 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ U} :=
      Function.Injective.countable (f := fun p => ((⟨p.val.1, p.property.1⟩ : S), p.val.2))
        (fun a b h => Subtype.ext (Prod.ext (congrArg (fun x : S × ℚ => x.1.1) h) (congrArg (fun x : S × ℚ => x.2) h)))
    rw [hEq, preimage_iUnion]
    exact MeasurableSet.iUnion fun p => hball p.val.1 p.val.2 (by exact_mod_cast p.property.2.1.le)
  intro t
  by_cases ht : t < ⊤
  · have hc : Measurable halfPlaneDisk := by
      unfold halfPlaneDisk
      fun_prop
    have hm := hc.comp (measurable_translatedRay_family K hKS k ⟨t, ht⟩)
    convert hm using 1
    funext γ
    change (translatedHalfPlaneRay γ.val (hKS γ.property) k).compactify t = halfPlaneDisk _
    rw [HalfPlaneRay.compactify, dif_pos ht]
  · have he : t = ⊤ := top_le_iff.mp (not_lt.mp ht)
    subst t
    have heq : (fun γ : K => (translatedHalfPlaneRay γ.val (hKS γ.property) k).crosscut.toContinuousMap ⊤) =
        fun _ => (1 : ℂ) := by
      funext γ
      exact HalfPlaneRay.compactify_top _
    rw [heq]
    exact measurable_const
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CutPathComponents ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.HalfPlaneRay
 theorem cutDomain_locallyPathConnected (R : HalfPlaneRay) : LocallyPathConnectedSpace R.CutDomain := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, hr, hrmiss⟩ := Metric.isOpen_iff.mp
    (isCompact_range R.crosscut.continuous).isClosed.isOpen_compl x.val x.property.2
  let d := min ε r
  have hd : 0 < d := lt_min hε hr
  refine ⟨Metric.ball x d, Metric.ball_mem_nhds _ hd, ?_, ?_⟩
  · apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
    have he : Subtype.val '' Metric.ball x d =
        Metric.ball x.val d ∩ Metric.closedBall (0 : ℂ) 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, w.property.1⟩
      · intro hz
        have hzr : z ∈ Metric.ball x.val r :=
          (Metric.ball_subset_ball (min_le_right ε r)) hz.1
        have hm : z ∉ range R.crosscut := hrmiss hzr
        exact ⟨⟨z, hz.2, hm⟩, hz.1, rfl⟩
    rw [he]
    exact ((convex_ball x.val d).inter (convex_closedBall (0 : ℂ) 1)).isPathConnected
      ⟨x.val, Metric.mem_ball_self hd, x.property.1⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hεU
 theorem side_fiber_preconnected (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) (b : Bool) :
    IsPreconnected {z : R.CutDomain | R.side H z = b} := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  cases b with
  | false =>
    have he : Subtype.val '' {z : R.CutDomain | R.side H z = false} =
        closure (jordanInterior H) \ range R.crosscut := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, w.property.2⟩
        by_contra hn
        change (if w.val ∈ closure (jordanInterior H) then false else true) = false at hw
        rw [if_neg hn] at hw
        cases hw
      · intro hz
        refine ⟨⟨z, (R.filling_subset hH).1 hz.1, hz.2⟩, ?_, rfl⟩
        exact if_pos hz.1
    rw [he]
    exact (R.leftSide_connected H hH).isPreconnected
  | true =>
    have he : Subtype.val '' {z : R.CutDomain | R.side H z = true} =
        Metric.closedBall 0 1 \ closure (jordanInterior H) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.property.1, ?_⟩
        intro hi
        change (if w.val ∈ closure (jordanInterior H) then false else true) = true at hw
        rw [if_pos hi] at hw
        cases hw
      · intro hz
        have hm : z ∉ range R.crosscut := fun hp => hz.2
          (frontier_subset_closure (hH ▸ Or.inl hp))
        refine ⟨⟨z, hz.1, hm⟩, ?_, rfl⟩
        exact if_neg hz.2
    rw [he]
    exact (R.rightSide_connected hsep H hH).isPreconnected
 theorem side_eq_iff_joined (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) (x y : R.CutDomain) :
    R.side H x = R.side H y ↔ Joined x y := by
  let : LocallyPathConnectedSpace R.CutDomain := R.cutDomain_locallyPathConnected
  constructor
  · intro he
    have hc : IsConnected {z : R.CutDomain | R.side H z = R.side H x} :=
      ⟨⟨x, rfl⟩, R.side_fiber_preconnected hsep hH _⟩
    have hp := ((R.isLocallyConstant_side hH).isOpen_fiber _).isConnected_iff_isPathConnected.mp hc
    exact (hp.joinedIn x rfl y he.symm).joined
  · intro h
    have hc := h.somePath.continuous
    have he := ((R.isLocallyConstant_side hH).comp_continuous hc).apply_eq_of_preconnectedSpace
      (0 : PathTime) 1
    simpa only [Function.comp_apply, Path.source, Path.target] using he
end CircleDomainRigidity.HalfPlaneRay
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CrosscutPathSides ===
section
open Set Function Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def DiskAvoidingPath (p : C(PathTime, ℂ)) (z w : ℂ) : Prop :=
  ∃ δ : C(PathTime, ℂ), δ 0 = z ∧ δ 1 = w ∧
    ∀ t, δ t ∈ Metric.closedBall 0 1 \ range p
namespace HalfPlaneRay
theorem side_eq_iff_avoidingPath (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) (x y : R.CutDomain) :
    R.side H x = R.side H y ↔ DiskAvoidingPath R.crosscut.toContinuousMap x.val y.val := by
  constructor
  · intro h
    have hj := (R.side_eq_iff_joined hsep hH x y).mp h
    let p := hj.somePath
    refine ⟨⟨fun t => (p t).val, continuous_subtype_val.comp p.continuous⟩, ?_, ?_, ?_⟩
    · exact congrArg Subtype.val p.source
    · exact congrArg Subtype.val p.target
    · exact fun t => (p t).property
  · rintro ⟨δ, h0, h1, hδ⟩
    let f : PathTime → R.CutDomain := fun t => ⟨δ t, hδ t⟩
    have hf : Continuous f := δ.continuous.subtype_mk _
    have he := ((R.isLocallyConstant_side hH).comp_continuous hf).apply_eq_of_preconnectedSpace
      (0 : PathTime) 1
    change (if δ 0 ∈ closure (jordanInterior H) then false else true) =
      (if δ 1 ∈ closure (jordanInterior H) then false else true) at he
    rw [h0, h1] at he
    exact he
theorem right_iff_avoidingPath (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    z ∉ closure (jordanInterior H) ↔ DiskAvoidingPath R.crosscut.toContinuousMap z
      (halfPlaneDisk (((R.curve ⟨0, bot_lt_top⟩).re + 1 : ℝ) : ℂ)) := by
  let a := (R.curve ⟨0, bot_lt_top⟩).re + 1
  have ha : (R.curve ⟨0, bot_lt_top⟩).re < a := lt_add_one _
  have hmiss : halfPlaneDisk a ∉ range R.crosscut := by
    rw [R.boundary_hit_iff]
    exact ne_of_gt ha
  let y : R.CutDomain := ⟨halfPlaneDisk a,
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (cayleyBoundary_norm a).le), hmiss⟩
  have hy : R.side H y = true := by
    exact if_neg (R.boundary_right hH ha)
  constructor
  · intro hn
    have hm : z ∉ range R.crosscut := fun hp => hn (frontier_subset_closure (hH ▸ Or.inl hp))
    apply (R.side_eq_iff_avoidingPath hsep hH ⟨z, hz, hm⟩ y).mp
    exact (if_neg hn).trans hy.symm
  · rintro ⟨δ, h0, h1, hδ⟩
    have hm : z ∉ range R.crosscut := h0 ▸ (hδ 0).2
    have he := (R.side_eq_iff_avoidingPath hsep hH ⟨z, hz, hm⟩ y).mpr ⟨δ, h0, h1, hδ⟩
    rw [hy] at he
    intro hi
    change (if z ∈ closure (jordanInterior H) then false else true) = true at he
    rw [if_pos hi] at he
    cases he
theorem left_iff_hit_or_avoidingPath (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    z ∈ closure (jordanInterior H) ↔ z ∈ range R.crosscut ∨
      DiskAvoidingPath R.crosscut.toContinuousMap z
        (halfPlaneDisk (((R.curve ⟨0, bot_lt_top⟩).re - 1 : ℝ) : ℂ)) := by
  let a := (R.curve ⟨0, bot_lt_top⟩).re - 1
  have ha : a < (R.curve ⟨0, bot_lt_top⟩).re := sub_one_lt _
  have hmiss : halfPlaneDisk a ∉ range R.crosscut := by
    rw [R.boundary_hit_iff]
    exact ne_of_lt ha
  let y : R.CutDomain := ⟨halfPlaneDisk a,
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (cayleyBoundary_norm a).le), hmiss⟩
  have hy : R.side H y = false := by
    have hb := R.side_boundary hH a hmiss
    exact hb.trans (if_pos ha.le)
  constructor
  · intro hi
    by_cases hm : z ∈ range R.crosscut
    · exact Or.inl hm
    · right
      apply (R.side_eq_iff_avoidingPath hsep hH ⟨z, hz, hm⟩ y).mp
      exact (if_pos hi).trans hy.symm
  · rintro (hm | hp)
    · exact frontier_subset_closure (hH ▸ Or.inl hm)
    · obtain ⟨δ, h0, h1, hδ⟩ := hp
      have hm : z ∉ range R.crosscut := h0 ▸ (hδ 0).2
      have he := (R.side_eq_iff_avoidingPath hsep hH ⟨z, hz, hm⟩ y).mpr ⟨δ, h0, h1, hδ⟩
      rw [hy] at he
      by_contra hi
      change (if z ∈ closure (jordanInterior H) then false else true) = false at he
      rw [if_neg hi] at he
      cases he
end HalfPlaneRay
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurableRaySides ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem isClosed_pathPairMeet :
    IsClosed {p : C(PathTime, ℂ) × C(PathTime, ℂ) | ¬ Disjoint (range p.1) (range p.2)} := by
  let E : Set ((C(PathTime, ℂ) × C(PathTime, ℂ)) × (PathTime × PathTime)) :=
    {p | p.1.1 p.2.1 = p.1.2 p.2.2}
  have hE : IsClosed E := isClosed_eq
    (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst))
    (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  have he : Prod.fst '' E = {p : C(PathTime, ℂ) × C(PathTime, ℂ) |
      ¬ Disjoint (range p.1) (range p.2)} := by
    ext p
    constructor
    · rintro ⟨⟨_, s, t⟩, h, rfl⟩ hd
      exact Set.disjoint_left.mp hd (mem_range_self s) (h ▸ mem_range_self t)
    · intro h
      obtain ⟨z, hz, hw⟩ := Set.not_disjoint_iff.mp h
      obtain ⟨s, hs⟩ := hz
      obtain ⟨t, ht⟩ := hw
      exact ⟨(p, s, t), hs.trans ht.symm, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace E hE
 theorem analyticSet_diskAvoidingPath {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (p : X → C(PathTime, ℂ)) (hp : Measurable p)
    (z w : X → ℂ) (hz : Measurable z) (hw : Measurable w) :
    AnalyticSet {x | DiskAvoidingPath (p x) (z x) (w x)} := by
  let E : Set (X × C(PathTime, ℂ)) := {q |
    q.2 0 = z q.1 ∧ q.2 1 = w q.1 ∧
      (∀ t, q.2 t ∈ Metric.closedBall 0 1) ∧ Disjoint (range (p q.1)) (range q.2)}
  have hball : IsClosed {δ : C(PathTime, ℂ) | ∀ t, δ t ∈ Metric.closedBall 0 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => Metric.isClosed_closedBall.preimage (continuous_eval_const t)
  have hE : MeasurableSet E := by
    have hmiss : MeasurableSet {q : X × C(PathTime, ℂ) |
        Disjoint (range (p q.1)) (range q.2)} := by
      convert (isClosed_pathPairMeet.measurableSet.compl.preimage
        ((hp.comp measurable_fst).prodMk measurable_snd)) using 1
      ext q
      change Disjoint (range (p q.1)) (range q.2) ↔ ¬¬ Disjoint (range (p q.1)) (range q.2)
      exact not_not.symm
    exact (measurableSet_eq_fun ((continuous_eval_const 0).measurable.comp measurable_snd)
      (hz.comp measurable_fst)).inter
      ((measurableSet_eq_fun ((continuous_eval_const 1).measurable.comp measurable_snd)
        (hw.comp measurable_fst)).inter
        ((hball.measurableSet.preimage measurable_snd).inter hmiss))
  have he : Prod.fst '' E = {x | DiskAvoidingPath (p x) (z x) (w x)} := by
    ext x
    constructor
    · rintro ⟨⟨x, δ⟩, h, rfl⟩
      refine ⟨δ, h.1, h.2.1, fun t => ⟨h.2.2.1 t, ?_⟩⟩
      intro ht
      exact Set.disjoint_left.mp h.2.2.2 ht (mem_range_self t)
    · rintro ⟨δ, h0, h1, hδ⟩
      refine ⟨(x, δ), ⟨h0, h1, fun t => (hδ t).1, ?_⟩, rfl⟩
      apply Set.disjoint_left.mpr
      rintro u hu ⟨t, rfl⟩
      exact (hδ t).2 hu
  rw [← he]
  exact hE.analyticSet.image_of_continuous continuous_fst
 theorem measurableSet_rayRightFamily {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hsep : UnitDiskCrosscutSeparation)
    (R : X → HalfPlaneRay) (H : X → ℂ ≃ₜ ℂ) (hH : ∀ x, (R x).IsJordan (H x))
    (hp : Measurable (fun x => (R x).crosscut.toContinuousMap))
    (ha : Measurable (fun x => ((R x).curve ⟨0, bot_lt_top⟩).re))
    (z : X → ℂ) (hz : Measurable z) (hzd : ∀ x, z x ∈ Metric.closedBall 0 1) :
    MeasurableSet {x | z x ∉ closure (jordanInterior (H x))} := by
  have hM : Measurable halfPlaneDisk := by unfold halfPlaneDisk; fun_prop
  have hplus : Measurable (fun x => halfPlaneDisk
      ((((R x).curve ⟨0, bot_lt_top⟩).re + 1 : ℝ) : ℂ)) :=
    hM.comp (Complex.continuous_ofReal.measurable.comp (ha.add_const 1))
  have hminus : Measurable (fun x => halfPlaneDisk
      ((((R x).curve ⟨0, bot_lt_top⟩).re - 1 : ℝ) : ℂ)) :=
    hM.comp (Complex.continuous_ofReal.measurable.comp (ha.sub_const 1))
  have hright : AnalyticSet {x | z x ∉ closure (jordanInterior (H x))} := by
    have he : {x | z x ∉ closure (jordanInterior (H x))} =
        {x | DiskAvoidingPath (R x).crosscut.toContinuousMap (z x)
          (halfPlaneDisk ((((R x).curve ⟨0, bot_lt_top⟩).re + 1 : ℝ) : ℂ))} := by
      ext x
      exact (R x).right_iff_avoidingPath hsep (hH x) (hzd x)
    rw [he]
    exact analyticSet_diskAvoidingPath _ hp z _ hz hplus
  apply hright.measurableSet_of_compl
  have hhit : MeasurableSet {x | z x ∈ range (R x).crosscut} :=
    isClosed_pathHitSet.measurableSet.preimage (hp.prodMk hz)
  have hleft := analyticSet_diskAvoidingPath _ hp z _ hz hminus
  have he : {x | z x ∉ closure (jordanInterior (H x))}ᶜ =
      {x | z x ∈ range (R x).crosscut} ∪
      {x | DiskAvoidingPath (R x).crosscut.toContinuousMap (z x)
        (halfPlaneDisk ((((R x).curve ⟨0, bot_lt_top⟩).re - 1 : ℝ) : ℂ))} := by
    ext x
    simpa only [mem_compl_iff, mem_ofPred_eq, not_not, mem_union] using
      (R x).left_iff_hit_or_avoidingPath hsep (hH x) (hzd x)
  rw [he]
  have hu := AnalyticSet.iUnion (s := fun b : Bool => if b then
      {x | DiskAvoidingPath (R x).crosscut.toContinuousMap (z x)
        (halfPlaneDisk ((((R x).curve ⟨0, bot_lt_top⟩).re - 1 : ℝ) : ℂ))}
      else {x | z x ∈ range (R x).crosscut})
    (fun b => by cases b; exact hhit.analyticSet; exact hleft)
  convert hu using 1
  ext x
  constructor
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨false, h⟩
    · exact mem_iUnion.mpr ⟨true, h⟩
  · intro h
    obtain ⟨b, hb⟩ := mem_iUnion.mp h
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GeometricIndexLocal ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public abbrev RayIndexDomain (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) :=
  {z : ℂ // 0 ≤ z.im ∧ ∀ k : ℤ, halfPlaneDisk z ∉ range (translatedHalfPlaneRay γ hγ k).crosscut}
public def rayIndexSide (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) (z : RayIndexDomain γ hγ) : Bool :=
  (translatedHalfPlaneRay γ hγ k).side (rayJordan hsch γ hγ k)
    ⟨halfPlaneDisk z.val, Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using halfPlaneDisk_norm_le z.property.1), z.property.2 k⟩
theorem isLocallyConstant_rayIndexSide (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) :
    IsLocallyConstant (rayIndexSide hsch γ hγ k) := by
  have hc : Continuous (fun z : RayIndexDomain γ hγ => halfPlaneDisk z.val) :=
    continuousOn_halfPlaneDisk.comp_continuous continuous_subtype_val (fun z => z.property.1)
  exact ((translatedHalfPlaneRay γ hγ k).isLocallyConstant_side
    (rayJordan_spec hsch γ hγ k)).comp_continuous (hc.subtype_mk _)
theorem rayIndexSide_eq_true_iff (hsch : PlanarSchoenflies) (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) (z : RayIndexDomain γ hγ) :
    rayIndexSide hsch γ hγ k z = true ↔ k ∈ rayRightIndices hsch γ hγ z.val := by
  unfold rayIndexSide HalfPlaneRay.side rayRightIndices
  split_ifs <;> simp_all
theorem isLocallyConstant_geometricRayIndex (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) :
    IsLocallyConstant (fun z : RayIndexDomain γ hγ => geometricRayIndex hsch γ hγ z.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  let X := |z.val.re| + 1
  let Y := z.val.im + 1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; linarith [z.property.1]
  obtain ⟨N, _, hN⟩ := translated_sides_eventually_fixed {γ} isCompact_singleton
    (by simpa only [singleton_subset_iff] using hγ) X Y hX hY
  obtain ⟨B, hB⟩ := exists_int_gt N
  have hfar (w : RayIndexDomain γ hγ) (hwX : |w.val.re| ≤ X) (hwY : w.val.im ≤ Y) (k : ℤ) :
      (N < (k : ℝ) → k ∉ rayRightIndices hsch γ hγ w.val) ∧
      ((k : ℝ) < -N → k ∈ rayRightIndices hsch γ hγ w.val) := by
    have h := hN ⟨γ, mem_singleton γ⟩ w.val.re w.val.im hwX w.property.1 hwY k
      (rayJordan hsch γ hγ k) (rayJordan_spec hsch γ hγ k)
    have he := Complex.re_add_im w.val
    constructor
    · intro hk hm
      exact hm (he ▸ h.1 hk)
    · intro hk
      exact he ▸ h.2 hk
  have hzX : |z.val.re| ≤ X := by dsimp [X]; linarith
  have hzY : z.val.im ≤ Y := by dsimp [Y]; linarith
  have hnearX : ∀ᶠ w : RayIndexDomain γ hγ in 𝓝 z, |w.val.re| ≤ X := by
    have hc : Continuous (fun w : RayIndexDomain γ hγ => |w.val.re|) :=
      (Complex.continuous_re.comp continuous_subtype_val).abs
    have hzlt : |z.val.re| < X := by dsimp [X]; linarith
    exact (hc.continuousAt.eventually (isOpen_Iio.mem_nhds hzlt)).mono
      (fun _ h => h.le)
  have hnearY : ∀ᶠ w : RayIndexDomain γ hγ in 𝓝 z, w.val.im ≤ Y := by
    have hc : Continuous (fun w : RayIndexDomain γ hγ => w.val.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    have hzlt : z.val.im < Y := by dsimp [Y]; linarith
    exact (hc.continuousAt.eventually (isOpen_Iio.mem_nhds hzlt)).mono
      (fun _ h => h.le)
  have hfinite : ∀ᶠ w : RayIndexDomain γ hγ in 𝓝 z,
      ∀ k : {k : ℤ // k ∈ Icc (-B) B}, rayIndexSide hsch γ hγ k.val w = rayIndexSide hsch γ hγ k.val z := by
    apply Filter.eventually_all.mpr
    intro k
    exact (isLocallyConstant_rayIndexSide hsch γ hγ k.val).eventually_eq z
  filter_upwards [hnearX, hnearY, hfinite] with w hwX hwY hw
  have heq : rayRightIndices hsch γ hγ w.val = rayRightIndices hsch γ hγ z.val := by
    ext k
    by_cases hk : k ∈ Icc (-B) B
    · rw [← rayIndexSide_eq_true_iff, ← rayIndexSide_eq_true_iff, hw ⟨k, hk⟩]
    · have hsplit : k < -B ∨ B < k := by
        simpa only [mem_Icc, not_and_or, not_le] using hk
      rcases hsplit with hleft | hright
      · have hkn : (k : ℝ) < -N := by
          have hk' : (k : ℝ) < (-B : ℤ) := by exact_mod_cast hleft
          rw [Int.cast_neg] at hk'
          linarith
        exact iff_of_true ((hfar w hwX hwY k).2 hkn) ((hfar z hzX hzY k).2 hkn)
      · have hkn : N < (k : ℝ) := hB.trans (by exact_mod_cast hright)
        exact iff_of_false ((hfar w hwX hwY k).1 hkn) ((hfar z hzX hzY k).1 hkn)
  exact congrArg sSup heq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.GeometricIndexMeasurable ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem measurableSet_rayRightIndices (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (z : ℂ) (hz : 0 ≤ z.im) (k : ℤ) :
    MeasurableSet {γ : K | k ∈ rayRightIndices hsch γ.val (hKS γ.property) z} := by
  let : PolishSpace K := hK.isClosed.polishSpace
  apply measurableSet_rayRightFamily hsep
    (fun γ : K => translatedHalfPlaneRay γ.val (hKS γ.property) k)
    (fun γ : K => rayJordan hsch γ.val (hKS γ.property) k)
    (fun γ => rayJordan_spec hsch γ.val (hKS γ.property) k)
    (measurable_translatedCrosscut_family K hKS k)
    (Complex.continuous_re.measurable.comp (measurable_translatedRay_family K hKS k ⟨0, bot_lt_top⟩))
    (fun _ => halfPlaneDisk z) measurable_const
  intro γ
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using halfPlaneDisk_norm_le hz)
 theorem measurable_geometricRayIndex (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (z : ℂ) (hz : 0 ≤ z.im) :
    Measurable (fun γ : K => geometricRayIndex hsch γ.val (hKS γ.property) z) := by
  apply measurable_of_Ioi
  intro k
  have hm := measurableSet_rayRightIndices hsch hsep K hK hKS z hz (k + 1)
  have he : {γ : K | k + 1 ∈ rayRightIndices hsch γ.val (hKS γ.property) z} =
      (fun γ : K => geometricRayIndex hsch γ.val (hKS γ.property) z) ⁻¹' Ioi k := by
    ext γ
    rw [mem_ofPred_eq, mem_rayRightIndices_iff_le hsch hsep γ.val (hKS γ.property) z hz]
    change k + 1 ≤ geometricRayIndex hsch γ.val (hKS γ.property) z ↔
      k < geometricRayIndex hsch γ.val (hKS γ.property) z
    omega
  exact he ▸ hm
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanGeometricIndex ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public abbrev ClosedUpperHalfPlane := {z : ℂ // 0 ≤ z.im}
public def meanGeometricIndex (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (z : ClosedUpperHalfPlane) : ℝ :=
  ∫ γ : K, (geometricRayIndex hsch γ.val (hKS γ.property) z.val : ℝ) ∂(η : Measure K)
 theorem integrable_geometricRayIndex (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K) (z : ClosedUpperHalfPlane) :
    Integrable (fun γ : K => (geometricRayIndex hsch γ.val (hKS γ.property) z.val : ℝ))
      (η : Measure K) := by
  obtain ⟨M, hM⟩ := compact_geometricRayIndex_bound hsch K hK hKS |z.val.re| z.val.im
    (abs_nonneg _) z.property
  apply Integrable.of_bound
    ((show Continuous (fun n : ℤ => (n : ℝ)) from continuous_of_discreteTopology).measurable.comp
      (measurable_geometricRayIndex hsch hsep K hK hKS z.val z.property)).aestronglyMeasurable M
  apply Eventually.of_forall
  intro γ
  have he := Complex.re_add_im z.val
  simpa only [Function.comp_apply, he, Real.norm_eq_abs] using hM γ z.val.re z.val.im le_rfl z.property le_rfl
 theorem rayIndexDomain_of_projection_avoids (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (z : ClosedUpperHalfPlane)
    (hz : diskRayProjection z.val ∉ range γ) :
    ∀ k : ℤ, halfPlaneDisk z.val ∉ range (translatedHalfPlaneRay γ hγ k).crosscut := by
  intro k hk
  obtain ⟨t, ht⟩ := ((translatedHalfPlaneRay γ hγ k).cayley_mem_crosscut_iff z.property).mp hk
  apply hz
  refine ⟨t.val, ?_⟩
  rw [← diskRayProjection_translated γ hγ k t, ht]
 theorem continuousAt_geometricRayIndex_of_avoids (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (z : ClosedUpperHalfPlane)
    (hz : diskRayProjection z.val ∉ range γ) :
    ContinuousAt (fun w : ClosedUpperHalfPlane =>
      (geometricRayIndex hsch γ hγ w.val : ℝ)) z := by
  let U := {w : ClosedUpperHalfPlane | diskRayProjection w.val ∉ range γ}
  have ho : IsOpen U := (isCompact_range γ.continuous).isClosed.isOpen_compl.preimage
    (continuous_diskRayProjection.comp continuous_subtype_val)
  have hc : ContinuousOn (fun w : ClosedUpperHalfPlane =>
      (geometricRayIndex hsch γ hγ w.val : ℝ)) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let f : U → RayIndexDomain γ hγ := fun w => ⟨w.val.val, w.val.property,
      rayIndexDomain_of_projection_avoids γ hγ w.val w.property⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (show Continuous (fun n : ℤ => (n : ℝ)) from continuous_of_discreteTopology).comp
      ((isLocallyConstant_geometricRayIndex hsch γ hγ).continuous.comp hf)
  exact hc.continuousAt (ho.mem_nhds hz)
 theorem continuousAt_meanGeometricIndex (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K) (z : ClosedUpperHalfPlane)
    (hz : ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection z.val ∉ range γ.val) :
    ContinuousAt (meanGeometricIndex hsch K hKS η) z := by
  let X := |z.val.re| + 1
  let Y := z.val.im + 1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; linarith [z.property]
  obtain ⟨M, hM⟩ := compact_geometricRayIndex_bound hsch K hK hKS X Y hX hY
  have hx : ∀ᶠ w : ClosedUpperHalfPlane in 𝓝 z, |w.val.re| ≤ X := by
    have hc := (Complex.continuous_re.comp (continuous_subtype_val (p := fun z : ℂ => 0 ≤ z.im))).abs
    have hl : |z.val.re| < X := by dsimp [X]; linarith
    exact (hc.continuousAt.eventually (isOpen_Iio.mem_nhds hl)).mono (fun _ h => h.le)
  have hy : ∀ᶠ w : ClosedUpperHalfPlane in 𝓝 z, w.val.im ≤ Y := by
    have hc := Complex.continuous_im.comp (continuous_subtype_val (p := fun z : ℂ => 0 ≤ z.im))
    have hl : z.val.im < Y := by dsimp [Y]; linarith
    exact (hc.continuousAt.eventually (isOpen_Iio.mem_nhds hl)).mono (fun _ h => h.le)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : K => M)
    (Eventually.of_forall fun w =>
      (integrable_geometricRayIndex hsch hsep K hK hKS η w).aestronglyMeasurable)
    ?_ (integrable_const M) ?_
  · filter_upwards [hx, hy] with w hwX hwY
    apply Eventually.of_forall
    intro γ
    have he := Complex.re_add_im w.val
    simpa only [he, Real.norm_eq_abs] using hM γ w.val.re w.val.im hwX w.property hwY
  · filter_upwards [hz] with γ hγ
    exact continuousAt_geometricRayIndex_of_avoids hsch γ.val (hKS γ.property) z hγ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LiftedMeanContinuity ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def liftedMeanGeometricIndex (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (Ψ : ℂ → ℂ) (z : ℂ) : ℝ :=
  if h : 0 ≤ (Ψ z).im then meanGeometricIndex hsch K hKS η ⟨Ψ z, h⟩ else 0
 theorem liftedMeanGeometricIndex_eq (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (Ψ : ℂ → ℂ) (z : ℂ) (hz : 0 ≤ (Ψ z).im) :
    liftedMeanGeometricIndex hsch K hKS η Ψ z =
      meanGeometricIndex hsch K hKS η ⟨Ψ z, hz⟩ := dif_pos hz
 theorem continuousOn_liftedMeanGeometricIndex
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) {S : Set ℂ}
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ S)
    (hpos : ∀ z ∈ S, 0 ≤ (Ψ z).im)
    (hmiss : ∀ z ∈ S, ∀ᵐ γ : K ∂(η : Measure K),
      diskRayProjection (Ψ z) ∉ range γ.val) :
    ContinuousOn (liftedMeanGeometricIndex hsch K hKS η Ψ) S := by
  let L : S → ClosedUpperHalfPlane := fun z => ⟨Ψ z.val, hpos z.val z.property⟩
  have hL : Continuous L := (continuousOn_iff_continuous_domRestrict.mp hΨ).subtype_mk _
  have hm : Continuous (fun z : S => meanGeometricIndex hsch K hKS η (L z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (continuousAt_meanGeometricIndex hsch hsep K hK hKS η (L z)
      (hmiss z.val z.property)).comp hL.continuousAt
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hm.congr
  intro z
  exact (liftedMeanGeometricIndex_eq hsch K hKS η Ψ z.val (hpos z.val z.property)).symm
 theorem bounded_liftedMeanGeometricIndex_on_compact
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K)
    {S : Set ℂ} (hS : IsCompact S) (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ S)
    (hpos : ∀ z ∈ S, 0 ≤ (Ψ z).im) :
    ∃ M : ℝ, ∀ z ∈ S, ‖liftedMeanGeometricIndex hsch K hKS η Ψ z‖ ≤ M := by
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hΨ
  let T := max R 0
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨M, hM⟩ := compact_geometricRayIndex_bound hsch K hK hKS T T hT hT
  refine ⟨M, ?_⟩
  intro z hz
  rw [liftedMeanGeometricIndex_eq hsch K hKS η Ψ z (hpos z hz)]
  have hb : ‖Ψ z‖ ≤ T := (hR z hz).trans (le_max_left _ _)
  have hx : |(Ψ z).re| ≤ T := (Complex.abs_re_le_norm _).trans hb
  have hy : (Ψ z).im ≤ T := (Complex.im_le_norm _).trans hb
  have hi : ∀ᵐ γ : K ∂(η : Measure K),
      ‖(geometricRayIndex hsch γ.val (hKS γ.property) (Ψ z) : ℝ)‖ ≤ M := by
    apply Eventually.of_forall
    intro γ
    simpa only [Complex.re_add_im, Real.norm_eq_abs] using
      hM γ (Ψ z).re (Ψ z).im hx (hpos z hz) hy
  simpa only [meanGeometricIndex, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hi
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)]
 theorem ae_mapped_arc_avoids
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (x : X) (hx : ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ {x})) :
    ∀ᵐ γ : K ∂((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K), F x ∉ range γ.val := by
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hf.aemeasurable ?_).mpr
  · filter_upwards [hx] with γ hγ
    rw [hmap γ]
    rintro ⟨t, ht⟩
    exact hγ ⟨t, hF γ (Or.inl (mem_range_self t)) (Or.inr (mem_singleton x)) ht⟩
  · exact ((isClosed_pathHitSet.preimage
      (continuous_subtype_val.prodMk continuous_const)).isOpen_compl.measurableSet)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RayIndexOscillation ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem geometricRayIndex_on_translated_ray
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) (t : DiskRayTime) :
    geometricRayIndex hsch γ hγ ((translatedHalfPlaneRay γ hγ k).curve t) = k - 1 := by
  let z := (translatedHalfPlaneRay γ hγ k).curve t
  have hz : 0 ≤ z.im := (translatedHalfPlaneRay γ hγ k).nonneg t
  have hlo : k - 1 ≤ geometricRayIndex hsch γ hγ z := by
    apply (mem_rayRightIndices_iff_le hsch hsep γ hγ z hz (k - 1)).mp
    exact later_ray_right γ hγ (by omega) _ (rayJordan_spec hsch γ hγ (k - 1)) t
  have hnot : k ∉ rayRightIndices hsch γ hγ z := by
    intro hk
    apply hk
    apply frontier_subset_closure
    rw [rayJordan_spec hsch γ hγ k]
    left
    exact ⟨t.val, by
      change (translatedHalfPlaneRay γ hγ k).compactify t.val = halfPlaneDisk z
      rw [HalfPlaneRay.compactify, dif_pos t.property]⟩
  have hhi : ¬ k ≤ geometricRayIndex hsch γ hγ z :=
    fun hk => hnot ((mem_rayRightIndices_iff_le hsch hsep γ hγ z hz k).mpr hk)
  change geometricRayIndex hsch γ hγ z = k - 1
  omega
 theorem rayInterior_of_index_lt_of_avoids
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    {z : ℂ} (hz : 0 < z.im) (k : ℤ) (hk : geometricRayIndex hsch γ hγ z < k)
    (hmiss : halfPlaneDisk z ∉ range (translatedHalfPlaneRay γ hγ k).crosscut) :
    halfPlaneDisk z ∈ jordanInterior (rayJordan hsch γ hγ k) := by
  have hcl : halfPlaneDisk z ∈ closure (jordanInterior (rayJordan hsch γ hγ k)) := by
    by_contra hn
    exact (not_le_of_gt hk)
      ((mem_rayRightIndices_iff_le hsch hsep γ hγ z hz.le k).mp hn)
  by_contra hi
  have hfront : halfPlaneDisk z ∈ frontier (jordanInterior (rayJordan hsch γ hγ k)) := by
    rw [(jordanInterior_isOpen _).frontier_eq]
    exact ⟨hcl, hi⟩
  rw [rayJordan_spec hsch γ hγ k] at hfront
  rcases hfront with hc | ⟨t, ht⟩
  · exact hmiss hc
  · have hn := halfPlaneDisk_norm_lt hz
    rw [← ht, boundaryClosingArc_norm] at hn
    exact lt_irrefl _ hn
 theorem eventually_geometricRayIndex_bounds
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (z : ClosedUpperHalfPlane) (hz : 0 < z.val.im) :
    ∀ᶠ w : ClosedUpperHalfPlane in 𝓝 z,
      geometricRayIndex hsch γ hγ z.val ≤ geometricRayIndex hsch γ hγ w.val ∧
      geometricRayIndex hsch γ hγ w.val ≤ geometricRayIndex hsch γ hγ z.val +
        if diskRayProjection z.val ∈ range γ then 1 else 0 := by
  let n := geometricRayIndex hsch γ hγ z.val
  let k := n + if diskRayProjection z.val ∈ range γ then 2 else 1
  have hnk : n < k := by dsimp [k]; split_ifs <;> omega
  have hmiss : halfPlaneDisk z.val ∉ range (translatedHalfPlaneRay γ hγ k).crosscut := by
    intro hh
    obtain ⟨t, ht⟩ := ((translatedHalfPlaneRay γ hγ k).cayley_mem_crosscut_iff z.property).mp hh
    have hidx := geometricRayIndex_on_translated_ray hsch hsep γ hγ k t
    rw [ht] at hidx
    have hhit : diskRayProjection z.val ∈ range γ := by
      refine ⟨t.val, ?_⟩
      rw [← diskRayProjection_translated γ hγ k t, ht]
    dsimp [k] at hidx
    rw [if_pos hhit] at hidx
    dsimp [n] at hidx
    omega
  have hleft := rayInterior_of_index_lt_of_avoids hsch hsep γ hγ hz k hnk hmiss
  have hright : halfPlaneDisk z.val ∉ closure (jordanInterior (rayJordan hsch γ hγ n)) :=
    (geometricRayIndex_isGreatest hsch γ hγ z.val z.property).1
  have hD : Continuous (fun w : ClosedUpperHalfPlane => halfPlaneDisk w.val) :=
    continuousOn_halfPlaneDisk.comp_continuous continuous_subtype_val (fun w => w.property)
  have hnearlo := hD.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hright)
  have hnearhi := hD.continuousAt.eventually ((jordanInterior_isOpen _).mem_nhds hleft)
  filter_upwards [hnearlo, hnearhi] with w hwlo hwhi
  refine ⟨(mem_rayRightIndices_iff_le hsch hsep γ hγ w.val w.property n).mp hwlo, ?_⟩
  have hlt : geometricRayIndex hsch γ hγ w.val < k := by
    by_contra hn
    have hm := (mem_rayRightIndices_iff_le hsch hsep γ hγ w.val w.property k).mpr
      (le_of_not_gt hn)
    exact hm (subset_closure hwhi)
  dsimp [k] at hlt
  dsimp [n] at *
  split_ifs at * <;> omega
 theorem eventually_geometricRayIndex_pair_difference
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (z : ClosedUpperHalfPlane) (hz : 0 < z.val.im) :
    ∀ᶠ p : ClosedUpperHalfPlane × ClosedUpperHalfPlane in 𝓝 (z, z),
      |(geometricRayIndex hsch γ hγ p.1.val : ℝ) -
        (geometricRayIndex hsch γ hγ p.2.val : ℝ)| ≤
          if diskRayProjection z.val ∈ range γ then 1 else 0 := by
  have hb := eventually_geometricRayIndex_bounds hsch hsep γ hγ z hz
  have h₁ := (continuous_fst.tendsto (z, z)).eventually hb
  have h₂ := (continuous_snd.tendsto (z, z)).eventually hb
  filter_upwards [h₁, h₂] with p hp hq
  split_ifs at * with hhit
  · apply abs_le.mpr
    constructor
    · have h : -(1 : ℤ) ≤ geometricRayIndex hsch γ hγ p.1.val - geometricRayIndex hsch γ hγ p.2.val := by omega
      exact_mod_cast h
    · have h : geometricRayIndex hsch γ hγ p.1.val - geometricRayIndex hsch γ hγ p.2.val ≤ (1 : ℤ) := by omega
      exact_mod_cast h
  · have he : geometricRayIndex hsch γ hγ p.1.val =
        geometricRayIndex hsch γ hγ p.2.val := by omega
    simp only [he, sub_self, abs_zero, le_refl]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MeanIndexOscillation ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem meanGeometricIndex_oscillation_le_hit
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (z : ClosedUpperHalfPlane) (hz : 0 < z.val.im)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ClosedUpperHalfPlane × ClosedUpperHalfPlane in 𝓝 (z, z),
      |meanGeometricIndex hsch K hKS η p.1 - meanGeometricIndex hsch K hKS η p.2| <
        (η : Measure K).real {γ | diskRayProjection z.val ∈ range γ.val} + ε := by
  classical
  let H : Set K := {γ | diskRayProjection z.val ∈ range γ.val}
  have hH : MeasurableSet H := (isClosed_paths_hitting (diskRayProjection z.val)).measurableSet.preimage
    measurable_subtype_coe
  let I : K → ℝ := H.indicator 1
  let n : ClosedUpperHalfPlane → K → ℝ := fun w γ =>
    geometricRayIndex hsch γ.val (hKS γ.property) w.val
  let E : ClosedUpperHalfPlane × ClosedUpperHalfPlane → K → ℝ := fun p γ =>
    max (|n p.1 γ - n p.2 γ| - I γ) 0
  have hI : Integrable I (η : Measure K) := (integrable_const 1).indicator hH
  have hInon (γ : K) : 0 ≤ I γ := by by_cases h : γ ∈ H <;> simp [I, h]
  have hn (w : ClosedUpperHalfPlane) : Integrable (n w) (η : Measure K) :=
    integrable_geometricRayIndex hsch hsep K hK hKS η w
  have hE (p : ClosedUpperHalfPlane × ClosedUpperHalfPlane) : Integrable (E p) (η : Measure K) :=
    (((hn p.1).sub (hn p.2)).abs.sub hI).sup (integrable_const 0)
  have hlim : ∀ᵐ γ : K ∂(η : Measure K),
      Tendsto (fun p => E p γ) (𝓝 (z, z)) (𝓝 0) := by
    apply Eventually.of_forall
    intro γ
    have hb := eventually_geometricRayIndex_pair_difference hsch hsep γ.val (hKS γ.property) z hz
    have he : ∀ᶠ p in 𝓝 (z, z), E p γ = 0 := by
      filter_upwards [hb] with p hp
      dsimp [E, n]
      apply max_eq_right
      have hi : I γ = if diskRayProjection z.val ∈ range γ.val then 1 else 0 := by
        rfl
      rw [hi]
      linarith
    exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  let X := |z.val.re| + 1
  let Y := z.val.im + 1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  obtain ⟨M, hM⟩ := compact_geometricRayIndex_bound hsch K hK hKS X Y hX hY
  have hnear : ∀ᶠ w : ClosedUpperHalfPlane in 𝓝 z,
      |w.val.re| ≤ X ∧ w.val.im ≤ Y := by
    have h₁ := ((Complex.continuous_re.comp continuous_subtype_val).abs.continuousAt
      (x := z)).eventually (isOpen_Iio.mem_nhds (show |z.val.re| < X by dsimp [X]; linarith))
    have h₂ := (Complex.continuous_im.comp continuous_subtype_val).continuousAt
      (x := z) |>.eventually (isOpen_Iio.mem_nhds (show z.val.im < Y by dsimp [Y]; linarith))
    filter_upwards [h₁, h₂] with w hw₁ hw₂
    exact ⟨hw₁.le, hw₂.le⟩
  have hbound : ∀ᶠ p : ClosedUpperHalfPlane × ClosedUpperHalfPlane in 𝓝 (z, z),
      ∀ᵐ γ : K ∂(η : Measure K), ‖E p γ‖ ≤ 2 * |M| := by
    filter_upwards [(continuous_fst.tendsto (z, z)).eventually hnear,
      (continuous_snd.tendsto (z, z)).eventually hnear] with p hp hq
    apply Eventually.of_forall
    intro γ
    have h₁ : |n p.1 γ| ≤ M := by
      simpa only [n, Complex.re_add_im] using hM γ p.1.val.re p.1.val.im hp.1 p.1.property hp.2
    have h₂ : |n p.2 γ| ≤ M := by
      simpa only [n, Complex.re_add_im] using hM γ p.2.val.re p.2.val.im hq.1 p.2.property hq.2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · have ht := abs_sub (n p.1 γ) (n p.2 γ)
      linarith [hInon γ, le_abs_self M]
    · positivity
  have hconv := tendsto_integral_filter_of_dominated_convergence (fun _ : K => 2 * |M|)
    (Eventually.of_forall fun p => (hE p).aestronglyMeasurable) hbound
    (integrable_const _) hlim
  have hconv' : Tendsto (fun p => ∫ γ, E p γ ∂(η : Measure K)) (𝓝 (z, z)) (𝓝 0) := by
    simpa only [integral_zero] using hconv
  have hevent : ∀ᶠ p in 𝓝 (z, z), (∫ γ, E p γ ∂(η : Measure K)) < ε :=
    hconv'.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hevent] with p hp
  have hcomp : |meanGeometricIndex hsch K hKS η p.1 - meanGeometricIndex hsch K hKS η p.2| ≤
      (∫ γ, I γ ∂(η : Measure K)) + ∫ γ, E p γ ∂(η : Measure K) := by
    change |(∫ γ, n p.1 γ ∂(η : Measure K)) - (∫ γ, n p.2 γ ∂(η : Measure K))| ≤ _
    rw [← integral_sub (hn p.1) (hn p.2), ← integral_add hI (hE p)]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono ((hn p.1).sub (hn p.2)).abs (hI.add (hE p))
    intro γ
    dsimp [E]
    linarith [le_max_left (|n p.1 γ - n p.2 γ| - I γ) 0]
  have hmass : (∫ γ, I γ ∂(η : Measure K)) = (η : Measure K).real H :=
    integral_indicator_one hH
  rw [hmass] at hcomp
  change _ < (η : Measure K).real H + ε
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanIndexBands ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem limsup_sub_liminf_le_of_pair_oscillation
    {X : Type*} (l : Filter X) [NeBot l] (u : X → ℝ) (C : ℝ)
    (hlo : IsBoundedUnder (· ≥ ·) l u) (hhi : IsBoundedUnder (· ≤ ·) l u)
    (hpair : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : X × X in l ×ˢ l, |u p.1 - u p.2| < C + ε) :
    limsup u l - liminf u l ≤ C := by
  by_contra hn
  let ε := (limsup u l - liminf u l - C) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp (hpair ε hε)
  have he : ∀ᶠ y in l, limsup u l - C - ε ≤ u y := by
    filter_upwards [hQ] with y hy
    have hb : limsup u l ≤ u y + C + ε := by
      apply limsup_le_of_le hlo.isCoboundedUnder_le
      filter_upwards [hP] with x hx
      have hh := hPQ hx hy
      have ha := le_abs_self (u x - u y)
      linarith
    linarith
  have hl := le_liminf_of_le hhi.isCoboundedUnder_ge he
  dsimp [ε] at hl
  linarith
 theorem meanGeometricIndex_band_width
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    {X : Type*} [TopologicalSpace X] (S : Set X) (s : X) (hs : s ∈ closure S)
    (L : X → ClosedUpperHalfPlane) (hL : ContinuousWithinAt L S s)
    (hz : 0 < (L s).val.im) :
    limsup (fun x => meanGeometricIndex hsch K hKS η (L x)) (𝓝[S] s) -
      liminf (fun x => meanGeometricIndex hsch K hKS η (L x)) (𝓝[S] s) ≤
        (η : Measure K).real {γ | diskRayProjection (L s).val ∈ range γ.val} := by
  let : NeBot (𝓝[S] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
  let u : X → ℝ := fun x => meanGeometricIndex hsch K hKS η (L x)
  let C := (η : Measure K).real {γ | diskRayProjection (L s).val ∈ range γ.val}
  have hbase := meanGeometricIndex_oscillation_le_hit hsch hsep K hK hKS η (L s) hz zero_lt_one
  have hnear : ∀ᶠ x in 𝓝[S] s, |u x - u s| < C + 1 :=
    (hL.prodMk_nhds tendsto_const_nhds).eventually hbase
  have hlo : IsBoundedUnder (· ≥ ·) (𝓝[S] s) u :=
    isBoundedUnder_of_eventually_ge (hnear.mono fun x hx => by
      have hh := (abs_lt.mp hx).1
      exact (show u s - C - 1 ≤ u x by linarith))
  have hhi : IsBoundedUnder (· ≤ ·) (𝓝[S] s) u :=
    isBoundedUnder_of_eventually_le (hnear.mono fun x hx => by
      have hh := (abs_lt.mp hx).2
      exact (show u x ≤ u s + C + 1 by linarith))
  apply limsup_sub_liminf_le_of_pair_oscillation (𝓝[S] s) u C hlo hhi
  intro ε hε
  have hmap := Filter.Tendsto.prodMap
    (show Tendsto L (𝓝[S] s) (𝓝 (L s)) from hL)
    (show Tendsto L (𝓝[S] s) (𝓝 (L s)) from hL)
  rw [← nhds_prod_eq] at hmap
  exact hmap.eventually (meanGeometricIndex_oscillation_le_hit hsch hsep K hK hKS η (L s) hz hε)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MappedMeanBands ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)]
 theorem mapped_arc_hit_probability_eq
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (x : X) (hF : ∀ γ : A, InjOn F (range γ.val ∪ {x})) :
    ((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K).real {γ | F x ∈ range γ.val} =
      (η : Measure A).real {γ | x ∈ range γ.val} := by
  have hH : MeasurableSet {γ : K | F x ∈ range γ.val} :=
    (isClosed_paths_hitting (F x)).measurableSet.preimage measurable_subtype_coe
  have he : f ⁻¹' {γ : K | F x ∈ range γ.val} = {γ : A | x ∈ range γ.val} := by
    ext γ
    change F x ∈ range (f γ).val ↔ x ∈ range γ.val
    rw [hmap γ]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, hF γ (Or.inl (mem_range_self t)) (Or.inr (mem_singleton x)) ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, congrArg F ht⟩
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hH, he,
    measureReal_def]
 theorem mapped_meanGeometricIndex_band_width
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (x : X) (hF : ∀ γ : A, InjOn F (range γ.val ∪ {x}))
    {Y : Type*} [TopologicalSpace Y] (S : Set Y) (s : Y) (hs : s ∈ closure S)
    (L : Y → ClosedUpperHalfPlane) (hL : ContinuousWithinAt L S s)
    (hz : 0 < (L s).val.im) (hproj : diskRayProjection (L s).val = F x) :
    limsup (fun y => meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L y)) (𝓝[S] s) -
      liminf (fun y => meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L y)) (𝓝[S] s) ≤
        (η : Measure A).real {γ | x ∈ range γ.val} := by
  have hb := meanGeometricIndex_band_width hsch hsep K hK hKS (η.map hf.aemeasurable) S s hs L hL hz
  rw [hproj, mapped_arc_hit_probability_eq A K η F f hf hmap x hF] at hb
  exact hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MappedPointAvoidance ===
section
open Set Function Filter MeasureTheory
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem mapped_arc_point_avoidance
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (x : X) (hF : ∀ γ : A, InjOn F (range γ.val ∪ {x}))
    (hmiss : ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val) :
    ∀ᵐ γ : K ∂((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K), F x ∉ range γ.val := by
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hf.aemeasurable ?_).mpr
  · filter_upwards [hmiss] with γ hγ
    rintro ⟨t, ht⟩
    apply hγ
    refine ⟨t, ?_⟩
    apply hF γ (Or.inl (mem_range_self t)) (Or.inr (mem_singleton x))
    simpa only [mem_preimage, hmap γ, ContinuousMap.comp_apply] using ht
  · exact ((isClosed_paths_hitting (F x)).measurableSet.preimage measurable_subtype_coe).compl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LogarithmicDiskLift ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_logarithmic_disk_lift {U : Set ℂ}
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (w : ℂ → ℂ) (hw : ContinuousOn w U)
    (hw0 : ∀ z ∈ U, w z ≠ 0) (hw1 : ∀ z ∈ U, ‖w z‖ ≤ 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ U ∧
      (∀ z ∈ U, 0 ≤ (Ψ z).im) ∧
      ∀ z ∈ U, diskRayProjection (Ψ z) = w z := by
  have harg : ContinuousOn (normalizedArgument ∘ w) U := fun z hz =>
    (continuousAt_normalizedArgument (hw0 z hz)).comp_continuousWithinAt (hw z hz)
  obtain ⟨r, _, hr⟩ := AddCircle.eq_coe_Ico (normalizedArgument (w z₀))
  obtain ⟨u, hu, _, hproj⟩ := exists_continuous_circle_lift (normalizedArgument ∘ w) harg hz₀ r hr
  let Ψ : ℂ → ℂ := fun z => (u z : ℂ) + ((-Real.log ‖w z‖ : ℝ) : ℂ) * Complex.I
  have him (z : ℂ) : (Ψ z).im = -Real.log ‖w z‖ := by simp [Ψ]
  have hre (z : ℂ) : (Ψ z).re = u z := by simp [Ψ]
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn hu).add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((hw.norm.log (fun z hz => norm_ne_zero_iff.mpr (hw0 z hz))).neg)).mul_const _)
  · intro z hz
    rw [him]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hw1 z hz))
  · intro z hz
    apply Complex.ext_norm_arg
    · rw [diskRayProjection_norm, him, neg_neg,
        Real.exp_log (norm_pos_iff.mpr (hw0 z hz))]
    · apply Complex.arg_coe_angle_eq_iff.mp
      apply (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective
      change normalizedArgument (diskRayProjection (Ψ z)) = normalizedArgument (w z)
      rw [diskRayProjection_argument, hre]
      exact hproj z hz
 theorem exists_logarithmic_disk_lift_ball (w : ℂ → ℂ) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : ContinuousOn w (Metric.ball z₀ r))
    (hw0 : ∀ z ∈ Metric.ball z₀ r, w z ≠ 0)
    (hw1 : ∀ z ∈ Metric.ball z₀ r, ‖w z‖ ≤ 1) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, 0 ≤ (Ψ z).im) ∧
      ∀ z ∈ Metric.ball z₀ r, diskRayProjection (Ψ z) = w z := by
  let : ContractibleSpace (Metric.ball z₀ r) :=
    (convex_ball z₀ r).contractibleSpace (Metric.nonempty_ball.mpr hr)
  let : LocallyPathConnectedSpace (Metric.ball z₀ r) := Metric.isOpen_ball.locallyPathConnectedSpace
  exact exists_logarithmic_disk_lift w hw hw0 hw1 (Metric.mem_ball_self hr)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.LogarithmicCutCharts ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def logarithmicCutChart (a : ℝ) (w : ℂ) : ℂ :=
  ((AddCircle.equivIco (1 : ℝ) a (normalizedArgument w) : ℝ) : ℂ) +
    ((-Real.log ‖w‖ : ℝ) : ℂ) * Complex.I
theorem logarithmicCutChart_nonneg (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ (logarithmicCutChart a w).im := by
  change 0 ≤ (((AddCircle.equivIco (1 : ℝ) a (normalizedArgument w) : ℝ) : ℂ) +
    ((-Real.log ‖w‖ : ℝ) : ℂ) * Complex.I).im
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    zero_add] using neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) hw)
theorem logarithmicCutChart_projection (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    diskRayProjection (logarithmicCutChart a w) = w := by
  apply Complex.ext_norm_arg
  · rw [diskRayProjection_norm]
    simp only [logarithmicCutChart, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add, neg_neg]
    exact Real.exp_log (norm_pos_iff.mpr hw)
  · apply Complex.arg_coe_angle_eq_iff.mp
    apply (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective
    change normalizedArgument (diskRayProjection (logarithmicCutChart a w)) =
      normalizedArgument w
    rw [diskRayProjection_argument]
    simp only [logarithmicCutChart, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_self, add_zero]
    exact AddCircle.coe_equivIco
theorem continuousAt_logarithmicCutChart (a : ℝ) {w : ℂ} (hw : w ≠ 0)
    (ha : normalizedArgument w ≠ (a : UnitAddCircle)) :
    ContinuousAt (logarithmicCutChart a) w := by
  have hangle := continuous_subtype_val.continuousAt.comp
    ((AddCircle.continuousAt_equivIco (1 : ℝ) a ha).comp
      (continuousAt_normalizedArgument hw))
  exact (Complex.continuous_ofReal.continuousAt.comp hangle).add
    ((Complex.continuous_ofReal.continuousAt.comp
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hw)).neg)).mul_const _)
public def logarithmicCutDomain {X : Type*} (F : X → ℂ) (S : Set X) (a : ℝ) : Set X :=
  {x | x ∈ S ∧ normalizedArgument (F x) ≠ (a : UnitAddCircle)}
theorem isOpen_logarithmicCutDomain {X : Type*} [TopologicalSpace X]
    (F : X → ℂ) (hF : Continuous F) {S : Set X} (hS : IsOpen S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (a : ℝ) : IsOpen (logarithmicCutDomain F S a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have harg : ContinuousAt (fun y => normalizedArgument (F y)) x :=
    (continuousAt_normalizedArgument (h0 x hx.1)).comp hF.continuousAt
  exact inter_mem (hS.mem_nhds hx.1)
    (harg.eventually (isOpen_ne.mem_nhds hx.2))
theorem logarithmicCutDomain_cover {X : Type*} (F : X → ℂ) (S : Set X) :
    S ⊆ logarithmicCutDomain F S 0 ∪ logarithmicCutDomain F S (1 / 2) := by
  intro x hx
  by_cases h : normalizedArgument (F x) = (0 : UnitAddCircle)
  · right
    refine ⟨hx, ?_⟩
    rw [h]
    intro he
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show (0 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)
      (show (1 / 2 : ℝ) ∈ Ico 0 (0 + 1) by norm_num)).mp he
    norm_num at hh
  · exact Or.inl ⟨hx, h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableLogarithmicCover ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_countable_bounded_logarithmic_cover
    (F : C(Sphere, ℂ)) (S : Set Sphere) (hS : IsOpen S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1) :
    ∃ (T : Set Sphere) (V : Sphere → Set Sphere) (a M : Sphere → ℝ),
      T ⊆ S ∧ T.Countable ∧ S ⊆ ⋃ x ∈ T, V x ∧
      ∀ x ∈ T, IsOpen (V x) ∧ x ∈ V x ∧ closure (V x) ⊆ S ∧
        ContinuousOn (fun y => logarithmicCutChart (a x) (F y)) (closure (V x)) ∧
        (∀ y ∈ closure (V x), ‖logarithmicCutChart (a x) (F y)‖ ≤ M x) ∧
        (∀ y ∈ closure (V x), 0 ≤ (logarithmicCutChart (a x) (F y)).im) ∧
        (∀ y ∈ closure (V x), diskRayProjection (logarithmicCutChart (a x) (F y)) = F y) := by
  have hlocal (x : Sphere) (hx : x ∈ S) :
      ∃ (V : Set Sphere) (a M : ℝ), IsOpen V ∧ x ∈ V ∧ closure V ⊆ S ∧
        ContinuousOn (fun y => logarithmicCutChart a (F y)) (closure V) ∧
        (∀ y ∈ closure V, ‖logarithmicCutChart a (F y)‖ ≤ M) ∧
        (∀ y ∈ closure V, 0 ≤ (logarithmicCutChart a (F y)).im) ∧
        (∀ y ∈ closure V, diskRayProjection (logarithmicCutChart a (F y)) = F y) := by
    have ha : ∃ a : ℝ, x ∈ logarithmicCutDomain F S a := by
      rcases logarithmicCutDomain_cover F S hx with h | h
      · exact ⟨0, h⟩
      · exact ⟨1 / 2, h⟩
    obtain ⟨a, hxa⟩ := ha
    have hW := isOpen_logarithmicCutDomain F F.continuous hS h0 a
    obtain ⟨V, hV, hxV, hVW, _⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x)) hW (singleton_subset_iff.mpr hxa)
    have hclS : closure V ⊆ S := fun y hy => (hVW hy).1
    have hΨ : ContinuousOn (fun y => logarithmicCutChart a (F y)) (closure V) := by
      intro y hy
      exact ((continuousAt_logarithmicCutChart a (h0 y (hclS hy))
        (hVW hy).2).comp F.continuous.continuousAt).continuousWithinAt
    obtain ⟨M, hM⟩ := (isClosed_closure.isCompact : IsCompact (closure V)).exists_bound_of_continuousOn hΨ
    exact ⟨V, a, M, hV, hxV (mem_singleton x), hclS, hΨ, hM,
      fun y hy => logarithmicCutChart_nonneg a (h1 y (hclS hy)),
      fun y hy => logarithmicCutChart_projection a (h0 y (hclS hy))⟩
  have hchoice (x : Sphere) : ∃ (V : Set Sphere) (a M : ℝ), x ∈ S →
      IsOpen V ∧ x ∈ V ∧ closure V ⊆ S ∧
        ContinuousOn (fun y => logarithmicCutChart a (F y)) (closure V) ∧
        (∀ y ∈ closure V, ‖logarithmicCutChart a (F y)‖ ≤ M) ∧
        (∀ y ∈ closure V, 0 ≤ (logarithmicCutChart a (F y)).im) ∧
        (∀ y ∈ closure V, diskRayProjection (logarithmicCutChart a (F y)) = F y) := by
    by_cases hx : x ∈ S
    · obtain ⟨V, a, M, h⟩ := hlocal x hx
      exact ⟨V, a, M, fun _ => h⟩
    · exact ⟨∅, 0, 0, fun h => (hx h).elim⟩
  choose V a M hV using hchoice
  obtain ⟨T, hTS, hTc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := V) (fun x hx => mem_nhdsWithin_of_mem_nhds
      ((hV x hx).1.mem_nhds (hV x hx).2.1))
  exact ⟨T, V, a, M, hTS, hTc, hcover, fun x hx => hV x (hTS hx)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LiftedMeanBands ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def upperHalfPlaneClamp (z : ℂ) : ClosedUpperHalfPlane :=
  ⟨⟨z.re, max z.im 0⟩, le_max_right _ _⟩
 theorem continuous_upperHalfPlaneClamp : Continuous upperHalfPlaneClamp :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.max continuous_const))).subtype_mk _
 theorem upperHalfPlaneClamp_val {z : ℂ} (hz : 0 ≤ z.im) :
    (upperHalfPlaneClamp z).val = z :=
  Complex.ext rfl (max_eq_left hz)
 theorem liftedMeanGeometricIndex_eq_clamp
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (Ψ : ℂ → ℂ) {z : ℂ} (hz : 0 ≤ (Ψ z).im) :
    liftedMeanGeometricIndex hsch K hKS η Ψ z =
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (Ψ z)) := by
  rw [liftedMeanGeometricIndex_eq hsch K hKS η Ψ z hz]
  congr 1
  exact Subtype.ext (upperHalfPlaneClamp_val hz).symm
 theorem liftedMeanGeometricIndex_band_width
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (S : Set ℂ) (s : ℂ) (hs : s ∈ closure S)
    (Ψ : ℂ → ℂ) (hΨ : ContinuousWithinAt Ψ S s)
    (hpos : ∀ z ∈ S, 0 ≤ (Ψ z).im) (hz : 0 < (Ψ s).im) :
    limsup (liftedMeanGeometricIndex hsch K hKS η Ψ) (𝓝[S] s) -
      liminf (liftedMeanGeometricIndex hsch K hKS η Ψ) (𝓝[S] s) ≤
        (η : Measure K).real {γ | diskRayProjection (Ψ s) ∈ range γ.val} := by
  let L := upperHalfPlaneClamp ∘ Ψ
  have hL : ContinuousWithinAt L S s :=
    continuous_upperHalfPlaneClamp.continuousAt.comp_continuousWithinAt hΨ
  have hh : (L s).val.im > 0 := by
    change (upperHalfPlaneClamp (Ψ s)).val.im > 0
    rw [upperHalfPlaneClamp_val hz.le]
    exact hz
  have hb := meanGeometricIndex_band_width hsch hsep K hK hKS η S s hs L hL hh
  have he : liftedMeanGeometricIndex hsch K hKS η Ψ =ᶠ[𝓝[S] s]
      fun z => meanGeometricIndex hsch K hKS η (L z) := by
    filter_upwards [self_mem_nhdsWithin] with z hzS
    exact liftedMeanGeometricIndex_eq_clamp hsch K hKS η Ψ (hpos z hzS)
  rw [limsup_congr he, liminf_congr he]
  simpa only [L, Function.comp_apply, upperHalfPlaneClamp_val hz.le] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanBranchBounds ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
theorem bounded_meanGeometricIndex_on_chart
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K)
    {X : Type*} (S : Set X) (L : X → ClosedUpperHalfPlane) (R : ℝ)
    (hR : ∀ x ∈ S, ‖(L x).val‖ ≤ R) :
    ∃ M : ℝ, ∀ x ∈ S, |meanGeometricIndex hsch K hKS η (L x)| ≤ M := by
  let T := max R 0
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨M, hM⟩ := compact_geometricRayIndex_bound hsch K hK hKS T T hT hT
  refine ⟨M, ?_⟩
  intro x hx
  have hb : ‖(L x).val‖ ≤ T := (hR x hx).trans (le_max_left _ _)
  have hi : ∀ᵐ γ : K ∂(η : Measure K),
      ‖(geometricRayIndex hsch γ.val (hKS γ.property) (L x).val : ℝ)‖ ≤ M := by
    apply Filter.Eventually.of_forall
    intro γ
    simpa only [Complex.re_add_im, Real.norm_eq_abs] using
      hM γ (L x).val.re (L x).val.im ((Complex.abs_re_le_norm _).trans hb)
        (L x).property ((Complex.im_le_norm _).trans hb)
  simpa only [meanGeometricIndex, Real.norm_eq_abs, measureReal_def, measure_univ,
    ENNReal.toReal_one, mul_one] using norm_integral_le_of_norm_le_const hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BandStability ===
section
open Set Filter
open scoped Topology
namespace CircleDomainRigidity
theorem tendsto_difference_of_vanishing_tolerance
    {X : Type*} [TopologicalSpace X] {G : Set X} {f g e : X → ℝ} {x : X}
    (he : Tendsto e (𝓝[G] x) (𝓝 0))
    (herror : ∀ y ∈ G, |f y - g y| ≤ e y) :
    Tendsto (fun y => f y - g y) (𝓝[G] x) (𝓝 0) := by
  apply squeeze_zero_norm' (f := fun y => f y - g y) _ he
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [Real.norm_eq_abs] using herror y hy
theorem tendsto_difference_of_distance_to_dust
    {X : Type*} [MetricSpace X] {G B : Set X} {f g : X → ℝ}
    {x : X} (hx : x ∈ B) {C : ℝ}
    (herror : ∀ y ∈ G, |f y - g y| ≤ C * Metric.infDist y B) :
    Tendsto (fun y => f y - g y) (𝓝[G] x) (𝓝 0) := by
  apply tendsto_difference_of_vanishing_tolerance _ herror
  have h := (tendsto_const_nhds (x := C)).mul
    ((Metric.continuous_infDist_pt B).continuousAt.continuousWithinAt (s := G) (x := x))
  simpa only [Metric.infDist_zero_of_mem hx, mul_zero] using h
theorem mapClusterPt_of_vanishing_difference
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {G : Set X} {f g : X → ℝ} {x : X} {t : ℝ}
    (herr : Tendsto (fun y => f y - g y) (𝓝[G] x) (𝓝 0))
    (ht : MapClusterPt t (𝓝[G] x) f) : MapClusterPt t (𝓝[G] x) g := by
  obtain ⟨v, hfv, hv⟩ := ht.exists_seq_tendsto
  have hgv : Tendsto (g ∘ v) atTop (𝓝 t) := by
    have h := hfv.sub (herr.comp hv)
    convert h using 1 <;> simp only [Function.comp_def, sub_sub_cancel, sub_zero]
  exact hgv.mapClusterPt.of_comp hv
theorem clusterGraph_fiber_eq_of_vanishing_difference
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {G : Set X} {f g : X → ℝ} {x : X}
    (herr : Tendsto (fun y => f y - g y) (𝓝[G] x) (𝓝 0)) :
    {t : ℝ | (x, t) ∈ clusterGraph G f} = {t : ℝ | (x, t) ∈ clusterGraph G g} := by
  ext t
  simp only [mem_ofPred_eq, mem_clusterGraph_iff_mapClusterPt]
  constructor
  · exact mapClusterPt_of_vanishing_difference herr
  · apply mapClusterPt_of_vanishing_difference
    simpa only [neg_sub, neg_zero] using herr.neg
theorem intervalBand_fiber_eq_of_vanishing_difference
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {G : Set X} {f g : X → ℝ} {x : X}
    (herr : Tendsto (fun y => f y - g y) (𝓝[G] x) (𝓝 0)) :
    {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph G f)} =
      {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph G g)} := by
  have heq := clusterGraph_fiber_eq_of_vanishing_difference herr
  have hfib (r : ℝ) : (x, r) ∈ clusterGraph G f ↔ (x, r) ∈ clusterGraph G g :=
    Set.ext_iff.mp heq r
  ext t
  simp only [mem_ofPred_eq, mem_intervalFiberHull_iff, hfib]
theorem circleBand_fiber_eq_of_vanishing_difference
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {G : Set X} {f g : X → ℝ} {x : X}
    (herr : Tendsto (fun y => f y - g y) (𝓝[G] x) (𝓝 0)) :
    {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} =
      {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G g} := by
  have heq := intervalBand_fiber_eq_of_vanishing_difference herr
  have hfib (r : ℝ) : (x, r) ∈ intervalFiberHull (clusterGraph G f) ↔
      (x, r) ∈ intervalFiberHull (clusterGraph G g) := Set.ext_iff.mp heq r
  ext t
  constructor <;> rintro ⟨⟨y, r⟩, hr, hout⟩
  · have hy : y = x := congrArg Prod.fst hout
    subst y
    have ht := congrArg Prod.snd hout
    exact ⟨(x, r), (hfib r).mp hr, Prod.ext rfl ht⟩
  · have hy : y = x := congrArg Prod.fst hout
    subst y
    have ht := congrArg Prod.snd hout
    exact ⟨(x, r), (hfib r).mpr hr, Prod.ext rfl ht⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedLocalBranches ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def localBranchRepresentative {X : Type*} (V : Set X) (u : X → ℝ) : X → ℝ := V.indicator u
theorem localBranchRepresentative_bound {X : Type*} {D V : Set X}
    {u : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ x ∈ D ∩ V, |u x| ≤ M) :
    ∀ x ∈ D, |localBranchRepresentative V u x| ≤ M := by
  classical
  intro x hx
  by_cases hV : x ∈ V
  · simpa only [localBranchRepresentative, indicator_of_mem hV] using hu x ⟨hx, hV⟩
  · simpa only [localBranchRepresentative, indicator_of_notMem hV, abs_zero] using hM
theorem localBranchRepresentative_eventuallyEq
    {X : Type*} [TopologicalSpace X] {V : Set X} (hV : IsOpen V)
    (u : X → ℝ) {x : X} (hx : x ∈ V) :
    localBranchRepresentative V u =ᶠ[𝓝 x] u := by
  filter_upwards [hV.mem_nhds hx] with y hy
  exact indicator_of_mem hy u
theorem localBranchRepresentative_circle_band
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {D V : Set X} (hV : IsOpen V) (u : X → ℝ) {x : X} (hx : x ∈ V) :
    {θ | (x, θ) ∈ circleBandGraph D (localBranchRepresentative V u)} =
      {θ | (x, θ) ∈ circleBandGraph D u} := by
  have heq : localBranchRepresentative V u =ᶠ[𝓝[D] x] u :=
    (localBranchRepresentative_eventuallyEq hV u hx).filter_mono nhdsWithin_le_nhds
  have herr : Tendsto (fun y => localBranchRepresentative V u y - u y) (𝓝[D] x) (𝓝 0) := by
    have hz : (fun y => localBranchRepresentative V u y - u y) =ᶠ[𝓝[D] x] fun _ => 0 :=
      heq.mono (fun y hy => by dsimp only; rw [hy, sub_self])
    exact Tendsto.congr' hz.symm tendsto_const_nhds
  exact circleBand_fiber_eq_of_vanishing_difference herr
theorem localBranchRepresentative_continuousOn
    {X : Type*} [TopologicalSpace X] {D V : Set X} {u : X → ℝ}
    (hu : ContinuousOn u (D ∩ V)) : ContinuousOn (localBranchRepresentative V u) (D ∩ V) := by
  apply hu.congr
  intro x hx
  exact indicator_of_mem hx.2 u
theorem localBranchRepresentative_contDiffOn
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {V : Set X} (hV : IsOpen V) (u : X → ℝ) (p : E → X) (hp : Continuous p)
    {A : Set E} {n : WithTop ℕ∞} (hu : ContDiffOn ℝ n (u ∘ p) A)
    (hA : MapsTo p A V) : ContDiffOn ℝ n (localBranchRepresentative V u ∘ p) A := by
  intro z hz
  apply (hu z hz).congr_of_eventuallyEq
  · exact ((localBranchRepresentative_eventuallyEq hV u (hA hz)).comp_tendsto
      (hp.tendsto z)).filter_mono nhdsWithin_le_nhds
  · exact indicator_of_mem (hA hz) u
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HalfPlaneDiskInverse ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def diskHalfPlane (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)
theorem diskHalfPlane_den_ne_zero {w : ℂ} (hw : w ≠ 1) : 1 - w ≠ 0 := by
  exact sub_ne_zero.mpr hw.symm
theorem diskHalfPlane_add_I {w : ℂ} (hw : w ≠ 1) :
    diskHalfPlane w + Complex.I = (2 * Complex.I) / (1 - w) := by
  unfold diskHalfPlane
  field_simp [diskHalfPlane_den_ne_zero hw]
  ring
theorem diskHalfPlane_add_I_ne_zero {w : ℂ} (hw : w ≠ 1) :
    diskHalfPlane w + Complex.I ≠ 0 := by
  rw [diskHalfPlane_add_I hw]
  exact div_ne_zero (by simp) (diskHalfPlane_den_ne_zero hw)
theorem halfPlaneDisk_diskHalfPlane {w : ℂ} (hw : w ≠ 1) :
    halfPlaneDisk (diskHalfPlane w) = w := by
  rw [halfPlaneDisk, div_eq_iff (diskHalfPlane_add_I_ne_zero hw)]
  unfold diskHalfPlane
  field_simp [diskHalfPlane_den_ne_zero hw]
  ring
theorem diskHalfPlane_halfPlaneDisk {z : ℂ} (hz : 0 ≤ z.im) :
    diskHalfPlane (halfPlaneDisk z) = z := by
  rw [diskHalfPlane, div_eq_iff (diskHalfPlane_den_ne_zero (halfPlaneDisk_ne_one hz))]
  unfold halfPlaneDisk
  field_simp [halfPlaneDisk_den_ne_zero hz]
  ring
theorem diskHalfPlane_nonneg {w : ℂ} (hw : w ≠ 1) (hn : ‖w‖ ≤ 1) :
    0 ≤ (diskHalfPlane w).im := by
  have hh : ‖halfPlaneDisk (diskHalfPlane w)‖ ≤ 1 := by rw [halfPlaneDisk_diskHalfPlane hw]; exact hn
  rw [halfPlaneDisk, norm_div] at hh
  have hb : ‖diskHalfPlane w - Complex.I‖ ≤ ‖diskHalfPlane w + Complex.I‖ :=
    (div_le_one (norm_pos_iff.mpr (diskHalfPlane_add_I_ne_zero hw))).mp hh
  have hs := halfPlaneDisk_normSq (diskHalfPlane w)
  simp only [← Complex.sq_norm] at hs
  nlinarith [norm_nonneg (diskHalfPlane w - Complex.I)]
theorem continuousOn_diskHalfPlane : ContinuousOn diskHalfPlane {w : ℂ | w ≠ 1} :=
  (continuous_const.mul (continuous_const.add continuous_id)).continuousOn.div
    (continuous_const.sub continuous_id).continuousOn (fun _ h => diskHalfPlane_den_ne_zero h)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HalfPlanePathSides ===
section
open Set Function Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def HalfPlaneAvoidingPath (R : HalfPlaneRay) (z w : ℂ) : Prop :=
  ∃ δ : C(PathTime, ℂ), δ 0 = z ∧ δ 1 = w ∧
    ∀ t, 0 ≤ (δ t).im ∧ δ t ∉ range R.curve
 theorem HalfPlaneRay.diskAvoiding_iff_halfPlaneAvoiding (R : HalfPlaneRay)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    DiskAvoidingPath R.crosscut.toContinuousMap (halfPlaneDisk z) (halfPlaneDisk w) ↔
      HalfPlaneAvoidingPath R z w := by
  constructor
  · rintro ⟨δ, h0, h1, hδ⟩
    have hne : ∀ t, δ t ≠ 1 := by
      intro t ht
      apply (hδ t).2
      exact ⟨⊤, R.compactify_top.trans ht.symm⟩
    let ε : C(PathTime, ℂ) := ⟨diskHalfPlane ∘ δ,
      continuousOn_diskHalfPlane.comp_continuous δ.continuous hne⟩
    refine ⟨ε, ?_, ?_, ?_⟩
    · change diskHalfPlane (δ 0) = z
      rw [h0, diskHalfPlane_halfPlaneDisk hz]
    · change diskHalfPlane (δ 1) = w
      rw [h1, diskHalfPlane_halfPlaneDisk hw]
    · intro t
      have hn : ‖δ t‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using (hδ t).1
      refine ⟨diskHalfPlane_nonneg (hne t) hn, ?_⟩
      rintro ⟨s, hs⟩
      apply (hδ t).2
      have he : δ t = halfPlaneDisk (R.curve s) := by
        rw [← halfPlaneDisk_diskHalfPlane (hne t)]
        exact congrArg halfPlaneDisk hs.symm
      rw [he]
      exact (R.cayley_mem_crosscut_iff (R.nonneg s)).mpr (mem_range_self s)
  · rintro ⟨δ, h0, h1, hδ⟩
    let ε : C(PathTime, ℂ) := ⟨halfPlaneDisk ∘ δ,
      continuousOn_halfPlaneDisk.comp_continuous δ.continuous (fun t => (hδ t).1)⟩
    refine ⟨ε, congrArg halfPlaneDisk h0, congrArg halfPlaneDisk h1, ?_⟩
    intro t
    refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
    · simpa only [ε, ContinuousMap.coe_mk, Function.comp_apply, dist_zero_right] using
        halfPlaneDisk_norm_le (hδ t).1
    · exact fun hm => (hδ t).2 ((R.cayley_mem_crosscut_iff (hδ t).1).mp hm)
 theorem HalfPlaneRay.right_iff_halfPlanePath (hsep : UnitDiskCrosscutSeparation)
    (R : HalfPlaneRay) {H : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) {z : ℂ} (hz : 0 ≤ z.im) :
    halfPlaneDisk z ∉ closure (jordanInterior H) ↔ HalfPlaneAvoidingPath R z
      (((R.curve ⟨0, bot_lt_top⟩).re + 1 : ℝ) : ℂ) := by
  rw [R.right_iff_avoidingPath hsep hH
    (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using halfPlaneDisk_norm_le hz))]
  exact R.diskAvoiding_iff_halfPlaneAvoiding hz (by simp)
 theorem HalfPlaneRay.translated_right (hsep : UnitDiskCrosscutSeparation)
    (R S : HalfPlaneRay) {H J : ℂ ≃ₜ ℂ} (hH : R.IsJordan H) (hJ : S.IsJordan J)
    (a : ℝ) (ha : ∀ t, S.curve t = R.curve t + (a : ℂ))
    {z : ℂ} (hz : 0 ≤ z.im) (hr : halfPlaneDisk z ∉ closure (jordanInterior H)) :
    halfPlaneDisk (z + (a : ℂ)) ∉ closure (jordanInterior J) := by
  have hza : 0 ≤ (z + (a : ℂ)).im := by simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz
  apply (S.right_iff_halfPlanePath hsep hJ hza).mpr
  obtain ⟨δ, h0, h1, hδ⟩ := (R.right_iff_halfPlanePath hsep hH hz).mp hr
  refine ⟨⟨fun t => δ t + (a : ℂ), δ.continuous.add continuous_const⟩,
    congrArg (fun w => w + (a : ℂ)) h0, ?_, ?_⟩
  · change δ 1 + (a : ℂ) = _
    rw [h1, ha, Complex.add_re, Complex.ofReal_re]
    push_cast
    ring
  · intro t
    refine ⟨?_, ?_⟩
    · simpa only [ContinuousMap.coe_mk, Complex.add_im, Complex.ofReal_im, add_zero] using (hδ t).1
    · rintro ⟨s, hs⟩
      rw [ha s] at hs
      exact (hδ t).2 ⟨s, add_right_cancel hs⟩
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m14 : Prop := ∀ (n : ℕ) (x : ℕ → ℕ),
  OAI.CircleDomainRigidity.FusionTrajectory.history n (Preorder.frestrictLe n x) =
    PiNat.res (OAI.CircleDomainRigidity.FusionTrajectory.branch x) n
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m14
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
