import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Selection.ExteriorZeroAnchor ===
section
open Set Function Metric
open scoped Topology
namespace CircleDomainRigidity
theorem exists_exterior_in_quotient_neighborhood
    {π : Sphere → Sphere} (hπ : Continuous π) {E : Set Sphere}
    (hE : π OnePoint.infty ∈ interior E) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → π (z : Sphere) ∈ E := by
  let V := π ⁻¹' interior E
  have hV : IsOpen V := isOpen_interior.preimage hπ
  have hinf : OnePoint.infty ∈ V := hE
  have hK : IsCompact (((↑) : ℂ → Sphere) ⁻¹' V)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hinf).mp hV).2
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  refine ⟨R, hR, ?_⟩
  intro z hz
  apply interior_subset
  by_contra h
  exact (not_lt_of_ge hz) (hbound z h)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.AnchoredMeanSourceBound ===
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
 theorem RecursiveMeanOutput.boundary_norm_lt_of_anchor
    {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞} {L : RecursiveCodeLaw base π Flags ω}
    {J : ℂ ≃ₜ ℂ} {ε : ℝ≥0∞}
    {Q : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J) ε}
    {F₀ : ℂ → ℂ} {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain)}
    {c : ℂ} {r : NNReal} {R δ : ℝ} (N : RecursiveMeanOutput hsch Q F₀ hF₀ c r R δ)
    (hanchor : Disjoint base.anchor (((↑) : ℂ → Sphere) '' jordanInterior J))
    {B : ℝ} (hB : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ base.anchor) :
    ∀ z ∈ _root_.frontier (jordanInterior N.exclusion.disk), ‖z‖ < B := by
  apply N.exclusion.boundary_norm_lt
  intro z hz hm
  have hmask : π (z : Sphere) ∈ N.mask := by
    rwa [N.mask_eq] at hm
  exact disjoint_left.mp hanchor (hB z hz) (N.inner hmask)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectableProtrusionMean ===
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
 theorem RecursiveCodeLaw.exists_selectable_protrusion_mean
    {I : Type*} [LinearOrder I] (rank : ℕ → I) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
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
    (hweighted : WeightedPlanarScalarCoarea) (hcollar : SmoothRegularJordanCollars)
    (hselect : BorelPathRelationSelection)
    (Candidates : Set (SelectableMaskedCoordinate base π))
    (label : SelectableMaskedCoordinate base π → ℕ)
    (hflags : ∀ c ∈ Candidates, c.flags ⊆ Flags)
    (hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c))
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} (E : RealTargetEnd A q)
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    (s : S) (hqs : π q = σ s) (htarget : L.data.target = σ s)
    (hp : L.data.target ≠ π OnePoint.infty)
    (hseparated : Disjoint (Metric.closedBall T.center (2 * T.radius))
      (Metric.closedBall (A.center s) (A.radius s)))
    {g : ℂ → ℝ≥0∞}
    (D : ℕ → WeightedCollar base.physicalDomain π base.dust L.data.target g)
    (hnest : ∀ n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀ V ∈ 𝓝 L.data.target, ∃ k : ℕ, ∀ n ≥ k, closure (D n).region ⊆ V)
    (hanchor : Disjoint base.anchor (closure (D 0).region))
    (hfinite : OnePoint.infty ∉ closure (D 0).region)
    (hcontours : ∀ n, L.data.gateContours n = frontier (D n).region)
    (hgates : ∀ n, L.data.gateSets n = Subtype.val ''
      ((quotientNormalizedMap base.domainEquiv A.function) ⁻¹' closure T.openGate))
    (B R : ℝ) (hB : B / 4 < M.radius) (hR : 5 * M.radius < R)
    (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ base.anchor) :
    ∃ c : SelectableMaskedCoordinate base π, c.CompatibleWith Candidates ∧
      Nonempty (MeanCoordinatePresentation hsch base π c.coordinate) ∧
      (c.coordinate.singular : Sphere) = σ s ∧
      ∃ W : MeanExclusionWitness c.coordinate A.function (A.plane_open_embedding hG).1
        (A.center s) ⟨A.radius s, (A.bounds s).2.1⟩ R,
        (∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ < B) ∧
        ((finiteSourceMap A.function (A.plane_open_embedding hG).1,
          A.center s, (⟨A.radius s, (A.bounds s).2.1⟩ : ℝ≥0)), M.radius) ∈
            W.sizedNeighborhood (B / 4) := by
  have hR0 : 0 ≤ R := (mul_nonneg (by norm_num) M.radius_pos.le).trans hR.le
  obtain ⟨δ, _, F₀, hF₀, hEq, K, hevent⟩ := L.eventually_protrusion_mean
    hsch hsep hcoarea hcollar hselect harcs hG hU hdense hdust hπ hclosed hsurj hr he hbad
    hp E T hq s hqs hseparated hR0 D hnest hshrink hanchor hfinite hcontours hgates
  obtain ⟨n, J, hJ, Q, ⟨N⟩⟩ := hevent.exists
  have hbJ : L.data.target ∈ ((↑) : ℂ → Sphere) '' jordanInterior J :=
    hJ ▸ (D n).point_mem_region hsurj hp
  obtain ⟨c, hc, hcomp, hpres, _, _⟩ := N.selectable rank hrank hcoarea hsard hsch hsep
    base hG hU hdense hdust π hπ hclosed hsurj hr hTD hbad Flags hFlags hFlagsB
    C presentation hlevel hweights hmarked hsingular hP hunique ω L hLusin hfiber harcs
    previous hprevious Q hbJ hweighted he Candidates label
    (fun c hc x hx => Or.inl (hflags c hc hx)) hgraphs
  refine ⟨c, hcomp, hpres, ?_, ?_⟩
  · rw [hc, N.singular_eq, htarget]
  · rw [hc]
    let W := N.exclusion.congr_map (hF₁ := (A.plane_open_embedding hG).1) hEq
    have hanti : Antitone (fun n => (D n).region) :=
      antitone_nat_of_succ_le (fun n => subset_closure.trans (hnest n))
    have hNJ : Disjoint base.anchor (((↑) : ℂ → Sphere) '' jordanInterior J) := by
      rw [← hJ]
      exact hanchor.mono_right ((hanti (Nat.zero_le n)).trans subset_closure)
    exact ⟨W, N.boundary_norm_lt_of_anchor hNJ hfar, W.mem_sizedNeighborhood hB hR⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RetargetedCollars ===
section
open Set
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity.WeightedCollar
variable {G B : Set Sphere} {π : Sphere → Sphere} {p q : Sphere} {g : ℂ → ℝ≥0∞}
public def retarget (D : WeightedCollar G π B p g) (h : q = p) : WeightedCollar G π B q g := by
  subst q
  exact D
 theorem region_retarget (D : WeightedCollar G π B p g) (h : q = p) :
    (D.retarget h).region = D.region := by
  subst q
  rfl
end CircleDomainRigidity.WeightedCollar
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionAlternatives ===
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
 theorem exists_protrusion_barrier_or_selectable_mean
    {I : Type*} [LinearOrder I] (rank : ℕ → I) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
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
    (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ D : Set Sphere, IsCompact D → LocallyConnectedSpace D →
      HasSimpleArcsInConnectedOpens D)
    (previous : PriorLevelFamily base.physicalDomain π)
    (hprevious : ∀ i, previous.graph i = (C i).graph)
    (hweighted : WeightedPlanarScalarCoarea) (hcollar : SmoothRegularJordanCollars)
    (hselect : BorelPathRelationSelection)
    (Candidates : Set (SelectableMaskedCoordinate base π))
    (label : SelectableMaskedCoordinate base π → ℕ)
    (hflags : ∀ c ∈ Candidates, c.flags ⊆ Flags)
    (hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c))
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} (E : RealTargetEnd A q)
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    (s : S) (hqs : π q = σ s) (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hseparated : Disjoint (Metric.closedBall T.center (2 * T.radius))
      (Metric.closedBall (A.center s) (A.radius s)))
    {g : ℂ → ℝ≥0∞}
    (D : ℕ → WeightedCollar base.physicalDomain π base.dust (σ s) g)
    (hnest : ∀ n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀ V ∈ 𝓝 (σ s), ∃ k : ℕ, ∀ n ≥ k, closure (D n).region ⊆ V)
    (hanchor : Disjoint base.anchor (closure (D 0).region))
    (hfinite : OnePoint.infty ∉ closure (D 0).region)
    (EStar : Set Sphere) (hE : IsClosed base.anchor) (hEU : base.anchor ⊆ base.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior base.anchor)
    (hinfE : π OnePoint.infty ∈ interior base.anchor)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ base.levels i} ≤ base.levelWeights i x)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C₀ / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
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
    (B R : ℝ) (hB : B / 4 < M.radius) (hR : 5 * M.radius < R)
    (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ base.anchor) :
    (∃ P : CompatibleLevelBarrier base π previous Flags EStar
      (fun n => (D n).region) (quotientNormalizedMap base.domainEquiv A.function) T.closedGate,
      P.controlledSize < ENNReal.ofReal T.selectionThreshold) ∨
    ∃ c : SelectableMaskedCoordinate base π, c.CompatibleWith Candidates ∧
      Nonempty (MeanCoordinatePresentation hsch base π c.coordinate) ∧
      (c.coordinate.singular : Sphere) = σ s ∧
      ∃ W : MeanExclusionWitness c.coordinate A.function (A.plane_open_embedding hG).1
        (A.center s) ⟨A.radius s, (A.bounds s).2.1⟩ R,
        (∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ < B) ∧
        ((finiteSourceMap A.function (A.plane_open_embedding hG).1,
          A.center s, (⟨A.radius s, (A.bounds s).2.1⟩ : ℝ≥0)), M.radius) ∈
            W.sizedNeighborhood (B / 4) := by
  classical
  by_cases hsmall : ∃ P : CompatibleLevelBarrier base π previous Flags EStar
      (fun n => (D n).region) (quotientNormalizedMap base.domainEquiv A.function) T.closedGate,
      P.controlledSize < ENNReal.ofReal T.selectionThreshold
  · exact Or.inl hsmall
  apply Or.inr
  have hinfty : π OnePoint.infty ∉ base.dust := by
    rw [hdust, ← he ⟨_, hinf⟩]
    exact not_not.mpr (base.domainEquiv ⟨_, hinf⟩).property
  have hpB : σ s ∈ base.dust := by
    rw [← hqs, hdust]
    exact hbad q hq
  have hp : σ s ≠ π OnePoint.infty := fun h => hinfty (h ▸ hpB)
  have hlevels : ∀ i, base.levels i = Prod.swap ⁻¹' previous.graph i := by
    intro i
    rw [hlevel, hprevious]
  have hweightsFinite : ∀ i, (∑' x, base.levelWeights i x ^ 2) < ∞ := by
    intro i
    rw [hweights]
    exact (C i).dustWeight_square_sum
  have hunique' : ∀ x ∈ base.dust \ Flags, ∀ i t u,
      (t, x) ∈ base.levels i → (u, x) ∈ base.levels i → t = u := by
    simpa only [hdust] using hunique
  have hno : ∀ P : CompatibleLevelBarrier base π previous Flags EStar
      (fun n => (D n).region) (quotientNormalizedMap base.domainEquiv A.function) T.closedGate,
      ENNReal.ofReal T.selectionThreshold ≤ P.controlledSize := by
    intro P
    exact le_of_not_gt (fun h => hsmall ⟨P, h⟩)
  obtain ⟨L, htarget, _, hcontours, hgates⟩ := exists_gated_recursive_law_of_no_small_barrier
    hweighted hLusin hsard hsch base hU hG
    (by rw [hdust]; exact disjoint_compl_right) π hπ hclosed hsurj hr he
    (by rw [hdust]; exact hU.isClosed_compl) (by simpa only [hdust] using hTD)
    (by rw [hdust, compl_compl]) hdense hinfty
    (by simpa only [hdust] using hbad) hinf EStar hE hEU hEStar hEStarE hinfE
    (σ s) hpB D hnest hshrink hanchor (quotientNormalizedMap base.domainEquiv A.function)
    (quotientNormalizedMap_continuous base.domainEquiv A.function A.conformal.1)
    T.closedGate T.openGate T.closed_closedGate T.open_openGate T.closedGate_subset_openGate
    hfiber harcs previous hlevels hweightsFinite hpoint Flags hFlags
    (by simpa only [hdust] using hFlagsB) hmarked hunique' C₀ hC₀ hderiv
    hstandard hpath ω hω hωsum hdual hlift (ENNReal.ofReal T.selectionThreshold)
    (ENNReal.ofReal_pos.mpr T.selectionThreshold_pos) hno (fun _ => 0)
    (fun _ => inferInstance) (fun _ => by
      change (support (fun _ : Sphere => (0 : ℝ≥0∞))).Countable
      apply countable_empty.mono
      intro x hx
      exact (hx rfl).elim)
  let D' (n : ℕ) := (D n).retarget htarget
  have hregion (n : ℕ) : (D' n).region = (D n).region :=
    (D n).region_retarget htarget
  apply L.exists_selectable_protrusion_mean rank hrank hcoarea hsard hsch hsep
    base hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB
    C presentation hlevel hweights hmarked hsingular hP hunique ω
    hLusin hfiber harcs previous hprevious hweighted hcollar hselect Candidates label hflags hgraphs
    E T hq s hqs htarget (by simpa only [htarget] using hp) hseparated D'
    (by simpa only [hregion] using hnest)
    (by simpa only [hregion, htarget] using hshrink)
    (by simpa only [hregion] using hanchor)
    (by simpa only [hregion] using hfinite)
    (fun n => (congrFun hcontours n).trans (by rw [hregion]))
    (fun n => congrFun hgates n) B R hB hR hfar
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionTestAvailability ===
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
 theorem exists_protrusion_exclusion_test
    {I : Type*} [LinearOrder I] (rank : ℕ → I) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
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
    (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ D : Set Sphere, IsCompact D → LocallyConnectedSpace D →
      HasSimpleArcsInConnectedOpens D)
    (previous : PriorLevelFamily base.physicalDomain π)
    (hprevious : ∀ i, previous.graph i = (C i).graph)
    (hweighted : WeightedPlanarScalarCoarea) (hcollar : SmoothRegularJordanCollars)
    (hselect : BorelPathRelationSelection)
    (Candidates : Set (SelectableMaskedCoordinate base π))
    (label : SelectableMaskedCoordinate base π → ℕ)
    (hflags : ∀ c ∈ Candidates, c.flags ⊆ Flags)
    (hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c))
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} (E : RealTargetEnd A q)
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    (s : S) (hqs : π q = σ s) (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hseparated : Disjoint (Metric.closedBall T.center (2 * T.radius))
      (Metric.closedBall (A.center s) (A.radius s)))
    {g : ℂ → ℝ≥0∞}
    (D : ℕ → WeightedCollar base.physicalDomain π base.dust (σ s) g)
    (hnest : ∀ n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀ V ∈ 𝓝 (σ s), ∃ k : ℕ, ∀ n ≥ k, closure (D n).region ⊆ V)
    (hanchor : Disjoint base.anchor (closure (D 0).region))
    (hfinite : OnePoint.infty ∉ closure (D 0).region)
    (EStar : Set Sphere) (hE : IsClosed base.anchor) (hEU : base.anchor ⊆ base.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior base.anchor)
    (hinfE : π OnePoint.infty ∈ interior base.anchor)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ base.levels i} ≤ base.levelWeights i x)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C₀ / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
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
    (B R : ℝ) (hB : B / 4 < M.radius) (hR : 5 * M.radius < R)
    (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ base.anchor)
    (harea : ExteriorCoefficientAreaTheorem)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor), π (z : Sphere) ∈ EStar)
    (hconn : IsConnected base.physicalDomain)
    (hinfEStar : π OnePoint.infty ∈ interior EStar)
    (B₀ : Set base.dust) (p : B₀) (hp : p.val.val = σ s) :
    ∃ T' : CoordinateExclusionTest hsch base π B₀ (B / 4),
      T'.mark = p ∧ T'.coordinate.CompatibleWith Candidates ∧
      (p, (finiteSourceMap A.function (A.plane_open_embedding hG).1,
        A.center s, (⟨A.radius s, (A.bounds s).2.1⟩ : ℝ≥0)), M.radius) ∈ T'.neighborhood := by
  classical
  have hπG : ∀ z : ℂ, (z : Sphere) ∈ base.physicalDomain →
      π (z : Sphere) ∈ base.quotientDomain := by
    intro z hz
    rw [← he ⟨_, hz⟩]
    exact (base.domainEquiv ⟨_, hz⟩).property
  have hpre : π ⁻¹' base.quotientDomain ⊆ base.physicalDomain := by
    intro z hz
    by_contra hn
    exact hbad z hn hz
  have hBImage : base.dust = π '' base.physicalDomainᶜ := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z, rfl⟩ := hsurj x
      refine ⟨z, ?_, rfl⟩
      intro hz
      have hπz : π z ∈ base.quotientDomain := by
        rw [← he ⟨_, hz⟩]
        exact (base.domainEquiv ⟨_, hz⟩).property
      exact (show π z ∈ base.quotientDomainᶜ from hdust ▸ hx) hπz
    · rintro _ ⟨z, hz, rfl⟩
      exact hdust.symm ▸ hbad z hz
  obtain hreal | hmean := exists_protrusion_barrier_or_selectable_mean rank hrank
    hcoarea hsard hsch hsep base hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad
    Flags hFlags hFlagsB C presentation hlevel hweights hmarked hsingular hP hunique
    ω hω hωsum hLusin hfiber harcs previous hprevious hweighted hcollar hselect
    Candidates label hflags hgraphs E T hq s hqs hinf hseparated D hnest hshrink
    hanchor hfinite EStar hE hEU hEStar hEStarE hinfE hpoint C₀ hC₀ hderiv
    hstandard hpath hdual hlift B R hB hR hfar
  · obtain ⟨P, hsmall⟩ := hreal
    obtain ⟨c, hcomp, W, _, hmem, hmemSized⟩ := P.exists_selectable_exclusion
      hweighted hsch harea hG hconn hU hdense hπ hr he hBImage hπG hpre
      (interior_subset hinfE) p.val T hq
      (fun n => (D n).isOpen_region hπ hclosed hsurj hr)
      (fun n => by rw [hqs]; exact (D n).point_mem_region hsurj (by
        intro hi
        have hx : σ s ∈ base.dust := hp ▸ p.val.property
        have hπi : π OnePoint.infty ∈ base.quotientDomain := hEU (interior_subset hinfE)
        exact (show σ s ∈ base.quotientDomainᶜ from hdust ▸ hx) (hi ▸ hπi)))
      hzero (fun z hz => quotientNormalizedMap_physical base.domainEquiv π he A.function z hz)
      (Subset.refl _) (ENNReal.toReal_lt_of_lt_ofReal hsmall) hinfEStar
      Candidates label hflags hgraphs
    exact ⟨⟨p, c, Sum.inl W⟩, rfl, hcomp, rfl, hmemSized _ _⟩
  · obtain ⟨c, hcomp, ⟨P⟩, hsing, W, hbound, hmem⟩ := hmean
    let W' : MeanExclusionTest hsch base π c.coordinate p.val (B / 4) := {
      presentation := P
      function := A.function
      continuousOn := (A.plane_open_embedding hG).1
      center := A.center s
      radius := ⟨A.radius s, (A.bounds s).2.1⟩
      budgetRadius := R
      witness := W
      singular := Subtype.ext (hsing.trans hp.symm)
      source_bound := fun z hz => by have h := hbound z hz; linarith }
    exact ⟨⟨p, c, Sum.inr W'⟩, rfl, hcomp, rfl, hmem⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RankedSelectedLevels ===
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
 public def selectedCoordinateEnumeration : ℕ ≃ ℕ ⊕ₗ ℕ :=
  Equiv.natSumNatEquivNat.symm.trans toLex
 omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem ranked_compatibility_of_ordered_family
    {L : Type*} [LinearOrder L] (rank : ℕ → L)
    (D : L → Set (Sphere × UnitAddCircle)) (F : Set Sphere)
    (H : ℕ → Set (UnitAddCircle × Sphere))
    (hH : ∀ i, H i = Prod.swap ⁻¹' D (rank i))
    (hcompat : ∀ (j : L) (n : ℕ) (labels : Fin n → L), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure F (D j) D labels) = 0) :
    RankedLevelNullCompatibility rank H F := by
  have hrel : levelRelation H = fun i => D (rank i) := by
    funext i
    ext p
    rw [levelRelation, hH i]
    rfl
  intro j n labels hlt
  rw [hrel]
  have h := hcompat (rank j) n (rank ∘ labels) hlt
  rw [UngatedRealTest.freeComponentFailure_congr_selected F (D (rank j)) D
    (fun i => D (rank i)) (rank ∘ labels) labels (fun _ => rfl)] at h
  simpa only [MeasureTheory.volume_pi] using h
 theorem selected_pathData_ranked_compatibility
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {L : Type*} [LinearOrder L] (rank : ℕ → L)
    (D : L → SelectableMaskedCoordinate d π)
    (hcompat : ∀ (j : L) (n : ℕ) (labels : Fin n → L), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
          (fun k => (D k).coordinate.graph) labels) = 0) :
    RankedLevelNullCompatibility rank
      (SelectableMaskedCoordinate.pathData (D ∘ rank)).levels (d.dust \ ⋃ k, (D k).flags) :=
  ranked_compatibility_of_ordered_family rank (fun k => (D k).coordinate.graph) _ _
    (fun _ => rfl) hcompat
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ReanchoredSelection ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace SelectableMaskedCoordinate
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
 public def reanchor (c : SelectableMaskedCoordinate d π) (E : Set Sphere) :
    SelectableMaskedCoordinate { d with anchor := E } π where
  coordinate := c.coordinate
  flags := c.flags
  flags_countable := c.flags_countable
  flags_dust := c.flags_dust
  weight_support := c.weight_support
  singular_marked := c.singular_marked
  domain_unique := c.domain_unique
  weighted := c.weighted
 theorem reanchor_reverse (c : SelectableMaskedCoordinate d π) (E : Set Sphere) :
    (c.reanchor E).reanchor d.anchor = c := by
  cases c
  rfl
 theorem CompatibleWith.reanchor {c : SelectableMaskedCoordinate d π}
    {A : Set (SelectableMaskedCoordinate d π)} (hc : c.CompatibleWith A) (E : Set Sphere) :
    (c.reanchor E).CompatibleWith ((fun a => a.reanchor E) '' A) := by
  constructor
  · rintro a ⟨b, hb, rfl⟩
    exact hc.1 b hb
  · intro n q hq
    choose a ha heq using hq
    have hgraphs : (fun i => (q i).coordinate.graph) =
        (fun i => (a i).coordinate.graph) := by
      funext i
      rw [← heq i]
      rfl
    change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (d.dust \ c.flags) c.coordinate.graph
        (fun i => (q i).coordinate.graph) id) = 0
    rw [hgraphs]
    exact hc.2 n a ha
 theorem reanchor_injective (E : Set Sphere) :
    Injective (fun c : SelectableMaskedCoordinate d π => c.reanchor E) := by
  intro c c' heq
  have h := congrArg (fun a => a.reanchor d.anchor) heq
  simpa only [reanchor_reverse] using h
end SelectableMaskedCoordinate
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ReanchoredExclusions ===
section
open Set Function MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {C : MaskedCoordinateData base.physicalDomain base.quotientDomain π
    (fun x : base.dust => x.val)}
 public def RealExclusionWitness.reanchor (W : RealExclusionWitness base π C) (E : Set Sphere) :
    RealExclusionWitness {base with anchor := E} π C where
  presentation := W.presentation.rebase (e := {base with anchor := E}) rfl rfl rfl
  weight := W.weight
  weight_finite := W.weight_finite
  band_bound := W.band_bound
  radius := W.radius
  neighborhood := W.neighborhood
  isOpen_neighborhood := W.isOpen_neighborhood
  excludes := W.excludes
 public def MeanExclusionTest.reanchor {hsch : PlanarSchoenflies} {p : base.dust} {B : ℝ}
    (W : MeanExclusionTest hsch base π C p B) (E : Set Sphere) :
    MeanExclusionTest hsch {base with anchor := E} π C p B where
  presentation := W.presentation.rebase (e := {base with anchor := E}) rfl rfl rfl
  function := W.function
  continuousOn := W.continuousOn
  center := W.center
  radius := W.radius
  budgetRadius := W.budgetRadius
  witness := W.witness
  singular := W.singular
  source_bound := W.source_bound
namespace CoordinateExclusionTest
variable {hsch : PlanarSchoenflies} {B₀ : Set base.dust} {B : ℝ}
public def reanchor (T : CoordinateExclusionTest hsch base π B₀ B) (E : Set Sphere) :
    CoordinateExclusionTest hsch {base with anchor := E} π B₀ B where
  mark := T.mark
  coordinate := T.coordinate.reanchor E
  witness := T.witness.map (fun W => W.reanchor E) (fun W => W.reanchor E)
 theorem neighborhood_reanchor (T : CoordinateExclusionTest hsch base π B₀ B) (E : Set Sphere) :
    (T.reanchor E).neighborhood = T.neighborhood := by
  rcases T with ⟨p, c, W⟩
  cases W <;> rfl
 theorem reanchor_compatible {E : Set Sphere}
    (T : CoordinateExclusionTest hsch {base with anchor := E} π B₀ B)
    {A : Set (SelectableMaskedCoordinate base π)}
    (hT : T.coordinate.CompatibleWith ((fun c => c.reanchor E) '' A)) :
    (T.reanchor base.anchor).coordinate.CompatibleWith A := by
  apply (hT.reanchor base.anchor).mono
  intro c hc
  exact ⟨c.reanchor E, ⟨c, hc, rfl⟩, c.reanchor_reverse E⟩
end CoordinateExclusionTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RelevelledSelection ===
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
namespace SelectableMaskedCoordinate
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
 public def withLevels (c : SelectableMaskedCoordinate d π) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    SelectableMaskedCoordinate { d with levels := H, levelWeights := w } π where
  coordinate := c.coordinate
  flags := c.flags
  flags_countable := c.flags_countable
  flags_dust := c.flags_dust
  weight_support := c.weight_support
  singular_marked := c.singular_marked
  domain_unique := c.domain_unique
  weighted := c.weighted
 theorem withLevels_reverse (c : SelectableMaskedCoordinate d π) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    (c.withLevels H w).withLevels d.levels d.levelWeights = c := by
  cases c
  rfl
 theorem CompatibleWith.withLevels {c : SelectableMaskedCoordinate d π}
    {A : Set (SelectableMaskedCoordinate d π)} (hc : c.CompatibleWith A) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    (c.withLevels H w).CompatibleWith ((fun a => a.withLevels H w) '' A) := by
  constructor
  · rintro a ⟨b, hb, rfl⟩
    exact hc.1 b hb
  · intro n q hq
    choose a ha heq using hq
    have hgraphs : (fun i => (q i).coordinate.graph) =
        (fun i => (a i).coordinate.graph) := by
      funext i
      rw [← heq i]
      rfl
    change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (d.dust \ c.flags) c.coordinate.graph
        (fun i => (q i).coordinate.graph) id) = 0
    rw [hgraphs]
    exact hc.2 n a ha
 theorem withLevels_injective (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    Injective (fun c : SelectableMaskedCoordinate d π => c.withLevels H w) := by
  intro c c' heq
  have h := congrArg (fun a => a.withLevels d.levels d.levelWeights) heq
  simpa only [withLevels_reverse] using h
end SelectableMaskedCoordinate
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RelevelledExclusions ===
section
open Set Function MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {C : MaskedCoordinateData base.physicalDomain base.quotientDomain π
    (fun x : base.dust => x.val)}
 public def RealExclusionWitness.withLevels (W : RealExclusionWitness base π C) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    RealExclusionWitness {base with levels := H, levelWeights := w} π C where
  presentation := W.presentation.rebase (e := {base with levels := H, levelWeights := w}) rfl rfl rfl
  weight := W.weight
  weight_finite := W.weight_finite
  band_bound := W.band_bound
  radius := W.radius
  neighborhood := W.neighborhood
  isOpen_neighborhood := W.isOpen_neighborhood
  excludes := W.excludes
 public def MeanExclusionTest.withLevels {hsch : PlanarSchoenflies} {p : base.dust} {B : ℝ}
    (W : MeanExclusionTest hsch base π C p B) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    MeanExclusionTest hsch {base with levels := H, levelWeights := w} π C p B where
  presentation := W.presentation.rebase (e := {base with levels := H, levelWeights := w}) rfl rfl rfl
  function := W.function
  continuousOn := W.continuousOn
  center := W.center
  radius := W.radius
  budgetRadius := W.budgetRadius
  witness := W.witness
  singular := W.singular
  source_bound := W.source_bound
namespace CoordinateExclusionTest
variable {hsch : PlanarSchoenflies} {B₀ : Set base.dust} {B : ℝ}
public def withLevels (T : CoordinateExclusionTest hsch base π B₀ B) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    CoordinateExclusionTest hsch {base with levels := H, levelWeights := w} π B₀ B where
  mark := T.mark
  coordinate := T.coordinate.withLevels H w
  witness := T.witness.map (fun W => W.withLevels H w) (fun W => W.withLevels H w)
 theorem neighborhood_withLevels (T : CoordinateExclusionTest hsch base π B₀ B) (H : ℕ → Set (UnitAddCircle × Sphere)) (w : ℕ → Sphere → ℝ≥0∞) :
    (T.withLevels H w).neighborhood = T.neighborhood := by
  rcases T with ⟨p, c, W⟩
  cases W <;> rfl
 theorem withLevels_compatible {H : ℕ → Set (UnitAddCircle × Sphere)} {w : ℕ → Sphere → ℝ≥0∞}
    (T : CoordinateExclusionTest hsch {base with levels := H, levelWeights := w} π B₀ B)
    {A : Set (SelectableMaskedCoordinate base π)}
    (hT : T.coordinate.CompatibleWith ((fun c => c.withLevels H w) '' A)) :
    (T.withLevels base.levels base.levelWeights).coordinate.CompatibleWith A := by
  apply (hT.withLevels base.levels base.levelWeights).mono
  intro c hc
  exact ⟨c.withLevels H w, ⟨c, hc, rfl⟩, c.withLevels_reverse H w⟩
end CoordinateExclusionTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.OrderedProtrusionAvailability ===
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
 theorem exists_ordered_protrusion_test
    (hcoarea : PlanarLipschitzFiberCoarea) (hweighted : WeightedPlanarScalarCoarea)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (harea : ExteriorCoefficientAreaTheorem)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hU : IsOpen base.quotientDomain) (hdense : Dense base.quotientDomain)
    (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ K : Set Sphere, IsCompact K → LocallyConnectedSpace K →
      HasSimpleArcsInConnectedOpens K)
    {I : Type*} [LinearOrder I] [Countable I] (rank : ℕ ≃ I)
    (D : I → SelectableMaskedCoordinate base π)
    (pres : ∀ i, SelectedLevelPresentation hsch base π (D i).coordinate)
    (hcompat : ∀ (j : I) (n : ℕ) (labels : Fin n → I), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (base.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
          (fun k => (D k).coordinate.graph) labels) = 0)
    (E₀ : Set Sphere) (hE₀ : IsCompact E₀) (hE₀U : E₀ ⊆ base.quotientDomain)
    (B : ℝ) (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ E₀)
    (B₀ : Set base.dust) (p : B₀) (hpfinite : p.val.val ≠ OnePoint.infty)
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} (E : RealTargetEnd A q)
    (hq : q ∈ base.physicalDomainᶜ) (s : S) (hqs : π q = σ s) (hp : p.val.val = σ s)
    (hne : E.plane ≠ Metric.closedBall (A.center s) (A.radius s))
    (hB : B / 4 < M.radius)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C₀ / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (J : Set ℕ) [PolishSpace J] (b : J → Sphere) (c : J → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere J))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (J : Set ℕ) [PolishSpace J] (b : J → Sphere) (c : J → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere J)) :
    ∃ T : CoordinateExclusionTest hsch base π B₀ (B / 4),
      T.mark = p ∧ T.coordinate.CompatibleWith (range D) ∧
      (p, (finiteSourceMap A.function (A.plane_open_embedding hG).1,
        A.center s, (⟨A.radius s, (A.bounds s).2.1⟩ : ℝ≥0)), M.radius) ∈ T.neighborhood := by
  classical
  obtain ⟨T, hseparated⟩ := E.exists_local_test_geometry hG hr hq hqs hne
  obtain ⟨EStar, Anchor, hEstar, hAnchor, hEA, hAU, hE₀E, hinftyE, hzero⟩ :=
    T.exists_endpoint_anchors_retaining hU hπ base.domainEquiv he E₀ hE₀ hE₀U
  let code : PathCodeData Sphere Sphere :=
    { SelectableMaskedCoordinate.pathData (D ∘ rank) with anchor := Anchor }
  let H := code.levels
  let w := code.levelWeights
  let C (n : ℕ) := (D (rank n)).coordinate
  let previous : PriorLevelFamily code.physicalDomain π :=
    SelectableMaskedCoordinate.priorLevels (d := base) (D ∘ rank)
  let Flags : Set Sphere := ⋃ i, (D i).flags
  have hFlags : Flags.Countable := countable_iUnion (fun i => (D i).flags_countable)
  have hFlagsB : Flags ⊆ base.quotientDomainᶜ := by
    rintro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hdust ▸ (D i).flags_dust hi
  have hinfty : π OnePoint.infty ∉ base.dust := by
    rw [hdust, ← he ⟨_, hinf⟩]
    exact not_not.mpr (base.domainEquiv ⟨_, hinf⟩).property
  obtain ⟨collars, hnest, hshrink, hanchor, hfinite⟩ :=
    exists_anchored_shrinking_weighted_collars hweighted hsard hsch
      base.physicalDomain base.quotientDomain base.dust Anchor π hπ hclosed hsurj hr
      (by rw [hdust]; exact hU.isClosed_compl) (by simpa only [hdust] using hTD)
      (by rw [hdust]; exact disjoint_compl_right) (by simpa only [hdust] using hbad)
      hAnchor hAU hinfty (hp ▸ p.val.property) (hp ▸ hpfinite)
  let Candidates : Set (SelectableMaskedCoordinate code π) :=
    (fun c => c.withLevels H w) '' ((fun c => c.reanchor Anchor) '' range D)
  have hindex : ∀ c ∈ Candidates, ∃ n, c.coordinate.graph = previous.graph n := by
    rintro c ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    refine ⟨rank.symm i, ?_⟩
    change (D i).coordinate.graph = (D (rank (rank.symm i))).coordinate.graph
    rw [rank.apply_symm_apply]
  let label (c : SelectableMaskedCoordinate code π) : ℕ :=
    if hc : c ∈ Candidates then Classical.choose (hindex c hc) else 0
  have hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c) := by
    intro c hc
    dsimp only [label]
    rw [dif_pos hc]
    exact Classical.choose_spec (hindex c hc)
  have hflags : ∀ c ∈ Candidates, c.flags ⊆ Flags := by
    rintro c ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩ x hx
    exact mem_iUnion.mpr ⟨i, hx⟩
  have hmarked : ∀ n, support (code.levelWeights n) ⊆ Flags := by
    intro n x hx
    exact mem_iUnion.mpr ⟨rank n, (D (rank n)).weight_support hx⟩
  have hunique : ∀ x ∈ base.quotientDomainᶜ \ Flags, ∀ i a b,
      (a, x) ∈ code.levels i → (b, x) ∈ code.levels i → a = b := by
    intro x hx i a b ha hb
    apply (C i).unique_of_dustWeight_eq_zero (hdust.symm ▸ hx.1) _ ha hb
    by_contra hw
    exact hx.2 (hmarked i hw)
  have hP : RankedLevelNullCompatibility rank code.levels (base.quotientDomainᶜ \ Flags) := by
    simpa only [code, Flags, hdust] using selected_pathData_ranked_compatibility rank D hcompat
  obtain ⟨X, hXp, hXcomp, hXmem⟩ := exists_protrusion_exclusion_test rank rank.injective
    hcoarea hsard hsch hsep code hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad
    Flags hFlags hFlagsB C (fun n => (pres (rank n)).rebase (e := code) rfl rfl rfl)
    (fun _ => rfl) (fun _ => rfl) hmarked
    (fun n => mem_iUnion.mpr ⟨rank n, (D (rank n)).singular_marked⟩) hP hunique
    ω hω hωsum hLusin hfiber harcs previous (fun _ => rfl) hweighted hcollar hselect
    Candidates label hflags hgraphs E T hq s hqs hinf hseparated collars hnest hshrink
    hanchor hfinite EStar hAnchor hAU hEstar hEA
    (hEA (interior_subset hinftyE))
    (SelectableMaskedCoordinate.point_bound (D ∘ rank) (by rw [hdust, compl_compl]))
    C₀ hC₀ hderiv hstandard hpath hdual hlift B (10 * M.radius) hB
    (by linarith [M.radius_pos])
    (fun z hz => interior_subset (hEA (interior_subset (hE₀E (hfar z hz)))))
    harea hzero hconn hinftyE B₀ p hp
  let Y := X.withLevels base.levels base.levelWeights
  have hYcomp : Y.coordinate.CompatibleWith ((fun c => c.reanchor Anchor) '' range D) :=
    X.withLevels_compatible (base := {base with anchor := Anchor}) hXcomp
  let Z : CoordinateExclusionTest hsch base π B₀ (B / 4) := Y.reanchor base.anchor
  refine ⟨Z, hXp, Y.reanchor_compatible (base := base) hYcomp, ?_⟩
  have hZY : Z.neighborhood = Y.neighborhood := Y.neighborhood_reanchor base.anchor
  have hYX : Y.neighborhood = X.neighborhood :=
    X.neighborhood_withLevels base.levels base.levelWeights
  exact hZY.symm ▸ (hYX.symm ▸ hXmem)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedExclusionUnion ===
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
 theorem selected_limit_avoids_test_union
    {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
    {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
    {π : Sphere → Sphere}
    {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
    {hB : base.dust = π '' base.physicalDomainᶜ}
    (seed : ℕ → SelectableMaskedCoordinate base π)
    (seedPresentation : ∀ n, RealCoordinatePresentation base π (seed n).coordinate)
    {B₀ : Set base.dust} {B : ℝ}
    (S : ℕ → Set (CoordinateExclusionTest hsch base π B₀ B))
    (q : ℕ → Option (CoordinateExclusionTest hsch base π B₀ B))
    (hpref : ∀ n c, c ∈ S n ↔ ∃ k < n, q k = some c)
    (F : SelectedMixedModels hsch base hU hdense π he hB
      (orderedSelectedCoordinates seed CoordinateExclusionTest.coordinate q)
      (orderedSelectedPresentations seed seedPresentation CoordinateExclusionTest.coordinate
        CoordinateExclusionTest.presentation q) B₀)
    (A : AssignedMixedModelLimit F.model)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen base.physicalDomain) (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hπ : Continuous π) (hclosed : IsClosedMap π) :
    ∀ p : B₀,
      (p, (finiteSourceMap A.function A.continuousOn,
        A.center ⟨p.val, F.mandatory p.property⟩,
        (⟨A.radius ⟨p.val, F.mandatory p.property⟩, (A.bounds _).2.1⟩ : ℝ≥0)),
          F.model.real.radius) ∉ ⋃ t ∈ ⋃ n, S n, t.neighborhood := by
  intro p hx
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht
  obtain ⟨k, _, hk⟩ := (hpref n t).mp hn
  have hp : p = t.mark := (mem_singleton_iff.mp hx.1)
  subst p
  apply t.excludes_retained F A hgreen harea hG hinf hπ hclosed (Sum.inrₗ k) _ _ hx
  · simp only [orderedSelectedCoordinates, ofLex_toLex, hk, Option.elim_some]
  · exact orderedSelectedPresentations_some seed seedPresentation
      CoordinateExclusionTest.coordinate CoordinateExclusionTest.presentation q k t hk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedMarkedEndEquality ===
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
 theorem selected_marked_end_eq_disk
    (hcoarea : PlanarLipschitzFiberCoarea) (hweighted : WeightedPlanarScalarCoarea)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hU : IsOpen base.quotientDomain) (hdense : Dense base.quotientDomain)
    (hdust : base.dust = base.quotientDomainᶜ) (hinftyU : OnePoint.infty ∈ base.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hBimage : base.dust = π '' base.physicalDomainᶜ)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ K : Set Sphere, IsCompact K → LocallyConnectedSpace K →
      HasSimpleArcsInConnectedOpens K)
    (E₀ : Set Sphere) (hE₀ : IsCompact E₀) (hE₀U : E₀ ⊆ base.quotientDomain)
    (B : ℝ) (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ E₀)
    (B₀ : Set base.dust)
    (seed : ℕ → SelectableMaskedCoordinate base π)
    (seedPresentation : ∀ n, RealCoordinatePresentation base π (seed n).coordinate)
    (S : ℕ → Set (CoordinateExclusionTest hsch base π B₀ (B / 4)))
    (q : ℕ → Option (CoordinateExclusionTest hsch base π B₀ (B / 4)))
    (hpref : ∀ n c, c ∈ S n ↔ ∃ k < n, q k = some c)
    (hcover : ∀ t, seededMaskedAllowed seed CoordinateExclusionTest.coordinate (⋃ n, S n) t →
      t.neighborhood ⊆ ⋃ t ∈ ⋃ n, S n, t.neighborhood)
    (hcompat : let D := orderedSelectedCoordinates seed CoordinateExclusionTest.coordinate q
      ∀ (j : ℕ ⊕ₗ ℕ) (n : ℕ) (labels : Fin n → ℕ ⊕ₗ ℕ), (∀ i, labels i < j) →
        (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (base.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
            (fun k => (D k).coordinate.graph) labels) = 0)
    (F : SelectedMixedModels hsch base hU hdense π he hBimage
      (orderedSelectedCoordinates seed CoordinateExclusionTest.coordinate q)
      (orderedSelectedPresentations seed seedPresentation CoordinateExclusionTest.coordinate
        CoordinateExclusionTest.presentation q) B₀)
    (A : AssignedMixedModelLimit F.model) (hB : B / 4 < F.model.real.radius)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C₀ / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (J : Set ℕ) [PolishSpace J] (b : J → Sphere) (c : J → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere J))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (J : Set ℕ) [PolishSpace J] (b : J → Sphere) (c : J → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere J)) :
    ∀ (p : B₀) (x : Sphere), x ∈ base.physicalDomainᶜ → π x = p.val.val →
      ∀ E : RealTargetEnd A.toReal x,
        E.plane = Metric.closedBall (A.center ⟨p.val, F.mandatory p.property⟩)
          (A.radius ⟨p.val, F.mandatory p.property⟩) := by
  classical
  let : Countable (ℕ ⊕ₗ ℕ) := Function.Injective.countable
    (show Injective (ofLex : (ℕ ⊕ₗ ℕ) → ℕ ⊕ ℕ) from fun _ _ h => by
      simpa only [toLex_ofLex] using congrArg toLex h)
  intro p x hx hxp E
  by_contra hne
  have hpfinite : p.val.val ≠ OnePoint.infty := by
    intro hp
    have hd : p.val.val ∈ base.quotientDomainᶜ := hdust ▸ p.val.property
    exact hd (hp ▸ hinftyU)
  obtain ⟨T, _, hT, hmem⟩ := exists_ordered_protrusion_test hcoarea hweighted hLusin
    hsard hsch hsep hcollar hselect harea base hG hconn hU hdense hdust π hπ hclosed
    hsurj hr he hTD hbad hinf hfiber harcs selectedCoordinateEnumeration
    (orderedSelectedCoordinates seed CoordinateExclusionTest.coordinate q)
    (orderedSelectedPresentations seed seedPresentation CoordinateExclusionTest.coordinate
      CoordinateExclusionTest.presentation q) hcompat E₀ hE₀ hE₀U B hfar B₀ p hpfinite
    E hx ⟨p.val, F.mandatory p.property⟩ hxp rfl hne hB C₀ hC₀ hderiv hstandard hpath
    ω hω hωsum hdual hlift
  exact selected_limit_avoids_test_union seed seedPresentation S q hpref F A
    hgreen harea hG hinf hπ hclosed p
    (hcover T (seeded_allowed_of_ordered_compatible seed CoordinateExclusionTest.coordinate
      S q hpref T hT) hmem)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealAnchoredBarriers ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd L q)
theorem exists_positive_level_in_source_open
    {W : Set Sphere} (hW : IsOpen W) (hCW : connectedComponentIn Gᶜ q ⊆ W) :
    ∃ n, 0 < n ∧ closedTerminalCap ((L.cores n).disk (E.address n)) ⊆ W := by
  obtain ⟨n, hn⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap _).isClosed) E.source_cap_antitone hW
    (E.source ▸ hCW)
  exact ⟨n + 1, Nat.succ_pos _, (E.source_cap_antitone (Nat.le_succ n)).trans hn⟩
theorem target_eq_singleton_of_small_anchored_plateaus
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hconn : IsConnected G) (hε : Tendsto ε atTop (𝓝 0))
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (A : SmoothJordanCore G) (j : Fin A.count)
    (hCA : connectedComponentIn Gᶜ q ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j))
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ (l : ℕ) (U : Set Sphere),
      IsOpen U ∧ π q ∈ U ∧ (∀ x ∈ U ∩ d.source, d.coordinate l x = 1) ∧
      (∀ z ∈ frontier (jordanInterior (A.disk j)),
        d.physical l (Complex.equivRealProdCLM z) = 0) ∧
      Real.sqrt (∫ x in realChartDomain G,
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) < δ) :
    connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point = {E.point} := by
  have hinf : OnePoint.infty ∈ G := M.core_source 0 (M.plane_core 0 (Or.inr rfl))
  obtain ⟨J, _, _, hJ, hJs⟩ := exists_matched_image_core hsch hG hconn hinf
    L.conformal.1 L.conformal.bijOn.injOn (by simp) A
  choose labels U hU hqU hOne hZero hsize using fun k => hsmall (modelError k) (modelError_pos k)
  have hlevels (k : ℕ) : ∃ n, 0 < n ∧
      closedTerminalCap ((L.cores n).disk (E.address n)) ⊆
        (π ⁻¹' U k) ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk j)) := by
    apply E.exists_positive_level_in_source_open
      ((hU k).preimage hπ |>.inter (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen _)))
    intro x hx
    refine ⟨?_, hCA hx⟩
    change π x ∈ U k
    rw [← (hr q x).mpr (Or.inr ⟨hq, hx⟩)]
    exact hqU k
  choose levels hpos hcap using hlevels
  have hone (k : ℕ) : ∀ z ∈ frontier (jordanInterior ((L.cores (levels k)).disk (E.address (levels k)))),
      d.physical (labels k) (Complex.equivRealProdCLM z) = 1 := by
    intro z hz
    have hzG := (L.cores (levels k)).boundary_subset_domain (E.address (levels k)) ⟨z, hz, rfl⟩
    rw [d.pullback _ z hzG]
    exact hOne k (π z) ⟨(hcap k ⟨z, frontier_subset_closure hz, rfl⟩).1, d.source_map z hzG⟩
  have hnested (k : ℕ) : closure (jordanInterior (L.contours (levels k) (E.address (levels k)))) ⊆
      jordanInterior (J j) := by
    have ht := (matched_jordan_disk_subset_iff L.conformal.bijOn.injOn
      (A.disk j) ((L.cores (levels k)).disk (E.address (levels k)))
      (J j) (L.contours (levels k) (E.address (levels k)))
      ((L.cores (levels k)).boundary_subset_domain (E.address (levels k)))
      (L.boundary (levels k) (E.address (levels k))) (hJs j)).mp
        ((hcap k).trans inter_subset_right)
    intro z hz
    exact OnePoint.coe_injective.mem_set_image.mp (ht ⟨z, hz, rfl⟩)
  let B (k : ℕ) : RetainedRealBarrier d L.function (labels k) := {
    inner := L.cores (levels k), outer := A,
    inner_index := E.address (levels k), outer_index := j,
    value_one := hone k, value_zero := hZero k,
    target_inner := L.contours (levels k) (E.address (levels k)), target_outer := J j,
    inner_image := L.boundary (levels k) (E.address (levels k)), outer_image := hJ j,
    inner_side := L.side (levels k) (E.address (levels k)), outer_side := hJs j,
    nested := hnested k }
  obtain ⟨R, _, hR⟩ := (isCompact_closure_jordanInterior (J j)).isBounded.exists_pos_norm_lt
  have hF : ContinuousOn L.function (((↑) : ℂ → Sphere) ⁻¹' G) := by
    intro z hz
    have h := continuousAt_finite_part_of_conformalAt (L.conformal.1 _ hz)
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using h.continuousWithinAt
  apply E.target_eq_singleton_of_plane_subsingleton
  apply M.subsingleton_of_vanishing_barriers (L := max (3 * M.radius) R)
    hsard hsch harea hG hε L.subsequence L.strict.tendsto_atTop
    L.function hF L.converges labels B E.plane_compact E.plane_connected
    (fun k => E.plane_inside (levels k)) (le_max_left _ _) ?_ ?_
  · intro k z hz
    rw [mem_ball, dist_zero_right]
    exact (hR z hz).trans_le (le_max_right _ _)
  · exact squeeze_zero (fun k => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun k => (hsize k).le) modelError_tendsto
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedRealCollapse ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M} {q : Sphere}
theorem target_eq_singleton_of_small_anchored_coordinates
    (E : RealTargetEnd L q)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hconn : IsConnected G) (hε : Tendsto ε atTop (𝓝 0))
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (A : SmoothJordanCore G) (j : Fin A.count)
    (hCA : connectedComponentIn Gᶜ q ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j))
    (EStar : Set Sphere)
    (hzero : ∀ z ∈ frontier (jordanInterior (A.disk j)), π (z : Sphere) ∈ EStar)
    (hsmall : SmallAnchoredPlateaus d EStar (π q)) :
    connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point = {E.point} := by
  apply E.target_eq_singleton_of_small_anchored_plateaus hsard hsch harea
    hG hconn hε hπ hr hq A j hCA
  intro δ hδ
  obtain ⟨i, U, hU, hpU, hone, hz, hnorm⟩ := hsmall δ hδ
  refine ⟨i, U, hU, hpU, hone, ?_, hnorm⟩
  intro z hza
  rw [d.pullback i z (A.boundary_subset_domain j ⟨z, hza, rfl⟩)]
  exact hz _ (hzero z hza)
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedSmallTests ===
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
 theorem small_anchored_of_retained_tests_at
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (EStar : Set Sphere) (A : Set (GradedRealTest base π EStar))
    (hpresentation : ∀ b ∈ A, ∃ (l : L)
      (R : RealCoordinatePresentation base π (D l).coordinate),
        presentation l = Sum.inl R ∧ R.coordinate = b.coordinate)
    (p : Sphere) (hcover : ∀ k, ∃ b ∈ A, b.grade = k ∧ p ∈ b.region) :
    SmallAnchoredPlateaus F.realCoordinates EStar p := by
  intro δ hδ
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ)).exists
  obtain ⟨b, hb, hbk, hpb⟩ := hcover k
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


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RoundOuterCore ===
section
open Set Function Filter Metric
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def roundOuterJordan (R : ℝ) (hR : 0 < R) : ℂ ≃ₜ ℂ :=
  dilatedJordan (Homeomorph.refl ℂ) R hR
theorem roundOuterJordan_interior (R : ℝ) (hR : 0 < R) :
    jordanInterior (roundOuterJordan R hR) = ball 0 R := by
  simpa only [roundOuterJordan, Homeomorph.refl_apply, id_eq, image_id'] using
    jordanInterior_dilated (Homeomorph.refl ℂ) hR
public abbrev roundOuterCore {G : Set Sphere} (R : ℝ) (hR : 0 < R)
    (hRG : (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G) : SmoothJordanCore G where
  count := 1
  disk := fun _ => roundOuterJordan R hR
  curve := fun _ t => (R : ℂ) * (t : ℂ)
  disjoint := fun i j hij => (hij (Subsingleton.elim _ _)).elim
  subset_domain := by
    simpa only [closedJordanCore, roundOuterJordan_interior, iUnion_const] using hRG
  smooth := fun _ => by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
    have hlin : ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) ∞ (fun z : ℂ => (R : ℂ) * z) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact hlin.comp contMDiff_coe_sphere
  embedding := fun _ =>
    (roundOuterJordan R hR).isEmbedding.comp (show Topology.IsEmbedding ((↑) : Circle → ℂ) from
      Topology.IsEmbedding.subtypeVal)
  boundary := fun _ => by
    rw [frontier_jordanInterior]
    change (roundOuterJordan R hR) '' sphere 0 1 = range (fun t : Circle => roundOuterJordan R hR t)
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
namespace FiniteTransfer.RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
theorem outer_region_subset_source :
    (((↑) : ℂ → Sphere) '' ball 0 (2 * M.radius))ᶜ ⊆ G :=
  (compl_subset_compl.mpr (image_mono (ball_subset_ball (by linarith [M.radius_pos])))).trans
    ((M.exterior_core 0).trans (M.core_source 0))
public abbrev outerCore : SmoothJordanCore G :=
  roundOuterCore (2 * M.radius) (mul_pos (by norm_num) M.radius_pos) M.outer_region_subset_source
theorem outerCore_interior : jordanInterior (M.outerCore.disk 0) = ball 0 (2 * M.radius) :=
  roundOuterJordan_interior (2 * M.radius) (mul_pos (by norm_num) M.radius_pos)
theorem component_inside_outerCore (q : Sphere) :
    connectedComponentIn Gᶜ q ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (M.outerCore.disk 0) := by
  rw [M.outerCore_interior]
  intro p hp
  have hpG := connectedComponentIn_subset Gᶜ q hp
  have hpball : p ∈ ((↑) : ℂ → Sphere) '' ball 0 M.radius := by
    by_contra h
    exact hpG (M.core_source 0 (M.exterior_core 0 h))
  exact (image_mono (ball_subset_ball (by linarith [M.radius_pos]))) hpball
end FiniteTransfer.RealModelExhaustion
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SelectedCircleDomain ===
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
 theorem selected_limit_isCircleDomain
    (hcoarea : PlanarLipschitzFiberCoarea) (hweighted : WeightedPlanarScalarCoarea)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hU : IsOpen base.quotientDomain) (hdense : Dense base.quotientDomain)
    (hdust : base.dust = base.quotientDomainᶜ) (hinftyU : OnePoint.infty ∈ base.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hBimage : base.dust = π '' base.physicalDomainᶜ)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ K : Set Sphere, IsCompact K → LocallyConnectedSpace K →
      HasSimpleArcsInConnectedOpens K)
    (E₀ : Set Sphere) (hE₀ : IsCompact E₀) (hE₀U : E₀ ⊆ base.quotientDomain)
    (B : ℝ) (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ E₀)
    (B₀ : Set base.dust)
    (seed : ℕ → SelectableMaskedCoordinate base π)
    (seedPresentation : ∀ n, RealCoordinatePresentation base π (seed n).coordinate)
    (S : ℕ → Set (CoordinateExclusionTest hsch base π B₀ (B / 4)))
    (q : ℕ → Option (CoordinateExclusionTest hsch base π B₀ (B / 4)))
    (hpref : ∀ n c, c ∈ S n ↔ ∃ k < n, q k = some c)
    (hcover : ∀ t, seededMaskedAllowed seed CoordinateExclusionTest.coordinate (⋃ n, S n) t →
      t.neighborhood ⊆ ⋃ t ∈ ⋃ n, S n, t.neighborhood)
    (hcompat : let D := orderedSelectedCoordinates seed CoordinateExclusionTest.coordinate q
      ∀ (j : ℕ ⊕ₗ ℕ) (n : ℕ) (labels : Fin n → ℕ ⊕ₗ ℕ), (∀ i, labels i < j) →
        (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (base.dust \ ⋃ k, (D k).flags) (D j).coordinate.graph
            (fun k => (D k).coordinate.graph) labels) = 0)
    (F : SelectedMixedModels hsch base hU hdense π he hBimage
      (orderedSelectedCoordinates seed CoordinateExclusionTest.coordinate q)
      (orderedSelectedPresentations seed seedPresentation CoordinateExclusionTest.coordinate
        CoordinateExclusionTest.presentation q) B₀)
    (A : AssignedMixedModelLimit F.model) (hB : B / 4 < F.model.real.radius)
    (hBouter : B ≤ 2 * F.model.real.radius)
    (tests : Set (GradedRealTest base π E₀))
    (hretained : ∀ b ∈ tests, ∃ (i : ℕ), (seedPresentation i).coordinate = b.coordinate)
    (htests : ∀ p ∈ base.dust \ (Subtype.val '' B₀),
      ∀ k, ∃ b ∈ tests, b.grade = k ∧ p ∈ b.region)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C₀ / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (J : Set ℕ) [PolishSpace J] (b : J → Sphere) (c : J → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere J))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (J : Set ℕ) [PolishSpace J] (b : J → Sphere) (c : J → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere J)) :
    IsCircleDomain (extendAtInfinity A.function '' base.physicalDomain) := by
  classical
  refine ⟨A.conformal.1.isOpen_image hG hG (Subset.refl _),
    hconn.image _ (fun z hz => (A.conformal.1 z hz).1.continuousWithinAt), ?_⟩
  intro p hp
  obtain ⟨x, hx, E, hE⟩ := A.toReal.exists_source_end hG hp
  have hpx : π x ∈ base.dust := hBimage ▸ ⟨x, hx, rfl⟩
  by_cases hm : π x ∈ Subtype.val '' B₀
  · obtain ⟨b, hb, hbx⟩ := hm
    let b₀ : B₀ := ⟨b, hb⟩
    have hdisk := selected_marked_end_eq_disk hcoarea hweighted hLusin hsard hsch hsep hcollar hselect hgreen harea base hG hconn hU hdense hdust hinftyU
      π hπ hclosed hsurj hr he hTD hbad hinf hBimage hfiber harcs E₀ hE₀ hE₀U
      B hfar B₀ seed seedPresentation S q hpref hcover hcompat F A hB C₀ hC₀ hderiv
      hstandard hpath ω hω hωsum hdual hlift b₀ x hx hbx.symm E
    have hsphere := E.sphere_image_plane
    rw [hdisk, hE] at hsphere
    change ((↑) : ℂ → Sphere) '' Metric.closedBall
      (A.center ⟨b₀.val, F.mandatory b₀.property⟩) (A.radius ⟨b₀.val, F.mandatory b₀.property⟩) =
        connectedComponentIn (extendAtInfinity A.function '' base.physicalDomain)ᶜ p at hsphere
    exact hsphere ▸ coe_closedBall_is_singleton_or_round _ (A.bounds _).2.1
  · have hsmall : SmallAnchoredPlateaus F.realCoordinates E₀ (π x) := by
      apply F.small_anchored_of_retained_tests_at E₀ tests ?_ (π x) (htests _ ⟨hpx, hm⟩)
      intro b hb
      obtain ⟨i, hi⟩ := hretained b hb
      exact ⟨Sum.inlₗ i, seedPresentation i,
        orderedSelectedPresentations_seed seed seedPresentation
          CoordinateExclusionTest.coordinate CoordinateExclusionTest.presentation q i, hi⟩
    have hzero : ∀ z ∈ frontier (jordanInterior (F.model.real.outerCore.disk 0)),
        π (z : Sphere) ∈ E₀ := by
      rw [F.model.real.outerCore_interior,
        frontier_ball _ (ne_of_gt (mul_pos (by norm_num) F.model.real.radius_pos))]
      intro z hz
      apply hfar
      have hn : ‖z‖ = 2 * F.model.real.radius := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hz
      exact hn ▸ hBouter
    have hc := E.target_eq_singleton_of_small_anchored_coordinates hsard hsch harea
      hG hconn modelError_tendsto hπ hr hx F.model.real.outerCore 0
      (F.model.real.component_inside_outerCore x) E₀ hzero hsmall
    change connectedComponentIn (extendAtInfinity A.function '' base.physicalDomain)ᶜ
      E.point = {E.point} at hc
    exact Or.inl ⟨p, hE ▸ hc⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RetainedCircleModel ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
open FiniteTransfer
public structure RetainedRealCircleModel (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    {m : ℕ} (Q : Fin m → PhysicalRealCoordinate base π) where
  marks : Set base.dust
  marks_countable : marks.Countable
  coordinates : CountableRealCoordinates base.physicalDomain π (fun s : marks => s.val.val)
  source : coordinates.source = base.quotientDomain
  model : RealModelExhaustion coordinates
    (markedNeighborhoods (fun s : marks => s.val.val)) modelError
  limit : AssignedRealModelLimit model
  circle : IsCircleDomain (extendAtInfinity limit.function '' base.physicalDomain)
  index : Fin m → ℕ
  physical : ∀ i, coordinates.physical (index i) = (Q i).physical
  quotient : ∀ i, coordinates.coordinate (index i) = (Q i).quotient
theorem exists_retained_real_circle_model
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hconn : IsConnected d.physicalDomain) (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hdust : d.dust = d.quotientDomainᶜ) (hne : d.dust.Nonempty)
    (hinftyU : OnePoint.infty ∈ d.quotientDomain)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀ x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (hinfStar : π OnePoint.infty ∈ interior EStar)
    (B : ℝ) (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ EStar)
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
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)] (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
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
    {m : ℕ} (T : Fin (m + 1) → UngatedRealTest d π EStar)
    (hT0 : T 0 = UngatedRealTest.zeroTest d π EStar)
    (hT : ∀ (j : Fin (m + 1)) (n : ℕ) (labels : Fin n → Fin (m + 1)),
      (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ i, (T i).exclusions)
          (circleBandGraph d.quotientDomain (T j).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (T i).coordinate.quotient) labels) = 0)
    : Nonempty (RetainedRealCircleModel d π (fun i => (T i).coordinate)) := by
  classical
  obtain ⟨tests, c, N, hNc, hNB, hc0, hprefix, _, hselected, hcompat, htests⟩ :=
    exists_countable_small_real_tests_with_seed hcross hcoarea hLusin hsard hsch d hU hG hdisj
      π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad hinf EStar hE hEU hEStar
      hEStarE hinfE hBimage D hnest hshrink hED hfiber harcs C hC hderiv hstandard hpath
      ω hω hωsum hdual hlift T hT0 hT
  obtain ⟨p, hp⟩ := hne
  obtain ⟨seed, _, hseed0, hseed, P, hP⟩ := exists_presented_real_seed hcoarea d hU hG hdense
    π hπ he hBimage ⟨p, hp⟩ EStar hinfStar c
    (by rw [hc0]; rfl) N hNc hNB hcompat
  let B₀ : Set d.dust := Subtype.val ⁻¹' N
  have hB₀ : B₀.Countable := hNc.preimage Subtype.val_injective
  let : Countable B₀ := hB₀.to_subtype
  let : TopologicalSpace B₀ := ⊥
  let : DiscreteTopology B₀ := ⟨rfl⟩
  let : SecondCountableTopology (MapDiskData d.physicalDomain) := mapDiskData_secondCountable hG
  obtain ⟨S, q, _, _, _, _, _, hpref, hcover, hordered, ⟨F⟩⟩ :=
    exists_selected_mixed_selection hsard hsch hcompact hfinite d hU hG hconn hinf
      hdense π hπ hclosed hsurj hr he hBimage hTD hdisj seed P hseed0 hseed
      (T := CoordinateExclusionTest hsch d π B₀ (B / 4))
      CoordinateExclusionTest.coordinate CoordinateExclusionTest.presentation
      CoordinateExclusionTest.neighborhood (fun t => t.isOpen_neighborhood) B₀ hB₀
  let R := max F.model.real.radius (max (B / 4 + 1) (B / 2))
  let F' := F.withRadius R (le_max_left _ _)
  have hBR : B / 4 < F'.model.real.radius := by
    change B / 4 < R
    exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have hB2 : B ≤ 2 * F'.model.real.radius := by
    change B ≤ 2 * R
    have h : B / 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  let : Countable F'.marks := F'.marks_countable.to_subtype
  obtain ⟨A⟩ := F'.model.exists_assigned_limit harea hmontel hhurwitz hzero
    hsard hsch hG hconn
  have hcircle : IsCircleDomain (extendAtInfinity A.function '' d.physicalDomain) := by
    refine selected_limit_isCircleDomain hplane hcoarea hLusin hsard hsch hsep hcollar
      hselect hgreen harea d hG hconn hU hdense hdust hinftyU π hπ hclosed hsurj hr he (hdust ▸ hTD) (fun p hp => hdust ▸ hbad p hp)
      hinf hBimage hfiber harcs EStar hEStar (hEStarE.trans (interior_subset.trans hEU))
      B hfar B₀ seed P S q hpref hcover hordered F' A hBR hB2 tests ?_ ?_
      C hC hderiv hstandard hpath ω hω hωsum hdual hlift
    · intro b hb
      obtain ⟨i, hi⟩ := hselected b hb
      exact ⟨i, (hP i).trans (congrArg UngatedRealTest.coordinate hi)⟩
    · intro p hp k
      apply htests p ⟨hp.1, ?_⟩ k
      intro hpN
      apply hp.2
      exact ⟨⟨p, hp.1⟩, hpN, rfl⟩
  have hretained (i : Fin (m + 1)) : ∃ j,
      F'.realCoordinates.physical j = (T i).coordinate.physical ∧
      F'.realCoordinates.coordinate j = (T i).coordinate.quotient := by
    obtain ⟨j, _, hp, hq⟩ := F'.retains_real_presentation (Sum.inlₗ i.val) (P i.val)
      (orderedSelectedPresentations_seed seed P CoordinateExclusionTest.coordinate
        CoordinateExclusionTest.presentation q i.val)
    have hQ : (P i.val).coordinate = (T i).coordinate :=
      (hP i.val).trans (congrArg UngatedRealTest.coordinate (hprefix i))
    exact ⟨j, hp.trans (congrArg PhysicalRealCoordinate.physical hQ),
      hq.trans (congrArg PhysicalRealCoordinate.quotient hQ)⟩
  choose idx hphysical hquotient using hretained
  exact ⟨{
    marks := F'.marks
    marks_countable := F'.marks_countable
    coordinates := F'.realCoordinates
    source := rfl
    model := F'.model.real
    limit := A.toReal
    circle := hcircle
    index := idx
    physical := hphysical
    quotient := hquotient }⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedScalarEstimates ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem intervalFiberHull_value_of_continuousAt
    {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) {t : ℝ} (ht : (x, t) ∈ intervalFiberHull (clusterGraph U f)) :
    t = f x := by
  obtain ⟨a, b, s, ha, hb, _, ht⟩ := mem_intervalFiberHull_iff.mp ht
  rw [clusterGraph_fiber_eq_of_continuousAt hf ha,
    clusterGraph_fiber_eq_of_continuousAt hf hb] at ht
  nlinarith [ht]
 theorem FiniteTransfer.CountableRealCoordinates.width_zero_of_continuous
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (d : CountableRealCoordinates G π σ) (l : ℕ) (hc : Continuous (d.coordinate l)) (s : S) :
    d.upper l s - d.lower l s = 0 := by
  have hle : d.lower l s ≤ d.upper l s := sub_nonneg.mp (d.width_nonneg l s)
  have hlo : (σ s, d.lower l s) ∈ intervalFiberHull (clusterGraph d.source (d.coordinate l)) := by
    have h : d.lower l s ∈ {t | (σ s, t) ∈ intervalFiberHull (clusterGraph d.source (d.coordinate l))} :=
      (d.band l s).symm ▸ (show d.lower l s ∈ Icc (d.lower l s) (d.upper l s) from ⟨le_rfl, hle⟩)
    exact h
  have hhi : (σ s, d.upper l s) ∈ intervalFiberHull (clusterGraph d.source (d.coordinate l)) := by
    have h : d.upper l s ∈ {t | (σ s, t) ∈ intervalFiberHull (clusterGraph d.source (d.coordinate l))} :=
      (d.band l s).symm ▸ (show d.upper l s ∈ Icc (d.lower l s) (d.upper l s) from ⟨hle, le_rfl⟩)
    exact h
  rw [intervalFiberHull_value_of_continuousAt hc.continuousAt hhi,
    intervalFiberHull_value_of_continuousAt hc.continuousAt hlo, sub_self]
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 public def transferred (i : Fin m) (n : ℕ) : ℂ → ℝ :=
  (sphereRealFunction ((R.model.stages n).functions (prefixIndex (R.index i) n)) ∘
    (R.model.stages n).inverse) ∘ ((↑) : ℂ → Sphere)
 theorem width_zero (i : Fin m) (hQ : Continuous (Q i).quotient) (s : R.marks) :
    R.coordinates.upper (R.index i) s - R.coordinates.lower (R.index i) s = 0 :=
  R.coordinates.width_zero_of_continuous (R.index i) (R.quotient i ▸ hQ) s
 theorem eventually_oscillation (i : Fin m) (hQ : Continuous (Q i).quotient) :
    ∀ᶠ n in atTop, Real.sqrt (∑' s : (R.model.stages n).indices,
      terminalOscillation ((R.model.stages n).terminals.H s)
        ((R.model.stages n).functions (prefixIndex (R.index i) n)) ^ 2) < modelError n := by
  filter_upwards [prefixIndex_eq (R.index i)] with n hn
  have ho := (R.model.stages n).oscillation (prefixIndex (R.index i) n)
  simpa only [hn, R.width_zero i hQ, zero_pow (by decide : 2 ≠ 0),
    tsum_zero, Real.sqrt_zero, zero_add] using ho
 theorem eventually_energy (i : Fin m) :
    ∀ᶠ n in atTop,
      IntegrableOn (euclideanGradientEnergy (R.transferred i n))
        (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) ∧
      (∫ z in (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain),
        euclideanGradientEnergy (R.transferred i n) z) <
      (∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x) + modelError n := by
  filter_upwards [prefixIndex_eq (R.index i)] with n hn
  let M := R.model.stages n
  let l := prefixIndex (R.index i) n
  let : Fintype M.indices := M.finite_indices.fintype
  obtain ⟨_, hi, he⟩ := transported_real_energy M.equivalence
    (isOpen_openCompletedRegion M.terminals.H) M.circle_domain.1 M.source_infty M.principal.1
    (M.functions l) (M.functions_smooth_source l) M.metric_conformal
    (fun x _ => M.metric_pos x) (M.functions_integrable_source l)
  have hs := M.source_energy_lt l
  rw [← he] at hs
  refine ⟨hi, ?_⟩
  simpa only [l, hn, R.physical i, M, transferred] using hs
 theorem eventually_retained (i : Fin m) {K : Set Sphere}
    (hK : IsCompact K) (hKG : K ⊆ d.physicalDomain) :
    ∀ᶠ n in atTop, ∀ z : ℂ, (z : Sphere) ∈ K →
      (R.model.stages n).functions (prefixIndex (R.index i) n) (Complex.equivRealProdCLM z) =
        (Q i).physical (Complex.equivRealProdCLM z) := by
  simpa only [R.physical i] using R.model.eventually_test_eq hK hKG (R.index i)
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedScalarTails ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace FiniteTransfer.RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
public def realPlane (n : ℕ) : Set (ℝ × ℝ) := Complex.equivRealProdCLM.symm ⁻¹' M.plane n
theorem realPlane_open (n : ℕ) : IsOpen (M.realPlane n) :=
  (M.plane_open n).preimage Complex.equivRealProdCLM.symm.continuous
theorem realPlane_monotone : Monotone M.realPlane := fun _ _ h => preimage_mono (M.plane_monotone h)
theorem realPlane_core (n : ℕ) : M.realPlane n ⊆ (M.stages n).core := by
  intro x hx
  apply interior_subset ((M.stages n).core_contains ?_)
  exact M.plane_core n (Or.inl ⟨Complex.equivRealProdCLM.symm x, hx, rfl⟩)
theorem iUnion_realPlane : (⋃ n, M.realPlane n) = realChartDomain G := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (M.stages n).core_source (M.realPlane_core n hn)
  · intro hx
    have hp : ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈
        ((↑) : ℂ → Sphere) '' (⋃ n, M.plane n) ∪ {OnePoint.infty} := M.exhausts.symm ▸ hx
    rcases hp with ⟨z, hz, he⟩ | hp
    · have he' : z = Complex.equivRealProdCLM.symm x := OnePoint.coe_injective he
      subst z
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨n, hn⟩
    · exact (OnePoint.coe_ne_infty (Complex.equivRealProdCLM.symm x) hp).elim
theorem source_energy_tail_tendsto (l : ℕ) :
    Tendsto (fun n => ∫ x in realChartDomain G \ M.realPlane n,
      gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x)
      atTop (𝓝 0) := by
  have hi : IntegrableOn
      (gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1))
      (realChartDomain G) :=
    integrable_gradientEnergy_spherical_of_memLp (d.physical_energy l)
  have hmeas : MeasurableSet (realChartDomain G) := by
    rw [← M.iUnion_realPlane]
    exact MeasurableSet.iUnion fun n => (M.realPlane_open n).measurableSet
  have h := tendsto_setIntegral_of_antitone
    (fun n => hmeas.diff (M.realPlane_open n).measurableSet)
    (fun i j hij => sdiff_subset_sdiff Subset.rfl (M.realPlane_monotone hij))
    (show ∃ n, IntegrableOn
      (gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1))
      (realChartDomain G \ M.realPlane n) from ⟨0, hi.mono_set sdiff_subset⟩)
  have he : (⋂ n, realChartDomain G \ M.realPlane n) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro hx
    have hxin : x ∈ ⋃ n, M.realPlane n := M.iUnion_realPlane.symm ▸ (hx 0).1
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxin
    exact (hx n).2 hn
  simpa only [he, setIntegral_empty] using h
end FiniteTransfer.RealModelExhaustion
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
public def targetTail (n : ℕ) : Set ℂ :=
  (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) \
    (Complex.equivRealProdCLM ⁻¹' (sphereRealMap (R.model.stages n).forward '' R.model.realPlane n))
theorem eventually_tail_energy_bound (i : Fin m) :
    ∀ᶠ n in atTop,
      IntegrableOn (euclideanGradientEnergy (R.transferred i n)) (R.targetTail n) ∧
      (∫ z in R.targetTail n, euclideanGradientEnergy (R.transferred i n) z) <
      (∫ x in realChartDomain d.physicalDomain \ R.model.realPlane n,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x) + modelError n := by
  filter_upwards [prefixIndex_eq (R.index i)] with n hn
  let M := R.model.stages n
  let l := prefixIndex (R.index i) n
  let : Fintype M.indices := M.finite_indices.fintype
  have hsub : R.targetTail n ⊆ Complex.equivRealProdCLM ⁻¹'
      (sphereRealMap M.forward '' (realChartDomain (openCompletedRegion M.terminals.H) \
        R.model.realPlane n)) := by
    intro z hz
    have hzV : Complex.equivRealProdCLM z ∈ realChartDomain M.domain := by
      simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz.1
    obtain ⟨x, hx, hxe⟩ := (M.equivalence.real_bijOn M.source_infty M.principal.1).surjOn hzV
    refine ⟨x, ⟨hx, ?_⟩, hxe⟩
    intro hxE
    exact hz.2 ⟨x, hxE, hxe⟩
  have h := M.transported_energy_away_lt l (R.model.realPlane_open n).measurableSet
    (R.model.realPlane_core n) hsub
  simpa only [l, hn, R.physical i, M, transferred] using h
theorem tail_energy_tendsto (i : Fin m) :
    Tendsto (fun n => ∫ z in R.targetTail n, euclideanGradientEnergy (R.transferred i n) z)
      atTop (𝓝 0) := by
  have hlim := (R.model.source_energy_tail_tendsto (R.index i)).add modelError_tendsto
  simp only [R.physical i, add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun n =>
    integral_nonneg (fun _ => euclideanGradientEnergy_nonneg _ _))
    ((R.eventually_tail_energy_bound i).mono fun _ h => h.2.le) hlim
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ScalarHoleFillings ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem TerminalComponentAssignment.exists_scalar_fill_values
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (heq : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (w : (ℝ × ℝ) → ℝ) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O) (hw : ContinuousOn w O) :
    ∃ value : I → ℝ, ∀ i t,
      t ∈ componentClusterValues V (a.point i) (sphereRealFunction w ∘ fi) →
      |t - value i| ≤ terminalOscillation (T i) w := by
  have hne (i : I) : (frontier (realJordanInterior (T i))).Nonempty := by
    obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (T i)).nonempty
    refine ⟨Complex.equivRealProdCLM z, ?_⟩
    rw [frontier_realJordanInterior]
    exact mem_image_of_mem _ hz
  choose point hpoint using hne
  refine ⟨fun i => w (point i), ?_⟩
  intro i t ht
  have hsub := a.cluster_values_subset_boundary heq i (sphereRealFunction w) (by
    rintro _ ⟨z, hz, rfl⟩
    apply continuousAt_sphereRealFunction
    apply hw.continuousAt (hO.mem_nhds (hTO i ?_))
    rw [frontier_realJordanInterior]
    exact mem_image_of_mem _ hz)
  obtain ⟨_, ⟨z, hz, rfl⟩, hzt⟩ := hsub ht
  have hzt' : w (Complex.equivRealProdCLM z) = t := by
    simpa only [sphereRealFunction, finiteCoord_coe] using hzt
  have hz' : Complex.equivRealProdCLM z ∈ frontier (realJordanInterior (T i)) := by
    rw [frontier_realJordanInterior]
    exact mem_image_of_mem _ hz
  have hb := ((realJordanInterior_geometry (T i)).2.1.image_of_continuousOn
    (hw.mono (hTO i))).isBounded
  simpa only [terminalOscillation, Real.dist_eq, hzt'] using
    dist_le_diam_of_mem hb (mem_image_of_mem w hz') (mem_image_of_mem w (hpoint i))
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
public structure HoleFilling (i : Fin m) (n : ℕ) where
  center : (R.model.stages n).indices → ℂ
  radius : (R.model.stages n).indices → ℝ
  radius_nonneg : ∀ s, 0 ≤ radius s
  component : ∀ s, connectedComponentIn (R.model.stages n).domainᶜ
    ((R.limit.assignment n).point s) = ((↑) : ℂ → Sphere) '' closedBall (center s) (radius s)
  disjoint : Pairwise (Disjoint on fun s => closedBall (center s) (radius s))
  complement : ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain =
    (⋃ s, closedBall (center s) (radius s))ᶜ
  value : (R.model.stages n).indices → ℝ
  cluster_error : ∀ s t, t ∈ componentClusterValues (R.model.stages n).domain
    ((R.limit.assignment n).point s)
    (sphereRealFunction ((R.model.stages n).functions (prefixIndex (R.index i) n)) ∘
      (R.model.stages n).inverse) →
    |t - value s| ≤ terminalOscillation ((R.model.stages n).terminals.H s)
      ((R.model.stages n).functions (prefixIndex (R.index i) n))
 theorem exists_hole_filling (i : Fin m) (n : ℕ) : Nonempty (R.HoleFilling i n) := by
  let M := R.model.stages n
  let a := R.limit.assignment n
  obtain ⟨c, r, hr, he, hd, hcomp⟩ := a.exists_disk_coordinates M.circle_domain
    (M.equivalence.infty_mem_target M.source_infty M.principal.1)
  obtain ⟨v, hv⟩ := a.exists_scalar_fill_values M.equivalence
    (M.functions (prefixIndex (R.index i) n)) M.extension_open M.terminal_frontier_extension
    (M.functions_smooth (prefixIndex (R.index i) n)).continuousOn
  exact ⟨⟨c, r, hr, he, hd, hcomp, v, hv⟩⟩
 theorem HoleFilling.radius_sq_bound
    (harea : ExteriorCoefficientAreaTheorem) {i : Fin m} {n : ℕ}
    (F : R.HoleFilling i n) :
    ∑' s, F.radius s ^ 2 ≤ (3 * R.model.radius) ^ 2 := by
  let M := R.model.stages n
  let : Fintype M.indices := M.finite_indices.fintype
  have hbound := (normalized_model_uniform_bound harea M.equivalence M.circle_domain.1
    R.model.radius_pos ((R.model.exterior_core n).trans (R.model.core_model n))
    ((R.model.core_conformal n).mono
      ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (R.model.exterior_core n)))
    M.principal).1
  simpa only [tsum_fintype] using sum_radii_sq_le_of_disjoint_closed_disks F.center F.radius
    F.radius_nonneg (mul_nonneg (by norm_num) R.model.radius_pos.le) F.disjoint
    (fun s => terminal_disk_subset_bound (F.component s) hbound)
 theorem eventually_hole_cost_bound (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n,
      (∑' s, F.radius s * terminalOscillation ((R.model.stages n).terminals.H s)
        ((R.model.stages n).functions (prefixIndex (R.index i) n))) <
      3 * R.model.radius * modelError n := by
  filter_upwards [R.eventually_oscillation i hQ] with n hn F
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  rw [tsum_fintype]
  have hrad : Real.sqrt (∑ s, F.radius s ^ 2) ≤ 3 * R.model.radius := by
    have h := F.radius_sq_bound R harea
    rw [tsum_fintype] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) R.model.radius_pos.le))
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F.radius _).trans_lt ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrad (Real.sqrt_nonneg _))
  apply mul_lt_mul_of_pos_left _ (mul_pos (by norm_num) R.model.radius_pos)
  simpa only [tsum_fintype] using hn
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.BoundedScalarFillings ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def clipScalar (t : ℝ) : ℝ := max 0 (min 1 t)
theorem clipScalar_lipschitz : LipschitzWith 1 clipScalar :=
  (LipschitzWith.id.const_min 1).const_max 0
theorem clipScalar_mem (t : ℝ) : clipScalar t ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem clipScalar_eq {t : ℝ} (ht : t ∈ Icc 0 1) : clipScalar t = t := by
  rw [clipScalar, min_eq_right ht.2, max_eq_right ht.1]
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem transferred_continuousOn (i : Fin m) (n : ℕ) :
    ContinuousOn (R.transferred i n) (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) := by
  rw [transferred, transported_sphereRealFunction_eq]
  exact ((R.model.stages n).transported_smooth (prefixIndex (R.index i) n)).continuousOn.comp
    Complex.equivRealProdCLM.continuous.continuousOn (fun z hz => by
      simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz)
namespace HoleFilling
variable {R} {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
public def filled (z : ℂ) : ℝ :=
  (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain).indicator
    (clipScalar ∘ R.transferred i n) z +
    ∑' s, (closedBall (F.center s) (F.radius s)).indicator (fun _ => clipScalar (F.value s)) z
theorem filled_on_domain {z : ℂ} (hz : (z : Sphere) ∈ (R.model.stages n).domain) :
    F.filled z = clipScalar (R.transferred i n z) := by
  have hnot : z ∉ ⋃ s, closedBall (F.center s) (F.radius s) := by
    rw [← mem_compl_iff, ← F.complement]
    exact hz
  have hzero : ∀ s, (closedBall (F.center s) (F.radius s)).indicator
      (fun _ => clipScalar (F.value s)) z = 0 := by
    intro s
    exact indicator_of_notMem (fun h => hnot (mem_iUnion.mpr ⟨s, h⟩)) _
  have hz' : z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain := hz
  simp only [filled, indicator_of_mem hz', hzero, tsum_zero, add_zero, comp_apply]
theorem filled_on_hole (s : (R.model.stages n).indices) {z : ℂ}
    (hz : z ∈ closedBall (F.center s) (F.radius s)) : F.filled z = clipScalar (F.value s) := by
  have hnot : z ∉ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain := by
    rw [F.complement]
    exact fun h => h (mem_iUnion.mpr ⟨s, hz⟩)
  have hother : ∀ t ≠ s, (closedBall (F.center t) (F.radius t)).indicator
      (fun _ => clipScalar (F.value t)) z = 0 := by
    intro t hts
    exact indicator_of_notMem (fun ht => disjoint_left.mp (F.disjoint hts) ht hz) _
  rw [filled, indicator_of_notMem hnot, zero_add, tsum_eq_single s hother, indicator_of_mem hz]
theorem filled_mem (z : ℂ) : F.filled z ∈ Icc 0 1 := by
  by_cases hz : (z : Sphere) ∈ (R.model.stages n).domain
  · rw [F.filled_on_domain hz]
    exact clipScalar_mem _
  · have hout : z ∈ ⋃ s, closedBall (F.center s) (F.radius s) := by
      by_contra h
      exact hz ((show z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain from
        F.complement.symm ▸ h))
    obtain ⟨s, hs⟩ := mem_iUnion.mp hout
    rw [F.filled_on_hole s hs]
    exact clipScalar_mem _
theorem filled_measurable : Measurable F.filled := by
  classical
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  have hc := clipScalar_lipschitz.continuous.comp_continuousOn (R.transferred_continuousOn i n)
  have hm : Measurable ((((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain).indicator
      (clipScalar ∘ R.transferred i n)) := by
    have he : ((((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain).indicator
        (clipScalar ∘ R.transferred i n)) =
        ((((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain).piecewise
          (clipScalar ∘ R.transferred i n) (fun _ => 0)) := by
      funext z
      by_cases hz : z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain <;> simp [hz]
    rw [he]
    exact hc.measurable_piecewise continuousOn_const hU.measurableSet
  exact hm.add (Measurable.tsum fun s => measurable_const.indicator measurableSet_closedBall)
theorem filled_memLp {p : ℝ≥0∞} {μ : Measure ℂ} [IsFiniteMeasure μ] : MemLp F.filled p μ := by
  apply MemLp.of_bound F.filled_measurable.aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (F.filled_mem z).1]
    exact (F.filled_mem z).2
end HoleFilling
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ClippedScalarEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem clipScalar_of_nonpos {t : ℝ} (ht : t ≤ 0) : clipScalar t = 0 := by
  rw [clipScalar, min_eq_right (ht.trans zero_le_one), max_eq_left ht]
theorem clipScalar_of_one_le {t : ℝ} (ht : 1 ≤ t) : clipScalar t = 1 := by
  rw [clipScalar, min_eq_left ht, max_eq_right zero_le_one]
theorem fderiv_clipScalar_comp {u : ℂ → ℝ} {z : ℂ} (hu : ContinuousAt u z) :
    fderiv ℝ (clipScalar ∘ u) z = 0 ∨
      fderiv ℝ (clipScalar ∘ u) z = fderiv ℝ u z := by
  by_cases h0 : u z ≤ 0
  · left
    apply IsLocalMin.fderiv_eq_zero
    exact Eventually.of_forall fun y => by
      change clipScalar (u z) ≤ clipScalar (u y)
      rw [clipScalar_of_nonpos h0]
      exact (clipScalar_mem _).1
  · by_cases h1 : 1 ≤ u z
    · left
      apply IsLocalMax.fderiv_eq_zero
      exact Eventually.of_forall fun y => by
        change clipScalar (u y) ≤ clipScalar (u z)
        rw [clipScalar_of_one_le h1]
        exact (clipScalar_mem _).2
    · right
      apply EventuallyEq.fderiv_eq
      have h := hu.tendsto (Ioo_mem_nhds (lt_of_not_ge h0) (lt_of_not_ge h1))
      filter_upwards [h] with y hy
      exact clipScalar_eq ⟨hy.1.le, hy.2.le⟩
theorem euclideanGradientEnergy_clipScalar_le {u : ℂ → ℝ} {z : ℂ}
    (hu : ContinuousAt u z) :
    euclideanGradientEnergy (clipScalar ∘ u) z ≤ euclideanGradientEnergy u z := by
  rcases fderiv_clipScalar_comp hu with h | h
  · simp only [euclideanGradientEnergy, h, zero_apply, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · simp only [euclideanGradientEnergy, h, le_refl]
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel.HoleFilling
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
  {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
theorem filled_gradient_le {z : ℂ} (hz : (z : Sphere) ∈ (R.model.stages n).domain) :
    euclideanGradientEnergy F.filled z ≤ euclideanGradientEnergy (R.transferred i n) z := by
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  have hz' : z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain := hz
  have heq : F.filled =ᶠ[𝓝 z] clipScalar ∘ R.transferred i n := by
    filter_upwards [hU.mem_nhds hz'] with y hy
    exact F.filled_on_domain hy
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  have h := euclideanGradientEnergy_clipScalar_le
    ((R.transferred_continuousOn i n).continuousAt (hU.mem_nhds hz'))
  simpa only [euclideanGradientEnergy, ← hd] using h
end RetainedRealCircleModel.HoleFilling
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FilledScalarEnergy ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem eventually_filled_energy (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n,
      IntegrableOn (euclideanGradientEnergy F.filled)
        (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) ∧
      (∫ z in (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain),
        euclideanGradientEnergy F.filled z) <
      (∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x) + modelError n := by
  filter_upwards [R.eventually_energy i] with n hn F
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  have hm : Measurable (euclideanGradientEnergy F.filled) :=
    ((measurable_fderiv_apply_const ℝ F.filled (1 : ℂ)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ F.filled Complex.I).pow_const 2)
  have hle : ∀ᵐ z ∂volume.restrict (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain),
      euclideanGradientEnergy F.filled z ≤ euclideanGradientEnergy (R.transferred i n) z := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact F.filled_gradient_le hz
  have hi : IntegrableOn (euclideanGradientEnergy F.filled)
      (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) := by
    apply hn.1.mono' hm.aestronglyMeasurable
    filter_upwards [hle] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (euclideanGradientEnergy_nonneg _ _)] using hz
  exact ⟨hi, (integral_mono_ae hi hn.1 hle).trans_lt hn.2⟩
 theorem eventually_filled_tail_energy (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n,
      (∫ z in R.targetTail n, euclideanGradientEnergy F.filled z) ≤
        ∫ z in R.targetTail n, euclideanGradientEnergy (R.transferred i n) z := by
  filter_upwards [R.eventually_energy i] with n hn F
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  have hm : Measurable (euclideanGradientEnergy F.filled) :=
    ((measurable_fderiv_apply_const ℝ F.filled (1 : ℂ)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ F.filled Complex.I).pow_const 2)
  have hle : ∀ᵐ z ∂volume.restrict (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain),
      euclideanGradientEnergy F.filled z ≤ euclideanGradientEnergy (R.transferred i n) z := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact F.filled_gradient_le hz
  have hi : IntegrableOn (euclideanGradientEnergy F.filled)
      (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) := by
    apply hn.1.mono' hm.aestronglyMeasurable
    filter_upwards [hle] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (euclideanGradientEnergy_nonneg _ _)] using hz
  exact integral_mono_ae (hi.mono_set sdiff_subset) (hn.1.mono_set sdiff_subset)
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset hle)
 theorem filled_tail_energy_tendsto (i : Fin m) (F : ∀ n, R.HoleFilling i n) :
    Tendsto (fun n => ∫ z in R.targetTail n, euclideanGradientEnergy (F n).filled z)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg
    (fun z => euclideanGradientEnergy_nonneg _ z))
    ((R.eventually_filled_tail_energy i).mono fun n hn => hn (F n)) (R.tail_energy_tendsto i)
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FilledScalarGlobalEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace HoleFilling
variable {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
 theorem filled_fderiv_on_ball (s : (R.model.stages n).indices) {z : ℂ}
    (hz : z ∈ ball (F.center s) (F.radius s)) : fderiv ℝ F.filled z = 0 := by
  have he : F.filled =ᶠ[𝓝 z] fun _ => clipScalar (F.value s) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact F.filled_on_hole s (ball_subset_closedBall hw)
  rw [he.fderiv_eq, fderiv_const_apply]
 theorem filled_energy_eq_indicator_ae :
    euclideanGradientEnergy F.filled =ᵐ[volume]
      (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain).indicator
        (euclideanGradientEnergy F.filled) := by
  classical
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  have hs : ∀ᵐ z ∂(volume : Measure ℂ), ∀ s, z ∉ sphere (F.center s) (F.radius s) := by
    apply ae_all_iff.mpr
    intro s
    exact compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (F.center s) (F.radius s))
  filter_upwards [hs] with z hz
  by_cases hU : z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain
  · rw [indicator_of_mem hU]
  · rw [indicator_of_notMem hU]
    have hout : z ∈ ⋃ s, closedBall (F.center s) (F.radius s) := by
      rw [F.complement] at hU
      exact not_not.mp hU
    obtain ⟨s, hsz⟩ := mem_iUnion.mp hout
    have hball : z ∈ ball (F.center s) (F.radius s) :=
      lt_of_le_of_ne hsz (fun he => hz s he)
    simp only [euclideanGradientEnergy, F.filled_fderiv_on_ball s hball, zero_apply,
      zero_pow (by decide : 2 ≠ 0), zero_add]
 theorem filled_energy_integrable_iff :
    Integrable (euclideanGradientEnergy F.filled) ↔
      IntegrableOn (euclideanGradientEnergy F.filled)
        (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) := by
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  rw [← integrable_indicator_iff hU.measurableSet]
  exact integrable_congr F.filled_energy_eq_indicator_ae
 theorem integral_filled_energy :
    (∫ z, euclideanGradientEnergy F.filled z) =
      ∫ z in (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain),
        euclideanGradientEnergy F.filled z := by
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  rw [integral_congr_ae F.filled_energy_eq_indicator_ae, integral_indicator hU.measurableSet]
end HoleFilling
 theorem eventually_filled_global_energy (R : RetainedRealCircleModel d π Q) (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n,
      Integrable (euclideanGradientEnergy F.filled) ∧
      (∫ z, euclideanGradientEnergy F.filled z) <
      (∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x) + modelError n := by
  filter_upwards [R.eventually_filled_energy i] with n hn F
  rw [F.filled_energy_integrable_iff, F.integral_filled_energy]
  exact hn F
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FilledScalarL2 ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem memLp_partials_of_integrable_euclidean_energy {f : ℂ → ℝ}
    (h : Integrable (euclideanGradientEnergy f)) :
    MemLp (fun z => fderiv ℝ f z 1) 2 volume ∧
      MemLp (fun z => fderiv ℝ f z Complex.I) 2 volume := by
  have hm₁ := measurable_fderiv_apply_const ℝ f (1 : ℂ)
  have hm₂ := measurable_fderiv_apply_const ℝ f Complex.I
  constructor
  · apply (memLp_two_iff_integrable_sq hm₁.aestronglyMeasurable).mpr
    apply h.mono' (hm₁.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (memLp_two_iff_integrable_sq hm₂.aestronglyMeasurable).mpr
    apply h.mono' (hm₂.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg _)
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem eventually_filled_partials_memLp (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n,
      MemLp (fun z => fderiv ℝ F.filled z 1) 2 volume ∧
        MemLp (fun z => fderiv ℝ F.filled z Complex.I) 2 volume := by
  filter_upwards [R.eventually_filled_global_energy i] with n hn F
  exact memLp_partials_of_integrable_euclidean_energy (hn F).1
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FilledScalarNormBounds ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem HoleFilling.filled_norm_bound {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
    {μ : Measure ℂ} [IsFiniteMeasure μ] :
    ‖(F.filled_memLp (p := 2) (μ := μ)).toLp F.filled‖ ≤
      (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ := by
  have h := F.filled_memLp (p := 2) (μ := μ)
  have hb : ∀ᵐ z ∂μ, ‖h.toLp F.filled z‖ ≤ (1 : ℝ) := by
    filter_upwards [h.coeFn_toLp] with z hz
    rw [hz, Real.norm_eq_abs, abs_of_nonneg (F.filled_mem z).1]
    exact (F.filled_mem z).2
  simpa only [mul_one] using Lp.norm_le_of_ae_bound zero_le_one hb
 theorem eventually_filled_partial_norm_bounds (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n,
      ∃ h₁ : MemLp (fun z => fderiv ℝ F.filled z 1) 2 volume,
      ∃ h₂ : MemLp (fun z => fderiv ℝ F.filled z Complex.I) 2 volume,
      ‖h₁.toLp (fun z => fderiv ℝ F.filled z 1)‖ ≤ Real.sqrt
        ((∫ x in realChartDomain d.physicalDomain,
          gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x) + 1) ∧
      ‖h₂.toLp (fun z => fderiv ℝ F.filled z Complex.I)‖ ≤ Real.sqrt
        ((∫ x in realChartDomain d.physicalDomain,
          gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x) + 1) := by
  filter_upwards [R.eventually_filled_global_energy i, R.eventually_filled_partials_memLp i]
    with n he hp F
  obtain ⟨h₁, h₂⟩ := hp F
  have heps : modelError n ≤ 1 := by
    rw [modelError]
    apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq₁ : (∫ z, (fderiv ℝ F.filled z 1) ^ 2) ≤ ∫ z, euclideanGradientEnergy F.filled z :=
    integral_mono h₁.integrable_sq (he F).1 (fun z => le_add_of_nonneg_right (sq_nonneg _))
  have hsq₂ : (∫ z, (fderiv ℝ F.filled z Complex.I) ^ 2) ≤ ∫ z, euclideanGradientEnergy F.filled z :=
    integral_mono h₂.integrable_sq (he F).1 (fun z => le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨h₁, h₂, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [Lp.norm_toLp, ← integral_sq_eq_eLpNorm_toReal_sq h₁]
    exact hsq₁.trans ((he F).2.le.trans (add_le_add le_rfl heps))
  · apply Real.le_sqrt_of_sq_le
    rw [Lp.norm_toLp, ← integral_sq_eq_eLpNorm_toReal_sq h₂]
    exact hsq₂.trans ((he F).2.le.trans (add_le_add le_rfl heps))
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2WeakSubsequence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_L2_weak_subsequence
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsSeparable μ]
    (u : ℕ → X → ℝ) (hu : ∀ n, MemLp (u n) 2 μ)
    (C : ℝ) (hbound : ∀ n, ‖(hu n).toLp (u n)‖ ≤ C) :
    ∃ V : Lp ℝ 2 μ, ‖V‖ ≤ C ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ w : Lp ℝ 2 μ,
        Tendsto (fun n => ∫ x, u (σ n) x * w x ∂μ) atTop
          (𝓝 (∫ x, V x * w x ∂μ)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 μ) := inferInstance
  obtain ⟨V, hV, σ, hσ, hlim⟩ := exists_hilbert_weak_subsequence
    (fun n => (hu n).toLp (u n)) C hbound
  refine ⟨V, hV, σ, hσ, ?_⟩
  intro w
  have he (n : ℕ) : inner ℝ ((hu n).toLp (u n)) w = ∫ x, u n x * w x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu n).coeFn_toLp] with x hx
    simp only [Real.inner_apply, hx]
  have hVeq : inner ℝ V w = ∫ x, V x * w x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [Real.inner_apply]
  simpa only [he, hVeq] using hlim w
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ThreeL2WeakLimits ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_three_L2_weak_limits
    {X : Type*} [MeasurableSpace X] (μ₀ μ₁ μ₂ : Measure X)
    [IsSeparable μ₀] [IsSeparable μ₁] [IsSeparable μ₂]
    (u₀ u₁ u₂ : ℕ → X → ℝ)
    (h₀ : ∀ n, MemLp (u₀ n) 2 μ₀) (h₁ : ∀ n, MemLp (u₁ n) 2 μ₁)
    (h₂ : ∀ n, MemLp (u₂ n) 2 μ₂) (C₀ C₁ C₂ : ℝ)
    (hb₀ : ∀ n, ‖(h₀ n).toLp (u₀ n)‖ ≤ C₀)
    (hb₁ : ∀ n, ‖(h₁ n).toLp (u₁ n)‖ ≤ C₁)
    (hb₂ : ∀ n, ‖(h₂ n).toLp (u₂ n)‖ ≤ C₂) :
    ∃ (V : Lp ℝ 2 μ₀) (G₁ : Lp ℝ 2 μ₁) (G₂ : Lp ℝ 2 μ₂)
      (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ w : Lp ℝ 2 μ₀, Tendsto (fun n => ∫ x, u₀ (σ n) x * w x ∂μ₀)
        atTop (𝓝 (∫ x, V x * w x ∂μ₀))) ∧
      (∀ w : Lp ℝ 2 μ₁, Tendsto (fun n => ∫ x, u₁ (σ n) x * w x ∂μ₁)
        atTop (𝓝 (∫ x, G₁ x * w x ∂μ₁))) ∧
      (∀ w : Lp ℝ 2 μ₂, Tendsto (fun n => ∫ x, u₂ (σ n) x * w x ∂μ₂)
        atTop (𝓝 (∫ x, G₂ x * w x ∂μ₂))) := by
  obtain ⟨V, _, s₀, hs₀, hv⟩ := exists_L2_weak_subsequence μ₀ u₀ h₀ C₀ hb₀
  obtain ⟨G₁, _, s₁, hs₁, hg₁⟩ := exists_L2_weak_subsequence μ₁ (u₁ ∘ s₀)
    (fun n => h₁ (s₀ n)) C₁ (fun n => hb₁ (s₀ n))
  obtain ⟨G₂, _, s₂, hs₂, hg₂⟩ := exists_L2_weak_subsequence μ₂ (u₂ ∘ s₀ ∘ s₁)
    (fun n => h₂ (s₀ (s₁ n))) C₂ (fun n => hb₂ (s₀ (s₁ n)))
  refine ⟨V, G₁, G₂, s₀ ∘ s₁ ∘ s₂, hs₀.comp (hs₁.comp hs₂), ?_, ?_, ?_⟩
  · intro w
    exact (hv w).comp (hs₁.tendsto_atTop.comp hs₂.tendsto_atTop)
  · intro w
    exact (hg₁ w).comp hs₂.tendsto_atTop
  · exact hg₂
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarWeakLimits ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def planarSphericalArea : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (sphericalAreaDensity z))
public instance finitePlanarSphericalArea : IsFiniteMeasure planarSphericalArea :=
  isFiniteMeasure_withDensity integrable_sphericalAreaDensity.lintegral_lt_top.ne
public instance separablePlanarSphericalArea : IsSeparable planarSphericalArea := by
  unfold planarSphericalArea
  infer_instance
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem exists_filled_weak_limits (i : Fin m) (F : ∀ n, R.HoleFilling i n) :
    ∃ (V : Lp ℝ 2 planarSphericalArea) (G₁ G₂ : Lp ℝ 2 (volume : Measure ℂ))
      (σ : ℕ → ℕ), StrictMono σ ∧
      (∃ τ : ℕ → ℕ, StrictMono τ ∧ σ = R.limit.subsequence ∘ τ) ∧
      (∀ w : Lp ℝ 2 planarSphericalArea,
        Tendsto (fun n => ∫ z, (F (σ n)).filled z * w z ∂planarSphericalArea)
          atTop (𝓝 (∫ z, V z * w z ∂planarSphericalArea))) ∧
      (∀ w : Lp ℝ 2 (volume : Measure ℂ),
        Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z 1 * w z)
          atTop (𝓝 (∫ z, G₁ z * w z))) ∧
      (∀ w : Lp ℝ 2 (volume : Measure ℂ),
        Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z Complex.I * w z)
          atTop (𝓝 (∫ z, G₂ z * w z))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (R.limit.strict.tendsto_atTop.eventually (R.eventually_filled_partial_norm_bounds i))
  choose h₁ h₂ hb₁ hb₂ using fun n => hN (N + n) (Nat.le_add_right N n) (F (R.limit.subsequence (N + n)))
  let u₀ : ℕ → ℂ → ℝ := fun n => (F (R.limit.subsequence (N + n))).filled
  let u₁ : ℕ → ℂ → ℝ := fun n z => fderiv ℝ (F (R.limit.subsequence (N + n))).filled z 1
  let u₂ : ℕ → ℂ → ℝ := fun n z => fderiv ℝ (F (R.limit.subsequence (N + n))).filled z Complex.I
  have h₀ (n : ℕ) : MemLp (u₀ n) 2 planarSphericalArea := (F (R.limit.subsequence (N + n))).filled_memLp
  obtain ⟨V, G₁, G₂, τ, hτ, hv, hg₁, hg₂⟩ :=
    exists_three_L2_weak_limits planarSphericalArea volume volume u₀ u₁ u₂ h₀ h₁ h₂
      _ _ _ (fun n => (F (R.limit.subsequence (N + n))).filled_norm_bound R) hb₁ hb₂
  refine ⟨V, G₁, G₂, fun n => R.limit.subsequence (N + τ n),
    R.limit.strict.comp (fun a b hab => Nat.add_lt_add_left (hτ hab) N),
    ⟨fun n => N + τ n, fun a b hab => Nat.add_lt_add_left (hτ hab) N, rfl⟩,
    hv, hg₁, hg₂⟩
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedScalarTests ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def weightedScalarTest (ψ : ℂ → ℝ) (z : ℂ) : ℝ := ψ z / sphericalAreaDensity z
 theorem weightedScalarTest_continuous {ψ : ℂ → ℝ} (hψ : Continuous ψ) :
    Continuous (weightedScalarTest ψ) :=
  hψ.div continuous_sphericalAreaDensity (fun z => (sphericalAreaDensity_pos z).ne')
 theorem weightedScalarTest_compact {ψ : ℂ → ℝ} (hs : HasCompactSupport ψ) :
    HasCompactSupport (weightedScalarTest ψ) := by
  change HasCompactSupport (fun z => ψ z * (sphericalAreaDensity z)⁻¹)
  exact hs.mul_right
 theorem weightedScalarTest_memLp {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    MemLp (weightedScalarTest ψ) 2 planarSphericalArea :=
  (weightedScalarTest_continuous hψ).memLp_of_hasCompactSupport (weightedScalarTest_compact hs)
 theorem integral_weightedScalarTest (u ψ : ℂ → ℝ) :
    (∫ z, u z * weightedScalarTest ψ z ∂planarSphericalArea) = ∫ z, u z * ψ z := by
  rw [planarSphericalArea, integral_withDensity_eq_integral_toReal_smul
    continuous_sphericalAreaDensity.measurable.ennreal_ofReal
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change (ENNReal.ofReal (sphericalAreaDensity z)).toReal *
      (u z * weightedScalarTest ψ z) = u z * ψ z
    rw [ENNReal.toReal_ofReal (sphericalAreaDensity_pos z).le]
    unfold weightedScalarTest
    field_simp [(sphericalAreaDensity_pos z).ne']
 theorem tendsto_pairings_with_memLp_test
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ} {V : X → ℝ}
    (hlim : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, u n x * w x ∂μ)
      atTop (𝓝 (∫ x, V x * w x ∂μ))) {ψ : X → ℝ} (hψ : MemLp ψ 2 μ) :
    Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) atTop (𝓝 (∫ x, V x * ψ x ∂μ)) := by
  have he (f : X → ℝ) : (∫ x, f x * hψ.toLp ψ x ∂μ) = ∫ x, f x * ψ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with x hx
    rw [hx]
  simpa only [he] using hlim (hψ.toLp ψ)
 theorem tendsto_planar_pairings_of_spherical
    {u : ℕ → ℂ → ℝ} {V : ℂ → ℝ}
    (hlim : ∀ w : Lp ℝ 2 planarSphericalArea,
      Tendsto (fun n => ∫ z, u n z * w z ∂planarSphericalArea)
        atTop (𝓝 (∫ z, V z * w z ∂planarSphericalArea)))
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ z, u n z * ψ z) atTop (𝓝 (∫ z, V z * ψ z)) := by
  have h := tendsto_pairings_with_memLp_test hlim (weightedScalarTest_memLp hψ hs)
  simpa only [integral_weightedScalarTest] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedWeakIdentification ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem ae_eq_on_of_bounded_weak_pointwise
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : ℕ → X → ℝ} (hm : ∀ n, AEStronglyMeasurable (u n) μ)
    (hb : ∀ n x, ‖u n x‖ ≤ 1) (V : Lp ℝ 2 μ)
    (hw : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, u n x * w x ∂μ)
      atTop (𝓝 (∫ x, V x * w x ∂μ)))
    {s : Set X} (hs : MeasurableSet s) {t : X → ℝ}
    (ht : ∀ x ∈ s, ‖t x‖ ≤ 1)
    (hp : ∀ x ∈ s, Tendsto (fun n => u n x) atTop (𝓝 (t x))) :
    ∀ᵐ x ∂μ, x ∈ s → V x = t x := by
  let T := s.indicator t
  have hpm : ∀ᵐ x ∂μ, Tendsto (fun n => s.indicator (u n) x) atTop (𝓝 (T x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ s
    · simpa only [indicator_of_mem hx, T] using hp x hx
    · simp only [indicator_of_notMem hx, T]
      exact tendsto_const_nhds
  have hTm : AEStronglyMeasurable T μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).indicator hs) hpm
  have hT : MemLp T 2 μ := MemLp.of_bound hTm 1 (Eventually.of_forall fun x => by
    by_cases hx : x ∈ s
    · simpa only [T, indicator_of_mem hx] using ht x hx
    · simp only [T, indicator_of_notMem hx, norm_zero, zero_le_one])
  let D := s.indicator (fun x => V x - T x)
  have hD : MemLp D 2 μ := ((Lp.memLp V).sub hT).indicator hs
  have hprod := tendsto_integral_of_dominated_convergence
    (F := fun n x => u n x * D x) (f := fun x => T x * D x) (fun x => ‖D x‖)
    (fun n => (hm n).mul hD.aestronglyMeasurable)
    (hD.integrable (by norm_num)).norm
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)).trans_eq (one_mul _))
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ s
      · simpa only [T, indicator_of_mem hx] using (hp x hx).mul_const (D x)
      · simp only [D, T, indicator_of_notMem hx, mul_zero]
        exact tendsto_const_nhds)
  have he := tendsto_nhds_unique (tendsto_pairings_with_memLp_test hw hD) hprod
  have hI₁ : Integrable (fun x => V x * D x) μ := (Lp.memLp V).integrable_mul hD
  have hI₂ : Integrable (fun x => T x * D x) μ := hT.integrable_mul hD
  have hint : (∫ x, (V x - T x) * D x ∂μ) = 0 := by
    rw [show (fun x => (V x - T x) * D x) =
      (fun x => V x * D x - T x * D x) from funext (fun x => sub_mul _ _ _),
      integral_sub hI₁ hI₂]
    exact sub_eq_zero.mpr he
  have hDD : (fun x => (V x - T x) * D x) = fun x => D x ^ 2 := by
    funext x
    by_cases hx : x ∈ s <;> simp [D, hx, pow_two]
  rw [hDD] at hint
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (D x)) hD.integrable_sq).mp hint
  filter_upwards [hzero] with x hx hxs
  have hDx : D x = 0 := sq_eq_zero_iff.mp hx
  simpa only [D, T, indicator_of_mem hxs, sub_eq_zero] using hDx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.LocalInverseConvergence ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem inverse_tendsto_of_locally_uniform_open_embeddings
    (hsch : PlanarSchoenflies)
    {G : Set ℂ} (hG : IsOpen G) {f : ℂ → ℂ} (hf : ContinuousOn f G)
    (hfo : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hfi : InjOn f G)
    (Gn : ℕ → Set ℂ) (hGn : ∀ n, IsOpen (Gn n)) (fn gn : ℕ → ℂ → ℂ)
    (hfn : ∀ n, ContinuousOn (fn n) (Gn n))
    (hfno : ∀ n S, IsOpen S → S ⊆ Gn n → IsOpen (fn n '' S))
    (hfni : ∀ n, InjOn (fn n) (Gn n))
    (hleft : ∀ n x, x ∈ Gn n → gn n (fn n x) = x)
    (hlim : TendstoLocallyUniformlyOn fn f atTop G)
    (hretain : ∀ K : Set ℂ, IsCompact K → K ⊆ G → ∀ᶠ n in atTop, K ⊆ Gn n)
    {x : ℂ} (hx : x ∈ G) : Tendsto (fun n => gn n (f x)) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hx)
  let δ := min r (ε / 2)
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hδr : δ ≤ r := min_le_left _ _
  have hδε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let H := roundJordanAt x δ hδ
  have hHG : closure (jordanInterior H) ⊆ G := by
    rw [show H = roundJordanAt x δ hδ from rfl, roundJordanAt_closure]
    exact (closedBall_subset_closedBall hδr).trans hrG
  have hxH : x ∈ jordanInterior H := by
    rw [show H = roundJordanAt x δ hδ from rfl, roundJordanAt_interior]
    exact mem_ball_self hδ
  have hsub := eventually_compact_subset_image_jordan_disk hsch hG hf hfo hfi Gn hGn fn
    hfn hfno hfni hlim H hHG
    (hretain _ (isCompact_closure_jordanInterior H) hHG) isCompact_singleton
    (singleton_subset_iff.mpr (mem_image_of_mem f hxH))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsub.and (hretain _ (isCompact_closure_jordanInterior H) hHG))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hz, he⟩ := (hN n hn).1 (mem_singleton (f x))
  have hzG := (hN n hn).2 (subset_closure hz)
  rw [← he, hleft n z hzG]
  have hzδ : dist z x < δ := by
    simpa only [H, roundJordanAt_interior, mem_ball] using hz
  exact hzδ.trans hδε
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ActualInverseConvergence ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (A : AssignedRealModelLimit M)
theorem inverse_tendsto (hsch : PlanarSchoenflies) (hG : IsOpen G)
    {x : ℂ} (hx : (x : Sphere) ∈ G) :
    Tendsto (fun n => finiteCoord ((M.stages (A.subsequence n)).inverse (A.function x)))
      atTop (𝓝 x) := by
  let _ : ∀ n, Fintype (M.stages (A.subsequence n)).indices :=
    fun n => (M.stages (A.subsequence n)).finite_indices.fintype
  have hf := A.plane_open_embedding hG
  let Gn (n : ℕ) : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹'
    openCompletedRegion (M.stages (A.subsequence n)).terminals.H
  have hd (n : ℕ) := (M.stages (A.subsequence n)).equivalence.finite_open_embedding
    (M.stages (A.subsequence n)).source_infty (M.stages (A.subsequence n)).principal.1
    (M.stages (A.subsequence n)).circle_domain.1
  apply inverse_tendsto_of_locally_uniform_open_embeddings hsch
    (hG.preimage OnePoint.continuous_coe) hf.1 hf.2.1 hf.2.2 Gn
    (fun n => (isOpen_openCompletedRegion (M.stages (A.subsequence n)).terminals.H).preimage
      OnePoint.continuous_coe)
    (fun n z => finiteCoord ((M.stages (A.subsequence n)).forward z))
    (fun n z => finiteCoord ((M.stages (A.subsequence n)).inverse z))
    (fun n => (hd n).1) (fun n => (hd n).2.1) (fun n => (hd n).2.2)
    ?_ A.converges ?_ hx
  · intro n z hz
    rw [coe_finiteCoord ((M.stages (A.subsequence n)).equivalence.finite_forward
      (M.stages (A.subsequence n)).source_infty (M.stages (A.subsequence n)).principal.1 hz),
      (M.stages (A.subsequence n)).equivalence.left_inv _ hz, finiteCoord_coe]
  · intro K hK hKG
    have hsub : ((↑) : ℂ → Sphere) '' K ⊆ G := by
      rintro _ ⟨z, hz, rfl⟩
      exact hKG hz
    filter_upwards [A.strict.tendsto_atTop (M.eventually_model_contains
      (hK.image OnePoint.continuous_coe) hsub)] with n hn
    exact fun z hz => hn (mem_image_of_mem _ hz)
end CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakPairEnergy ===
section
open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem paired_hilbert_energy_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ : ℕ → E} {v₁ v₂ : E} {B : ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ‖u₁ n‖ ^ 2 + ‖u₂ n‖ ^ 2 ≤ B + ε n)
    (h₁ : Tendsto (fun n => inner ℝ (u₁ n) v₁) atTop (𝓝 (‖v₁‖ ^ 2)))
    (h₂ : Tendsto (fun n => inner ℝ (u₂ n) v₂) atTop (𝓝 (‖v₂‖ ^ 2))) :
    ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ≤ B := by
  have hlim := ((h₁.add h₂).const_mul 2).sub
    (tendsto_const_nhds (x := ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2))
  have hle : ∀ᶠ n in atTop,
      2 * (inner ℝ (u₁ n) v₁ + inner ℝ (u₂ n) v₂) -
        (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) ≤ B + ε n := by
    filter_upwards [hbound] with n hn
    have hpos₁ := sq_nonneg ‖u₁ n - v₁‖
    have hpos₂ := sq_nonneg ‖u₂ n - v₂‖
    rw [norm_sub_sq_real] at hpos₁ hpos₂
    linarith
  have h := le_of_tendsto_of_tendsto hlim (tendsto_const_nhds.add hε) hle
  linarith
theorem paired_L2_energy_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u₁ u₂ : ℕ → X → ℝ} (hu₁ : ∀ n, MemLp (u₁ n) 2 μ)
    (hu₂ : ∀ n, MemLp (u₂ n) 2 μ)
    (G₁ G₂ : Lp ℝ 2 μ) {B : ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop,
      (∫ x, (u₁ n x) ^ 2 + (u₂ n x) ^ 2 ∂μ) ≤ B + ε n)
    (h₁ : Tendsto (fun n => ∫ x, u₁ n x * G₁ x ∂μ) atTop
      (𝓝 (∫ x, G₁ x * G₁ x ∂μ)))
    (h₂ : Tendsto (fun n => ∫ x, u₂ n x * G₂ x ∂μ) atTop
      (𝓝 (∫ x, G₂ x * G₂ x ∂μ))) :
    (∫ x, G₁ x ^ 2 + G₂ x ^ 2 ∂μ) ≤ B := by
  have hnorm (G : Lp ℝ 2 μ) : (∫ x, G x ^ 2 ∂μ) = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  have hpair (u : X → ℝ) (hu : MemLp u 2 μ) (G : Lp ℝ 2 μ) :
      inner ℝ (hu.toLp u) G = ∫ x, u x * G x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    simp only [Real.inner_apply, hx]
  have hnormu (u : X → ℝ) (hu : MemLp u 2 μ) :
      ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
    rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_toReal_sq hu]
  rw [integral_add (Lp.memLp G₁).integrable_sq (Lp.memLp G₂).integrable_sq,
    hnorm, hnorm]
  apply paired_hilbert_energy_le (u₁ := fun n => (hu₁ n).toLp (u₁ n))
    (u₂ := fun n => (hu₂ n).toLp (u₂ n)) hε
  · filter_upwards [hbound] with n hn
    simpa only [hnormu, integral_add (hu₁ n).integrable_sq (hu₂ n).integrable_sq] using hn
  · simpa only [hpair, ← hnorm, pow_two] using h₁
  · simpa only [hpair, ← hnorm, pow_two] using h₂
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarWeakEnergy ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem filled_weak_energy_le (i : Fin m) (F : ∀ n, R.HoleFilling i n)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (G₁ G₂ : Lp ℝ 2 (volume : Measure ℂ))
    (h₁ : ∀ w : Lp ℝ 2 (volume : Measure ℂ),
      Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z 1 * w z)
        atTop (𝓝 (∫ z, G₁ z * w z)))
    (h₂ : ∀ w : Lp ℝ 2 (volume : Measure ℂ),
      Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z Complex.I * w z)
        atTop (𝓝 (∫ z, G₂ z * w z))) :
    (∫ z, G₁ z ^ 2 + G₂ z ^ 2) ≤
      ∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hσ.tendsto_atTop.eventually (R.eventually_filled_global_energy i))
  have ht : StrictMono (fun n : ℕ => N + n) :=
    fun a b hab => Nat.add_lt_add_left hab N
  let u₁ : ℕ → ℂ → ℝ := fun n z => fderiv ℝ (F (σ (N + n))).filled z 1
  let u₂ : ℕ → ℂ → ℝ := fun n z => fderiv ℝ (F (σ (N + n))).filled z Complex.I
  have hi (n : ℕ) := memLp_partials_of_integrable_euclidean_energy
    (hN (N + n) (Nat.le_add_right N n) (F (σ (N + n)))).1
  apply paired_L2_energy_le (u₁ := u₁) (u₂ := u₂)
    (fun n => (hi n).1) (fun n => (hi n).2) G₁ G₂
    (modelError_tendsto.comp (hσ.comp ht).tendsto_atTop)
  · exact Eventually.of_forall fun n =>
      (hN (N + n) (Nat.le_add_right N n) (F (σ (N + n)))).2.le
  · exact (h₁ G₁).comp ht.tendsto_atTop
  · exact (h₂ G₂).comp ht.tendsto_atTop
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FilledScalarTestIntegrals ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem eventually_filled_test_integrals (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n, ∀ φ : ℂ → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun z => F.filled z * fderiv ℝ φ z 1) ∧
      Integrable (fun z => fderiv ℝ F.filled z 1 * φ z) ∧
      Integrable (fun z => F.filled z * fderiv ℝ φ z Complex.I) ∧
      Integrable (fun z => fderiv ℝ F.filled z Complex.I * φ z) := by
  filter_upwards [R.eventually_filled_partials_memLp i] with n hn F φ hφ hs
  have hF : ∀ᵐ z ∂(volume : Measure ℂ), ‖F.filled z‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (F.filled_mem z).1]
      exact (F.filled_mem z).2
  have hc (v : ℂ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ht (v : ℂ) : Integrable (fun z => F.filled z * fderiv ℝ φ z v) :=
    ((hc v).integrable_of_hasCompactSupport (hs.fderiv_apply (𝕜 := ℝ) v)).bdd_mul
      F.filled_measurable.aestronglyMeasurable hF
  have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  exact ⟨ht 1, (hn F).1.integrable_mul hφ₂, ht Complex.I, (hn F).2.integrable_mul hφ₂⟩
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalGradientMajorant ===
section
open Set Function Filter Metric MeasureTheory
namespace CircleDomainRigidity
 theorem exists_integrable_gradient_majorant_on_square
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ}
    (he : IntegrableOn (euclideanGradientEnergy v) U) {L : ℝ} (hL : 0 ≤ L) :
    ∃ ρ : ℂ → ℝ, Integrable ρ ∧ ∀ z ∈ U,
      |z.re| ≤ L → |z.im| ≤ L → euclideanGradientNorm v z ≤ ρ z := by
  let E := U ∩ closedBall (0 : ℂ) (2 * L)
  let ρ := E.indicator (euclideanGradientNorm v)
  have hm : MeasurableSet E := hU.measurableSet.inter measurableSet_closedBall
  have he' : IntegrableOn (euclideanGradientEnergy v) E := he.mono_set inter_subset_left
  have hρ := memLp_indicator_euclideanGradientNorm hm he'
  have hp : ∀ z, 0 ≤ ρ z := fun z => indicator_nonneg
    (fun _ _ => Real.sqrt_nonneg _) z
  have hs : support ρ ⊆ closedBall 0 (2 * L) := by
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem (fun he : z ∈ E => h he.2) _)
  refine ⟨ρ, (integral_le_disk_L2 (mul_nonneg (by norm_num) hL) hρ hp hs).1, ?_⟩
  intro z hz hre him
  have hnorm : ‖z‖ ≤ 2 * L := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hE : z ∈ E := ⟨hz, by simpa only [mem_closedBall, dist_zero_right] using hnorm⟩
  change euclideanGradientNorm v z ≤ E.indicator (euclideanGradientNorm v) z
  rw [indicator_of_mem hE]
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ParallelJumpIntegral ===
section
open Set Function MeasureTheory
namespace CircleDomainRigidity
 theorem integral_bound_of_parallel_disk_errors
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (C : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hline : ∀ᵐ y : ℝ,
      |(∫ x : ℝ, f (x, y)) + (∫ x : ℝ, g (x, y))| ≤
        2 * C * ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y) :
    |(∫ p, f p) + (∫ p, g p)| ≤ 4 * C * ∑ i, r i * A i := by
  have hf' : Integrable f ((volume : Measure ℝ).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hg' : Integrable g ((volume : Measure ℝ).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hg
  have hi := hf'.integral_prod_right.add hg'.integral_prod_right
  have hc (i : I) : Integrable
      ((Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ : ℝ => A i)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hcost := (integrable_finsetSum Finset.univ (fun i _ => hc i)).const_mul (2 * C)
  calc
    _ = |∫ y : ℝ, (∫ x : ℝ, f (x, y)) + (∫ x : ℝ, g (x, y))| := by
      rw [integral_add hf'.integral_prod_right hg'.integral_prod_right,
        ← integral_prod_symm _ hf', ← integral_prod_symm _ hg', ← Measure.volume_eq_prod]
    _ ≤ ∫ y : ℝ, |(∫ x : ℝ, f (x, y)) + (∫ x : ℝ, g (x, y))| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, 2 * C * ∑ i,
        (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y :=
      integral_mono_ae hi.abs hcost hline
    _ = 4 * C * ∑ i, r i * A i := by
      rw [integral_const_mul, integral_parallel_disk_tolls c r A hr]
      have he : (∑ i, 2 * r i * A i) = 2 * ∑ i, r i * A i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [he]
      ring
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteGapGeometry ===
section
open Set Function
namespace CircleDomainRigidity
 theorem gapsAfterHoles_subset_residual {n : ℕ} {a b : ℝ} (H : Fin n → ℝ × ℝ)
    (hinside : ∀ i, a < (H i).1 ∧ (H i).1 ≤ (H i).2 ∧ (H i).2 < b)
    (hsep : ∀ i j, i < j → (H i).2 < (H j).1) (i : Fin (n + 1)) :
    Ioo (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ⊆
      Icc a b ∩ (⋃ j, Icc (H j).1 (H j).2)ᶜ := by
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
  have hleft : a ≤ (gapsAfterHoles a b H i).1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · exact (hinside j).1.le.trans (hinside j).2.1
  have hright : (gapsAfterHoles a b H i).2 ≤ b := by
    refine Fin.lastCases (motive := fun j : Fin (n + 1) =>
      (gapsAfterHoles a b H j).2 ≤ b) ?_ (fun j => ?_) i
    · simp only [gapsAfterHoles_last_snd, le_refl]
    · simpa only [gapsAfterHoles_castSucc_snd] using (hinside j).2.1.trans (hinside j).2.2.le
  intro x hx
  refine ⟨⟨hleft.trans hx.1.le, hx.2.le.trans hright⟩, ?_⟩
  intro h
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  exact gapsAfterHoles_avoid a b H hfirst hlast i hx j hj
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteGapIntegration ===
section
open Set Function MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem sum_gap_differences (n : ℕ) (left right : Fin (n + 1) → ℝ) :
    (∑ i, (right i - left i)) = right (Fin.last n) - left 0 +
      ∑ i : Fin n, (right i.castSucc - left i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i => left i.castSucc) (fun i => right i.castSucc)
    rw [Fin.sum_univ_castSucc (fun i : Fin (n + 2) => right i - left i), h,
      Fin.sum_univ_castSucc (fun i : Fin (n + 1) => right i.castSucc - left i.succ)]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last]
    ring
theorem filled_gap_boundary_identity
    (n : ℕ) (a b left right : Fin (n + 1) → ℝ) (value : Fin n → ℝ)
    (ha : a 0 = 0) (hb : b (Fin.last n) = 0) :
    (∑ i, (right i * b i - left i * a i)) +
      (∑ i : Fin n, value i * (a i.succ - b i.castSucc)) =
    ∑ i : Fin n, ((right i.castSucc - value i) * b i.castSucc +
      (value i - left i.succ) * a i.succ) := by
  rw [sum_gap_differences n (fun i => left i * a i) (fun i => right i * b i), ha, hb]
  simp only [mul_zero, sub_self, zero_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem filled_gap_boundary_bound
    (n : ℕ) (a b left right : Fin (n + 1) → ℝ) (value A : Fin n → ℝ) (C : ℝ)
    (ha : a 0 = 0) (hb : b (Fin.last n) = 0) (_hC : 0 ≤ C)
    (hA : ∀ i, 0 ≤ A i)
    (hleft : ∀ i, |right i.castSucc - value i| ≤ A i)
    (hright : ∀ i, |value i - left i.succ| ≤ A i)
    (hφleft : ∀ i : Fin n, |b i.castSucc| ≤ C) (hφright : ∀ i : Fin n, |a i.succ| ≤ C) :
    |(∑ i, (right i * b i - left i * a i)) +
      (∑ i : Fin n, value i * (a i.succ - b i.castSucc))| ≤
        2 * C * ∑ i, A i := by
  rw [filled_gap_boundary_identity n a b left right value ha hb]
  calc
    _ ≤ ∑ i : Fin n, |(right i.castSucc - value i) * b i.castSucc +
        (value i - left i.succ) * a i.succ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 2 * C * A i := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := mul_le_mul (hleft i) (hφleft i) (abs_nonneg _) (hA i)
      have h₂ := mul_le_mul (hright i) (hφright i) (abs_nonneg _) (hA i)
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      nlinarith
    _ = _ := by rw [Finset.mul_sum]
theorem integration_by_parts_with_filled_gaps
    (n : ℕ) (a b : Fin (n + 1) → ℝ) (g : Fin (n + 1) → ℝ → ℝ)
    (value A : Fin n → ℝ) (φ : ℝ → ℝ) (C : ℝ)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (g i) (a i) (b i))
    (hφ : ContDiff ℝ 1 φ) (hzero : φ (a 0) = 0) (hone : φ (b (Fin.last n)) = 0)
    (hC : 0 ≤ C) (hA : ∀ i, 0 ≤ A i)
    (hleft : ∀ i, |g i.castSucc (b i.castSucc) - value i| ≤ A i)
    (hright : ∀ i, |value i - g i.succ (a i.succ)| ≤ A i)
    (hφleft : ∀ i : Fin n, |φ (b i.castSucc)| ≤ C)
    (hφright : ∀ i : Fin n, |φ (a i.succ)| ≤ C) :
    |(∑ i, ((∫ x in a i..b i, g i x * deriv φ x) +
      (∫ x in a i..b i, deriv (g i) x * φ x))) +
      (∑ i : Fin n, value i * (φ (a i.succ) - φ (b i.castSucc)))| ≤
        2 * C * ∑ i, A i := by
  have he (i : Fin (n + 1)) :
      (∫ x in a i..b i, g i x * deriv φ x) + (∫ x in a i..b i, deriv (g i) x * φ x) =
        g i (b i) * φ (b i) - g i (a i) * φ (a i) := by
    have h := (hg i).integral_mul_deriv_eq_deriv_mul
      hφ.contDiffOn.absolutelyContinuousOnInterval
    linarith
  simp_rw [he]
  exact filled_gap_boundary_bound n (fun i => φ (a i)) (fun i => φ (b i))
    (fun i => g i (a i)) (fun i => g i (b i)) value A C hzero hone hC hA
    hleft hright hφleft hφright
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteIntervalSplitting ===
section
open Set Function MeasureTheory
namespace CircleDomainRigidity
 theorem sum_integral_gaps_and_holes (n : ℕ) (a b : Fin (n + 1) → ℝ) (h : ℝ → ℝ)
    (hia : ∀ i, IntervalIntegrable h volume (a 0) (a i))
    (hib : ∀ i, IntervalIntegrable h volume (a 0) (b i)) :
    (∑ i, ∫ x in a i..b i, h x) +
      (∑ i : Fin n, ∫ x in b i.castSucc..a i.succ, h x) =
      ∫ x in a 0..b (Fin.last n), h x := by
  let F := fun t => ∫ x in a 0..t, h x
  have heq {u v : ℝ} (hu : IntervalIntegrable h volume (a 0) u)
      (hv : IntervalIntegrable h volume (a 0) v) :
      (∫ x in u..v, h x) = F v - F u :=
    (intervalIntegral.integral_interval_sub_left hv hu).symm
  simp_rw [heq (hia _) (hib _), heq (hib _) (hia _)]
  rw [sum_gap_differences n (fun i => F (a i)) (fun i => F (b i)), add_assoc,
    ← Finset.sum_add_distrib]
  have hz : (∑ i : Fin n, ((F (b i.castSucc) - F (a i.succ)) +
      (F (a i.succ) - F (b i.castSucc)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    ring
  rw [hz, add_zero]
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OpenGapIntegration ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem clipped_integration_by_parts_from_open_gaps
    (n : ℕ) (a b : Fin (n + 1) → ℝ) (f d : ℝ → ℝ)
    (value A : Fin n → ℝ) (φ : ℝ → ℝ) (C : ℝ)
    (hab : ∀ i, a i < b i)
    (hd : ∀ i x, x ∈ Ioo (a i) (b i) → HasDerivAt f (d x) x)
    (hi : ∀ i, IntervalIntegrable d volume (a i) (b i))
    (hφ : ContDiff ℝ 1 φ) (hzero : φ (a 0) = 0) (hone : φ (b (Fin.last n)) = 0)
    (hC : 0 ≤ C) (hA : ∀ i, 0 ≤ A i)
    (hleft : ∀ (i : Fin n) u,
      Tendsto f (𝓝[Ioo (a i.castSucc) (b i.castSucc)] (b i.castSucc)) (𝓝 u) →
      |u - value i| ≤ A i)
    (hright : ∀ (i : Fin n) u,
      Tendsto f (𝓝[Ioo (a i.succ) (b i.succ)] (a i.succ)) (𝓝 u) →
      |value i - u| ≤ A i)
    (hφleft : ∀ i : Fin n, |φ (b i.castSucc)| ≤ C)
    (hφright : ∀ i : Fin n, |φ (a i.succ)| ≤ C) :
    |(∑ i, ((∫ x in a i..b i, clipScalar (f x) * deriv φ x) +
      (∫ x in a i..b i, deriv (clipScalar ∘ f) x * φ x))) +
      (∑ i : Fin n, clipScalar (value i) * (φ (a i.succ) - φ (b i.castSucc)))| ≤
        2 * C * ∑ i, A i := by
  choose g hg heq hl hr using fun i =>
    exists_absolutelyContinuous_extension_of_integrable_derivative (hab i) (hd i) (hi i)
  have hclip (i : Fin (n + 1)) :
      AbsolutelyContinuousOnInterval (clipScalar ∘ g i) (a i) (b i) :=
    (absolutelyContinuousOnInterval_iff _ _ _).mpr fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp (hg i) ε hε
      refine ⟨δ, hδ, fun E hE hsum => lt_of_le_of_lt ?_ (h E hE hsum)⟩
      exact Finset.sum_le_sum fun j _ => by
        simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
          clipScalar_lipschitz.dist_le_mul (g i (E.2 j).1) (g i (E.2 j).2)
  have hevent (i : Fin (n + 1)) (x : ℝ) (hx : x ∈ Ioo (a i) (b i)) :
      (clipScalar ∘ g i) =ᶠ[𝓝 x] (clipScalar ∘ f) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact congrArg clipScalar (heq i hz)
  have hfun (i : Fin (n + 1)) :
      (∫ x in a i..b i, (clipScalar ∘ g i) x * deriv φ x) =
        ∫ x in a i..b i, clipScalar (f x) * deriv φ x := by
    rw [intervalIntegral.integral_of_le (hab i).le, intervalIntegral.integral_of_le (hab i).le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => congrArg (fun v => v * deriv φ x) (hevent i x hx).eq_of_nhds
  have hderiv (i : Fin (n + 1)) :
      (∫ x in a i..b i, deriv (clipScalar ∘ g i) x * φ x) =
        ∫ x in a i..b i, deriv (clipScalar ∘ f) x * φ x := by
    rw [intervalIntegral.integral_of_le (hab i).le, intervalIntegral.integral_of_le (hab i).le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => congrArg (fun v => v * φ x) (hevent i x hx).deriv_eq
  have hbound := integration_by_parts_with_filled_gaps n a b (fun i => clipScalar ∘ g i)
    (clipScalar ∘ value) A φ C hclip hφ hzero hone hC hA
    (fun i => (by
      have h := clipScalar_lipschitz.dist_le_mul (g i.castSucc (b i.castSucc)) (value i)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans (hleft i _ (hr i.castSucc))))
    (fun i => (by
      have h := clipScalar_lipschitz.dist_le_mul (value i) (g i.succ (a i.succ))
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans (hright i _ (hl i.succ))))
    hφleft hφright
  simp_rw [hfun, hderiv] at hbound
  simpa only [comp_apply] using hbound
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FilledGapIntegration ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : EqOn f g (Ioo a b)) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h
 theorem filled_gap_integration_bound
    (n : ℕ) (a b : Fin (n + 1) → ℝ) (f d F : ℝ → ℝ)
    (value A : Fin n → ℝ) (φ : ℝ → ℝ) (C : ℝ)
    (hab : ∀ i, a i < b i) (hholes : ∀ i : Fin n, b i.castSucc ≤ a i.succ)
    (hd : ∀ i x, x ∈ Ioo (a i) (b i) → HasDerivAt f (d x) x)
    (hi : ∀ i, IntervalIntegrable d volume (a i) (b i))
    (hF : ∀ i, EqOn F (clipScalar ∘ f) (Ioo (a i) (b i)))
    (hfill : ∀ i : Fin n, EqOn F (fun _ => clipScalar (value i))
      (Ioo (b i.castSucc) (a i.succ)))
    (hφ : ContDiff ℝ 1 φ) (hzero : φ (a 0) = 0) (hone : φ (b (Fin.last n)) = 0)
    (hint : Integrable (fun x => F x * deriv φ x))
    (hdint : Integrable (fun x => deriv F x * φ x))
    (hC : 0 ≤ C) (hA : ∀ i, 0 ≤ A i)
    (hleft : ∀ (i : Fin n) u,
      Tendsto f (𝓝[Ioo (a i.castSucc) (b i.castSucc)] (b i.castSucc)) (𝓝 u) →
      |u - value i| ≤ A i)
    (hright : ∀ (i : Fin n) u,
      Tendsto f (𝓝[Ioo (a i.succ) (b i.succ)] (a i.succ)) (𝓝 u) →
      |value i - u| ≤ A i)
    (hφleft : ∀ i : Fin n, |φ (b i.castSucc)| ≤ C)
    (hφright : ∀ i : Fin n, |φ (a i.succ)| ≤ C) :
    |(∫ x in a 0..b (Fin.last n), F x * deriv φ x) +
      (∫ x in a 0..b (Fin.last n), deriv F x * φ x)| ≤ 2 * C * ∑ i, A i := by
  have hgap₁ (i : Fin (n + 1)) :
      (∫ x in a i..b i, F x * deriv φ x) =
        ∫ x in a i..b i, clipScalar (f x) * deriv φ x :=
    intervalIntegral_congr_Ioo (hab i).le fun x hx =>
      congrArg (fun t => t * deriv φ x) (hF i hx)
  have hgap₂ (i : Fin (n + 1)) :
      (∫ x in a i..b i, deriv F x * φ x) =
        ∫ x in a i..b i, deriv (clipScalar ∘ f) x * φ x := by
    apply intervalIntegral_congr_Ioo (hab i).le
    intro x hx
    have he : F =ᶠ[𝓝 x] clipScalar ∘ f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact hF i hz
    exact congrArg (fun t => t * φ x) he.deriv_eq
  have hhole₁ (i : Fin n) :
      (∫ x in b i.castSucc..a i.succ, F x * deriv φ x) =
        clipScalar (value i) * (φ (a i.succ) - φ (b i.castSucc)) := by
    rw [intervalIntegral_congr_Ioo (hholes i)
      (fun x hx => congrArg (fun t => t * deriv φ x) (hfill i hx)),
      intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hhole₂ (i : Fin n) :
      (∫ x in b i.castSucc..a i.succ, deriv F x * φ x) = 0 := by
    trans ∫ x in b i.castSucc..a i.succ, (0 : ℝ)
    · apply intervalIntegral_congr_Ioo (hholes i)
      intro x hx
      have he : F =ᶠ[𝓝 x] fun _ => clipScalar (value i) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
        exact hfill i hz
      change deriv F x * φ x = 0
      rw [he.deriv_eq, deriv_const, zero_mul]
    · simp
  rw [← sum_integral_gaps_and_holes n a b (fun x => F x * deriv φ x)
      (fun _ => hint.intervalIntegrable) (fun _ => hint.intervalIntegrable),
    ← sum_integral_gaps_and_holes n a b (fun x => deriv F x * φ x)
      (fun _ => hdint.intervalIntegrable) (fun _ => hdint.intervalIntegrable)]
  simp_rw [hgap₁, hgap₂, hhole₁, hhole₂]
  rw [Finset.sum_const_zero, add_zero, add_right_comm,
    ← Finset.sum_add_distrib]
  exact clipped_integration_by_parts_from_open_gaps n a b f d value A φ C
    hab hd hi hφ hzero hone hC hA hleft hright hφleft hφright
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.OrderedHoleIntegration ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem filled_integration_of_ordered_holes
    {n : ℕ} {a b : ℝ} (hab : a < b) (H : Fin n → ℝ × ℝ)
    (hinside : ∀ i, a < (H i).1 ∧ (H i).1 ≤ (H i).2 ∧ (H i).2 < b)
    (hsep : ∀ i j, i < j → (H i).2 < (H j).1)
    {f d F ρ : ℝ → ℝ} (value A : Fin n → ℝ)
    (hd : ∀ x ∈ Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ, HasDerivAt f (d x) x)
    (hcd : ContinuousOn d (Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ))
    (hρ : Integrable ρ)
    (hdom : ∀ x ∈ Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ, |d x| ≤ ρ x)
    (hF : EqOn F (clipScalar ∘ f) (Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ))
    (hfill : ∀ i, EqOn F (fun _ => clipScalar (value i)) (Icc (H i).1 (H i).2))
    (hcluster : ∀ i p u, p ∈ Icc (H i).1 (H i).2 →
      MapClusterPt u (𝓝[Icc a b ∩ (⋃ j, Icc (H j).1 (H j).2)ᶜ] p) f →
        |u - value i| ≤ A i)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hzero : φ a = 0) (hone : φ b = 0)
    (hint : Integrable (fun x => F x * deriv φ x))
    (hdint : Integrable (fun x => deriv F x * φ x))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |φ x| ≤ C) (hA : ∀ i, 0 ≤ A i) :
    |(∫ x in a..b, F x * deriv φ x) + (∫ x in a..b, deriv F x * φ x)| ≤
      2 * C * ∑ i, A i := by
  let gap := gapsAfterHoles a b H
  let D := Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ
  have hgap (i : Fin (n + 1)) : (gap i).1 < (gap i).2 :=
    gapsAfterHoles_strict hab H hinside hsep i
  have hgapD (i : Fin (n + 1)) : Ioo (gap i).1 (gap i).2 ⊆ D :=
    gapsAfterHoles_subset_residual H hinside hsep i
  have hgi (i : Fin (n + 1)) : IntervalIntegrable d volume (gap i).1 (gap i).2 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (hgap i).le).mpr
    apply hρ.integrableOn.mono' ((hcd.mono (hgapD i)).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using hdom x (hgapD i hx)
  have hleft (i : Fin n) (u : ℝ)
      (hu : Tendsto f (𝓝[Ioo (gap i.castSucc).1 (gap i.castSucc).2]
        (gap i.castSucc).2) (𝓝 u)) : |u - value i| ≤ A i := by
    have : NeBot (𝓝[Ioo (gap i.castSucc).1 (gap i.castSucc).2] (gap i.castSucc).2) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (hgap i.castSucc).ne]
        exact right_mem_Icc.mpr (hgap i.castSucc).le)
    apply hcluster i (H i).1 u (left_mem_Icc.mpr (hinside i).2.1)
    simpa only [gap, gapsAfterHoles_castSucc_snd] using
      hu.mapClusterPt.mono (nhdsWithin_mono _ (hgapD i.castSucc))
  have hright (i : Fin n) (u : ℝ)
      (hu : Tendsto f (𝓝[Ioo (gap i.succ).1 (gap i.succ).2]
        (gap i.succ).1) (𝓝 u)) : |value i - u| ≤ A i := by
    have : NeBot (𝓝[Ioo (gap i.succ).1 (gap i.succ).2] (gap i.succ).1) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (hgap i.succ).ne]
        exact left_mem_Icc.mpr (hgap i.succ).le)
    rw [abs_sub_comm]
    apply hcluster i (H i).2 u (right_mem_Icc.mpr (hinside i).2.1)
    simpa only [gap, gapsAfterHoles_succ_fst] using
      hu.mapClusterPt.mono (nhdsWithin_mono _ (hgapD i.succ))
  have hb := filled_gap_integration_bound n (fun i => (gap i).1) (fun i => (gap i).2)
    f d F value A φ C hgap
    (by intro i; simpa only [gap, gapsAfterHoles_castSucc_snd, gapsAfterHoles_succ_fst] using (hinside i).2.1)
    (fun i x hx => hd x (hgapD i hx)) hgi (fun i => hF.mono (hgapD i))
    (by
      intro i x hx
      apply hfill i
      simpa only [gap, gapsAfterHoles_castSucc_snd, gapsAfterHoles_succ_fst] using Ioo_subset_Icc_self hx)
    hφ (by simpa only [gap, gapsAfterHoles_zero_fst] using hzero)
    (by simpa only [gap, gapsAfterHoles_last_snd] using hone)
    hint hdint hC hA hleft hright (fun _ => hbound _) (fun _ => hbound _)
  simpa only [gap, gapsAfterHoles_zero_fst, gapsAfterHoles_last_snd] using hb
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskLineIntegration ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem filled_line_integration_through_disks
    {I : Type*} [Fintype I] (c : I → ℂ) (r value A : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {y a b : ℝ} (hab : a < b)
    (ha : a ∈ diskLineDomain c r y) (hb : b ∈ diskLineDomain c r y)
    {f F ρ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (diskLineDomain c r y))
    (hρ : Integrable ρ)
    (hmajor : ∀ x ∈ Icc a b ∩ diskLineDomain c r y, |deriv f x| ≤ ρ x)
    (hF : EqOn F (clipScalar ∘ f) (diskLineDomain c r y))
    (hfill : ∀ i x, (⟨x, y⟩ : ℂ) ∈ closedBall (c i) (r i) → F x = clipScalar (value i))
    (hcluster : ∀ i p u, (⟨p, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[diskLineDomain c r y] p) f → |u - value i| ≤ A i)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hzero : φ a = 0) (hone : φ b = 0)
    (hint : Integrable (fun x => F x * deriv φ x))
    (hdint : Integrable (fun x => deriv F x * φ x))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |φ x| ≤ C) :
    |(∫ x in a..b, F x * deriv φ x) + (∫ x in a..b, deriv F x * φ x)| ≤
      2 * C * ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y := by
  classical
  let K := crossingChords c r y a b
  let H := K.orderEmbOfFin (α := ℝ ×ₗ ℝ) rfl
  have hmem (j : Fin K.card) : H j ∈ K := K.orderEmbOfFin_mem (α := ℝ ×ₗ ℝ) rfl j
  have honto (z : ℝ × ℝ) (hz : z ∈ K) : ∃ j : Fin K.card, H j = z := by
    let z' : (K : Finset (ℝ ×ₗ ℝ)) := ⟨z, hz⟩
    refine ⟨(K.orderIsoOfFin (α := ℝ ×ₗ ℝ) rfl).symm z', ?_⟩
    exact congrArg Subtype.val ((K.orderIsoOfFin (α := ℝ ×ₗ ℝ) rfl).apply_symm_apply z')
  have hcover : (⋃ j, Icc (H j).1 (H j).2) = ⋃ z ∈ K, Icc z.1 z.2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨H j, hmem j, hj⟩
    · intro hx
      obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨j, rfl⟩ := honto z hz
      exact mem_iUnion.mpr ⟨j, hx⟩
  have howner (j : Fin K.card) : ∃ i, i ∈ crossingDisks c r y a b ∧
      horizontalChord (c i) (r i) y = H j := Finset.mem_image.mp (hmem j)
  choose owner howner heq using howner
  have hinside := crossingChords_inside c r hr
    (fun i hi => ha (mem_iUnion.mpr ⟨i, hi⟩))
    (fun i hi => hb (mem_iUnion.mpr ⟨i, hi⟩))
  have hsep := sorted_holes_separated K (fun z hz => (hinside z hz).2.1)
    (crossingChords_disjoint c r hr hdisj)
  let D := Icc a b ∩ (⋃ j, Icc (H j).1 (H j).2)ᶜ
  have hDU : D ⊆ diskLineDomain c r y := by
    intro x hx
    apply (crossingChords_domain c r hr hx.1).mp
    change x ∈ (⋃ z ∈ K, Icc z.1 z.2)ᶜ
    rw [← hcover]
    exact hx.2
  have hD := isOpen_diskLineDomain c r y
  have hchord (j : Fin K.card) {x : ℝ} (hx : x ∈ Icc (H j).1 (H j).2) :
      (⟨x, y⟩ : ℂ) ∈ closedBall (c (owner j)) (r (owner j)) := by
    apply (mem_closedBall_iff_mem_horizontalChord _ (hr _) (crossingDisk_line_hit (howner j))).mpr
    simpa only [heq j] using hx
  have hpay := filled_integration_of_ordered_holes hab H
    (fun j => hinside _ (hmem j)) hsep (fun j => value (owner j))
    (fun j => chordToll c r A y a b (H j))
    (fun x hx => (hf.contDiffAt (hD.mem_nhds (hDU hx))).differentiableAt (by norm_num) |>.hasDerivAt)
    ((hf.continuousOn_deriv_of_isOpen hD le_rfl).mono hDU) hρ
    (fun x hx => hmajor x ⟨hx.1, hDU hx⟩)
    (hF.mono hDU) (fun j x hx => hfill _ x (hchord j hx))
    (by
      intro j p u hp hu
      exact (hcluster (owner j) p u (hchord j hp)
        (hu.mono (nhdsWithin_mono _ hDU))).trans (by
          simpa only [heq j] using le_chordToll c r A y a b hA (howner j)))
    hφ hzero hone hint hdint hC hbound (fun j => (hA _).trans (by
      simpa only [heq j] using le_chordToll c r A y a b hA (howner j)))
  have hsum : (∑ j : Fin K.card, chordToll c r A y a b (H j)) =
      ∑ z ∈ K, chordToll c r A y a b z := by
    apply Finset.sum_bij (fun j _ => H j)
    · exact fun j _ => hmem j
    · exact fun i _ j _ hij => H.injective hij
    · intro z hz
      obtain ⟨j, hj⟩ := honto z hz
      exact ⟨j, Finset.mem_univ _, hj⟩
    · exact fun _ _ => rfl
  have hpaid := hpay.trans_eq (congrArg (fun t : ℝ => 2 * C * t) hsum)
  exact hpaid.trans (mul_le_mul_of_nonneg_left
    (sum_chordToll_le_line_hits c r A y a b hA) (mul_nonneg (by norm_num) hC))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactLineJump ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem filled_line_integration_through_disks_univ
    {I : Type*} [Fintype I] (c : I → ℂ) (r value A : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {y a b : ℝ} (hab : a < b)
    (ha : a ∈ diskLineDomain c r y) (hb : b ∈ diskLineDomain c r y)
    {f F ρ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (diskLineDomain c r y))
    (hρ : Integrable ρ)
    (hmajor : ∀ x ∈ Icc a b ∩ diskLineDomain c r y, |deriv f x| ≤ ρ x)
    (hF : EqOn F (clipScalar ∘ f) (diskLineDomain c r y))
    (hfill : ∀ i x, (⟨x, y⟩ : ℂ) ∈ closedBall (c i) (r i) → F x = clipScalar (value i))
    (hcluster : ∀ i p u, (⟨p, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[diskLineDomain c r y] p) f → |u - value i| ≤ A i)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ioo a b)
    (hint : Integrable (fun x => F x * deriv φ x))
    (hdint : Integrable (fun x => deriv F x * φ x))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |φ x| ≤ C) :
    |(∫ x, F x * deriv φ x) + (∫ x, deriv F x * φ x)| ≤
      2 * C * ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y := by
  have hzero : φ a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro h; exact (lt_irrefl a) (hsupp h).1)
  have hone : φ b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro h; exact (lt_irrefl b) (hsupp h).2)
  have hs₁ : support (fun x => F x * deriv φ x) ⊆ Ioc a b := by
    intro x hx
    have hder : x ∈ support (deriv φ) := by
      intro h
      exact hx (by simp [h])
    exact Ioo_subset_Ioc_self (hsupp (support_deriv_subset hder))
  have hs₂ : support (fun x => deriv F x * φ x) ⊆ Ioc a b := by
    intro x hx
    have hφx : x ∈ support φ := by
      intro h
      exact hx (by simp [h])
    exact Ioo_subset_Ioc_self (hsupp (subset_tsupport φ hφx))
  have h := filled_line_integration_through_disks c r value A hr hA hdisj hab ha hb
    hf hρ hmajor hF hfill hcluster hφ hzero hone hint hdint hC hbound
  simpa only [intervalIntegral.integral_eq_integral_of_support_subset hs₁,
    intervalIntegral.integral_eq_integral_of_support_subset hs₂] using h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarFilledJump ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem planar_filled_horizontal_jump_of_density
    {I : Type*} [Fintype I] (c : I → ℂ) (r value A : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {L : ℝ} (hL : 0 < L) (hsub : ∀ i, closedBall (c i) (r i) ⊆ ball 0 L)
    {v F ρ G : ℂ → ℝ}
    (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    (hρ : Integrable ρ)
    (hmajor : ∀ z ∈ (⋃ i, closedBall (c i) (r i))ᶜ,
      |z.re| ≤ L → |z.im| ≤ L → euclideanGradientNorm v z ≤ ρ z)
    (hF : EqOn F (clipScalar ∘ v) (⋃ i, closedBall (c i) (r i))ᶜ)
    (hfill : ∀ i, EqOn F (fun _ => clipScalar (value i)) (closedBall (c i) (r i)))
    (hcluster : ∀ i p t, p ∈ closedBall (c i) (r i) →
      MapClusterPt t (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v → |t - value i| ≤ A i)
    (hrep : ∀ᵐ z ∂(volume : Measure ℂ),
      deriv (F ∘ horizontalLine z.im) z.re = G z)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 L)
    (hint : Integrable (fun z => F z * fderiv ℝ φ z 1))
    (hdint : Integrable (fun z => G z * φ z))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ z, |φ z| ≤ C) :
    |(∫ z, F z * fderiv ℝ φ z 1) + (∫ z, G z * φ z)| ≤
      4 * C * ∑ i, r i * A i := by
  let e := Complex.equivRealProdCLM.symm
  have hmp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  let f : ℝ × ℝ → ℝ := fun p => F (e p) * fderiv ℝ φ (e p) 1
  let g : ℝ × ℝ → ℝ := fun p => G (e p) * φ (e p)
  have hf : Integrable f := (hmp.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hg : Integrable g := (hmp.integrable_comp hdint.aestronglyMeasurable).mpr hdint
  have hρp : Integrable (fun p : ℝ × ℝ => ρ (e p)) :=
    (hmp.integrable_comp hρ.aestronglyMeasurable).mpr hρ
  have hp : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      deriv (F ∘ horizontalLine p.2) p.1 = G (e p) :=
    hmp.quasiMeasurePreserving.ae hrep
  rw [Measure.volume_eq_prod] at hp
  have hpy := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have hU : IsOpen (⋃ i, closedBall (c i) (r i))ᶜ :=
    (isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)).isOpen_compl
  have hφd (x y : ℝ) : deriv (φ ∘ horizontalLine y) x = fderiv ℝ φ (horizontalLine y x) 1 :=
    ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_horizontalLine x y)).deriv
  have hsline (y : ℝ) : tsupport (φ ∘ horizontalLine y) ⊆ Ioo (-L) L := by
    intro x hx
    have hz := hsupp (tsupport_comp_subset_preimage φ (continuous_horizontalLine y) hx)
    have ha : |x| < L := (Complex.abs_re_le_norm (horizontalLine y x)).trans_lt
      (by simpa only [mem_ball, dist_zero_right, horizontalLine] using hz)
    exact abs_lt.mp ha
  have hend (y : ℝ) (x : ℝ) (hx : |x| = L) : x ∈ diskLineDomain c r y := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    have hz := hsub j hj
    have ha := Complex.abs_re_le_norm (horizontalLine y x)
    have hb : ‖horizontalLine y x‖ < L := by simpa only [mem_ball, dist_zero_right, horizontalLine] using hz
    change |x| ≤ _ at ha
    rw [hx] at ha
    exact (not_lt_of_ge ha) hb
  have hline : ∀ᵐ y : ℝ,
      |(∫ x : ℝ, f (x, y)) + (∫ x : ℝ, g (x, y))| ≤
        2 * C * ∑ j, (Icc ((c j).im - r j) ((c j).im + r j)).indicator (fun _ => A j) y := by
    filter_upwards [hf.prod_left_ae, hg.prod_left_ae, hρp.prod_left_ae, hpy] with y hfy hgy hρy hry
    by_cases hy : y ∈ Icc (-L) L
    · have h₁ : (∫ x, (F ∘ horizontalLine y) x * deriv (φ ∘ horizontalLine y) x) =
          ∫ x, f (x, y) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          congrArg (fun t => F (horizontalLine y x) * t) (hφd x y)
      have h₂ : (∫ x, deriv (F ∘ horizontalLine y) x * (φ ∘ horizontalLine y) x) =
          ∫ x, g (x, y) := by
        apply integral_congr_ae
        filter_upwards [hry] with x hx
        exact congrArg (fun t => t * φ (horizontalLine y x)) hx
      have hi₁ : Integrable (fun x => (F ∘ horizontalLine y) x * deriv (φ ∘ horizontalLine y) x) := by
        apply hfy.congr
        exact Eventually.of_forall fun x =>
          congrArg (fun t => F (horizontalLine y x) * t) (hφd x y).symm
      have hi₂ : Integrable (fun x => deriv (F ∘ horizontalLine y) x * (φ ∘ horizontalLine y) x) := by
        apply hgy.congr
        filter_upwards [hry] with x hx
        exact congrArg (fun t => t * φ (horizontalLine y x)) hx.symm
      have ht := filled_line_integration_through_disks_univ c r value A hr hA hdisj
        (by linarith : -L < L) (hend y (-L) (by rw [abs_neg, abs_of_pos hL]))
        (hend y L (abs_of_pos hL))
        (hv.comp (contDiff_horizontalLine y).contDiffOn (fun _ hx => hx)) hρy
        (by
          intro x hx
          exact (horizontal_derivative_le_gradient
            ((hv.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by norm_num))).trans
            (hmajor _ hx.2 (abs_le.mpr hx.1) (abs_le.mpr hy)))
        (fun x hx => hF hx) (fun j x hx => hfill j hx)
        (fun j p t hp ht => hcluster j _ t hp (horizontal_cluster_is_planar ht))
        (hφ.comp (contDiff_horizontalLine y)) (hsline y) hi₁ hi₂ hC (fun x => hbound _)
      change |(∫ x, (F ∘ horizontalLine y) x * deriv (φ ∘ horizontalLine y) x) +
        (∫ x, deriv (F ∘ horizontalLine y) x * (φ ∘ horizontalLine y) x)| ≤ _ at ht
      rw [h₁, h₂] at ht
      exact ht
    · have hz (x : ℝ) : horizontalLine y x ∉ tsupport φ := by
        intro hx
        have hn : |y| < L := (Complex.abs_im_le_norm (horizontalLine y x)).trans_lt
          (by simpa only [mem_ball, dist_zero_right] using hsupp hx)
        exact hy ⟨(abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
      have hfzero (x : ℝ) : f (x, y) = 0 := by
        change F _ * fderiv ℝ φ (horizontalLine y x) 1 = 0
        rw [fderiv_of_notMem_tsupport ℝ (hz x), zero_apply, mul_zero]
      have hgzero (x : ℝ) : g (x, y) = 0 := by
        change _ * φ (horizontalLine y x) = 0
        rw [image_eq_zero_of_notMem_tsupport (hz x), mul_zero]
      simp only [hfzero, hgzero, integral_zero, zero_add, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hC)
        (Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hA j) y)
  have hb := integral_bound_of_parallel_disk_errors c r A hr C hf hg hline
  have hfint : (∫ p, f p) = ∫ z, F z * fderiv ℝ φ z 1 := hmp.integral_comp' (fun z : ℂ => F z * fderiv ℝ φ z 1)
  have hgint : (∫ p, g p) = ∫ z, G z * φ z := hmp.integral_comp' (fun z : ℂ => G z * φ z)
  rw [hfint, hgint] at hb
  exact hb
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ClippedDirectionalDerivative ===
section
open Set Function Filter
open scoped Topology
namespace CircleDomainRigidity
 theorem fderiv_clipScalar_eq_ite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {z : E} (hu : ContinuousAt u z) :
    fderiv ℝ (clipScalar ∘ u) z = if u z ∈ Ioo 0 1 then fderiv ℝ u z else 0 := by
  by_cases hz : u z ∈ Ioo 0 1
  · simp only [hz, ↓reduceIte]
    apply EventuallyEq.fderiv_eq
    filter_upwards [hu.tendsto (isOpen_Ioo.mem_nhds hz)] with y hy
    exact clipScalar_eq ⟨hy.1.le, hy.2.le⟩
  · simp only [hz, ↓reduceIte]
    by_cases h0 : u z ≤ 0
    · apply IsLocalMin.fderiv_eq_zero
      exact Eventually.of_forall fun y => by
        change clipScalar (u z) ≤ clipScalar (u y)
        rw [clipScalar_of_nonpos h0]
        exact (clipScalar_mem _).1
    · have h1 : 1 ≤ u z := by
        have : ¬ u z < 1 := fun h => hz ⟨lt_of_not_ge h0, h⟩
        exact le_of_not_gt this
      apply IsLocalMax.fderiv_eq_zero
      exact Eventually.of_forall fun y => by
        change clipScalar (u y) ≤ clipScalar (u z)
        rw [clipScalar_of_one_le h1]
        exact (clipScalar_mem _).2
 theorem deriv_clipScalar_comp_curve {u : ℂ → ℝ} {γ : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hu : DifferentiableAt ℝ u (γ x)) (hγ : HasDerivAt γ v x) :
    deriv ((clipScalar ∘ u) ∘ γ) x = fderiv ℝ (clipScalar ∘ u) (γ x) v := by
  have hc : ContinuousAt (u ∘ γ) x := hu.continuousAt.comp hγ.continuousAt
  change fderiv ℝ (clipScalar ∘ (u ∘ γ)) x 1 = _
  rw [fderiv_clipScalar_eq_ite hc, fderiv_clipScalar_eq_ite hu.continuousAt]
  simp only [comp_apply]
  split_ifs with h
  · exact (hu.hasFDerivAt.comp_hasDerivAt x hγ).deriv
  · simp
 theorem deriv_eq_fderiv_of_eventuallyEq_clip
    {F u : ℂ → ℝ} {γ : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hF : F =ᶠ[𝓝 (γ x)] clipScalar ∘ u)
    (hu : DifferentiableAt ℝ u (γ x)) (hγ : HasDerivAt γ v x) :
    deriv (F ∘ γ) x = fderiv ℝ F (γ x) v := by
  rw [(hF.comp_tendsto hγ.continuousAt.tendsto).deriv_eq, hF.fderiv_eq]
  exact deriv_clipScalar_comp_curve hu hγ
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FilledScalarSliceDerivative ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem transferred_contDiffOn (i : Fin m) (n : ℕ) :
    ContDiffOn ℝ ∞ (R.transferred i n) (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) := by
  rw [transferred, transported_sphereRealFunction_eq]
  exact ((R.model.stages n).transported_smooth (prefixIndex (R.index i) n)).comp
    Complex.equivRealProdCLM.contDiff.contDiffOn (fun z hz => by
      simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz)
namespace HoleFilling
variable {R} {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
 theorem horizontal_derivative_ae :
    ∀ᵐ z ∂(volume : Measure ℂ),
      deriv (F.filled ∘ horizontalLine z.im) z.re = fderiv ℝ F.filled z 1 := by
  classical
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  have hs : ∀ᵐ z ∂(volume : Measure ℂ), ∀ s, z ∉ sphere (F.center s) (F.radius s) := by
    apply ae_all_iff.mpr
    intro s
    exact compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (F.center s) (F.radius s))
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  filter_upwards [hs] with z hz
  have hez : horizontalLine z.im z.re = z := by apply Complex.ext <;> rfl
  by_cases hmem : z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain
  · have he : F.filled =ᶠ[𝓝 z] clipScalar ∘ R.transferred i n := by
      filter_upwards [hU.mem_nhds hmem] with w hw
      exact F.filled_on_domain hw
    have hd := ((R.transferred_contDiffOn i n).contDiffAt (hU.mem_nhds hmem)).differentiableAt
      (by simp)
    apply deriv_eq_fderiv_of_eventuallyEq_clip (by simpa only [hez] using he)
      (by simpa only [hez] using hd) (hasDerivAt_horizontalLine z.re z.im)
  · have hout : z ∈ ⋃ s, closedBall (F.center s) (F.radius s) := by
      rw [F.complement] at hmem
      exact not_not.mp hmem
    obtain ⟨s, hsz⟩ := mem_iUnion.mp hout
    have hball : z ∈ ball (F.center s) (F.radius s) :=
      lt_of_le_of_ne hsz (fun he => hz s he)
    have he : F.filled =ᶠ[𝓝 z] fun _ => clipScalar (F.value s) := by
      filter_upwards [isOpen_ball.mem_nhds hball] with w hw
      exact F.filled_on_hole s (ball_subset_closedBall hw)
    have hc : (F.filled ∘ horizontalLine z.im) =ᶠ[𝓝 z.re] fun _ => clipScalar (F.value s) := by
      simpa only [comp_def, hez] using he.comp_tendsto
        (show Tendsto (horizontalLine z.im) (𝓝 z.re) (𝓝 z) by
          have hh : Tendsto (horizontalLine z.im) (𝓝 z.re)
              (𝓝 (horizontalLine z.im z.re)) := (continuous_horizontalLine z.im).continuousAt.tendsto
          rw [hez] at hh
          exact hh)
    rw [hc.deriv_eq, deriv_const, F.filled_fderiv_on_ball s hball, zero_apply]
end HoleFilling
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FilledScalarLineData ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel.HoleFilling
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
  {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
 theorem line_domain (y : ℝ) : diskLineDomain F.center F.radius y =
    horizontalLine y ⁻¹' (((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain) := by
  rw [F.complement]
  rfl
 theorem transferred_line_contDiffOn (y : ℝ) :
    ContDiffOn ℝ 1 (R.transferred i n ∘ horizontalLine y)
      (diskLineDomain F.center F.radius y) := by
  rw [F.line_domain]
  exact ((R.transferred_contDiffOn i n).of_le (by simp)).comp
    (contDiff_horizontalLine y).contDiffOn (fun _ hx => hx)
 theorem filled_line_eq (y : ℝ) :
    EqOn (F.filled ∘ horizontalLine y) (clipScalar ∘ (R.transferred i n ∘ horizontalLine y))
      (diskLineDomain F.center F.radius y) := by
  intro x hx
  apply F.filled_on_domain
  rw [F.line_domain] at hx
  exact hx
 theorem line_cluster_error (y : ℝ) (s : (R.model.stages n).indices) {x t : ℝ}
    (hx : horizontalLine y x ∈ closedBall (F.center s) (F.radius s))
    (ht : MapClusterPt t (𝓝[diskLineDomain F.center F.radius y] x)
      (R.transferred i n ∘ horizontalLine y)) :
    |t - F.value s| ≤ terminalOscillation ((R.model.stages n).terminals.H s)
      ((R.model.stages n).functions (prefixIndex (R.index i) n)) := by
  apply F.cluster_error s t
  apply planar_mapClusterPt_mem_componentClusterValues
  · rw [F.component]
    exact mem_image_of_mem _ hx
  · apply horizontal_cluster_is_planar
    simpa only [F.line_domain, RetainedRealCircleModel.transferred] using ht
end RetainedRealCircleModel.HoleFilling
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ActualScalarJump ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem eventually_filled_horizontal_jump (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n, ∀ φ : ℂ → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ C : ℝ, 0 ≤ C → (∀ z, |φ z| ≤ C) →
      |(∫ z, F.filled z * fderiv ℝ φ z 1) + (∫ z, fderiv ℝ F.filled z 1 * φ z)| ≤
      4 * C * ∑' s, F.radius s * terminalOscillation ((R.model.stages n).terminals.H s)
        ((R.model.stages n).functions (prefixIndex (R.index i) n)) := by
  filter_upwards [R.eventually_energy i, R.eventually_filled_test_integrals i] with n hn htest
  intro F φ hφ hs C hC hbound
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  let U := (⋃ s, closedBall (F.center s) (F.radius s))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)).isOpen_compl
  have he : IntegrableOn (euclideanGradientEnergy (R.transferred i n)) U := by
    simpa only [F.complement] using hn.1
  have hv : ContDiffOn ℝ 1 (R.transferred i n) U := by
    simpa only [F.complement] using (R.transferred_contDiffOn i n).of_le (by simp)
  have hc : IsCompact (tsupport φ ∪ ⋃ s, closedBall (F.center s) (F.radius s)) :=
    hs.union (isCompact_iUnion (fun _ => isCompact_closedBall _ _))
  obtain ⟨L, hL, hBL⟩ := hc.isBounded.exists_pos_norm_lt
  have hsub (s : (R.model.stages n).indices) : closedBall (F.center s) (F.radius s) ⊆ ball 0 L := by
    intro z hz
    exact mem_ball_zero_iff.mpr (hBL z (Or.inr (mem_iUnion.mpr ⟨s, hz⟩)))
  have hsL : tsupport φ ⊆ ball 0 L := fun z hz =>
    mem_ball_zero_iff.mpr (hBL z (Or.inl hz))
  obtain ⟨ρ, hρ, hmajor⟩ := exists_integrable_gradient_majorant_on_square hU he hL.le
  rw [tsum_fintype]
  apply planar_filled_horizontal_jump_of_density F.center F.radius F.value
    (fun s => terminalOscillation ((R.model.stages n).terminals.H s)
      ((R.model.stages n).functions (prefixIndex (R.index i) n)))
    F.radius_nonneg (fun _ => Metric.diam_nonneg) F.disjoint hL hsub hv hρ hmajor
  · intro z hz
    apply F.filled_on_domain
    change z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain
    rw [F.complement]
    exact hz
  · exact fun s z hz => F.filled_on_hole s hz
  · intro s z t hz ht
    apply F.cluster_error s t
    apply planar_mapClusterPt_mem_componentClusterValues
    · rw [F.component]
      exact mem_image_of_mem _ hz
    · simpa only [F.complement, RetainedRealCircleModel.transferred] using ht
  · exact F.horizontal_derivative_ae
  · exact hφ
  · exact hsL
  · exact (htest F φ hφ hs).1
  · exact (htest F φ hφ hs).2.1
  · exact hC
  · exact hbound
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ActualScalarJumpLimit ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem filled_horizontal_error_tendsto (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) (F : ∀ n, R.HoleFilling i n)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => (∫ z, (F n).filled z * fderiv ℝ φ z 1) +
      (∫ z, fderiv ℝ (F n).filled z 1 * φ z)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hs
  have hCpos : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
  have hlim : Tendsto (fun n => 4 * C * (3 * R.model.radius * modelError n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (modelError_tendsto.const_mul (3 * R.model.radius)).const_mul (4 * C)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [R.eventually_filled_horizontal_jump i, R.eventually_hole_cost_bound harea i hQ]
    with n hn hcost
  rw [Real.norm_eq_abs]
  exact (hn (F n) φ hφ hs C hCpos (fun z => by simpa only [Real.norm_eq_abs] using hC z)).trans
    (mul_le_mul_of_nonneg_left (hcost (F n)).le (mul_nonneg (by norm_num) hCpos))
 theorem horizontal_weak_limit_identity (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) (F : ∀ n, R.HoleFilling i n)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {V G : ℂ → ℝ}
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hV : Tendsto (fun n => ∫ z, (F (σ n)).filled z * fderiv ℝ φ z 1)
      atTop (𝓝 (∫ z, V z * fderiv ℝ φ z 1)))
    (hG : Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z 1 * φ z)
      atTop (𝓝 (∫ z, G z * φ z))) :
    (∫ z, V z * fderiv ℝ φ z 1) = -(∫ z, G z * φ z) := by
  have hzero := (R.filled_horizontal_error_tendsto harea i hQ F hφ hs).comp hσ.tendsto_atTop
  have he := tendsto_nhds_unique (hV.add hG) hzero
  linarith
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.VerticalFilledDerivative ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem hasDerivAt_verticalLine (x y : ℝ) : HasDerivAt (verticalLine x) Complex.I y := by
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel.HoleFilling
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
  {i : Fin m} {n : ℕ} (F : R.HoleFilling i n)
 theorem vertical_derivative_ae :
    ∀ᵐ z ∂(volume : Measure ℂ),
      deriv (F.filled ∘ verticalLine z.re) z.im = fderiv ℝ F.filled z Complex.I := by
  classical
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  have hs : ∀ᵐ z ∂(volume : Measure ℂ), ∀ s, z ∉ sphere (F.center s) (F.radius s) := by
    apply ae_all_iff.mpr
    intro s
    exact compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (F.center s) (F.radius s))
  have hU := (R.model.stages n).circle_domain.1.preimage OnePoint.continuous_coe
  filter_upwards [hs] with z hz
  have hez : verticalLine z.re z.im = z := by apply Complex.ext <;> rfl
  by_cases hmem : z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain
  · have he : F.filled =ᶠ[𝓝 z] clipScalar ∘ R.transferred i n := by
      filter_upwards [hU.mem_nhds hmem] with w hw
      exact F.filled_on_domain hw
    have hd := ((R.transferred_contDiffOn i n).contDiffAt (hU.mem_nhds hmem)).differentiableAt
      (by simp)
    apply deriv_eq_fderiv_of_eventuallyEq_clip (by simpa only [hez] using he)
      (by simpa only [hez] using hd) (hasDerivAt_verticalLine z.re z.im)
  · have hout : z ∈ ⋃ s, closedBall (F.center s) (F.radius s) := by
      rw [F.complement] at hmem
      exact not_not.mp hmem
    obtain ⟨s, hsz⟩ := mem_iUnion.mp hout
    have hball : z ∈ ball (F.center s) (F.radius s) :=
      lt_of_le_of_ne hsz (fun he => hz s he)
    have he : F.filled =ᶠ[𝓝 z] fun _ => clipScalar (F.value s) := by
      filter_upwards [isOpen_ball.mem_nhds hball] with w hw
      exact F.filled_on_hole s (ball_subset_closedBall hw)
    have hc : (F.filled ∘ verticalLine z.re) =ᶠ[𝓝 z.im] fun _ => clipScalar (F.value s) := by
      exact he.comp_tendsto (by
        have hh : Tendsto (verticalLine z.re) (𝓝 z.im)
            (𝓝 (verticalLine z.re z.im)) := (continuous_verticalLine z.re).continuousAt.tendsto
        rw [hez] at hh
        exact hh)
    rw [hc.deriv_eq, deriv_const, F.filled_fderiv_on_ball s hball, zero_apply]
end RetainedRealCircleModel.HoleFilling
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.VerticalFilledJump ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
 theorem planar_filled_vertical_jump
    {I : Type*} [Fintype I] (c : I → ℂ) (r value A : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {L : ℝ} (hL : 0 < L) (hsub : ∀ i, closedBall (c i) (r i) ⊆ ball 0 L)
    {v F G : ℂ → ℝ}
    (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    (he : IntegrableOn (euclideanGradientEnergy v) (⋃ i, closedBall (c i) (r i))ᶜ)
    (hF : EqOn F (clipScalar ∘ v) (⋃ i, closedBall (c i) (r i))ᶜ)
    (hfill : ∀ i, EqOn F (fun _ => clipScalar (value i)) (closedBall (c i) (r i)))
    (hcluster : ∀ i p t, p ∈ closedBall (c i) (r i) →
      MapClusterPt t (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v → |t - value i| ≤ A i)
    (hrep : ∀ᵐ z ∂(volume : Measure ℂ), deriv (F ∘ verticalLine z.re) z.im = G z)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 L)
    (hint : Integrable (fun z => F z * fderiv ℝ φ z Complex.I))
    (hdint : Integrable (fun z => G z * φ z))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ z, |φ z| ≤ C) :
    |(∫ z, F z * fderiv ℝ φ z Complex.I) + (∫ z, G z * φ z)| ≤
      4 * C * ∑ i, r i * A i := by
  let U := (⋃ i, closedBall (c i) (r i))ᶜ
  let V := (⋃ i, closedBall (axisSwap (c i)) (r i))ᶜ
  have hswap : MeasurePreserving axisSwap (volume : Measure ℂ) volume := axisSwap.measurePreserving
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hVU : V = axisSwap ⁻¹' U := by
    simp only [V, U, preimage_compl, preimage_iUnion, axisSwap_preimage_closedBall]
  have hV : IsOpen V := hVU ▸ hU.preimage axisSwap.continuous
  have hvV : ContDiffOn ℝ 1 (v ∘ axisSwap) V := by
    rw [hVU]
    exact hv.comp axisSwap.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  have heV : IntegrableOn (euclideanGradientEnergy (v ∘ axisSwap)) V := by
    rw [hVU]
    exact (integral_energy_axisSwap hU hv he).1
  obtain ⟨ρ, hρ, hmajor⟩ := exists_integrable_gradient_majorant_on_square hV heV hL.le
  have hdisjV : Pairwise (Disjoint on fun i => closedBall (axisSwap (c i)) (r i)) := by
    intro i j hij
    simpa only [axisSwap_preimage_closedBall] using (hdisj hij).preimage axisSwap
  have hball (i : I) {z : ℂ} (hz : z ∈ closedBall (axisSwap (c i)) (r i)) :
      axisSwap z ∈ closedBall (c i) (r i) := by
    change z ∈ axisSwap ⁻¹' closedBall (c i) (r i)
    rwa [axisSwap_preimage_closedBall]
  have hsubV (i : I) : closedBall (axisSwap (c i)) (r i) ⊆ ball 0 L := by
    intro z hz
    have hb := hsub i (hball i hz)
    simpa only [mem_ball, dist_zero_right, axisSwap.norm_map] using hb
  have hFV : EqOn (F ∘ axisSwap) (clipScalar ∘ (v ∘ axisSwap)) V := by
    intro z hz
    apply hF
    change z ∈ axisSwap ⁻¹' U
    rw [← hVU]
    exact hz
  have hfillV (i : I) : EqOn (F ∘ axisSwap) (fun _ => clipScalar (value i))
      (closedBall (axisSwap (c i)) (r i)) := fun z hz => hfill i (hball i hz)
  have hclusterV : ∀ i p t, p ∈ closedBall (axisSwap (c i)) (r i) →
      MapClusterPt t (𝓝[V] p) (v ∘ axisSwap) → |t - value i| ≤ A i := by
    intro i p t hp ht
    apply hcluster i (axisSwap p) t (hball i hp)
    apply MapClusterPt.of_comp _ ht
    rw [hVU]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨axisSwap.continuous.continuousAt.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hrepV : ∀ᵐ z ∂(volume : Measure ℂ),
      deriv ((F ∘ axisSwap) ∘ horizontalLine z.im) z.re = (G ∘ axisSwap) z := by
    filter_upwards [hswap.quasiMeasurePreserving.ae hrep] with z hz
    have hf : (F ∘ axisSwap) ∘ horizontalLine z.im = F ∘ verticalLine z.im := by
      funext x
      simp only [comp_apply, axisSwap_horizontalLine]
    simpa only [hf, axisSwap_re, axisSwap_im, comp_apply] using hz
  have hφd (z : ℂ) : fderiv ℝ (φ ∘ axisSwap) z 1 =
      fderiv ℝ φ (axisSwap z) Complex.I := by
    have hd := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp z
      axisSwap.hasFDerivAt).fderiv
    rw [hd]
    change fderiv ℝ φ (axisSwap z) (axisSwap 1) = _
    rw [axisSwap_one]
  have hsV : tsupport (φ ∘ axisSwap) ⊆ ball 0 L := by
    intro z hz
    have hb := hsupp (tsupport_comp_subset_preimage φ axisSwap.continuous hz)
    simpa only [mem_ball, dist_zero_right, axisSwap.norm_map] using hb
  have hiV : Integrable (fun z => (F ∘ axisSwap) z * fderiv ℝ (φ ∘ axisSwap) z 1) := by
    simp only [comp_apply, hφd]
    exact hswap.integrable_comp_of_integrable hint
  have hgV : Integrable (fun z => (G ∘ axisSwap) z * (φ ∘ axisSwap) z) :=
    hswap.integrable_comp_of_integrable hdint
  have h := planar_filled_horizontal_jump_of_density (fun i => axisSwap (c i)) r value A
    hr hA hdisjV hL hsubV hvV hρ hmajor hFV hfillV hclusterV hrepV
    (hφ.comp axisSwap.toContinuousLinearEquiv.contDiff) hsV hiV hgV hC
    (fun z => hbound (axisSwap z))
  change |(∫ z, (F ∘ axisSwap) z * fderiv ℝ (φ ∘ axisSwap) z 1) +
    (∫ z, (G ∘ axisSwap) z * (φ ∘ axisSwap) z)| ≤ _ at h
  simp_rw [hφd] at h
  simp only [comp_apply] at h
  have he₁ : (∫ z, F (axisSwap z) * fderiv ℝ φ (axisSwap z) Complex.I) =
      ∫ z, F z * fderiv ℝ φ z Complex.I := hswap.integral_comp axisSwap.toMeasurableEquiv.measurableEmbedding (fun z : ℂ => F z * fderiv ℝ φ z Complex.I)
  have he₂ : (∫ z, G (axisSwap z) * φ (axisSwap z)) =
      ∫ z, G z * φ z := hswap.integral_comp axisSwap.toMeasurableEquiv.measurableEmbedding (fun z : ℂ => G z * φ z)
  rw [he₁, he₂] at h
  exact h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ActualVerticalScalarJump ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem eventually_filled_vertical_jump (i : Fin m) :
    ∀ᶠ n in atTop, ∀ F : R.HoleFilling i n, ∀ φ : ℂ → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ C : ℝ, 0 ≤ C → (∀ z, |φ z| ≤ C) →
      |(∫ z, F.filled z * fderiv ℝ φ z Complex.I) + (∫ z, fderiv ℝ F.filled z Complex.I * φ z)| ≤
      4 * C * ∑' s, F.radius s * terminalOscillation ((R.model.stages n).terminals.H s)
        ((R.model.stages n).functions (prefixIndex (R.index i) n)) := by
  filter_upwards [R.eventually_energy i, R.eventually_filled_test_integrals i] with n hn htest
  intro F φ hφ hs C hC hbound
  let : Fintype (R.model.stages n).indices := (R.model.stages n).finite_indices.fintype
  let U := (⋃ s, closedBall (F.center s) (F.radius s))ᶜ
  have he : IntegrableOn (euclideanGradientEnergy (R.transferred i n)) U := by
    simpa only [F.complement] using hn.1
  have hv : ContDiffOn ℝ 1 (R.transferred i n) U := by
    simpa only [F.complement] using (R.transferred_contDiffOn i n).of_le (by simp)
  have hc : IsCompact (tsupport φ ∪ ⋃ s, closedBall (F.center s) (F.radius s)) :=
    hs.union (isCompact_iUnion (fun _ => isCompact_closedBall _ _))
  obtain ⟨L, hL, hBL⟩ := hc.isBounded.exists_pos_norm_lt
  have hsub (s : (R.model.stages n).indices) : closedBall (F.center s) (F.radius s) ⊆ ball 0 L := by
    intro z hz
    exact mem_ball_zero_iff.mpr (hBL z (Or.inr (mem_iUnion.mpr ⟨s, hz⟩)))
  have hsL : tsupport φ ⊆ ball 0 L := fun z hz =>
    mem_ball_zero_iff.mpr (hBL z (Or.inl hz))
  rw [tsum_fintype]
  apply planar_filled_vertical_jump F.center F.radius F.value
    (fun s => terminalOscillation ((R.model.stages n).terminals.H s)
      ((R.model.stages n).functions (prefixIndex (R.index i) n)))
    F.radius_nonneg (fun _ => Metric.diam_nonneg) F.disjoint hL hsub hv he
  · intro z hz
    apply F.filled_on_domain
    change z ∈ ((↑) : ℂ → Sphere) ⁻¹' (R.model.stages n).domain
    rw [F.complement]
    exact hz
  · exact fun s z hz => F.filled_on_hole s hz
  · intro s z t hz ht
    apply F.cluster_error s t
    apply planar_mapClusterPt_mem_componentClusterValues
    · rw [F.component]
      exact mem_image_of_mem _ hz
    · simpa only [F.complement, RetainedRealCircleModel.transferred] using ht
  · exact F.vertical_derivative_ae
  · exact hφ
  · exact hsL
  · exact (htest F φ hφ hs).2.2.1
  · exact (htest F φ hφ hs).2.2.2
  · exact hC
  · exact hbound
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ActualVerticalJumpLimit ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem filled_vertical_error_tendsto (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) (F : ∀ n, R.HoleFilling i n)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => (∫ z, (F n).filled z * fderiv ℝ φ z Complex.I) +
      (∫ z, fderiv ℝ (F n).filled z Complex.I * φ z)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hs
  have hCpos : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
  have hlim : Tendsto (fun n => 4 * C * (3 * R.model.radius * modelError n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (modelError_tendsto.const_mul (3 * R.model.radius)).const_mul (4 * C)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [R.eventually_filled_vertical_jump i, R.eventually_hole_cost_bound harea i hQ]
    with n hn hcost
  rw [Real.norm_eq_abs]
  exact (hn (F n) φ hφ hs C hCpos (fun z => by simpa only [Real.norm_eq_abs] using hC z)).trans
    (mul_le_mul_of_nonneg_left (hcost (F n)).le (mul_nonneg (by norm_num) hCpos))
 theorem vertical_weak_limit_identity (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) (F : ∀ n, R.HoleFilling i n)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {V G : ℂ → ℝ}
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hV : Tendsto (fun n => ∫ z, (F (σ n)).filled z * fderiv ℝ φ z Complex.I)
      atTop (𝓝 (∫ z, V z * fderiv ℝ φ z Complex.I)))
    (hG : Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z Complex.I * φ z)
      atTop (𝓝 (∫ z, G z * φ z))) :
    (∫ z, V z * fderiv ℝ φ z Complex.I) = -(∫ z, G z * φ z) := by
  have hzero := (R.filled_vertical_error_tendsto harea i hQ F hφ hs).comp hσ.tendsto_atTop
  have he := tendsto_nhds_unique (hV.add hG) hzero
  linarith
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ScalarDistributionalLimit ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem distributional_identities_of_filled_weak_limits
    (harea : ExteriorCoefficientAreaTheorem) (i : Fin m) (hQ : Continuous (Q i).quotient)
    (F : ∀ n, R.HoleFilling i n) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (V : Lp ℝ 2 planarSphericalArea) (G₁ G₂ : Lp ℝ 2 (volume : Measure ℂ))
    (hv : ∀ w : Lp ℝ 2 planarSphericalArea,
      Tendsto (fun n => ∫ z, (F (σ n)).filled z * w z ∂planarSphericalArea)
        atTop (𝓝 (∫ z, V z * w z ∂planarSphericalArea)))
    (hg₁ : ∀ w : Lp ℝ 2 (volume : Measure ℂ),
      Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z 1 * w z)
        atTop (𝓝 (∫ z, G₁ z * w z)))
    (hg₂ : ∀ w : Lp ℝ 2 (volume : Measure ℂ),
      Tendsto (fun n => ∫ z, fderiv ℝ (F (σ n)).filled z Complex.I * w z)
        atTop (𝓝 (∫ z, G₂ z * w z))) :
    ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ z, V z * fderiv ℝ φ z 1) = -(∫ z, G₁ z * φ z) ∧
      (∫ z, V z * fderiv ℝ φ z Complex.I) = -(∫ z, G₂ z * φ z) := by
  intro φ hφ hs
  have hφ₂ : MemLp φ 2 (volume : Measure ℂ) := hφ.continuous.memLp_of_hasCompactSupport hs
  have hc (v : ℂ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hV₁ := tendsto_planar_pairings_of_spherical hv
    (hc 1)
    (hs.fderiv_apply (𝕜 := ℝ) 1)
  have hV₂ := tendsto_planar_pairings_of_spherical hv
    (hc Complex.I)
    (hs.fderiv_apply (𝕜 := ℝ) Complex.I)
  exact ⟨R.horizontal_weak_limit_identity harea i hQ F hσ hφ hs hV₁
      (tendsto_pairings_with_memLp_test hg₁ hφ₂),
    R.vertical_weak_limit_identity harea i hQ F hσ hφ hs hV₂
      (tendsto_pairings_with_memLp_test hg₂ hφ₂)⟩
include R in
 theorem exists_scalar_distributional_limit (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) :
    ∃ (V : Lp ℝ 2 planarSphericalArea) (G₁ G₂ : Lp ℝ 2 (volume : Measure ℂ)),
      ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ z, V z * fderiv ℝ φ z 1) = -(∫ z, G₁ z * φ z) ∧
      (∫ z, V z * fderiv ℝ φ z Complex.I) = -(∫ z, G₂ z * φ z) := by
  let F : ∀ n, R.HoleFilling i n := fun n => Classical.choice (R.exists_hole_filling i n)
  obtain ⟨V, G₁, G₂, σ, hσ, _, hv, hg₁, hg₂⟩ := R.exists_filled_weak_limits i F
  exact ⟨V, G₁, G₂, R.distributional_identities_of_filled_weak_limits
    harea i hQ F hσ V G₁ G₂ hv hg₁ hg₂⟩
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ScalarLimitWitness ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
public structure ScalarWeakLimit (i : Fin m) where
  fillings : ∀ n, R.HoleFilling i n
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  factor : ∃ τ : ℕ → ℕ, StrictMono τ ∧ subsequence = R.limit.subsequence ∘ τ
  scalar : Lp ℝ 2 planarSphericalArea
  horizontal : Lp ℝ 2 (volume : Measure ℂ)
  vertical : Lp ℝ 2 (volume : Measure ℂ)
  scalar_weak : ∀ w : Lp ℝ 2 planarSphericalArea,
    Tendsto (fun n => ∫ z, (fillings (subsequence n)).filled z * w z ∂planarSphericalArea)
      atTop (𝓝 (∫ z, scalar z * w z ∂planarSphericalArea))
  horizontal_weak : ∀ w : Lp ℝ 2 (volume : Measure ℂ),
    Tendsto (fun n => ∫ z, fderiv ℝ (fillings (subsequence n)).filled z 1 * w z)
      atTop (𝓝 (∫ z, horizontal z * w z))
  vertical_weak : ∀ w : Lp ℝ 2 (volume : Measure ℂ),
    Tendsto (fun n => ∫ z, fderiv ℝ (fillings (subsequence n)).filled z Complex.I * w z)
      atTop (𝓝 (∫ z, vertical z * w z))
  derivative : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ z, scalar z * fderiv ℝ φ z 1) = -(∫ z, horizontal z * φ z) ∧
    (∫ z, scalar z * fderiv ℝ φ z Complex.I) = -(∫ z, vertical z * φ z)
  energy : (∫ z, horizontal z ^ 2 + vertical z ^ 2) ≤
    ∫ x in realChartDomain d.physicalDomain,
      gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x
 theorem exists_scalar_weak_limit (harea : ExteriorCoefficientAreaTheorem)
    (i : Fin m) (hQ : Continuous (Q i).quotient) : Nonempty (R.ScalarWeakLimit i) := by
  let F : ∀ n, R.HoleFilling i n := fun n => Classical.choice (R.exists_hole_filling i n)
  obtain ⟨V, G₁, G₂, σ, hσ, hfactor, hv, hg₁, hg₂⟩ := R.exists_filled_weak_limits i F
  exact ⟨⟨F, σ, hσ, hfactor, V, G₁, G₂, hv, hg₁, hg₂,
    R.distributional_identities_of_filled_weak_limits harea i hQ F hσ V G₁ G₂ hv hg₁ hg₂,
    R.filled_weak_energy_le i F hσ G₁ G₂ hg₁ hg₂⟩⟩
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ScalarPointwiseLimit ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
theorem filled_tendsto_on_image (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (i : Fin m) (F : ∀ n, R.HoleFilling i n) {x : ℂ} (hx : (x : Sphere) ∈ d.physicalDomain) :
    Tendsto (fun n => (F (R.limit.subsequence n)).filled (R.limit.function x))
      atTop (𝓝 ((Q i).physical (Complex.equivRealProdCLM x))) := by
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hG.preimage OnePoint.continuous_coe).mem_nhds hx)
  let H := roundJordanAt x r hr
  have hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain := by
    simpa only [H, roundJordanAt_closure] using hrG
  have hxH : x ∈ jordanInterior H := by
    change x ∈ jordanInterior (roundJordanAt x r hr)
    rw [roundJordanAt_interior]
    exact mem_ball_self hr
  have hKG : ((↑) : ℂ → Sphere) '' closure (jordanInterior H) ⊆ d.physicalDomain := by
    rintro _ ⟨z, hz, rfl⟩
    exact hHG hz
  have hK := (isCompact_closure_jordanInterior H).image OnePoint.continuous_coe
  have hevent : ∀ᶠ n in atTop,
      (F (R.limit.subsequence n)).filled (R.limit.function x) =
        clipScalar ((Q i).physical (Complex.equivRealProdCLM
          (finiteCoord ((R.model.stages (R.limit.subsequence n)).inverse (R.limit.function x))))) := by
    filter_upwards [R.limit.eventually_compact_subset_anchor_image hsch hG H hHG
      isCompact_singleton (singleton_subset_iff.mpr (mem_image_of_mem _ hxH)),
      R.limit.strict.tendsto_atTop (R.model.eventually_model_contains hK hKG),
      R.limit.strict.tendsto_atTop (R.eventually_retained i hK hKG)] with n hn hM ht
    obtain ⟨y, hy, he⟩ := hn (mem_singleton (R.limit.function x))
    have hyK := mem_image_of_mem ((↑) : ℂ → Sphere) (subset_closure hy)
    have hyM := hM hyK
    have hyfinite := (R.model.stages (R.limit.subsequence n)).equivalence.finite_forward
      (R.model.stages (R.limit.subsequence n)).source_infty
      (R.model.stages (R.limit.subsequence n)).principal.1 hyM
    have he' : (R.model.stages (R.limit.subsequence n)).forward y =
        (R.limit.function x : Sphere) := by
      change finiteCoord ((R.model.stages (R.limit.subsequence n)).forward y) = R.limit.function x at he
      rw [← coe_finiteCoord hyfinite, he]
    have hi : (R.model.stages (R.limit.subsequence n)).inverse (R.limit.function x) = (y : Sphere) := by
      rw [← he', (R.model.stages (R.limit.subsequence n)).equivalence.left_inv _ hyM]
    rw [(F (R.limit.subsequence n)).filled_on_domain
      (he' ▸ (R.model.stages (R.limit.subsequence n)).equivalence.mapsTo hyM)]
    unfold transferred
    simp only [comp_apply, hi, finiteCoord_coe]
    congr 1
    change (R.model.stages (R.limit.subsequence n)).functions (prefixIndex (R.index i)
      (R.limit.subsequence n)) (Complex.equivRealProdCLM y) = _
    exact ht y hyK
  have hc : ContinuousAt (fun z : ℂ => (Q i).physical (Complex.equivRealProdCLM z)) x := by
    apply ((Q i).physical_smooth.continuousOn.continuousAt
      ((isOpen_realChartDomain hG).mem_nhds ?_)).comp
      Complex.equivRealProdCLM.continuous.continuousAt
    simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hx
  have hlim := (clipScalar_lipschitz.continuous.continuousAt.comp hc).tendsto.comp
    (R.limit.inverse_tendsto hsch hG hx)
  have hu : (Q i).physical (Complex.equivRealProdCLM x) ∈ Icc 0 1 := by
    rw [(Q i).pullback x hx]
    exact (Q i).quotient_unit _
  simp only [comp_def] at hlim
  rw [clipScalar_eq hu] at hlim
  apply hlim.congr'
  filter_upwards [hevent] with n hn
  exact hn.symm
theorem ScalarWeakLimit.pointwise_on_image {i : Fin m} (W : R.ScalarWeakLimit i)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    {x : ℂ} (hx : (x : Sphere) ∈ d.physicalDomain) :
    Tendsto (fun n => (W.fillings (W.subsequence n)).filled (R.limit.function x))
      atTop (𝓝 ((Q i).physical (Complex.equivRealProdCLM x))) := by
  obtain ⟨τ, hτ, he⟩ := W.factor
  rw [he]
  simpa only [comp_def] using
    (R.filled_tendsto_on_image hsch hG i W.fillings hx).comp hτ.tendsto_atTop
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ScalarImageIdentification ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
public def imageScalar (i : Fin m) (z : ℂ) : ℝ :=
  (Q i).physical (Complex.equivRealProdCLM
    (invFunOn R.limit.function (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) z))
theorem imageScalar_apply (hG : IsOpen d.physicalDomain) (i : Fin m)
    {x : ℂ} (hx : (x : Sphere) ∈ d.physicalDomain) :
    R.imageScalar i (R.limit.function x) = (Q i).physical (Complex.equivRealProdCLM x) := by
  unfold imageScalar
  rw [(R.limit.plane_open_embedding hG).2.2.leftInvOn_invFunOn hx]
theorem ScalarWeakLimit.eq_source_ae {i : Fin m} (W : R.ScalarWeakLimit i)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      W.scalar z = R.imageScalar i z := by
  have hS := (R.limit.plane_open_embedding hG).2.1 _
    (hG.preimage OnePoint.continuous_coe) (Subset.refl _)
  have h := ae_eq_on_of_bounded_weak_pointwise
    (μ := planarSphericalArea)
    (fun n => (W.fillings (W.subsequence n)).filled_measurable.aestronglyMeasurable)
    (fun n z => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((W.fillings (W.subsequence n)).filled_mem z).1]
      exact ((W.fillings (W.subsequence n)).filled_mem z).2)
    W.scalar W.scalar_weak hS.measurableSet
    (t := R.imageScalar i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [R.imageScalar_apply hG i hx, (Q i).pullback x hx,
        Real.norm_eq_abs, abs_of_nonneg ((Q i).quotient_unit _).1]
      exact ((Q i).quotient_unit _).2)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [R.imageScalar_apply hG i hx]
      exact W.pointwise_on_image R hsch hG hx)
  have habs : (volume : Measure ℂ) ≪ planarSphericalArea :=
    withDensity_absolutelyContinuous'
      continuous_sphericalAreaDensity.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (sphericalAreaDensity_pos z)).ne')
  exact habs.ae_le h
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothImageScalar ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
theorem imageScalar_contDiffOn (hG : IsOpen d.physicalDomain) (i : Fin m) :
    ContDiffOn ℝ ∞ (R.imageScalar i)
      (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) := by
  let f := extendAtInfinity R.limit.function
  let V := f '' d.physicalDomain
  have hV : IsOpen V := R.limit.conformal.1.isOpen_image hG hG (Subset.refl _)
  obtain ⟨fi, heq⟩ := R.limit.conformal.exists_smooth_inverse hG hV
  have hinf : OnePoint.infty ∈ d.physicalDomain :=
    R.model.core_source 0 (R.model.plane_core 0 (Or.inr rfl))
  have hfix : f OnePoint.infty = OnePoint.infty := rfl
  have htransport := (transported_real_coordinate heq hV hinf hfix
    (isOpen_realChartDomain hG) (Subset.refl _) (Q i).physical (Q i).physical_smooth).2.1
  have hc : ContDiffOn ℝ ∞ ((Q i).physical ∘ sphereRealMap fi ∘ Complex.equivRealProdCLM)
      (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) := by
    apply htransport.comp Complex.equivRealProdCLM.contDiff.contDiffOn
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Complex.equivRealProdCLM x, ?_, ?_⟩
    · simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hx
    · simp only [sphereRealMap, extendAtInfinity_coe, finiteCoord_coe,
        ContinuousLinearEquiv.symm_apply_apply]
  apply hc.congr
  rintro _ ⟨x, hx, rfl⟩
  rw [R.imageScalar_apply hG i hx]
  symm
  change (Q i).physical (Complex.equivRealProdCLM
    (finiteCoord (fi (R.limit.function x)))) = (Q i).physical (Complex.equivRealProdCLM x)
  have he : fi (R.limit.function x) = (x : Sphere) := heq.left_inv x hx
  rw [he, finiteCoord_coe]
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConformalSphericalMetric ===
section
open Set Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem IsConformalAt.isMetricConformalAt_of_scalar
    {f : Sphere → Sphere} {p : Sphere} (hf : IsConformalAt f p)
    {g : (ℝ × ℝ) → PlanarMetric} {c : ℝ} (hc : 0 < c)
    (hg : sphereChartMetric g p = c • (1 : PlanarMetric)) :
    IsMetricConformalAt g f p := by
  obtain ⟨hcont, a, ha, had⟩ := hf
  have hd := had.hasFDerivAt.restrictScalars ℝ
  change HasFDerivAt (sphereLocalMap f p) _ (chart p p) at hd
  have h1 : fderiv ℝ (sphereLocalMap f p) (chart p p) 1 = a := by
    rw [hd.fderiv]
    simp
  have hI : fderiv ℝ (sphereLocalMap f p) (chart p p) Complex.I = Complex.I * a := by
    rw [hd.fderiv]
    simp [smul_eq_mul]
  refine ⟨hcont, hd.differentiableAt, (a.re ^ 2 + a.im ^ 2) / c,
    div_pos (complex_column_norm_pos ha) hc, ?_, ?_, ?_, ?_⟩
  · rw [h1, hg]
    norm_num [Matrix.smul_apply, Matrix.one_apply]
    exact (div_mul_cancel₀ _ hc.ne').symm
  · rw [hI, hg]
    norm_num [Matrix.smul_apply, Matrix.one_apply, Complex.mul_re, Complex.mul_im]
    rw [div_mul_cancel₀ _ hc.ne']
    ring
  · rw [h1, hI, hg]
    norm_num [Matrix.smul_apply, Matrix.one_apply, Complex.mul_re, Complex.mul_im]
    ring
  · rw [h1, hI]
    simpa only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add, neg_mul, sub_neg_eq_add, ← pow_two] using
      complex_column_norm_pos ha
 theorem IsConformalAt.isMetricConformalAt_spherical
    {f : Sphere → Sphere} {p : Sphere} (hf : IsConformalAt f p) :
    IsMetricConformalAt (fun z => sphericalMetricFactor z • 1) f p := by
  cases p using OnePoint.rec with
  | infty =>
    exact hf.isMetricConformalAt_of_scalar (by norm_num : (0 : ℝ) < 4)
      (by simp [sphereChartMetric])
  | coe z =>
    exact hf.isMetricConformalAt_of_scalar (sphericalMetricFactor_pos (Complex.equivRealProdCLM z))
      (by simp [sphereChartMetric, finiteCoord])
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarImageEnergy ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
theorem imageScalar_energy (hG : IsOpen d.physicalDomain) (i : Fin m) :
    IntegrableOn (euclideanGradientEnergy (R.imageScalar i))
      (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) ∧
    (∫ z in R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain),
      euclideanGradientEnergy (R.imageScalar i) z) =
      ∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x := by
  let f := extendAtInfinity R.limit.function
  let V := f '' d.physicalDomain
  have hV : IsOpen V := R.limit.conformal.1.isOpen_image hG hG (Subset.refl _)
  obtain ⟨fi, heq⟩ := R.limit.conformal.exists_smooth_inverse hG hV
  have hinf : OnePoint.infty ∈ d.physicalDomain :=
    R.model.core_source 0 (R.model.plane_core 0 (Or.inr rfl))
  have hfix : f OnePoint.infty = OnePoint.infty := rfl
  have hdom : ((↑) : ℂ → Sphere) ⁻¹' V =
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) := by
    ext z
    constructor
    · rintro ⟨p, hp, he⟩
      cases p using OnePoint.rec with
      | infty => exact (OnePoint.coe_ne_infty z he.symm).elim
      | coe x => exact ⟨x, hp, OnePoint.coe_injective he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : Sphere), hx, rfl⟩
  let u : ℂ → ℝ := (sphereRealFunction (Q i).physical ∘ fi) ∘ ((↑) : ℂ → Sphere)
  have he : EqOn (R.imageScalar i) u (((↑) : ℂ → Sphere) ⁻¹' V) := by
    rw [hdom]
    rintro _ ⟨x, hx, rfl⟩
    rw [R.imageScalar_apply hG i hx]
    have hi : fi (R.limit.function x) = (x : Sphere) := heq.left_inv x hx
    change (Q i).physical (Complex.equivRealProdCLM x) =
      sphereRealFunction (Q i).physical (fi (R.limit.function x))
    rw [hi]
    rfl
  have henergy := transported_real_energy heq hG hV hinf hfix (Q i).physical
    (Q i).physical_smooth
    (fun p hp => (R.limit.conformal.1 p hp).isMetricConformalAt_spherical)
    (fun x _ => Matrix.PosDef.one.smul (sphericalMetricFactor_pos x))
    (integrable_gradientEnergy_spherical_of_memLp (Q i).physical_energy)
  have hd : EqOn (euclideanGradientEnergy (R.imageScalar i)) (euclideanGradientEnergy u)
      (((↑) : ℂ → Sphere) ⁻¹' V) := by
    intro z hz
    have hl : R.imageScalar i =ᶠ[𝓝 z] u := by
      filter_upwards [(hV.preimage OnePoint.continuous_coe).mem_nhds hz] with y hy
      exact he hy
    simp only [euclideanGradientEnergy, hl.fderiv_eq]
  have hi : IntegrableOn (euclideanGradientEnergy (R.imageScalar i))
      (((↑) : ℂ → Sphere) ⁻¹' V) := by
    apply henergy.2.1.congr
    filter_upwards [ae_restrict_mem (hV.preimage OnePoint.continuous_coe).measurableSet] with z hz
    exact (hd hz).symm
  rw [hdom] at hi
  refine ⟨hi, ?_⟩
  rw [← hdom]
  exact (setIntegral_congr_fun (hV.preimage OnePoint.continuous_coe).measurableSet hd).trans henergy.2.2
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothLocalWeakDerivative ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integrable_mul_of_continuousOn_tsupport
    {U : Set ℂ} (hU : IsOpen U) {f φ : ℂ → ℝ}
    (hf : ContinuousOn f U) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) : Integrable (fun z => f z * φ z) :=
  ((hf.mul hφ.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans hsub)).integrable_of_hasCompactSupport hs.mul_left
 theorem integral_mul_fderiv_of_contDiffOn
    {U : Set ℂ} (hU : IsOpen U) {f φ : ℂ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) (v : ℂ) :
    (∫ z, f z * fderiv ℝ φ z v) = -(∫ z, fderiv ℝ f z v * φ z) := by
  have hdf : ContinuousOn (fun z => fderiv ℝ f z v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdφ : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_continuousOn_tsupport hU hdf hφ.continuous hs hsub)
    (integrable_mul_of_continuousOn_tsupport hU hf.continuousOn hdφ
      (hs.fderiv_apply (𝕜 := ℝ) v) ((tsupport_fderiv_apply_subset ℝ v).trans hsub))
    (integrable_mul_of_continuousOn_tsupport hU hf.continuousOn hφ.continuous hs hsub)
    (fun z hz => (hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by norm_num))
    (fun _ _ => hφ.differentiable (by norm_num) _)
 theorem weak_field_eq_smooth_derivative
    {U : Set ℂ} (hU : IsOpen U) {V f G : ℂ → ℝ} (v : ℂ)
    (hf : ContDiffOn ℝ 1 f U) (hG : MemLp G 2 volume)
    (heq : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ U → V z = f z)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ z, V z * fderiv ℝ φ z v) = -(∫ z, G z * φ z)) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ U → G z = fderiv ℝ f z v := by
  have hdf : ContinuousOn (fun z => fderiv ℝ f z v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hzero : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ U → G z - fderiv ℝ f z v = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hG.locallyIntegrable (by norm_num)).locallyIntegrableOn U).sub
        (hdf.locallyIntegrableOn hU.measurableSet))
    intro φ hφ hs hsub
    have hV : (∫ z, V z * fderiv ℝ φ z v) = ∫ z, f z * fderiv ℝ φ z v := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      by_cases hzU : z ∈ U
      · rw [hz hzU]
      · have hnot : z ∉ tsupport (fun y => fderiv ℝ φ y v) :=
          fun h => hzU (hsub ((tsupport_fderiv_apply_subset ℝ v) h))
        have hd : fderiv ℝ φ z v = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v) hnot
        simp only [hd, mul_zero]
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hi := integral_mul_fderiv_of_contDiffOn hU hf hφ₁ hs hsub v
    have hw := hweak φ hφ₁ hs
    rw [hV] at hw
    have he : (∫ z, G z * φ z) = ∫ z, fderiv ℝ f z v * φ z := by linarith
    have hiG : Integrable (fun z => φ z * G z) := by
      change Integrable (φ * G)
      exact (hφ.continuous.memLp_of_hasCompactSupport hs : MemLp φ 2 volume).integrable_mul hG
    have hid : Integrable (fun z => φ z * fderiv ℝ f z v) := by
      simpa only [mul_comm] using integrable_mul_of_continuousOn_tsupport hU hdf hφ.continuous hs hsub
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub hiG hid]
    simpa only [mul_comm, sub_eq_zero] using he
  filter_upwards [hzero] with z hz hzU
  exact sub_eq_zero.mp (hz hzU)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarImageGradient ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem gradient_on_image (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      W.horizontal z = fderiv ℝ (R.imageScalar i) z 1 ∧
      W.vertical z = fderiv ℝ (R.imageScalar i) z Complex.I := by
  have hU := (R.limit.plane_open_embedding hG).2.1 _
    (hG.preimage OnePoint.continuous_coe) (Subset.refl _)
  have hs : ContDiffOn ℝ 1 (R.imageScalar i)
      (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) :=
    (R.imageScalar_contDiffOn hG i).of_le (by simp)
  have he := W.eq_source_ae R hsch hG
  have hx := weak_field_eq_smooth_derivative hU 1 hs (Lp.memLp W.horizontal) he
    (fun φ hφ hφs => (W.derivative φ hφ hφs).1)
  have hy := weak_field_eq_smooth_derivative hU Complex.I hs (Lp.memLp W.vertical) he
    (fun φ hφ hφs => (W.derivative φ hφ hφs).2)
  filter_upwards [hx, hy] with z hzx hzy hz
  exact ⟨hzx hz, hzy hz⟩
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarEnergySaturation ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem zero_gradient_off_image (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      z ∉ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      W.horizontal z = 0 ∧ W.vertical z = 0 := by
  let U := R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)
  let H : ℂ → ℝ := fun z => W.horizontal z ^ 2 + W.vertical z ^ 2
  have hU : IsOpen U := (R.limit.plane_open_embedding hG).2.1 _
    (hG.preimage OnePoint.continuous_coe) (Subset.refl _)
  have hH : Integrable H := (Lp.memLp W.horizontal).integrable_sq.add
    (Lp.memLp W.vertical).integrable_sq
  have hn : ∀ z, 0 ≤ H z := fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE : (∫ z in U, H z) = ∫ x in realChartDomain d.physicalDomain,
      gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x := by
    apply Eq.trans _ (R.imageScalar_energy hG i).2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (W.gradient_on_image hsch hG)] with z hz hg
    rcases hg hz with ⟨hx, hy⟩
    simp only [H, euclideanGradientEnergy, hx, hy]
  have hzero : (∫ z in Uᶜ, H z) = 0 := by
    have hsplit := integral_add_compl hU.measurableSet hH
    have hbound := W.energy
    have hpos : 0 ≤ ∫ z in Uᶜ, H z := integral_nonneg hn
    change (∫ z, H z) ≤ _ at hbound
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hn (hH.restrict (s := Uᶜ))).mp hzero
  change ∀ᵐ z ∂volume.restrict Uᶜ, H z = 0 at hae
  rw [ae_restrict_iff' hU.isClosed_compl.measurableSet] at hae
  filter_upwards [hae] with z hz hout
  have hh : W.horizontal z ^ 2 + W.vertical z ^ 2 = 0 := hz hout
  constructor
  · nlinarith [sq_nonneg (W.vertical z)]
  · nlinarith [sq_nonneg (W.horizontal z)]
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexSobolevTransport ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
@[simp] theorem complexPlaneCoordinates_zero :
    complexPlaneCoordinates (EuclideanSpace.single 0 1) = 1 := by
  simp only [complexPlaneCoordinates, ContinuousLinearEquiv.trans_apply,
    euclideanPlaneCoordinates_single_zero]
  apply Complex.ext <;> rfl
@[simp] theorem complexPlaneCoordinates_one :
    complexPlaneCoordinates (EuclideanSpace.single 1 1) = Complex.I := by
  simp only [complexPlaneCoordinates, ContinuousLinearEquiv.trans_apply,
    euclideanPlaneCoordinates_single_one]
  apply Complex.ext <;> rfl
theorem complexPlaneCoordinates_measurePreserving :
    MeasurePreserving complexPlaneCoordinates volume volume :=
  (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
    euclideanPlaneCoordinates_measurePreserving
theorem weakPartial_of_complex_identity
    {f G : ℂ → ℝ} (i : Fin 2) (v : ℂ)
    (hv : complexPlaneCoordinates (EuclideanSpace.single i 1) = v)
    (hweak : ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ z, f z * fderiv ℝ ψ z v) = -(∫ z, G z * ψ z))
    (U : Set ℂ) :
    DeGiorgi.HasWeakPartialDeriv i (G ∘ complexPlaneCoordinates)
      (f ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' U) := by
  intro φ hφ hs hsub
  let e := complexPlaneCoordinates
  let ψ : ℂ → ℝ := φ ∘ e.symm
  have hψ : ContDiff ℝ 1 ψ := (hφ.comp e.symm.contDiff).of_le (by simp)
  have hsψ : HasCompactSupport ψ := hs.comp_homeomorph e.symm.toHomeomorph
  have hd (z : ℂ) : fderiv ℝ ψ z v =
      fderiv ℝ φ (e.symm z) (EuclideanSpace.single i 1) := by
    rw [fderiv_comp z (hφ.differentiable (by simp)).differentiableAt e.symm.differentiableAt,
      e.symm.fderiv]
    change fderiv ℝ φ (e.symm z) (e.symm v) = _
    rw [← hv, ContinuousLinearEquiv.symm_apply_apply]
  have hleft : ∀ x, x ∉ e ⁻¹' U →
      (f ∘ e) x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hnx : x ∉ tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      fun h => hx (hsub ((tsupport_fderiv_apply_subset ℝ _ ) h))
    rw [image_eq_zero_of_notMem_tsupport hnx, mul_zero]
  have hright : ∀ x, x ∉ e ⁻¹' U → (G ∘ e) x * φ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  have he : MeasurePreserving e volume volume := complexPlaneCoordinates_measurePreserving
  calc
    _ = ∫ x, f (e x) * fderiv ℝ ψ (e x) v := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [hd, ContinuousLinearEquiv.symm_apply_apply, comp_apply]
    _ = ∫ z, f z * fderiv ℝ ψ z v :=
      he.integral_comp e.toHomeomorph.measurableEmbedding (fun z => f z * fderiv ℝ ψ z v)
    _ = -(∫ z, G z * ψ z) := hweak ψ hψ hsψ
    _ = _ := by
      rw [← he.integral_comp e.toHomeomorph.measurableEmbedding (fun z => G z * ψ z)]
      simp only [ψ, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedWeakRange ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem ae_mem_unitInterval_of_weak_limit
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : ℕ → X → ℝ} (hm : ∀ n, AEStronglyMeasurable (u n) μ)
    (hb : ∀ n x, u n x ∈ Icc 0 1) (V : Lp ℝ 2 μ)
    (hw : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, u n x * w x ∂μ)
      atTop (𝓝 (∫ x, V x * w x ∂μ))) :
    ∀ᵐ x ∂μ, V x ∈ Icc 0 1 := by
  have hi (n : ℕ) : Integrable (u n) μ := by
    apply MemLp.integrable (q := 2) (by norm_num)
    apply MemLp.of_bound (hm n) 1
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]
      exact (hb n x).2
  have hlim (s : Set X) (hs : MeasurableSet s) :
      Tendsto (fun n => ∫ x in s, u n x ∂μ) atTop (𝓝 (∫ x in s, V x ∂μ)) := by
    have he (f : X → ℝ) : (∫ x, f x * s.indicator (fun _ => (1 : ℝ)) x ∂μ) =
        ∫ x in s, f x ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ s <;> simp [hx]
    simpa only [he] using tendsto_pairings_with_memLp_test hw
      (memLp_indicator_const 2 hs 1 (Or.inr (measure_ne_top μ s)))
  have hlo : ∀ᵐ x ∂μ, 0 ≤ V x := by
    apply ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp V).integrable (by norm_num))
    intro s hs _
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hlim s hs)
      (Eventually.of_forall fun n => integral_nonneg (fun x => (hb n x).1))
  have hhi : ∀ᵐ x ∂μ, V x ≤ 1 := by
    apply ae_le_of_forall_setIntegral_le ((Lp.memLp V).integrable (by norm_num)) (integrable_const 1)
    intro s hs _
    apply le_of_tendsto_of_tendsto (hlim s hs) tendsto_const_nhds
    exact Eventually.of_forall fun n => integral_mono (hi n).integrableOn
      (integrable_const 1) (fun x => (hb n x).2)
  filter_upwards [hlo, hhi] with x hx hy
  exact ⟨hx, hy⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarLocalLp ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem planarVolume_absolutelyContinuous_sphericalArea :
    (volume : Measure ℂ) ≪ planarSphericalArea :=
  withDensity_absolutelyContinuous'
    continuous_sphericalAreaDensity.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (sphericalAreaDensity_pos z)).ne')
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem scalar_unit_spherical : ∀ᵐ z ∂planarSphericalArea, W.scalar z ∈ Icc 0 1 :=
  ae_mem_unitInterval_of_weak_limit
    (fun n => (W.fillings (W.subsequence n)).filled_measurable.aestronglyMeasurable)
    (fun n z => (W.fillings (W.subsequence n)).filled_mem z) W.scalar W.scalar_weak
 theorem scalar_unit : ∀ᵐ z ∂(volume : Measure ℂ), W.scalar z ∈ Icc 0 1 :=
  planarVolume_absolutelyContinuous_sphericalArea.ae_le W.scalar_unit_spherical
 theorem scalar_aestronglyMeasurable : AEStronglyMeasurable W.scalar (volume : Measure ℂ) :=
  (Lp.aestronglyMeasurable W.scalar).mono_ac planarVolume_absolutelyContinuous_sphericalArea
 theorem scalar_memLp_on {K : Set ℂ} (hK : volume K ≠ ∞) :
    MemLp W.scalar 2 (volume.restrict K) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict K) := isFiniteMeasure_restrict.mpr hK
  apply MemLp.of_bound W.scalar_aestronglyMeasurable.restrict 1
  filter_upwards [ae_restrict_of_ae W.scalar_unit] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
  exact hz.2
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarSobolevLimit ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem memW1p_on {U : Set ℂ} (hU : MeasurableSet U) (hfinite : volume U ≠ ∞) :
    DeGiorgi.MemW1p 2 (W.scalar ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' U) := by
  have hm := complexPlaneCoordinates_measurePreserving.restrict_preimage hU
  refine ⟨(W.scalar_memLp_on hfinite).comp_measurePreserving hm, ?_⟩
  intro j
  fin_cases j
  · refine ⟨W.horizontal ∘ complexPlaneCoordinates,
      ((Lp.memLp W.horizontal).restrict U).comp_measurePreserving hm, ?_⟩
    exact weakPartial_of_complex_identity 0 1 complexPlaneCoordinates_zero
      (fun φ hφ hs => (W.derivative φ hφ hs).1) U
  · refine ⟨W.vertical ∘ complexPlaneCoordinates,
      ((Lp.memLp W.vertical).restrict U).comp_measurePreserving hm, ?_⟩
    exact weakPartial_of_complex_identity 1 Complex.I complexPlaneCoordinates_one
      (fun φ hφ hs => (W.derivative φ hφ hs).2) U
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarBoundedRepresentative ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 public def boundedRepresentative (x : EuclideanPlane) : ℝ :=
  clipScalar (W.scalar (complexPlaneCoordinates x))
 public def planarWeakGradient (x : EuclideanPlane) : EuclideanPlane :=
  WithLp.toLp 2 (fun j => if j = 0 then W.horizontal (complexPlaneCoordinates x)
    else W.vertical (complexPlaneCoordinates x))
 theorem boundedRepresentative_unit (x : EuclideanPlane) :
    W.boundedRepresentative x ∈ Icc 0 1 := clipScalar_mem _
 theorem boundedRepresentative_ae : W.boundedRepresentative =ᵐ[volume]
    W.scalar ∘ complexPlaneCoordinates := by
  filter_upwards [complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving.ae W.scalar_unit]
    with x hx
  exact clipScalar_eq hx
 theorem boundedRepresentative_measurable : AEStronglyMeasurable W.boundedRepresentative volume :=
  clipScalar_lipschitz.continuous.comp_aestronglyMeasurable
    (W.scalar_aestronglyMeasurable.comp_quasiMeasurePreserving
      complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving)
 theorem planarWeakGradient_memLp (j : Fin 2) :
    MemLp (fun x => W.planarWeakGradient x j) 2 volume := by
  fin_cases j
  · change MemLp (W.horizontal ∘ complexPlaneCoordinates) 2 volume
    exact (Lp.memLp W.horizontal).comp_measurePreserving complexPlaneCoordinates_measurePreserving
  · change MemLp (W.vertical ∘ complexPlaneCoordinates) 2 volume
    exact (Lp.memLp W.vertical).comp_measurePreserving complexPlaneCoordinates_measurePreserving
 theorem boundedRepresentative_weak :
    DeGiorgi.HasWeakGrad W.planarWeakGradient W.boundedRepresentative univ := by
  have hsame (j : Fin 2) (g : EuclideanPlane → ℝ)
      (hw : DeGiorgi.HasWeakPartialDeriv j g (W.scalar ∘ complexPlaneCoordinates) univ) :
      DeGiorgi.HasWeakPartialDeriv j g W.boundedRepresentative univ := by
    intro φ hφ hs hsub
    have ht := hw φ hφ hs hsub
    simp only [Measure.restrict_univ] at ht ⊢
    rw [← ht]
    apply integral_congr_ae
    filter_upwards [W.boundedRepresentative_ae] with x hx
    rw [hx]
  intro j
  fin_cases j
  · change DeGiorgi.HasWeakPartialDeriv 0 (W.horizontal ∘ complexPlaneCoordinates)
      W.boundedRepresentative univ
    apply hsame
    simpa only [preimage_univ] using weakPartial_of_complex_identity 0 1 complexPlaneCoordinates_zero
      (fun φ hφ hs => (W.derivative φ hφ hs).1) univ
  · change DeGiorgi.HasWeakPartialDeriv 1 (W.vertical ∘ complexPlaneCoordinates)
      W.boundedRepresentative univ
    apply hsame
    simpa only [preimage_univ] using weakPartial_of_complex_identity 1 Complex.I complexPlaneCoordinates_one
      (fun φ hφ hs => (W.derivative φ hφ hs).2) univ
 theorem planarWeakGradient_zero_off_image (hsch : PlanarSchoenflies)
    (hG : IsOpen d.physicalDomain) (j : Fin 2) :
    ∀ᵐ x ∂volume, complexPlaneCoordinates x ∉
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
        W.planarWeakGradient x j = 0 := by
  filter_upwards [complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving.ae
    (W.zero_gradient_off_image hsch hG)] with x hx hout
  fin_cases j
  · exact (hx hout).1
  · exact (hx hout).2
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2ProductConvergence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem abs_integral_mul_le_eLpNorm_two
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have he : (∫ x, f x * g x ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp only [Real.inner_apply, hx, hy]
  rw [he, ← Lp.norm_toLp, ← Lp.norm_toLp]
  exact abs_real_inner_le_norm _ _
 theorem tendsto_integral_bounded_mul_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} {G : X → ℝ} {h : ℕ → X → ℝ} {H φ : X → ℝ}
    (hg : ∀ n, MemLp (g n) 2 μ) (hG : MemLp G 2 μ) (hφ : MemLp φ 2 μ)
    (hl : Tendsto (fun n => eLpNorm (fun x => g n x - G x) 2 μ) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (h n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, ∀ᵐ x ∂μ, ‖h n x‖ ≤ C)
    (hp : ∀ᵐ x ∂μ, Tendsto (fun n => h n x) atTop (𝓝 (H x))) :
    Tendsto (fun n => ∫ x, h n x * g n x * φ x ∂μ) atTop
      (𝓝 (∫ x, H x * G x * φ x ∂μ)) := by
  have hH : AEStronglyMeasurable H μ := aestronglyMeasurable_of_tendsto_ae atTop hm hp
  have hHb : ∀ᵐ x ∂μ, ‖H x‖ ≤ C := by
    filter_upwards [hp, ae_all_iff.2 hb] with x hx hb
    exact le_of_tendsto hx.norm (Eventually.of_forall hb)
  have hprod : Integrable (fun x => G x * φ x) μ := hG.integrable_mul hφ
  have hdom : Integrable (fun x => C * ‖G x * φ x‖) μ := hprod.norm.const_mul C
  have hmain := tendsto_integral_of_dominated_convergence
    (F := fun n x => h n x * G x * φ x) (f := fun x => H x * G x * φ x)
    (fun x => C * ‖G x * φ x‖)
    (fun n => ((hm n).mul hG.aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    hdom (fun n => by
      filter_upwards [hb n] with x hx
      simpa only [norm_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hx (norm_nonneg (G x * φ x)))
    (by filter_upwards [hp] with x hx; exact (hx.mul_const _).mul_const _)
  have herr : Tendsto (fun n => ∫ x, h n x * (g n x - G x) * φ x ∂μ)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n => (eLpNorm (fun x => g n x - G x) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal (by simp)).comp hl
    apply squeeze_zero_norm' _ (by
      simpa using ((hnorm.const_mul C).mul_const (eLpNorm φ 2 μ).toReal))
    apply Eventually.of_forall
    intro n
    let D : X → ℝ := fun x => g n x - G x
    have hD : MemLp D 2 μ := (hg n).sub hG
    have hint : Integrable (fun x => ‖D x‖ * ‖φ x‖) μ := hD.norm.integrable_mul hφ.norm
    calc
      ‖∫ x, h n x * D x * φ x ∂μ‖ ≤ ∫ x, ‖h n x * D x * φ x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * (‖D x‖ * ‖φ x‖) ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          (hint.const_mul C)
        filter_upwards [hb n] with x hx
        simpa only [norm_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg (D x)) (norm_nonneg (φ x)))
      _ = C * ∫ x, ‖D x‖ * ‖φ x‖ ∂μ := integral_const_mul _ _
      _ ≤ C * ((eLpNorm D 2 μ).toReal * (eLpNorm φ 2 μ).toReal) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have ha := abs_integral_mul_le_eLpNorm_two hD.norm hφ.norm
        have hn : 0 ≤ ∫ x, ‖D x‖ * ‖φ x‖ ∂μ := integral_nonneg
          (fun x => mul_nonneg (norm_nonneg (D x)) (norm_nonneg (φ x)))
        rw [eLpNorm_norm _, eLpNorm_norm _, abs_of_nonneg hn] at ha
        exact ha
      _ = C * (eLpNorm D 2 μ).toReal * (eLpNorm φ 2 μ).toReal := by ring
  have hsum := herr.add hmain
  simp only [zero_add] at hsum
  convert hsum using 1
  funext n
  have hfirst : Integrable (fun x => h n x * (g n x - G x) * φ x) μ := by
    apply ( ((hg n).sub hG).integrable_mul hφ).norm.const_mul C |>.mono'
      (((hm n).mul ((hg n).sub hG).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    filter_upwards [hb n] with x hx
    change ‖h n x * (g n x - G x) * φ x‖ ≤ C * ‖(g n x - G x) * φ x‖
    simpa only [norm_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hx (norm_nonneg ((g n x - G x) * φ x))
  have hsecond : Integrable (fun x => h n x * G x * φ x) μ := by
    apply hdom.mono' (((hm n).mul hG.aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    filter_upwards [hb n] with x hx
    change ‖h n x * G x * φ x‖ ≤ C * ‖G x * φ x‖
    simpa only [norm_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hx (norm_nonneg (G x * φ x))
  rw [← integral_add hfirst hsecond]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedSobolevChain ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem bounded_sobolev_chain_rule_Icc
    {u : EuclideanPlane → ℝ} (hw : DeGiorgi.MemW1pWitness 2 u univ)
    (hsu : HasCompactSupport u) {a b : ℝ} (hu : ∀ x, u x ∈ Icc a b) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => deriv F (u x) * hw.weakGrad x i)
      (F ∘ u) univ := by
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  have hgi : MemLp (fun x => hw.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hw.weakGrad_component_memLp i
  let un := planarMollification u
  have hb (n : ℕ) (x : EuclideanPlane) : un n x ∈ Icc a b :=
    planarMollification_mem_Icc huL.aestronglyMeasurable hu n x
  have hsm (n : ℕ) : ContDiff ℝ 1 (un n) :=
    (planarMollification_smooth (huL.locallyIntegrable (by norm_num)) n).of_le (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (hF.continuous_deriv le_rfl).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg (F (u 0))).trans (hB (u 0) (hu 0))
  have hC0 : 0 ≤ C := (norm_nonneg (deriv F (u 0))).trans (hC (u 0) (hu 0))
  have hmeasure : TendstoInMeasure volume un atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun n => (planarMollification_smooth (huL.locallyIntegrable (by norm_num)) n).continuous.aestronglyMeasurable)
      huL.aestronglyMeasurable (planarMollification_tendsto_L2 huL)
  obtain ⟨σ, hσ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  intro φ hφ hs hsub
  let v : EuclideanPlane := EuclideanSpace.single i 1
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsdφ : HasCompactSupport (fun x => fderiv ℝ φ x v) := hs.fderiv_apply (𝕜 := ℝ) v
  have hleft := tendsto_integral_of_dominated_convergence
    (F := fun n x => F (un (σ n) x) * fderiv ℝ φ x v)
    (f := fun x => F (u x) * fderiv ℝ φ x v)
    (fun x => B * ‖fderiv ℝ φ x v‖)
    (fun n => ((hF.comp (hsm (σ n))).continuous.aestronglyMeasurable).mul
      hdφ.aestronglyMeasurable)
    ((hdφ.integrable_of_hasCompactSupport hsdφ).norm.const_mul B)
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _ (hb _ x)) (norm_nonneg _))
    (by filter_upwards [hae] with x hx
        exact ((hF.continuous.tendsto _).comp hx).mul_const _)
  have hright := tendsto_integral_bounded_mul_L2
    (g := fun n x => fderiv ℝ (un (σ n)) x v)
    (G := fun x => hw.weakGrad x i)
    (h := fun n x => deriv F (un (σ n) x))
    (H := fun x => deriv F (u x))
    (φ := φ)
    (fun n => by
      have hd : Continuous (fun x => fderiv ℝ (un (σ n)) x v) :=
        ((hsm (σ n)).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact hd.memLp_of_hasCompactSupport
        ((planarMollification_hasCompactSupport hsu (σ n)).fderiv_apply (𝕜 := ℝ) v))
    hgi (hφ.continuous.memLp_of_hasCompactSupport hs)
    ((planarMollification_tendsto_gradient_L2 hw i).comp hσ.tendsto_atTop)
    (fun n => ((hF.continuous_deriv le_rfl).comp (hsm (σ n)).continuous).aestronglyMeasurable)
    hC0 (fun n => Eventually.of_forall fun x => hC _ (hb _ x))
    (by filter_upwards [hae] with x hx
        exact ((hF.continuous_deriv le_rfl).tendsto _).comp hx)
  have heq (n : ℕ) :
      (∫ x, F (un (σ n) x) * fderiv ℝ φ x v) =
        -(∫ x, deriv F (un (σ n) x) * fderiv ℝ (un (σ n)) x v * φ x) := by
    have hi := DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := i) isOpen_univ
      (hF.comp (hsm (σ n))) φ hφ hs hsub
    simp only [Measure.restrict_univ] at hi
    have he (x : EuclideanPlane) : fderiv ℝ (F ∘ un (σ n)) x v =
        deriv F (un (σ n) x) * fderiv ℝ (un (σ n)) x v := by
      have hd := (hF.differentiable one_ne_zero (un (σ n) x)).hasDerivAt.comp_hasFDerivAt x
        ((hsm (σ n)).differentiable one_ne_zero x).hasFDerivAt
      simpa only [smul_apply, smul_eq_mul] using
        congrArg (fun L : EuclideanPlane →L[ℝ] ℝ => L v) hd.fderiv
    change (∫ x, F (un (σ n) x) * fderiv ℝ φ x v) =
      -(∫ x, fderiv ℝ (F ∘ un (σ n)) x v * φ x) at hi
    simpa only [he] using hi
  simp only [Measure.restrict_univ]
  exact tendsto_nhds_unique hleft (by simpa only [heq] using hright.neg)
 theorem bounded_sobolev_chain_rule
    {u : EuclideanPlane → ℝ} (hw : DeGiorgi.MemW1pWitness 2 u univ)
    (hsu : HasCompactSupport u) (hu : ∀ x, u x ∈ Icc 0 1) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => deriv F (u x) * hw.weakGrad x i)
      (F ∘ u) univ := bounded_sobolev_chain_rule_Icc hw hsu hu hF i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ZeroWeakGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Convolution
noncomputable section
namespace CircleDomainRigidity
theorem zero_of_compact_support_zero_weak_gradient
    {u : EuclideanPlane → ℝ} (hw : DeGiorgi.MemW1pWitness 2 u univ)
    (hs : HasCompactSupport u)
    (hg : ∀ i : Fin 2, (fun x => hw.weakGrad x i) =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 := by
  have hu : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  have hzero (n : ℕ) : planarMollification u n = 0 := by
    have hd (x : EuclideanPlane) : fderiv ℝ (planarMollification u n) x = 0 := by
      have heq : (fderiv ℝ (planarMollification u n) x).toLinearMap = 0 := by
        apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
        intro i
        change (fderiv ℝ (planarMollification u n) x)
          ((EuclideanSpace.basisFun (Fin 2) ℝ) i) = 0
        rw [EuclideanSpace.basisFun_apply, planarMollification_derivative hw]
        have he := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
          (EventuallyEq.refl (ae volume) ((DeGiorgi.shrinkingBump (d := 2) n).normed volume)) (hg i)
        rw [he, convolution_zero]
        rfl
      ext y
      exact LinearMap.congr_fun heq y
    have hc := planarMollification_hasCompactSupport hs n
    obtain ⟨y, hy⟩ : ∃ y, y ∉ tsupport (planarMollification u n) :=
      (Set.ne_univ_iff_exists_notMem _).mp hc.isCompact.ne_univ
    funext x
    exact (is_const_of_fderiv_eq_zero
      ((planarMollification_smooth (hu.locallyIntegrable (by norm_num)) n).differentiable
        (by simp)) hd x y).trans (image_eq_zero_of_notMem_tsupport hy)
  have ht := planarMollification_tendsto_L2 hu
  simp only [hzero, Pi.zero_apply, zero_sub] at ht
  change Tendsto (fun _ : ℕ => eLpNorm (-u) 2 volume) atTop (𝓝 0) at ht
  rw [eLpNorm_neg] at ht
  exact (eLpNorm_eq_zero_iff hu.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp
    (tendsto_nhds_unique tendsto_const_nhds ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevRangeBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem ae_le_of_compact_sobolev_gradient_zero_above
    {u : EuclideanPlane → ℝ} (hw : DeGiorgi.MemW1pWitness 2 u univ)
    (hs : HasCompactSupport u) (hu : ∀ x, u x ∈ Icc 0 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ i : Fin 2, ∀ᵐ x ∂volume, b < u x → hw.weakGrad x i = 0) :
    ∀ᵐ x ∂volume, u x ≤ b := by
  let F : ℝ → ℝ := fun t => Real.smoothTransition (t - b)
  have hF : ContDiff ℝ 1 F := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hF0 : F 0 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hFs : HasCompactSupport (F ∘ u) := hs.comp_left hF0
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  have hm : AEStronglyMeasurable (F ∘ u) volume :=
    hF.continuous.comp_aestronglyMeasurable huL.aestronglyMeasurable
  have hL : MemLp (F ∘ u) 2 volume := by
    let K := tsupport (F ∘ u)
    let : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hFs.isCompact.measure_lt_top.ne
    have ht : MemLp (F ∘ u) 2 (volume.restrict K) :=
      MemLp.of_bound hm.restrict 1 (Eventually.of_forall fun x => by
        change ‖Real.smoothTransition (u x - b)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
    have he : K.indicator (F ∘ u) = F ∘ u := by
      funext x
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport hx).symm
    rw [← he]
    exact (memLp_indicator_iff_restrict hFs.isCompact.isClosed.measurableSet).mpr ht
  have hd (t : ℝ) (ht : t ≤ b) : deriv F t = 0 := by
    apply IsLocalMin.deriv_eq_zero
    apply Eventually.of_forall
    intro y
    change F t ≤ F y
    have hz : F t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
    rw [hz]
    exact Real.smoothTransition.nonneg _
  have hgrad (i : Fin 2) :
      (fun x => deriv F (u x) * hw.weakGrad x i) =ᵐ[volume] 0 := by
    filter_upwards [hg i] with x hx
    by_cases ht : b < u x
    · simp only [hx ht, mul_zero, Pi.zero_apply]
    · simp only [hd _ (le_of_not_gt ht), zero_mul, Pi.zero_apply]
  let hW : DeGiorgi.MemW1pWitness 2 (F ∘ u) univ := {
    memLp := by simpa only [Measure.restrict_univ] using hL
    weakGrad := 0
    weakGrad_component_memLp := by
      intro i
      simp
    isWeakGrad := by
      intro i φ hφ hφs hφsub
      have ht := bounded_sobolev_chain_rule hw hs hu hF i φ hφ hφs hφsub
      have hi : (∫ x in univ, deriv F (u x) * hw.weakGrad x i * φ x) = 0 := by
        simp only [Measure.restrict_univ]
        apply integral_eq_zero_of_ae
        filter_upwards [hgrad i] with x hx
        change deriv F (u x) * hw.weakGrad x i = 0 at hx
        simp only [hx, zero_mul, Pi.zero_apply]
      rw [hi, neg_zero] at ht
      simpa using ht }
  have hz := zero_of_compact_support_zero_weak_gradient hW hFs
    (fun _ => Eventually.of_forall fun _ => rfl)
  filter_upwards [hz] with x hx
  exact sub_nonpos.mp (Real.smoothTransition.zero_iff_nonpos.mp hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundedCompactCutoff ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem locallyIntegrable_of_unit_bound {f : EuclideanPlane → ℝ}
    (hm : AEStronglyMeasurable f volume) (hf : ∀ x, f x ∈ Icc 0 1) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply (MemLp.of_bound (p := (2 : ℝ≥0∞)) hm.restrict 1 ?_).integrable (by norm_num)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2
 public def boundedCompactCutoffWitness
    {f : EuclideanPlane → ℝ} {G : EuclideanPlane → EuclideanPlane}
    (hm : AEStronglyMeasurable f volume) (hf : ∀ x, f x ∈ Icc 0 1)
    (hG : ∀ i : Fin 2, MemLp (fun x => G x i) 2 volume)
    (hw : DeGiorgi.HasWeakGrad G f univ)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hs : HasCompactSupport η) :
    DeGiorgi.MemW1pWitness 2 (fun x => η x * f x) univ where
  memLp := by
    simp only [Measure.restrict_univ]
    apply (hη.continuous.memLp_of_hasCompactSupport hs : MemLp η 2 volume).of_le
      (hη.continuous.aestronglyMeasurable.mul hm)
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply]
      rw [norm_mul, Real.norm_eq_abs (f x), abs_of_nonneg (hf x).1]
      exact (mul_le_mul_of_nonneg_left (hf x).2 (norm_nonneg _)).trans_eq (mul_one _)
  weakGrad := fun x => WithLp.toLp 2 (fun i =>
    η x * G x i + fderiv ℝ η x (EuclideanSpace.single i 1) * f x)
  weakGrad_component_memLp := by
    intro i
    simp only [Measure.restrict_univ]
    obtain ⟨B, hB⟩ := hη.continuous.bounded_above_of_compact_support hs
    have hfirst : MemLp (fun x => η x * G x i) 2 volume := by
      apply (hG i).of_le_mul (c := B)
        (hη.continuous.aestronglyMeasurable.mul (hG i).aestronglyMeasurable)
      exact Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    have hc : Continuous (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsecond : MemLp (fun x => fderiv ℝ η x (EuclideanSpace.single i 1) * f x) 2 volume := by
      apply (hc.memLp_of_hasCompactSupport (hs.fderiv_apply (𝕜 := ℝ) _)
        : MemLp (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) 2 volume).of_le
          (hc.aestronglyMeasurable.mul hm)
      exact Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]
        rw [norm_mul, Real.norm_eq_abs (f x), abs_of_nonneg (hf x).1]
        exact (mul_le_mul_of_nonneg_left (hf x).2 (norm_nonneg _)).trans_eq (mul_one _)
    exact hfirst.add hsecond
  isWeakGrad := by
    intro i
    simpa only [PiLp.toLp_apply] using
      DeGiorgi.HasWeakPartialDeriv.mul_smooth isOpen_univ (hw i) hη
        (by simpa only [Measure.restrict_univ] using locallyIntegrable_of_unit_bound hm hf)
        (by simpa only [Measure.restrict_univ] using (hG i).locallyIntegrable (by norm_num))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalizedSobolevRange ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem localized_sobolev_range
    {f : EuclideanPlane → ℝ} {G : EuclideanPlane → EuclideanPlane}
    (hm : AEStronglyMeasurable f volume) (hf : ∀ x, f x ∈ Icc 0 1)
    (hG : ∀ i : Fin 2, MemLp (fun x => G x i) 2 volume)
    (hw : DeGiorgi.HasWeakGrad G f univ)
    {D : Set EuclideanPlane}
    (hz : ∀ i : Fin 2, ∀ᵐ x ∂volume, x ∉ D → G x i = 0)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : HasCompactSupport η) (hηunit : ∀ x, η x ∈ Icc 0 1)
    (hηd : ∀ x, x ∉ D → fderiv ℝ η x = 0)
    {b : ℝ} (hb : 0 ≤ b)
    (hrange : ∀ᵐ x ∂volume, x ∈ D → η x ≠ 0 → f x ≤ b) :
    ∀ᵐ x ∂volume, η x = 1 → f x ≤ b := by
  let W := boundedCompactCutoffWitness hm hf hG hw hη hs
  have hunit (x : EuclideanPlane) : η x * f x ∈ Icc 0 1 :=
    ⟨mul_nonneg (hηunit x).1 (hf x).1,
      (mul_le_mul (hηunit x).2 (hf x).2 (hf x).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hzero (i : Fin 2) : ∀ᵐ x ∂volume,
      b < η x * f x → W.weakGrad x i = 0 := by
    filter_upwards [hz i, hrange] with x hx hr hex
    have hηne : η x ≠ 0 := by
      intro h
      rw [h, zero_mul] at hex
      exact (not_lt_of_ge hb) hex
    have hfb : b < f x := hex.trans_le (by
      calc η x * f x ≤ 1 * f x := mul_le_mul_of_nonneg_right (hηunit x).2 (hf x).1
           _ = f x := one_mul _)
    have hout : x ∉ D := fun hin => (not_lt_of_ge (hr hin hηne)) hfb
    change η x * G x i + fderiv ℝ η x (EuclideanSpace.single i 1) * f x = 0
    simp only [hx hout, hηd x hout, zero_apply, mul_zero, zero_mul, add_zero]
  have hbound := ae_le_of_compact_sobolev_gradient_zero_above W hs.mul_right hunit hb hzero
  filter_upwards [hbound] with x hx hηx
  simpa only [hηx, one_mul] using hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarLocalizedRange ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem le_on_cutoff_plateau (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : HasCompactSupport η) (hunit : ∀ x, η x ∈ Icc 0 1)
    (hηd : ∀ x, complexPlaneCoordinates x ∉
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) → fderiv ℝ η x = 0)
    {b : ℝ} (hb : 0 ≤ b)
    (hrange : ∀ x, complexPlaneCoordinates x ∈
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      η x ≠ 0 → R.imageScalar i (complexPlaneCoordinates x) ≤ b) :
    ∀ᵐ x ∂volume, η x = 1 → W.scalar (complexPlaneCoordinates x) ≤ b := by
  have he := complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving.ae
    (W.eq_source_ae R hsch hG)
  have h := localized_sobolev_range W.boundedRepresentative_measurable
    W.boundedRepresentative_unit W.planarWeakGradient_memLp W.boundedRepresentative_weak
    (D := complexPlaneCoordinates ⁻¹'
      (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)))
    (W.planarWeakGradient_zero_off_image hsch hG) hη hs hunit hηd hb (by
      filter_upwards [he, W.boundedRepresentative_ae] with x hx hrep hxin hηx
      rw [hrep]
      change W.scalar (complexPlaneCoordinates x) ≤ b
      rw [hx hxin]
      exact hrange x hxin hηx)
  filter_upwards [h, W.boundedRepresentative_ae] with x hx hrep hηx
  have ht := hx hηx
  rwa [hrep] at ht
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RangePreservingCutoff ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_range_preserving_cutoff
    {D O : Set ℂ} (hD : IsOpen D) (hO : IsOpen O)
    (hK : IsCompact (closure O)) (hfront : frontier O ⊆ D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) {b : ℝ}
    (hbound : ∀ z ∈ closure O, z ∈ D → f z < b) :
    ∃ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      (∀ z, η z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ (closure O), η z = 1) ∧
      (∀ z, z ∉ D → fderiv ℝ η z = 0) ∧
      (∀ z ∈ D, η z ≠ 0 → f z ≤ b) := by
  let V := D ∩ f ⁻¹' Iio b
  have hV : IsOpen V := hf.isOpen_inter_preimage hD isOpen_Iio
  have hsub : closure O ⊆ O ∪ V := by
    intro z hz
    by_cases hi : z ∈ O
    · exact Or.inl hi
    · have hd : z ∈ D := hfront ⟨hz, by simpa only [hO.interior_eq] using hi⟩
      exact Or.inr ⟨hd, hbound z hz hd⟩
  obtain ⟨η, hη, hs, hsupp, hunit, hone⟩ :=
    exists_smooth_planar_cutoff hK (hO.union hV) hsub
  refine ⟨η, hη, hs, hunit, hone, ?_, ?_⟩
  · intro z hzD
    by_cases hz : z ∈ closure O
    · have hlocal : η =ᶠ[𝓝 z] fun _ => (1 : ℝ) := hone.filter_mono (nhds_le_nhdsSet hz)
      rw [hlocal.fderiv_eq]
      exact fderiv_const_apply 1
    · apply fderiv_of_notMem_tsupport ℝ
      intro h
      rcases hsupp h with ho | hv
      · exact hz (subset_closure ho)
      · exact hzD hv.1
  · intro z hzD hzη
    rcases hsupp (subset_tsupport η hzη) with ho | hv
    · exact (hbound z (subset_closure ho) hzD).le
    · exact hv.2.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarRegionRange ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem le_on_closed_region (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    {O : Set ℂ} (hO : IsOpen O) (hK : IsCompact (closure O))
    (hfront : frontier O ⊆ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∀ z ∈ closure O,
      z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      R.imageScalar i z < b) :
    ∀ᵐ z ∂volume, z ∈ closure O → W.scalar z ≤ b := by
  have hD := (R.limit.plane_open_embedding hG).2.1 _
    (hG.preimage OnePoint.continuous_coe) (Subset.refl _)
  obtain ⟨η, hη, hs, hu, hone, hd, hr⟩ := exists_range_preserving_cutoff hD hO hK hfront
    (R.imageScalar_contDiffOn hG i).continuousOn hbound
  let e := complexPlaneCoordinates
  have hηE : ContDiff ℝ (⊤ : ℕ∞) (η ∘ e) := hη.comp e.contDiff
  have hdE (x : EuclideanPlane)
      (hx : e x ∉ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) :
      fderiv ℝ (η ∘ e) x = 0 := by
    rw [fderiv_comp x (hη.differentiable (by simp) _ ) e.differentiableAt, hd _ hx]
    simp
  have he := W.le_on_cutoff_plateau hsch hG hηE (hs.comp_homeomorph e.toHomeomorph)
    (fun x => hu (e x)) hdE hb (fun x hx hne => hr (e x) hx hne)
  have hm := complexPlaneCoordinates_measurePreserving.symm e.toHomeomorph.toMeasurableEquiv
  filter_upwards [hm.quasiMeasurePreserving.ae he] with z hz hzO
  have honez : η z = 1 := hone.self_of_nhdsSet z hzO
  change η (e (e.symm z)) = 1 → W.scalar (e (e.symm z)) ≤ b at hz
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using honez)
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplementWeakGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem complement_weak_gradient
    {f : EuclideanPlane → ℝ} {G : EuclideanPlane → EuclideanPlane}
    (hm : AEStronglyMeasurable f volume) (hf : ∀ x, f x ∈ Icc 0 1)
    (hw : DeGiorgi.HasWeakGrad G f univ) :
    DeGiorgi.HasWeakGrad (fun x => -G x) (fun x => 1 - f x) univ := by
  intro i φ hφ hs hsub
  let v : EuclideanPlane := EuclideanSpace.single i 1
  have hd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport (fun x => fderiv ℝ φ x v) := hs.fderiv_apply (𝕜 := ℝ) v
  have hi : Integrable (fun x => f x * fderiv ℝ φ x v) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_of_unit_bound hm hf).integrable_smul_right_of_hasCompactSupport hd hds
  have hz := (DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := i) isOpen_univ
    (f := fun _ : EuclideanPlane => (1 : ℝ)) contDiff_const) φ hφ hs hsub
  simp only [fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero,
    one_mul, Measure.restrict_univ] at hz
  have h := hw i φ hφ hs hsub
  simp only [Measure.restrict_univ] at h ⊢
  change (∫ x, (1 - f x) * fderiv ℝ φ x v) = -(∫ x, -(G x i) * φ x)
  simp only [sub_mul, one_mul, neg_mul, integral_neg]
  rw [integral_sub (hd.integrable_of_hasCompactSupport hds) hi]
  change (∫ x, fderiv ℝ φ x v) = 0 at hz
  change (∫ x, f x * fderiv ℝ φ x v) = -(∫ x, G x i * φ x) at h
  linarith
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarRegionLowerRange ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem ge_on_closed_region (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    {O : Set ℂ} (hO : IsOpen O) (hK : IsCompact (closure O))
    (hfront : frontier O ⊆ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain))
    {a : ℝ} (ha : a ≤ 1)
    (hbound : ∀ z ∈ closure O,
      z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      a < R.imageScalar i z) :
    ∀ᵐ z ∂volume, z ∈ closure O → a ≤ W.scalar z := by
  have hD := (R.limit.plane_open_embedding hG).2.1 _
    (hG.preimage OnePoint.continuous_coe) (Subset.refl _)
  have hc : ContinuousOn (fun z => 1 - R.imageScalar i z)
      (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) :=
    continuousOn_const.sub (R.imageScalar_contDiffOn hG i).continuousOn
  obtain ⟨η, hη, hs, hu, hone, hd, hr⟩ := exists_range_preserving_cutoff hD hO hK hfront hc
    (b := 1 - a) (fun z hz hzi => sub_lt_sub_left (hbound z hz hzi) 1)
  let e := complexPlaneCoordinates
  have hdE (x : EuclideanPlane)
      (hx : e x ∉ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) :
      fderiv ℝ (η ∘ e) x = 0 := by
    rw [fderiv_comp x (hη.differentiable (by simp) _) e.differentiableAt, hd _ hx]
    simp
  have hsource := complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving.ae
    (W.eq_source_ae R hsch hG)
  have hcomp := localized_sobolev_range
    (aestronglyMeasurable_const.sub W.boundedRepresentative_measurable)
    (f := fun x => 1 - W.boundedRepresentative x)
    (G := fun x => -W.planarWeakGradient x)
    (fun x => ⟨sub_nonneg.mpr (W.boundedRepresentative_unit x).2,
      sub_le_self 1 (W.boundedRepresentative_unit x).1⟩)
    (fun j => (W.planarWeakGradient_memLp j).neg)
    (complement_weak_gradient W.boundedRepresentative_measurable W.boundedRepresentative_unit
      W.boundedRepresentative_weak)
    (D := e ⁻¹' (R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)))
    (fun j => by
      filter_upwards [W.planarWeakGradient_zero_off_image hsch hG j] with x hx hout
      change -W.planarWeakGradient x j = 0
      rw [hx hout, neg_zero])
    (hη.comp e.contDiff) (hs.comp_homeomorph e.toHomeomorph) (fun x => hu (e x)) hdE
    (sub_nonneg.mpr ha) (by
      filter_upwards [hsource, W.boundedRepresentative_ae] with x hx hrep hxin hηx
      rw [hrep]
      change 1 - W.scalar (e x) ≤ 1 - a
      rw [hx hxin]
      exact hr (e x) hxin hηx)
  have hE : ∀ᵐ x ∂volume, (η ∘ e) x = 1 → a ≤ W.scalar (e x) := by
    filter_upwards [hcomp, W.boundedRepresentative_ae] with x hx hrep hηx
    have h := hx hηx
    rw [hrep] at h
    change 1 - W.scalar (e x) ≤ 1 - a at h
    linarith
  have hm := complexPlaneCoordinates_measurePreserving.symm e.toHomeomorph.toMeasurableEquiv
  filter_upwards [hm.quasiMeasurePreserving.ae hE] with z hz hzO
  have honez : η z = 1 := hone.self_of_nhdsSet z hzO
  change η (e (e.symm z)) = 1 → a ≤ W.scalar (e (e.symm z)) at hz
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using honez)
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarTerminalRange ===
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
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem imageScalar_lt_on_terminal (hG : IsOpen d.physicalDomain) (i : Fin m)
    (n : ℕ) (j : Fin (R.limit.cores n).count) {b : ℝ}
    (hb : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
      (x : Sphere) ∈ d.physicalDomain → (Q i).physical (Complex.equivRealProdCLM x) < b) :
    ∀ z ∈ closure (jordanInterior (R.limit.contours n j)),
      z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      R.imageScalar i z < b := by
  have hcap := target_closed_collar_subset_image
    ((R.limit.cores n).disk j) (R.limit.contours n j)
    ((R.limit.cores n).boundary_subset_domain j)
    (R.limit.boundary n j) (R.limit.side n j) (Subset.refl _)
  intro z hz himg
  have hzV : (z : Sphere) ∈ extendAtInfinity R.limit.function '' d.physicalDomain := by
    obtain ⟨x, hx, rfl⟩ := himg
    exact ⟨(x : Sphere), hx, by simp⟩
  obtain ⟨p, ⟨hpG, hpcap⟩, he⟩ := hcap ⟨hzV, z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hpcap
  have hxz : R.limit.function x = z := OnePoint.coe_injective (by simpa using he)
  rw [← hxz, R.imageScalar_apply hG i hpG]
  exact hb x hx hpG
 theorem terminal_frontier_subset_image (n : ℕ) (j : Fin (R.limit.cores n).count) :
    frontier (jordanInterior (R.limit.contours n j)) ⊆
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) := by
  intro z hz
  obtain ⟨p, hp, he⟩ := (R.limit.boundary n j).symm ▸
    (show (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior (R.limit.contours n j)) from
      ⟨z, hz, rfl⟩)
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨x, (R.limit.cores n).boundary_subset_domain j ⟨x, hx, rfl⟩, ?_⟩
  exact OnePoint.coe_injective (by simpa using he)
 theorem ScalarWeakLimit.le_on_terminal {i : Fin m} (W : R.ScalarWeakLimit i)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (n : ℕ) (j : Fin (R.limit.cores n).count) {b : ℝ} (hb : 0 ≤ b)
    (hsource : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
      (x : Sphere) ∈ d.physicalDomain → (Q i).physical (Complex.equivRealProdCLM x) < b) :
    ∀ᵐ z ∂volume, z ∈ closure (jordanInterior (R.limit.contours n j)) → W.scalar z ≤ b :=
  W.le_on_closed_region hsch hG (jordanInterior_isOpen _)
    (isCompact_closure_jordanInterior _) (R.terminal_frontier_subset_image n j) hb
    (R.imageScalar_lt_on_terminal hG i n j hsource)
 theorem ScalarWeakLimit.ge_on_terminal {i : Fin m} (W : R.ScalarWeakLimit i)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (n : ℕ) (j : Fin (R.limit.cores n).count) {a : ℝ} (ha : a ≤ 1)
    (hsource : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
      (x : Sphere) ∈ d.physicalDomain → a < (Q i).physical (Complex.equivRealProdCLM x)) :
    ∀ᵐ z ∂volume, z ∈ closure (jordanInterior (R.limit.contours n j)) → a ≤ W.scalar z := by
  apply W.ge_on_closed_region hsch hG (jordanInterior_isOpen _)
    (isCompact_closure_jordanInterior _) (R.terminal_frontier_subset_image n j) ha
  have hcap := target_closed_collar_subset_image
    ((R.limit.cores n).disk j) (R.limit.contours n j)
    ((R.limit.cores n).boundary_subset_domain j)
    (R.limit.boundary n j) (R.limit.side n j) (Subset.refl _)
  intro z hz himg
  have hzV : (z : Sphere) ∈ extendAtInfinity R.limit.function '' d.physicalDomain := by
    obtain ⟨x, hx, rfl⟩ := himg
    exact ⟨(x : Sphere), hx, by simp⟩
  obtain ⟨p, ⟨hpG, hpcap⟩, he⟩ := hcap ⟨hzV, z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hpcap
  have hxz : R.limit.function x = z := OnePoint.coe_injective (by simpa using he)
  rw [← hxz, R.imageScalar_apply hG i hpG]
  exact hsource x hx hpG
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarEndCaps ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
namespace RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd L q)
 theorem eventually_source_cap_subset {V : Set Sphere} (hV : IsOpen V)
    (hsub : connectedComponentIn Gᶜ q ⊆ V) :
    ∀ᶠ n in atTop, closedTerminalCap ((L.cores n).disk (E.address n)) ⊆ V := by
  obtain ⟨N, hN⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap _).isClosed) E.source_cap_antitone hV
    (by rwa [← E.source])
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (E.source_cap_antitone hn).trans hN
 theorem eventually_source_values {u : Sphere → ℝ} (hu : Continuous u)
    (hc : ∀ p ∈ connectedComponentIn Gᶜ q, u p = u q)
    {a b : ℝ} (ha : a < u q) (hb : u q < b) :
    ∀ᶠ n in atTop, ∀ p ∈ closedTerminalCap ((L.cores n).disk (E.address n)),
      u p ∈ Ioo a b := by
  apply E.eventually_source_cap_subset (isOpen_Ioo.preimage hu)
  intro p hp
  change u p ∈ Ioo a b
  rw [hc p hp]
  exact ⟨ha, hb⟩
end RealTargetEnd
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SourceEndProjection ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε}
namespace AssignedRealModelLimit
variable (L : AssignedRealModelLimit M)
 public structure SourceEndAt (p : Sphere) where
  source : Sphere
  outside : source ∈ Gᶜ
  matching : RealTargetEnd L source
  point_eq : matching.point = p
 public def chosenSourceEnd (hG : IsOpen G) (p : Sphere)
    (hp : p ∉ extendAtInfinity L.function '' G) : L.SourceEndAt p := by
  classical
  exact Classical.choice (show Nonempty (L.SourceEndAt p) from by
    obtain ⟨q, hq, E, he⟩ := L.exists_source_end hG hp
    exact ⟨⟨q, hq, E, he⟩⟩)
 public def sourceProjection (hG : IsOpen G) (π : Sphere → Sphere) (p : Sphere) : Sphere := by
  classical
  exact if hp : p ∈ extendAtInfinity L.function '' G then
    π (invFunOn (extendAtInfinity L.function) G p)
    else π (L.chosenSourceEnd hG p hp).source
 theorem sourceProjection_on_image (hG : IsOpen G) (π : Sphere → Sphere)
    {x : Sphere} (hx : x ∈ G) :
    L.sourceProjection hG π (extendAtInfinity L.function x) = π x := by
  rw [sourceProjection, dif_pos (mem_image_of_mem _ hx),
    L.conformal.bijOn.injOn.leftInvOn_invFunOn hx]
 theorem sourceProjection_off_image (hG : IsOpen G) (π : Sphere → Sphere)
    {p : Sphere} (hp : p ∉ extendAtInfinity L.function '' G) :
    L.sourceProjection hG π p = π (L.chosenSourceEnd hG p hp).source := by
  simp only [sourceProjection, dif_neg hp]
end AssignedRealModelLimit
namespace RealTargetEnd
variable {L : AssignedRealModelLimit M} {q q' : Sphere}
  (E : RealTargetEnd L q)
 theorem source_in_cap_of_target_interior (E' : RealTargetEnd L q') (hq' : q' ∈ Gᶜ)
    (n : ℕ)
    (hp : E'.point ∈ ((↑) : ℂ → Sphere) '' jordanInterior (L.contours n (E.address n))) :
    q' ∈ closedTerminalCap ((L.cores n).disk (E.address n)) := by
  have hp' : E'.point ∈ closedTerminalCap (L.contours n (E'.address n)) :=
    mem_iInter.mp (E'.target ▸ mem_connectedComponentIn E'.outside) n
  have he : E'.address n = E.address n := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_closedTerminalCaps (L.contours n) (L.disjoint n) hne)
      hp' ((image_mono subset_closure) hp)
  have hqcap := mem_iInter.mp (E'.source ▸ mem_connectedComponentIn hq') n
  rwa [he] at hqcap
 theorem projection_in_source_cap (hG : IsOpen G) (π : Sphere → Sphere) (n : ℕ)
    {p : Sphere} (hp : p ∈ ((↑) : ℂ → Sphere) '' jordanInterior (L.contours n (E.address n))) :
    ∃ x ∈ closedTerminalCap ((L.cores n).disk (E.address n)),
      L.sourceProjection hG π p = π x := by
  by_cases hpG : p ∈ extendAtInfinity L.function '' G
  · have ht : p ∈ extendAtInfinity L.function ''
        (G ∩ ((↑) : ℂ → Sphere) '' jordanInterior ((L.cores n).disk (E.address n))) := by
      rw [L.side]
      exact ⟨hpG, hp⟩
    obtain ⟨x, hx, he⟩ := ht
    refine ⟨x, ?_, ?_⟩
    · exact image_mono subset_closure hx.2
    · rw [← he, L.sourceProjection_on_image hG π hx.1]
  · let A := L.chosenSourceEnd hG p hpG
    refine ⟨A.source, E.source_in_cap_of_target_interior A.matching A.outside n ?_, ?_⟩
    · rwa [A.point_eq]
    · exact L.sourceProjection_off_image hG π hpG
end RealTargetEnd
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ContinuousSourceProjection ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε}
namespace AssignedRealModelLimit
variable (L : AssignedRealModelLimit M)
 theorem sourceProjection_continuous (hG : IsOpen G)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (hc : ∀ q p, p ∈ connectedComponentIn Gᶜ q → π p = π q) :
    Continuous (L.sourceProjection hG π) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ extendAtInfinity L.function '' G
  · obtain ⟨x, hx, rfl⟩ := hp
    have hi := continuousAt_conformal_invFunOn L.conformal.1 hG L.conformal.bijOn.injOn hx
    have hcont := hπ.continuousAt.comp hi
    have hval : L.sourceProjection hG π (extendAtInfinity L.function x) =
        π (invFunOn (extendAtInfinity L.function) G (extendAtInfinity L.function x)) := by
      simp only [sourceProjection, dif_pos (mem_image_of_mem _ hx)]
    change Tendsto (L.sourceProjection hG π) (𝓝 (extendAtInfinity L.function x))
      (𝓝 (L.sourceProjection hG π (extendAtInfinity L.function x)))
    rw [hval]
    apply hcont.congr'
    have hV := L.conformal.1.isOpen_image hG hG (Subset.refl G)
    filter_upwards [hV.mem_nhds (mem_image_of_mem _ hx)] with z hz
    simp only [sourceProjection, dif_pos hz, comp_apply]
  · let A := L.chosenSourceEnd hG p hp
    have hval : L.sourceProjection hG π p = π A.source := L.sourceProjection_off_image hG π hp
    change Tendsto (L.sourceProjection hG π) (𝓝 p) (𝓝 (L.sourceProjection hG π p))
    rw [hval]
    apply tendsto_nhds.mpr
    intro V hV hpV
    have hsub : connectedComponentIn Gᶜ A.source ⊆ π ⁻¹' V := by
      intro x hx
      change π x ∈ V
      rw [hc A.source x hx]
      exact hpV
    obtain ⟨n, hn⟩ := (A.matching.eventually_source_cap_subset (hV.preimage hπ) hsub).exists
    have hpCap : p ∈ ((↑) : ℂ → Sphere) '' jordanInterior (L.contours n (A.matching.address n)) := by
      have ht := A.matching.nested n
        (mem_iInter.mp (A.matching.target ▸ mem_connectedComponentIn A.matching.outside) (n + 1))
      exact (congrArg (fun t : Sphere => t ∈ ((↑) : ℂ → Sphere) ''
        jordanInterior (L.contours n (A.matching.address n))) A.point_eq).mp ht
    have hOpen := OnePoint.isOpen_image_coe.mpr
      (jordanInterior_isOpen (L.contours n (A.matching.address n)))
    filter_upwards [hOpen.mem_nhds hpCap] with z hz
    obtain ⟨x, hx, hproj⟩ := A.matching.projection_in_source_cap hG π n hz
    change L.sourceProjection hG π z ∈ V
    rw [hproj]
    exact hn hx
end AssignedRealModelLimit
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedConformalEnds ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure MatchedConformalEnds (G : Set Sphere) (f : Sphere → Sphere) where
  cores : ℕ → SmoothJordanCore G
  disks : (n : ℕ) → Fin (cores n).count → ℂ ≃ₜ ℂ
  strict : ∀ n, (cores n).carrier ⊆ interior (cores (n+1)).carrier
  cover : (⋃ n, interior (cores n).carrier) = G
  disjoint : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (disks n i)))
  complement : ∀ n, (f '' (cores n).carrier)ᶜ =
    ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (disks n i)
  boundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((cores n).disk i))) =
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior (disks n i))
  side : ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((cores n).disk i))) =
    f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (disks n i))
 theorem exists_matched_conformal_ends
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) {G : Set Sphere} (hG : IsOpen G) (hc : IsConnected G)
    (hinf : OnePoint.infty ∈ G) {f : Sphere → Sphere}
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty) :
    Nonempty (MatchedConformalEnds G f) := by
  obtain ⟨C,J,hs,hc,hd,he,hb,hi⟩ := exists_matched_jordan_exhaustion
    hsard hsch hG hc hinf hf.1 hf.bijOn.injOn hfix
  exact ⟨⟨C,J,hs,hc,hd,he,hb,hi⟩⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem front_source (n : ℕ) (i : Fin (D.cores n).count) :
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior ((D.cores n).disk i)) ⊆ G :=
  (D.cores n).boundary_subset_domain i
 public structure EndAt (p : Sphere) where
  source : Sphere
  outside : source ∈ Gᶜ
  address : (n : ℕ) → Fin (D.cores n).count
  source_eq : connectedComponentIn Gᶜ source =
    ⋂ n, closedTerminalCap ((D.cores n).disk (address n))
  target_eq : connectedComponentIn (f '' G)ᶜ p =
    ⋂ n, closedTerminalCap (D.disks n (address n))
  source_nested : ∀ n, closedTerminalCap ((D.cores (n+1)).disk (address (n+1))) ⊆
    ((↑) : ℂ → Sphere) '' jordanInterior ((D.cores n).disk (address n))
 public def endAt (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (p : Sphere) (hp : p ∈ (f '' G)ᶜ) : D.EndAt p :=
  Classical.choice (show Nonempty (D.EndAt p) from by
    obtain ⟨b,q,hq,hs,ht,hn⟩ := corresponding_source_end_of_target hG hf.1 hf.bijOn.injOn
      D.cores D.disks D.strict D.cover D.disjoint D.complement D.boundary D.side hp
    exact ⟨⟨q,hq,b,hs,ht,hn⟩⟩)
 public def projection (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (p : Sphere) : Sphere := by
  classical
  exact if hp : p ∈ f '' G then invFunOn f G p else (D.endAt hG hf p hp).source
 theorem projection_on_image (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    {x : Sphere} (hx : x ∈ G) : D.projection hG hf (f x) = x := by
  rw [projection,dif_pos (mem_image_of_mem f hx),hf.bijOn.injOn.leftInvOn_invFunOn hx]
 theorem projection_outside (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    {p : Sphere} (hp : p ∉ f '' G) : D.projection hG hf p ∈ Gᶜ := by
  rw [projection,dif_neg hp]
  exact (D.endAt hG hf p hp).outside
namespace EndAt
variable {D} {p : Sphere} (E : D.EndAt p)
 theorem target_nested (hf : IsConformalEquivalence f G (f '' G)) (n : ℕ) :
    closedTerminalCap (D.disks (n+1) (E.address (n+1))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (D.disks n (E.address n)) :=
  (matched_jordan_disk_subset_iff hf.bijOn.injOn _ _ _ _
    (D.front_source _ _) (D.boundary _ _) (D.side _ _)).mp (E.source_nested n)
 theorem source_in_cap {p' : Sphere} (E' : D.EndAt p')
    (hp' : p' ∈ (f '' G)ᶜ) (n : ℕ)
    (hinside : p' ∈ ((↑) : ℂ → Sphere) '' jordanInterior (D.disks n (E.address n))) :
    E'.source ∈ closedTerminalCap ((D.cores n).disk (E.address n)) := by
  have hpCap := mem_iInter.mp (E'.target_eq ▸ mem_connectedComponentIn hp') n
  have he : E'.address n = E.address n := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_closedTerminalCaps (D.disks n) (D.disjoint n) hne)
      hpCap ((image_mono subset_closure) hinside)
  have hqCap := mem_iInter.mp (E'.source_eq ▸ mem_connectedComponentIn E'.outside) n
  rwa [he] at hqCap
 theorem projection_in_cap (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (n : ℕ) {y : Sphere}
    (hy : y ∈ ((↑) : ℂ → Sphere) '' jordanInterior (D.disks n (E.address n))) :
    D.projection hG hf y ∈ closedTerminalCap ((D.cores n).disk (E.address n)) := by
  by_cases hyG : y ∈ f '' G
  · have hh : y ∈ f '' (G ∩ (((↑) : ℂ → Sphere) ''
        jordanInterior ((D.cores n).disk (E.address n)))) := by
      rw [D.side]
      exact ⟨hyG,hy⟩
    obtain ⟨x,hx,rfl⟩ := hh
    rw [D.projection_on_image hG hf hx.1]
    exact (image_mono subset_closure) hx.2
  · rw [projection,dif_neg hyG]
    exact E.source_in_cap (D.endAt hG hf y hyG) hyG n hy
end EndAt
 theorem projection_continuous (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (hTD : IsTotallyDisconnected Gᶜ) :
    Continuous (D.projection hG hf) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ f '' G
  · obtain ⟨x,hx,rfl⟩ := hp
    have hi := continuousAt_conformal_invFunOn hf.1 hG hf.bijOn.injOn hx
    have hval : D.projection hG hf (f x) = invFunOn f G (f x) := by
      rw [projection,dif_pos (mem_image_of_mem f hx)]
    change Tendsto (D.projection hG hf) (𝓝 (f x)) (𝓝 (D.projection hG hf (f x)))
    rw [hval]
    apply hi.tendsto.congr'
    filter_upwards [(hf.1.isOpen_image hG hG Subset.rfl).mem_nhds (mem_image_of_mem f hx)] with y hy
    simp only [projection,dif_pos hy]
  · let E := D.endAt hG hf p hp
    have hval : D.projection hG hf p = E.source := by rw [projection,dif_neg hp]
    change Tendsto (D.projection hG hf) (𝓝 p) (𝓝 (D.projection hG hf p))
    rw [hval]
    apply tendsto_nhds.mpr
    intro V hV hpV
    have hsingle : connectedComponentIn Gᶜ E.source = {E.source} :=
      (hTD _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn).eq_singleton_of_mem
        (mem_connectedComponentIn E.outside)
    obtain ⟨n,hn⟩ := nested_sphere_sets_eventually_subset
      (fun n => (isCompact_closedTerminalCap ((D.cores n).disk (E.address n))).isClosed)
      (antitone_nat_of_succ_le (fun n => (E.source_nested n).trans (image_mono subset_closure)))
      hV (by rw [← E.source_eq,hsingle]; exact singleton_subset_iff.mpr hpV)
    have hpInside : p ∈ ((↑) : ℂ → Sphere) '' jordanInterior (D.disks n (E.address n)) :=
      E.target_nested hf n (mem_iInter.mp (E.target_eq ▸ mem_connectedComponentIn hp) (n+1))
    filter_upwards [(OnePoint.isOpen_image_coe.mpr
      (jordanInterior_isOpen (D.disks n (E.address n)))).mem_nhds hpInside] with y hy
    exact hn (E.projection_in_cap hG hf n hy)
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedComponentCorrespondence ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 public def relationStage (n : ℕ) : Set (Sphere × Sphere) :=
  (fun q => (q,f q)) '' (D.cores n).carrier ∪
    ⋃ i, closedTerminalCap ((D.cores n).disk i) ×ˢ closedTerminalCap (D.disks n i)
 public def componentRelation (q p : Sphere) : Prop := (q,p) ∈ ⋂ n, D.relationStage n
 theorem relationStage_iff (n : ℕ) (q p : Sphere) : (q,p) ∈ D.relationStage n ↔
    (q ∈ (D.cores n).carrier ∧ p = f q) ∨
      ∃ i, q ∈ closedTerminalCap ((D.cores n).disk i) ∧ p ∈ closedTerminalCap (D.disks n i) := by
  constructor
  · rintro (⟨x,hx,hpair⟩ | h)
    · have he : x = q := congrArg Prod.fst hpair
      subst x
      exact Or.inl ⟨hx,(congrArg Prod.snd hpair).symm⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inr ⟨i,hi.1,hi.2⟩
  · rintro (⟨hq,rfl⟩ | ⟨i,hq,hp⟩)
    · exact Or.inl ⟨q,hq,rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i,hq,hp⟩)
 theorem componentRelation_closed (hf : IsConformalEquivalence f G (f '' G)) :
    IsClosed {z : Sphere × Sphere | D.componentRelation z.1 z.2} := by
  change IsClosed (⋂ n, D.relationStage n)
  apply isClosed_iInter
  intro n
  apply IsClosed.union
  · apply IsCompact.isClosed
    apply (D.cores n).isCompact.image_of_continuousOn
    exact continuousOn_id.prodMk (fun q hq => (hf.1 q ((D.cores n).subset hq)).1.continuousWithinAt.mono
      (D.cores n).subset)
  · apply isClosed_iUnion_of_finite
    intro i
    exact (isCompact_closedTerminalCap _).isClosed.prod (isCompact_closedTerminalCap _).isClosed
 theorem componentRelation_graph (_hf : IsConformalEquivalence f G (f '' G))
    {q : Sphere} (hq : q ∈ G) : D.componentRelation q (f q) := by
  apply mem_iInter.mpr
  intro n
  apply (D.relationStage_iff n q (f q)).mpr
  by_cases hn : q ∈ (D.cores n).carrier
  · exact Or.inl ⟨hn,rfl⟩
  · have hqU : q ∈ ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior ((D.cores n).disk i) := by
      exact not_not.mp hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hqU
    have hfi : f q ∈ f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((D.cores n).disk i))) :=
      ⟨q,⟨hq,hi⟩,rfl⟩
    rw [D.side] at hfi
    exact Or.inr ⟨i,(image_mono subset_closure) hi,(image_mono subset_closure) hfi.2⟩
 theorem componentRelation_on_domain {q p : Sphere} (hq : q ∈ G)
    (h : D.componentRelation q p) : p = f q := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp (D.cover.symm ▸ hq)
  rcases (D.relationStage_iff n q p).mp (mem_iInter.mp h n) with hqp | ⟨i,hqi,_⟩
  · exact hqp.2
  · rw [SmoothJordanCore.carrier,interior_closedJordanCore] at hn
    exact (hn (mem_iUnion.mpr ⟨i,hqi⟩)).elim
 theorem componentRelation_source_fiber (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q : Sphere} (hq : q ∈ Gᶜ) :
    ∃ p ∈ (f '' G)ᶜ, {p' | D.componentRelation q p'} = connectedComponentIn (f '' G)ᶜ p := by
  obtain ⟨b,p,hp,hs,ht,_⟩ := corresponding_target_end_of_source hG hf.1 hf.bijOn.injOn
    D.cores D.disks D.strict D.cover D.disjoint D.complement D.boundary D.side hq
  refine ⟨p,hp,?_⟩
  ext p'
  constructor
  · intro h
    rw [ht]
    apply mem_iInter.mpr
    intro n
    rcases (D.relationStage_iff n q p').mp (mem_iInter.mp h n) with hg | ⟨i,hqi,hpi⟩
    · exact (hq ((D.cores n).subset hg.1)).elim
    · have hqb : q ∈ closedTerminalCap ((D.cores n).disk (b n)) :=
        mem_iInter.mp (hs ▸ mem_connectedComponentIn hq) n
      have hi : i = b n := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_closedTerminalCaps _ (D.cores n).disjoint hne) hqi hqb
      simpa only [hi] using hpi
  · intro h
    apply mem_iInter.mpr
    intro n
    apply (D.relationStage_iff n q p').mpr
    exact Or.inr ⟨b n,mem_iInter.mp (hs ▸ mem_connectedComponentIn hq) n,
      mem_iInter.mp (ht ▸ h) n⟩
 theorem componentRelation_target_fiber (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {p : Sphere} (hp : p ∈ (f '' G)ᶜ) :
    ∃ q ∈ Gᶜ, {q' | D.componentRelation q' p} = connectedComponentIn Gᶜ q := by
  let E := D.endAt hG hf p hp
  refine ⟨E.source,E.outside,?_⟩
  ext q'
  constructor
  · intro h
    rw [E.source_eq]
    apply mem_iInter.mpr
    intro n
    rcases (D.relationStage_iff n q' p).mp (mem_iInter.mp h n) with hg | ⟨i,hqi,hpi⟩
    · exact (hp ⟨q',(D.cores n).subset hg.1,hg.2.symm⟩).elim
    · have hpb : p ∈ closedTerminalCap (D.disks n (E.address n)) :=
        mem_iInter.mp (E.target_eq ▸ mem_connectedComponentIn hp) n
      have hi : i = E.address n := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_closedTerminalCaps _ (D.disjoint n) hne) hpi hpb
      simpa only [hi] using hqi
  · intro h
    apply mem_iInter.mpr
    intro n
    apply (D.relationStage_iff n q' p).mpr
    exact Or.inr ⟨E.address n,mem_iInter.mp (E.source_eq ▸ h) n,
      mem_iInter.mp (E.target_eq ▸ mem_connectedComponentIn hp) n⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentRelationSelection ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 public def targetFiber (q : Sphere) : Set Sphere := {p | D.componentRelation q p}
 theorem targetFiber_nonempty (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (q : Sphere) : (D.targetFiber q).Nonempty := by
  by_cases hq : q ∈ G
  · exact ⟨f q,D.componentRelation_graph hf hq⟩
  · obtain ⟨p,hp,he⟩ := D.componentRelation_source_fiber hG hf hq
    refine ⟨p,?_⟩
    change p ∈ {p' | D.componentRelation q p'}
    rw [he]
    exact mem_connectedComponentIn hp
 public def selectedTarget (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (q : Sphere) : Sphere := (D.targetFiber_nonempty hG hf q).some
 theorem selectedTarget_mem (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (q : Sphere) : D.componentRelation q (D.selectedTarget hG hf q) :=
  (D.targetFiber_nonempty hG hf q).some_mem
 theorem selectedTarget_on_domain (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    {q : Sphere} (hq : q ∈ G) : D.selectedTarget hG hf q = f q :=
  D.componentRelation_on_domain hq (D.selectedTarget_mem hG hf q)
 theorem componentRelation_source_saturated (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q q' p : Sphere}
    (hq : q ∈ Gᶜ) (hqq : q' ∈ connectedComponentIn Gᶜ q)
    (hr : D.componentRelation q p) : D.componentRelation q' p := by
  obtain ⟨t,ht,he⟩ := D.componentRelation_source_fiber hG hf hq
  have hp : p ∈ (f '' G)ᶜ := by
    apply connectedComponentIn_subset (f '' G)ᶜ t
    rw [← he]
    exact hr
  obtain ⟨s,hs,hse⟩ := D.componentRelation_target_fiber hG hf hp
  have hqs : q ∈ connectedComponentIn Gᶜ s := by
    rw [← hse]
    exact hr
  have hcc : connectedComponentIn Gᶜ q = connectedComponentIn Gᶜ s :=
    (connectedComponentIn_eq hqs).symm
  change q' ∈ {q' | D.componentRelation q' p}
  rw [hse,← hcc]
  exact hqq
 theorem targetFiber_eq_on_component (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q q' : Sphere}
    (hq : q ∈ Gᶜ) (hqq : q' ∈ connectedComponentIn Gᶜ q) :
    D.targetFiber q = D.targetFiber q' := by
  have hq' : q' ∈ Gᶜ := connectedComponentIn_subset _ _ hqq
  have hback : q ∈ connectedComponentIn Gᶜ q' := by
    rw [← connectedComponentIn_eq hqq]
    exact mem_connectedComponentIn hq
  ext p
  exact ⟨D.componentRelation_source_saturated hG hf hq hqq,
    D.componentRelation_source_saturated hG hf hq' hback⟩
 theorem selectedTarget_eq_on_component (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q q' : Sphere}
    (hq : q ∈ Gᶜ) (hqq : q' ∈ connectedComponentIn Gᶜ q) :
    D.selectedTarget hG hf q = D.selectedTarget hG hf q' := by
  unfold selectedTarget
  simp only [D.targetFiber_eq_on_component hG hf hq hqq]
 theorem selectedTarget_continuousAt (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q p : Sphere}
    (hsingle : D.targetFiber q = {p}) : ContinuousAt (D.selectedTarget hG hf) q := by
  apply closed_relation_selection_continuousAt (D.componentRelation_closed hf)
    _ (D.selectedTarget_mem hG hf)
  intro y hy
  have hy' : y = p := mem_singleton_iff.mp (hsingle ▸ hy)
  have hsel : D.selectedTarget hG hf q = p :=
    mem_singleton_iff.mp (hsingle ▸ D.selectedTarget_mem hG hf q)
  exact hy'.trans hsel.symm
 theorem selectedScalar_neighborhood (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {φ : Sphere → ℝ} (hφ : Continuous φ)
    {K : Set Sphere} {a b : ℝ}
    (hK : ∀ q ∈ K, ∀ p, D.componentRelation q p → φ p ∈ Ioo a b) :
    ∃ V : Set Sphere, IsOpen V ∧ K ⊆ V ∧
      ∀ q ∈ V, φ (D.selectedTarget hG hf q) ∈ Ioo a b := by
  obtain ⟨V,hV,hKV,hmap⟩ := closed_relation_neighborhood (D.componentRelation_closed hf)
    (isOpen_Ioo.preimage hφ) hK
  exact ⟨V,hV,hKV,fun q hq => hmap q hq _ (D.selectedTarget_mem hG hf q)⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CountableMatchedComponents ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem IsComplementaryComponent.eq_component_of_mem {G K : Set Sphere}
    (hK : IsComplementaryComponent G K) {q : Sphere} (hq : q ∈ K) :
    K = connectedComponentIn Gᶜ q := by
  obtain ⟨p,_,rfl⟩ := hK
  exact connectedComponentIn_eq hq
 theorem circle_component_euclidean {G K : Set Sphere}
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hK : IsComplementaryComponent G K) :
    ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ K = ((↑) : ℂ → Sphere) '' Metric.closedBall c r := by
  obtain ⟨p,hp,rfl⟩ := hK
  rcases hG.2.2 p hp with ⟨q,he⟩ | hround
  · cases q using OnePoint.rec with
    | infty =>
      have hi : OnePoint.infty ∈ connectedComponentIn Gᶜ p := he.symm ▸ mem_singleton _
      exact ((connectedComponentIn_subset _ _ hi) hinf).elim
    | coe z =>
      refine ⟨z,0,le_rfl,?_⟩
      simpa only [Metric.closedBall_zero,image_singleton] using he
  · obtain ⟨c,r,hr,he⟩ := isRoundClosedDisk_eq_euclidean hround
      (fun h => (connectedComponentIn_subset _ _ h) hinf)
    exact ⟨c,r,hr.le,he⟩
 theorem circle_component_singleton_or_interior {G K : Set Sphere}
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hK : IsComplementaryComponent G K) :
    (∃ q, K = {q}) ∨ (interior K).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := hK
  rcases hG.2.2 p hp with hpoint | hround
  · exact Or.inl hpoint
  · have hn : OnePoint.infty ∉ connectedComponentIn Gᶜ p :=
      fun h => (connectedComponentIn_subset _ _ h) hinf
    obtain ⟨c,r,hr,he⟩ := isRoundClosedDisk_eq_euclidean hround hn
    right
    rw [he]
    refine ⟨(c : Sphere),mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset ((OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).mem_nhds
      (mem_image_of_mem _ (Metric.mem_ball_self hr))) (image_mono Metric.ball_subset_closedBall)
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 public def IsMatchedComponentPair (P : Set Sphere × Set Sphere) : Prop :=
  IsComplementaryComponent G P.1 ∧ IsComplementaryComponent (f '' G) P.2 ∧
    ∀ q ∈ P.1, D.targetFiber q = P.2
 theorem IsMatchedComponentPair.fst_injective {P Q : Set Sphere × Set Sphere}
    (hP : D.IsMatchedComponentPair P) (hQ : D.IsMatchedComponentPair Q) (hPQ : P.1 = Q.1) : P = Q := by
  obtain ⟨q,hq⟩ := hP.1.nonempty
  have hq' : q ∈ Q.1 := hPQ ▸ hq
  exact Prod.ext hPQ ((hP.2.2 q hq).symm.trans (hQ.2.2 q hq'))
 theorem equal_target_fibers_equal_source_components (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q q' : Sphere}
    (hq : q ∈ Gᶜ) (_hq' : q' ∈ Gᶜ) (he : D.targetFiber q = D.targetFiber q') :
    connectedComponentIn Gᶜ q = connectedComponentIn Gᶜ q' := by
  obtain ⟨p,hr⟩ := D.targetFiber_nonempty hG hf q
  obtain ⟨t,ht,hfiber⟩ := D.componentRelation_source_fiber hG hf hq
  have hp : p ∈ (f '' G)ᶜ := by
    apply connectedComponentIn_subset (f '' G)ᶜ t
    rw [← hfiber]
    exact hr
  obtain ⟨s,_,hs⟩ := D.componentRelation_target_fiber hG hf hp
  have hqs : q ∈ connectedComponentIn Gᶜ s := by rw [← hs]; exact hr
  have hq's : q' ∈ connectedComponentIn Gᶜ s := by
    rw [← hs]
    change p ∈ D.targetFiber q'
    rw [← he]
    exact hr
  exact (connectedComponentIn_eq hqs).symm.trans (connectedComponentIn_eq hq's)
 theorem IsMatchedComponentPair.snd_injective (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {P Q : Set Sphere × Set Sphere}
    (hP : D.IsMatchedComponentPair P) (hQ : D.IsMatchedComponentPair Q) (hPQ : P.2 = Q.2) : P = Q := by
  obtain ⟨q,hq⟩ := hP.1.nonempty
  obtain ⟨q',hq'⟩ := hQ.1.nonempty
  have hqG : q ∈ Gᶜ := by
    rw [hP.1.eq_component_of_mem hq] at hq
    exact connectedComponentIn_subset _ _ hq
  have hq'G : q' ∈ Gᶜ := by
    rw [hQ.1.eq_component_of_mem hq'] at hq'
    exact connectedComponentIn_subset _ _ hq'
  have he : D.targetFiber q = D.targetFiber q' :=
    (hP.2.2 q hq).trans (hPQ.trans (hQ.2.2 q' hq').symm)
  apply Prod.ext _ hPQ
  rw [hP.1.eq_component_of_mem hq,hQ.1.eq_component_of_mem hq']
  exact D.equal_target_fibers_equal_source_components hG hf hqG hq'G he
 theorem exists_matched_pair_of_source (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q : Sphere} (hq : q ∈ Gᶜ) :
    ∃ P : Set Sphere × Set Sphere, D.IsMatchedComponentPair P ∧
      P.1 = connectedComponentIn Gᶜ q := by
  obtain ⟨p,hp,he⟩ := D.componentRelation_source_fiber hG hf hq
  refine ⟨(connectedComponentIn Gᶜ q,connectedComponentIn (f '' G)ᶜ p),
    ⟨⟨q,hq,rfl⟩,⟨p,hp,rfl⟩,?_⟩,rfl⟩
  intro q' hq'
  exact (D.targetFiber_eq_on_component hG hf hq hq').symm.trans he
 theorem exists_matched_pair_of_target (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {p : Sphere} (hp : p ∈ (f '' G)ᶜ) :
    ∃ P : Set Sphere × Set Sphere, D.IsMatchedComponentPair P ∧
      P.2 = connectedComponentIn (f '' G)ᶜ p := by
  obtain ⟨q,hq,he⟩ := D.componentRelation_target_fiber hG hf hp
  have hr : D.componentRelation q p := by
    change q ∈ {q' | D.componentRelation q' p}
    rw [he]
    exact mem_connectedComponentIn hq
  obtain ⟨P,hP,hPq⟩ := D.exists_matched_pair_of_source hG hf hq
  have hqP : q ∈ P.1 := hPq.symm ▸ mem_connectedComponentIn hq
  have hpP : p ∈ P.2 := by
    rw [← hP.2.2 q hqP]
    exact hr
  exact ⟨P,hP,hP.2.1.eq_component_of_mem hpP⟩
 theorem matched_pair_indexed_or_common_point
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {P : Set Sphere × Set Sphere} (hP : D.IsMatchedComponentPair P) :
    ((interior P.1).Nonempty ∨ (interior P.2).Nonempty) ∨
      ((∃ q, P.1 = {q}) ∧ (∃ p, P.2 = {p})) := by
  rcases circle_component_singleton_or_interior hG hinf hP.1 with hq | hi
  · rcases circle_component_singleton_or_interior hG' hinf' hP.2.1 with hp | hi
    · exact Or.inr ⟨hq,hp⟩
    · exact Or.inl (Or.inr hi)
  · exact Or.inl (Or.inl hi)
 theorem countable_matched_nonpoint_components (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) :
    {P : Set Sphere × Set Sphere | D.IsMatchedComponentPair P ∧
      ((interior P.1).Nonempty ∨ (interior P.2).Nonempty)}.Countable := by
  let A := {P : Set Sphere × Set Sphere | D.IsMatchedComponentPair P ∧ (interior P.1).Nonempty}
  let B := {P : Set Sphere × Set Sphere | D.IsMatchedComponentPair P ∧ (interior P.2).Nonempty}
  have hA : A.Countable :=
    (show MapsTo Prod.fst A {K | IsComplementaryComponent G K ∧ (interior K).Nonempty} from
      fun _ h => ⟨h.1.1,h.2⟩).countable_of_injOn
      (fun _ hP _ hQ he => IsMatchedComponentPair.fst_injective D hP.1 hQ.1 he)
      (countable_complementaryComponents_with_interior G)
  have hB : B.Countable :=
    (show MapsTo Prod.snd B {K | IsComplementaryComponent (f '' G) K ∧ (interior K).Nonempty} from
      fun _ h => ⟨h.1.2.1,h.2⟩).countable_of_injOn
      (fun _ hP _ hQ he => IsMatchedComponentPair.snd_injective D hG hf hP.1 hQ.1 he)
      (countable_complementaryComponents_with_interior (f '' G))
  apply (hA.union hB).mono
  intro P hP
  exact hP.2.elim (fun h => Or.inl ⟨hP.1,h⟩) (fun h => Or.inr ⟨hP.1,h⟩)
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedRoundDisks ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 public def IndexedMatchedPair := {P : Set Sphere × Set Sphere // D.IsMatchedComponentPair P ∧
    ((interior P.1).Nonempty ∨ (interior P.2).Nonempty)}
 theorem indexedMatchedPair_countable (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) : Countable D.IndexedMatchedPair :=
  (D.countable_matched_nonpoint_components hG hf).to_subtype
 public structure MatchedRoundDisks where
  sourceCenter : D.IndexedMatchedPair → ℂ
  targetCenter : D.IndexedMatchedPair → ℂ
  sourceRadius : D.IndexedMatchedPair → ℝ
  targetRadius : D.IndexedMatchedPair → ℝ
  source_nonneg : ∀ j, 0 ≤ sourceRadius j
  target_nonneg : ∀ j, 0 ≤ targetRadius j
  source_eq : ∀ j, j.val.1 = ((↑) : ℂ → Sphere) '' closedBall (sourceCenter j) (sourceRadius j)
  target_eq : ∀ j, j.val.2 = ((↑) : ℂ → Sphere) '' closedBall (targetCenter j) (targetRadius j)
  source_disjoint : Pairwise (Disjoint on fun j => closedBall (sourceCenter j) (sourceRadius j))
  target_disjoint : Pairwise (Disjoint on fun j => closedBall (targetCenter j) (targetRadius j))
  source_summable : Summable (fun j => sourceRadius j^2)
  target_summable : Summable (fun j => targetRadius j^2)
 theorem exists_matched_round_disks (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hG' : IsCircleDomain (f '' G))
    (hinf' : OnePoint.infty ∈ f '' G) : Nonempty D.MatchedRoundDisks := by
  let : Countable D.IndexedMatchedPair := D.indexedMatchedPair_countable hG.1 hf
  choose c r hr he using (fun j : D.IndexedMatchedPair =>
    circle_component_euclidean hG hinf j.property.1.1)
  choose c' s hs he' using (fun j : D.IndexedMatchedPair =>
    circle_component_euclidean hG' hinf' j.property.1.2.1)
  have hd : Pairwise (Disjoint on fun j => closedBall (c j) (r j)) := by
    intro i j hij
    have hne : i.val.1 ≠ j.val.1 := fun h => hij (Subtype.ext
      (IsMatchedComponentPair.fst_injective D i.property.1 j.property.1 h))
    have hdis := i.property.1.1.disjoint_of_ne j.property.1.1 hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    apply Set.disjoint_left.mp hdis
    · rw [he i]
      exact mem_image_of_mem _ hz
    · rw [he j]
      exact mem_image_of_mem _ hz'
  have hd' : Pairwise (Disjoint on fun j => closedBall (c' j) (s j)) := by
    intro i j hij
    have hne : i.val.2 ≠ j.val.2 := fun h => hij (Subtype.ext
      (IsMatchedComponentPair.snd_injective D hG.1 hf i.property.1 j.property.1 h))
    have hdis := i.property.1.2.1.disjoint_of_ne j.property.1.2.1 hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    apply Set.disjoint_left.mp hdis
    · rw [he' i]
      exact mem_image_of_mem _ hz
    · rw [he' j]
      exact mem_image_of_mem _ hz'
  obtain ⟨R,hR,hRb⟩ := ((OnePoint.isOpen_iff_of_mem hinf).mp hG.1).2.isBounded.exists_pos_norm_lt
  obtain ⟨R',hR',hRb'⟩ := ((OnePoint.isOpen_iff_of_mem hinf').mp hG'.1).2.isBounded.exists_pos_norm_lt
  have hcontain (j : D.IndexedMatchedPair) : ball (c j) (r j) ⊆ ball 0 R := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    apply hRb
    have hmem : (z : Sphere) ∈ j.val.1 := by rw [he j]; exact mem_image_of_mem _ (ball_subset_closedBall hz)
    rw [j.property.1.1.eq_component_of_mem hmem] at hmem
    change (z : Sphere) ∈ Gᶜ
    exact connectedComponentIn_subset _ _ hmem
  have hcontain' (j : D.IndexedMatchedPair) : ball (c' j) (s j) ⊆ ball 0 R' := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    apply hRb'
    have hmem : (z : Sphere) ∈ j.val.2 := by rw [he' j]; exact mem_image_of_mem _ (ball_subset_closedBall hz)
    rw [j.property.1.2.1.eq_component_of_mem hmem] at hmem
    change (z : Sphere) ∈ (f '' G)ᶜ
    exact connectedComponentIn_subset _ _ hmem
  exact ⟨⟨c,c',r,s,hr,hs,he,he',hd,hd',
    summable_radii_sq c r R hr (fun i j h => (hd h).mono ball_subset_closedBall ball_subset_closedBall) hcontain,
    summable_radii_sq c' s R' hs (fun i j h => (hd' h).mono ball_subset_closedBall ball_subset_closedBall) hcontain'⟩⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CountableTraceEnumeration ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
 public def traceEnumeration {ι E : Type*} [Encodable ι] (v : ι → E) (fallback : E) : ℕ → E :=
  Function.extend Encodable.encode v (fun _ => fallback)
 theorem traceEnumeration_encode {ι E : Type*} [Encodable ι] (v : ι → E) (e : E) (i : ι) :
    traceEnumeration v e (Encodable.encode i) = v i :=
  Encodable.encode_injective.extend_apply v (fun _ => e) i
 theorem traceEnumeration_missing {ι E : Type*} [Encodable ι] (v : ι → E) (e : E)
    {n : ℕ} (hn : n ∉ Set.range (Encodable.encode : ι → ℕ)) : traceEnumeration v e n = e :=
  Function.extend_apply' v (fun _ => e) n hn
 theorem traceEnumeration_map {ι E F : Type*} [Encodable ι] (v : ι → E) (e : E) (g : E → F) :
    (fun n => g (traceEnumeration v e n)) = traceEnumeration (g ∘ v) (g e) := by
  funext n
  by_cases hn : n ∈ Set.range (Encodable.encode : ι → ℕ)
  · obtain ⟨i,rfl⟩ := hn
    simp only [traceEnumeration_encode,comp_apply]
  · rw [traceEnumeration_missing v e hn,traceEnumeration_missing _ _ hn]
 theorem traceEnumeration_nonneg {ι : Type*} [Encodable ι] {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) : ∀ n, 0 ≤ traceEnumeration v 0 n := by
  intro n
  by_cases hn : n ∈ Set.range (Encodable.encode : ι → ℕ)
  · obtain ⟨i,rfl⟩ := hn
    rw [traceEnumeration_encode]
    exact hv i
  · rw [traceEnumeration_missing v 0 hn]
 theorem traceEnumeration_summable_sq {ι : Type*} [Encodable ι] {v : ι → ℝ}
    (hv : Summable (fun i => v i^2)) : Summable (fun n => traceEnumeration v 0 n^2) := by
  rw [traceEnumeration_map v 0 (fun t : ℝ => t^2)]
  simp only [Function.comp_def,zero_pow (by norm_num : (2:ℕ) ≠ 0),traceEnumeration]
  exact (summable_extend_zero Encodable.encode_injective).mpr hv
 theorem traceEnumeration_ball_disjoint {ι : Type*} [Encodable ι]
    {c : ι → ℂ} {r : ι → ℝ}
    (hd : Pairwise (Disjoint on fun i => ball (c i) (r i))) (fallback : ℂ) :
    Pairwise (Disjoint on fun n => ball (traceEnumeration c fallback n) (traceEnumeration r 0 n)) := by
  intro m n hmn
  change Disjoint (ball (traceEnumeration c fallback m) (traceEnumeration r 0 m))
    (ball (traceEnumeration c fallback n) (traceEnumeration r 0 n))
  by_cases hm : m ∈ Set.range (Encodable.encode : ι → ℕ)
  · obtain ⟨i,rfl⟩ := hm
    rw [traceEnumeration_encode,traceEnumeration_encode]
    by_cases hn : n ∈ Set.range (Encodable.encode : ι → ℕ)
    · obtain ⟨j,rfl⟩ := hn
      rw [traceEnumeration_encode,traceEnumeration_encode]
      exact hd (fun hij => hmn (congrArg Encodable.encode hij))
    · rw [traceEnumeration_missing r 0 hn,ball_zero]
      exact disjoint_empty _
  · rw [traceEnumeration_missing r 0 hm,ball_zero]
    exact empty_disjoint _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBalloonPacking ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def reservedBalloon (B : ℕ → Set ℂ) (j : ℕ) : Set ℂ :=
  B j \ ⋃ k : ℕ, B (k+j+1)
 theorem reservedBalloon_measurable {B : ℕ → Set ℂ}
    (hB : ∀ j, MeasurableSet (B j)) (j : ℕ) : MeasurableSet (reservedBalloon B j) :=
  (hB j).diff (MeasurableSet.iUnion (fun _ => hB _))
 theorem reservedBalloon_pairwise (B : ℕ → Set ℂ) :
    Pairwise (Disjoint on reservedBalloon B) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hxi.2 (mem_iUnion.mpr ⟨j-i-1,by convert hxj.1 using 1; congr 1; omega⟩)
  · exact hxj.2 (mem_iUnion.mpr ⟨i-j-1,by convert hxi.1 using 1; congr 1; omega⟩)
 theorem reservedBalloon_area_lower {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hs : Summable (fun j => d j^2)) (j : ℕ)
    (htail : (∑' k : ℕ, d (k+j+1)^2) ≤ d j^2/2) :
    Real.pi*d j^2/2 ≤ volume.real (reservedBalloon (fun i => ball (c i) (d i)) j) := by
  let U := ⋃ k : ℕ, ball (c (k+j+1)) (d (k+j+1))
  have hsj : Summable (fun k : ℕ => d (k+j+1)^2) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (j+1)).mpr hs
  have hreal : Summable (fun k : ℕ => volume.real (ball (c (k+j+1)) (d (k+j+1)))) :=
    (hsj.mul_left Real.pi).congr (fun k => (real_volume_ball _ (hd _)).symm)
  have hsum : (∑' k : ℕ, volume (ball (c (k+j+1)) (d (k+j+1)))) ≠ ∞ := by
    have hh := hreal.tsum_ofReal_ne_top
    simpa only [measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne] using hh
  have hUf : volume U ≠ ∞ := ne_of_lt ((measure_iUnion_le _).trans_lt (lt_top_iff_ne_top.mpr hsum))
  have hU : volume.real U ≤ Real.pi*(∑' k : ℕ, d (k+j+1)^2) := by
    have hh := ENNReal.toReal_mono hsum (measure_iUnion_le
      (fun k : ℕ => ball (c (k+j+1)) (d (k+j+1))))
    rw [ENNReal.tsum_toReal_eq (fun _ => measure_ball_lt_top.ne)] at hh
    simpa only [← measureReal_def,real_volume_ball _ (hd _),hsj.tsum_mul_left] using hh
  have hdiff := le_measureReal_sdiff (μ := (volume : Measure ℂ))
    (s₁ := ball (c j) (d j)) (s₂ := U) hUf
  rw [show volume.real (ball (c j) (d j)) = Real.pi*d j^2 from real_volume_ball _ (hd j)] at hdiff
  change Real.pi*d j^2/2 ≤ volume.real (ball (c j) (d j) \ U)
  nlinarith [mul_le_mul_of_nonneg_left htail Real.pi_pos.le]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MonotoneL2Limit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_monotone_L2_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n))
    (hf2 : ∀ n, MemLp (f n) 2 μ) (hf0 : ∀ n x, 0 ≤ f n x)
    (hmono : ∀ x, Monotone (fun n => f n x)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n, (∫ x, f n x^2 ∂μ) ≤ B) :
    ∃ P : X → ℝ, Measurable P ∧ (∀ x, 0 ≤ P x) ∧ MemLp P 2 μ ∧
      (∫ x, P x^2 ∂μ) ≤ B ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (P x)) ∧ ∀ n, f n x ≤ P x) := by
  let Q := fun x => ⨆ n, ENNReal.ofReal (f n x)
  have hQ : Measurable Q := Measurable.iSup (fun n => (hf n).ennreal_ofReal)
  have ht (x : X) : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 (Q x)) :=
    tendsto_atTop_iSup (fun i j hij => ENNReal.ofReal_le_ofReal (hmono x hij))
  have hi : (∫⁻ x, Q x^2 ∂μ) ≤ ENNReal.ofReal B := by
    have hconv := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (fun n => ((hf n).ennreal_ofReal.pow_const 2).aemeasurable)
      (Eventually.of_forall (fun x i j hij => pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hmono x hij)) 2))
      (Eventually.of_forall (fun x => ENNReal.Tendsto.pow (ht x)))
    apply le_of_tendsto hconv
    apply Eventually.of_forall
    intro n
    have he : (∫⁻ x, ENNReal.ofReal (f n x)^2 ∂μ) = ENNReal.ofReal (∫ x, f n x^2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hf2 n).integrable_sq
        (Eventually.of_forall (fun x => sq_nonneg (f n x)))]
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_pow (hf0 n x) 2).symm
    rw [he]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hfinite : ∀ᵐ x ∂μ, Q x ≠ ∞ := by
    filter_upwards [ae_lt_top (hQ.pow_const 2) (ne_of_lt (hi.trans_lt ENNReal.ofReal_lt_top))] with x hx
    intro he
    simp only [he,ENNReal.top_pow (by norm_num : (2:ℕ) ≠ 0),lt_self_iff_false] at hx
  let P := fun x => (Q x).toReal
  have hP : Measurable P := hQ.ennreal_toReal
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (P x)) ∧ ∀ n, f n x ≤ P x := by
    filter_upwards [hfinite] with x hx
    constructor
    · have h := (ENNReal.continuousAt_toReal hx).tendsto.comp (ht x)
      simpa only [Function.comp_def,ENNReal.toReal_ofReal (hf0 _ _)] using h
    · intro n
      have hle : ENNReal.ofReal (f n x) ≤ Q x := le_iSup (fun n => ENNReal.ofReal (f n x)) n
      simpa only [ENNReal.toReal_ofReal (hf0 _ _)] using ENNReal.toReal_mono hx hle
  have hPint : (∫⁻ x, ENNReal.ofReal (P x^2) ∂μ) ≤ ENNReal.ofReal B := by
    apply le_trans _ hi
    apply lintegral_mono
    intro x
    change ENNReal.ofReal ((Q x).toReal^2) ≤ Q x^2
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
  have hPi : Integrable (fun x => P x^2) μ :=
    ⟨(hP.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg (P x)))).mpr
        (hPint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨P,hP,(fun _ => ENNReal.toReal_nonneg),
    (memLp_two_iff_integrable_sq hP.aestronglyMeasurable).mpr hPi,?_,hlim⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hPi (Eventually.of_forall (fun x => sq_nonneg (P x)))] at hPint
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hPint
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarMaximalInput ===
section
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def PlanarMaximalL2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ g : ℂ → ℝ, MemLp g 2 volume →
    ∃ m : ℂ → ℝ, Measurable m ∧ (∀ z, 0 ≤ m z) ∧ MemLp m 2 volume ∧
      (∫ z, m z^2) ≤ A^2*(∫ z, g z^2) ∧
      ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
        (∫ y in ball x r, ‖g y‖) ≤ volume.real (ball x r)*m x
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BallMaximalPayment ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem ball_subset_double_ball {c x : ℂ} {d : ℝ} (hx : x ∈ ball c d) :
    ball c d ⊆ ball x (2*d) := by
  intro y hy
  rw [mem_ball] at hx hy ⊢
  calc
    dist y x ≤ dist y c+dist c x := dist_triangle _ _ _
    _ < d+d := add_lt_add hy (by simpa only [dist_comm] using hx)
    _ = 2*d := by ring
 theorem maximal_ball_payment {g m : ℂ → ℝ}
    (hg : MemLp g 2 volume) (hm : MemLp m 2 volume) (_hm0 : ∀ z, 0 ≤ m z)
    (hmax : ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
      (∫ y in ball x r, ‖g y‖) ≤ volume.real (ball x r)*m x)
    {c : ℂ} {d k : ℝ} (hd : 0 < d) (_hk : 0 < k) {E : Set ℂ}
    (hE : MeasurableSet E) (hEB : E ⊆ ball c d)
    (hsize : k*d^2 ≤ volume.real E) :
    k*(∫ y in ball c d, ‖g y‖) ≤ 4*Real.pi*(∫ x in E, m x) := by
  have hEf : volume E ≠ ∞ := measure_ne_top_of_subset hEB measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEf
  have hmE : IntegrableOn m E := (hm.restrict E).integrable (by norm_num)
  have hpoint : ∀ᵐ x ∂volume.restrict E,
      (∫ y in ball c d, ‖g y‖) ≤ (4*Real.pi*d^2)*m x := by
    filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae (hmax (2*d) (by positivity))] with x hx hxmax
    have hbig : IntegrableOn (fun y => ‖g y‖) (ball x (2*d)) :=
      ((hg.norm.locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall x (2*d))).mono_set ball_subset_closedBall
    calc
      _ ≤ ∫ y in ball x (2*d), ‖g y‖ :=
        setIntegral_mono_set hbig (Eventually.of_forall (fun _ => norm_nonneg _))
          (Filter.Eventually.of_forall (ball_subset_double_ball (hEB hx)))
      _ ≤ volume.real (ball x (2*d))*m x := hxmax
      _ = _ := by rw [show volume.real (ball x (2*d)) = Real.pi*(2*d)^2 from
          real_volume_ball x (by positivity)]; ring
  have hi := integral_mono_ae (integrable_const (∫ y in ball c d, ‖g y‖))
    (hmE.const_mul (4*Real.pi*d^2)) hpoint
  rw [integral_const,integral_const_mul,smul_eq_mul,Measure.real,Measure.restrict_apply_univ] at hi
  have hI : 0 ≤ ∫ y in ball c d, ‖g y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hl := (mul_le_mul_of_nonneg_right hsize hI).trans hi
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp
  nlinarith only [hl]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DisjointBallPayments ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem integral_sq_le_measure_mul_energy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {m : X → ℝ}
    (hm : MemLp m 2 μ) (hm0 : ∀ x, 0 ≤ m x) :
    (∫ x, m x ∂μ)^2 ≤ μ.real univ*(∫ x, m x^2 ∂μ) := by
  have hb := integral_le_sqrt_measure_mul_L2 hm (Eventually.of_forall hm0)
  have hh := mul_self_le_mul_self (integral_nonneg hm0) hb
  simpa only [← pow_two,mul_pow,Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (m x)))] using hh
 theorem sum_disjoint_ball_payments_sq_le {ι : Type*} [DecidableEq ι]
    (F : Finset ι) {E : ι → Set ℂ} {c : ι → ℂ} {d a : ι → ℝ}
    (hd : ∀ j ∈ F, 0 < d j) (hE : ∀ j ∈ F, MeasurableSet (E j))
    (hdisj : Set.Pairwise (↑F) (Disjoint on E))
    (hsub : ∀ j ∈ F, E j ⊆ ball (c j) (d j))
    {m : ℂ → ℝ} (hm : MemLp m 2 volume) (hm0 : ∀ z, 0 ≤ m z) :
    (∑ j ∈ F, a j/d j*(∫ x in E j, m x))^2 ≤
      Real.pi*(∑ j ∈ F, a j^2)*(∫ x, m x^2) := by
  have hpiece (j : ι) (hj : j ∈ F) :
      (a j/d j*(∫ x in E j, m x))^2 ≤ (Real.pi*a j^2)*(∫ x in E j, m x^2) := by
    have hEf : volume (E j) ≠ ∞ := measure_ne_top_of_subset (hsub j hj) measure_ball_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (E j)) := isFiniteMeasure_restrict.mpr hEf
    have hh := integral_sq_le_measure_mul_energy (hm.restrict (E j)) hm0
    rw [Measure.real,Measure.restrict_apply_univ] at hh
    have harea : volume.real (E j) ≤ Real.pi*d j^2 := by
      exact (measureReal_mono (hsub j hj) measure_ball_lt_top.ne).trans_eq (real_volume_ball _ (hd j hj).le)
    have hh' : (∫ x in E j, m x)^2 ≤ Real.pi*d j^2*(∫ x in E j, m x^2) :=
      hh.trans (mul_le_mul_of_nonneg_right harea (integral_nonneg (fun _ => sq_nonneg _)))
    calc
      _ = (a j)^2/(d j)^2*(∫ x in E j, m x)^2 := by ring
      _ ≤ (a j)^2/(d j)^2*(Real.pi*d j^2*(∫ x in E j, m x^2)) :=
        mul_le_mul_of_nonneg_left hh' (by positivity)
      _ = _ := by field_simp [ne_of_gt (hd j hj)]
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (fun j _ => mul_nonneg Real.pi_pos.le (sq_nonneg (a j)))
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) hpiece
  have hunion : (∑ j ∈ F, ∫ x in E j, m x^2) ≤ ∫ x, m x^2 := by
    rw [← integral_biUnion_finset F hE hdisj (fun _ _ => hm.integrable_sq.restrict)]
    exact setIntegral_le_integral hm.integrable_sq (Eventually.of_forall (fun x => sq_nonneg (m x)))
  have hsum : (∑ j ∈ F, Real.pi*a j^2) = Real.pi*(∑ j ∈ F, a j^2) :=
    (Finset.mul_sum F (fun j => a j^2) Real.pi).symm
  rw [hsum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hunion (mul_nonneg Real.pi_pos.le
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteBallSynthesis ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def finiteBallDensity {ι : Type*} (F : Finset ι) (c : ι → ℂ) (d a : ι → ℝ) (z : ℂ) : ℝ :=
  ∑ j ∈ F, (ball (c j) (d j)).indicator (fun _ => a j/d j) z
 theorem finiteBallDensity_memLp {ι : Type*} (F : Finset ι) (c : ι → ℂ) (d a : ι → ℝ) :
    MemLp (finiteBallDensity F c d a) 2 volume := by
  apply memLp_finsetSum
  intro j _
  exact memLp_indicator_const 2 measurableSet_ball _ (Or.inr measure_ball_lt_top.ne)
 theorem finiteBallDensity_nonneg {ι : Type*} (F : Finset ι) (c : ι → ℂ) {d a : ι → ℝ}
    (ha : ∀ j ∈ F, 0 ≤ a j) (hd : ∀ j ∈ F, 0 ≤ d j) (z : ℂ) :
    0 ≤ finiteBallDensity F c d a z :=
  Finset.sum_nonneg (fun j hj => indicator_nonneg (fun _ _ => div_nonneg (ha j hj) (hd j hj)) z)
 theorem finiteBallDensity_energy_eq {ι : Type*} (F : Finset ι) (c : ι → ℂ) (d a : ι → ℝ) :
    (∫ z, finiteBallDensity F c d a z^2) =
      ∑ j ∈ F, a j/d j*(∫ z in ball (c j) (d j), finiteBallDensity F c d a z) := by
  let S := finiteBallDensity F c d a
  have hS := finiteBallDensity_memLp F c d a
  have hi (j : ι) : Integrable ((ball (c j) (d j)).indicator
      (fun z => (a j/d j)*S z)) volume := by
    have hj := memLp_indicator_const (μ := (volume : Measure ℂ)) 2
      (s := ball (c j) (d j)) measurableSet_ball (a j/d j) (Or.inr measure_ball_lt_top.ne)
    have hh := hj.integrable_mul hS
    change Integrable (fun z => (ball (c j) (d j)).indicator (fun _ => a j/d j) z*S z) volume at hh
    simpa only [← indicator_mul_left] using hh
  have he (z : ℂ) : S z^2 = ∑ j ∈ F, (ball (c j) (d j)).indicator
      (fun z => (a j/d j)*S z) z := by
    calc
      _ = S z*S z := pow_two _
      _ = _ := by conv_lhs => lhs; unfold S finiteBallDensity
                  rw [Finset.sum_mul]
                  simp only [indicator_mul_left]
  change (∫ z, S z^2) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator measurableSet_ball,integral_const_mul]
 theorem finiteBallDensity_filter_ne_zero {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (c : ι → ℂ) (d a : ι → ℝ) :
    finiteBallDensity (F.filter (fun j => a j ≠ 0)) c d a = finiteBallDensity F c d a := by
  classical
  funext z
  simp only [finiteBallDensity,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rfl
  · have hj : a j = 0 := not_ne_iff.mp h
    simp only [hj,zero_div,indicator_zero]
 theorem exists_finite_ball_synthesis_constant (hmaximal : PlanarMaximalL2) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [DecidableEq ι], ∀ (F : Finset ι)
      (c : ι → ℂ) (d a : ι → ℝ) (E : ι → Set ℂ),
      (∀ j ∈ F, 0 < d j) → (∀ j ∈ F, 0 ≤ a j) →
      (∀ j ∈ F, MeasurableSet (E j)) → Set.Pairwise (↑F) (Disjoint on E) →
      (∀ j ∈ F, E j ⊆ ball (c j) (d j)) →
      (∀ j ∈ F, k*d j^2 ≤ volume.real (E j)) →
      (∫ z, finiteBallDensity F c d a z^2) ≤ C*(∑ j ∈ F, a j^2) := by
  obtain ⟨A,hA,hmax⟩ := hmaximal
  let P := (4*Real.pi)^2*Real.pi*A^2
  let C := P/k^2
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨C,div_pos hP (sq_pos_of_pos hk),?_⟩
  intro ι _ F c d a E hd ha hE hdisj hsub hsize
  let S := finiteBallDensity F c d a
  have hS := finiteBallDensity_memLp F c d a
  have hS0 := finiteBallDensity_nonneg F c ha (fun j hj => (hd j hj).le)
  obtain ⟨m,_,hm0,hm,hmEnergy,hmAvg⟩ := hmax S hS
  let B := ∑ j ∈ F, a j^2
  let Q := ∫ z, S z^2
  let T := ∑ j ∈ F, a j/d j*(∫ z in E j, m z)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ : 0 ≤ Q := integral_nonneg (fun _ => sq_nonneg _)
  have hp : k*Q ≤ (4*Real.pi)*T := by
    rw [show Q = ∫ z, finiteBallDensity F c d a z^2 from rfl,
      finiteBallDensity_energy_eq,Finset.mul_sum,show T = _ from rfl,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hh := maximal_ball_payment hS hm hm0 hmAvg (hd j hj) hk
      (hE j hj) (hsub j hj) (hsize j hj)
    have hsame : (∫ z in ball (c j) (d j), ‖S z‖) =
        ∫ z in ball (c j) (d j), S z := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => Real.norm_of_nonneg (hS0 z))
    rw [hsame] at hh
    convert mul_le_mul_of_nonneg_left hh (div_nonneg (ha j hj) (hd j hj).le) using 1 <;> ring
  have hT : T^2 ≤ Real.pi*B*(∫ z, m z^2) :=
    sum_disjoint_ball_payments_sq_le F hd hE hdisj hsub hm hm0
  have hp2 : k^2*Q^2 ≤ (4*Real.pi)^2*T^2 := by
    simpa only [← pow_two,mul_pow] using mul_self_le_mul_self (mul_nonneg hk.le hQ) hp
  have hprod : (k^2*Q)*Q ≤ (P*B)*Q := by
    calc
      _ = k^2*Q^2 := by ring
      _ ≤ (4*Real.pi)^2*T^2 := hp2
      _ ≤ (4*Real.pi)^2*(Real.pi*B*(∫ z, m z^2)) :=
        mul_le_mul_of_nonneg_left hT (sq_nonneg _)
      _ ≤ (4*Real.pi)^2*(Real.pi*B*(A^2*Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmEnergy
          (mul_nonneg Real.pi_pos.le hB)) (sq_nonneg _)
      _ = (P*B)*Q := by dsimp [P]; ring
  by_cases hzero : Q = 0
  · change Q ≤ C*B
    rw [hzero]
    exact mul_nonneg (div_nonneg hP.le (sq_nonneg _)) hB
  · have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hzero)
    have hh : k^2*Q ≤ P*B := (mul_le_mul_iff_left₀ hQpos).mp hprod
    change Q ≤ P/k^2*B
    have hh' : Q ≤ (P*B)/k^2 := (le_div_iff₀ (sq_pos_of_pos hk)).mpr (by nlinarith only [hh])
    simpa only [div_mul_eq_mul_div] using hh'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CountableBallSynthesis ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def countableBallDensity (c : ℕ → ℂ) (d a : ℕ → ℝ) (z : ℂ) : ℝ :=
  ∑' j, (ball (c j) (d j)).indicator (fun _ => a j/d j) z
 theorem exists_countable_ball_synthesis_constant (hmax : PlanarMaximalL2) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ → ℂ) (d a : ℕ → ℝ) (E : ℕ → Set ℂ),
      (∀ j, 0 < d j) → (∀ j, 0 ≤ a j) → Summable (fun j => a j^2) →
      (∀ j, MeasurableSet (E j)) → Pairwise (Disjoint on E) →
      (∀ j, E j ⊆ ball (c j) (d j)) → (∀ j, a j ≠ 0 → k*d j^2 ≤ volume.real (E j)) →
      MemLp (countableBallDensity c d a) 2 volume ∧
      (∫ z, countableBallDensity c d a z^2) ≤ C*(∑' j, a j^2) ∧
      (∀ᵐ z ∂volume, ∀ n, finiteBallDensity (Finset.range n) c d a z ≤ countableBallDensity c d a z) := by
  obtain ⟨C,hC,hfinite⟩ := exists_finite_ball_synthesis_constant hmax hk
  refine ⟨C,hC,?_⟩
  intro c d a E hd ha ha2 hE hdisj hsub hsize
  let f := fun n => finiteBallDensity (Finset.range n) c d a
  have hf (n : ℕ) : Measurable (f n) := by
    exact Finset.measurable_sum _ (fun j _ => measurable_const.indicator measurableSet_ball)
  have hf0 (n : ℕ) (z : ℂ) : 0 ≤ f n z :=
    finiteBallDensity_nonneg _ c (fun j _ => ha j) (fun j _ => (hd j).le) z
  have hterm (z : ℂ) (j : ℕ) : 0 ≤ (ball (c j) (d j)).indicator (fun _ => a j/d j) z :=
    indicator_nonneg (fun _ _ => div_nonneg (ha j) (hd j).le) z
  have hmono (z : ℂ) : Monotone (fun n => f n z) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun j _ _ => hterm z j)
  have hB : 0 ≤ C*(∑' j, a j^2) := mul_nonneg hC.le (tsum_nonneg (fun j => sq_nonneg (a j)))
  have hbound (n : ℕ) : (∫ z, f n z^2) ≤ C*(∑' j, a j^2) := by
    classical
    let F := (Finset.range n).filter (fun j => a j ≠ 0)
    have he : f n = finiteBallDensity F c d a :=
      (finiteBallDensity_filter_ne_zero (Finset.range n) c d a).symm
    rw [he]
    exact (hfinite F c d a E (fun j _ => hd j) (fun j _ => ha j)
      (fun j _ => hE j) (fun i _ j _ hij => hdisj hij) (fun j _ => hsub j)
      (fun j hj => hsize j (Finset.mem_filter.mp hj).2)).trans
      (mul_le_mul_of_nonneg_left (ha2.sum_le_tsum _ (fun j _ => sq_nonneg (a j))) hC.le)
  obtain ⟨P,_,_,hP,henergy,hlim⟩ := exists_monotone_L2_limit hf
    (fun n => finiteBallDensity_memLp (Finset.range n) c d a) hf0 hmono hB hbound
  have heq : countableBallDensity c d a =ᵐ[volume] P := by
    filter_upwards [hlim] with z hz
    have hs : HasSum (fun j => (ball (c j) (d j)).indicator (fun _ => a j/d j) z) (P z) :=
      (hasSum_iff_tendsto_nat_of_nonneg (hterm z) (P z)).mpr hz.1
    exact hs.tsum_eq
  refine ⟨hP.ae_eq heq.symm,?_,?_⟩
  · exact (integral_congr_ae (heq.mono (fun _ h => congrArg (fun t : ℝ => t^2) h))).trans_le henergy
  · filter_upwards [heq,hlim] with z hz hl
    rw [hz]
    exact hl.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBalloonDensity ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open scoped Classical
 theorem exists_trace_balloon_density (hmax : PlanarMaximalL2)
    (c : ℕ → ℂ) (r d a : ℕ → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hd : ∀ j, 0 < d j) (ha : ∀ j, 0 ≤ a j)
    (hrd : ∀ j, r j ≤ d j) (hdr : ∀ j, 0 < r j → d j ≤ 2*r j)
    (hdisj : Pairwise (Disjoint on fun j => ball (c j) (r j)))
    (ha2 : Summable (fun j => a j^2)) (hd2 : Summable (fun j => d j^2))
    (htail : ∀ j, r j = 0 →
      (∑' k : ℕ, (if r (k+j+1) = 0 then d (k+j+1) else 0)^2) ≤ d j^2/2) :
    ∃ P : ℂ → ℝ, Measurable P ∧ (∀ z, 0 ≤ P z) ∧ MemLp P 2 volume ∧
      ∀ᵐ z ∂volume, ∀ n, finiteBallDensity (Finset.range n) c d a z ≤ P z := by
  let ap := fun j => if 0 < r j then a j else 0
  let az := fun j => if 0 < r j then 0 else a j
  let dz := fun j => if r j = 0 then d j else 0
  let Ep := fun j => ball (c j) (r j)
  let Ez := reservedBalloon (fun j => ball (c j) (dz j))
  have hap (j : ℕ) : 0 ≤ ap j := by dsimp [ap]; split_ifs; exact ha j; exact le_rfl
  have haz (j : ℕ) : 0 ≤ az j := by dsimp [az]; split_ifs; exact le_rfl; exact ha j
  have hdzn (j : ℕ) : 0 ≤ dz j := by dsimp [dz]; split_ifs; exact (hd j).le; exact le_rfl
  have hdz2 : Summable (fun j => dz j^2) := by
    apply hd2.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro j
    dsimp only [dz]
    split_ifs <;> simp [sq_nonneg]
  have hap2 : Summable (fun j => ap j^2) := by
    apply ha2.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro j
    dsimp only [ap]
    split_ifs <;> simp [sq_nonneg]
  have haz2 : Summable (fun j => az j^2) := by
    apply ha2.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro j
    dsimp only [az]
    split_ifs <;> simp [sq_nonneg]
  obtain ⟨C,_,hC⟩ := exists_countable_ball_synthesis_constant hmax
    (show 0 < Real.pi/4 by positivity)
  have hpsize (j : ℕ) (hj : ap j ≠ 0) : Real.pi/4*d j^2 ≤ volume.real (Ep j) := by
    have hrp : 0 < r j := by
      by_contra h
      exact hj (by simp [ap,h])
    have hs : d j^2 ≤ (2*r j)^2 := pow_le_pow_left₀ (hd j).le (hdr j hrp) 2
    change Real.pi/4*d j^2 ≤ volume.real (ball (c j) (r j))
    rw [show volume.real (ball (c j) (r j)) = Real.pi*r j^2 from real_volume_ball _ (hr j)]
    nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hezsub (j : ℕ) : Ez j ⊆ ball (c j) (d j) := by
    intro z hz
    exact (ball_subset_ball (by dsimp only [dz]; split_ifs; exact le_rfl; exact (hd j).le : dz j ≤ d j)) hz.1
  have hzsize (j : ℕ) (hj : az j ≠ 0) : Real.pi/4*d j^2 ≤ volume.real (Ez j) := by
    have hrz : r j = 0 := by
      have hn : ¬0 < r j := by intro h; exact hj (by simp [az,h])
      exact le_antisymm (le_of_not_gt hn) (hr j)
    have hb := reservedBalloon_area_lower (c := c) hdzn hdz2 j (by
      simpa only [dz,hrz,ite_true] using htail j hrz)
    have he : dz j = d j := by simp [dz,hrz]
    rw [he] at hb
    change Real.pi/4*d j^2 ≤ volume.real (reservedBalloon (fun i => ball (c i) (dz i)) j)
    nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (d j))]
  obtain ⟨hP,_,hPbound⟩ := hC c d ap Ep hd hap hap2 (fun _ => measurableSet_ball)
    hdisj (fun j => ball_subset_ball (hrd j)) hpsize
  obtain ⟨hZ,_,hZbound⟩ := hC c d az Ez hd haz haz2
    (reservedBalloon_measurable (fun _ => measurableSet_ball))
    (reservedBalloon_pairwise _) hezsub hzsize
  let S := fun z => countableBallDensity c d ap z+countableBallDensity c d az z
  have hS : MemLp S 2 volume := hP.add hZ
  have hS0 (z : ℂ) : 0 ≤ S z := by
    apply add_nonneg <;> apply tsum_nonneg <;> intro j
    · exact indicator_nonneg (fun _ _ => div_nonneg (hap j) (hd j).le) z
    · exact indicator_nonneg (fun _ _ => div_nonneg (haz j) (hd j).le) z
  let P := fun z => max (hS.aestronglyMeasurable.mk S z) 0
  have hPeq : P =ᵐ[volume] S := by
    filter_upwards [hS.aestronglyMeasurable.ae_eq_mk] with z hz
    change max (hS.aestronglyMeasurable.mk S z) 0 = S z
    rw [← hz,max_eq_left (hS0 z)]
  refine ⟨P,hS.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const,
    (fun _ => le_max_right _ _),hS.ae_eq hPeq.symm,?_⟩
  filter_upwards [hPeq,hPbound,hZbound] with z hz hp hz'
  intro n
  rw [hz]
  have he : finiteBallDensity (Finset.range n) c d a z =
      finiteBallDensity (Finset.range n) c d ap z+finiteBallDensity (Finset.range n) c d az z := by
    simp only [finiteBallDensity,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [ap,az]
    split_ifs <;> simp
  rw [he]
  exact add_le_add (hp n) (hz' n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBalloonRadii ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open scoped Classical
 public def traceExtraRadius (j : ℕ) : ℝ := (1/2:ℝ)^j
 theorem traceExtraRadius_pos (j : ℕ) : 0 < traceExtraRadius j := by
  exact pow_pos (by norm_num) j
 theorem traceExtraRadius_sq (j : ℕ) : traceExtraRadius j^2 = (1/4:ℝ)^j := by
  dsimp only [traceExtraRadius]
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num
 theorem traceExtraRadius_summable_sq : Summable (fun j => traceExtraRadius j^2) := by
  simp_rw [traceExtraRadius_sq]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
 theorem traceExtraRadius_tail (j : ℕ) :
    (∑' k : ℕ, traceExtraRadius (k+j+1)^2) = traceExtraRadius j^2/3 := by
  simp_rw [traceExtraRadius_sq,show ∀ k : ℕ, (1/4:ℝ)^(k+j+1) = (1/4)^k*((1/4)^j/4) by
    intro k; rw [pow_add,pow_succ]; ring]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/4:ℝ)‖ < 1)]
  ring
 public def traceBalloonRadius (r : ℕ → ℝ) (m j : ℕ) : ℝ :=
  if 0 < r j then (1+1/((m:ℝ)+1))*r j else traceExtraRadius j/((m:ℝ)+1)
 theorem traceBalloonRadius_pos {r : ℕ → ℝ} (m j : ℕ) :
    0 < traceBalloonRadius r m j := by
  dsimp only [traceBalloonRadius]
  split_ifs with h
  · exact mul_pos (by positivity) h
  · exact div_pos (traceExtraRadius_pos j) (by positivity)
 theorem traceBalloonRadius_lt {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j) (m j : ℕ) :
    r j < traceBalloonRadius r m j := by
  dsimp only [traceBalloonRadius]
  split_ifs with h
  · have : 0 < (1/((m:ℝ)+1))*r j := mul_pos (by positivity) h
    nlinarith
  · have hr0 : r j = 0 := le_antisymm (le_of_not_gt h) (hr j)
    rw [hr0]
    exact div_pos (traceExtraRadius_pos j) (by positivity)
 theorem traceBalloonRadius_le_double {r : ℕ → ℝ} (m j : ℕ) (hr : 0 < r j) :
    traceBalloonRadius r m j ≤ 2*r j := by
  dsimp only [traceBalloonRadius]
  rw [if_pos hr]
  have hi : 1/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  nlinarith
 theorem traceBalloonRadius_summable_sq {r : ℕ → ℝ}
    (hr : Summable (fun j => r j^2)) (m : ℕ) :
    Summable (fun j => traceBalloonRadius r m j^2) := by
  apply ((hr.mul_left 4).add traceExtraRadius_summable_sq).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro j
  by_cases hj : 0 < r j
  · have h := traceBalloonRadius_le_double m j hj
    have hs := pow_le_pow_left₀ (traceBalloonRadius_pos m j).le h 2
    nlinarith [sq_nonneg (traceExtraRadius j)]
  · have hi : traceBalloonRadius r m j ≤ traceExtraRadius j := by
      simp only [traceBalloonRadius,if_neg hj]
      exact (div_le_self (traceExtraRadius_pos j).le (by
        have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
        linarith))
    have hs := pow_le_pow_left₀ (traceBalloonRadius_pos m j).le hi 2
    nlinarith [sq_nonneg (r j)]
 theorem traceBalloonRadius_tendsto {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j) (j : ℕ) :
    Tendsto (fun m => traceBalloonRadius r m j) atTop (𝓝 (r j)) := by
  by_cases hj : 0 < r j
  · have h := ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (r j)
    simpa only [traceBalloonRadius,if_pos hj,add_zero,one_mul] using h
  · have hr0 : r j = 0 := le_antisymm (le_of_not_gt hj) (hr j)
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (traceExtraRadius j)
    simpa only [traceBalloonRadius,hr0,lt_self_iff_false,ite_false,div_eq_mul_inv,one_div,one_mul,mul_zero] using h
 theorem traceBalloonRadius_zero_tail {r : ℕ → ℝ} (m j : ℕ) (hrj : r j = 0) :
    (∑' k : ℕ, (if r (k+j+1) = 0 then traceBalloonRadius r m (k+j+1) else 0)^2) ≤
      traceBalloonRadius r m j^2/2 := by
  have hs0 : Summable (fun k : ℕ => traceExtraRadius (k+j+1)^2) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (j+1)).mpr traceExtraRadius_summable_sq
  have hs : Summable (fun k : ℕ => traceExtraRadius (k+j+1)^2/((m:ℝ)+1)^2) := hs0.div_const _
  have hp (k : ℕ) : (if r (k+j+1) = 0 then traceBalloonRadius r m (k+j+1) else 0)^2 ≤
      traceExtraRadius (k+j+1)^2/((m:ℝ)+1)^2 := by
    split_ifs with h
    · simp only [traceBalloonRadius,h,lt_self_iff_false,ite_false,div_pow,le_refl]
    · simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      positivity
  have hleft : Summable (fun k : ℕ =>
      (if r (k+j+1) = 0 then traceBalloonRadius r m (k+j+1) else 0)^2) :=
    hs.of_nonneg_of_le (fun _ => sq_nonneg _) hp
  apply (hleft.tsum_le_tsum hp hs).trans
  rw [tsum_div_const,traceExtraRadius_tail]
  simp only [traceBalloonRadius,hrj,lt_self_iff_false,ite_false,div_pow]
  have hnon : 0 ≤ traceExtraRadius j^2/((m:ℝ)+1)^2 := by positivity
  have he : traceExtraRadius j^2/3/((m:ℝ)+1)^2 =
      (traceExtraRadius j^2/((m:ℝ)+1)^2)/3 := by ring
  rw [he]
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedScalarIntervals ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
 theorem MatchedRoundDisks.source_center_mem (E : D.MatchedRoundDisks) (j : D.IndexedMatchedPair) :
    (E.sourceCenter j : Sphere) ∈ j.val.1 := by
  rw [E.source_eq]
  exact mem_image_of_mem _ (mem_closedBall_self (E.source_nonneg j))
 theorem MatchedRoundDisks.target_center_mem (E : D.MatchedRoundDisks) (j : D.IndexedMatchedPair) :
    (E.targetCenter j : Sphere) ∈ j.val.2 := by
  rw [E.target_eq]
  exact mem_image_of_mem _ (mem_closedBall_self (E.target_nonneg j))
 theorem MatchedRoundDisks.centers_related (E : D.MatchedRoundDisks) (j : D.IndexedMatchedPair) :
    D.componentRelation (E.sourceCenter j : Sphere) (E.targetCenter j : Sphere) := by
  change (E.targetCenter j : Sphere) ∈ D.targetFiber (E.sourceCenter j : Sphere)
  rw [j.property.1.2.2 _ (E.source_center_mem j)]
  exact E.target_center_mem j
 theorem MatchedRoundDisks.scalar_fiber_bound (E : D.MatchedRoundDisks)
    {φ : Sphere → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (fun z : ℂ => φ (z : Sphere)))
    (j : D.IndexedMatchedPair) {q p : Sphere} (hq : q ∈ j.val.1)
    (hp : D.componentRelation q p) : |φ p-φ (E.targetCenter j : Sphere)| ≤ L*E.targetRadius j := by
  have hp' : p ∈ j.val.2 := by
    rw [← j.property.1.2.2 q hq]
    exact hp
  rw [E.target_eq] at hp'
  obtain ⟨z,hz,rfl⟩ := hp'
  exact (hL.dist_le_mul z (E.targetCenter j)).trans
    (mul_le_mul_of_nonneg_left hz L.coe_nonneg)
variable [Encodable D.IndexedMatchedPair]
 public def MatchedRoundDisks.traceCenter (E : D.MatchedRoundDisks) : ℕ → ℂ :=
  traceEnumeration E.sourceCenter 0
 public def MatchedRoundDisks.traceRadius (E : D.MatchedRoundDisks) : ℕ → ℝ :=
  traceEnumeration E.sourceRadius 0
 public def MatchedRoundDisks.traceTargetRadius (E : D.MatchedRoundDisks) : ℕ → ℝ :=
  traceEnumeration E.targetRadius 0
 public def MatchedRoundDisks.traceScalarCenter (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ) : ℕ → ℝ :=
  traceEnumeration (fun j => φ (E.targetCenter j : Sphere))
    (φ (D.selectedTarget hG hf (0 : ℂ)))
 public def MatchedRoundDisks.traceWidth (E : D.MatchedRoundDisks) (L : ℝ≥0) (n : ℕ) : ℝ :=
  L*E.traceTargetRadius n+traceExtraRadius n
 public def MatchedRoundDisks.traceInterval (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ)
    (L : ℝ≥0) (n : ℕ) : Set ℝ :=
  Ioo (E.traceScalarCenter hG hf φ n-E.traceWidth L n)
      (E.traceScalarCenter hG hf φ n+E.traceWidth L n)
 theorem MatchedRoundDisks.traceWidth_pos (E : D.MatchedRoundDisks) (L : ℝ≥0) (n : ℕ) :
    0 < E.traceWidth L n :=
  add_pos_of_nonneg_of_pos (mul_nonneg L.coe_nonneg
    (traceEnumeration_nonneg E.target_nonneg n)) (traceExtraRadius_pos n)
 theorem MatchedRoundDisks.traceWidth_summable_sq (E : D.MatchedRoundDisks) (L : ℝ≥0) :
    Summable (fun n => E.traceWidth L n^2) := by
  have hs := (traceEnumeration_summable_sq E.target_summable).mul_left (2*(L:ℝ)^2)
  apply (hs.add (traceExtraRadius_summable_sq.mul_left 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  dsimp only [traceWidth,traceTargetRadius]
  nlinarith [sq_nonneg ((L:ℝ)*traceEnumeration E.targetRadius 0 n-traceExtraRadius n)]
 theorem MatchedRoundDisks.traceWidth_tendsto (E : D.MatchedRoundDisks) (L : ℝ≥0) :
    Tendsto (E.traceWidth L) atTop (𝓝 0) :=
  nonnegative_square_summable_tendsto_zero (fun n => (E.traceWidth_pos L n).le)
    (E.traceWidth_summable_sq L)
 theorem MatchedRoundDisks.traceInterval_length (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ)
    (L : ℝ≥0) (n : ℕ) :
    volume.real (E.traceInterval hG hf φ L n) = 2*E.traceWidth L n := by
  rw [traceInterval,Real.volume_real_Ioo_of_le (by linarith [E.traceWidth_pos L n])]
  ring
 theorem MatchedRoundDisks.traceInterval_summable_sq (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ) (L : ℝ≥0) :
    Summable (fun n => volume.real (E.traceInterval hG hf φ L n)^2) := by
  simpa only [E.traceInterval_length,mul_pow,show (2:ℝ)^2=4 by norm_num] using
    (E.traceWidth_summable_sq L).mul_left 4
 theorem MatchedRoundDisks.traceInterval_represents (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ)
    (L : ℝ≥0) (n : ℕ) (t : ℝ) (ht : t ∈ E.traceInterval hG hf φ L n) :
    ∃ p : Sphere, D.componentRelation (E.traceCenter n : Sphere) p ∧
      |t-φ p| ≤ E.traceWidth L n := by
  have ht' : |t-E.traceScalarCenter hG hf φ n| ≤ E.traceWidth L n := by
    apply abs_le.mpr
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  by_cases hn : n ∈ Set.range (Encodable.encode : D.IndexedMatchedPair → ℕ)
  · obtain ⟨j,rfl⟩ := hn
    refine ⟨(E.targetCenter j : Sphere),?_,?_⟩
    · simpa only [traceCenter,traceEnumeration_encode] using E.centers_related j
    · simpa only [traceScalarCenter,traceEnumeration_encode] using ht'
  · refine ⟨D.selectedTarget hG hf (0 : ℂ),?_,?_⟩
    · simpa only [traceCenter,traceEnumeration_missing _ _ hn] using
        D.selectedTarget_mem hG hf (0 : ℂ)
    · simpa only [traceScalarCenter,traceEnumeration_missing _ _ hn] using ht'
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlaneComponentRelation ===
section
open Set Function Filter Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 public def planeRelation (z : ℂ) (p : Sphere) : Prop := D.componentRelation (z : Sphere) p
 theorem planeRelation_closed (hf : IsConformalEquivalence f G (f '' G)) :
    IsClosed {p : ℂ × Sphere | D.planeRelation p.1 p.2} :=
  (D.componentRelation_closed hf).preimage
    ((OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd)
 theorem plane_fiber_singleton_or_indexed
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (z : ℂ) :
    (∀ p, D.planeRelation z p → p = D.selectedTarget hG.1 hf (z : Sphere)) ∨
      ∃ j : D.IndexedMatchedPair, (z : Sphere) ∈ j.val.1 := by
  by_cases hz : (z : Sphere) ∈ G
  · left
    intro p hp
    exact (D.componentRelation_on_domain hz hp).trans (D.selectedTarget_on_domain hG.1 hf hz).symm
  · obtain ⟨P,hP,hPe⟩ := D.exists_matched_pair_of_source hG.1 hf hz
    have hzP : (z : Sphere) ∈ P.1 := by rw [hPe]; exact mem_connectedComponentIn hz
    rcases D.matched_pair_indexed_or_common_point hG hinf hG' hinf' hP with hi | ⟨_,hp⟩
    · exact Or.inr ⟨⟨P,hP,hi⟩,hzP⟩
    · left
      obtain ⟨p,hp⟩ := hp
      have he : D.targetFiber (z : Sphere) = {p} := (hP.2.2 _ hzP).trans hp
      intro t ht
      have ht' : t = p := mem_singleton_iff.mp (he ▸ ht)
      have hs : D.selectedTarget hG.1 hf (z : Sphere) = p :=
        mem_singleton_iff.mp (he ▸ D.selectedTarget_mem hG.1 hf (z : Sphere))
      exact ht'.trans hs.symm
 theorem plane_center_interval_represents [Encodable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (φ : Sphere → ℝ) (L : ℝ≥0) (n : ℕ) (t : ℝ)
    (ht : t ∈ E.traceInterval hG hf φ L n) :
    ∃ p : Sphere, D.planeRelation (E.traceCenter n) p ∧ |t-φ p| ≤ E.traceWidth L n :=
  E.traceInterval_represents hG hf φ L n t ht
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedMaskSupport ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem scalar_zero_near_infty (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {φ : Sphere → ℝ} (hφ : ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), φ p = 0) :
    ∀ᶠ q in 𝓝 (OnePoint.infty : Sphere), φ (D.selectedTarget hG hf q) = 0 := by
  obtain ⟨Z,hZsub,hZopen,hZinf⟩ := mem_nhds_iff.mp hφ
  obtain ⟨V,hV,hVinf,hrel⟩ := closed_relation_neighborhood (D.componentRelation_closed hf) hZopen
    (K := {OnePoint.infty}) (by
      intro q hq p hp
      have hq' : q = OnePoint.infty := mem_singleton_iff.mp hq
      subst q
      have he : p = OnePoint.infty := (D.componentRelation_on_domain hinf hp).trans hfix
      exact he.symm ▸ hZinf)
  filter_upwards [hV.mem_nhds (hVinf (mem_singleton _))] with q hq
  exact hZsub (hrel q hq _ (D.selectedTarget_mem hG hf q))
 theorem mask_compactSupport (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {φ : Sphere → ℝ} (hφ : ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), φ p = 0)
    (cutoff : ℕ → ℂ → ℝ) (I : ℕ → Set ℝ) :
    HasCompactSupport (fun z => infiniteTracePrimitive cutoff I 0 z
      (φ (D.selectedTarget hG hf (z : Sphere)))) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  have hz := OnePoint.tendsto_coe_infty.eventually (D.scalar_zero_near_infty hG hinf hf hfix hφ)
  filter_upwards [hz] with z hz
  simp only [hz,infiniteTracePrimitive,intervalIntegral.integral_same,Pi.zero_apply]
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CorrespondenceMaskPlateau ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem correspondence_mask_plateau_neighborhood
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (hR : IsClosed {p : X × Y | R p.1 p.2})
    {s : X → Y} (hs : ∀ q, R q (s q)) {φ : Y → ℝ} (hφ : Continuous φ)
    {cutoff : ℕ → X → ℝ} (hc : ∀ j q, cutoff j q ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) (c : ℕ → X) {d ε : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hout : ∀ j q, d j ≤ dist q (c j) → cutoff j q = 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ⊤)
    (hrep : ∀ j t, t ∈ I j → ∃ p, R (c j) p ∧ |t-φ p| ≤ ε j)
    {K Z : Set X} (hK : IsCompact K) (hZ : IsOpen Z) (hKZ : K ⊆ Z)
    {j : ℕ} (hzero : ∀ q ∈ Z, cutoff j q = 0)
    {A B η β : ℝ} (hη : 0 < η) (hIj : I j = Ioo A B) (hβ : β ∈ I j)
    (hmargin : ∀ q ∈ K, ∀ p, R q p → φ p ∈ Ioo (A+η) (B-η)) (a : ℝ) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧
      ContinuousOn (fun q => infiniteTracePrimitive cutoff I a q (φ (s q))) V ∧
      ∀ q ∈ V, cutoff j q = 0 ∧ φ (s q) ∈ I j := by
  obtain ⟨N,V,hV,hKV,hcont,_⟩ := correspondence_mask_indexed_neighborhood hR hs hφ hc hcc c
    hd hε hout hI hIf hrep hK hZ hKZ hzero hη hIj hβ hmargin a
  obtain ⟨W,hW,hKW,hraw⟩ := closed_relation_neighborhood hR ((isOpen_Ioo : IsOpen (Ioo A B)).preimage hφ) (by
    intro q hq p hp
    have h := hmargin q hq p hp
    exact ⟨by linarith [h.1],by linarith [h.2]⟩)
  refine ⟨V ∩ Z ∩ W,(hV.inter hZ).inter hW,
    (fun q hq => ⟨⟨hKV hq,hKZ hq⟩,hKW hq⟩),hcont.mono (fun _ h => h.1.1),?_⟩
  intro q hq
  refine ⟨hzero q hq.1.2,?_⟩
  rw [hIj]
  exact hraw q hq.2 _ (hs q)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBalloonCutoff ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 theorem exists_trace_balloon_cutoffs {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℂ, ∀ d : ℝ, 0 < d →
      ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧
        (∀ z, f z ∈ Icc (0:ℝ) 1) ∧
        (∀ z, ‖z-c‖ ≤ α*d → f z = 0) ∧
        (∀ z, d ≤ ‖z-c‖ → f z = 1) ∧
        (∀ z, ‖fderiv ℝ f z‖ ≤ (ball c d).indicator (fun _ => C/d) z) := by
  let β := (α+1)/2
  have hαβ : α < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  let ψ : ContDiffBump (0 : ℂ) := ⟨α,β,hα,hαβ⟩
  have hψ : ContDiff ℝ ∞ (ψ : ℂ → ℝ) := ψ.contDiff
  have hdψ : Continuous (fderiv ℝ (ψ : ℂ → ℝ)) :=
    (hψ.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).continuous
  obtain ⟨D,hD⟩ := hdψ.norm.bounded_above_of_compact_support
    ((ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).norm)
  let C := max D 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDbound (z : ℂ) : ‖fderiv ℝ (ψ : ℂ → ℝ) z‖ ≤ C := by
    have hh : ‖fderiv ℝ (ψ : ℂ → ℝ) z‖ ≤ D := by simpa only [norm_norm] using hD z
    exact hh.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro c d hd
  let φ := translatedCutoff (dilatedCutoff ψ d) c
  let f := fun z => 1-φ z
  have hφ : ContDiff ℝ ∞ φ :=
    (dilatedCutoff_smooth hψ d).comp (contDiff_id.sub contDiff_const)
  have he (z : ℂ) : φ z = ψ (d⁻¹ • (z-c)) := rfl
  have hder (z : ℂ) : fderiv ℝ f z = -(d⁻¹ • fderiv ℝ (ψ : ℂ → ℝ) (d⁻¹ • (z-c))) := by
    rw [show f = (fun z => 1-φ z) from rfl,fderiv_const_sub,
      translatedCutoff_fderiv ((dilatedCutoff_smooth hψ d).differentiable (by simp)),
      dilatedCutoff_fderiv (hψ.differentiable (by simp))]
  have hn (z : ℂ) : ‖d⁻¹ • (z-c)‖ = ‖z-c‖/d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    ring
  refine ⟨f,contDiff_const.sub hφ,?_,?_,?_,?_⟩
  · intro z
    change 1-φ z ∈ Icc (0:ℝ) 1
    rw [he]
    exact ⟨sub_nonneg.mpr ψ.le_one,sub_le_self _ ψ.nonneg⟩
  · intro z hz
    have hx : d⁻¹ • (z-c) ∈ closedBall (0 : ℂ) ψ.rIn := by
      rw [mem_closedBall,dist_zero_right,hn]
      exact (div_le_iff₀ hd).mpr hz
    change 1-φ z = 0
    rw [he,ψ.one_of_mem_closedBall hx,sub_self]
  · intro z hz
    have hx : ψ.rOut ≤ dist (d⁻¹ • (z-c)) (0 : ℂ) := by
      rw [dist_zero_right,hn]
      exact hβ1.le.trans ((one_le_div hd).mpr hz)
    change 1-φ z = 1
    rw [he,ψ.zero_of_le_dist hx,sub_zero]
  · intro z
    by_cases hz : z ∈ ball c d
    · rw [indicator_of_mem hz _,hder,norm_neg,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd)]
      simpa only [div_eq_mul_inv,mul_comm] using
        mul_le_mul_of_nonneg_left (hDbound (d⁻¹ • (z-c))) (inv_nonneg.mpr hd.le)
    · have hdist : d ≤ ‖z-c‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hz
      have hzero : fderiv ℝ (ψ : ℂ → ℝ) (d⁻¹ • (z-c)) = 0 := by
        by_contra hne
        have hx := support_fderiv_subset ℝ hne
        rw [ψ.tsupport_eq,mem_closedBall,dist_zero_right,hn] at hx
        have hl : 1 ≤ ‖z-c‖/d := (one_le_div hd).mpr hdist
        exact (not_le_of_gt hβ1) (hl.trans hx)
      rw [indicator_of_notMem hz _,hder,hzero,smul_zero,neg_zero,norm_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBalloonSystem ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def traceBalloonInnerRatio (m : ℕ) : ℝ := (2*(m:ℝ)+3)/(2*(m:ℝ)+4)
 theorem traceBalloonInnerRatio_bounds (m : ℕ) :
    0 < traceBalloonInnerRatio m ∧ traceBalloonInnerRatio m < 1 := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · exact div_pos (by positivity) (by positivity)
  · apply (div_lt_one (by positivity)).mpr
    linarith
 theorem traceBalloonRadius_inner {r : ℕ → ℝ} (hr : ∀ j, 0 ≤ r j) (m j : ℕ) :
    r j < traceBalloonInnerRatio m*traceBalloonRadius r m j := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  by_cases hj : 0 < r j
  · simp only [traceBalloonRadius,if_pos hj,traceBalloonInnerRatio]
    have he : (2*(m:ℝ)+3)/(2*(m:ℝ)+4)*(1+1/((m:ℝ)+1))*r j =
        r j+(r j)/(2*((m:ℝ)+1)) := by field_simp; ring
    rw [← mul_assoc,he]
    exact lt_add_of_pos_right _ (div_pos hj (by positivity))
  · have hz : r j = 0 := le_antisymm (le_of_not_gt hj) (hr j)
    rw [hz]
    exact mul_pos (traceBalloonInnerRatio_bounds m).1 (traceBalloonRadius_pos m j)
 theorem exists_trace_balloon_system (hmax : PlanarMaximalL2)
    (c : ℕ → ℂ) (r a : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (ha : ∀ j, 0 ≤ a j)
    (hdisj : Pairwise (Disjoint on fun j => ball (c j) (r j)))
    (hr2 : Summable (fun j => r j^2)) (ha2 : Summable (fun j => a j^2)) (m : ℕ) :
    ∃ (C : ℝ) (cutoff : ℕ → ℂ → ℝ) (P : ℂ → ℝ), 0 < C ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (cutoff j)) ∧ (∀ j z, cutoff j z ∈ Icc (0:ℝ) 1) ∧
      (∀ j z, ‖z-c j‖ ≤ traceBalloonInnerRatio m*traceBalloonRadius r m j → cutoff j z = 0) ∧
      (∀ j z, traceBalloonRadius r m j ≤ ‖z-c j‖ → cutoff j z = 1) ∧
      (∀ j z, ‖fderiv ℝ (cutoff j) z‖ ≤
        (ball (c j) (traceBalloonRadius r m j)).indicator (fun _ => C/traceBalloonRadius r m j) z) ∧
      Measurable P ∧ (∀ z, 0 ≤ P z) ∧ MemLp P 2 volume ∧
      (∀ᵐ z ∂volume, ∀ n, (∑ j ∈ Finset.range n, a j*‖fderiv ℝ (cutoff j) z‖) ≤ P z) := by
  obtain ⟨C,hC,hcut⟩ := exists_trace_balloon_cutoffs
    (traceBalloonInnerRatio_bounds m).1 (traceBalloonInnerRatio_bounds m).2
  choose cutoff hs hu hz ho hg using (fun j => hcut (c j) (traceBalloonRadius r m j) (traceBalloonRadius_pos m j))
  obtain ⟨P,hPm,hP0,hP2,hPb⟩ := exists_trace_balloon_density hmax c r
    (traceBalloonRadius r m) a hr (fun j => traceBalloonRadius_pos m j) ha
    (fun j => (traceBalloonRadius_lt hr m j).le) (fun j => traceBalloonRadius_le_double m j)
    hdisj ha2 (traceBalloonRadius_summable_sq hr2 m) (fun j => traceBalloonRadius_zero_tail m j)
  refine ⟨C,cutoff,(fun z => C*P z),hC,hs,hu,hz,ho,hg,
    measurable_const.mul hPm,(fun z => mul_nonneg hC.le (hP0 z)),hP2.const_mul C,?_⟩
  filter_upwards [hPb] with z hzb
  intro n
  calc
    _ ≤ ∑ j ∈ Finset.range n, a j*(ball (c j) (traceBalloonRadius r m j)).indicator
        (fun _ => C/traceBalloonRadius r m j) z :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hg j z) (ha j))
    _ = C*finiteBallDensity (Finset.range n) c (traceBalloonRadius r m) a z := by
      rw [finiteBallDensity,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : z ∈ ball (c j) (traceBalloonRadius r m j)
      · simp only [indicator_of_mem h]
        ring
      · simp only [indicator_of_notMem h,mul_zero]
    _ ≤ C*P z := mul_le_mul_of_nonneg_left (hzb n) hC.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedMaskContinuity ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.mask_indexed_neighborhood (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    {φ : Sphere → ℝ} (hφ : Continuous φ) {L : ℝ≥0}
    (hL : LipschitzWith L (fun z : ℂ => φ (z : Sphere)))
    (m : ℕ) {cutoff : ℕ → ℂ → ℝ} (hc : ∀ n z, cutoff n z ∈ Icc (0:ℝ) 1)
    (hcc : ∀ n, Continuous (cutoff n))
    (hzero : ∀ n z, ‖z-E.traceCenter n‖ ≤
      traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n → cutoff n z = 0)
    (hout : ∀ n z, traceBalloonRadius E.traceRadius m n ≤ ‖z-E.traceCenter n‖ → cutoff n z = 1)
    (a : ℝ) (j : D.IndexedMatchedPair) :
    ∃ V : Set ℂ, IsOpen V ∧ closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ V ∧
      ContinuousOn (fun z => infiniteTracePrimitive cutoff (E.traceInterval hG hf φ L) a z
        (φ (D.selectedTarget hG hf (z : Sphere)))) V ∧
      ∀ z ∈ V, cutoff (Encodable.encode j) z = 0 ∧
        φ (D.selectedTarget hG hf (z : Sphere)) ∈ E.traceInterval hG hf φ L (Encodable.encode j) := by
  let n := Encodable.encode j
  let K := closedBall (E.sourceCenter j) (E.sourceRadius j)
  let Z := ball (E.sourceCenter j)
    (traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n)
  have hrad : E.sourceRadius j < traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n := by
    simpa only [n,traceRadius,traceEnumeration_encode] using
      traceBalloonRadius_inner (traceEnumeration_nonneg E.source_nonneg) m n
  have hKZ : K ⊆ Z := fun z hz => lt_of_le_of_lt hz hrad
  have hwidth : E.traceWidth L n = L*E.targetRadius j+traceExtraRadius n := by
    simp only [traceWidth,traceTargetRadius,n,traceEnumeration_encode]
  have hcenter : E.traceScalarCenter hG hf φ n = φ (E.targetCenter j : Sphere) := by
    simp only [traceScalarCenter,n,traceEnumeration_encode]
  apply correspondence_mask_plateau_neighborhood (D.planeRelation_closed hf)
    (fun z => D.selectedTarget_mem hG hf (z : Sphere)) hφ hc hcc E.traceCenter
    (nonnegative_square_summable_tendsto_zero (fun k => (traceBalloonRadius_pos m k).le)
      (traceBalloonRadius_summable_sq (traceEnumeration_summable_sq E.source_summable) m))
    (E.traceWidth_tendsto L) (by simpa only [dist_eq_norm,traceRadius] using hout)
    (fun _ => measurableSet_Ioo) (fun _ => by simp)
    (E.traceInterval_represents hG hf φ L) (isCompact_closedBall _ _) isOpen_ball hKZ
    (j := n) (by
      intro z hz
      apply hzero
      have hz' : ‖z-E.sourceCenter j‖ < traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n := by simpa only [mem_ball,dist_eq_norm] using hz
      simpa only [traceCenter,n,traceEnumeration_encode] using hz'.le)
    (η := traceExtraRadius n/2) (half_pos (traceExtraRadius_pos n)) rfl
    (β := E.traceScalarCenter hG hf φ n) (by
      exact ⟨sub_lt_self _ (E.traceWidth_pos L n),lt_add_of_pos_right _ (E.traceWidth_pos L n)⟩)
    (by
      intro z hz p hp
      have hz' : (z : Sphere) ∈ j.val.1 := by
        rw [E.source_eq]
        exact mem_image_of_mem _ hz
      have h := abs_le.mp (E.scalar_fiber_bound hL j hz' hp)
      rw [hcenter,hwidth]
      constructor <;> linarith [h.1,h.2,traceExtraRadius_pos n]) a
 theorem MatchedRoundDisks.mask_continuous (E : D.MatchedRoundDisks)
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {φ : Sphere → ℝ} (hφ : Continuous φ) {L : ℝ≥0}
    (hL : LipschitzWith L (fun z : ℂ => φ (z : Sphere)))
    (m : ℕ) {cutoff : ℕ → ℂ → ℝ} (hc : ∀ n z, cutoff n z ∈ Icc (0:ℝ) 1)
    (hcc : ∀ n, Continuous (cutoff n))
    (hzero : ∀ n z, ‖z-E.traceCenter n‖ ≤
      traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n → cutoff n z = 0)
    (hout : ∀ n z, traceBalloonRadius E.traceRadius m n ≤ ‖z-E.traceCenter n‖ → cutoff n z = 1)
    (a : ℝ) : Continuous (fun z => infiniteTracePrimitive cutoff (E.traceInterval hG.1 hf φ L) a z
      (φ (D.selectedTarget hG.1 hf (z : Sphere)))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases D.plane_fiber_singleton_or_indexed hG hinf hf hG' hinf' z with hs | ⟨j,hj⟩
  · exact correspondence_mask_continuousAt_singleton (D.planeRelation_closed hf)
      (fun z => D.selectedTarget_mem hG.1 hf (z : Sphere)) hφ hc hcc E.traceCenter
      (nonnegative_square_summable_tendsto_zero (fun k => (traceBalloonRadius_pos m k).le)
        (traceBalloonRadius_summable_sq (traceEnumeration_summable_sq E.source_summable) m))
      (E.traceWidth_tendsto L) (by simpa only [dist_eq_norm,traceRadius] using hout)
      (fun _ => measurableSet_Ioo) (fun _ => by simp)
      (E.traceInterval_represents hG.1 hf φ L) hs a
  · obtain ⟨V,hV,hKV,hcont,_⟩ := E.mask_indexed_neighborhood hG.1 hf hφ hL m hc hcc hzero hout a j
    have hz : z ∈ V := by
      apply hKV
      rw [E.source_eq,OnePoint.coe_injective.mem_set_image] at hj
      exact hj
    exact hcont.continuousAt (hV.mem_nhds hz)
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedResidualDust ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem unindexed_components_singleton
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {q : Sphere} (hq : q ∈ Gᶜ) (hnot : ∀ j : D.IndexedMatchedPair, q ∉ j.val.1) :
    connectedComponentIn Gᶜ q = {q} ∧ ∃ p, D.targetFiber q = {p} := by
  obtain ⟨P,hP,hPe⟩ := D.exists_matched_pair_of_source hG.1 hf hq
  have hqP : q ∈ P.1 := by rw [hPe]; exact mem_connectedComponentIn hq
  rcases D.matched_pair_indexed_or_common_point hG hinf hG' hinf' hP with hi | ⟨hs,ht⟩
  · exact (hnot ⟨P,hP,hi⟩ hqP).elim
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨p,hp⟩ := ht
    have hqx : q = x := mem_singleton_iff.mp (hx ▸ hqP)
    refine ⟨hPe.symm.trans (hx.trans (congrArg singleton hqx.symm)),p,?_⟩
    exact (hP.2.2 q hqP).trans hp
 theorem indexed_cover_residual_dust
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {O : Set Sphere} (hO : IsOpen O) (hGO : G ⊆ O)
    (hcover : ∀ j : D.IndexedMatchedPair, j.val.1 ⊆ O) :
    IsCompact Oᶜ ∧ IsTotallyDisconnected Oᶜ ∧ Oᶜ ⊆ frontier G ∧
      ∀ q ∈ Oᶜ, connectedComponentIn Gᶜ q = {q} ∧ ∃ p, D.targetFiber q = {p} := by
  have hsingle (q : Sphere) (hq : q ∈ Oᶜ) :=
    D.unindexed_components_singleton hG hinf hf hG' hinf'
      (fun h => hq (hGO h)) (fun j hj => hq (hcover j hj))
  refine ⟨hO.isClosed_compl.isCompact,?_,?_,hsingle⟩
  · intro S hS hSc x hx y hy
    have hycc := hSc.subset_connectedComponentIn hx
      (fun z hz hzg => hS hz (hGO hzg)) hy
    change y ∈ connectedComponentIn Gᶜ x at hycc
    rw [(hsingle x (hS hx)).1,mem_singleton_iff] at hycc
    exact hycc.symm
  · intro q hq
    have hproper : Gᶜ ≠ univ := by
      intro he
      have hi : OnePoint.infty ∈ Gᶜ := he.symm ▸ mem_univ _
      exact hi hinf
    obtain ⟨p,hp,hpf⟩ := component_meets_frontier hG.1.isClosed_compl hproper
      (show q ∈ Gᶜ from fun h => hq (hGO h))
    have hpq : p = q := mem_singleton_iff.mp ((hsingle q hq).1 ▸ hp)
    simpa only [frontier_compl,hpq] using hpf
 theorem indexed_cover_residual_removable
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G))
    {O : Set Sphere} (hO : IsOpen O) (hGO : G ⊆ O)
    (hcover : ∀ j : D.IndexedMatchedPair, j.val.1 ⊆ O) :
    IsConformallyRemovable Oᶜ := by
  obtain ⟨hK,_,hsub,_⟩ := D.indexed_cover_residual_dust hG hinf hf hG' hinf' hO hGO hcover
  exact hrem.of_isCompact_subset hK hsub
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedIndexedNeighborhood ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
 theorem MatchedRoundDisks.connected_neighborhood (E : D.MatchedRoundDisks)
    (j : D.IndexedMatchedPair) {V : Set ℂ} (hV : IsOpen V)
    (hKV : closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ V) :
    ∃ W : Set ℂ, IsOpen W ∧ IsConnected W ∧ W ⊆ V ∧
      closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ W ∧
      (W ∩ {z : ℂ | (z : Sphere) ∈ G}).Nonempty := by
  let K := closedBall (E.sourceCenter j) (E.sourceRadius j)
  let W := connectedComponentIn V (E.sourceCenter j)
  have hcK : E.sourceCenter j ∈ K := mem_closedBall_self (E.source_nonneg j)
  have hcV : E.sourceCenter j ∈ V := hKV hcK
  have hKW : K ⊆ W := (isConnected_closedBall (E.source_nonneg j)).isPreconnected.subset_connectedComponentIn hcK hKV
  have hWopen : IsOpen W := hV.connectedComponentIn
  have hWconn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hcV
  refine ⟨W,hWopen,hWconn,connectedComponentIn_subset _ _,hKW,?_⟩
  by_contra hnone
  have havoid : ((↑) : ℂ → Sphere) '' W ⊆ Gᶜ := by
    rintro _ ⟨z,hz,rfl⟩ hzg
    exact hnone ⟨z,hz,hzg⟩
  have hcim : (E.sourceCenter j : Sphere) ∈ ((↑) : ℂ → Sphere) '' W :=
    mem_image_of_mem _ (mem_connectedComponentIn hcV)
  have him := (hWconn.isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn hcim havoid
  have hceq : connectedComponentIn Gᶜ (E.sourceCenter j : Sphere) = j.val.1 :=
    (j.property.1.1.eq_component_of_mem (E.source_center_mem j)).symm
  have hWK : W ⊆ K := by
    intro z hz
    have h := him (mem_image_of_mem _ hz)
    rw [hceq,E.source_eq,OnePoint.coe_injective.mem_set_image] at h
    exact h
  have he : K = W := Subset.antisymm hKW hWK
  have hKopen : IsOpen K := he ▸ hWopen
  exact (isCompact_closedBall (E.sourceCenter j) (E.sourceRadius j)).ne_univ
    ((show IsClopen K from ⟨isClosed_closedBall,hKopen⟩).eq_univ ⟨_,hcK⟩)
 theorem connected_indexed_union {ι : Type*} (hG : IsConnected G)
    (hinf : OnePoint.infty ∈ G) {W : ι → Set ℂ}
    (hW : ∀ j, IsConnected (W j))
    (hmeet : ∀ j, (W j ∩ {z : ℂ | (z : Sphere) ∈ G}).Nonempty) :
    IsConnected (G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j) := by
  let O := G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j
  refine ⟨⟨OnePoint.infty,Or.inl hinf⟩,isPreconnected_of_forall OnePoint.infty ?_⟩
  intro y hy
  rcases hy with hy | hy
  · exact ⟨G,subset_union_left,hinf,hy,hG.isPreconnected⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have him := (hW j).image _ OnePoint.continuous_coe.continuousOn
    have hmeet : (G ∩ ((↑) : ℂ → Sphere) '' W j).Nonempty := by
      obtain ⟨z,hz,hzg⟩ := hmeet j
      exact ⟨(z : Sphere),hzg,mem_image_of_mem _ hz⟩
    refine ⟨G ∪ ((↑) : ℂ → Sphere) '' W j,?_,Or.inl hinf,Or.inr hj,(hG.union hmeet him).isPreconnected⟩
    exact union_subset subset_union_left (fun z hz => Or.inr (mem_iUnion.mpr ⟨j,hz⟩))
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedMaskDomain ===
section
open Set Function Filter Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.exists_mask_domain (E : D.MatchedRoundDisks)
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G))
    {φ : Sphere → ℝ} (hφ : Continuous φ) {L : ℝ≥0}
    (hL : LipschitzWith L (fun z : ℂ => φ (z : Sphere)))
    (m : ℕ) {cutoff : ℕ → ℂ → ℝ} (hc : ∀ n z, cutoff n z ∈ Icc (0:ℝ) 1)
    (hcc : ∀ n, Continuous (cutoff n))
    (hzero : ∀ n z, ‖z-E.traceCenter n‖ ≤
      traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n → cutoff n z = 0)
    (hout : ∀ n z, traceBalloonRadius E.traceRadius m n ≤ ‖z-E.traceCenter n‖ → cutoff n z = 1) :
    ∃ W : D.IndexedMatchedPair → Set ℂ,
      (∀ j, IsOpen (W j)) ∧
      (∀ j, closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ W j) ∧
      (∀ j z, z ∈ W j → cutoff (Encodable.encode j) z = 0 ∧
        φ (D.selectedTarget hG.1 hf (z : Sphere)) ∈ E.traceInterval hG.1 hf φ L (Encodable.encode j)) ∧
      IsOpen (G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j) ∧
      IsConnected (G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j) ∧
      IsTotallyDisconnected (G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j)ᶜ ∧
      IsConformallyRemovable (G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j)ᶜ := by
  have hlocal (j : D.IndexedMatchedPair) : ∃ W : Set ℂ,
      IsOpen W ∧ IsConnected W ∧ closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ W ∧
      (W ∩ {z : ℂ | (z : Sphere) ∈ G}).Nonempty ∧
      ∀ z ∈ W, cutoff (Encodable.encode j) z = 0 ∧
        φ (D.selectedTarget hG.1 hf (z : Sphere)) ∈ E.traceInterval hG.1 hf φ L (Encodable.encode j) := by
    obtain ⟨V,hV,hKV,_,hv⟩ := E.mask_indexed_neighborhood hG.1 hf hφ hL m hc hcc hzero hout 0 j
    obtain ⟨W,hW,hWc,hWV,hKW,hm⟩ := E.connected_neighborhood j hV hKV
    exact ⟨W,hW,hWc,hKW,hm,fun z hz => hv z (hWV hz)⟩
  choose W hW hWc hKW hm hp using hlocal
  let O := G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j
  have hO : IsOpen O := hG.1.union (isOpen_iUnion (fun j => OnePoint.isOpen_image_coe.mpr (hW j)))
  have hcover (j : D.IndexedMatchedPair) : j.val.1 ⊆ O := by
    rw [E.source_eq]
    rintro _ ⟨z,hz,rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ (hKW j hz)⟩)
  have hdust := D.indexed_cover_residual_dust hG hinf hf hG' hinf' hO subset_union_left hcover
  exact ⟨W,hW,hKW,hp,hO,connected_indexed_union hG.2.1 hinf hWc hm,hdust.2.1,
    hrem.of_isCompact_subset hdust.1 hdust.2.2.1⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityContraction ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev ComplexPlaneL2 := Lp ℂ 2 (volume : Measure EuclideanPlane)
 public def conductivityProduct (q : EuclideanPlane → ℝ)
    (hq : AEStronglyMeasurable q volume) (k : ℝ≥0)
    (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) (f : ComplexPlaneL2) : ComplexPlaneL2 :=
  ((Lp.memLp f).of_le_mul (c := (k : ℝ)) (hq.smul (Lp.aestronglyMeasurable f))
    (by filter_upwards [hb] with x hx
        change ‖q x • f x‖ ≤ (k : ℝ) * ‖f x‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))).toLp (fun x => q x • f x)
 theorem conductivityProduct_coe (q : EuclideanPlane → ℝ)
    (hq : AEStronglyMeasurable q volume) (k : ℝ≥0)
    (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) (f : ComplexPlaneL2) :
    conductivityProduct q hq k hb f =ᵐ[volume] fun x => q x • f x :=
  MemLp.coeFn_toLp _
 public def conductivityConj (f : ComplexPlaneL2) : ComplexPlaneL2 :=
  Complex.conjCLE.toContinuousLinearMap.compLp f
 theorem conductivityConj_coe (f : ComplexPlaneL2) :
    conductivityConj f =ᵐ[volume] fun x => star (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f
 public def conductivitySource (q : EuclideanPlane → ℝ) (hq : MemLp q 2 volume) : ComplexPlaneL2 :=
  (hq.ofReal : MemLp (fun x => (q x : ℂ)) 2 volume).toLp (fun x => (q x : ℂ))
 theorem conductivitySource_coe (q : EuclideanPlane → ℝ) (hq : MemLp q 2 volume) :
    conductivitySource q hq =ᵐ[volume] fun x => (q x : ℂ) :=
  MemLp.coeFn_toLp _
 public def conductivityIteration (q : EuclideanPlane → ℝ) (hq : MemLp q 2 volume)
    (k : ℝ≥0) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k)
    (S : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2) (f : ComplexPlaneL2) : ComplexPlaneL2 :=
  conductivitySource q hq +
    conductivityProduct q hq.aestronglyMeasurable k hb (conductivityConj (S f))
 theorem conductivityIteration_coe (q : EuclideanPlane → ℝ) (hq : MemLp q 2 volume)
    (k : ℝ≥0) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k)
    (S : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2) (f : ComplexPlaneL2) :
    conductivityIteration q hq k hb S f =ᵐ[volume]
      fun x => (q x : ℂ) * star (1 + S f x) := by
  filter_upwards [Lp.coeFn_add (conductivitySource q hq)
      (conductivityProduct q hq.aestronglyMeasurable k hb (conductivityConj (S f))),
    conductivitySource_coe q hq,
    conductivityProduct_coe q hq.aestronglyMeasurable k hb (conductivityConj (S f)),
    conductivityConj_coe (S f)] with x hx hq' hp hc
  rw [conductivityIteration, hx, Pi.add_apply, hq', hp, hc]
  simp only [Complex.real_smul, star_add, star_one]
  ring
 theorem conductivityIteration_contracting (q : EuclideanPlane → ℝ) (hq : MemLp q 2 volume)
    (k : ℝ≥0) (hk : k < 1) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k)
    (S : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2) (hS : ∀ f, ‖S f‖ ≤ ‖f‖) :
    ContractingWith k (conductivityIteration q hq k hb S) := by
  refine ⟨hk, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have he : ‖conductivityIteration q hq k hb S f - conductivityIteration q hq k hb S g‖ ≤
      (k : ℝ) * ‖S (f - g)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [conductivityIteration_coe q hq k hb S f,
      conductivityIteration_coe q hq k hb S g,
      Lp.coeFn_sub (conductivityIteration q hq k hb S f) (conductivityIteration q hq k hb S g),
      Lp.coeFn_sub (S f) (S g), hb] with x hf hg hd hs hqx
    rw [Pi.sub_apply, hf, hg] at hd
    rw [hd, map_sub S, hs]
    have ha : (q x : ℂ) * star (1 + S f x) - (q x : ℂ) * star (1 + S g x) =
        (q x : ℂ) * star (S f x - S g x) := by
      simp only [star_add, star_sub, star_one]
      ring
    rw [ha, norm_mul, norm_star, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right hqx (norm_nonneg _)
  exact he.trans (mul_le_mul_of_nonneg_left (hS (f - g)) k.2)
 theorem exists_conductivity_density (q : EuclideanPlane → ℝ) (hq : MemLp q 2 volume)
    (k : ℝ≥0) (hk : k < 1) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k)
    (S : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2) (hS : ∀ f, ‖S f‖ ≤ ‖f‖) :
    ∃ g : ComplexPlaneL2,
      (∀ᵐ x ∂volume, g x = (q x : ℂ) * star (1 + S g x)) ∧
      ‖g‖ ≤ ‖conductivitySource q hq‖ / (1 - (k : ℝ)) := by
  let A := conductivityIteration q hq k hb S
  have hA : ContractingWith k A := conductivityIteration_contracting q hq k hk hb S hS
  let g := hA.fixedPoint A
  have hg : A g = g := hA.fixedPoint_isFixedPt
  refine ⟨g, ?_, ?_⟩
  · have hh := conductivityIteration_coe q hq k hb S g
    change conductivityIteration q hq k hb S g = g at hg
    rw [hg] at hh
    exact hh
  · have h := hA.dist_fixedPoint_le (0 : ComplexPlaneL2)
    have hz : A 0 = conductivitySource q hq := by
      apply Lp.ext
      filter_upwards [conductivityIteration_coe q hq k hb S 0,
        conductivitySource_coe q hq, Lp.coeFn_zero ℂ 2 (volume : Measure EuclideanPlane)] with x hx hq' h0
      rw [hx, map_zero, h0, Pi.zero_apply, add_zero, star_one, mul_one, hq']
    simpa only [g, dist_zero_left, hz] using h
 theorem conductivity_density_support {q : EuclideanPlane → ℝ}
    {S : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2} {g : ComplexPlaneL2}
    (hg : ∀ᵐ x ∂volume, g x = (q x : ℂ) * star (1 + S g x))
    {F : Set EuclideanPlane} (hq : ∀ x ∉ F, q x = 0) :
    ∀ᵐ x ∂volume, x ∉ F → g x = 0 := by
  filter_upwards [hg] with x hx hF
  rw [hx, hq x hF, Complex.ofReal_zero, zero_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityAlgebra ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def planarDz (aX aY vX vY : ℝ) : ℂ :=
  ((aX + vY) / 2 : ℝ) + ((vX - aY) / 2 : ℝ) * Complex.I
 public def planarDbar (aX aY vX vY : ℝ) : ℂ :=
  ((aX - vY) / 2 : ℝ) + ((vX + aY) / 2 : ℝ) * Complex.I
 theorem conductivity_system_iff {k aX aY vX vY : ℝ} (hk : 0 ≤ k) :
    planarDbar aX aY vX vY = ((k - 1) / (k + 1) : ℝ) • star (planarDz aX aY vX vY) ↔
      aX = k * vY ∧ aY = -k * vX := by
  have hd : k + 1 ≠ 0 := by linarith
  have dzr (a b c d : ℝ) : (planarDz a b c d).re = (a + d) / 2 := by
    simp [planarDz]
  have dzi (a b c d : ℝ) : (planarDz a b c d).im = (c - b) / 2 := by
    simp [planarDz]
  have dbr (a b c d : ℝ) : (planarDbar a b c d).re = (a - d) / 2 := by
    simp [planarDbar]
  have dbi (a b c d : ℝ) : (planarDbar a b c d).im = (c + b) / 2 := by
    simp [planarDbar]
  have sr (q : ℝ) (z : ℂ) : (q • star z).re = q * z.re := by
    simp only [Complex.smul_re, Complex.star_def, Complex.conj_re, smul_eq_mul]
  have si (q : ℝ) (z : ℂ) : (q • star z).im = -(q * z.im) := by
    simp only [Complex.smul_im, Complex.star_def, Complex.conj_im, smul_eq_mul, mul_neg]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [dbr, sr, dzr] at hr
    rw [dbi, si, dzi] at hi
    field_simp at hr hi
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    apply Complex.ext
    · rw [dbr, sr, dzr]
      field_simp
    · rw [dbi, si, dzi]
      field_simp
      ring
 theorem conductivity_jacobian {k aX aY vX vY : ℝ}
    (hx : aX = k * vY) (hy : aY = -k * vX) :
    aX * vY - aY * vX = k * (vX ^ 2 + vY ^ 2) := by
  rw [hx, hy]
  ring
 theorem conductivity_energy_identity {k aX aY vX vY : ℝ}
    (hx : aX = k * vY) (hy : aY = -k * vX) :
    vX ^ 2 + (vY - 1) ^ 2 + (k - 1) * (vX ^ 2 + vY ^ 2) =
      (aX * vY - aY * vX) - 2 * vY + 1 := by
  rw [conductivity_jacobian hx hy]
  ring
 theorem conductivity_dz_formula {k aX aY vX vY : ℝ}
    (hx : aX = k * vY) (hy : aY = -k * vX) :
    planarDz aX aY vX vY = ((k + 1) / 2 : ℝ) * ((vY : ℂ) + (vX : ℂ) * Complex.I) := by
  rw [hx, hy]
  apply Complex.ext <;> simp [planarDz] <;> ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityCoefficient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public def conductivityRatio (n : ℕ) (hn : 1 ≤ n) : ℝ≥0 :=
  ⟨((n : ℝ) - 1) / ((n : ℝ) + 1), div_nonneg (by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) (by positivity)⟩
public def conductivityCoefficient (F : Set EuclideanPlane) (n : ℕ) (x : EuclideanPlane) : ℝ :=
  F.indicator (fun _ => ((n : ℝ) - 1) / ((n : ℝ) + 1)) x
 theorem conductivityRatio_lt_one (n : ℕ) (hn : 1 ≤ n) : conductivityRatio n hn < 1 := by
  change ((n : ℝ) - 1) / ((n : ℝ) + 1) < 1
  apply (div_lt_one (by positivity)).mpr
  linarith
 theorem conductivityCoefficient_memLp {F : Set EuclideanPlane} (hF : IsCompact F) (n : ℕ) :
    MemLp (conductivityCoefficient F n) 2 volume :=
  memLp_indicator_const 2 hF.measurableSet _ (Or.inr hF.measure_lt_top.ne)
 theorem conductivityCoefficient_bound (F : Set EuclideanPlane) (n : ℕ) (hn : 1 ≤ n) :
    ∀ x, ‖conductivityCoefficient F n x‖ ≤ conductivityRatio n hn := by
  intro x
  by_cases hx : x ∈ F
  · simp only [conductivityCoefficient, indicator_of_mem hx, Real.norm_eq_abs]
    exact le_of_eq (abs_of_nonneg (conductivityRatio n hn).2)
  · simp only [conductivityCoefficient, indicator_of_notMem hx, norm_zero]
    exact (conductivityRatio n hn).2
 theorem exists_compact_conductivity_density {F : Set EuclideanPlane} (hF : IsCompact F)
    (n : ℕ) (hn : 1 ≤ n) (S : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2)
    (hS : ∀ f, ‖S f‖ ≤ ‖f‖) :
    ∃ g : ComplexPlaneL2,
      (∀ᵐ x ∂volume, g x = (conductivityCoefficient F n x : ℂ) * star (1 + S g x)) ∧
      (∀ᵐ x ∂volume, x ∉ F → g x = 0) := by
  obtain ⟨g, hg, _⟩ := exists_conductivity_density (conductivityCoefficient F n)
    (conductivityCoefficient_memLp hF n) (conductivityRatio n hn)
    (conductivityRatio_lt_one n hn)
    (Eventually.of_forall (conductivityCoefficient_bound F n hn)) S hS
  exact ⟨g, hg, conductivity_density_support hg (fun x hx => indicator_of_notMem hx _)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevRepresentative ===
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
omit [NeZero d] in
 theorem HasWeakPartialDeriv.congr_ae {i : Fin d} {f f' g g' : (EuclideanSpace ℝ (Fin d)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasWeakPartialDeriv i g f U)
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g') :
    HasWeakPartialDeriv i g' f' U := by
  intro φ hφ hs hsub
  have he := h φ hφ hs hsub
  calc
    _ = ∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
    _ = -(∫ x in U, g x * φ x) := he
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
omit [NeZero d] in
 theorem MemW1p.congr_ae {p : ℝ≥0∞} {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : MemW1p p f U) (he : f =ᵐ[volume.restrict U] g) : MemW1p p g U := by
  refine ⟨h.1.ae_eq he, ?_⟩
  intro i
  obtain ⟨G, hG, hw⟩ := h.2 i
  exact ⟨G, hG, hw.congr_ae he (Filter.EventuallyEq.rfl)⟩
 public def MemW1pWitness.congr_ae {p : ℝ≥0∞} {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : MemW1pWitness p f U) (he : f =ᵐ[volume.restrict U] g) :
    MemW1pWitness p g U where
  memLp := h.memLp.ae_eq he
  weakGrad := h.weakGrad
  weakGrad_component_memLp := h.weakGrad_component_memLp
  isWeakGrad i := (h.isWeakGrad i).congr_ae he Filter.EventuallyEq.rfl
end DeGiorgi
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPlaneSobolev ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem integrable_plane_mul_of_continuousOn
    {U : Set EuclideanPlane} (hU : IsOpen U) {f φ : EuclideanPlane → ℝ}
    (hf : ContinuousOn f U) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) : Integrable (fun x => f x * φ x) :=
  ((hf.mul hφ.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans hsub)).integrable_of_hasCompactSupport hs.mul_left
 theorem weakPartial_of_smooth_on
    {U : Set EuclideanPlane} (hU : IsOpen U) {f : EuclideanPlane → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) f U := by
  intro φ hφ hs hsub
  let v : EuclideanPlane := EuclideanSpace.single i 1
  have hdf : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_plane_mul_of_continuousOn hU hdf hφ.continuous hs hsub)
    (integrable_plane_mul_of_continuousOn hU hf.continuousOn hdφ
      (hs.fderiv_apply (𝕜 := ℝ) v) ((tsupport_fderiv_apply_subset ℝ v).trans hsub))
    (integrable_plane_mul_of_continuousOn hU hf.continuousOn hφ.continuous hs hsub)
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by norm_num))
    (fun x _ => hφ.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hn : x ∉ tsupport (fun y => fderiv ℝ φ y v) :=
      fun h => hx (hsub ((tsupport_fderiv_apply_subset ℝ v) h))
    rw [image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v) hn, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), mul_zero])]
  exact he
 public def smoothPlaneSobolevWitness
    {U : Set EuclideanPlane} (hU : IsOpen U) {f : EuclideanPlane → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hL : MemLp f 2 (volume.restrict U))
    (hD : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1))
      2 (volume.restrict U)) : DeGiorgi.MemW1pWitness 2 f U where
  memLp := hL
  weakGrad := fun x => WithLp.toLp 2 (fun i => fderiv ℝ f x (EuclideanSpace.single i 1))
  weakGrad_component_memLp := hD
  isWeakGrad := weakPartial_of_smooth_on hU hf
end CircleDomainRigidity
namespace DeGiorgi
 public def MemW1pWitness.sub
    {U : Set CircleDomainRigidity.EuclideanPlane} {u v : CircleDomainRigidity.EuclideanPlane → ℝ}
    (hu : MemW1pWitness 2 u U) (hv : MemW1pWitness 2 v U) :
    MemW1pWitness 2 (fun x => u x - v x) U :=
  (hu.add (hv.smul (-1))).congr_ae (Eventually.of_forall fun x => by ring)
end DeGiorgi
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalRealBeltrami ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public structure PlaneLocalWeakComplex (f : EuclideanPlane → ℂ) where
  realGradient : EuclideanPlane → EuclideanPlane
  imagGradient : EuclideanPlane → EuclideanPlane
  real_weak : DeGiorgi.HasWeakGrad realGradient (fun x => (f x).re) univ
  imag_weak : DeGiorgi.HasWeakGrad imagGradient (fun x => (f x).im) univ
  real_memLp : ∀ R i, MemLp (fun x => realGradient x i) 2
    (volume.restrict (Metric.ball 0 R))
  imag_memLp : ∀ R i, MemLp (fun x => imagGradient x i) 2
    (volume.restrict (Metric.ball 0 R))
 public def PrincipalRealBeltrami : Prop :=
  ∀ (q : EuclideanPlane → ℝ), AEStronglyMeasurable q volume →
    (∃ K : Set EuclideanPlane, IsCompact K ∧ ∀ x ∉ K, q x = 0) →
    ∀ k : ℝ≥0, k < 1 → (∀ᵐ x ∂volume, ‖q x‖ ≤ k) →
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))),
      Tendsto (fun z => φ z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀ᵐ x ∂volume,
        planarDbar (D.realGradient x 0) (D.realGradient x 1)
          (D.imagGradient x 0) (D.imagGradient x 1) =
        q x • star (planarDz (D.realGradient x 0) (D.realGradient x 1)
          (D.imagGradient x 0) (D.imagGradient x 1))
 public def conductivityValue (F : Set EuclideanPlane) (n : ℕ) (x : EuclideanPlane) : ℝ := by
  classical
  exact if x ∈ F then (n : ℝ) else 1
 theorem conductivityCoefficient_ratio (F : Set EuclideanPlane) (n : ℕ) (x : EuclideanPlane) :
    conductivityCoefficient F n x =
      (conductivityValue F n x - 1) / (conductivityValue F n x + 1) := by
  classical
  by_cases hx : x ∈ F <;> simp [conductivityCoefficient, conductivityValue, hx]
 theorem exists_principal_conductivity_coordinate (hprincipal : PrincipalRealBeltrami)
    {F : Set EuclideanPlane} (hF : IsCompact F) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))),
      Tendsto (fun z => φ z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0 := by
  obtain ⟨φ, D, ht, he⟩ := hprincipal (conductivityCoefficient F n)
    (conductivityCoefficient_memLp hF n).aestronglyMeasurable
    ⟨F, hF, fun x hx => indicator_of_notMem hx _⟩
    (conductivityRatio n hn) (conductivityRatio_lt_one n hn)
    (Eventually.of_forall (conductivityCoefficient_bound F n hn))
  refine ⟨φ, D, ht, ?_⟩
  filter_upwards [he] with x hx
  have hk : 0 ≤ conductivityValue F n x := by
    classical
    unfold conductivityValue
    split <;> positivity
  apply (conductivity_system_iff hk).mp
  rwa [conductivityCoefficient_ratio] at hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalComplexWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakPartial_restrict_from_univ
    {f g : EuclideanPlane → ℝ} {i : Fin 2}
    (h : DeGiorgi.HasWeakPartialDeriv i g f univ) (U : Set EuclideanPlane) :
    DeGiorgi.HasWeakPartialDeriv i g f U := by
  intro φ hφ hs hsub
  have hh := h φ hφ hs (subset_univ _)
  simp only [Measure.restrict_univ] at hh
  have hf : ∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
      (fun hd => hx (hsub (tsupport_fderiv_apply_subset ℝ _ hd))), mul_zero]
  have hg : ∫ x in U, g x * φ x = ∫ x, g x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsub ht)), mul_zero]
  rw [hf, hg]
  exact hh
 theorem continuous_memLp_ball {f : EuclideanPlane → ℝ} (hf : Continuous f) (R : ℝ) :
    MemLp f 2 (volume.restrict (Metric.ball 0 R)) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanPlane) R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanPlane) R).bddAbove_image hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable.restrict B
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hB ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
namespace PlaneLocalWeakComplex
 public def realWitness {f : EuclideanPlane → ℂ} (D : PlaneLocalWeakComplex f)
    (hf : Continuous f) (R : ℝ) :
    DeGiorgi.MemW1pWitness 2 (fun x => (f x).re) (Metric.ball 0 R) where
  memLp := continuous_memLp_ball (Complex.continuous_re.comp hf) R
  weakGrad := D.realGradient
  weakGrad_component_memLp := D.real_memLp R
  isWeakGrad := fun i => weakPartial_restrict_from_univ (D.real_weak i) _
 public def imagWitness {f : EuclideanPlane → ℂ} (D : PlaneLocalWeakComplex f)
    (hf : Continuous f) (R : ℝ) :
    DeGiorgi.MemW1pWitness 2 (fun x => (f x).im) (Metric.ball 0 R) where
  memLp := continuous_memLp_ball (Complex.continuous_im.comp hf) R
  weakGrad := D.imagGradient
  weakGrad_component_memLp := D.imag_memLp R
  isWeakGrad := fun i => weakPartial_restrict_from_univ (D.imag_weak i) _
end PlaneLocalWeakComplex
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityLocalEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace PlaneLocalWeakComplex
 theorem conductivity_local_energy_balance {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) (R : ℝ) {F : Set EuclideanPlane}
    (hF : MeasurableSet F) (n : ℕ)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) :
    (∫ x in Metric.ball 0 R,
      (D.imagGradient x 0) ^ 2 + (D.imagGradient x 1 - 1) ^ 2) +
      ((n : ℝ) - 1) * (∫ x in Metric.ball 0 R ∩ F,
        (D.imagGradient x 0) ^ 2 + (D.imagGradient x 1) ^ 2) =
    (∫ x in Metric.ball 0 R,
      D.realGradient x 0 * D.imagGradient x 1 - D.realGradient x 1 * D.imagGradient x 0) -
      2 * (∫ x in Metric.ball 0 R, D.imagGradient x 1) +
      (volume (Metric.ball (0 : EuclideanPlane) R)).toReal := by
  classical
  let B : Set EuclideanPlane := Metric.ball 0 R
  let μ := volume.restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let E : EuclideanPlane → ℝ := fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2
  let H : EuclideanPlane → ℝ := fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2
  let J : EuclideanPlane → ℝ := fun x =>
    D.realGradient x 0 * D.imagGradient x 1 - D.realGradient x 1 * D.imagGradient x 0
  have hE : Integrable E μ := (D.imag_memLp R 0).integrable_sq.add
    (D.imag_memLp R 1).integrable_sq
  have hH : Integrable H μ := (D.imag_memLp R 0).integrable_sq.add
    ((D.imag_memLp R 1).sub (memLp_const 1)).integrable_sq
  have hI : Integrable (F.indicator E) μ := hE.indicator hF
  have hv : Integrable (fun x => D.imagGradient x 1) μ :=
    (D.imag_memLp R 1).integrable (by norm_num)
  have he : J =ᵐ[μ] fun x => H x + ((n : ℝ)-1) * F.indicator E x +
      2 * D.imagGradient x 1 - 1 := by
    filter_upwards [ae_restrict_of_ae hsys] with x hx
    have hh := conductivity_energy_identity hx.1 hx.2
    have ht : (conductivityValue F n x - 1) * E x = ((n : ℝ)-1) * F.indicator E x := by
      by_cases hxF : x ∈ F <;> simp [conductivityValue, hxF]
    change H x + (conductivityValue F n x - 1) * E x = J x - 2 * D.imagGradient x 1 + 1 at hh
    rw [ht] at hh
    linarith
  have hJI : (∫ x, J x ∂μ) = (∫ x, H x ∂μ) + ((n : ℝ)-1) *
      (∫ x, F.indicator E x ∂μ) + 2 * (∫ x, D.imagGradient x 1 ∂μ) -
      (volume B).toReal := by
    have hsum₁ : Integrable (fun x => H x + ((n : ℝ)-1) * F.indicator E x) μ :=
      hH.add (hI.const_mul ((n : ℝ)-1))
    have hsum₂ : Integrable (fun x => H x + ((n : ℝ)-1) * F.indicator E x +
        2 * D.imagGradient x 1) μ := hsum₁.add (hv.const_mul 2)
    rw [integral_congr_ae he, integral_sub hsum₂ (integrable_const 1),
      integral_add hsum₁ (hv.const_mul 2),
      integral_add hH (hI.const_mul ((n : ℝ)-1)), integral_const_mul, integral_const_mul]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, μ, Measure.restrict_apply_univ]
  have hIeq : (∫ x, F.indicator E x ∂μ) = ∫ x in B ∩ F, E x := by
    rw [integral_indicator hF, Measure.restrict_restrict hF]
    rw [inter_comm]
  change (∫ x, H x ∂μ) + ((n : ℝ)-1) * (∫ x in B ∩ F, E x) =
    (∫ x, J x ∂μ) - 2 * (∫ x, D.imagGradient x 1 ∂μ) + (volume B).toReal
  rw [hJI, hIeq]
  ring
end PlaneLocalWeakComplex
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityGlobalEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace PlaneLocalWeakComplex
 theorem imag_energy_integrableOn_compact {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) {F : Set EuclideanPlane} (hF : IsCompact F) :
    IntegrableOn (fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2) F := by
  obtain ⟨R, hR⟩ := hF.isBounded.subset_ball 0
  have hh : IntegrableOn (fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2)
      (Metric.ball 0 R) := (D.imag_memLp R 0).integrable_sq.add (D.imag_memLp R 1).integrable_sq
  exact hh.mono_set hR
 theorem conductivity_global_energy {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) {F : Set EuclideanPlane} (hF : IsCompact F)
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0)
    (harea : Tendsto (fun R : ℝ =>
      (∫ x in Metric.ball 0 R,
        D.realGradient x 0 * D.imagGradient x 1 - D.realGradient x 1 * D.imagGradient x 0) -
        (volume (Metric.ball (0 : EuclideanPlane) R)).toReal) atTop (𝓝 0))
    (hflux : Tendsto (fun R : ℝ =>
      (∫ x in Metric.ball 0 R, D.imagGradient x 1) -
        (volume (Metric.ball (0 : EuclideanPlane) R)).toReal) atTop (𝓝 (-Real.pi * c))) :
    Integrable (fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) ∧
    (∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) +
      ((n : ℝ)-1) * (∫ x in F, (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2) =
        2 * Real.pi * c := by
  classical
  let H : EuclideanPlane → ℝ := fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2
  let E : EuclideanPlane → ℝ := fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2
  let A : EuclideanPlane → ℝ := fun x => H x + ((n : ℝ)-1) * F.indicator E x
  have hEF : IntegrableOn E F := D.imag_energy_integrableOn_compact hF
  have hI : Integrable (F.indicator E) := (integrable_indicator_iff hF.measurableSet).mpr hEF
  have hH (R : ℝ) : IntegrableOn H (Metric.ball 0 R) := by
    let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanPlane) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (D.imag_memLp R 0).integrable_sq.add
      ((D.imag_memLp R 1).sub (memLp_const 1)).integrable_sq
  have hA (R : ℝ) : IntegrableOn A (Metric.ball 0 R) :=
    (hH R).add ((hI.restrict).const_mul _)
  have hAn : ∀ x, 0 ≤ A x := by
    intro x
    have hi : 0 ≤ F.indicator E x := indicator_nonneg (fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) x
    have hc : 0 ≤ (n : ℝ)-1 := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hc hi)
  have heq (R : ℝ) : (∫ x in Metric.ball 0 R, A x) =
      ((∫ x in Metric.ball 0 R,
        D.realGradient x 0 * D.imagGradient x 1 - D.realGradient x 1 * D.imagGradient x 0) -
        (volume (Metric.ball (0 : EuclideanPlane) R)).toReal) -
      2 * ((∫ x in Metric.ball 0 R, D.imagGradient x 1) -
        (volume (Metric.ball (0 : EuclideanPlane) R)).toReal) := by
    have hh := D.conductivity_local_energy_balance R hF.measurableSet n hsys
    change (∫ x in Metric.ball 0 R, H x) + ((n : ℝ)-1) * (∫ x in Metric.ball 0 R ∩ F, E x) = _ at hh
    change (∫ x in Metric.ball 0 R, H x + ((n : ℝ)-1) * F.indicator E x) = _
    rw [integral_add (hH R) ((hI.restrict).const_mul _), integral_const_mul,
      integral_indicator hF.measurableSet, Measure.restrict_restrict hF.measurableSet, inter_comm F]
    linarith [hh]
  have ht : Tendsto (fun R : ℝ => ∫ x in Metric.ball 0 R, A x) atTop
      (𝓝 (2 * Real.pi * c)) := by
    have hh := harea.sub (hflux.const_mul 2)
    simp only [zero_sub] at hh
    convert hh using 1
    · funext R
      exact heq R
    · congr 1
      ring
  have hcover : AECover volume atTop (fun R : ℝ => Metric.ball (0 : EuclideanPlane) R) :=
    aecover_ball tendsto_id
  have hAI : Integrable A := hcover.integrable_of_integral_tendsto_of_nonneg_ae
    (2 * Real.pi * c) hA (Eventually.of_forall hAn) ht
  have htotal : (∫ x, A x) = 2 * Real.pi * c := hcover.integral_eq_of_tendsto _ hAI ht
  have hHI : Integrable H := by
    have hh := hAI.sub (hI.const_mul ((n : ℝ)-1))
    convert hh using 1
    funext x
    change H x = (H x + ((n : ℝ)-1) * F.indicator E x) - ((n : ℝ)-1) * F.indicator E x
    ring
  refine ⟨hHI, ?_⟩
  change (∫ x, H x) + ((n : ℝ)-1) * (∫ x in F, E x) = _
  rw [show (∫ x in F, E x) = ∫ x, F.indicator E x from (integral_indicator hF.measurableSet).symm]
  rw [← integral_const_mul, ← integral_add hHI (hI.const_mul _)]
  exact htotal
end PlaneLocalWeakComplex
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityEnergyBounds ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace PlaneLocalWeakComplex
 theorem conductivity_energy_bounds {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) {F : Set EuclideanPlane}
    {n : ℕ} (hn : 2 ≤ n) {c d : ℝ} (hcd : c ≤ d)
    (heq : (∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) +
      ((n : ℝ)-1) * (∫ x in F, (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2) =
        2 * Real.pi * c) :
    (∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) ≤ 2 * Real.pi * d ∧
    (∫ x in F, (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2) ≤
      2 * Real.pi * d / ((n : ℝ)-1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ)-1 := by linarith
  have hH : 0 ≤ ∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2 :=
    integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hE : 0 ≤ ∫ x in F, (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2 :=
    integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hbudget : 2 * Real.pi * c ≤ 2 * Real.pi * d :=
    mul_le_mul_of_nonneg_left hcd (by positivity)
  constructor
  · nlinarith [mul_nonneg hp.le hE]
  · apply (le_div_iff₀ hp).mpr
    nlinarith
 theorem imag_local_energy_le_error {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) (R : ℝ)
    (hH : Integrable (fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2)) :
    (∫ x in Metric.ball 0 R, (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2) ≤
      2 * (∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) +
      2 * (volume (Metric.ball (0 : EuclideanPlane) R)).toReal := by
  let μ := volume.restrict (Metric.ball (0 : EuclideanPlane) R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hE : Integrable (fun x => (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2) μ :=
    (D.imag_memLp R 0).integrable_sq.add (D.imag_memLp R 1).integrable_sq
  have hB : Integrable (fun x => 2 * ((D.imagGradient x 0)^2 +
      (D.imagGradient x 1-1)^2) + 2) μ := (hH.restrict.const_mul 2).add (integrable_const 2)
  have hle : (∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2 ∂μ) ≤
      ∫ x, 2 * ((D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) + 2 ∂μ := by
    apply integral_mono hE hB
    intro x
    nlinarith [sq_nonneg (D.imagGradient x 0), sq_nonneg (D.imagGradient x 1-2)]
  rw [integral_add (hH.restrict.const_mul 2) (integrable_const 2), integral_const_mul,
    integral_const] at hle
  have hmono : (∫ x in Metric.ball 0 R, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2) ≤
      ∫ x, (D.imagGradient x 0)^2 + (D.imagGradient x 1-1)^2 :=
    setIntegral_le_integral hH (Eventually.of_forall (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  simp only [μ, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hle
  nlinarith [hle, hmono]
end PlaneLocalWeakComplex
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MollificationEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem integral_sq_tendsto_of_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {g : X → ℝ}
    (hv : ∀ n, MemLp (v n) 2 μ) (hg : MemLp g 2 μ)
    (hl : Tendsto (fun n => eLpNorm (fun x => v n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, v n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv g hg).mpr hl
  have hn := ht.norm.pow 2
  have he (f : X → ℝ) (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_toReal_sq hf]
  simpa only [he] using hn
 theorem planarMollification_partial_memLp
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u univ)
    (hs : HasCompactSupport u) (n : ℕ) (i : Fin 2) :
    MemLp (fun x => fderiv ℝ (planarMollification u n) x (EuclideanSpace.single i 1))
      2 volume := by
  have hL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.memLp
  exact ((planarMollification_smooth (hL.locallyIntegrable (by norm_num)) n).continuous_fderiv
    (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      ((planarMollification_hasCompactSupport hs n).fderiv_apply (𝕜 := ℝ) _)
 theorem planarMollification_energy_tendsto
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u univ)
    (hs : HasCompactSupport u) (U : Set EuclideanPlane) :
    Tendsto (fun n => ∫ x in U,
      (fderiv ℝ (planarMollification u n) x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ (planarMollification u n) x (EuclideanSpace.single 1 1)) ^ 2)
      atTop (𝓝 (∫ x in U, hu.weakGrad x 0 ^ 2 + hu.weakGrad x 1 ^ 2)) := by
  have hg (i : Fin 2) : MemLp (fun x => hu.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i
  have hl (i : Fin 2) : Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (planarMollification u n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
      2 (volume.restrict U)) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (planarMollification_tendsto_gradient_L2 hu i)
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have ht (i : Fin 2) := integral_sq_tendsto_of_L2
    (fun n => (planarMollification_partial_memLp hu hs n i).restrict U)
    ((hg i).restrict U) (hl i)
  have hh := (ht 0).add (ht 1)
  simpa only [← integral_add ((hg 0).restrict U).integrable_sq ((hg 1).restrict U).integrable_sq,
    ← integral_add ((planarMollification_partial_memLp hu hs _ 0).restrict U).integrable_sq
      ((planarMollification_partial_memLp hu hs _ 1).restrict U).integrable_sq] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundCircleParametrization ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def roundDiskChart (R : ℝ) (hR : 0 < R) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (R : ℂ) (by exact_mod_cast hR.ne')
 theorem roundDiskChart_interior (R : ℝ) (hR : 0 < R) :
    jordanInterior (roundDiskChart R hR) = ball (0 : ℂ) R := by
  have hn : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR]
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball, dist_zero_right]
    change ‖(R : ℂ)*w‖ < R
    rw [norm_mul, hn]
    have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    nlinarith
  · intro hz
    have hz' : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    refine ⟨z/(R : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      change ‖z/(R : ℂ)‖ < 1
      rw [norm_div, hn]
      exact (div_lt_one hR).mpr hz'
    · change (R : ℂ)*(z/(R : ℂ)) = z
      exact mul_div_cancel₀ z hRc
 theorem unitCircleParam_hasDerivAt (R t : ℝ) :
    HasDerivAt (unitCircleParam 0 R)
      (circleMap 0 R (2*Real.pi*t) * Complex.I * (2*Real.pi)) t := by
  change HasDerivAt (fun s : ℝ => circleMap 0 R (2*Real.pi*s)) _ t
  have h0 := (hasDerivAt_circleMap 0 R (2*Real.pi*t)).scomp t
    ((hasDerivAt_id t).const_mul (2*Real.pi))
  have hd : circleMap 0 R (2 * Real.pi * t) * Complex.I * (2 * ↑Real.pi) =
      (2 * Real.pi * 1) • (circleMap 0 R (2 * Real.pi * t) * Complex.I) := by
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_one]; ring
  rw [hd]; exact h0
 theorem unitCircleParam_regular (R : ℝ) (hR : 0 < R) :
    RegularJordanParametrization (roundDiskChart R hR) (unitCircleParam 0 R) := by
  have hp : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  · intro t
    change circleMap 0 R (2*Real.pi*(t+1)) = circleMap 0 R (2*Real.pi*t)
    rw [show 2*Real.pi*(t+1) = 2*Real.pi*t + 2*Real.pi by ring]
    exact periodic_circleMap 0 R _
  · intro a ha b hb heq
    apply (mul_left_cancel₀ hp.ne')
    apply injOn_circleMap_of_abs_sub_le' hR.ne' (a := 0) (b := 2*Real.pi) (by simp)
    · exact ⟨mul_nonneg hp.le ha.1, by nlinarith [ha.2]⟩
    · exact ⟨mul_nonneg hp.le hb.1, by nlinarith [hb.2]⟩
    · exact heq
  · intro t
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    exact mul_ne_zero (mul_ne_zero (circleMap_ne_center hR.ne') Complex.I_ne_zero)
      (by exact_mod_cast hp.ne')
  · rw [roundDiskChart_interior, frontier_ball (0 : ℂ) hR.ne']
    apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      have hm : unitCircleParam 0 R t ∈ range (circleMap 0 R) := ⟨2*Real.pi*t, rfl⟩
      simpa only [range_circleMap, abs_of_pos hR] using hm
    · intro z hz
      have hz' : z ∈ circleMap 0 R '' Ioc 0 (2*Real.pi) := by
        simpa only [image_circleMap_Ioc, abs_of_pos hR] using hz
      obtain ⟨t, ht, rfl⟩ := hz'
      refine ⟨t/(2*Real.pi), ⟨le_of_lt (div_pos ht.1 hp), (div_le_one hp).mpr ht.2⟩, ?_⟩
      change circleMap 0 R (2*Real.pi*(t/(2*Real.pi))) = circleMap 0 R t
      rw [mul_div_cancel₀ t hp.ne']
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundDiskGreen ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem radial_form_unitCircleParam (R : ℝ) :
    planarFormIntegral (fun z => -z.im) (fun z => z.re) (unitCircleParam 0 R) =
      2 * Real.pi * R^2 := by
  have hi (t : ℝ) :
      -(unitCircleParam 0 R t).im * (deriv (unitCircleParam 0 R) t).re +
      (unitCircleParam 0 R t).re * (deriv (unitCircleParam 0 R) t).im = 2*Real.pi*R^2 := by
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    simp only [unitCircleParam, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, sub_zero, add_zero,
      zero_add, circleMap_zero_re, circleMap_zero_im]
    calc
      _ = 2*Real.pi*R^2 * (Real.cos (2*Real.pi*t)^2 + Real.sin (2*Real.pi*t)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
  simp only [planarFormIntegral, hi, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
 theorem round_disk_green (hgreen : UnorientedFiniteCircleGreenFormula)
    (R : ℝ) (hR : 0 < R) (O : Set ℂ) (hO : IsOpen O) (hRO : closedBall (0 : ℂ) R ⊆ O)
    (P Q : ℂ → ℝ) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O) :
    planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ z in ball (0 : ℂ) R, fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I := by
  obtain ⟨e, _he, hg⟩ := hgreen (roundDiskChart R hR) (unitCircleParam 0 R)
    (unitCircleParam_regular R hR)
  have specialize (O : Set ℂ) (hO : IsOpen O) (hsub : closedBall (0 : ℂ) R ⊆ O)
      (P Q : ℂ → ℝ) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O)
      (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O) :
      e * planarFormIntegral P Q (unitCircleParam 0 R) =
        ∫ z in ball (0 : ℂ) R, fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I := by
    simpa only [roundDiskChart_interior, iUnion_of_empty, sdiff_empty, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero] using
      hg 0 Fin.elim0 Fin.elim0 (by intro i; exact Fin.elim0 i)
        (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
        O hO (by simpa only [roundDiskChart_interior, iUnion_of_empty, sdiff_empty,
          closure_ball (0 : ℂ) hR.ne'] using hsub) P Q hP hQ
  have he1 : e = 1 := by
    have hh := specialize univ isOpen_univ (subset_univ _) (fun z => -z.im) (fun z => z.re)
      Complex.imCLM.contDiff.neg.contDiffOn Complex.reCLM.contDiff.contDiffOn
    have hd (z : ℂ) : fderiv ℝ (fun w : ℂ => w.re) z 1 -
        fderiv ℝ (fun w : ℂ => -w.im) z Complex.I = 2 := by
      rw [fderiv_fun_neg]
      change fderiv ℝ Complex.reCLM z 1 - -(fderiv ℝ Complex.imCLM z Complex.I) = 2
      rw [Complex.reCLM.fderiv, Complex.imCLM.fderiv]
      norm_num
    simp_rw [hd] at hh
    rw [radial_form_unitCircleParam, integral_const] at hh
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      real_volume_ball 0 hR.le] at hh
    have hpos : 0 < 2*Real.pi*R^2 := by positivity
    nlinarith
  simpa only [he1, one_mul] using specialize O hO hRO P Q hP hQ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothDiskGreen ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_complex_partial_commute {v : ℂ → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (z p q : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ v w q) z p =
      fderiv ℝ (fun w => fderiv ℝ v w p) z q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    ((hv.contDiffAt.fderiv_right (m := 1) (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num))
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact hv.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) _ _
 theorem smooth_disk_vertical_flux (hgreen : UnorientedFiniteCircleGreenFormula)
    (R : ℝ) (hR : 0 < R) {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    (∫ z in ball (0 : ℂ) R, fderiv ℝ v z Complex.I) =
      planarFormIntegral (fun z => -v z) (fun _ => 0) (unitCircleParam 0 R) := by
  rw [round_disk_green hgreen R hR univ isOpen_univ (subset_univ _)
    _ _ hv.neg.contDiffOn contDiff_const.contDiffOn]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [fderiv_const_apply, fderiv_fun_neg, zero_apply, neg_apply, zero_sub, neg_neg]
 theorem smooth_disk_jacobian (hgreen : UnorientedFiniteCircleGreenFormula)
    (R : ℝ) (hR : 0 < R) {a b : ℂ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    (∫ z in ball (0 : ℂ) R,
      fderiv ℝ a z 1 * fderiv ℝ b z Complex.I -
        fderiv ℝ a z Complex.I * fderiv ℝ b z 1) =
      planarFormIntegral (fun z => a z * fderiv ℝ b z 1)
        (fun z => a z * fderiv ℝ b z Complex.I) (unitCircleParam 0 R) := by
  have hb' (p : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ b z p) :=
    (hb.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  rw [round_disk_green hgreen R hR univ isOpen_univ (subset_univ _)
    _ _ (ha.mul (hb' 1)).contDiffOn (ha.mul (hb' Complex.I)).contDiffOn]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [fderiv_fun_mul (ha.differentiable (by simp)).differentiableAt
      ((hb' Complex.I).differentiable (by simp)).differentiableAt,
    fderiv_fun_mul (ha.differentiable (by simp)).differentiableAt
      ((hb' 1).differentiable (by simp)).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [smooth_complex_partial_commute hb z 1 Complex.I]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalRoundIntegrals ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem complexPlaneCoordinates_norm (x : EuclideanPlane) :
    ‖complexPlaneCoordinates x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [complexPlaneCoordinates_apply, Fin.sum_univ_two]
  ring
 theorem complexPlaneCoordinates_preimage_ball (R : ℝ) :
    complexPlaneCoordinates ⁻¹' ball (0 : ℂ) R = ball (0 : EuclideanPlane) R := by
  ext x
  simp only [mem_preimage, mem_ball, dist_zero_right, complexPlaneCoordinates_norm]
 theorem complexPlaneCoordinates_integral_ball (R : ℝ) (g : ℂ → ℝ) :
    (∫ x in ball (0 : EuclideanPlane) R, g (complexPlaneCoordinates x)) =
      ∫ z in ball (0 : ℂ) R, g z := by
  rw [← complexPlaneCoordinates_preimage_ball]
  exact complexPlaneCoordinates_measurePreserving.setIntegral_preimage_emb
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding g _
 theorem physical_real_volume_ball (R : ℝ) (hR : 0 ≤ R) :
    (volume (ball (0 : EuclideanPlane) R)).toReal = Real.pi*R^2 := by
  have hh := complexPlaneCoordinates_integral_ball R (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply_univ] at hh
  rw [hh, real_volume_ball 0 hR]
 theorem physical_complex_partial {a : EuclideanPlane → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (x v : EuclideanPlane) :
    fderiv ℝ (fun z => a (complexPlaneCoordinates.symm z)) (complexPlaneCoordinates x)
      (complexPlaneCoordinates v) = fderiv ℝ a x v := by
  change fderiv ℝ (a ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates x)
    (complexPlaneCoordinates v) = _
  rw [fderiv_comp (complexPlaneCoordinates x) (ha.differentiable (by simp)).differentiableAt
      complexPlaneCoordinates.symm.differentiableAt, complexPlaneCoordinates.symm.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
 theorem smooth_physical_disk_vertical_flux (hgreen : UnorientedFiniteCircleGreenFormula)
    (R : ℝ) (hR : 0 < R) {a : EuclideanPlane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    (∫ x in ball (0 : EuclideanPlane) R, fderiv ℝ a x (EuclideanSpace.single 1 1)) =
      planarFormIntegral (fun z => -a (complexPlaneCoordinates.symm z))
        (fun _ => 0) (unitCircleParam 0 R) := by
  calc
    _ = ∫ x in ball (0 : EuclideanPlane) R,
        fderiv ℝ (fun z => a (complexPlaneCoordinates.symm z))
          (complexPlaneCoordinates x) Complex.I := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [← complexPlaneCoordinates_one, physical_complex_partial ha]
    _ = ∫ z in ball (0 : ℂ) R, fderiv ℝ (fun w => a (complexPlaneCoordinates.symm w)) z Complex.I :=
      complexPlaneCoordinates_integral_ball R (fun z => fderiv ℝ (fun w => a (complexPlaneCoordinates.symm w)) z Complex.I)
    _ = _ := by
      simpa only [Function.comp_def] using smooth_disk_vertical_flux hgreen R hR (ha.comp complexPlaneCoordinates.symm.contDiff)
 theorem smooth_physical_disk_jacobian (hgreen : UnorientedFiniteCircleGreenFormula)
    (R : ℝ) (hR : 0 < R) {a b : EuclideanPlane → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    (∫ x in ball (0 : EuclideanPlane) R,
      fderiv ℝ a x (EuclideanSpace.single 0 1) * fderiv ℝ b x (EuclideanSpace.single 1 1) -
        fderiv ℝ a x (EuclideanSpace.single 1 1) * fderiv ℝ b x (EuclideanSpace.single 0 1)) =
      planarFormIntegral
        (fun z => a (complexPlaneCoordinates.symm z) *
          fderiv ℝ (fun w => b (complexPlaneCoordinates.symm w)) z 1)
        (fun z => a (complexPlaneCoordinates.symm z) *
          fderiv ℝ (fun w => b (complexPlaneCoordinates.symm w)) z Complex.I)
        (unitCircleParam 0 R) := by
  let A := fun z => a (complexPlaneCoordinates.symm z)
  let B := fun z => b (complexPlaneCoordinates.symm z)
  calc
    _ = ∫ x in ball (0 : EuclideanPlane) R,
        fderiv ℝ A (complexPlaneCoordinates x) 1 *
          fderiv ℝ B (complexPlaneCoordinates x) Complex.I -
        fderiv ℝ A (complexPlaneCoordinates x) Complex.I *
          fderiv ℝ B (complexPlaneCoordinates x) 1 := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only [A, B]
      rw [← complexPlaneCoordinates_zero, ← complexPlaneCoordinates_one,
        physical_complex_partial ha, physical_complex_partial hb,
        physical_complex_partial ha, physical_complex_partial hb]
    _ = ∫ z in ball (0 : ℂ) R, fderiv ℝ A z 1 * fderiv ℝ B z Complex.I -
        fderiv ℝ A z Complex.I * fderiv ℝ B z 1 :=
      complexPlaneCoordinates_integral_ball R (fun z => fderiv ℝ A z 1 * fderiv ℝ B z Complex.I -
        fderiv ℝ A z Complex.I * fderiv ℝ B z 1)
    _ = _ := by
      simpa only [Function.comp_def] using smooth_disk_jacobian hgreen R hR
        (ha.comp complexPlaneCoordinates.symm.contDiff) (hb.comp complexPlaneCoordinates.symm.contDiff)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexScalarEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem complex_scalar_energy_pointwise {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : EuclideanPlane) :
    ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates x)‖^2 =
      (fderiv ℝ u x (EuclideanSpace.single 0 1))^2 +
      (fderiv ℝ u x (EuclideanSpace.single 1 1))^2 := by
  rw [complexCovector_norm_sq]
  change (fderiv ℝ (fun z => u (complexPlaneCoordinates.symm z))
      (complexPlaneCoordinates x) 1)^2 +
    (fderiv ℝ (fun z => u (complexPlaneCoordinates.symm z))
      (complexPlaneCoordinates x) Complex.I)^2 = _
  rw [← complexPlaneCoordinates_zero, physical_complex_partial hu,
    ← complexPlaneCoordinates_one, physical_complex_partial hu]
 theorem complex_scalar_energy_integral {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (U : Set ℂ) :
    (∫ z in U, ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖^2) =
      ∫ x in complexPlaneCoordinates ⁻¹' U,
        (fderiv ℝ u x (EuclideanSpace.single 0 1))^2 +
        (fderiv ℝ u x (EuclideanSpace.single 1 1))^2 := by
  rw [← complexPlaneCoordinates_measurePreserving.setIntegral_preimage_emb
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding
    (fun z => ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖^2) U]
  apply integral_congr_ae
  exact Eventually.of_forall (complex_scalar_energy_pointwise hu)
 theorem complex_mollification_energy_tendsto {u : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (hs : HasCompactSupport u) (U : Set ℂ) :
    Tendsto (fun n => ∫ z in U,
      ‖fderiv ℝ ((planarMollification u n) ∘ complexPlaneCoordinates.symm) z‖^2)
      atTop (𝓝 (∫ x in complexPlaneCoordinates ⁻¹' U,
        hu.weakGrad x 0^2 + hu.weakGrad x 1^2)) := by
  have hL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.memLp
  have ht := planarMollification_energy_tendsto hu hs (complexPlaneCoordinates ⁻¹' U)
  exact ht.congr' (Eventually.of_forall (fun n =>
    (complex_scalar_energy_integral (planarMollification_smooth
      (hL.locallyIntegrable (by norm_num)) n) U).symm))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LogarithmicEnergyBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem logarithmic_radial_bound {E : ℝ → ℝ} {r R B K : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hE : ContinuousOn E (Icc r R))
    (hcircle : ∀ t ∈ Ioo r R, B ≤ K*t^2*E t) :
    B*Real.log (R/r) ≤ K*(∫ t in r..R, t*E t) := by
  have hR : 0 < R := hr.trans_le hrR
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc r R) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (hr.trans_le ht.1))
  have hi : IntervalIntegrable (fun t => B*t⁻¹) volume r R :=
    (continuousOn_const.mul hinv).intervalIntegrable_of_Icc hrR
  have he : IntervalIntegrable (fun t => K*(t*E t)) volume r R :=
    (continuousOn_const.mul (continuousOn_id.mul hE)).intervalIntegrable_of_Icc hrR
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hrR hi he (fun t ht => by
    have ht0 : 0 < t := hr.trans ht.1
    have h : B ≤ (K*(t*E t))*t := by nlinarith [hcircle t ht]
    simpa only [div_eq_mul_inv] using (div_le_iff₀ ht0).mpr h)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr hR,
    intervalIntegral.integral_const_mul] at hle
  exact hle
 theorem logarithmic_radial_energy_bound {E : ℝ → ℝ} {r R A K : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hE : ContinuousOn E (Icc r R))
    (hcircle : ∀ t ∈ Ioo r R, A^2 ≤ K*t^2*E t) :
    A^2*Real.log (R/r) ≤ K*(∫ t in r..R, t*E t) :=
  logarithmic_radial_bound hr hrR hE hcircle
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PolarAnnulusEnergy ===
section
open Set Filter Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem lintegral_polar_annulus (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    {a b : ℝ} (ha : 0 ≤ a) :
    (∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z) =
      ∫⁻ r in Ioo a b, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) := by
  let A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  let S := Ioo a b
  let T := Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hP : MeasurableSet polarCoord.target :=
    polarCoord.open_target.measurableSet
  have hf : Measurable f := by
    apply Measurable.mul (ENNReal.measurable_ofReal.comp measurable_fst)
    apply hg.comp
    change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hpolar := Complex.lintegral_comp_polarCoord_symm (A.indicator g)
  rw [lintegral_indicator hA] at hpolar
  calc
    _ = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * (A.indicator g) (Complex.polarCoord.symm p) := hpolar.symm
    _ = ∫⁻ p, (S ×ˢ T).indicator f p := by
      rw [← lintegral_indicator hP]
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ polarCoord.target
      · have hp0 : 0 < p.1 := hp.1
        have hmem : Complex.polarCoord.symm p ∈ A ↔ p.1 ∈ S := by
          simp only [A, S, mem_ofPred_eq, mem_Ioo, Complex.norm_polarCoord_symm,
            abs_of_pos hp0]
        by_cases hS : p.1 ∈ S
        · have hST : p ∈ S ×ˢ T := ⟨hS, hp.2⟩
          rw [indicator_of_mem hp, indicator_of_mem hST, indicator_of_mem (hmem.mpr hS)]
        · have hST : p ∉ S ×ˢ T := fun h => hS h.1
          rw [indicator_of_mem hp, indicator_of_notMem hST,
            indicator_of_notMem (fun h => hS (hmem.mp h)), mul_zero]
      · have hST : p ∉ S ×ˢ T := by
          rintro ⟨hS, hT⟩
          exact hp ⟨lt_of_le_of_lt ha hS.1, hT⟩
        rw [indicator_of_notMem hp, indicator_of_notMem hST]
    _ = ∫⁻ p in S ×ˢ T, f p := lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo) f
    _ = _ := setLIntegral_prod f hf.aemeasurable
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RealPolarAnnulus ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_polar_annulus {g : ℂ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) :
    (∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z) =
      ∫ r in Ioo a b, ∫ θ in Ioo (-Real.pi) Real.pi,
        r * g (Complex.polarCoord.symm (r, θ)) := by
  let A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  let S := Ioo a b
  let T := Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p => p.1 * g (Complex.polarCoord.symm p)
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hf : Continuous f := by
    apply Continuous.mul continuous_fst
    apply hg.comp
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hfi : IntegrableOn f (S ×ˢ T) :=
    ((hf.continuousOn.integrableOn_compact
      ((isCompact_Icc : IsCompact (Icc a b)).prod isCompact_Icc))).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpolar := Complex.integral_comp_polarCoord_symm (A.indicator g)
  rw [integral_indicator hA] at hpolar
  calc
    _ = ∫ p in polarCoord.target,
        p.1 * (A.indicator g) (Complex.polarCoord.symm p) := hpolar.symm
    _ = ∫ p, (S ×ˢ T).indicator f p := by
      rw [← integral_indicator hP]
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ polarCoord.target
      · have hp0 : 0 < p.1 := hp.1
        have hmem : Complex.polarCoord.symm p ∈ A ↔ p.1 ∈ S := by
          simp only [A, S, mem_ofPred_eq, mem_Ioo, Complex.norm_polarCoord_symm,
            abs_of_pos hp0]
        by_cases hS : p.1 ∈ S
        · have hST : p ∈ S ×ˢ T := ⟨hS, hp.2⟩
          rw [indicator_of_mem hp, indicator_of_mem hST, indicator_of_mem (hmem.mpr hS)]
        · have hST : p ∉ S ×ˢ T := fun h => hS h.1
          rw [indicator_of_mem hp, indicator_of_notMem hST,
            indicator_of_notMem (fun h => hS (hmem.mp h)), mul_zero]
      · have hST : p ∉ S ×ˢ T := by
          rintro ⟨hS, hT⟩
          exact hp ⟨lt_of_le_of_lt ha hS.1, hT⟩
        rw [indicator_of_notMem hp, indicator_of_notMem hST]
    _ = ∫ p in S ×ˢ T, f p := integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
    _ = _ := setIntegral_prod f hfi
 theorem integral_polar_annulus_circle {g : ℂ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z) =
      ∫ r in a..b, r * (∫ θ in (0 : ℝ)..(2*Real.pi), g (circleMap 0 r θ)) := by
  rw [integral_polar_annulus hg ha, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  have hp := ((periodic_circleMap 0 r).comp g).intervalIntegral_add_eq (-Real.pi) 0
  have hends : -Real.pi + 2*Real.pi = Real.pi := by ring
  simp only [hends, zero_add, Function.comp_def] at hp
  dsimp only
  rw [← hp, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
 theorem integral_polar_annulus_center {g : ℂ → ℝ} (hg : Continuous g)
    (c : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ z in {z : ℂ | a < dist z c ∧ dist z c < b}, g z) =
      ∫ r in a..b, r * (∫ θ in (0 : ℝ)..(2*Real.pi), g (circleMap c r θ)) := by
  let A := {z : ℂ | a < dist z c ∧ dist z c < b}
  have he : ((fun z : ℂ => c+z) ⁻¹' A) = {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    ext z
    simp [A, dist_eq_norm]
  have ht := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (Homeomorph.addLeft c).measurableEmbedding g A
  rw [he] at ht
  have hh := integral_polar_annulus_circle (g := fun z => g (c+z))
    (hg.comp (continuous_const.add continuous_id)) ha hab
  rw [← ht, hh]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp [circleMap]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HomeomorphicCoordinateRange ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem homeomorphic_im_not_local_max (H : ℂ ≃ₜ ℂ) (z : ℂ) :
    ¬ IsLocalMax (fun w => (H w).im) z := by
  intro h
  have ho : IsOpenMap (fun w => (H w).im) :=
    (Complex.imCLM.isOpenMap Complex.im_surjective).comp H.isOpenMap
  have hmem : {y : ℝ | y ≤ (H z).im} ∈ 𝓝 (H z).im := (ho.nhds_le z) h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hle : (H z).im + ε / 2 ≤ (H z).im := hsub (by
    change |(H z).im + ε / 2 - (H z).im| < ε
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  linarith
 theorem homeomorphic_im_not_local_min (H : ℂ ≃ₜ ℂ) (z : ℂ) :
    ¬ IsLocalMin (fun w => (H w).im) z := by
  intro h
  have ho : IsOpenMap (fun w => (H w).im) :=
    (Complex.imCLM.isOpenMap Complex.im_surjective).comp H.isOpenMap
  have hmem : {y : ℝ | (H z).im ≤ y} ∈ 𝓝 (H z).im := (ho.nhds_le z) h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hle : (H z).im ≤ (H z).im - ε / 2 := hsub (by
    change |(H z).im - ε / 2 - (H z).im| < ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; linarith)
  linarith
 theorem homeomorphic_im_le_of_boundary (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hK : IsCompact K)
    {C : ℝ} (hbd : ∀ z ∈ frontier K, (H z).im ≤ C) :
    ∀ z ∈ K, (H z).im ≤ C := by
  intro z hz
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩
    (Complex.continuous_im.comp H.continuous).continuousOn
  have hwi : w ∉ interior K := fun hi => homeomorphic_im_not_local_max H w
    (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
  have hwb : w ∈ frontier K := ⟨subset_closure hw, hwi⟩
  exact (hmax hz).trans (hbd w hwb)
 theorem homeomorphic_im_ge_of_boundary (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hK : IsCompact K)
    {C : ℝ} (hbd : ∀ z ∈ frontier K, C ≤ (H z).im) :
    ∀ z ∈ K, C ≤ (H z).im := by
  intro z hz
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨z, hz⟩
    (Complex.continuous_im.comp H.continuous).continuousOn
  have hwi : w ∉ interior K := fun hi => homeomorphic_im_not_local_min H w
    (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hi))
  have hwb : w ∈ frontier K := ⟨subset_closure hw, hwi⟩
  exact (hbd w hwb).trans (hmin hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothCircleOscillation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def smoothCircleVariation (f : ℂ → ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2*Real.pi), |deriv (f ∘ circleMap c r) θ|
 theorem smooth_circle_anchor_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (c : ℂ) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 (2*Real.pi)) :
    |f (circleMap c r θ)-f (circleMap c r 0)| ≤ smoothCircleVariation f c r := by
  let g := f ∘ circleMap c r
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_circleMap c r)
  have hgd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hFTC : (∫ t in (0 : ℝ)..θ, deriv g t) = g θ-g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hg.differentiable (by norm_num) t).hasDerivAt)
      (hgd.intervalIntegrable 0 θ)
  have hI : IntervalIntegrable (fun t => |deriv g t|) volume 0 (2*Real.pi) :=
    hgd.abs.intervalIntegrable _ _
  calc
    _ = |∫ t in (0 : ℝ)..θ, deriv g t| := by rw [hFTC]; rfl
    _ ≤ ∫ t in (0 : ℝ)..θ, |deriv g t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := deriv g) (μ := volume) hθ.1
    _ ≤ smoothCircleVariation f c r :=
      intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
        (Eventually.of_forall (fun t => abs_nonneg (deriv g t))) hI
 theorem smoothCircleVariation_sq_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (c : ℂ) (r : ℝ) :
    (smoothCircleVariation f c r)^2 ≤
      2*Real.pi*(∫ θ in (0 : ℝ)..(2*Real.pi), (deriv (f ∘ circleMap c r) θ)^2) := by
  have hd : Continuous (deriv (f ∘ circleMap c r)) :=
    (hf.comp (contDiff_circleMap c r)).continuous_deriv (by norm_num)
  simpa only [smoothCircleVariation, sub_zero, sq_abs] using
    integral_sq_le_length_mul_integral_sq (by positivity : (0 : ℝ) ≤ 2*Real.pi)
      (hd.abs.intervalIntegrable _ _) ((hd.abs.pow 2).intervalIntegrable _ _)
 theorem homeomorphic_pair_le_circle_variation (φ : ℂ ≃ₜ ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (c : ℂ) {r ε : ℝ} (hr : 0 < r)
    (happrox : ∀ z ∈ sphere c r, |(φ z).im-f z| ≤ ε)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |(φ x).im-(φ y).im| ≤ 2*(smoothCircleVariation f c r+ε) := by
  let a := f (circleMap c r 0)
  let B := smoothCircleVariation f c r+ε
  have hbd : ∀ z ∈ frontier (closedBall c r), |(φ z).im-a| ≤ B := by
    intro z hz
    rw [frontier_closedBall c hr.ne'] at hz
    have hz' : z ∈ sphere c |r| := by simpa only [abs_of_pos hr] using hz
    rw [← image_circleMap_Ioc c r] at hz'
    obtain ⟨θ, hθ, rfl⟩ := hz'
    have hθ' : θ ∈ Icc 0 (2*Real.pi) := ⟨hθ.1.le, hθ.2⟩
    have ha := smooth_circle_anchor_bound hf c r hθ'
    have he := happrox (circleMap c r θ) (by simpa only [abs_of_pos hr] using circleMap_mem_sphere' c r θ)
    calc
      _ ≤ |(φ (circleMap c r θ)).im-f (circleMap c r θ)| + |f (circleMap c r θ)-a| :=
        abs_sub_le _ _ _
      _ ≤ B := by dsimp only [a, B]; linarith
  have hhi := homeomorphic_im_le_of_boundary φ (isCompact_closedBall c r)
    (C := a+B) (fun z hz => by linarith [(abs_le.mp (hbd z hz)).2])
  have hlo := homeomorphic_im_ge_of_boundary φ (isCompact_closedBall c r)
    (C := a-B) (fun z hz => by linarith [(abs_le.mp (hbd z hz)).1])
  have hxhi := hhi x hx
  have hyhi := hhi y hy
  have hxlo := hlo x hx
  have hylo := hlo y hy
  apply abs_le.mpr
  dsimp only [B] at *
  constructor <;> linarith
 theorem smooth_circle_deriv_sq_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (c : ℂ) (r θ : ℝ) :
    (deriv (f ∘ circleMap c r) θ)^2 ≤
      r^2 * ‖fderiv ℝ f (circleMap c r θ)‖^2 := by
  have he := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_circleMap c r θ)).deriv
  rw [he]
  have h := (fderiv ℝ f (circleMap c r θ)).le_opNorm (circleMap 0 r θ*Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, Real.norm_eq_abs] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [mul_pow, sq_abs, mul_comm] using hsq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothLogarithmicModulus ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem smoothCircleVariation_nonneg {f : ℂ → ℝ} (c : ℂ) (r : ℝ) :
    0 ≤ smoothCircleVariation f c r :=
  intervalIntegral.integral_nonneg (by positivity) (fun _ _ => abs_nonneg _)
 theorem homeomorphic_pair_sq_le_circle_energy (φ : ℂ ≃ₜ ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (c : ℂ) {r ε : ℝ} (hr : 0 < r)
    (_hε : 0 ≤ ε) (happrox : ∀ z ∈ sphere c r, |(φ z).im-f z| ≤ ε)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |(φ x).im-(φ y).im|^2 - 8*ε^2 ≤
      16*Real.pi*r^2*(∫ θ in (0 : ℝ)..(2*Real.pi),
        ‖fderiv ℝ f (circleMap c r θ)‖^2) := by
  have hp := homeomorphic_pair_le_circle_variation φ hf c hr happrox hx hy
  have hv := smoothCircleVariation_nonneg (f := f) c r
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hder := smoothCircleVariation_sq_le hf c r
  have hg : Continuous (fun θ => ‖fderiv ℝ f (circleMap c r θ)‖^2) :=
    (((hf.continuous_fderiv (by norm_num)).comp (continuous_circleMap c r)).norm.pow 2)
  have hd : Continuous (fun θ => (deriv (f ∘ circleMap c r) θ)^2) :=
    ((hf.comp (contDiff_circleMap c r)).continuous_deriv (by norm_num)).pow 2
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2*Real.pi)
    (hd.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
    (fun θ _ => smooth_circle_deriv_sq_le hf c r θ)
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hder' := hder.trans (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 2*Real.pi))
  nlinarith [sq_nonneg (smoothCircleVariation f c r-ε)]
 theorem homeomorphic_pair_logarithmic_smooth_bound (φ : ℂ ≃ₜ ℂ) (c : ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {r R ε : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hε : 0 ≤ ε)
    (happrox : ∀ z ∈ closedBall c R, |(φ z).im-f z| ≤ ε)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    (|(φ x).im-(φ y).im|^2-8*ε^2)*Real.log (R/r) ≤
      16*Real.pi*(∫ z in {z : ℂ | r < dist z c ∧ dist z c < R}, ‖fderiv ℝ f z‖^2) := by
  let E : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..(2*Real.pi),
    ‖fderiv ℝ f (circleMap c t θ)‖^2
  have hc : Continuous (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hE : Continuous E :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hf.continuous_fderiv (by norm_num)).comp hc).norm.pow 2) _ _
  have hcircle : ∀ t ∈ Ioo r R,
      |(φ x).im-(φ y).im|^2-8*ε^2 ≤ 16*Real.pi*t^2*E t := by
    intro t ht
    apply homeomorphic_pair_sq_le_circle_energy φ hf c (hr.trans ht.1) hε
    · intro z hz
      exact happrox z ((closedBall_subset_closedBall ht.2.le) (sphere_subset_closedBall hz))
    · exact closedBall_subset_closedBall ht.1.le hx
    · exact closedBall_subset_closedBall ht.1.le hy
  have h := logarithmic_radial_bound hr hrR hE.continuousOn hcircle
  have heq := integral_polar_annulus_center
    ((hf.continuous_fderiv (by norm_num)).norm.pow 2) c hr.le hrR
  change (∫ z in {z : ℂ | r < dist z c ∧ dist z c < R}, ‖fderiv ℝ f z‖^2) =
    (∫ t in r..R, t*E t) at heq
  rwa [← heq] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HeightSmoothApproximation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem homeomorphic_height_log_bound_of_smooth_approximation (φ : ℂ ≃ₜ ℂ) (c : ℂ)
    (f : ℕ → ℂ → ℝ) (hf : ∀ n, ContDiff ℝ 1 (f n))
    {r R E : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (huniform : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ z ∈ closedBall c R, |(φ z).im-f n z| ≤ ε)
    (henergy : Tendsto (fun n => ∫ z in {z : ℂ | r < dist z c ∧ dist z c < R},
      ‖fderiv ℝ (f n) z‖^2) atTop (𝓝 E))
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |(φ x).im-(φ y).im|^2 * Real.log (R/r) ≤ 16*Real.pi*E := by
  have he (ε : ℝ) (hε : 0 < ε) :
      (|(φ x).im-(φ y).im|^2-8*ε^2)*Real.log (R/r) ≤ 16*Real.pi*E := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := 16*Real.pi)).mul henergy)
    filter_upwards [huniform ε hε] with n hn
    exact homeomorphic_pair_logarithmic_smooth_bound φ c (hf n) hr hrR hε.le hn hx hy
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (((tendsto_const_nhds (x := |(φ x).im-(φ y).im|^2)).sub
    ((tendsto_const_nhds (x := (8 : ℝ))).mul (hzero.pow 2))).mul
    (tendsto_const_nhds (x := Real.log (R/r))))
  have hle := le_of_tendsto ht (Eventually.of_forall (fun n => he (1/((n : ℝ)+1))
    (by positivity)))
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using hle
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactSobolevHeightModulus ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem compact_sobolev_height_log_bound (φ : ℂ ≃ₜ ℂ) (c : ℂ)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u univ)
    (hc : Continuous u) (hs : HasCompactSupport u)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (heq : ∀ z ∈ closedBall c R, u (complexPlaneCoordinates.symm z) = (φ z).im)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |(φ x).im-(φ y).im|^2 * Real.log (R/r) ≤
      16*Real.pi*(∫ p in complexPlaneCoordinates ⁻¹'
        {z : ℂ | r < dist z c ∧ dist z c < R}, hu.weakGrad p 0^2+hu.weakGrad p 1^2) := by
  let f : ℕ → ℂ → ℝ := fun n => planarMollification u n ∘ complexPlaneCoordinates.symm
  have hL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.memLp
  have hf (n : ℕ) : ContDiff ℝ 1 (f n) :=
    ((planarMollification_smooth (hL.locallyIntegrable (by norm_num)) n).comp
      complexPlaneCoordinates.symm.contDiff).of_le (by simp)
  apply homeomorphic_height_log_bound_of_smooth_approximation φ c f hf hr hrR ?_
    (complex_mollification_energy_tendsto hu hs _) hx hy
  intro ε hε
  have hK := (isCompact_closedBall c R).image complexPlaneCoordinates.symm.continuous
  have ht := planarMollification_uniform_on_compact hL.aestronglyMeasurable hK
    isOpen_univ (subset_univ _) hc.continuousOn hε
  filter_upwards [ht] with n hn z hz
  have hh := hn (complexPlaneCoordinates.symm z) ⟨z, hz, rfl⟩
  dsimp only [f, comp_apply]
  rw [← heq z hz, abs_sub_comm]
  exact hh.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevHeightModulus ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem local_sobolev_height_log_bound (φ : ℂ ≃ₜ ℂ) (c : ℂ)
    (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |(φ x).im-(φ y).im|^2 * Real.log (R/r) ≤
      16*Real.pi*(∫ p in complexPlaneCoordinates ⁻¹'
        {z : ℂ | r < dist z c ∧ dist z c < R}, D.imagGradient p 0^2+D.imagGradient p 1^2) := by
  let v : EuclideanPlane → ℝ := fun p => (φ (complexPlaneCoordinates p)).im
  let Ω : Set EuclideanPlane := ball 0 (‖c‖+R+1)
  let K : Set EuclideanPlane := complexPlaneCoordinates.symm '' closedBall c R
  have hΩ : IsOpen Ω := isOpen_ball
  have hK : IsCompact K := (isCompact_closedBall c R).image complexPlaneCoordinates.symm.continuous
  have hKΩ : K ⊆ Ω := by
    rintro p ⟨z, hz, rfl⟩
    have htri : ‖z‖ ≤ dist z c + ‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z-c) c
    have he := complexPlaneCoordinates_norm (complexPlaneCoordinates.symm z)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he
    change ‖complexPlaneCoordinates.symm z-0‖ < ‖c‖+R+1
    rw [sub_zero, ← he]
    exact lt_of_le_of_lt htri (by linarith [mem_closedBall.mp hz])
  obtain ⟨η, V, hη, hsη, _, hsΩ, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro p hp
    apply hsΩ
    apply subset_tsupport η
    rw [Function.mem_support, hone p hp]
    exact one_ne_zero
  have hv : Continuous v := Complex.continuous_im.comp
    (φ.continuous.comp complexPlaneCoordinates.continuous)
  let H := D.imagWitness (φ.continuous.comp complexPlaneCoordinates.continuous) (‖c‖+R+1)
  obtain ⟨W⟩ := exists_global_compact_cutoff_witness hΩ H.memW1p hη hsη hsΩ
  let A := complexPlaneCoordinates ⁻¹' {z : ℂ | r < dist z c ∧ dist z c < R}
  have hAK : A ⊆ K := by
    intro p hp
    exact ⟨complexPlaneCoordinates p, hp.2.le, complexPlaneCoordinates.symm_apply_apply p⟩
  have hAV : A ⊆ V := hAK.trans hKV
  have hgrad (i : Fin 2) :
      (fun p => W.weakGrad p i) =ᵐ[volume.restrict A] fun p => D.imagGradient p i := by
    have h := weakGrad_eq_on_cutoff_plateau hV hVΩ H W hone i
    exact h.filter_mono (ae_mono (Measure.restrict_mono hAV le_rfl))
  have heq : ∀ z ∈ closedBall c R,
      (η (complexPlaneCoordinates.symm z)*v (complexPlaneCoordinates.symm z)) = (φ z).im := by
    intro z hz
    have hpK : complexPlaneCoordinates.symm z ∈ K := by
      exact ⟨z, hz, rfl⟩
    rw [hone _ (hKV hpK), one_mul]
    simp only [v, ContinuousLinearEquiv.apply_symm_apply]
  have hb := compact_sobolev_height_log_bound φ c W (hη.continuous.mul hv)
    hsη.mul_right hr hrR heq hx hy
  have hi : (∫ p in A, W.weakGrad p 0^2+W.weakGrad p 1^2) =
      ∫ p in A, D.imagGradient p 0^2+D.imagGradient p 1^2 := by
    apply integral_congr_ae
    filter_upwards [hgrad 0, hgrad 1] with p h0 h1
    rw [h0, h1]
  change _ ≤ 16*Real.pi*(∫ p in A, _) at hb ⊢
  rwa [hi] at hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HeightEnergyModulus ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem height_log_bound_from_error (φ : ℂ ≃ₜ ℂ) (c : ℂ)
    (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    {r R T B : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hT : ‖c‖+R < T)
    (hI : Integrable (fun p => D.imagGradient p 0^2+(D.imagGradient p 1-1)^2))
    (hB : (∫ p, D.imagGradient p 0^2+(D.imagGradient p 1-1)^2) ≤ B)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |(φ x).im-(φ y).im|^2 * Real.log (R/r) ≤
      16*Real.pi*(2*B+2*(volume (ball (0 : EuclideanPlane) T)).toReal) := by
  let A := complexPlaneCoordinates ⁻¹' {z : ℂ | r < dist z c ∧ dist z c < R}
  have hAB : A ⊆ ball (0 : EuclideanPlane) T := by
    intro p hp
    have htri : ‖complexPlaneCoordinates p‖ ≤ dist (complexPlaneCoordinates p) c+‖c‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (complexPlaneCoordinates p-c) c
    rw [complexPlaneCoordinates_norm] at htri
    exact mem_ball.mpr (by rw [dist_zero_right]; linarith [hp.2])
  have hi : IntegrableOn (fun p => D.imagGradient p 0^2+D.imagGradient p 1^2) (ball 0 T) :=
    (D.imag_memLp T 0).integrable_sq.add (D.imag_memLp T 1).integrable_sq
  have hm := setIntegral_mono_set hi
    (Eventually.of_forall (fun p => add_nonneg (sq_nonneg (D.imagGradient p 0))
      (sq_nonneg (D.imagGradient p 1)))) (Eventually.of_forall (fun p hp => hAB hp))
  have he := D.imag_local_energy_le_error T hI
  have hb : (∫ p in A, D.imagGradient p 0^2+D.imagGradient p 1^2) ≤
      2*B+2*(volume (ball (0 : EuclideanPlane) T)).toReal := by
    exact hm.trans (he.trans (by linarith))
  exact (local_sobolev_height_log_bound φ c D hr hrR hx hy).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
 theorem homeomorphic_heights_equicontinuous {ι : Type*}
    (φ : ι → ℂ ≃ₜ ℂ)
    (D : ∀ i, PlaneLocalWeakComplex (fun x => φ i (complexPlaneCoordinates x)))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hI : ∀ i, Integrable (fun p => (D i).imagGradient p 0^2+((D i).imagGradient p 1-1)^2))
    (hB : ∀ i, (∫ p, (D i).imagGradient p 0^2+((D i).imagGradient p 1-1)^2) ≤ B) :
    Equicontinuous (fun i z => (φ i z).im) := by
  intro c
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let T := ‖c‖+2
  let C := 16*Real.pi*(2*B+2*(volume (ball (0 : EuclideanPlane) T)).toReal)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let L := (C+1)/ε^2
  have hL : 0 < L := div_pos (by linarith) (sq_pos_of_pos hε)
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le))
  have hlog : Real.log (1/δ) = L := by
    dsimp only [δ]
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hEL : ε^2*L = C+1 := by
    dsimp only [L]
    field_simp
  refine ⟨δ, hδ, ?_⟩
  intro z hz i
  have hh := height_log_bound_from_error (φ i) c (D i) hδ hδ1
    (T := T) (by dsimp only [T]; linarith) (hI i) (hB i)
    (x := c) (y := z) (mem_closedBall_self hδ.le) (mem_closedBall.mpr hz.le)
  rw [hlog] at hh
  change |(φ i c).im-(φ i z).im|^2*L ≤ C at hh
  rw [Real.dist_eq]
  by_contra hn
  have hp := pow_le_pow_left₀ hε.le (le_of_not_gt hn) 2
  have hm := mul_le_mul_of_nonneg_right hp hL.le
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HeightCompactness ===
section
open Set Function Filter Topology
open scoped Topology UniformConvergence
noncomputable section
namespace CircleDomainRigidity
 theorem locally_uniform_height_subsequence (f : ℕ → C(ℂ, ℝ))
    (he : Equicontinuous (fun n z => f n z))
    (hb : ∀ z : ℂ, ∃ B : ℝ, ∀ n, |f n z| ≤ B) :
    ∃ (v : C(ℂ, ℝ)) (s : ℕ → ℕ), StrictMono s ∧
      TendstoLocallyUniformly (fun n z => f (s n) z) v atTop := by
  let S : Set C(ℂ, ℝ) := range f
  let chooseIndex : S → ℕ := fun g => Classical.choose g.property
  have hchoose (g : S) : f (chooseIndex g) = g := Classical.choose_spec g.property
  have hse : Equicontinuous (fun g : S => ((g : C(ℂ, ℝ)) : ℂ → ℝ)) := by
    have hh := he.comp chooseIndex
    convert hh using 1
    funext g z
    exact congrArg (fun a : C(ℂ, ℝ) => a z) (hchoose g).symm
  have hcover : ⋃₀ {K : Set ℂ | IsCompact K} = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_sUnion.mpr ⟨{z}, isCompact_singleton, mem_singleton z⟩
  let : T2Space (ℂ →ᵤ[{K : Set ℂ | IsCompact K}] ℝ) :=
    UniformOnFun.t2Space_of_covering hcover
  have hclosed : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set ℂ | IsCompact K} ∘
        (fun g : C(ℂ, ℝ) => (g : ℂ → ℝ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK) hclosed
      (fun K _ => hse.equicontinuousOn K) (fun _ _ z _ => by
        obtain ⟨B, hB⟩ := hb z
        refine ⟨Icc (-B) B, isCompact_Icc, ?_⟩
        rintro g ⟨n, rfl⟩
        exact abs_le.mp (hB n))
  obtain ⟨v, _, s, hs, hv⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨v, s, hs, ?_⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hv
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HomeomorphicHeightBounds ===
section
open Set Function Filter Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem homeomorphic_height_bound {φ : ℂ ≃ₜ ℂ} {R S : ℝ}
    (hR : 0 < R) (hS : 2*R ≤ S)
    (hb : ∀ z : ℂ, 2*R ≤ ‖z‖ → ‖φ z-z‖ ≤ R) :
    ∀ z ∈ closedBall (0 : ℂ) S, |(φ z).im| ≤ S+R := by
  have hSp : 0 < S := lt_of_lt_of_le (mul_pos (by norm_num) hR) hS
  have hfront (z : ℂ) (hz : z ∈ frontier (closedBall (0 : ℂ) S)) : |(φ z).im| ≤ S+R := by
    have hn : ‖z‖ = S := by
      simpa only [frontier_closedBall (0 : ℂ) hSp.ne', mem_sphere, dist_zero_right] using hz
    have hnorm : ‖φ z‖ ≤ R+S := by
      calc
        ‖φ z‖ = ‖(φ z-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ ‖φ z-z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ R+S := add_le_add (hb z (by rw [hn]; exact hS)) hn.le
    exact (Complex.abs_im_le_norm (φ z)).trans (by linarith)
  have hu := homeomorphic_im_le_of_boundary φ (isCompact_closedBall (0 : ℂ) S)
    (fun z hz => (abs_le.mp (hfront z hz)).2)
  have hl := homeomorphic_im_ge_of_boundary φ (isCompact_closedBall (0 : ℂ) S)
    (fun z hz => (abs_le.mp (hfront z hz)).1)
  exact fun z hz => abs_le.mpr ⟨hl z hz, hu z hz⟩
 theorem normalized_homeomorphic_height_bound
    (harea : ExteriorCoefficientAreaTheorem) {φ : ℂ ≃ₜ ℂ} {R S : ℝ}
    (hR : 0 < R) (hS : 2*R ≤ S)
    (hh : DifferentiableOn ℂ φ {z | R < ‖z‖})
    (hnorm : (fun z => φ z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z ∈ closedBall (0 : ℂ) S, |(φ z).im| ≤ S+R :=
  homeomorphic_height_bound hR hS
    (harea.scaled_exterior_bound hR hh φ.injective.injOn hnorm)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityHeightCompactness ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem conductivity_height_subsequence
    (harea : ExteriorCoefficientAreaTheorem)
    (φ : ℕ → ℂ ≃ₜ ℂ)
    (D : ∀ n, PlaneLocalWeakComplex (fun x => φ n (complexPlaneCoordinates x)))
    {B R : ℝ} (hB0 : 0 ≤ B) (hR : 0 < R)
    (hI : ∀ n, Integrable (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2))
    (hB : ∀ n, (∫ p, (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2) ≤ B)
    (hh : ∀ n, DifferentiableOn ℂ (φ n) {z | R < ‖z‖})
    (hnorm : ∀ n, (fun z => φ n z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∃ (v : C(ℂ, ℝ)) (s : ℕ → ℕ), StrictMono s ∧
      TendstoLocallyUniformly (fun n z => (φ (s n) z).im) v atTop := by
  let f : ℕ → C(ℂ, ℝ) := fun n => ⟨fun z => (φ n z).im,
    Complex.continuous_im.comp (φ n).continuous⟩
  apply locally_uniform_height_subsequence f
    (homeomorphic_heights_equicontinuous φ D hB0 hI hB)
  intro z
  let S := max (2*R) ‖z‖
  refine ⟨S+R, ?_⟩
  intro n
  exact normalized_homeomorphic_height_bound harea hR (le_max_left _ _)
    (hh n) (hnorm n) z (mem_closedBall.mpr (by
      simpa only [dist_zero_right] using le_max_right (2*R) ‖z‖))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RestrictedWeakPairing ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem restricted_shifted_weak_pairing
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Set X}
    (hF : MeasurableSet F) [IsFiniteMeasure (μ.restrict F)]
    {u : ℕ → X → ℝ} (hu : ∀ n, MemLp (u n) 2 μ)
    (G : Lp ℝ 2 μ)
    (h : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ p, u n p*w p ∂μ) atTop
      (𝓝 (∫ p, G p*w p ∂μ))) (a : ℝ) (w : Lp ℝ 2 (μ.restrict F)) :
    Tendsto (fun n => ∫ p in F, (u n p+a)*w p ∂μ) atTop
      (𝓝 (∫ p in F, (G p+a)*w p ∂μ)) := by
  let ψ : X → ℝ := F.indicator w
  have hψ : MemLp ψ 2 μ := (memLp_indicator_iff_restrict hF).mpr (Lp.memLp w)
  have he (f : X → ℝ) : (∫ p, f p*hψ.toLp ψ p ∂μ) = ∫ p in F, f p*w p ∂μ := by
    calc
      _ = ∫ p, f p*ψ p ∂μ := by
        apply integral_congr_ae
        filter_upwards [hψ.coeFn_toLp] with p hp
        rw [hp]
      _ = ∫ p, F.indicator (fun p => f p*w p) p ∂μ := by
        congr 1
        funext p
        by_cases hp : p ∈ F <;> simp [ψ, hp]
      _ = _ := integral_indicator hF
  have hl := h (hψ.toLp ψ)
  simp only [he] at hl
  have hwa : Integrable (fun p => a*w p) (μ.restrict F) :=
    ((Lp.memLp w).integrable (by norm_num)).const_mul a
  have he₀ (n : ℕ) : (∫ p in F, (u n p+a)*w p ∂μ) =
      (∫ p in F, u n p*w p ∂μ)+(∫ p in F, a*w p ∂μ) := by
    simp only [add_mul]
    exact integral_add (((hu n).restrict F).integrable_mul (Lp.memLp w)) hwa
  have he₁ : (∫ p in F, (G p+a)*w p ∂μ) =
      (∫ p in F, G p*w p ∂μ)+(∫ p in F, a*w p ∂μ) := by
    simp only [add_mul]
    exact integral_add (((Lp.memLp G).restrict F).integrable_mul (Lp.memLp w)) hwa
  simpa only [← he₀, ← he₁] using hl.add_const (∫ p in F, a*w p ∂μ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityWeakFields ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem PlaneLocalWeakComplex.imag_aestronglyMeasurable
    {f : EuclideanPlane → ℂ} (D : PlaneLocalWeakComplex f) (i : Fin 2) :
    AEStronglyMeasurable (fun p => D.imagGradient p i) volume :=
  (aecover_ball (μ := volume) (x := (0 : EuclideanPlane)) tendsto_id).aestronglyMeasurable
    (fun R => (D.imag_memLp R i).aestronglyMeasurable)
 theorem PlaneLocalWeakComplex.error_memLp
    {f : EuclideanPlane → ℂ} (D : PlaneLocalWeakComplex f)
    (hI : Integrable (fun p => D.imagGradient p 0^2+(D.imagGradient p 1-1)^2)) :
    MemLp (fun p => D.imagGradient p 0) 2 volume ∧
      MemLp (fun p => D.imagGradient p 1-1) 2 volume := by
  have hm0 := D.imag_aestronglyMeasurable 0
  have hm1 : AEStronglyMeasurable (fun p => D.imagGradient p 1-1) volume :=
    (D.imag_aestronglyMeasurable 1).sub aestronglyMeasurable_const
  constructor
  · apply (memLp_two_iff_integrable_sq hm0).mpr
    exact hI.mono' (hm0.pow 2) (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)))
  · apply (memLp_two_iff_integrable_sq hm1).mpr
    exact hI.mono' (hm1.pow 2) (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg _)))
 theorem conductivity_weak_error_fields
    (f : ℕ → EuclideanPlane → ℂ) (D : ∀ n, PlaneLocalWeakComplex (f n))
    {B : ℝ}
    (hI : ∀ n, Integrable (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2))
    (hB : ∀ n, (∫ p, (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2) ≤ B) :
    ∃ (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane)) (s : ℕ → ℕ),
      StrictMono s ∧
      (∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
        Tendsto (fun n => ∫ p, (D (s n)).imagGradient p 0*w p) atTop
          (𝓝 (∫ p, G₀ p*w p))) ∧
      (∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
        Tendsto (fun n => ∫ p, ((D (s n)).imagGradient p 1-1)*w p) atTop
          (𝓝 (∫ p, G₁ p*w p))) ∧
      (∫ p, G₀ p^2+G₁ p^2) ≤ B := by
  let u₀ : ℕ → EuclideanPlane → ℝ := fun n p => (D n).imagGradient p 0
  let u₁ : ℕ → EuclideanPlane → ℝ := fun n p => (D n).imagGradient p 1-1
  have hm₀ (n : ℕ) : MemLp (u₀ n) 2 volume := ((D n).error_memLp (hI n)).1
  have hm₁ (n : ℕ) : MemLp (u₁ n) 2 volume := ((D n).error_memLp (hI n)).2
  have hnorm (n : ℕ) : ‖(hm₀ n).toLp (u₀ n)‖ ≤ B+1 ∧
      ‖(hm₁ n).toLp (u₁ n)‖ ≤ B+1 := by
    have hn0 : ‖(hm₀ n).toLp (u₀ n)‖^2 = ∫ p, u₀ n p^2 := by
      rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_toReal_sq (hm₀ n)]
    have hn1 : ‖(hm₁ n).toLp (u₁ n)‖^2 = ∫ p, u₁ n p^2 := by
      rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_toReal_sq (hm₁ n)]
    have hb := hB n
    change (∫ p, u₀ n p^2+u₁ n p^2) ≤ B at hb
    rw [integral_add (hm₀ n).integrable_sq (hm₁ n).integrable_sq, ← hn0, ← hn1] at hb
    constructor <;> nlinarith [sq_nonneg (‖(hm₀ n).toLp (u₀ n)‖-1),
      sq_nonneg (‖(hm₁ n).toLp (u₁ n)‖-1), sq_nonneg ‖(hm₀ n).toLp (u₀ n)‖,
      sq_nonneg ‖(hm₁ n).toLp (u₁ n)‖]
  obtain ⟨G₀, _, s₀, hs₀, h₀⟩ := exists_L2_weak_subsequence volume u₀ hm₀ (B+1)
    (fun n => (hnorm n).1)
  obtain ⟨G₁, _, s₁, hs₁, h₁⟩ := exists_L2_weak_subsequence volume (u₁ ∘ s₀)
    (fun n => hm₁ (s₀ n)) (B+1) (fun n => (hnorm (s₀ n)).2)
  let s := s₀ ∘ s₁
  have hlim₀ (w : Lp ℝ 2 (volume : Measure EuclideanPlane)) :
      Tendsto (fun n => ∫ p, u₀ (s n) p*w p) atTop (𝓝 (∫ p, G₀ p*w p)) :=
    (h₀ w).comp hs₁.tendsto_atTop
  refine ⟨G₀, G₁, s, hs₀.comp hs₁, hlim₀, h₁, ?_⟩
  exact paired_L2_energy_le (fun n => hm₀ (s n)) (fun n => hm₁ (s n)) G₀ G₁
    (ε := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall (fun n => by simpa only [add_zero] using hB (s n)))
    (hlim₀ G₀) (h₁ G₁)
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m19 : Prop := ∀ (t : ℝ), OAI.CircleDomainRigidity.clipScalar t ∈ Set.Icc 0 1
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m19
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
