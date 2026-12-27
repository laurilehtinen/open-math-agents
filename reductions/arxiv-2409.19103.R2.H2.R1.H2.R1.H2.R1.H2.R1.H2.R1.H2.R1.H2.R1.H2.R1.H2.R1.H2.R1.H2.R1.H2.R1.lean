import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Selection.ExclusionTolls ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {T X Y : Type*}
public def exclusionToll (S : Set X) (m : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  if x ∈ S then ∞ else m x
theorem le_exclusionToll (S : Set X) (m : X → ℝ≥0∞) : m ≤ exclusionToll S m := by
  intro x
  by_cases hx : x ∈ S <;> simp [exclusionToll, hx]
theorem exclusionToll_eq (S : Set X) (m : X → ℝ≥0∞) {x : X} (hx : x ∉ S) :
    exclusionToll S m x = m x := by
  simp [exclusionToll, hx]
theorem timeToll_mono_weight (γ : T → X) (A : Set T) {m n : X → ℝ≥0∞} (h : m ≤ n) :
    timeToll γ A m ≤ timeToll γ A n :=
  ENNReal.tsum_le_tsum (fun t => h (γ t))
theorem avoids_of_finite_exclusionToll (γ : T → X) (A : Set T)
    (S : Set X) (m : X → ℝ≥0∞) (h : timeToll γ A (exclusionToll S m) < ∞) :
    ∀t ∈ A, γ t ∉ S := by
  intro t ht hs
  have hb : exclusionToll S m (γ t) ≤ timeToll γ A (exclusionToll S m) :=
    ENNReal.le_tsum (f := fun u : A => exclusionToll S m (γ u)) ⟨t, ht⟩
  simpa [exclusionToll, hs] using hb.trans_lt h
variable [MetricSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem physicalTollCost_exclusion (d : PathCodeData X Y)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (S : Set X)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) (h : ∀t, γ.val t ∉ S) :
    physicalTollCost d g (exclusionToll S m) γ = physicalTollCost d g m γ := by
  unfold physicalTollCost boundaryToll
  congr 1
  exact tsum_congr (fun t => exclusionToll_eq S m (h t))
theorem interiorPhysicalTollCost_mono_weight (d : PathCodeData X Y)
    (g : Y → ℝ≥0∞) {m n : X → ℝ≥0∞} (h : m ≤ n)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) :
    interiorPhysicalTollCost d g m γ ≤ interiorPhysicalTollCost d g n γ :=
  add_le_add le_rfl (timeToll_mono_weight γ.val _ h)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NestedWeightedCollars ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_nested_weighted_collars
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ Gᶜ, π x ∈ B) {p : Sphere} (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    (O : ℕ → Set Sphere) (hO : ∀n, IsOpen (O n)) (hpO : ∀n, p ∈ O n)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ D : ℕ → WeightedCollar G π B p g,
      (∀n, closure (D n).region ⊆ O n) ∧
      (∀n, closure (D (n+1)).region ⊆ (D n).region) ∧
      (∀n, {z | (D n).function z = (D n).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' O n) ∧
      (∀n, {z | (D (n+1)).function z = (D (n+1)).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (D n).region) := by
  classical
  obtain ⟨D0, hD0, hL0⟩ := exists_weighted_collar_in_neighborhood hcoarea hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad hpB hp (hO 0) (hpO 0) g hg hg2
  have hstep : ∀ (n : ℕ) (D : WeightedCollar G π B p g),
      ∃ E : WeightedCollar G π B p g,
        closure E.region ⊆ D.region ∩ O (n+1) ∧
        {z | E.function z = E.level} ⊆
          (fun z : ℂ => π (z : Sphere)) ⁻¹' (D.region ∩ O (n+1)) := by
    intro n D
    exact exists_weighted_collar_in_neighborhood hcoarea hsard hsch
      G π hπ hclosed hsurj hr hB hTD hbad hpB hp
      ((D.isOpen_region hπ hclosed hsurj hr).inter (hO (n+1)))
      ⟨D.point_mem_region hsurj hp, hpO (n+1)⟩ g hg hg2
  choose step hstep using hstep
  let D : ℕ → WeightedCollar G π B p g := Nat.rec D0 step
  have hs (n : ℕ) : D (n+1) = step n (D n) := rfl
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hD0
    | succ n => exact fun z hz => ((hstep n (D n)).1 hz).2
  · intro n z hz
    exact ((hstep n (D n)).1 hz).1
  · intro n
    cases n with
    | zero => exact hL0
    | succ n => exact fun z hz => ((hstep n (D n)).2 hz).2
  · intro n z hz
    exact ((hstep n (D n)).2 hz).1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ShrinkingWeightedCollars ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem exists_shrinking_weighted_collars
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ Gᶜ, π x ∈ B) {p : Sphere} (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    {W : Set Sphere} (hW : IsOpen W) (hpW : p ∈ W)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ D : ℕ → WeightedCollar G π B p g,
      closure (D 0).region ⊆ W ∧
      (∀n, closure (D (n+1)).region ⊆ (D n).region) ∧
      (∀n, {z | (D (n+1)).function z = (D (n+1)).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (D n).region) ∧
      (∀V ∈ 𝓝 p, ∃N : ℕ, ∀n ≥ N, closure (D n).region ⊆ V ∧
        {z | (D n).function z = (D n).level} ⊆
          (fun z : ℂ => π (z : Sphere)) ⁻¹' V) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrzero : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let O : ℕ → Set Sphere := fun n => W ∩ ball p (r n)
  obtain ⟨D, hD, hnested, hlevel, hlevelNested⟩ := exists_nested_weighted_collars
    hcoarea hsard hsch G π hπ hclosed hsurj hr hB hTD hbad hpB hp O
    (fun _ => hW.inter isOpen_ball) (fun n => ⟨hpW, mem_ball_self (hrpos n)⟩) g hg hg2
  refine ⟨D, (hD 0).trans inter_subset_left, hnested, hlevelNested, ?_⟩
  intro V hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrzero.eventually (gt_mem_nhds hδ))
  refine ⟨N, ?_⟩
  intro n hn
  have hsub : O n ⊆ V := inter_subset_right.trans ((ball_subset_ball (hN n hn).le).trans hball)
  exact ⟨(hD n).trans hsub, (hlevel n).trans (preimage_mono hsub)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ShrinkingLocalWeightedCollars ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem exists_shrinking_local_weighted_collars
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ Gᶜ, π x ∈ B) {p : Sphere} (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    {W : Set Sphere} (hW : IsOpen W) (hpW : p ∈ W)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    (hg2 : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' W, g z ^ 2) < ∞) :
    ∃ D : ℕ → WeightedCollar G π B p g,
      closure (D 0).region ⊆ W ∧
      (∀n, closure (D (n+1)).region ⊆ (D n).region) ∧
      (∀n, {z | (D (n+1)).function z = (D (n+1)).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (D n).region) ∧
      (∀V ∈ 𝓝 p, ∃N : ℕ, ∀n ≥ N, closure (D n).region ⊆ V) := by
  let P : Set ℂ := (fun z : ℂ => π (z : Sphere)) ⁻¹' W
  have hP : MeasurableSet P := (hW.preimage (hπ.comp OnePoint.continuous_coe)).measurableSet
  let q := P.indicator g
  have hq : Measurable q := hg.indicator hP
  have hq2 : (∫⁻z, q z ^ 2) < ∞ := by
    have heq : (fun z => q z ^ 2) = P.indicator (fun z => g z ^ 2) := by
      funext z
      by_cases hz : z ∈ P <;> simp [q, hz]
    rw [heq, lintegral_indicator hP]
    exact hg2
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let O : ℕ → Set Sphere := fun n => W ∩ ball p (r n)
  obtain ⟨D, hD, hnest, hlevel, hlevelNest⟩ := exists_nested_weighted_collars
    hcoarea hsard hsch G π hπ hclosed hsurj hr hB hTD hbad hpB hp O
    (fun _ => hW.inter isOpen_ball) (fun n => ⟨hpW, mem_ball_self (hrpos n)⟩) q hq hq2
  have hcost (n : ℕ) : (∫⁻z in {z | (D n).function z = (D n).level}, g z ∂(μH[1] : Measure ℂ)) < ∞ := by
    have hm : MeasurableSet {z | (D n).function z = (D n).level} :=
      (isClosed_eq (D n).smooth.continuous continuous_const).measurableSet
    have heq : (∫⁻z in {z | (D n).function z = (D n).level}, g z ∂(μH[1] : Measure ℂ)) =
        ∫⁻z in {z | (D n).function z = (D n).level}, q z ∂(μH[1] : Measure ℂ) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      exact (indicator_of_mem (show z ∈ P from (hlevel n hz).1) g).symm
    rw [heq]
    exact (D n).cost_finite
  let E : ℕ → WeightedCollar G π B p g := fun n =>
    ⟨(D n).disk, (D n).curve, (D n).function, (D n).level, (D n).fiber_inside,
      (D n).curve_smooth, (D n).curve_embedding, (D n).frontier_eq, (D n).frontier_level,
      (D n).smooth, (D n).regular, (D n).level_good, hcost n⟩
  refine ⟨E, (hD 0).trans inter_subset_left, hnest, hlevelNest, ?_⟩
  intro V hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hrzero : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrzero.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => (hD n).trans ?_⟩
  exact inter_subset_right.trans ((ball_subset_ball (hN n hn).le).trans hball)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereRegularLevelArcs ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_small_sphere_regular_level_arcs {f : ℂ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {t : ℝ} (hreg : IsPlanarRegularValue f t)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hfinite : (∫⁻z in {z | f z = t}, g (z : Sphere) ∂(μH[1] : Measure ℂ)) < ∞)
    {z : ℂ} (hz : f z = t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set Sphere, IsOpen V ∧ (z : Sphere) ∈ V ∧
      ∀x ∈ V ∩ (((↑) : ℂ → Sphere) '' {z | f z = t}),
      ∀y ∈ V ∩ (((↑) : ℂ → Sphere) '' {z | f z = t}),
        ∃ρ : RectifiablePath Sphere, ρ.val ⊥ = x ∧ ρ.val ⊤ = y ∧
          range ρ.val ⊆ ((↑) : ℂ → Sphere) '' {z | f z = t} ∧
          (∫⁻p, g p ∂pathOccupation ρ) < ε := by
  have hgc : Measurable (fun z : ℂ => g (z : Sphere)) :=
    hg.comp OnePoint.continuous_coe.measurable
  obtain ⟨γ, U, hU, hzU, hcover, hrange, hinj, hcost⟩ :=
    exists_finite_cost_regular_level_arc hf hz (hreg z hz)
      (fun z : ℂ => g (z : Sphere)) hfinite
  obtain ⟨L, hL⟩ := finite_sphere_chart_lipschitz_on_compact
    (isCompact_range γ.val.continuous)
  have hγ : ∀s, γ.val s ∈ range γ.val := fun s => mem_range_self s
  let β := lipschitzMappedPath γ ((↑) : ℂ → Sphere) hL hγ
  have hβcost : (∫⁻s, g (β.val s) ∂pathLengthMeasure β) < ∞ := by
    rw [← lintegral_pathOccupation β hg]
    apply lipschitzMappedPath_cost_lt_top γ ((↑) : ℂ → Sphere) hL hγ g hg
    rwa [← lintegral_pathOccupation γ hgc]
  obtain ⟨r, hr⟩ := hcover ⟨hzU, hz⟩
  have hβr : β.val r = (z : Sphere) := congrArg ((↑) : ℂ → Sphere) hr
  have hβinj : Injective β.val := OnePoint.coe_injective.comp hinj
  obtain ⟨W, hW, hrW, hsmall⟩ := exists_small_collar_arcs β g hg hβcost r
    (fun s h => hβinj h) hε
  refine ⟨W ∩ (((↑) : ℂ → Sphere) '' U),
    hW.inter (OnePoint.isOpen_image_coe.mpr hU),
    ⟨hβr ▸ hrW, mem_image_of_mem _ hzU⟩, ?_⟩
  intro x hx y hy
  have hmem : ∀v : Sphere, v ∈ ((↑) : ℂ → Sphere) '' U →
      v ∈ ((↑) : ℂ → Sphere) '' {z | f z = t} → v ∈ range β.val := by
    intro v hvU hv
    obtain ⟨a, ha, rfl⟩ := hv
    have haU : a ∈ U := by
      obtain ⟨b, hb, he⟩ := hvU
      exact (OnePoint.coe_injective he) ▸ hb
    obtain ⟨s, hs⟩ := hcover ⟨haU, ha⟩
    exact ⟨s, congrArg ((↑) : ℂ → Sphere) hs⟩
  obtain ⟨ρ, hρ0, hρ1, hρrange, hρcost⟩ :=
    hsmall x ⟨hx.1.1, hmem x hx.1.2 hx.2⟩ y ⟨hy.1.1, hmem y hy.1.2 hy.2⟩
  refine ⟨ρ, hρ0, hρ1, hρrange.trans ?_, hρcost⟩
  rintro p ⟨s, rfl⟩
  exact ⟨γ.val s, hrange (mem_range_self s), rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ProjectedRegularLevelArcs ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_small_projected_regular_level_arcs
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    {f : ℂ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {t : ℝ}
    (hreg : IsPlanarRegularValue f t)
    (hgood : ∀z, f z = t → (z : Sphere) ∈ d.physicalDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hfinite : (∫⁻z in {z | f z = t}, g (z : Sphere) ∂(μH[1] : Measure ℂ)) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    {z : ℂ} (hz : f z = t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : Set Sphere, IsOpen W ∧ π (z : Sphere) ∈ W ∧
      ∀a ∈ W ∩ (π '' (((↑) : ℂ → Sphere) '' {z | f z = t})),
      ∀b ∈ W ∩ (π '' (((↑) : ℂ → Sphere) '' {z | f z = t})),
        ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧
          range ρ.1.val ⊆ π '' (((↑) : ℂ → Sphere) '' {z | f z = t}) ∧
          physicalTollCost d g m ρ.1 < ε := by
  obtain ⟨V, hV, hzV, hsmall⟩ := exists_small_sphere_regular_level_arcs
    hf hreg g hg hfinite hz hε
  let W : Set Sphere := Subtype.val '' (d.domainEquiv '' (Subtype.val ⁻¹' V))
  have hW : IsOpen W := hU.isOpenMap_subtype_val _
    (d.domainEquiv.isOpenMap _ (hV.preimage continuous_subtype_val))
  have hzW : π (z : Sphere) ∈ W := by
    refine ⟨d.domainEquiv ⟨(z : Sphere), hgood z hz⟩, ?_, he _⟩
    exact ⟨⟨(z : Sphere), hgood z hz⟩, hzV, rfl⟩
  refine ⟨W, hW, hzW, ?_⟩
  intro a ha b hb
  obtain ⟨_, ⟨za, hza, rfl⟩, rfl⟩ := ha.2
  obtain ⟨_, ⟨zb, hzb, rfl⟩, rfl⟩ := hb.2
  have hpre : ∀w : ℂ, f w = t → π (w : Sphere) ∈ W → (w : Sphere) ∈ V := by
    intro w hw hWw
    obtain ⟨u, ⟨v, hv, rfl⟩, hval⟩ := hWw
    have heq : d.domainEquiv v = d.domainEquiv ⟨(w : Sphere), hgood w hw⟩ :=
      Subtype.ext (hval.trans (he ⟨(w : Sphere), hgood w hw⟩).symm)
    have hvw := congrArg Subtype.val (d.domainEquiv.injective heq)
    change (v : Sphere) = (w : Sphere) at hvw
    change (w : Sphere) ∈ V
    rw [← hvw]
    exact hv
  obtain ⟨α, hα0, hα1, hαrange, hαcost⟩ := hsmall (za : Sphere)
    ⟨hpre za hza ha.1, ⟨za, hza, rfl⟩⟩ (zb : Sphere)
    ⟨hpre zb hzb hb.1, ⟨zb, hzb, rfl⟩⟩
  have hα : ∀s, α.val s ∈ d.physicalDomain := by
    intro s
    obtain ⟨w, hw, heq⟩ := hαrange (mem_range_self s)
    exact heq ▸ hgood w hw
  let ρ := finiteProjectedPhysicalPath d.domainEquiv d.basePoint α hα
  have hρval (s : PathTime) : ρ.val s = π (α.val s) := he ⟨α.val s, hα s⟩
  have hzero : boundaryToll ρ.val m = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    exact hm _ (projectDomainPath_mem d.domainEquiv α.val hα s)
  refine ⟨(ρ, fun _ => inactiveTag), projected_physical_path_allowed d hdisj ν N α hα,
    ?_, ?_, ?_, ?_⟩
  · exact (hρval ⊥).trans (congrArg π hα0)
  · exact (hρval ⊤).trans (congrArg π hα1)
  · rintro q ⟨s, rfl⟩
    exact ⟨α.val s, hαrange (mem_range_self s), (hρval s).symm⟩
  · change (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
      boundaryToll ρ.val m < ε
    rw [hzero, add_zero]
    change (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint
      (finiteProjectedPhysicalPath d.domainEquiv d.basePoint α hα)) < ε
    rwa [dyadicPhysicalOccupation_project]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCollarArcs ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_small_weighted_collar_arcs
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    {B : Set Sphere} {p : Sphere}
    (D : WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (hD : IsOpen D.region) {T : Set Sphere}
    (hlevel : {z | D.function z = D.level} ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' T)
    {x : Sphere} (hx : x ∈ frontier D.region) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : Set Sphere, W ∈ 𝓝 x ∧
      ∀a ∈ W ∩ frontier D.region, ∀b ∈ W ∩ frontier D.region,
        ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ T ∧
          physicalTollCost d g m ρ.1 ≤ ε := by
  have hfront := D.frontier_region_subset hπ hD
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hfront hx
  obtain ⟨W, hW, hzW, hsmall⟩ := exists_small_projected_regular_level_arcs
    d hU hdisj π he ν N D.smooth D.regular
    (fun z hz => (D.level_good z hz).1) g hg D.cost_finite m hm hz hε
  refine ⟨W, hW.mem_nhds hzW, ?_⟩
  intro a ha b hb
  obtain ⟨ρ, hρ, hρ0, hρ1, hρrange, hρcost⟩ :=
    hsmall a ⟨ha.1, hfront ha.2⟩ b ⟨hb.1, hfront hb.2⟩
  refine ⟨ρ, hρ, hρ0, hρ1, hρrange.trans ?_, hρcost.le⟩
  rintro y ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact hlevel hw
namespace WeightedCollar
theorem frontier_region_subset_quotient
    (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} {p : Sphere} {g : ℂ → ℝ≥0∞}
    (D : WeightedCollar d.physicalDomain π B p g) (hD : IsOpen D.region) :
    frontier D.region ⊆ d.quotientDomain := by
  intro x hx
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := D.frontier_region_subset hπ hD hx
  rw [← he ⟨(z : Sphere), (D.level_good z hz).1⟩]
  exact (d.domainEquiv _).property
end WeightedCollar
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TwoEndedFragmentGeometry ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public abbrev CollarFragmentIndex := Option (ℕ ⊕ ℕ)
public def collarFragmentLeft {α : Type*} (a b : ℕ → α) : CollarFragmentIndex → α
  | none => a 0
  | some (.inl j) => a (j+1)
  | some (.inr j) => b j
public def collarFragmentRight {α : Type*} (a b : ℕ → α) : CollarFragmentIndex → α
  | none => b 0
  | some (.inl j) => a j
  | some (.inr j) => b (j+1)
theorem monotone_interval_interiors {α : Type*} [LinearOrder α] (b : ℕ → α) (hb : Monotone b) :
    Pairwise (Disjoint on fun j => Ioo (b j) (b (j+1))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hi.2.trans_le (hb (Nat.add_one_le_iff.mpr hlt))).not_ge hj.1.le
  · exact (hj.2.trans_le (hb (Nat.add_one_le_iff.mpr hgt))).not_ge hi.1.le
theorem twoEnded_interval_interiors_disjoint {α : Type*} [LinearOrder α]
    (a b : ℕ → α) (ha : Antitone a) (hb : Monotone b) (hab : a 0 < b 0) :
    Pairwise (Disjoint on fun i => Ioo (collarFragmentLeft a b i) (collarFragmentRight a b i)) := by
  intro i j hij
  have hleft (k : ℕ) : a k ≤ a 0 := ha (Nat.zero_le k)
  have hright (k : ℕ) : b 0 ≤ b k := hb (Nat.zero_le k)
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      cases j with
      | inl k =>
        exact disjoint_left.mpr (fun _ ht hs =>
          (hs.2.trans_le (hleft k)).not_ge ht.1.le)
      | inr k =>
        exact disjoint_left.mpr (fun _ ht hs =>
          (ht.2.trans_le (hright k)).not_ge hs.1.le)
  | some i =>
    cases i with
    | inl k =>
      cases j with
      | none =>
        exact disjoint_left.mpr (fun _ ht hs =>
          (ht.2.trans_le (hleft k)).not_ge hs.1.le)
      | some j =>
        cases j with
        | inl l =>
          exact antitone_interval_interiors a ha (fun h => hij (by rw [h]))
        | inr l =>
          exact disjoint_left.mpr (fun _ ht hs =>
            (ht.2.trans_le ((hleft k).trans (hab.le.trans (hright l)))).not_ge hs.1.le)
    | inr k =>
      cases j with
      | none =>
        exact disjoint_left.mpr (fun _ ht hs =>
          (hs.2.trans_le (hright k)).not_ge ht.1.le)
      | some j =>
        cases j with
        | inl l =>
          exact disjoint_left.mpr (fun _ ht hs =>
            (hs.2.trans_le ((hleft l).trans (hab.le.trans (hright k)))).not_ge ht.1.le)
        | inr l =>
          exact monotone_interval_interiors b hb (fun h => hij (by rw [h]))
variable {X : Type*} [MetricSpace X]
theorem lastEntryTime_monotone (γ : C(PathTime, X)) (W : ℕ → Set X)
    (hW : ∀j, IsOpen (W j)) (hanti : Antitone W) (hstart : γ ⊥ ∉ W 0) :
    Monotone (fun j => lastEntryTime γ (W j)) := by
  have h := firstExitTime_antitone (reversedPath γ) W hW hanti
    ((reversedPath_one γ).symm ▸ hstart)
  intro i j hij
  exact unitInterval.symm_le_symm.mpr (h hij)
theorem lastEntryFragments_strict (γ : C(PathTime, X)) (W : ℕ → Set X)
    (hW : ∀j, IsOpen (W j)) (hnest : ∀j, closure (W (j+1)) ⊆ W j)
    {n : ℕ} (hstart : γ ⊥ ∉ W 0) (hend : γ ⊤ ∈ W (n+1)) {j : ℕ} (hj : j ≤ n) :
    lastEntryTime γ (W j) < lastEntryTime γ (W (j+1)) := by
  have hanti : Antitone W := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  exact lastEntry_strict_nested γ (hW (j+1)) (hW j) (hnest j)
    (fun h => hstart (hanti (Nat.zero_le j) h)) (hanti (Nat.add_le_add_right hj 1) hend)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LastEntryFragmentArray ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public def lastEntryFragmentArray (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) <
      lastEntryTime (Γ n).1.val (W (j+1))) (n j : ℕ) : TaggedPhysicalPath d :=
  if hj : j ≤ n then restrictTaggedPhysicalPath d hU (Γ n) (hcut n j hj) else Γ n
omit [MeasurableSpace X] in
theorem lastEntryFragmentArray_eq (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) <
      lastEntryTime (Γ n).1.val (W (j+1))) {n j : ℕ} (hj : j ≤ n) :
    lastEntryFragmentArray d hU Γ W hcut n j =
      restrictTaggedPhysicalPath d hU (Γ n) (hcut n j hj) := by
  simp only [lastEntryFragmentArray, dif_pos hj]
omit [MeasurableSpace X] in
theorem lastEntryFragmentArray_endpoints (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) <
      lastEntryTime (Γ n).1.val (W (j+1))) {n j : ℕ} (hj : j ≤ n) :
    (lastEntryFragmentArray d hU Γ W hcut n j).1.val ⊥ =
      (Γ n).1.val (lastEntryTime (Γ n).1.val (W j)) ∧
    (lastEntryFragmentArray d hU Γ W hcut n j).1.val ⊤ =
      (Γ n).1.val (lastEntryTime (Γ n).1.val (W (j+1))) := by
  rw [lastEntryFragmentArray_eq d hU Γ W hcut hj]
  exact ⟨restrictTaggedPhysicalPath_zero _ _ _ _, restrictTaggedPhysicalPath_one _ _ _ _⟩
omit [MeasurableSpace X] in
theorem lastEntryFragmentArray_support (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) <
      lastEntryTime (Γ n).1.val (W (j+1)))
    (hW : ∀j, IsOpen (W j)) (hanti : Antitone W)
    (hstart : ∀n, (Γ n).1.val ⊥ ∉ W 0) (hend : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    {n j : ℕ} (hj : j ≤ n) :
    range (lastEntryFragmentArray d hU Γ W hcut n j).1.val ⊆ closure (W j) := by
  rw [lastEntryFragmentArray_eq d hU Γ W hcut hj, restrictTaggedPhysicalPath_range]
  rintro x ⟨t, ht, rfl⟩
  apply lastEntry_final_segment (Γ n).1.val (hW j)
    (fun h => hstart n (hanti (Nat.zero_le j) h))
    (hanti (hj.trans (Nat.le_succ n)) (hend n))
  exact ht.1
variable [MeasurableSingletonClass X]
theorem lastEntryFragmentArray_allowed (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) <
      lastEntryTime (Γ n).1.val (W (j+1)))
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {n j : ℕ} (hj : j ≤ n) :
    AllowedTaggedPath d ν N ((lastEntryFragmentArray d hU Γ W hcut n j).1.val,
      (lastEntryFragmentArray d hU Γ W hcut n j).2) := by
  rw [lastEntryFragmentArray_eq d hU Γ W hcut hj]
  exact restrictTaggedPhysicalPath_allowed d hU ν N (Γ n) (hΓ n) hpoint (hcut n j hj)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FragmentReindexing ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem firstExitFragmentArray_reindex_eventually
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X) (s : ℕ → ℕ) (hs : ∀n, n ≤ s n)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) < firstExitTime (Γ n).1.val (V j))
    (hcutS : ∀n j, j ≤ n → firstExitTime (Γ (s n)).1.val (V (j+1)) < firstExitTime (Γ (s n)).1.val (V j))
    (j : ℕ) : ∀ᶠn in atTop,
    firstExitFragmentArray d hU (fun n => Γ (s n)) V hcutS n j =
      firstExitFragmentArray d hU Γ V hcut (s n) j := by
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [firstExitFragmentArray_eq d hU _ _ hcutS hn,
    firstExitFragmentArray_eq d hU _ _ hcut (hn.trans (hs n))]
theorem lastEntryFragmentArray_reindex_eventually
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X) (s : ℕ → ℕ) (hs : ∀n, n ≤ s n)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)))
    (hcutS : ∀n j, j ≤ n → lastEntryTime (Γ (s n)).1.val (W j) < lastEntryTime (Γ (s n)).1.val (W (j+1)))
    (j : ℕ) : ∀ᶠn in atTop,
    lastEntryFragmentArray d hU (fun n => Γ (s n)) W hcutS n j =
      lastEntryFragmentArray d hU Γ W hcut (s n) j := by
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [lastEntryFragmentArray_eq d hU _ _ hcutS hn,
    lastEntryFragmentArray_eq d hU _ _ hcut (hn.trans (hs n))]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TwoEndedFragmentBudget ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem twoEnded_restricted_budget
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) (a b : ℕ → PathTime)
    (ha : Antitone a) (hb : Monotone b) (hab : a 0 < b 0)
    (F : Finset ℕ) (hleft : ∀j ∈ F, a (j+1) < a j) (hright : ∀j ∈ F, b j < b (j+1))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hmiddle : m (γ.val (a 0)) = 0 ∧ m (γ.val (b 0)) = 0)
    (ham : ∀j ∈ F, m (γ.val (a j)) = 0 ∧ m (γ.val (a (j+1))) = 0)
    (hbm : ∀j ∈ F, m (γ.val (b j)) = 0 ∧ m (γ.val (b (j+1))) = 0) :
    physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ hab) +
      (∑j : F, (physicalTollCost d g m
        (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ (hleft j j.property)) +
        physicalTollCost d g m
        (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ (hright j j.property)))) ≤
      physicalTollCost d g m γ := by
  classical
  let emb : F ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let index : Option (F ⊕ F) ↪ CollarFragmentIndex := (emb.sumMap emb).optionMap
  let l : Option (F ⊕ F) → PathTime := fun i => collarFragmentLeft a b (index i)
  let r : Option (F ⊕ F) → PathTime := fun i => collarFragmentRight a b (index i)
  have hlr (i : Option (F ⊕ F)) : l i < r i := by
    cases i with
    | none => exact hab
    | some i =>
      cases i with
      | inl j => exact hleft j j.property
      | inr j => exact hright j j.property
  have hd : Pairwise (Disjoint on fun i => Ioo (l i) (r i)) := by
    intro i j hij
    exact twoEnded_interval_interiors_disjoint a b ha hb hab (fun h => hij (index.injective h))
  have hml (i : Option (F ⊕ F)) : m (γ.val (l i)) = 0 := by
    cases i with
    | none => exact hmiddle.1
    | some i => cases i with
      | inl j => exact (ham j j.property).2
      | inr j => exact (hbm j j.property).1
  have hmr (i : Option (F ⊕ F)) : m (γ.val (r i)) = 0 := by
    cases i with
    | none => exact hmiddle.2
    | some i => cases i with
      | inl j => exact (ham j j.property).1
      | inr j => exact (hbm j j.property).2
  have h := sum_restricted_physicalTollCost_le d hU γ l r hlr hd g hg m hml hmr
  simpa only [tsum_fintype, Fintype.sum_option, Fintype.sum_sum_type,
    l, r, index, emb, Function.Embedding.optionMap, Function.Embedding.sumMap,
    Function.Embedding.coeFn_mk, Option.map_none, Option.map_some, Sum.map_inl, Sum.map_inr,
    collarFragmentLeft, collarFragmentRight,
    ← Finset.sum_add_distrib] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.OneEndedFragmentBudget ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem oneEnded_restricted_budget
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) (b : ℕ → PathTime)
    (hb : Monotone b) (hprefix : ⊥ < b 0) (F : Finset ℕ)
    (hright : ∀j ∈ F, b j < b (j+1))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hzero : m (γ.val ⊥) = 0) (hb0 : m (γ.val (b 0)) = 0)
    (hbm : ∀j ∈ F, m (γ.val (b j)) = 0 ∧ m (γ.val (b (j+1))) = 0) :
    physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ hprefix) +
      (∑j : F, physicalTollCost d g m
        (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ (hright j j.property))) ≤
      physicalTollCost d g m γ := by
  classical
  let emb : F ↪ ℕ ⊕ ℕ := ⟨fun j => .inr j, fun _ _ h => Subtype.ext (Sum.inr.inj h)⟩
  let index : Option F ↪ CollarFragmentIndex := emb.optionMap
  let a : ℕ → PathTime := fun _ => ⊥
  let l : Option F → PathTime := fun i => collarFragmentLeft a b (index i)
  let r : Option F → PathTime := fun i => collarFragmentRight a b (index i)
  have hlr (i : Option F) : l i < r i := by
    cases i with
    | none => exact hprefix
    | some j => exact hright j j.property
  have hd : Pairwise (Disjoint on fun i => Ioo (l i) (r i)) := by
    intro i j hij
    exact twoEnded_interval_interiors_disjoint a b antitone_const hb hprefix
      (fun h => hij (index.injective h))
  have hml (i : Option F) : m (γ.val (l i)) = 0 := by
    cases i with
    | none => exact hzero
    | some j => exact (hbm j j.property).1
  have hmr (i : Option F) : m (γ.val (r i)) = 0 := by
    cases i with
    | none => exact hb0
    | some j => exact (hbm j j.property).2
  have h := sum_restricted_physicalTollCost_le d hU γ l r hlr hd g hg m hml hmr
  simpa only [tsum_fintype, Fintype.sum_option, l, r, index, emb, a,
    Function.Embedding.optionMap, Function.Embedding.coeFn_mk, Option.map_none, Option.map_some,
    collarFragmentLeft, collarFragmentRight] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LastEntryFragmentProperties ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem lastEntryFragmentArray_frontiers
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)))
    (hW : ∀j, IsOpen (W j)) (hanti : Antitone W)
    (hstart : ∀n, (Γ n).1.val ⊥ ∉ W 0) (hend : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    {n j : ℕ} (hj : j ≤ n) :
    (lastEntryFragmentArray d hU Γ W hcut n j).1.val ⊥ ∈ frontier (W j) ∧
    (lastEntryFragmentArray d hU Γ W hcut n j).1.val ⊤ ∈ frontier (W (j+1)) := by
  rw [(lastEntryFragmentArray_endpoints d hU Γ W hcut hj).1,
    (lastEntryFragmentArray_endpoints d hU Γ W hcut hj).2]
  constructor
  · exact lastEntry_frontier (Γ n).1.val (hW j)
      (fun h => hstart n (hanti (Nat.zero_le j) h))
      (hanti (hj.trans (Nat.le_succ n)) (hend n))
  · exact lastEntry_frontier (Γ n).1.val (hW (j+1))
      (fun h => hstart n (hanti (Nat.zero_le (j+1)) h))
      (hanti (Nat.add_le_add_right hj 1) (hend n))
theorem lastEntry_toll_zero
    (d : PathCodeData X Y) (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hW : ∀j, IsOpen (W j)) (hanti : Antitone W)
    (hstart : ∀n, (Γ n).1.val ⊥ ∉ W 0) (hend : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    (m : X → ℝ≥0∞) (hm : ∀j x, x ∈ frontier (W j) → m x = 0)
    (n j : ℕ) (hj : j ≤ n+1) :
    m ((Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) = 0 := by
  apply hm j
  exact lastEntry_frontier (Γ n).1.val (hW j)
    (fun h => hstart n (hanti (Nat.zero_le j) h)) (hanti hj (hend n))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarFragmentSelection ===
section
open Set Function Filter
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem exists_joint_fragment_limits {X : Type*} [MetricSpace X] [CompactSpace X]
    (p q : ℕ → ℕ → X) (c : ℕ → ℕ → ℝ≥0∞) :
    ∃ (s : ℕ → ℕ) (p₀ q₀ : ℕ → X) (c₀ : ℕ → ℝ≥0∞), StrictMono s ∧
      (∀ j, Tendsto (fun n => p (s n) j) atTop (𝓝 (p₀ j))) ∧
      (∀ j, Tendsto (fun n => q (s n) j) atTop (𝓝 (q₀ j))) ∧
      (∀ j, Tendsto (fun n => c (s n) j) atTop (𝓝 (c₀ j))) := by
  let v : ℕ → ℕ → X × X × ℝ≥0∞ := fun n j => (p n j, q n j, c n j)
  obtain ⟨v₀, _, s, hs, hlim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (v n))
  refine ⟨s, fun j => (v₀ j).1, fun j => (v₀ j).2.1, fun j => (v₀ j).2.2, hs, ?_, ?_, ?_⟩
  · intro j
    exact (continuous_fst.tendsto (v₀ j)).comp (tendsto_pi_nhds.mp hlim j)
  · intro j
    exact (continuous_fst.tendsto (v₀ j).2).comp
      ((continuous_snd.tendsto (v₀ j)).comp (tendsto_pi_nhds.mp hlim j))
  · intro j
    exact (continuous_snd.tendsto (v₀ j).2).comp
      ((continuous_snd.tendsto (v₀ j)).comp (tendsto_pi_nhds.mp hlim j))
theorem fragment_limit_budget (c : ℕ → ℕ → ℝ≥0∞) (c₀ : ℕ → ℝ≥0∞)
    (A : ℕ → ℝ≥0∞) (A₀ : ℝ≥0∞)
    (hc : ∀ j, Tendsto (fun n => c n j) atTop (𝓝 (c₀ j)))
    (hA : Tendsto A atTop (𝓝 A₀))
    (hbudget : ∀ n (F : Finset ℕ), ∑ j ∈ F, c n j ≤ A n) :
    (∑' j, c₀ j) ≤ A₀ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum F (fun j _ => hc j)) hA
    (Eventually.of_forall (fun n => hbudget n F))
theorem exists_close_fragment_selection {X : Type*} [TopologicalSpace X]
    (p q : ℕ → ℕ → X) (c : ℕ → ℕ → ℝ≥0∞)
    (p₀ q₀ : ℕ → X) (c₀ ε : ℕ → ℝ≥0∞)
    (hp : ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (p₀ j)))
    (hq : ∀ j, Tendsto (fun n => q n j) atTop (𝓝 (q₀ j)))
    (hc : ∀ j, Tendsto (fun n => c n j) atTop (𝓝 (c₀ j)))
    (hfinite : ∀ j, c₀ j ≠ ∞) (hε : ∀ j, ε j ≠ 0)
    (U V : ℕ → Set X) (hU : ∀ j, U j ∈ 𝓝 (p₀ j)) (hV : ∀ j, V j ∈ 𝓝 (q₀ j)) :
    ∃ N : ℕ → ℕ, ∀ j, j ≤ N j ∧ p (N j) j ∈ U j ∧ q (N j) j ∈ V j ∧
      c (N j) j ≤ c₀ j + ε j := by
  have hchoose : ∀ j, ∃ n, j ≤ n ∧ p n j ∈ U j ∧ q n j ∈ V j ∧ c n j ≤ c₀ j + ε j := by
    intro j
    have hcost : ∀ᶠ n in atTop, c n j < c₀ j + ε j :=
      (tendsto_order.mp (hc j)).2 _ (ENNReal.lt_add_right (hfinite j) (hε j))
    have hevent : ∀ᶠ n in atTop, j ≤ n ∧ p n j ∈ U j ∧ q n j ∈ V j ∧
        c n j ≤ c₀ j + ε j := by
      filter_upwards [eventually_ge_atTop j, (hp j).eventually (hU j),
        (hq j).eventually (hV j), hcost] with n hn hp' hq' hc'
      exact ⟨hn, hp', hq', hc'.le⟩
    exact hevent.exists
  choose N hN using hchoose
  exact ⟨N, hN⟩
theorem selected_fragment_total_cost (c : ℕ → ℕ → ℝ≥0∞) (N : ℕ → ℕ)
    (c₀ ε : ℕ → ℝ≥0∞) (A η : ℝ≥0∞)
    (hselection : ∀ j, c (N j) j ≤ c₀ j + ε j)
    (hc : (∑' j, c₀ j) ≤ A) (hε : (∑' j, ε j) ≤ η) :
    (∑' j, c (N j) j) ≤ A + η :=
  (ENNReal.tsum_le_tsum hselection).trans
    ((ENNReal.tsum_add).le.trans (add_le_add hc hε))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.EventualFragmentBudget ===
section
open Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem fragment_limit_budget_of_eventually
    (c : ℕ → ℕ → ℝ≥0∞) (c₀ : ℕ → ℝ≥0∞) (A : ℕ → ℝ≥0∞) (A₀ : ℝ≥0∞)
    (hc : ∀j, Tendsto (fun n => c n j) atTop (𝓝 (c₀ j)))
    (hA : Tendsto A atTop (𝓝 A₀))
    (hbudget : ∀F : Finset ℕ, ∀ᶠn in atTop, ∑j ∈ F, c n j ≤ A n) :
    (∑'j, c₀ j) ≤ A₀ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F => le_of_tendsto_of_tendsto
    (tendsto_finsetSum F (fun j _ => hc j)) hA (hbudget F)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.TwoEndedFragmentLimits ===
section
open Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_twoEnded_fragment_limits {X : Type*} [MetricSpace X] [CompactSpace X]
    (x y : ℕ → ℕ → X) (c d : ℕ → ℕ → ℝ≥0∞) (m : ℕ → ℝ≥0∞) :
    ∃ (s : ℕ → ℕ) (x₀ y₀ : ℕ → X) (c₀ d₀ : ℕ → ℝ≥0∞) (m₀ : ℝ≥0∞),
      StrictMono s ∧
      (∀j, Tendsto (fun n => x (s n) j) atTop (𝓝 (x₀ j))) ∧
      (∀j, Tendsto (fun n => y (s n) j) atTop (𝓝 (y₀ j))) ∧
      (∀j, Tendsto (fun n => c (s n) j) atTop (𝓝 (c₀ j))) ∧
      (∀j, Tendsto (fun n => d (s n) j) atTop (𝓝 (d₀ j))) ∧
      Tendsto (fun n => m (s n)) atTop (𝓝 m₀) := by
  let v : ℕ → (ℕ → X × X × ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ :=
    fun n => (fun j => (x n j, y n j, c n j, d n j), m n)
  obtain ⟨v₀, _, s, hs, hv⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (v n))
  have hfirst : Tendsto (fun n => (v (s n)).1) atTop (𝓝 v₀.1) :=
    (continuous_fst.tendsto v₀).comp hv
  have hj (j : ℕ) := tendsto_pi_nhds.mp hfirst j
  have hlast (j : ℕ) := (continuous_snd.tendsto (v₀.1 j)).comp (hj j)
  have hcost (j : ℕ) := (continuous_snd.tendsto (v₀.1 j).2).comp (hlast j)
  exact ⟨s, fun j => (v₀.1 j).1, fun j => (v₀.1 j).2.1,
    fun j => (v₀.1 j).2.2.1, fun j => (v₀.1 j).2.2.2, v₀.2, hs,
    fun j => (continuous_fst.tendsto (v₀.1 j)).comp (hj j),
    fun j => (continuous_fst.tendsto (v₀.1 j).2).comp (hlast j),
    fun j => (continuous_fst.tendsto (v₀.1 j).2.2).comp (hcost j),
    fun j => (continuous_snd.tendsto (v₀.1 j).2.2).comp (hcost j),
    (continuous_snd.tendsto v₀).comp hv⟩
theorem twoEnded_limit_budget_of_eventually
    (c d : ℕ → ℕ → ℝ≥0∞) (m A : ℕ → ℝ≥0∞)
    (c₀ d₀ : ℕ → ℝ≥0∞) (m₀ A₀ : ℝ≥0∞)
    (hc : ∀j, Tendsto (fun n => c n j) atTop (𝓝 (c₀ j)))
    (hd : ∀j, Tendsto (fun n => d n j) atTop (𝓝 (d₀ j)))
    (hm : Tendsto m atTop (𝓝 m₀)) (hA : Tendsto A atTop (𝓝 A₀))
    (hbudget : ∀F : Finset ℕ, ∀ᶠn in atTop, m n + ∑j ∈ F, (c n j + d n j) ≤ A n) :
    m₀ + (∑'j, c₀ j) + (∑'j, d₀ j) ≤ A₀ := by
  rw [add_assoc, ← ENNReal.tsum_add, ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup]
  apply iSup_le
  intro F
  exact le_of_tendsto_of_tendsto
    (hm.add (tendsto_finsetSum F (fun j _ => (hc j).add (hd j)))) hA (hbudget F)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ActualOneEndedBudget ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def prefixFragment (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hprefix : ∀n, ⊥ < lastEntryTime (Γ n).1.val (W 0)) (n : ℕ) : TaggedPhysicalPath d :=
  restrictTaggedPhysicalPath d hU (Γ n) (hprefix n)
theorem actual_oneEnded_finite_budget
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)))
    (hprefix : ∀n, ⊥ < lastEntryTime (Γ n).1.val (W 0))
    (hW : ∀j, IsOpen (W j)) (hanti : Antitone W) (hstart : ∀n, (Γ n).1.val ⊥ ∉ W 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hzero : ∀n, m ((Γ n).1.val ⊥) = 0)
    (hm : ∀n j, j ≤ n+1 → m ((Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) = 0)
    (F : Finset ℕ) {n : ℕ} (hn : ∀j ∈ F, j ≤ n) :
    physicalTollCost d g m (prefixFragment d hU Γ W hprefix n).1 +
      (∑j ∈ F, physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut n j).1) ≤
      physicalTollCost d g m (Γ n).1 := by
  classical
  have h := oneEnded_restricted_budget d hU (Γ n).1
    (fun j => lastEntryTime (Γ n).1.val (W j))
    (lastEntryTime_monotone (Γ n).1.val W hW hanti (hstart n)) (hprefix n) F
    (fun j hj => hcut n j (hn j hj)) g hg m (hzero n) (hm n 0 (Nat.zero_le _))
    (fun j hj => ⟨hm n j ((hn j hj).trans (Nat.le_succ _)),
      hm n (j+1) (Nat.add_le_add_right (hn j hj) 1)⟩)
  have hc (j : F) : physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut n j).1 =
      physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint
        (Γ n).1 (hcut n j (hn j j.property))) := by
    rw [lastEntryFragmentArray_eq d hU Γ W hcut (hn j j.property)]
    rfl
  rw [← Finset.sum_coe_sort F]
  simp_rw [hc]
  exact h
variable [CompactSpace X]
theorem exists_actual_oneEnded_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (W : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)))
    (hprefix : ∀n, ⊥ < lastEntryTime (Γ n).1.val (W 0))
    (hW : ∀j, IsOpen (W j)) (hanti : Antitone W) (hstart : ∀n, (Γ n).1.val ⊥ ∉ W 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hzero : ∀n, m ((Γ n).1.val ⊥) = 0)
    (hm : ∀n j, j ≤ n+1 → m ((Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) = 0)
    (A : ℝ≥0∞) (hA : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A)) :
    ∃ (s : ℕ → ℕ) (x : ℕ → X) (c : ℕ → ℝ≥0∞) (M : ℝ≥0∞), StrictMono s ∧
      (∀j, Tendsto (fun n => (Γ (s n)).1.val (lastEntryTime (Γ (s n)).1.val (W j))) atTop (𝓝 (x j))) ∧
      (∀j, Tendsto (fun n => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut (s n) j).1) atTop (𝓝 (c j))) ∧
      Tendsto (fun n => physicalTollCost d g m (prefixFragment d hU Γ W hprefix (s n)).1) atTop (𝓝 M) ∧
      M + (∑'j, c j) ≤ A := by
  obtain ⟨s, x, _, c, _, M, hs, hx, _, hc, _, hM⟩ := exists_twoEnded_fragment_limits
    (fun n j => (Γ n).1.val (lastEntryTime (Γ n).1.val (W j)))
    (fun n j => (Γ n).1.val (lastEntryTime (Γ n).1.val (W j)))
    (fun n j => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut n j).1)
    (fun _ _ => 0) (fun n => physicalTollCost d g m (prefixFragment d hU Γ W hprefix n).1)
  refine ⟨s, x, c, M, hs, hx, hc, hM, ?_⟩
  have hb := twoEnded_limit_budget_of_eventually
    (fun n j => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut (s n) j).1)
    (fun _ _ => 0) (fun n => physicalTollCost d g m (prefixFragment d hU Γ W hprefix (s n)).1)
    (fun n => physicalTollCost d g m (Γ (s n)).1) c (fun _ => 0) M A
    hc (fun _ => tendsto_const_nhds) hM (hA.comp hs.tendsto_atTop) ?_
  · simpa only [tsum_zero, add_zero] using hb
  · intro F
    filter_upwards [hs.tendsto_atTop.eventually_ge_atTop (F.sup id)] with n hn
    simp only [add_zero]
    apply actual_oneEnded_finite_budget d hU Γ W hcut hprefix hW hanti hstart g hg m hzero hm F
    intro j hj
    exact (Finset.le_sup (f := id) hj).trans hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FivePieceSplicing ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_five_piece_splicing (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (a b c e f : TaggedPhysicalPath d)
    (ha : AllowedTaggedPath d ν N (a.1.val, a.2))
    (hb : AllowedTaggedPath d ν N (b.1.val, b.2))
    (hc : AllowedTaggedPath d ν N (c.1.val, c.2))
    (he : AllowedTaggedPath d ν N (e.1.val, e.2))
    (hf : AllowedTaggedPath d ν N (f.1.val, f.2))
    (hab : a.1.val ⊤ = b.1.val ⊥) (hbc : b.1.val ⊤ = c.1.val ⊥)
    (hce : c.1.val ⊤ = e.1.val ⊥) (hef : e.1.val ⊤ = f.1.val ⊥)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hma : m (a.1.val ⊤) = 0) (hmb : m (b.1.val ⊤) = 0)
    (hmc : m (c.1.val ⊤) = 0) (hme : m (e.1.val ⊤) = 0)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = a.1.val ⊥ ∧ ρ.val ⊤ = f.1.val ⊤ ∧
      interiorPhysicalTollCost d g m ρ = interiorPhysicalTollCost d g m a.1 +
        interiorPhysicalTollCost d g m b.1 + interiorPhysicalTollCost d g m c.1 +
        interiorPhysicalTollCost d g m e.1 + interiorPhysicalTollCost d g m f.1 := by
  obtain ⟨ab, tab, habA, hab0, hab1, habcost⟩ :=
    exists_allowed_joined_interior_cost d hU ν N a b ha hb hab g hg m hma hpoint
  obtain ⟨abc, tabc, habcA, habc0, habc1, habccost⟩ :=
    exists_allowed_joined_interior_cost d hU ν N (ab, tab) c habA hc
      (hab1.trans hbc) g hg m (by rw [hab1]; exact hmb) hpoint
  obtain ⟨abce, tabce, habceA, habce0, habce1, habcecost⟩ :=
    exists_allowed_joined_interior_cost d hU ν N (abc, tabc) e habcA he
      (habc1.trans hce) g hg m (by rw [habc1]; exact hmc) hpoint
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hρcost⟩ :=
    exists_allowed_joined_interior_cost d hU ν N (abce, tabce) f habceA hf
      (habce1.trans hef) g hg m (by rw [habce1]; exact hme) hpoint
  refine ⟨ρ, θ, hρ, hρ0.trans (habce0.trans (habc0.trans hab0)), hρ1, ?_⟩
  rw [hρcost, habcecost, habccost, habcost]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstExitFragmentProperties ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
omit [MeasurableSpace X] in
theorem firstExitFragmentArray_frontiers
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j))
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V)
    (hstart : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    {n j : ℕ} (hj : j ≤ n) :
    (firstExitFragmentArray d hU Γ V hcut n j).1.val ⊥ ∈ frontier (V (j+1)) ∧
    (firstExitFragmentArray d hU Γ V hcut n j).1.val ⊤ ∈ frontier (V j) := by
  rw [(firstExitFragmentArray_endpoints d hU Γ V hcut hj).1,
    (firstExitFragmentArray_endpoints d hU Γ V hcut hj).2]
  constructor
  · exact firstExit_frontier (Γ n).1.val (hV (j+1))
      (hanti (Nat.add_le_add_right hj 1) (hstart n))
      (fun h => hend n (hanti (Nat.zero_le (j+1)) h))
  · exact firstExit_frontier (Γ n).1.val (hV j)
      (hanti (hj.trans (Nat.le_succ n)) (hstart n))
      (fun h => hend n (hanti (Nat.zero_le j) h))
omit [MeasurableSpace X] in
theorem firstExit_toll_zero
    (d : PathCodeData X Y) (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V)
    (hstart : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    (m : X → ℝ≥0∞) (hm : ∀j x, x ∈ frontier (V j) → m x = 0)
    (n j : ℕ) (hj : j ≤ n+1) :
    m ((Γ n).1.val (firstExitTime (Γ n).1.val (V j))) = 0 := by
  apply hm j
  exact firstExit_frontier (Γ n).1.val (hV j) (hanti hj (hstart n))
    (fun h => hend n (hanti (Nat.zero_le j) h))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LinkedFragmentSelection ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_linked_fragment_selection
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (γ : ℕ → ℕ → TaggedPhysicalPath d) (x : ℕ → X) (C T : ℕ → Set X)
    (hΓ : ∀n j, j ≤ n → AllowedTaggedPath d ν N ((γ n j).1.val, (γ n j).2))
    (hstart : ∀n j, j ≤ n → (γ n j).1.val ⊥ ∈ C (j+1))
    (hstop : ∀n j, j ≤ n → (γ n j).1.val ⊤ ∈ C j)
    (hstartlim : ∀j, Tendsto (fun n => (γ n j).1.val ⊥) atTop (𝓝 (x (j+1))))
    (hstoplim : ∀j, Tendsto (fun n => (γ n j).1.val ⊤) atTop (𝓝 (x j)))
    (c ε δ : ℕ → ℝ≥0∞) (A E : ℝ≥0∞) (hA : A < ∞)
    (hcostlim : ∀j, Tendsto (fun n => physicalTollCost d g m (γ n j).1) atTop (𝓝 (c j)))
    (hc : (∑'j, c j) ≤ A) (hε : ∀j, 0 < ε j) (hεsum : (∑'j, ε j) ≤ E)
    (hbridge : ∀j, ∃ U : Set X, U ∈ 𝓝 (x (j+1)) ∧
      ∀a ∈ U ∩ C (j+1), ∀b ∈ U ∩ C (j+1),
        ∃ ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ T j ∧
          physicalTollCost d g m ρ.1 ≤ δ j) :
    ∃ (M : ℕ → ℕ) (b : ℕ → TaggedPhysicalPath d),
      (∀j, j ≤ M j) ∧
      (∀j, AllowedTaggedPath d ν N ((γ (M j) j).1.val, (γ (M j) j).2)) ∧
      (∀j, AllowedTaggedPath d ν N ((b j).1.val, (b j).2)) ∧
      (∀j, (b j).1.val ⊥ = (γ (M (j+1)) (j+1)).1.val ⊤) ∧
      (∀j, (b j).1.val ⊤ = (γ (M j) j).1.val ⊥) ∧
      (∀j, range (b j).1.val ⊆ T j) ∧
      ((∑'j, physicalTollCost d g m (γ (M j) j).1) ≤ A + E) ∧
      ((∑'j, physicalTollCost d g m (b j).1) ≤ ∑'j, δ j) := by
  classical
  choose U hU hlink using hbridge
  let V : ℕ → Set X := fun j => match j with
    | 0 => univ
    | j+1 => U j
  have hV (j : ℕ) : V j ∈ 𝓝 (x j) := by
    cases j with
    | zero => exact univ_mem
    | succ j => exact hU j
  have hfinite (j : ℕ) : c j ≠ ∞ := ne_top_of_le_ne_top hA.ne
    ((ENNReal.le_tsum j).trans hc)
  obtain ⟨M, hM⟩ := exists_close_fragment_selection
    (fun n j => (γ n j).1.val ⊥) (fun n j => (γ n j).1.val ⊤)
    (fun n j => physicalTollCost d g m (γ n j).1)
    (fun j => x (j+1)) x c ε hstartlim hstoplim hcostlim hfinite
    (fun j => (hε j).ne') U V hU hV
  have hlinks (j : ℕ) : ∃ ρ : TaggedPhysicalPath d,
      AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
      ρ.1.val ⊥ = (γ (M (j+1)) (j+1)).1.val ⊤ ∧
      ρ.1.val ⊤ = (γ (M j) j).1.val ⊥ ∧ range ρ.1.val ⊆ T j ∧
      physicalTollCost d g m ρ.1 ≤ δ j := by
    apply hlink j _ ⟨(hM (j+1)).2.2.1, hstop _ _ (hM (j+1)).1⟩
      _ ⟨(hM j).2.1, hstart _ _ (hM j).1⟩
  choose b hb using hlinks
  refine ⟨M, b, fun j => (hM j).1, fun j => hΓ _ _ (hM j).1,
    fun j => (hb j).1, fun j => (hb j).2.1, fun j => (hb j).2.2.1,
    fun j => (hb j).2.2.2.1, ?_, ?_⟩
  · exact selected_fragment_total_cost (fun n j => physicalTollCost d g m (γ n j).1)
      M c ε A E (fun j => (hM j).2.2.2) hc hεsum
  · exact ENNReal.tsum_le_tsum (fun j => (hb j).2.2.2.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarSplicingFromFragments ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_collar_path_from_fragment_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (p : X) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (γ : ℕ → ℕ → TaggedPhysicalPath d) (x : ℕ → X) (C T : ℕ → Set X)
    (hΓ : ∀n j, j ≤ n → AllowedTaggedPath d ν N ((γ n j).1.val, (γ n j).2))
    (hstart : ∀n j, j ≤ n → (γ n j).1.val ⊥ ∈ C (j+1))
    (hstop : ∀n j, j ≤ n → (γ n j).1.val ⊤ ∈ C j)
    (hstartlim : ∀j, Tendsto (fun n => (γ n j).1.val ⊥) atTop (𝓝 (x (j+1))))
    (hstoplim : ∀j, Tendsto (fun n => (γ n j).1.val ⊤) atTop (𝓝 (x j)))
    (c ε δ : ℕ → ℝ≥0∞) (A E F : ℝ≥0∞)
    (hA : A < ∞) (hE : E < ∞) (hF : F < ∞)
    (hcostlim : ∀j, Tendsto (fun n => physicalTollCost d g m (γ n j).1) atTop (𝓝 (c j)))
    (hc : (∑'j, c j) ≤ A) (hε : ∀j, 0 < ε j) (hεsum : (∑'j, ε j) ≤ E)
    (hδsum : (∑'j, δ j) ≤ F)
    (hbridge : ∀j, ∃ U : Set X, U ∈ 𝓝 (x (j+1)) ∧
      ∀a ∈ U ∩ C (j+1), ∀b ∈ U ∩ C (j+1),
        ∃ ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ T j ∧
          physicalTollCost d g m ρ.1 ≤ δ j)
    (hm : ∀n j, j ≤ n → m ((γ n j).1.val ⊥) = 0 ∧ m ((γ n j).1.val ⊤) = 0)
    (hγtail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, ∀n ≥ j, ∀s, (γ n j).1.val s ∈ V)
    (hTtail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, T j ⊆ V)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀y ∈ d.physicalDomain, w ≤ g y)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (k : ℕ) (η : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (η.val, θ) ∧ η.val ⊥ = p ∧ η.val ⊤ = (γ k 0).1.val ⊤ ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint η) +
        timeToll η.val (Ioo (⊥ : PathTime) ⊤) m ≤ A + E + F := by
  obtain ⟨M, b, hM, ha, hb, hleft, hright, hbT, hacost, hbcost⟩ :=
    exists_linked_fragment_selection d ν N g m γ x C T hΓ hstart hstop hstartlim hstoplim
      c ε δ A E hA hcostlim hc hε hεsum hbridge
  let a : ℕ → TaggedPhysicalPath d := fun j => γ (M j) j
  have hatail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, ∀s, (a j).1.val s ∈ V := by
    intro V hV
    obtain ⟨k, hk⟩ := hγtail V hV
    exact ⟨k, fun j hj s => hk j hj (M j) (hM j) s⟩
  have hbtail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, ∀s, (b j).1.val s ∈ V := by
    intro V hV
    obtain ⟨k, hk⟩ := hTtail V hV
    exact ⟨k, fun j hj s => hk j hj (hbT j (mem_range_self s))⟩
  have hb0 (j : ℕ) : m ((b j).1.val ⊥) = 0 := by
    rw [hleft j]
    exact (hm _ _ (hM (j+1))).2
  have hb1 (j : ℕ) : m ((b j).1.val ⊤) = 0 := by
    rw [hright j]
    exact (hm _ _ (hM j)).1
  obtain ⟨η, θ, hη, hη0, hη1, hcost⟩ := exists_allowed_interleaved_collar d hU hG ν N
    p a b ha hb hleft hright hatail hbtail g hg m w hw hpos
    (fun j => (hm _ _ (hM j)).1) (fun j => (hm _ _ (hM j)).2) hb0 hb1
    (A+E) F (ENNReal.add_lt_top.mpr ⟨hA, hE⟩) hF hacost (hbcost.trans hδsum) hpoint
  exact ⟨M 0, η, θ, hη, hη0, hη1, hcost⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LocalizedCollarSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_collar_path_from_fragment_limits_near
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (p : X) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (γ : ℕ → ℕ → TaggedPhysicalPath d) (x : ℕ → X) (C T : ℕ → Set X)
    (hΓ : ∀n j, j ≤ n → AllowedTaggedPath d ν N ((γ n j).1.val, (γ n j).2))
    (hstart : ∀n j, j ≤ n → (γ n j).1.val ⊥ ∈ C (j+1))
    (hstop : ∀n j, j ≤ n → (γ n j).1.val ⊤ ∈ C j)
    (hstartlim : ∀j, Tendsto (fun n => (γ n j).1.val ⊥) atTop (𝓝 (x (j+1))))
    (hstoplim : ∀j, Tendsto (fun n => (γ n j).1.val ⊤) atTop (𝓝 (x j)))
    (c ε δ : ℕ → ℝ≥0∞) (A E F : ℝ≥0∞)
    (hA : A < ∞) (hE : E < ∞) (hF : F < ∞)
    (hcostlim : ∀j, Tendsto (fun n => physicalTollCost d g m (γ n j).1) atTop (𝓝 (c j)))
    (hc : (∑'j, c j) ≤ A) (hε : ∀j, 0 < ε j) (hεsum : (∑'j, ε j) ≤ E)
    (hδsum : (∑'j, δ j) ≤ F)
    (hbridge : ∀j, ∃ U : Set X, U ∈ 𝓝 (x (j+1)) ∧
      ∀a ∈ U ∩ C (j+1), ∀b ∈ U ∩ C (j+1),
        ∃ ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ T j ∧
          physicalTollCost d g m ρ.1 ≤ δ j)
    (hm : ∀n j, j ≤ n → m ((γ n j).1.val ⊥) = 0 ∧ m ((γ n j).1.val ⊤) = 0)
    (hγtail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, ∀n ≥ j, ∀s, (γ n j).1.val s ∈ V)
    (hTtail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, T j ⊆ V)
    (O : Set X) (hO : O ∈ 𝓝 (x 0))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀y ∈ d.physicalDomain, w ≤ g y)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (k : ℕ) (η : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (η.val, θ) ∧ η.val ⊥ = p ∧ η.val ⊤ = (γ k 0).1.val ⊤ ∧ η.val ⊤ ∈ O ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint η) +
        timeToll η.val (Ioo (⊥ : PathTime) ⊤) m ≤ A + E + F := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hstoplim 0).eventually hO)
  let σ : ℕ → ℕ := fun n => n + K
  have hσ : Tendsto σ atTop atTop := tendsto_add_atTop_nat K
  have hle (n : ℕ) : n ≤ σ n := Nat.le_add_right n K
  obtain ⟨k, η, θ, hη, hη0, hη1, hcost⟩ := exists_collar_path_from_fragment_limits
    d hU hG ν N p g hg m (fun n j => γ (σ n) j) x C T
    (fun n j hj => hΓ _ _ (hj.trans (hle n)))
    (fun n j hj => hstart _ _ (hj.trans (hle n)))
    (fun n j hj => hstop _ _ (hj.trans (hle n)))
    (fun j => (hstartlim j).comp hσ) (fun j => (hstoplim j).comp hσ)
    c ε δ A E F hA hE hF (fun j => (hcostlim j).comp hσ) hc hε hεsum hδsum hbridge
    (fun n j hj => hm _ _ (hj.trans (hle n)))
    (by
      intro V hV
      obtain ⟨l, hl⟩ := hγtail V hV
      exact ⟨l, fun j hj n hn s => hl j hj (σ n) (hn.trans (hle n)) s⟩)
    hTtail w hw hpos hpoint
  exact ⟨σ k, η, θ, hη, hη0, hη1, hη1 ▸ hK (σ k) (Nat.le_add_left K k), hcost⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FirstExitFragmentBudget ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem firstExitFragmentArray_finite_budget
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j))
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀n j, j ≤ n+1 → m ((Γ n).1.val (firstExitTime (Γ n).1.val (V j))) = 0)
    (F : Finset ℕ) {n : ℕ} (hn : ∀j ∈ F, j ≤ n) :
    (∑j ∈ F, physicalTollCost d g m (firstExitFragmentArray d hU Γ V hcut n j).1) ≤
      physicalTollCost d g m (Γ n).1 := by
  classical
  rw [← Finset.tsum_subtype]
  have he (j : F) : physicalTollCost d g m (firstExitFragmentArray d hU Γ V hcut n j).1 =
      physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint
        (Γ n).1 (hcut n j (hn j j.property))) := by
    rw [firstExitFragmentArray_eq d hU Γ V hcut (hn j j.property)]
    rfl
  simp_rw [he]
  apply sum_restricted_physicalTollCost_le d hU (Γ n).1
    (fun j : F => firstExitTime (Γ n).1.val (V (j+1)))
    (fun j : F => firstExitTime (Γ n).1.val (V j))
    (fun j => hcut n j (hn j j.property))
  · intro i j hij
    exact firstExitFragments_disjoint (Γ n).1.val V hV hanti (hend n)
      (fun h => hij (Subtype.ext h))
  · exact hg
  · intro j
    exact hm n (j+1) (Nat.add_le_add_right (hn j j.property) 1)
  · intro j
    exact hm n j ((hn j j.property).trans (Nat.le_succ n))
theorem firstExitFragmentArray_limiting_budget
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j))
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀n j, j ≤ n+1 → m ((Γ n).1.val (firstExitTime (Γ n).1.val (V j))) = 0)
    (c : ℕ → ℝ≥0∞) (A : ℝ≥0∞)
    (hc : ∀j, Tendsto (fun n =>
      physicalTollCost d g m (firstExitFragmentArray d hU Γ V hcut n j).1) atTop (𝓝 (c j)))
    (hA : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A)) :
    (∑'j, c j) ≤ A := by
  apply fragment_limit_budget_of_eventually
    (fun n j => physicalTollCost d g m (firstExitFragmentArray d hU Γ V hcut n j).1)
    c (fun n => physicalTollCost d g m (Γ n).1) A hc hA
  intro F
  filter_upwards [eventually_ge_atTop (F.sup id)] with n hn
  apply firstExitFragmentArray_finite_budget d hU Γ V hcut hV hanti hend g hg m hm F
  intro j hj
  exact (Finset.le_sup (f := id) hj).trans hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FirstExitFragmentLimits ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_firstExit_fragment_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j))
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V)
    (hstart : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀n j, j ≤ n+1 → m ((Γ n).1.val (firstExitTime (Γ n).1.val (V j))) = 0)
    (A : ℝ≥0∞) (hA : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A)) :
    ∃ (s : ℕ → ℕ) (x : ℕ → X) (c : ℕ → ℝ≥0∞), StrictMono s ∧
      (∀j, x j ∈ frontier (V j)) ∧
      (∀j, Tendsto (fun n => (firstExitFragmentArray d hU Γ V hcut (s n) j).1.val ⊥)
        atTop (𝓝 (x (j+1)))) ∧
      (∀j, Tendsto (fun n => (firstExitFragmentArray d hU Γ V hcut (s n) j).1.val ⊤)
        atTop (𝓝 (x j))) ∧
      (∀j, Tendsto (fun n => physicalTollCost d g m
        (firstExitFragmentArray d hU Γ V hcut (s n) j).1) atTop (𝓝 (c j))) ∧
      (∑'j, c j) ≤ A := by
  let hit : ℕ → ℕ → X := fun n j => (Γ n).1.val (firstExitTime (Γ n).1.val (V j))
  let cost : ℕ → ℕ → ℝ≥0∞ := fun n j =>
    physicalTollCost d g m (firstExitFragmentArray d hU Γ V hcut n j).1
  obtain ⟨s, _, x, c, hs, _, hx, hc⟩ := exists_joint_fragment_limits hit hit cost
  have hindex (j : ℕ) : ∀ᶠn in atTop, j ≤ s n :=
    hs.tendsto_atTop.eventually_ge_atTop j
  have hxfront (j : ℕ) : x j ∈ frontier (V j) := by
    apply isClosed_frontier.mem_of_tendsto (hx j)
    filter_upwards [hindex j] with n hn
    exact firstExit_frontier (Γ (s n)).1.val (hV j)
      (hanti (hn.trans (Nat.le_succ _)) (hstart (s n)))
      (fun h => hend (s n) (hanti (Nat.zero_le j) h))
  have hstartlim (j : ℕ) : Tendsto
      (fun n => (firstExitFragmentArray d hU Γ V hcut (s n) j).1.val ⊥)
      atTop (𝓝 (x (j+1))) := by
    apply (hx (j+1)).congr'
    filter_upwards [hindex j] with n hn
    exact (firstExitFragmentArray_endpoints d hU Γ V hcut hn).1.symm
  have hstoplim (j : ℕ) : Tendsto
      (fun n => (firstExitFragmentArray d hU Γ V hcut (s n) j).1.val ⊤)
      atTop (𝓝 (x j)) := by
    apply (hx j).congr'
    filter_upwards [hindex j] with n hn
    exact (firstExitFragmentArray_endpoints d hU Γ V hcut hn).2.symm
  refine ⟨s, x, c, hs, hxfront, hstartlim, hstoplim, hc, ?_⟩
  apply fragment_limit_budget_of_eventually (fun n j => cost (s n) j) c
    (fun n => physicalTollCost d g m (Γ (s n)).1) A hc (hA.comp hs.tendsto_atTop)
  intro F
  filter_upwards [hindex (F.sup id)] with n hn
  apply firstExitFragmentArray_finite_budget d hU Γ V hcut hV hanti hend g hg m hm F
  intro j hj
  exact (Finset.le_sup (f := id) hj).trans hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FinalCollarPrescribedLimits ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_final_collar_path_of_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p : X) (V : ℕ → Set X) (hV : ∀j, IsOpen (V j))
    (hnest : ∀j, closure (V (j+1)) ⊆ V j)
    (hshrink : ∀W ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (V j) ⊆ W)
    (hstart : ∀n, (Γ n).1.val ⊥ ∉ V 0) (hend : ∀n, (Γ n).1.val ⊤ ∈ V (n+1))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀j x, x ∈ frontier (V j) → m x = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (x : ℕ → X) (c : ℕ → ℝ≥0∞)
    (hhitlim : ∀j, Tendsto (fun n => (Γ n).1.val (lastEntryTime (Γ n).1.val (V j)))
      atTop (𝓝 (x j)))
    (hclim : ∀hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (V j) <
        lastEntryTime (Γ n).1.val (V (j+1)),
      ∀j, Tendsto (fun n => physicalTollCost d g m
        (lastEntryFragmentArray d hU Γ V hcut n j).1) atTop (𝓝 (c j)))
    (hcsum : (∑'j, c j) ≤ A) (O : Set X) (hO : O ∈ 𝓝 (x 0))
    (hsmall : ∀j z, z ∈ frontier (V (j+1)) → ∀ε : ℝ≥0∞, 0 < ε →
      ∃ W : Set X, W ∈ 𝓝 z ∧
        ∀a ∈ W ∩ frontier (V (j+1)), ∀b ∈ W ∩ frontier (V (j+1)),
          ∃ ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
            ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ closure (V j) ∧
            physicalTollCost d g m ρ.1 ≤ ε)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀y ∈ d.physicalDomain, w ≤ g y)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (α : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (α.val, θ) ∧ α.val ⊥ = p ∧
      α.val ⊤ = (Γ k).1.val (lastEntryTime (Γ k).1.val (V 0)) ∧ α.val ⊤ ∈ O ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint α) +
        timeToll α.val (Ioo (⊥ : PathTime) ⊤) m ≤ A + ENNReal.ofReal η := by
  have hanti : Antitone V := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  have hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (V j) <
      lastEntryTime (Γ n).1.val (V (j+1)) := fun n j hj =>
    lastEntryFragments_strict (Γ n).1.val V hV hnest (hstart n) (hend n) hj
  let γ : ℕ → ℕ → TaggedPhysicalPath d := fun n j =>
    reversedTaggedPhysicalPath d (lastEntryFragmentArray d hU Γ V hcut n j)
  have hzero {n j : ℕ} (hj : j ≤ n) : (γ n j).1.val ⊥ =
      (Γ n).1.val (lastEntryTime (Γ n).1.val (V (j+1))) := by
    change reversedPath (lastEntryFragmentArray d hU Γ V hcut n j).1.val ⊥ = _
    rw [reversedPath_zero]
    exact (lastEntryFragmentArray_endpoints d hU Γ V hcut hj).2
  have hone {n j : ℕ} (hj : j ≤ n) : (γ n j).1.val ⊤ =
      (Γ n).1.val (lastEntryTime (Γ n).1.val (V j)) := by
    change reversedPath (lastEntryFragmentArray d hU Γ V hcut n j).1.val ⊤ = _
    rw [reversedPath_one]
    exact (lastEntryFragmentArray_endpoints d hU Γ V hcut hj).1
  have hfront {n j : ℕ} (hj : j ≤ n) : (γ n j).1.val ⊥ ∈ frontier (V (j+1)) ∧
      (γ n j).1.val ⊤ ∈ frontier (V j) := by
    change reversedPath (lastEntryFragmentArray d hU Γ V hcut n j).1.val ⊥ ∈ _ ∧
      reversedPath (lastEntryFragmentArray d hU Γ V hcut n j).1.val ⊤ ∈ _
    rw [reversedPath_zero, reversedPath_one]
    exact (lastEntryFragmentArray_frontiers d hU Γ V hcut hV hanti hstart hend hj).symm
  have hx (j : ℕ) : x j ∈ frontier (V j) := by
    apply isClosed_frontier.mem_of_tendsto (hhitlim j)
    filter_upwards [eventually_ge_atTop j] with n hn
    exact lastEntry_frontier (Γ n).1.val (hV j)
      (fun h => hstart n (hanti (Nat.zero_le j) h))
      (hanti (hn.trans (Nat.le_succ _)) (hend n))
  have hstartlim (j : ℕ) : Tendsto (fun n => (γ n j).1.val ⊥) atTop (𝓝 (x (j+1))) := by
    apply (hhitlim (j+1)).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (hzero hn).symm
  have hstoplim (j : ℕ) : Tendsto (fun n => (γ n j).1.val ⊤) atTop (𝓝 (x j)) := by
    apply (hhitlim j).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (hone hn).symm
  have hcostlim (j : ℕ) : Tendsto (fun n => physicalTollCost d g m (γ n j).1) atTop (𝓝 (c j)) := by
    convert hclim hcut j using 1
    ext n
    exact physicalTollCost_reversed d g m (lastEntryFragmentArray d hU Γ V hcut n j).1
  have hallowed (n j : ℕ) (hj : j ≤ n) : AllowedTaggedPath d ν N ((γ n j).1.val, (γ n j).2) := by
    change AllowedTaggedPath d ν N (reversedTaggedPath
      ((lastEntryFragmentArray d hU Γ V hcut n j).1.val,
        (lastEntryFragmentArray d hU Γ V hcut n j).2))
    exact allowedTaggedPath_reversed d ν N
      ((lastEntryFragmentArray d hU Γ V hcut n j).1.val,
        (lastEntryFragmentArray d hU Γ V hcut n j).2)
      (lastEntryFragmentArray_allowed d hU Γ V hcut ν N hΓ hpoint hj) hpoint
  obtain ⟨weights, hweights, hsum⟩ := exists_positive_summable_weights ℕ
  let e : ℝ≥0∞ := ENNReal.ofReal (η/2)
  let ε : ℕ → ℝ≥0∞ := fun j => e * weights j
  have hepos : 0 < e := ENNReal.ofReal_pos.mpr (by linarith)
  have hefinite : e < ∞ := ENNReal.ofReal_lt_top
  have hεpos (j : ℕ) : 0 < ε j := ENNReal.mul_pos hepos.ne' (hweights j).ne'
  have hεsum : (∑'j, ε j) ≤ e := by
    change (∑'j, e * weights j) ≤ e
    rw [ENNReal.tsum_mul_left]
    simpa only [mul_one] using mul_le_mul' (le_refl e) hsum
  have htail : ∀W ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, ∀n ≥ j, ∀t, (γ n j).1.val t ∈ W := by
    intro W hW
    obtain ⟨k, hk⟩ := hshrink W hW
    refine ⟨k, fun j hj n hn t => hk j hj ?_⟩
    exact lastEntryFragmentArray_support d hU Γ V hcut hV hanti hstart hend
      hn (mem_range_self (unitInterval.symm t))
  obtain ⟨k, α, θ, hα, hα0, hα1, hαO, hbound⟩ := exists_collar_path_from_fragment_limits_near
    d hU hG ν N p g hg m γ x (fun j => frontier (V j)) (fun j => closure (V j))
    hallowed
    (fun _ _ hj => (hfront hj).1) (fun _ _ hj => (hfront hj).2)
    hstartlim hstoplim c ε ε A e e hA hefinite hefinite hcostlim hcsum hεpos hεsum hεsum
    (fun j => hsmall j (x (j+1)) (hx (j+1)) (ε j) (hεpos j))
    (fun _ j hj => ⟨hm (j+1) _ (hfront hj).1, hm j _ (hfront hj).2⟩)
    htail hshrink O hO w hw hpos hpoint
  refine ⟨k, α, θ, hα, hα0, ?_, hαO, ?_⟩
  · exact hα1.trans (hone (Nat.zero_le k))
  · have he : e + e = ENNReal.ofReal η := by
      dsimp [e]
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ η/2) (by linarith : 0 ≤ η/2)]
      congr 1
      ring
    simpa only [add_assoc, he] using hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.InitialCollarPrescribedLimits ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_initial_collar_path_of_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p : X) (V : ℕ → Set X) (hV : ∀j, IsOpen (V j))
    (hnest : ∀j, closure (V (j+1)) ⊆ V j)
    (hshrink : ∀W ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (V j) ⊆ W)
    (hstart : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀j x, x ∈ frontier (V j) → m x = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (x : ℕ → X) (c : ℕ → ℝ≥0∞)
    (hhitlim : ∀j, Tendsto (fun n => (Γ n).1.val (firstExitTime (Γ n).1.val (V j)))
      atTop (𝓝 (x j)))
    (hclim : ∀hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
        firstExitTime (Γ n).1.val (V j),
      ∀j, Tendsto (fun n => physicalTollCost d g m
        (firstExitFragmentArray d hU Γ V hcut n j).1) atTop (𝓝 (c j)))
    (hcsum : (∑'j, c j) ≤ A) (O : Set X) (hO : O ∈ 𝓝 (x 0))
    (hsmall : ∀j z, z ∈ frontier (V (j+1)) → ∀ε : ℝ≥0∞, 0 < ε →
      ∃ W : Set X, W ∈ 𝓝 z ∧
        ∀a ∈ W ∩ frontier (V (j+1)), ∀b ∈ W ∩ frontier (V (j+1)),
          ∃ ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
            ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ closure (V j) ∧
            physicalTollCost d g m ρ.1 ≤ ε)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀y ∈ d.physicalDomain, w ≤ g y)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (α : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (α.val, θ) ∧ α.val ⊥ = p ∧
      α.val ⊤ = (Γ k).1.val (firstExitTime (Γ k).1.val (V 0)) ∧ α.val ⊤ ∈ O ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint α) +
        timeToll α.val (Ioo (⊥ : PathTime) ⊤) m ≤ A + ENNReal.ofReal η := by
  have hanti : Antitone V := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  have hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j) := fun n j hj =>
    firstExitFragments_strict (Γ n).1.val V hV hnest (hstart n) (hend n) hj
  let γ : ℕ → ℕ → TaggedPhysicalPath d := fun n j => firstExitFragmentArray d hU Γ V hcut n j
  have hfront {n j : ℕ} (hj : j ≤ n) : (γ n j).1.val ⊥ ∈ frontier (V (j+1)) ∧
      (γ n j).1.val ⊤ ∈ frontier (V j) :=
    firstExitFragmentArray_frontiers d hU Γ V hcut hV hanti hstart hend hj
  have hx (j : ℕ) : x j ∈ frontier (V j) := by
    apply isClosed_frontier.mem_of_tendsto (hhitlim j)
    filter_upwards [eventually_ge_atTop j] with n hn
    exact firstExit_frontier (Γ n).1.val (hV j)
      (hanti (hn.trans (Nat.le_succ _)) (hstart n))
      (fun h => hend n (hanti (Nat.zero_le j) h))
  have hstartlim (j : ℕ) : Tendsto (fun n => (γ n j).1.val ⊥) atTop (𝓝 (x (j+1))) := by
    apply (hhitlim (j+1)).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (firstExitFragmentArray_endpoints d hU Γ V hcut hn).1.symm
  have hstoplim (j : ℕ) : Tendsto (fun n => (γ n j).1.val ⊤) atTop (𝓝 (x j)) := by
    apply (hhitlim j).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (firstExitFragmentArray_endpoints d hU Γ V hcut hn).2.symm
  obtain ⟨weights, hweights, hsum⟩ := exists_positive_summable_weights ℕ
  let e : ℝ≥0∞ := ENNReal.ofReal (η/2)
  let ε : ℕ → ℝ≥0∞ := fun j => e * weights j
  have hepos : 0 < e := ENNReal.ofReal_pos.mpr (by linarith)
  have hefinite : e < ∞ := ENNReal.ofReal_lt_top
  have hεpos (j : ℕ) : 0 < ε j := ENNReal.mul_pos hepos.ne' (hweights j).ne'
  have hεsum : (∑'j, ε j) ≤ e := by
    change (∑'j, e * weights j) ≤ e
    rw [ENNReal.tsum_mul_left]
    simpa only [mul_one] using mul_le_mul' (le_refl e) hsum
  have htail : ∀W ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, ∀n ≥ j, ∀t, (γ n j).1.val t ∈ W := by
    intro W hW
    obtain ⟨k, hk⟩ := hshrink W hW
    refine ⟨k, fun j hj n hn t => hk j hj ?_⟩
    exact firstExitFragmentArray_support d hU Γ V hcut hV hanti hstart hend
      hn (mem_range_self t)
  obtain ⟨k, α, θ, hα, hα0, hα1, hαO, hbound⟩ := exists_collar_path_from_fragment_limits_near
    d hU hG ν N p g hg m γ x (fun j => frontier (V j)) (fun j => closure (V j))
    (fun n j hj => firstExitFragmentArray_allowed d hU Γ V hcut ν N hΓ hpoint hj)
    (fun _ _ hj => (hfront hj).1) (fun _ _ hj => (hfront hj).2)
    hstartlim hstoplim c ε ε A e e hA hefinite hefinite (hclim hcut) hcsum hεpos hεsum hεsum
    (fun j => hsmall j (x (j+1)) (hx (j+1)) (ε j) (hεpos j))
    (fun _ j hj => ⟨hm (j+1) _ (hfront hj).1, hm j _ (hfront hj).2⟩)
    htail hshrink O hO w hw hpos hpoint
  refine ⟨k, α, θ, hα, hα0, ?_, hαO, ?_⟩
  · exact hα1.trans (firstExitFragmentArray_endpoints d hU Γ V hcut (Nat.zero_le k)).2
  · have he : e + e = ENNReal.ofReal η := by
      dsimp [e]
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ η/2) (by linarith : 0 ≤ η/2)]
      congr 1
      ring
    simpa only [add_assoc, he] using hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TwoEndedCollarSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def HasShortCollarJoining (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (C T : Set X) : Prop :=
  ∀z ∈ C, ∀ε : ℝ≥0∞, 0 < ε → ∃U : Set X, U ∈ 𝓝 z ∧
    ∀a ∈ U ∩ C, ∀b ∈ U ∩ C, ∃ρ : TaggedPhysicalPath d,
      AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧ ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧
        range ρ.1.val ⊆ T ∧ physicalTollCost d g m ρ.1 ≤ ε
theorem exists_twoEnded_collar_splicing_of_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : X) (V W : ℕ → Set X) (hV : ∀j, IsOpen (V j)) (hW : ∀j, IsOpen (W j))
    (hnestV : ∀j, closure (V (j+1)) ⊆ V j) (hnestW : ∀j, closure (W (j+1)) ⊆ W j)
    (hshrinkV : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (V j) ⊆ O)
    (hshrinkW : ∀O ∈ 𝓝 q, ∃k : ℕ, ∀j ≥ k, closure (W j) ⊆ O)
    (hstartV : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hendV : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    (hstartW : ∀n, (Γ n).1.val ⊥ ∉ W 0) (hendW : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    (hmid : ∀n, firstExitTime (Γ n).1.val (V 0) < lastEntryTime (Γ n).1.val (W 0))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hmV : ∀j z, z ∈ frontier (V j) → m z = 0)
    (hmW : ∀j z, z ∈ frontier (W j) → m z = 0)
    (x y : ℕ → X) (c e : ℕ → ℝ≥0∞) (M A : ℝ≥0∞) (hA : A < ∞)
    (hx : ∀j, Tendsto (fun n => (Γ n).1.val (firstExitTime (Γ n).1.val (V j))) atTop (𝓝 (x j)))
    (hy : ∀j, Tendsto (fun n => (Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) atTop (𝓝 (y j)))
    (hc : ∀hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) < firstExitTime (Γ n).1.val (V j),
      ∀j, Tendsto (fun n => physicalTollCost d g m (firstExitFragmentArray d hU Γ V hcut n j).1) atTop (𝓝 (c j)))
    (he : ∀hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)),
      ∀j, Tendsto (fun n => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut n j).1) atTop (𝓝 (e j)))
    (hM : Tendsto (fun n => physicalTollCost d g m (restrictTaggedPhysicalPath d hU (Γ n) (hmid n)).1) atTop (𝓝 M))
    (hbudget : M + (∑'j, c j) + (∑'j, e j) ≤ A)
    (hsmallV : ∀j, HasShortCollarJoining d ν N g m (frontier (V (j+1))) (closure (V j)))
    (hsmallW : ∀j, HasShortCollarJoining d ν N g m (frontier (W (j+1))) (closure (W j)))
    (houterV : HasShortCollarJoining d ν N g m (frontier (V 0)) univ)
    (houterW : HasShortCollarJoining d ν N g m (frontier (W 0)) univ)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η := by
  have haV : Antitone V := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnestV j))
  have haW : Antitone W := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnestW j))
  have hfrontV (n : ℕ) : (Γ n).1.val (firstExitTime (Γ n).1.val (V 0)) ∈ frontier (V 0) :=
    firstExit_frontier (Γ n).1.val (hV 0) (haV (Nat.zero_le _) (hstartV n)) (hendV n)
  have hfrontW (n : ℕ) : (Γ n).1.val (lastEntryTime (Γ n).1.val (W 0)) ∈ frontier (W 0) :=
    lastEntry_frontier (Γ n).1.val (hW 0) (hstartW n) (haW (Nat.zero_le _) (hendW n))
  have hx0 : x 0 ∈ frontier (V 0) :=
    isClosed_frontier.mem_of_tendsto (hx 0) (Eventually.of_forall hfrontV)
  have hy0 : y 0 ∈ frontier (W 0) :=
    isClosed_frontier.mem_of_tendsto (hy 0) (Eventually.of_forall hfrontW)
  have hfinite := hbudget.trans_lt hA
  have hMfin : M < ∞ := (ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp hfinite).1).1
  have hCfin : (∑'j, c j) < ∞ := (ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp hfinite).1).2
  have hEfin : (∑'j, e j) < ∞ := (ENNReal.add_lt_top.mp hfinite).2
  let ε : ℝ≥0∞ := ENNReal.ofReal (η/5)
  have hδ : 0 < η/5 := by positivity
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨O, hO, hjoinV⟩ := houterV (x 0) hx0 ε hε
  obtain ⟨P, hP, hjoinW⟩ := houterW (y 0) hy0 ε hε
  obtain ⟨i, α, θα, hα, hα0, hα1, hαO, hαcost⟩ := exists_initial_collar_path_of_limits
    d hU hG ν N Γ hΓ p V hV hnestV hshrinkV hstartV hendV g hg m hmV
    (∑'j, c j) hCfin x c hx hc le_rfl O hO hsmallV w hw hpos hpoint hδ
  obtain ⟨j, β, θβ, hβ, hβ0, hβ1, hβP, hβcost⟩ := exists_final_collar_path_of_limits
    d hU hG ν N Γ hΓ q W hW hnestW hshrinkW hstartW hendW g hg m hmW
    (∑'j, e j) hEfin y e hy he le_rfl P hP hsmallW w hw hpos hpoint hδ
  have hMc : ∀ᶠn in atTop, physicalTollCost d g m (restrictTaggedPhysicalPath d hU (Γ n) (hmid n)).1 < M + ε :=
    (tendsto_order.mp hM).2 _ (ENNReal.lt_add_right hMfin.ne hε.ne')
  obtain ⟨k, hkO, hkP, hkcost⟩ :=
    (((hx 0).eventually hO).and (((hy 0).eventually hP).and hMc)).exists
  let μ := restrictTaggedPhysicalPath d hU (Γ k) (hmid k)
  have hμ : AllowedTaggedPath d ν N (μ.1.val, μ.2) :=
    restrictTaggedPhysicalPath_allowed d hU ν N (Γ k) (hΓ k) hpoint (hmid k)
  have hμ0 : μ.1.val ⊥ = (Γ k).1.val (firstExitTime (Γ k).1.val (V 0)) :=
    restrictTaggedPhysicalPath_zero d hU (Γ k) (hmid k)
  have hμ1 : μ.1.val ⊤ = (Γ k).1.val (lastEntryTime (Γ k).1.val (W 0)) :=
    restrictTaggedPhysicalPath_one d hU (Γ k) (hmid k)
  obtain ⟨a, ha, ha0, ha1, _, hacost⟩ := hjoinV (α.val ⊤)
    ⟨hαO, hα1.symm ▸ hfrontV i⟩ (μ.1.val ⊥) ⟨hμ0.symm ▸ hkO, hμ0.symm ▸ hfrontV k⟩
  obtain ⟨b, hb, hb0, hb1, _, hbcost⟩ := hjoinW (μ.1.val ⊤)
    ⟨hμ1.symm ▸ hkP, hμ1.symm ▸ hfrontW k⟩ (β.val ⊤) ⟨hβP, hβ1.symm ▸ hfrontW j⟩
  obtain ⟨βr, θr, hβr, hβr0, hβr1, hβrcost⟩ :=
    exists_allowed_reversed_interior_cost d ν N (β, θβ) hβ g m hpoint
  have hαm : m (α.val ⊤) = 0 := by rw [hα1]; exact hmV 0 _ (hfrontV i)
  have hμm0 : m (μ.1.val ⊥) = 0 := by rw [hμ0]; exact hmV 0 _ (hfrontV k)
  have hμm1 : m (μ.1.val ⊤) = 0 := by rw [hμ1]; exact hmW 0 _ (hfrontW k)
  have hβm : m (β.val ⊤) = 0 := by rw [hβ1]; exact hmW 0 _ (hfrontW j)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hρcost⟩ := exists_allowed_five_piece_splicing d hU ν N
    (α, θα) a μ b (βr, θr) hα ha hμ hb hβr ha0.symm ha1 hb0.symm
    (hb1.trans hβr0.symm) g hg m hαm (by rw [ha1]; exact hμm0) hμm1
    (by rw [hb1]; exact hβm) hpoint
  refine ⟨ρ, θ, hρ, hρ0.trans hα0, hρ1.trans (hβr1.trans hβ0), ?_⟩
  have hεsum : ε + ε + ε + ε + ε = ENNReal.ofReal η := by
    dsimp [ε]
    rw [← ENNReal.ofReal_add hδ.le hδ.le,
      ← ENNReal.ofReal_add (by positivity) hδ.le,
      ← ENNReal.ofReal_add (by positivity) hδ.le,
      ← ENNReal.ofReal_add (by positivity) hδ.le]
    congr 1
    ring
  calc
    interiorPhysicalTollCost d g m ρ = _ := hρcost
    _ ≤ (((∑'j, c j) + ε) + ε + (M + ε) + ε + ((∑'j, e j) + ε)) := by
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · exact add_le_add hαcost ((interiorPhysicalTollCost_le_full d g m a.1).trans hacost)
          · exact (interiorPhysicalTollCost_le_full d g m μ.1).trans hkcost.le
        · exact (interiorPhysicalTollCost_le_full d g m b.1).trans hbcost
      · rw [hβrcost]
        exact hβcost
    _ = (M + (∑'j, c j) + (∑'j, e j)) + (ε + ε + ε + ε + ε) := by ac_rfl
    _ ≤ A + ENNReal.ofReal η := by rw [hεsum]; exact add_le_add hbudget le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OneEndedCollarSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_oneEnded_collar_splicing_of_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set X) (hF : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : X) (W : ℕ → Set X) (hW : ∀j, IsOpen (W j))
    (hnest : ∀j, closure (W (j+1)) ⊆ W j)
    (hshrink : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (W j) ⊆ O)
    (hstart : ∀n, (Γ n).1.val ⊥ ∉ W 0) (hend : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    (hprefix : ∀n, ⊥ < lastEntryTime (Γ n).1.val (W 0))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀j z, z ∈ frontier (W j) → m z = 0) (hzero : ∀n, m ((Γ n).1.val ⊥) = 0)
    (x : ℕ → X) (c : ℕ → ℝ≥0∞) (M A : ℝ≥0∞) (hA : A < ∞)
    (hx : ∀j, Tendsto (fun n => (Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) atTop (𝓝 (x j)))
    (hc : ∀hcut : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)),
      ∀j, Tendsto (fun n => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hcut n j).1) atTop (𝓝 (c j)))
    (hM : Tendsto (fun n => physicalTollCost d g m (prefixFragment d hU Γ W hprefix n).1) atTop (𝓝 M))
    (hbudget : M + (∑'j, c j) ≤ A)
    (hsmall : ∀j, HasShortCollarJoining d ν N g m (frontier (W (j+1))) (closure (W j)))
    (houter : HasShortCollarJoining d ν N g m (frontier (W 0)) univ)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η := by
  have ha : Antitone W := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  have hfront (n : ℕ) : (Γ n).1.val (lastEntryTime (Γ n).1.val (W 0)) ∈ frontier (W 0) :=
    lastEntry_frontier (Γ n).1.val (hW 0) (hstart n) (ha (Nat.zero_le _) (hend n))
  have hx0 : x 0 ∈ frontier (W 0) :=
    isClosed_frontier.mem_of_tendsto (hx 0) (Eventually.of_forall hfront)
  have hfinite := hbudget.trans_lt hA
  have hMfin : M < ∞ := (ENNReal.add_lt_top.mp hfinite).1
  have hCfin : (∑'j, c j) < ∞ := (ENNReal.add_lt_top.mp hfinite).2
  let ε : ℝ≥0∞ := ENNReal.ofReal (η/3)
  have hδ : 0 < η/3 := by positivity
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨O, hO, hjoin⟩ := houter (x 0) hx0 ε hε
  obtain ⟨i, β, θβ, hβ, hβ0, hβ1, hβO, hβcost⟩ := exists_final_collar_path_of_limits
    d hU hG ν N Γ hΓ p W hW hnest hshrink hstart hend g hg m hm
    (∑'j, c j) hCfin x c hx hc le_rfl O hO hsmall w hw hpos hpoint hδ
  have hMc : ∀ᶠn in atTop, physicalTollCost d g m (prefixFragment d hU Γ W hprefix n).1 < M + ε :=
    (tendsto_order.mp hM).2 _ (ENNReal.lt_add_right hMfin.ne hε.ne')
  obtain ⟨k, hkO, hkcost⟩ := (((hx 0).eventually hO).and hMc).exists
  let α := prefixFragment d hU Γ W hprefix k
  have hα : AllowedTaggedPath d ν N (α.1.val, α.2) :=
    restrictTaggedPhysicalPath_allowed d hU ν N (Γ k) (hΓ k) hpoint (hprefix k)
  have hα0 : α.1.val ⊥ = (Γ k).1.val ⊥ := restrictTaggedPhysicalPath_zero d hU (Γ k) (hprefix k)
  have hα1 : α.1.val ⊤ = (Γ k).1.val (lastEntryTime (Γ k).1.val (W 0)) :=
    restrictTaggedPhysicalPath_one d hU (Γ k) (hprefix k)
  obtain ⟨a, haA, ha0, ha1, _, hacost⟩ := hjoin (α.1.val ⊤)
    ⟨hα1.symm ▸ hkO, hα1.symm ▸ hfront k⟩ (β.val ⊤) ⟨hβO, hβ1.symm ▸ hfront i⟩
  obtain ⟨βr, θr, hβr, hβr0, hβr1, hβrcost⟩ :=
    exists_allowed_reversed_interior_cost d ν N (β, θβ) hβ g m hpoint
  have hαm : m (α.1.val ⊤) = 0 := by rw [hα1]; exact hm 0 _ (hfront k)
  have ham : m (a.1.val ⊤) = 0 := by rw [ha1, hβ1]; exact hm 0 _ (hfront i)
  obtain ⟨αa, θαa, hαa, hαa0, hαa1, hαacost⟩ :=
    exists_allowed_joined_interior_cost d hU ν N α a hα haA ha0.symm g hg m hαm hpoint
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hρcost⟩ :=
    exists_allowed_joined_interior_cost d hU ν N (αa, θαa) (βr, θr) hαa hβr
      (hαa1.trans (ha1.trans hβr0.symm)) g hg m (by rw [hαa1]; exact ham) hpoint
  have hstartρ : ρ.val ⊥ = (Γ k).1.val ⊥ := hρ0.trans (hαa0.trans hα0)
  refine ⟨ρ, θ, hρ, hstartρ.symm ▸ hF k, hρ1.trans (hβr1.trans hβ0), ?_⟩
  rw [preterminalToll_eq_interior_of_initial_zero ρ.val m (by rw [hstartρ]; exact hzero k)]
  change interiorPhysicalTollCost d g m ρ ≤ _
  have hεsum : ε + ε + ε = ENNReal.ofReal η := by
    dsimp [ε]
    rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
    congr 1
    ring
  calc
    interiorPhysicalTollCost d g m ρ =
        interiorPhysicalTollCost d g m α.1 + interiorPhysicalTollCost d g m a.1 +
          interiorPhysicalTollCost d g m β := by rw [hρcost, hαacost, hβrcost]
    _ ≤ (M + ε) + ε + ((∑'j, c j) + ε) :=
      add_le_add (add_le_add ((interiorPhysicalTollCost_le_full d g m α.1).trans hkcost.le)
        ((interiorPhysicalTollCost_le_full d g m a.1).trans hacost)) hβcost
    _ = (M + (∑'j, c j)) + (ε + ε + ε) := by ac_rfl
    _ ≤ A + ENNReal.ofReal η := by rw [hεsum]; exact add_le_add hbudget le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ActualOneEndedSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_actual_oneEnded_collar_splicing
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set X) (hF : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : X) (W : ℕ → Set X) (hW : ∀j, IsOpen (W j))
    (hnest : ∀j, closure (W (j+1)) ⊆ W j)
    (hshrink : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (W j) ⊆ O)
    (hstart : ∀n, (Γ n).1.val ⊥ ∉ closure (W 0)) (hend : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀j z, z ∈ frontier (W j) → m z = 0) (hzero : ∀n, m ((Γ n).1.val ⊥) = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (hsmall : ∀j, HasShortCollarJoining d ν N g m (frontier (W (j+1))) (closure (W j)))
    (houter : HasShortCollarJoining d ν N g m (frontier (W 0)) univ)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η := by
  have ha : Antitone W := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  have hstart' (n : ℕ) : (Γ n).1.val ⊥ ∉ W 0 := fun h => hstart n (subset_closure h)
  have hfront (n : ℕ) := lastEntry_frontier (Γ n).1.val (hW 0) (hstart' n)
    (ha (Nat.zero_le _) (hend n))
  have hprefix (n : ℕ) : ⊥ < lastEntryTime (Γ n).1.val (W 0) := by
    apply bot_lt_iff_ne_bot.mpr
    intro h
    have hf := frontier_subset_closure (hfront n)
    rw [h] at hf
    exact hstart n hf
  have hcut (n j : ℕ) (hj : j ≤ n) :=
    lastEntryFragments_strict (Γ n).1.val W hW hnest (hstart' n) (hend n) hj
  obtain ⟨s, x, c, M, hs, hx, hc, hM, hbudget⟩ := exists_actual_oneEnded_limits
    d hU Γ W hcut hprefix hW ha hstart' g hg m hzero
    (lastEntry_toll_zero d Γ W hW ha hstart' hend m hm) A hcost
  let Γs : ℕ → TaggedPhysicalPath d := fun n => Γ (s n)
  apply exists_oneEnded_collar_splicing_of_limits d hU hG ν N Γs (fun n => hΓ (s n))
    F (fun n => hF (s n)) p W hW hnest hshrink (fun n => hstart' (s n))
    (fun n => ha (Nat.add_le_add_right (hs.id_le n) 1) (hend (s n)))
    (fun n => hprefix (s n)) g hg m hm (fun n => hzero (s n)) x c M A hA hx
  · intro hcutS j
    apply (hc j).congr'
    filter_upwards [lastEntryFragmentArray_reindex_eventually d hU Γ W s hs.id_le hcut hcutS j] with n hn
    exact congrArg (fun P : TaggedPhysicalPath d => physicalTollCost d g m P.1) hn.symm
  · exact hM
  · exact hbudget
  · exact hsmall
  · exact houter
  · exact hw
  · exact hpos
  · exact hpoint
  · exact hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarEndpointSubsequence ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_subsequence_in_nested_endpoint_neighborhoods
    {X : Type*} [TopologicalSpace X] (x y : ℕ → X) {p q : X}
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (V W : ℕ → Set X) (hV : ∀j, V j ∈ 𝓝 p) (hW : ∀j, W j ∈ 𝓝 q) :
    ∃s : ℕ → ℕ, StrictMono s ∧ ∀n, x (s n) ∈ V (n+1) ∧ y (s n) ∈ W (n+1) := by
  have hchoose : ∀n N : ℕ, ∃k, N < k ∧ x k ∈ V (n+1) ∧ y k ∈ W (n+1) := by
    intro n N
    exact ((eventually_gt_atTop N).and
      ((hx.eventually (hV (n+1))).and (hy.eventually (hW (n+1))))).exists
  choose f hf using hchoose
  let s : ℕ → ℕ := Nat.rec (f 0 0) (fun n k => f (n+1) k)
  have hsucc (n : ℕ) : s (n+1) = f (n+1) (s n) := rfl
  refine ⟨s, strictMono_nat_of_lt_succ (fun n => ?_), ?_⟩
  · rw [hsucc]
    exact (hf (n+1) (s n)).1
  · intro n
    cases n with
    | zero => exact (hf 0 0).2
    | succ n => exact (hf (n+1) (s n)).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedOneEndedSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_weighted_oneEnded_splicing
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (hnest : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hshrink : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hlevel : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hDF : Disjoint F (closure (D 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η := by
  have hD (j : ℕ) : IsOpen (D j).region := (D j).isOpen_region hπ hclosed hsurj hr
  have hDn (j : ℕ) : (D j).region ∈ 𝓝 p :=
    (hD j).mem_nhds ((D j).point_mem_region hsurj hp)
  obtain ⟨s, hs, hsends⟩ := exists_subsequence_in_nested_endpoint_neighborhoods
    (fun n => (Γ n).1.val ⊤) (fun n => (Γ n).1.val ⊤) hend hend
    (fun j => (D j).region) (fun j => (D j).region) hDn hDn
  apply exists_actual_oneEnded_collar_splicing d hU hG ν N (fun n => Γ (s n))
    (fun n => hΓ (s n)) F (fun n => hstart (s n)) p (fun j => (D j).region)
    hD hnest hshrink
    (fun n hx => Set.disjoint_left.mp hDF (hstart (s n)) hx)
    (fun n => (hsends n).1) g hg m
    (fun j z hz => hm z ((D j).frontier_region_subset_quotient d π hπ he (hD j) hz))
    (fun n => hm _ (hF (hstart (s n)))) A hA (hcost.comp hs.tendsto_atTop)
  · intro j z hz ε hε
    exact exists_small_weighted_collar_arcs d hU hdisj π hπ he ν N g hg m hm
      (D (j+1)) (hD (j+1)) (T := closure (D j).region)
      (fun z hz => (show π (z : Sphere) ∈ closure (D j).region from subset_closure (hlevel j hz))) hz hε
  · intro z hz ε hε
    exact exists_small_weighted_collar_arcs d hU hdisj π hπ he ν N g hg m hm
      (D 0) (hD 0) (T := univ) (fun _ _ => mem_univ _) hz hε
  · exact hw
  · exact hpos
  · exact hpoint
  · exact hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalEnergyOneEndedSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_oneEnded_splicing_of_local_energy
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (O : Set Sphere) (hO : IsOpen O) (hpO : p ∈ O) (hFO : Disjoint F O)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hgO : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' O, g (z : Sphere) ^ 2) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η := by
  have hgc : Measurable (fun z : ℂ => g (z : Sphere)) :=
    hg.comp OnePoint.continuous_coe.measurable
  obtain ⟨D, hD0, hDn, hDl, hDs⟩ := exists_shrinking_local_weighted_collars
    hcoarea hsard hsch d.physicalDomain π hπ hclosed hsurj hr hB hTD hbad
    hpB hp hO hpO (fun z : ℂ => g (z : Sphere)) hgc hgO
  exact exists_weighted_oneEnded_splicing d hU hG hdisj π hπ hclosed hsurj hr he ν N
    Γ hΓ F hF hstart p hp hend g hg m hm D hDn hDs hDl
    (hFO.mono_right hD0) A hA hcost w hw hpos hpoint hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ActualTwoEndedBudget ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def middleFragment (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V W : ℕ → Set X)
    (hmid : ∀n, firstExitTime (Γ n).1.val (V 0) < lastEntryTime (Γ n).1.val (W 0))
    (n : ℕ) : TaggedPhysicalPath d := restrictTaggedPhysicalPath d hU (Γ n) (hmid n)
theorem actual_twoEnded_finite_budget
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V W : ℕ → Set X)
    (hleft : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) < firstExitTime (Γ n).1.val (V j))
    (hright : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)))
    (hmid : ∀n, firstExitTime (Γ n).1.val (V 0) < lastEntryTime (Γ n).1.val (W 0))
    (hV : ∀j, IsOpen (V j)) (hW : ∀j, IsOpen (W j))
    (hantiV : Antitone V) (hantiW : Antitone W)
    (hendV : ∀n, (Γ n).1.val ⊤ ∉ V 0) (hstartW : ∀n, (Γ n).1.val ⊥ ∉ W 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hmV : ∀n j, j ≤ n+1 → m ((Γ n).1.val (firstExitTime (Γ n).1.val (V j))) = 0)
    (hmW : ∀n j, j ≤ n+1 → m ((Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) = 0)
    (F : Finset ℕ) {n : ℕ} (hn : ∀j ∈ F, j ≤ n) :
    physicalTollCost d g m (middleFragment d hU Γ V W hmid n).1 +
      (∑j ∈ F, (physicalTollCost d g m (firstExitFragmentArray d hU Γ V hleft n j).1 +
        physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hright n j).1)) ≤
      physicalTollCost d g m (Γ n).1 := by
  classical
  have h := twoEnded_restricted_budget d hU (Γ n).1
    (fun j => firstExitTime (Γ n).1.val (V j)) (fun j => lastEntryTime (Γ n).1.val (W j))
    (firstExitTime_antitone (Γ n).1.val V hV hantiV (hendV n))
    (lastEntryTime_monotone (Γ n).1.val W hW hantiW (hstartW n)) (hmid n) F
    (fun j hj => hleft n j (hn j hj)) (fun j hj => hright n j (hn j hj)) g hg m
    ⟨hmV n 0 (Nat.zero_le _), hmW n 0 (Nat.zero_le _)⟩
    (fun j hj => ⟨hmV n j ((hn j hj).trans (Nat.le_succ _)),
      hmV n (j+1) (Nat.add_le_add_right (hn j hj) 1)⟩)
    (fun j hj => ⟨hmW n j ((hn j hj).trans (Nat.le_succ _)),
      hmW n (j+1) (Nat.add_le_add_right (hn j hj) 1)⟩)
  have hcost (j : F) :
      physicalTollCost d g m (firstExitFragmentArray d hU Γ V hleft n j).1 +
        physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hright n j).1 =
      physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint
        (Γ n).1 (hleft n j (hn j j.property))) +
      physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint
        (Γ n).1 (hright n j (hn j j.property))) := by
    rw [firstExitFragmentArray_eq d hU Γ V hleft (hn j j.property),
      lastEntryFragmentArray_eq d hU Γ W hright (hn j j.property)]
    rfl
  rw [← Finset.sum_coe_sort F]
  simp_rw [hcost]
  exact h
variable [CompactSpace X]
theorem exists_actual_twoEnded_limits
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V W : ℕ → Set X)
    (hleft : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) < firstExitTime (Γ n).1.val (V j))
    (hright : ∀n j, j ≤ n → lastEntryTime (Γ n).1.val (W j) < lastEntryTime (Γ n).1.val (W (j+1)))
    (hmid : ∀n, firstExitTime (Γ n).1.val (V 0) < lastEntryTime (Γ n).1.val (W 0))
    (hV : ∀j, IsOpen (V j)) (hW : ∀j, IsOpen (W j))
    (hantiV : Antitone V) (hantiW : Antitone W)
    (hendV : ∀n, (Γ n).1.val ⊤ ∉ V 0) (hstartW : ∀n, (Γ n).1.val ⊥ ∉ W 0)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hmV : ∀n j, j ≤ n+1 → m ((Γ n).1.val (firstExitTime (Γ n).1.val (V j))) = 0)
    (hmW : ∀n j, j ≤ n+1 → m ((Γ n).1.val (lastEntryTime (Γ n).1.val (W j))) = 0)
    (A : ℝ≥0∞) (hA : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A)) :
    ∃ (s : ℕ → ℕ) (x y : ℕ → X) (c e : ℕ → ℝ≥0∞) (M : ℝ≥0∞), StrictMono s ∧
      (∀j, Tendsto (fun n => (Γ (s n)).1.val (firstExitTime (Γ (s n)).1.val (V j))) atTop (𝓝 (x j))) ∧
      (∀j, Tendsto (fun n => (Γ (s n)).1.val (lastEntryTime (Γ (s n)).1.val (W j))) atTop (𝓝 (y j))) ∧
      (∀j, Tendsto (fun n => physicalTollCost d g m (firstExitFragmentArray d hU Γ V hleft (s n) j).1) atTop (𝓝 (c j))) ∧
      (∀j, Tendsto (fun n => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hright (s n) j).1) atTop (𝓝 (e j))) ∧
      Tendsto (fun n => physicalTollCost d g m (middleFragment d hU Γ V W hmid (s n)).1) atTop (𝓝 M) ∧
      M + (∑'j, c j) + (∑'j, e j) ≤ A := by
  obtain ⟨s, x, y, c, e, M, hs, hx, hy, hc, he, hM⟩ := exists_twoEnded_fragment_limits
    (fun n j => (Γ n).1.val (firstExitTime (Γ n).1.val (V j)))
    (fun n j => (Γ n).1.val (lastEntryTime (Γ n).1.val (W j)))
    (fun n j => physicalTollCost d g m (firstExitFragmentArray d hU Γ V hleft n j).1)
    (fun n j => physicalTollCost d g m (lastEntryFragmentArray d hU Γ W hright n j).1)
    (fun n => physicalTollCost d g m (middleFragment d hU Γ V W hmid n).1)
  refine ⟨s, x, y, c, e, M, hs, hx, hy, hc, he, hM, ?_⟩
  apply twoEnded_limit_budget_of_eventually _ _ _ _ c e M A hc he hM (hA.comp hs.tendsto_atTop)
  intro F
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop (F.sup id)] with n hn
  apply actual_twoEnded_finite_budget d hU Γ V W hleft hright hmid hV hW hantiV hantiW
    hendV hstartW g hg m hmV hmW F
  intro j hj
  exact (Finset.le_sup (f := id) hj).trans hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ActualTwoEndedSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_actual_twoEnded_collar_splicing
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : X) (V W : ℕ → Set X) (hV : ∀j, IsOpen (V j)) (hW : ∀j, IsOpen (W j))
    (hnestV : ∀j, closure (V (j+1)) ⊆ V j) (hnestW : ∀j, closure (W (j+1)) ⊆ W j)
    (hshrinkV : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (V j) ⊆ O)
    (hshrinkW : ∀O ∈ 𝓝 q, ∃k : ℕ, ∀j ≥ k, closure (W j) ⊆ O)
    (hstartV : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hendW : ∀n, (Γ n).1.val ⊤ ∈ W (n+1))
    (hdis : Disjoint (closure (V 0)) (closure (W 0)))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hmV : ∀j z, z ∈ frontier (V j) → m z = 0)
    (hmW : ∀j z, z ∈ frontier (W j) → m z = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (hsmallV : ∀j, HasShortCollarJoining d ν N g m (frontier (V (j+1))) (closure (V j)))
    (hsmallW : ∀j, HasShortCollarJoining d ν N g m (frontier (W (j+1))) (closure (W j)))
    (houterV : HasShortCollarJoining d ν N g m (frontier (V 0)) univ)
    (houterW : HasShortCollarJoining d ν N g m (frontier (W 0)) univ)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η := by
  have haV : Antitone V := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnestV j))
  have haW : Antitone W := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnestW j))
  have hstart (n : ℕ) : (Γ n).1.val ⊥ ∈ V 0 := haV (Nat.zero_le _) (hstartV n)
  have hend (n : ℕ) : (Γ n).1.val ⊤ ∈ W 0 := haW (Nat.zero_le _) (hendW n)
  have hendV (n : ℕ) : (Γ n).1.val ⊤ ∉ V 0 := fun h =>
    disjoint_left.mp hdis (subset_closure h) (subset_closure (hend n))
  have hstartW (n : ℕ) : (Γ n).1.val ⊥ ∉ W 0 := fun h =>
    disjoint_left.mp hdis (subset_closure (hstart n)) (subset_closure h)
  have hleft (n j : ℕ) (hj : j ≤ n) :=
    firstExitFragments_strict (Γ n).1.val V hV hnestV (hstartV n) (hendV n) hj
  have hright (n j : ℕ) (hj : j ≤ n) :=
    lastEntryFragments_strict (Γ n).1.val W hW hnestW (hstartW n) (hendW n) hj
  have hmid (n : ℕ) := firstExit_lt_lastEntry (Γ n).1.val (hV 0) (hW 0) hdis (hstart n) (hend n)
  obtain ⟨s, x, y, c, e, M, hs, hx, hy, hc, he, hM, hbudget⟩ := exists_actual_twoEnded_limits
    d hU Γ V W hleft hright hmid hV hW haV haW hendV hstartW g hg m
    (firstExit_toll_zero d Γ V hV haV hstartV hendV m hmV)
    (lastEntry_toll_zero d Γ W hW haW hstartW hendW m hmW) A hcost
  let Γs : ℕ → TaggedPhysicalPath d := fun n => Γ (s n)
  apply exists_twoEnded_collar_splicing_of_limits d hU hG ν N Γs (fun n => hΓ (s n))
    p q V W hV hW hnestV hnestW hshrinkV hshrinkW
    (fun n => haV (Nat.add_le_add_right (hs.id_le n) 1) (hstartV (s n)))
    (fun n => hendV (s n)) (fun n => hstartW (s n))
    (fun n => haW (Nat.add_le_add_right (hs.id_le n) 1) (hendW (s n)))
    (fun n => hmid (s n)) g hg m hmV hmW x y c e M A hA hx hy
  · intro hcutS j
    apply (hc j).congr'
    filter_upwards [firstExitFragmentArray_reindex_eventually d hU Γ V s hs.id_le hleft hcutS j] with n hn
    exact congrArg (fun P : TaggedPhysicalPath d => physicalTollCost d g m P.1) hn.symm
  · intro hcutS j
    apply (he j).congr'
    filter_upwards [lastEntryFragmentArray_reindex_eventually d hU Γ W s hs.id_le hright hcutS j] with n hn
    exact congrArg (fun P : TaggedPhysicalPath d => physicalTollCost d g m P.1) hn.symm
  · exact hM
  · exact hbudget
  · exact hsmallV
  · exact hsmallW
  · exact houterV
  · exact houterW
  · exact hw
  · exact hpos
  · exact hpoint
  · exact hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedTwoEndedSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_weighted_twoEnded_splicing
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (E : ℕ → WeightedCollar d.physicalDomain π B q (fun z => g (z : Sphere)))
    (hnestD : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hnestE : ∀j, closure (E (j+1)).region ⊆ (E j).region)
    (hshrinkD : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hshrinkE : ∀O ∈ 𝓝 q, ∃k : ℕ, ∀j ≥ k, closure (E j).region ⊆ O)
    (hlevelD : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hlevelE : ∀j, {z | (E (j+1)).function z = (E (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (E j).region)
    (hDE : Disjoint (closure (D 0).region) (closure (E 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η := by
  have hD (j : ℕ) : IsOpen (D j).region := (D j).isOpen_region hπ hclosed hsurj hr
  have hE (j : ℕ) : IsOpen (E j).region := (E j).isOpen_region hπ hclosed hsurj hr
  obtain ⟨s, hs, hsends⟩ := exists_subsequence_in_nested_endpoint_neighborhoods
    (fun n => (Γ n).1.val ⊥) (fun n => (Γ n).1.val ⊤) hstart hend
    (fun j => (D j).region) (fun j => (E j).region)
    (fun j => (hD j).mem_nhds ((D j).point_mem_region hsurj hp))
    (fun j => (hE j).mem_nhds ((E j).point_mem_region hsurj hq))
  apply exists_actual_twoEnded_collar_splicing d hU hG ν N (fun n => Γ (s n))
    (fun n => hΓ (s n)) p q (fun j => (D j).region) (fun j => (E j).region)
    hD hE hnestD hnestE hshrinkD hshrinkE (fun n => (hsends n).1) (fun n => (hsends n).2)
    hDE g hg m
    (fun j z hz => hm z ((D j).frontier_region_subset_quotient d π hπ he (hD j) hz))
    (fun j z hz => hm z ((E j).frontier_region_subset_quotient d π hπ he (hE j) hz))
    A hA (hcost.comp hs.tendsto_atTop)
  · intro j z hz ε hε
    exact exists_small_weighted_collar_arcs d hU hdisj π hπ he ν N g hg m hm
      (D (j+1)) (hD (j+1)) (T := closure (D j).region)
      (fun z hz => (show π (z : Sphere) ∈ closure (D j).region from subset_closure (hlevelD j hz))) hz hε
  · intro j z hz ε hε
    exact exists_small_weighted_collar_arcs d hU hdisj π hπ he ν N g hg m hm
      (E (j+1)) (hE (j+1)) (T := closure (E j).region)
      (fun z hz => (show π (z : Sphere) ∈ closure (E j).region from subset_closure (hlevelE j hz))) hz hε
  · intro z hz ε hε
    exact exists_small_weighted_collar_arcs d hU hdisj π hπ he ν N g hg m hm
      (D 0) (hD 0) (T := univ) (fun _ _ => mem_univ _) hz hε
  · intro z hz ε hε
    exact exists_small_weighted_collar_arcs d hU hdisj π hπ he ν N g hg m hm
      (E 0) (hE 0) (T := univ) (fun _ _ => mem_univ _) hz hε
  · exact hw
  · exact hpos
  · exact hpoint
  · exact hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalEnergyTwoEndedSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_twoEnded_splicing_of_local_energy
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hpB : p ∈ B) (hqB : q ∈ B)
    (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (O P : Set Sphere) (hO : IsOpen O) (hP : IsOpen P) (hpO : p ∈ O) (hqP : q ∈ P)
    (hOP : Disjoint O P)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hgO : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' O, g (z : Sphere) ^ 2) < ∞)
    (hgP : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' P, g (z : Sphere) ^ 2) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η := by
  have hgc : Measurable (fun z : ℂ => g (z : Sphere)) :=
    hg.comp OnePoint.continuous_coe.measurable
  obtain ⟨D, hD0, hDn, hDl, hDs⟩ := exists_shrinking_local_weighted_collars
    hcoarea hsard hsch d.physicalDomain π hπ hclosed hsurj hr hB hTD hbad
    hpB hp hO hpO (fun z : ℂ => g (z : Sphere)) hgc hgO
  obtain ⟨E, hE0, hEn, hEl, hEs⟩ := exists_shrinking_local_weighted_collars
    hcoarea hsard hsch d.physicalDomain π hπ hclosed hsurj hr hB hTD hbad
    hqB hq hP hqP (fun z : ℂ => g (z : Sphere)) hgc hgP
  exact exists_weighted_twoEnded_splicing d hU hG hdisj π hπ hclosed hsurj hr he ν N
    Γ hΓ p q hp hq hstart hend g hg m hm D E hDn hEn hDs hEs hDl hEl
    (hOP.mono hD0 hE0) A hA hcost w hw hpos hpoint hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarDustAvoidance ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_twoEnded_splicing_avoiding_dust
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hpB : p ∈ B) (hqB : q ∈ B)
    (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (O P : Set Sphere) (hO : IsOpen O) (hP : IsOpen P) (hpO : p ∈ O) (hqP : q ∈ P)
    (hOP : Disjoint O P)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hgO : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' O, g (z : Sphere) ^ 2) < ∞)
    (hgP : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' P, g (z : Sphere) ^ 2) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) (hS : Disjoint S d.quotientDomain)
    (havoid : ∀n t, (Γ n).1.val t ∉ S)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η ∧
      ∀t ∈ Ioo (⊥ : PathTime) ⊤, ρ.val t ∉ S := by
  have hmS (x : Sphere) (hx : x ∈ d.quotientDomain) : exclusionToll S m x = 0 := by
    rw [exclusionToll_eq S m (fun hs => Set.disjoint_left.mp hS hs hx)]
    exact hm x hx
  have hcostS : Tendsto (fun n => physicalTollCost d g (exclusionToll S m) (Γ n).1)
      atTop (𝓝 A) := by
    convert hcost using 1
    funext n
    exact physicalTollCost_exclusion d g m S (Γ n).1 (havoid n)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC⟩ := exists_twoEnded_splicing_of_local_energy
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
    ν N Γ hΓ p q hpB hqB hp hq hstart hend O P hO hP hpO hqP hOP
    g hg hgO hgP (exclusionToll S m) hmS A hA hcostS w hw hpos hpoint hη
  have hfinite : interiorPhysicalTollCost d g (exclusionToll S m) ρ < ∞ :=
    hC.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.ofReal_lt_top⟩)
  refine ⟨ρ, θ, hρ, hρ0, hρ1,
    (interiorPhysicalTollCost_mono_weight d g (le_exclusionToll S m) ρ).trans hC, ?_⟩
  apply avoids_of_finite_exclusionToll ρ.val _ S m
  exact (show timeToll ρ.val (Ioo (⊥ : PathTime) ⊤) (exclusionToll S m) ≤
    interiorPhysicalTollCost d g (exclusionToll S m) ρ from le_add_self).trans_lt hfinite
theorem exists_oneEnded_splicing_avoiding_dust
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (O : Set Sphere) (hO : IsOpen O) (hpO : p ∈ O) (hFO : Disjoint F O)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hgO : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' O, g (z : Sphere) ^ 2) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) (hS : Disjoint S d.quotientDomain)
    (havoid : ∀n t, (Γ n).1.val t ∉ S)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η ∧
      ∀t < (⊤ : PathTime), ρ.val t ∉ S := by
  have hmS (x : Sphere) (hx : x ∈ d.quotientDomain) : exclusionToll S m x = 0 := by
    rw [exclusionToll_eq S m (fun hs => Set.disjoint_left.mp hS hs hx)]
    exact hm x hx
  have hcostS : Tendsto (fun n => physicalTollCost d g (exclusionToll S m) (Γ n).1)
      atTop (𝓝 A) := by
    convert hcost using 1
    funext n
    exact physicalTollCost_exclusion d g m S (Γ n).1 (havoid n)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC⟩ := exists_oneEnded_splicing_of_local_energy
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
    ν N Γ hΓ F hF hstart p hpB hp hend O hO hpO hFO
    g hg hgO (exclusionToll S m) hmS A hA hcostS w hw hpos hpoint hη
  have hfinite : preterminalToll ρ.val (exclusionToll S m) < ∞ :=
    (show preterminalToll ρ.val (exclusionToll S m) ≤
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
      preterminalToll ρ.val (exclusionToll S m) from le_add_self).trans_lt
      (hC.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.ofReal_lt_top⟩))
  refine ⟨ρ, θ, hρ, hρ0, hρ1,
    (add_le_add le_rfl (preterminalToll_mono ρ.val (le_exclusionToll S m))).trans hC, ?_⟩
  rw [preterminalToll_eq_timeToll] at hfinite
  exact avoids_of_finite_exclusionToll ρ.val _ S m hfinite
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphericalCollarSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
omit [MeasurableSpace C(PathTime, Sphere)] in
private theorem exists_sphere_open_closure_inside {p : Sphere} {U : Set Sphere}
    (hU : U ∈ 𝓝 p) : ∃V : Set Sphere, IsOpen V ∧ p ∈ V ∧ closure V ⊆ U := by
  obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset hU
  exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hC,
    (closure_minimal interior_subset hCc).trans hCU⟩
theorem exists_spherical_twoEnded_collar
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hpB : p ∈ B) (hqB : q ∈ B)
    (hpq : p ≠ q)
    (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η ∧
      ρ.val '' Ioo (⊥ : PathTime) ⊤ ∩ d.dust ⊆ ⋃n, range (Γ n).1.val := by
  obtain ⟨U, hpU, hUo, V, hqV, hVo, hUV⟩ := exists_open_nhds_disjoint_closure hpq
  obtain ⟨W, hWo, hpW, hW⟩ := exists_sphere_open_closure_inside
    (isClosed_singleton.isOpen_compl.mem_nhds hp)
  obtain ⟨Z, hZo, hqZ, hZ⟩ := exists_sphere_open_closure_inside
    (isClosed_singleton.isOpen_compl.mem_nhds hq)
  let O := U ∩ W
  let P := V ∩ Z
  have hOi : π OnePoint.infty ∉ closure O := fun h =>
    (hW (closure_mono inter_subset_right h)) rfl
  have hPi : π OnePoint.infty ∉ closure P := fun h =>
    (hZ (closure_mono inter_subset_right h)) rfl
  let S := d.dust \ ⋃n, range (Γ n).1.val
  have hS : Disjoint S d.quotientDomain := by
    apply Set.disjoint_left.mpr
    intro x hx hxu
    exact Set.disjoint_left.mp hdisj hxu hx.1
  have hav (n : ℕ) (t : PathTime) : (Γ n).1.val t ∉ S := by
    intro h
    exact h.2 (mem_iUnion.mpr ⟨n, mem_range_self t⟩)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC, havoid⟩ := exists_twoEnded_splicing_avoiding_dust
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
    ν N Γ hΓ p q hpB hqB hp hq hstart hend O P (hUo.inter hWo) (hVo.inter hZo)
    ⟨hpU, hpW⟩ ⟨hqV, hqZ⟩
    (hUV.mono (inter_subset_left.trans subset_closure) (inter_subset_left.trans subset_closure))
    g hg (planar_energy_quotient_neighborhood_finite π hπ hOi g hg henergy)
    (planar_energy_quotient_neighborhood_finite π hπ hPi g hg henergy)
    m hm S hS hav A hA hcost w hw hpos hpoint hη
  refine ⟨ρ, θ, hρ, hρ0, hρ1, hC, ?_⟩
  rintro x ⟨⟨t, ht, rfl⟩, hx⟩
  by_contra h
  exact havoid t ht ⟨hx, h⟩
theorem exists_spherical_oneEnded_collar
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (hpF : p ∉ closure F)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η ∧
      ρ.val '' Iio (⊤ : PathTime) ∩ d.dust ⊆ ⋃n, range (Γ n).1.val := by
  obtain ⟨O, hOo, hpO, hO⟩ := exists_sphere_open_closure_inside
    ((isClosed_closure.union isClosed_singleton).isOpen_compl.mem_nhds
      (show p ∉ closure F ∪ {π OnePoint.infty} from fun h => h.elim hpF hp))
  have hOi : π OnePoint.infty ∉ closure O := fun h =>
    hO h (Or.inr rfl)
  have hFO : Disjoint F O := by
    apply Set.disjoint_left.mpr
    intro x hx hxO
    exact hO (subset_closure hxO) (Or.inl (subset_closure hx))
  let S := d.dust \ ⋃n, range (Γ n).1.val
  have hS : Disjoint S d.quotientDomain := by
    apply Set.disjoint_left.mpr
    intro x hx hxu
    exact Set.disjoint_left.mp hdisj hxu hx.1
  have hav (n : ℕ) (t : PathTime) : (Γ n).1.val t ∉ S := by
    intro h
    exact h.2 (mem_iUnion.mpr ⟨n, mem_range_self t⟩)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC, havoid⟩ := exists_oneEnded_splicing_avoiding_dust
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
    ν N Γ hΓ F hF hstart p hpB hp hend O hOo hpO hFO
    g hg (planar_energy_quotient_neighborhood_finite π hπ hOi g hg henergy)
    m hm S hS hav A hA hcost w hw hpos hpoint hη
  refine ⟨ρ, θ, hρ, hρ0, hρ1, hC, ?_⟩
  rintro x ⟨⟨t, ht, rfl⟩, hx⟩
  by_contra h
  exact havoid t ht ⟨hx, h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SingleDustJunction ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_path_through_single_dust_junction
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (hF : F ⊆ d.quotientDomain) (hH : H ⊆ d.quotientDomain)
    (p : Sphere) (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    (hpF : p ∉ closure F) (hpH : p ∉ closure H)
    (Γ Δ : ℕ → TaggedPhysicalPath d)
    (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (hΔ : ∀n, AllowedTaggedPath d ν N ((Δ n).1.val, (Δ n).2))
    (hΓF : ∀n, (Γ n).1.val ⊥ ∈ F) (hΔH : ∀n, (Δ n).1.val ⊤ ∈ H)
    (hΓend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (hΔstart : Tendsto (fun n => (Δ n).1.val ⊥) atTop (𝓝 p))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A C : ℝ≥0∞) (hA : A < ∞) (hC : C < ∞)
    (hcostΓ : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (hcostΔ : Tendsto (fun n => physicalTollCost d g m (Δ n).1) atTop (𝓝 C))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ ∈ H ∧
      physicalTollCost d g m ρ ≤ A + C + m p + ENNReal.ofReal η := by
  have hhalf : 0 < η/2 := by positivity
  obtain ⟨α, θα, hα, hα0, hα1, hαcost, _⟩ := exists_spherical_oneEnded_collar
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
    ν N Γ hΓ F hF hΓF p hpB hp hΓend hpF g hg henergy m hm A hA hcostΓ
    w hw hpos hpoint hhalf
  let Δr := fun n => reversedTaggedPhysicalPath d (Δ n)
  have hΔr (n : ℕ) : AllowedTaggedPath d ν N ((Δr n).1.val, (Δr n).2) :=
    allowedTaggedPath_reversed d ν N ((Δ n).1.val, (Δ n).2) (hΔ n) hpoint
  have hΔrH (n : ℕ) : (Δr n).1.val ⊥ ∈ H := by
    change reversedPath (Δ n).1.val ⊥ ∈ H
    rw [reversedPath_zero]
    exact hΔH n
  have hΔrend : Tendsto (fun n => (Δr n).1.val ⊤) atTop (𝓝 p) := by
    convert hΔstart using 1
    funext n
    exact reversedPath_one (Δ n).1.val
  have hcostΔr : Tendsto (fun n => physicalTollCost d g m (Δr n).1) atTop (𝓝 C) := by
    convert hcostΔ using 1
    funext n
    exact physicalTollCost_reversed d g m (Δ n).1
  obtain ⟨β, θβ, hβ, hβ0, hβ1, hβcost, _⟩ := exists_spherical_oneEnded_collar
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
    ν N Δr hΔr H hH hΔrH p hpB hp hΔrend hpH g hg henergy m hm C hC hcostΔr
    w hw hpos hpoint hhalf
  rw [preterminalToll_eq_interior_of_initial_zero α.val m (hm _ (hF hα0))] at hαcost
  rw [preterminalToll_eq_interior_of_initial_zero β.val m (hm _ (hH hβ0))] at hβcost
  obtain ⟨βr, θr, hβr, hβr0, hβr1, hβrcost⟩ :=
    exists_allowed_reversed_interior_cost d ν N (β, θβ) hβ g m hpoint
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hρcost⟩ := exists_allowed_joined_junction_cost
    d hU ν N (α, θα) (βr, θr) hα hβr (hα1.trans (hβ1.symm.trans hβr0.symm))
    g hg m hpoint
  have hρF : ρ.val ⊥ ∈ F := hρ0.symm ▸ hα0
  have hρH : ρ.val ⊤ ∈ H := hρ1.symm ▸ hβr1.symm ▸ hβ0
  refine ⟨ρ, θ, hρ, hρF, hρH, ?_⟩
  rw [← interiorPhysicalTollCost_eq_full d g m ρ (hm _ (hF hρF)) (hm _ (hH hρH)),
    hρcost, hβrcost, hα1]
  have herr : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le]
    congr 1
    ring
  calc
    interiorPhysicalTollCost d g m α + interiorPhysicalTollCost d g m β + m p ≤
        (A + ENNReal.ofReal (η/2)) + (C + ENNReal.ofReal (η/2)) + m p :=
      add_le_add (add_le_add hαcost hβcost) le_rfl
    _ = A + C + m p + ENNReal.ofReal η := by rw [← herr]; ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AnchoredDustBlock ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_path_replacing_anchored_dust_block
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (hF : frontier F ⊆ d.quotientDomain)
    (hH : frontier H ⊆ d.quotientDomain)
    (n : ℕ) (p : Fin (n+1) → Sphere)
    (hpB : ∀i, p i ∈ B) (hp : ∀i, p i ≠ π OnePoint.infty)
    (Γ : Fin (n+2) → ℕ → TaggedPhysicalPath d)
    (hΓ : ∀i k, AllowedTaggedPath d ν N ((Γ i k).1.val, (Γ i k).2))
    (hΓF : ∀k, (Γ 0 k).1.val ⊥ ∈ F ∩ d.quotientDomain)
    (hΓH : ∀k, (Γ (Fin.last (n+1)) k).1.val ⊤ ∈ H ∩ d.quotientDomain)
    (hstart : ∀i : Fin (n+1), Tendsto (fun k => (Γ i.succ k).1.val ⊥) atTop (𝓝 (p i)))
    (hend : ∀i : Fin (n+1), Tendsto (fun k => (Γ i.castSucc k).1.val ⊤) atTop (𝓝 (p i)))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A : Fin (n+2) → ℝ≥0∞) (hA : ∀i, A i < ∞)
    (hcost : ∀i, Tendsto (fun k => physicalTollCost d g m (Γ i k).1) atTop (𝓝 (A i)))
    (J : Fin (n+1) → ℝ≥0∞) (hpaid : ∀i, m (p i) ≤ J i)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ ∈ H ∩ d.quotientDomain ∧
      physicalTollCost d g m ρ ≤ (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
  have hh : 0 < η/2 := by positivity
  let A' : Fin (n+1) → ℝ≥0∞ := fun i => A i.castSucc
  let J' : Fin n → ℝ≥0∞ := fun i => J i.castSucc
  have inside (S : Set Sphere) (hS : frontier S ⊆ d.quotientDomain)
      (i : Fin (n+1)) (hin : p i ∈ closure S) : p i ∈ interior S := by
    by_contra hn
    exact Set.disjoint_left.mp hUB (hS ⟨hin, hn⟩) (hpB i)
  have hj (i : Fin n) : m (p i.castSucc) ≤ J' i := hpaid i.castSucc
  have hf : p 0 ∈ interior F ∨ ∀ε : ℝ, 0 < ε →
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ = p 0 ∧
        interiorPhysicalTollCost d g m ρ ≤ A' 0 + ENNReal.ofReal ε := by
    by_cases hin : p 0 ∈ closure F
    · exact Or.inl (inside F hF 0 hin)
    · right
      intro ε hε
      have hout : p 0 ∉ closure (F ∩ d.quotientDomain) :=
        fun h => hin (closure_mono inter_subset_left h)
      obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc, _⟩ := exists_spherical_oneEnded_collar
        hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
        ν N (Γ 0) (hΓ 0) (F ∩ d.quotientDomain) inter_subset_right hΓF
        (p 0) (hpB 0) (hp 0) (hend 0) hout
        g hg henergy m hm (A 0) (hA 0) (hcost 0) w hw hpos hpoint hε
      rw [preterminalToll_eq_interior_of_initial_zero ρ.val m (hm _ hρ0.2)] at hc
      exact ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩
  have hs (i : Fin n) (hne : p i.castSucc ≠ p i.succ) (ε : ℝ) (hε : 0 < ε) :
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧
        ρ.val ⊥ = p i.castSucc ∧ ρ.val ⊤ = p i.succ ∧
        interiorPhysicalTollCost d g m ρ ≤ A' i.succ + ENNReal.ofReal ε := by
    obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc, _⟩ := exists_spherical_twoEnded_collar
      hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
      ν N (Γ i.castSucc.succ) (hΓ _) (p i.castSucc) (p i.succ)
      (hpB _) (hpB _) hne (hp _) (hp _)
      (hstart i.castSucc) (hend i.succ) g hg henergy m hm
      (A i.castSucc.succ) (hA _) (hcost _) w hw hpos hpoint hε
    exact ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩
  have hleft := exists_allowed_anchored_junction_prefix
    d hU ν N g hg m hpoint F hF n p A' J' hj hf hs hh
  have hright : p (Fin.last n) ∈ interior H ∨
      ∃ (β : FinitePhysicalPath d.domainEquiv d.basePoint) (θβ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (β.val, θβ) ∧ β.val ⊥ ∈ H ∩ d.quotientDomain ∧
        β.val ⊤ = p (Fin.last n) ∧
        interiorPhysicalTollCost d g m β ≤ A (Fin.last (n+1)) + ENNReal.ofReal (η/2) := by
    by_cases hin : p (Fin.last n) ∈ closure H
    · exact Or.inl (inside H hH _ hin)
    · right
      let Δ := fun k => reversedTaggedPhysicalPath d (Γ (Fin.last (n+1)) k)
      have hΔ (k : ℕ) : AllowedTaggedPath d ν N ((Δ k).1.val, (Δ k).2) :=
        allowedTaggedPath_reversed d ν N
          ((Γ (Fin.last (n+1)) k).1.val, (Γ (Fin.last (n+1)) k).2)
          (hΓ _ k) hpoint
      have hΔH (k : ℕ) : (Δ k).1.val ⊥ ∈ H ∩ d.quotientDomain := by
        change reversedPath (Γ (Fin.last (n+1)) k).1.val ⊥ ∈ H ∩ d.quotientDomain
        rw [reversedPath_zero]
        exact hΓH k
      have hΔend : Tendsto (fun k => (Δ k).1.val ⊤) atTop (𝓝 (p (Fin.last n))) := by
        convert hstart (Fin.last n) using 1
        funext k
        exact reversedPath_one (Γ (Fin.last (n+1)) k).1.val
      have hΔcost : Tendsto (fun k => physicalTollCost d g m (Δ k).1)
          atTop (𝓝 (A (Fin.last (n+1)))) := by
        convert hcost (Fin.last (n+1)) using 1
        funext k
        exact physicalTollCost_reversed d g m (Γ (Fin.last (n+1)) k).1
      have hout : p (Fin.last n) ∉ closure (H ∩ d.quotientDomain) :=
        fun h => hin (closure_mono inter_subset_left h)
      obtain ⟨β, θβ, hβ, hβ0, hβ1, hβc, _⟩ := exists_spherical_oneEnded_collar
        hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad
        ν N Δ hΔ (H ∩ d.quotientDomain) inter_subset_right hΔH
        (p (Fin.last n)) (hpB _) (hp _) hΔend hout
        g hg henergy m hm (A (Fin.last (n+1))) (hA _) hΔcost w hw hpos hpoint hh
      rw [preterminalToll_eq_interior_of_initial_zero β.val m (hm _ hβ0.2)] at hβc
      exact ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_anchor_tail_attachment
    d hU hdisj hdense ν N g hg m hm hpoint F H hF hH (p (Fin.last n))
    ((∑i, A' i) + (∑i, J' i) + ENNReal.ofReal (η/2))
    (A (Fin.last (n+1)) + ENNReal.ofReal (η/2)) (J (Fin.last n)) (hpaid _) hleft hright
  refine ⟨ρ, θ, hρ, hρ0, hρ1, ?_⟩
  have herr : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add hh.le hh.le]
    congr 1
    ring
  have hsA := Fin.sum_univ_castSucc A
  have hsJ := Fin.sum_univ_castSucc J
  convert hc using 1
  rw [hsA, hsJ, ← herr]
  dsimp [A', J']
  ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteLimitBlock ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_path_replacing_finite_limit_block
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (hF : frontier F ⊆ d.quotientDomain)
    (hH : frontier H ⊆ d.quotientDomain)
    (n : ℕ) (p : Fin n → Sphere)
    (hpB : ∀i, p i ∈ B) (hp : ∀i, p i ≠ π OnePoint.infty)
    (Γ : Fin (n+1) → ℕ → TaggedPhysicalPath d)
    (hΓ : ∀i k, AllowedTaggedPath d ν N ((Γ i k).1.val, (Γ i k).2))
    (hΓF : ∀k, (Γ 0 k).1.val ⊥ ∈ F ∩ d.quotientDomain)
    (hΓH : ∀k, (Γ (Fin.last n) k).1.val ⊤ ∈ H ∩ d.quotientDomain)
    (hstart : ∀i : Fin n, Tendsto (fun k => (Γ i.succ k).1.val ⊥) atTop (𝓝 (p i)))
    (hend : ∀i : Fin n, Tendsto (fun k => (Γ i.castSucc k).1.val ⊤) atTop (𝓝 (p i)))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (A : Fin (n+1) → ℝ≥0∞) (hA : ∀i, A i < ∞)
    (hcost : ∀i, Tendsto (fun k => physicalTollCost d g m (Γ i k).1) atTop (𝓝 (A i)))
    (J : Fin n → ℝ≥0∞) (hpaid : ∀i, m (p i) ≤ J i)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ ∈ H ∩ d.quotientDomain ∧
      physicalTollCost d g m ρ ≤ (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
  cases n with
  | zero =>
      have hlt : A 0 < A 0 + ENNReal.ofReal η :=
        ENNReal.lt_add_right (hA 0).ne (ENNReal.ofReal_pos.mpr hη).ne'
      obtain ⟨k, hk⟩ := ((hcost 0).eventually (gt_mem_nhds hlt)).exists
      exact ⟨(Γ 0 k).1, (Γ 0 k).2, hΓ 0 k, hΓF k, hΓH k, by simpa using hk.le⟩
  | succ n =>
      exact exists_path_replacing_anchored_dust_block
        hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense
        ν N F H hF hH n p hpB hp Γ hΓ hΓF hΓH hstart hend
        g hg henergy m hm A hA hcost J hpaid w hw hpos hpoint hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.JumpChainEdges ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def physicalJumpEdge (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (V : I → Set X) (c : I → ℝ≥0∞)
    (x y : X) (a : ℝ≥0∞) : Prop :=
  (∃Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) ∧
    Γ.1.val ⊥ = x ∧ Γ.1.val ⊤ = y ∧ x ∈ d.quotientDomain ∧ y ∈ d.quotientDomain ∧
    physicalTollCost d g m Γ.1 = a) ∨
  (∃i, x ∈ V i ∩ d.quotientDomain ∧ y ∈ V i ∩ d.quotientDomain ∧ a = c i)
theorem physicalJumpEdge_of_path (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (V : I → Set X) (c : I → ℝ≥0∞)
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hx : Γ.1.val ⊥ ∈ d.quotientDomain) (hy : Γ.1.val ⊤ ∈ d.quotientDomain) :
    physicalJumpEdge d ν N g m V c (Γ.1.val ⊥) (Γ.1.val ⊤) (physicalTollCost d g m Γ.1) :=
  Or.inl ⟨Γ, hΓ, rfl, rfl, hx, hy, rfl⟩
theorem physicalJumpEdge_of_jump (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (V : I → Set X) (c : I → ℝ≥0∞)
    (i : I) {x y : X} (hx : x ∈ V i ∩ d.quotientDomain) (hy : y ∈ V i ∩ d.quotientDomain) :
    physicalJumpEdge d ν N g m V c x y (c i) := Or.inr ⟨i, hx, hy, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.JumpTollLowerBound ===
section
open Set Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def fixedWidthJumpToll (B : Set X) (m : X → ℝ≥0∞) (ρ : ℝ≥0∞)
    (τ : ℝ) (V : Set X) : ℝ≥0∞ :=
  max ρ (neighborhoodTollSup m (B ∩ thickening τ V))
theorem eventually_mem_fixed_thickening {x : ℕ → X} {p : X} {V : ℕ → Set X}
    (hx : Tendsto x atTop (𝓝 p)) (hxV : ∀n, x n ∈ V n) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠn in atTop, p ∈ thickening τ (V n) := by
  have hd : Tendsto (fun n => dist p (x n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := p)).dist hx
  filter_upwards [hd.eventually (gt_mem_nhds hτ)] with n hn
  exact mem_thickening_iff.mpr ⟨x n, hxV n, hn⟩
theorem limiting_fixedWidthJumpToll_ge
    (B : Set X) (m : X → ℝ≥0∞) (ρ : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ)
    {V : ℕ → Set X} {x : ℕ → X} {p : X}
    (hx : Tendsto x atTop (𝓝 p)) (hxV : ∀n, x n ∈ V n) (hp : p ∈ B)
    {A : ℝ≥0∞} (hA : Tendsto (fun n => fixedWidthJumpToll B m ρ τ (V n)) atTop (𝓝 A)) :
    m p ≤ A := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hA
  filter_upwards [eventually_mem_fixed_thickening hx hxV hτ] with n hn
  have hsup : m p ≤ neighborhoodTollSup m (B ∩ thickening τ (V n)) :=
    le_iSup_of_le p (le_iSup_of_le (show p ∈ B ∩ thickening τ (V n) from ⟨hp, hn⟩) le_rfl)
  exact hsup.trans (le_max_right _ _)
theorem fixedWidthJumpToll_ge_floor
    (B : Set X) (m : X → ℝ≥0∞) (ρ : ℝ≥0∞) (τ : ℝ) (V : Set X) :
    ρ ≤ fixedWidthJumpToll B m ρ τ V := le_max_left _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.JumpBlockCodes ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev BoundedBlockPattern (I : Type*) (n : ℕ) :=
  Σq : Fin (n+1), (Fin q.val → I) × (Fin (q.val+1) → Fin (n+1))
public def blockAnchors {X I : Type*} {n : ℕ} (F H : Set X) (O : I → Set X)
    (P : BoundedBlockPattern I n) : Fin (P.1.val+2) → Set X :=
  Fin.cons F (Fin.snoc (fun i => O (P.2.1 i)) H)
@[simp] theorem blockAnchors_zero {X I : Type*} {n : ℕ} (F H : Set X)
    (O : I → Set X) (P : BoundedBlockPattern I n) : blockAnchors F H O P 0 = F := by
  simp [blockAnchors]
@[simp] theorem blockAnchors_last {X I : Type*} {n : ℕ} (F H : Set X)
    (O : I → Set X) (P : BoundedBlockPattern I n) :
    blockAnchors F H O P (Fin.last (P.1.val+1)) = H := by
  simp [blockAnchors]
@[simp] theorem blockAnchors_internal {X I : Type*} {n : ℕ} (F H : Set X)
    (O : I → Set X) (P : BoundedBlockPattern I n) (i : Fin P.1.val) :
    blockAnchors F H O P i.succ.castSucc = O (P.2.1 i) := by
  simp [blockAnchors, Fin.castSucc_succ]
theorem blockAnchors_frontier {X I : Type*} [TopologicalSpace X] {n : ℕ}
    (F H U : Set X) (O : I → Set X) (P : BoundedBlockPattern I n)
    (hF : frontier F ⊆ U) (hH : frontier H ⊆ U) (hO : ∀i, frontier (O i) ⊆ U) :
    ∀i, frontier (blockAnchors F H O P i) ⊆ U := by
  intro i
  refine Fin.cases (by simpa using hF) (fun j => ?_) i
  refine Fin.lastCases (by simpa [blockAnchors] using hH) (fun j => ?_) j
  simpa [blockAnchors] using hO (P.2.1 j)
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] {n : ℕ}
public structure JumpBlockCode (d : PathCodeData X Y) (P : BoundedBlockPattern I n) where
  paths : ∀b : Fin (P.1.val+1), Fin ((P.2.2 b).val+1) → TaggedPhysicalPath d
  disks : ∀b : Fin (P.1.val+1), Fin (P.2.2 b).val → Set X
public structure IsJumpBlockCode (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P) : Prop where
  allowed : ∀b j, AllowedTaggedPath d ν N ((Z.paths b j).1.val, (Z.paths b j).2)
  start : ∀b, (Z.paths b 0).1.val ⊥ ∈ blockAnchors F H O P b.castSucc ∩ d.quotientDomain
  finish : ∀b, (Z.paths b (Fin.last (P.2.2 b).val)).1.val ⊤ ∈
    blockAnchors F H O P b.succ ∩ d.quotientDomain
  left : ∀b i, (Z.paths b i.castSucc).1.val ⊤ ∈ Z.disks b i
  right : ∀b i, (Z.paths b i.succ).1.val ⊥ ∈ Z.disks b i
  meets : ∀b i, (Z.disks b i ∩ B).Nonempty
public def jumpBlockCost (d : PathCodeData X Y) (B : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞)
    (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P) : ℝ≥0∞ :=
  (∑b, ((∑j, physicalTollCost d g m (Z.paths b j).1) +
    ∑i, fixedWidthJumpToll B m r τ (Z.disks b i))) + ∑i, T (P.2.1 i)
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Selection.InitialBlockPiece ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] {n : ℕ}
public def replaceInitialTruePiece (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) : JumpBlockCode d P where
  paths := Fin.cons (Fin.cons γ (fun j => Z.paths 0 j.succ)) (fun b => Z.paths b.succ)
  disks := Z.disks
omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem replaceInitialTruePiece_end (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d)
    (hend : γ.1.val ⊤ = (Z.paths 0 0).1.val ⊤) :
    ∀b j, ((replaceInitialTruePiece d P Z γ).paths b j).1.val ⊤ = (Z.paths b j).1.val ⊤ := by
  intro b
  refine Fin.cases ?_ (fun b j => ?_) b
  · intro j
    exact Fin.cases hend (fun _ => rfl) j
  · rfl
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem replaceInitialTruePiece_valid
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F F' H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : IsJumpBlockCode d ν N B F H O P Z)
    (γ : TaggedPhysicalPath d) (hγ : AllowedTaggedPath d ν N (γ.1.val, γ.2))
    (hstart : γ.1.val ⊥ ∈ F' ∩ d.quotientDomain)
    (hend : γ.1.val ⊤ = (Z.paths 0 0).1.val ⊤) :
    IsJumpBlockCode d ν N B F' H O P (replaceInitialTruePiece d P Z γ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hZ.meets⟩
  · intro b
    refine Fin.cases ?_ (fun b j => hZ.allowed b.succ j) b
    intro j
    exact Fin.cases hγ (fun j => hZ.allowed 0 j.succ) j
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · simpa [replaceInitialTruePiece] using hstart
    · simpa only [replaceInitialTruePiece, Fin.cons_succ, Fin.castSucc_succ,
        blockAnchors, Fin.cons_succ] using hZ.start b.succ
  · intro b
    rw [replaceInitialTruePiece_end d P Z γ hend]
    simpa only [blockAnchors, Fin.cons_succ] using hZ.finish b
  · intro b i
    rw [replaceInitialTruePiece_end d P Z γ hend]
    exact hZ.left b i
  · intro b
    refine Fin.cases (fun i => ?_) (fun b i => hZ.right b.succ i) b
    exact hZ.right 0 i
omit [MeasurableSpace X] in
theorem replaceInitialTruePiece_cost
    (d : PathCodeData X Y) (B : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) (a : ℝ≥0∞)
    (hc : physicalTollCost d g m γ.1 = a + physicalTollCost d g m (Z.paths 0 0).1) :
    jumpBlockCost d B g m r τ T P (replaceInitialTruePiece d P Z γ) =
      a + jumpBlockCost d B g m r τ T P Z := by
  simp only [jumpBlockCost, replaceInitialTruePiece, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rw [hc]
  ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrependNewBlockJump ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev prependNewJumpPattern {I : Type*} {n : ℕ} (P : BoundedBlockPattern I n) :
    BoundedBlockPattern I (n+1) :=
  ⟨⟨P.1.val, by omega⟩, P.2.1,
    Fin.cons ⟨(P.2.2 0).val+1, by omega⟩ (fun b => ⟨(P.2.2 b.succ).val, by omega⟩)⟩
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] {n : ℕ}
public def prependNewBlockJump (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) (V : Set X) :
    JumpBlockCode d (prependNewJumpPattern P) where
  paths := Fin.cons (Fin.cons γ (Z.paths 0)) (fun b => Z.paths b.succ)
  disks := Fin.cons (Fin.cons V (Z.disks 0)) (fun b => Z.disks b.succ)
omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem prependNewBlockJump_finish (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) (V : Set X) :
    ∀b, ((prependNewBlockJump d P Z γ V).paths b
      (Fin.last ((prependNewJumpPattern P).2.2 b).val)).1.val ⊤ =
      (Z.paths b (Fin.last (P.2.2 b).val)).1.val ⊤ := by
  intro b
  refine Fin.cases ?_ (fun _ => rfl) b
  change ((Fin.cons γ (Z.paths 0) : Fin ((P.2.2 0).val+2) → TaggedPhysicalPath d)
    (Fin.last ((P.2.2 0).val+1))).1.val ⊤ = _
  rw [← Fin.succ_last, Fin.cons_succ]
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem prependNewBlockJump_valid
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F F' H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : IsJumpBlockCode d ν N B F H O P Z)
    (γ : TaggedPhysicalPath d) (hγ : AllowedTaggedPath d ν N (γ.1.val, γ.2))
    (V : Set X) (hstart : γ.1.val ⊥ ∈ F' ∩ d.quotientDomain)
    (hleft : γ.1.val ⊤ ∈ V) (hright : (Z.paths 0 0).1.val ⊥ ∈ V)
    (hmeet : (V ∩ B).Nonempty) :
    IsJumpBlockCode d ν N B F' H O (prependNewJumpPattern P) (prependNewBlockJump d P Z γ V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    refine Fin.cases ?_ (fun b j => hZ.allowed b.succ j) b
    intro j
    exact Fin.cases hγ (fun j => hZ.allowed 0 j) j
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · change γ.1.val ⊥ ∈ F' ∩ d.quotientDomain
      exact hstart
    · change (Z.paths b.succ 0).1.val ⊥ ∈
        blockAnchors F' H O P b.succ.castSucc ∩ d.quotientDomain
      rw [blockAnchors_internal]
      have h := hZ.start b.succ
      rw [blockAnchors_internal] at h
      exact h
  · intro b
    rw [prependNewBlockJump_finish]
    change (Z.paths b (Fin.last (P.2.2 b).val)).1.val ⊤ ∈
      blockAnchors F' H O P b.succ ∩ d.quotientDomain
    rw [show blockAnchors F' H O P b.succ = blockAnchors F H O P b.succ from rfl]
    exact hZ.finish b
  · intro b
    refine Fin.cases ?_ (fun b i => hZ.left b.succ i) b
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hleft
    · change (Z.paths 0 i.castSucc).1.val ⊤ ∈ Z.disks 0 i
      exact hZ.left 0 i
  · intro b
    refine Fin.cases ?_ (fun b i => hZ.right b.succ i) b
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hright
    · exact hZ.right 0 i
  · intro b
    refine Fin.cases ?_ (fun b i => hZ.meets b.succ i) b
    intro i
    exact Fin.cases hmeet (fun i => hZ.meets 0 i) i
omit [MeasurableSpace X] in
theorem prependNewBlockJump_cost
    (d : PathCodeData X Y) (B : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) (V : Set X) :
    jumpBlockCost d B g m r τ T (prependNewJumpPattern P) (prependNewBlockJump d P Z γ V) =
      physicalTollCost d g m γ.1 + fixedWidthJumpToll B m r τ V +
        jumpBlockCost d B g m r τ T P Z := by
  let Z' := prependNewBlockJump d P Z γ V
  have hpath : (∑j, physicalTollCost d g m (Z'.paths 0 j).1) =
      physicalTollCost d g m γ.1 + ∑j, physicalTollCost d g m (Z.paths 0 j).1 := by
    change (∑j : Fin ((P.2.2 0).val+2), physicalTollCost d g m
      ((Fin.cons γ (Z.paths 0) : Fin ((P.2.2 0).val+2) → TaggedPhysicalPath d) j).1) = _
    rw [Fin.sum_univ_succ]
    rfl
  have hdisk : (∑i, fixedWidthJumpToll B m r τ (Z'.disks 0 i)) =
      fixedWidthJumpToll B m r τ V + ∑i, fixedWidthJumpToll B m r τ (Z.disks 0 i) := by
    change (∑i : Fin ((P.2.2 0).val+1), fixedWidthJumpToll B m r τ
      ((Fin.cons V (Z.disks 0) : Fin ((P.2.2 0).val+1) → Set X) i)) = _
    rw [Fin.sum_univ_succ]
    rfl
  have htail (b : Fin P.1.val) :
      (∑j, physicalTollCost d g m (Z'.paths b.succ j).1) =
        ∑j, physicalTollCost d g m (Z.paths b.succ j).1 := rfl
  have hdtail (b : Fin P.1.val) :
      (∑i, fixedWidthJumpToll B m r τ (Z'.disks b.succ i)) =
        ∑i, fixedWidthJumpToll B m r τ (Z.disks b.succ i) := rfl
  change ((∑b, ((∑j, physicalTollCost d g m (Z'.paths b j).1) +
      ∑i, fixedWidthJumpToll B m r τ (Z'.disks b i))) + ∑i, T (P.2.1 i)) =
    physicalTollCost d g m γ.1 + fixedWidthJumpToll B m r τ V +
      ((∑b, ((∑j, physicalTollCost d g m (Z.paths b j).1) +
        ∑i, fixedWidthJumpToll B m r τ (Z.disks b i))) + ∑i, T (P.2.1 i))
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [hpath, hdisk]
  simp_rw [htail, hdtail]
  ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrependOldBlockJump ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev prependOldJumpPattern {I : Type*} {n : ℕ} (P : BoundedBlockPattern I n) (i : I) :
    BoundedBlockPattern I (n+1) :=
  ⟨⟨P.1.val+1, by omega⟩, Fin.cons i P.2.1,
    Fin.cons ⟨0, by omega⟩ (fun b => ⟨(P.2.2 b).val, by omega⟩)⟩
theorem blockAnchors_prependOld_tail {X I : Type*} {n : ℕ}
    (F H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n) (i : I)
    (k : Fin (P.1.val+2)) :
    blockAnchors F H O (prependOldJumpPattern P i) k.succ = blockAnchors (O i) H O P k := by
  have hlabels : (fun j => O ((prependOldJumpPattern P i).2.1 j)) =
      Fin.cons (O i) (fun j => O (P.2.1 j)) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  simp only [blockAnchors, Fin.cons_succ, hlabels]
  rw [← Fin.cons_snoc_eq_snoc_cons]
theorem blockAnchors_change_first_succ {X I : Type*} {n : ℕ}
    (F F' H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n)
    (k : Fin (P.1.val+1)) :
    blockAnchors F H O P k.succ = blockAnchors F' H O P k.succ := rfl
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] {n : ℕ}
public def prependOldBlockJump (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) (i : I) :
    JumpBlockCode d (prependOldJumpPattern P i) where
  paths := Fin.cons (fun _ => γ) Z.paths
  disks := Fin.cons Fin.elim0 Z.disks
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem prependOldBlockJump_valid
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F F' H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : IsJumpBlockCode d ν N B F H O P Z)
    (γ : TaggedPhysicalPath d) (hγ : AllowedTaggedPath d ν N (γ.1.val, γ.2))
    (i : I) (hstart : γ.1.val ⊥ ∈ F' ∩ d.quotientDomain)
    (hleft : γ.1.val ⊤ ∈ O i ∩ d.quotientDomain)
    (hright : (Z.paths 0 0).1.val ⊥ ∈ O i ∩ d.quotientDomain) :
    IsJumpBlockCode d ν N B F' H O (prependOldJumpPattern P i) (prependOldBlockJump d P Z γ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact Fin.cases (fun _ => hγ) (fun b j => hZ.allowed b j) b
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · change γ.1.val ⊥ ∈ F' ∩ d.quotientDomain
      exact hstart
    · rw [Fin.castSucc_succ, blockAnchors_prependOld_tail]
      refine Fin.cases ?_ (fun b => ?_) b
      · change (Z.paths 0 0).1.val ⊥ ∈ O i ∩ d.quotientDomain
        exact hright
      · change (Z.paths b.succ 0).1.val ⊥ ∈
          blockAnchors (O i) H O P b.succ.castSucc ∩ d.quotientDomain
        rw [blockAnchors_internal]
        have h := hZ.start b.succ
        rw [blockAnchors_internal] at h
        exact h
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · change γ.1.val ⊤ ∈ blockAnchors F' H O (prependOldJumpPattern P i) (0 : Fin (P.1.val+2)).succ ∩ _
      rw [blockAnchors_prependOld_tail, blockAnchors_zero]
      exact hleft
    · rw [blockAnchors_prependOld_tail]
      change (Z.paths b (Fin.last (P.2.2 b).val)).1.val ⊤ ∈
        blockAnchors (O i) H O P b.succ ∩ d.quotientDomain
      rw [blockAnchors_change_first_succ (O i) F H O P]
      exact hZ.finish b
  · intro b
    exact Fin.cases (fun j => Fin.elim0 j) (fun b j => hZ.left b j) b
  · intro b
    exact Fin.cases (fun j => Fin.elim0 j) (fun b j => hZ.right b j) b
  · intro b
    exact Fin.cases (fun j => Fin.elim0 j) (fun b j => hZ.meets b j) b
omit [MeasurableSpace X] in
theorem prependOldBlockJump_cost
    (d : PathCodeData X Y) (B : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (γ : TaggedPhysicalPath d) (i : I) :
    jumpBlockCost d B g m r τ T (prependOldJumpPattern P i) (prependOldBlockJump d P Z γ i) =
      physicalTollCost d g m γ.1 + T i + jumpBlockCost d B g m r τ T P Z := by
  let Z' := prependOldBlockJump d P Z γ i
  have hpath : (∑j, physicalTollCost d g m (Z'.paths 0 j).1) =
      physicalTollCost d g m γ.1 := by
    change (∑j : Fin 1, physicalTollCost d g m γ.1) = _
    simp
  have hdisk : (∑k, fixedWidthJumpToll B m r τ (Z'.disks 0 k)) = 0 := by
    change (∑k : Fin 0, fixedWidthJumpToll B m r τ (Z'.disks 0 k)) = 0
    simp
  have htail (b : Fin (P.1.val+1)) :
      (∑j, physicalTollCost d g m (Z'.paths b.succ j).1) =
        ∑j, physicalTollCost d g m (Z.paths b j).1 := rfl
  have hdtail (b : Fin (P.1.val+1)) :
      (∑k, fixedWidthJumpToll B m r τ (Z'.disks b.succ k)) =
        ∑k, fixedWidthJumpToll B m r τ (Z.disks b k) := rfl
  have hlabel : (∑k, T ((prependOldJumpPattern P i).2.1 k)) =
      T i + ∑k, T (P.2.1 k) := by
    change (∑k : Fin (P.1.val+1), T ((Fin.cons i P.2.1 : Fin (P.1.val+1) → I) k)) = _
    rw [Fin.sum_univ_succ]
    rfl
  change ((∑b, ((∑j, physicalTollCost d g m (Z'.paths b j).1) +
      ∑k, fixedWidthJumpToll B m r τ (Z'.disks b k))) +
        ∑k, T ((prependOldJumpPattern P i).2.1 k)) =
    physicalTollCost d g m γ.1 + T i +
      ((∑b, ((∑j, physicalTollCost d g m (Z.paths b j).1) +
        ∑k, fixedWidthJumpToll B m r τ (Z.disks b k))) + ∑k, T (P.2.1 k))
  conv_lhs => rw [Fin.sum_univ_succ]
  rw [hpath, hdisk, hlabel]
  simp_rw [htail, hdtail]
  simp only [add_zero]
  ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ReanchorBlockCode ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] {n : ℕ}
theorem reanchor_jumpBlockCode
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F H F' H' : Set X) (O : I → Set X) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : IsJumpBlockCode d ν N B F H O P Z)
    (hstart : (Z.paths 0 0).1.val ⊥ ∈ F' ∩ d.quotientDomain)
    (hend : (Z.paths (Fin.last P.1.val) (Fin.last (P.2.2 (Fin.last P.1.val)).val)).1.val ⊤ ∈
      H' ∩ d.quotientDomain) :
    IsJumpBlockCode d ν N B F' H' O P Z := by
  refine ⟨hZ.allowed, ?_, ?_, hZ.left, hZ.right, hZ.meets⟩
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · simpa using hstart
    · rw [blockAnchors_internal]
      have h := hZ.start b.succ
      rw [blockAnchors_internal] at h
      exact h
  · intro b
    refine Fin.lastCases ?_ (fun b => ?_) b
    · simpa only [Fin.succ_last, blockAnchors_last] using hend
    · rw [Fin.succ_castSucc, blockAnchors_internal]
      have h := hZ.finish b.castSucc
      rw [Fin.succ_castSucc, blockAnchors_internal] at h
      exact h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SinglePieceBlock ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev singlePiecePattern (I : Type*) : BoundedBlockPattern I 0 :=
  ⟨⟨0, by omega⟩, Fin.elim0, fun _ => ⟨0, by omega⟩⟩
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def singlePieceBlock (d : PathCodeData X Y) (γ : TaggedPhysicalPath d) :
    JumpBlockCode d (singlePiecePattern I) where
  paths := fun _ _ => γ
  disks := fun _ i => Fin.elim0 i
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem singlePieceBlock_valid
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F H : Set X) (O : I → Set X) (γ : TaggedPhysicalPath d)
    (hγ : AllowedTaggedPath d ν N (γ.1.val, γ.2))
    (hstart : γ.1.val ⊥ ∈ F ∩ d.quotientDomain)
    (hend : γ.1.val ⊤ ∈ H ∩ d.quotientDomain) :
    IsJumpBlockCode d ν N B F H O (singlePiecePattern I) (singlePieceBlock d γ) := by
  refine ⟨fun _ _ => hγ, ?_, ?_, fun _ i => Fin.elim0 i,
    fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  · intro b
    have hb : b = 0 := by
      apply Fin.ext
      have hlt : b.val < 1 := b.isLt
      omega
    subst b
    simpa [singlePieceBlock] using hstart
  · intro b
    have hb : b = 0 := by
      apply Fin.ext
      have hlt : b.val < 1 := b.isLt
      omega
    subst b
    change γ.1.val ⊤ ∈ H ∩ d.quotientDomain
    exact hend
omit [MeasurableSpace X] in
@[simp] theorem singlePieceBlock_cost
    (d : PathCodeData X Y) (B : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞) (γ : TaggedPhysicalPath d) :
    jumpBlockCost d B g m r τ T (singlePiecePattern I) (singlePieceBlock d γ) =
      physicalTollCost d g m γ.1 := by
  simp [jumpBlockCost, singlePiecePattern, singlePieceBlock]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BlockCodeInvariants ===
section
open Set MeasureTheory
noncomputable section
namespace CircleDomainRigidity
variable {X Y I K : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] {n : ℕ}
public def BlockPathsInDomain (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) : Prop :=
  ∀b j, (Z.paths b j).1.val ⊥ ∈ d.quotientDomain ∧ (Z.paths b j).1.val ⊤ ∈ d.quotientDomain
public def BlockDisksFrom (d : PathCodeData X Y) (W : K → Set X) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) : Prop := ∀b i, ∃k, Z.disks b i = W k
theorem jumpBlockCode_initial_eq
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B H : Set X) (O : I → Set X) (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P)
    {x : X} (hZ : IsJumpBlockCode d ν N B {x} H O P Z) : (Z.paths 0 0).1.val ⊥ = x := by
  have h := (hZ.start 0).1
  simpa only [Fin.castSucc_zero, blockAnchors_zero, mem_singleton_iff] using h
theorem jumpBlockCode_terminal_eq
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F : Set X) (O : I → Set X) (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P)
    {y : X} (hZ : IsJumpBlockCode d ν N B F {y} O P Z) :
    (Z.paths (Fin.last P.1.val) (Fin.last (P.2.2 (Fin.last P.1.val)).val)).1.val ⊤ = y := by
  have h := (hZ.finish (Fin.last P.1.val)).1
  simpa only [Fin.succ_last, blockAnchors_last, mem_singleton_iff] using h
omit [MeasurableSpace X] in
theorem singlePieceBlock_inDomain (d : PathCodeData X Y) (γ : TaggedPhysicalPath d)
    (h0 : γ.1.val ⊥ ∈ d.quotientDomain) (h1 : γ.1.val ⊤ ∈ d.quotientDomain) :
    BlockPathsInDomain d (singlePiecePattern I) (singlePieceBlock d γ) := fun _ _ => ⟨h0, h1⟩
omit [MeasurableSpace X] in
theorem singlePieceBlock_disksFrom (d : PathCodeData X Y) (γ : TaggedPhysicalPath d) (W : K → Set X) :
    BlockDisksFrom d W (singlePiecePattern I) (singlePieceBlock d γ) := fun _ i => Fin.elim0 i
omit [MeasurableSpace X] in
theorem replaceInitialTruePiece_inDomain (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : BlockPathsInDomain d P Z) (γ : TaggedPhysicalPath d)
    (h0 : γ.1.val ⊥ ∈ d.quotientDomain) (h1 : γ.1.val ⊤ ∈ d.quotientDomain) :
    BlockPathsInDomain d P (replaceInitialTruePiece d P Z γ) := by
  intro b
  refine Fin.cases ?_ (fun b j => hZ b.succ j) b
  intro j
  exact Fin.cases ⟨h0, h1⟩ (fun j => hZ 0 j.succ) j
omit [MeasurableSpace X] in
theorem replaceInitialTruePiece_disksFrom (d : PathCodeData X Y) (W : K → Set X)
    (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P) (hZ : BlockDisksFrom d W P Z)
    (γ : TaggedPhysicalPath d) : BlockDisksFrom d W P (replaceInitialTruePiece d P Z γ) := hZ
omit [MeasurableSpace X] in
theorem prependNewBlockJump_inDomain (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : BlockPathsInDomain d P Z) (γ : TaggedPhysicalPath d) (V : Set X)
    (h0 : γ.1.val ⊥ ∈ d.quotientDomain) (h1 : γ.1.val ⊤ ∈ d.quotientDomain) :
    BlockPathsInDomain d (prependNewJumpPattern P) (prependNewBlockJump d P Z γ V) := by
  intro b
  refine Fin.cases ?_ (fun b j => hZ b.succ j) b
  intro j
  exact Fin.cases ⟨h0, h1⟩ (fun j => hZ 0 j) j
omit [MeasurableSpace X] in
theorem prependNewBlockJump_disksFrom (d : PathCodeData X Y) (W : K → Set X)
    (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P) (hZ : BlockDisksFrom d W P Z)
    (γ : TaggedPhysicalPath d) (k : K) :
    BlockDisksFrom d W (prependNewJumpPattern P) (prependNewBlockJump d P Z γ (W k)) := by
  intro b
  refine Fin.cases ?_ (fun b i => hZ b.succ i) b
  intro i
  exact Fin.cases ⟨k, rfl⟩ (fun i => hZ 0 i) i
omit [MeasurableSpace X] in
theorem prependOldBlockJump_inDomain (d : PathCodeData X Y) (P : BoundedBlockPattern I n)
    (Z : JumpBlockCode d P) (hZ : BlockPathsInDomain d P Z) (γ : TaggedPhysicalPath d) (i : I)
    (h0 : γ.1.val ⊥ ∈ d.quotientDomain) (h1 : γ.1.val ⊤ ∈ d.quotientDomain) :
    BlockPathsInDomain d (prependOldJumpPattern P i) (prependOldBlockJump d P Z γ i) := by
  intro b
  exact Fin.cases (fun _ => ⟨h0, h1⟩) (fun b j => hZ b j) b
omit [MeasurableSpace X] in
theorem prependOldBlockJump_disksFrom (d : PathCodeData X Y) (W : K → Set X)
    (P : BoundedBlockPattern I n) (Z : JumpBlockCode d P) (hZ : BlockDisksFrom d W P Z)
    (γ : TaggedPhysicalPath d) (i : I) :
    BlockDisksFrom d W (prependOldJumpPattern P i) (prependOldBlockJump d P Z γ i) := by
  intro b
  exact Fin.cases (fun j => Fin.elim0 j) (fun b j => hZ b j) b
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MixedChainNormalization ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y I K : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_grouped_code_of_paid_chain
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B : Set X) (O : I → Set X) (W : K → Set X) (hW : ∀k, (W k ∩ B).Nonempty)
    (T : I → ℝ≥0∞) (r : ℝ≥0∞) (τ : ℝ)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {x y : X} {c : ℝ≥0∞}
    (hc : PaidChain (physicalJumpEdge d ν N g m (Sum.elim O W)
      (Sum.elim T (fun k => fixedWidthJumpToll B m r τ (W k)))) x y c)
    (hx : x ∈ d.quotientDomain) (hy : y ∈ d.quotientDomain) :
    ∃n : ℕ, ∃P : BoundedBlockPattern I n, ∃Z : JumpBlockCode d P,
      IsJumpBlockCode d ν N B {x} {y} O P Z ∧ jumpBlockCost d B g m r τ T P Z = c ∧
      BlockPathsInDomain d P Z ∧ BlockDisksFrom d W P Z := by
  classical
  induction hc with
  | refl x =>
      obtain ⟨γ, θ, hγ, heq, hcost⟩ := exists_allowed_constant_physical_path d hdisj ν N hx g m (hm _ hx)
      let Γ : TaggedPhysicalPath d := (γ, θ)
      refine ⟨0, singlePiecePattern I, singlePieceBlock d Γ, ?_, ?_, ?_, ?_⟩
      · exact singlePieceBlock_valid d ν N B {x} {x} O Γ hγ
          ⟨heq ⊥, (heq ⊥).symm ▸ hx⟩ ⟨heq ⊤, (heq ⊤).symm ▸ hx⟩
      · rw [singlePieceBlock_cost]
        exact hcost
      · exact singlePieceBlock_inDomain d Γ ((heq ⊥).symm ▸ hx) ((heq ⊤).symm ▸ hx)
      · exact singlePieceBlock_disksFrom d Γ W
  | @cons x y z a b hedge _ ih =>
      rcases hedge with ⟨Γ, hΓ, hΓ0, hΓ1, hxU, hyU, hΓcost⟩ | ⟨i, hxV, hyV, ha⟩
      · obtain ⟨n, P, Z, hZ, hZcost, hdom, hfrom⟩ := ih hyU hy
        have hinit := jumpBlockCode_initial_eq d ν N B {z} O P Z hZ
        obtain ⟨γ, hγ, hγ0, hγ1, hγcost⟩ := exists_allowed_joined_full_cost d hU ν N g hg m hm
          Γ (Z.paths 0 0) hΓ (hZ.allowed 0 0) (hΓ0.symm ▸ hxU) (hΓ1.symm ▸ hyU)
          (hdom 0 0).2 (hΓ1.trans hinit.symm) hpoint
        have hstart : γ.1.val ⊥ ∈ {x} ∩ d.quotientDomain :=
          ⟨hγ0.trans hΓ0, (hγ0.trans hΓ0).symm ▸ hxU⟩
        have hpcost : physicalTollCost d g m γ.1 = a + physicalTollCost d g m (Z.paths 0 0).1 := by
          rw [hγcost, hΓcost]
        refine ⟨n, P, replaceInitialTruePiece d P Z γ, ?_, ?_, ?_, ?_⟩
        · exact replaceInitialTruePiece_valid d ν N B {y} {x} {z} O P Z hZ γ hγ hstart hγ1
        · rw [replaceInitialTruePiece_cost d B g m r τ T P Z γ a hpcost, hZcost]
        · exact replaceInitialTruePiece_inDomain d P Z hdom γ hstart.2 (hγ1.symm ▸ (hdom 0 0).2)
        · exact replaceInitialTruePiece_disksFrom d W P Z hfrom γ
      · cases i with
        | inl i =>
            obtain ⟨n, P, Z, hZ, hZcost, hdom, hfrom⟩ := ih hyV.2 hy
            have hinit := jumpBlockCode_initial_eq d ν N B {z} O P Z hZ
            obtain ⟨γ, θ, hγ, heq, hγcost⟩ := exists_allowed_constant_physical_path
              d hdisj ν N hxV.2 g m (hm _ hxV.2)
            let Γ : TaggedPhysicalPath d := (γ, θ)
            have hstart : Γ.1.val ⊥ ∈ {x} ∩ d.quotientDomain :=
              ⟨heq ⊥, (heq ⊥).symm ▸ hxV.2⟩
            have hleft : Γ.1.val ⊤ ∈ O i ∩ d.quotientDomain := (heq ⊤).symm ▸ hxV
            have hright : (Z.paths 0 0).1.val ⊥ ∈ O i ∩ d.quotientDomain := hinit.symm ▸ hyV
            refine ⟨n+1, prependOldJumpPattern P i, prependOldBlockJump d P Z Γ i, ?_, ?_, ?_, ?_⟩
            · exact prependOldBlockJump_valid d ν N B {y} {x} {z} O P Z hZ Γ hγ i hstart hleft hright
            · rw [prependOldBlockJump_cost, hγcost, zero_add, hZcost]
              exact congrArg (fun t => t + b) ha.symm
            · exact prependOldBlockJump_inDomain d P Z hdom Γ i hstart.2 hleft.2
            · exact prependOldBlockJump_disksFrom d W P Z hfrom Γ i
        | inr k =>
            obtain ⟨n, P, Z, hZ, hZcost, hdom, hfrom⟩ := ih hyV.2 hy
            have hinit := jumpBlockCode_initial_eq d ν N B {z} O P Z hZ
            obtain ⟨γ, θ, hγ, heq, hγcost⟩ := exists_allowed_constant_physical_path
              d hdisj ν N hxV.2 g m (hm _ hxV.2)
            let Γ : TaggedPhysicalPath d := (γ, θ)
            have hstart : Γ.1.val ⊥ ∈ {x} ∩ d.quotientDomain :=
              ⟨heq ⊥, (heq ⊥).symm ▸ hxV.2⟩
            have hleft : Γ.1.val ⊤ ∈ W k := (heq ⊤).symm ▸ hxV.1
            have hright : (Z.paths 0 0).1.val ⊥ ∈ W k := hinit.symm ▸ hyV.1
            refine ⟨n+1, prependNewJumpPattern P, prependNewBlockJump d P Z Γ (W k), ?_, ?_, ?_, ?_⟩
            · exact prependNewBlockJump_valid d ν N B {y} {x} {z} O P Z hZ Γ hγ (W k)
                hstart hleft hright (hW k)
            · rw [prependNewBlockJump_cost, hγcost, zero_add, hZcost]
              exact congrArg (fun t => t + b) ha.symm
            · exact prependNewBlockJump_inDomain d P Z hdom Γ (W k) hstart.2 ((heq ⊤).symm ▸ hxV.2)
            · exact prependNewBlockJump_disksFrom d W P Z hfrom Γ k
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteJumpFloor ===
section
open scoped ENNReal
namespace CircleDomainRigidity
theorem exists_common_positive_jump_floor {I : Type*} [Fintype I]
    (r : ℝ≥0∞) (hr : 0 < r) (T : I → ℝ≥0∞) (hT : ∀i, 0 < T i) :
    ∃δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ r ∧ ∀i, ENNReal.ofReal δ ≤ T i := by
  classical
  let c : Option I → ℝ≥0∞ := fun i => i.elim r T
  have hne : (Finset.univ : Finset (Option I)).Nonempty := ⟨none, Finset.mem_univ _⟩
  have hc : 0 < Finset.univ.inf' hne c := by
    apply (Finset.lt_inf'_iff hne).mpr
    intro i _
    cases i with
    | none => exact hr
    | some i => exact hT i
  obtain ⟨δ, hδ, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hle (i : Option I) : ENNReal.ofReal (δ : ℝ) ≤ c i := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hd.le.trans (Finset.inf'_le c (Finset.mem_univ i))
  refine ⟨δ, ?_, hle none, fun i => hle (some i)⟩
  exact_mod_cast (ENNReal.coe_pos.mp hδ)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ShrinkingJumpLimits ===
section
open Set Function Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [CompactSpace X]
theorem exists_shrinking_jump_limits
    (B : Set X) (hB : IsClosed B) (m : X → ℝ≥0∞) (ρ : ℝ≥0∞)
    {τ : ℝ} (hτ : 0 < τ) (V : ℕ → Set X) (x y : ℕ → X)
    (hx : ∀n, x n ∈ V n) (hy : ∀n, y n ∈ V n)
    (hBmeet : ∀n, (V n ∩ B).Nonempty)
    (hdiam : Tendsto (fun n => diam (V n)) atTop (𝓝 0)) :
    ∃(s : ℕ → ℕ) (p : X) (A : ℝ≥0∞), StrictMono s ∧ p ∈ B ∧
      Tendsto (x ∘ s) atTop (𝓝 p) ∧ Tendsto (y ∘ s) atTop (𝓝 p) ∧
      Tendsto (fun n => fixedWidthJumpToll B m ρ τ (V (s n))) atTop (𝓝 A) ∧ m p ≤ A := by
  let v : ℕ → X × ℝ≥0∞ := fun n => (x n, fixedWidthJumpToll B m ρ τ (V n))
  obtain ⟨q, _, s, hs, hv⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (v n))
  have hxs : Tendsto (x ∘ s) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hv
  have hcost : Tendsto (fun n => fixedWidthJumpToll B m ρ τ (V (s n))) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hv
  have hclose (z : ℕ → X) (hz : ∀n, z n ∈ V n) :
      Tendsto (fun n => dist (x (s n)) (z (s n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ (hdiam.comp hs.tendsto_atTop)
    intro n
    exact dist_le_diam_of_mem ((isCompact_univ : IsCompact (univ : Set X)).isBounded.subset (subset_univ (V (s n)))) (hx _) (hz _)
  choose b hb using hBmeet
  have hbV (n : ℕ) : b n ∈ V n := (hb n).1
  have hpB : q.1 ∈ B := hB.mem_of_tendsto (hxs.congr_dist (hclose b hbV))
    (Eventually.of_forall (fun n => (hb (s n)).2))
  exact ⟨s, q.1, q.2, hs, hpB, hxs, hxs.congr_dist (hclose y hy), hcost,
    limiting_fixedWidthJumpToll_ge B m ρ hτ hxs (fun n => hx (s n)) hpB hcost⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteJumpCompactness ===
section
open Set Function Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X I P : Type*} [MetricSpace X] [CompactSpace X] [Fintype I] [Fintype P]
theorem exists_joint_finite_jump_limits
    (B : Set X) (hB : IsClosed B) (m : X → ℝ≥0∞) (r : ℝ≥0∞)
    {τ : ℝ} (hτ : 0 < τ) (V : I → ℕ → Set X) (x y : I → ℕ → X)
    (c : P → ℕ → ℝ≥0∞)
    (hx : ∀i k, x i k ∈ V i k) (hy : ∀i k, y i k ∈ V i k)
    (hmeet : ∀i k, (V i k ∩ B).Nonempty)
    (hdiam : ∀i, Tendsto (fun k => diam (V i k)) atTop (𝓝 0))
    (K M : ℝ≥0∞)
    (hbudget : ∀k, (∑i, c i k) + (∑i, fixedWidthJumpToll B m r τ (V i k)) + K ≤ M) :
    ∃ (s : ℕ → ℕ) (p : I → X) (A : P → ℝ≥0∞) (J : I → ℝ≥0∞),
      StrictMono s ∧ (∀i, p i ∈ B) ∧
      (∀i, Tendsto (x i ∘ s) atTop (𝓝 (p i))) ∧
      (∀i, Tendsto (y i ∘ s) atTop (𝓝 (p i))) ∧
      (∀i, Tendsto (c i ∘ s) atTop (𝓝 (A i))) ∧
      (∀i, Tendsto (fun k => fixedWidthJumpToll B m r τ (V i (s k))) atTop (𝓝 (J i))) ∧
      (∀i, m (p i) ≤ J i) ∧ (∑i, A i) + (∑i, J i) + K ≤ M := by
  let v : ℕ → (I → X) × (P → ℝ≥0∞) × (I → ℝ≥0∞) :=
    fun k => (fun i => x i k, (fun i => c i k),
      (fun i => fixedWidthJumpToll B m r τ (V i k)))
  obtain ⟨q, _, s, hs, hv⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (v k))
  have hxs (i : I) : Tendsto (x i ∘ s) atTop (𝓝 (q.1 i)) :=
    ((continuous_apply i).tendsto q.1).comp ((continuous_fst.tendsto q).comp hv)
  have hAs (i : P) : Tendsto (c i ∘ s) atTop (𝓝 (q.2.1 i)) :=
    ((continuous_apply i).tendsto q.2.1).comp
      ((continuous_fst.tendsto q.2).comp ((continuous_snd.tendsto q).comp hv))
  have hJs (i : I) :
      Tendsto (fun k => fixedWidthJumpToll B m r τ (V i (s k))) atTop (𝓝 (q.2.2 i)) :=
    ((continuous_apply i).tendsto q.2.2).comp
      ((continuous_snd.tendsto q.2).comp ((continuous_snd.tendsto q).comp hv))
  have hclose (i : I) (z : ℕ → X) (hz : ∀k, z k ∈ V i k) :
      Tendsto (fun k => dist (x i (s k)) (z (s k))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ ((hdiam i).comp hs.tendsto_atTop)
    intro k
    exact dist_le_diam_of_mem
      ((isCompact_univ : IsCompact (univ : Set X)).isBounded.subset (subset_univ (V i (s k))))
      (hx i (s k)) (hz (s k))
  have hpB (i : I) : q.1 i ∈ B := by
    choose b hb using hmeet i
    exact hB.mem_of_tendsto ((hxs i).congr_dist (hclose i b (fun k => (hb k).1)))
      (Eventually.of_forall (fun k => (hb (s k)).2))
  have hys (i : I) : Tendsto (y i ∘ s) atTop (𝓝 (q.1 i)) :=
    (hxs i).congr_dist (hclose i (y i) (hy i))
  have hpaid (i : I) : m (q.1 i) ≤ q.2.2 i :=
    limiting_fixedWidthJumpToll_ge B m r hτ (hxs i) (fun k => hx i (s k)) (hpB i) (hJs i)
  have htotal : Tendsto (fun k => (∑i, c i (s k)) +
      (∑i, fixedWidthJumpToll B m r τ (V i (s k))) + K) atTop
      (𝓝 ((∑i, q.2.1 i) + (∑i, q.2.2 i) + K)) :=
    ((tendsto_finsetSum _ (fun i _ => hAs i)).add
      (tendsto_finsetSum _ (fun i _ => hJs i))).add tendsto_const_nhds
  exact ⟨s, q.1, q.2.1, q.2.2, hs, hpB, hxs, hys, hAs, hJs, hpaid,
    le_of_tendsto htotal (Eventually.of_forall (fun k => hbudget (s k)))⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FixedPatternJumpRemoval ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_old_chain_of_shrinking_blocks
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (q : ℕ) (E : Fin (q+2) → Set Sphere)
    (hE : ∀i, frontier (E i) ⊆ d.quotientDomain) (T : Fin q → ℝ≥0∞)
    (shape : Fin (q+1) → ℕ)
    (Γ : ∀b, Fin (shape b + 1) → ℕ → TaggedPhysicalPath d)
    (hΓ : ∀b j k, AllowedTaggedPath d ν N ((Γ b j k).1.val, (Γ b j k).2))
    (hΓF : ∀b k, (Γ b 0 k).1.val ⊥ ∈ E b.castSucc ∩ d.quotientDomain)
    (hΓH : ∀b k, (Γ b (Fin.last (shape b)) k).1.val ⊤ ∈ E b.succ ∩ d.quotientDomain)
    (V : ∀b, Fin (shape b) → ℕ → Set Sphere)
    (hleft : ∀b i k, (Γ b i.castSucc k).1.val ⊤ ∈ V b i k)
    (hright : ∀b i k, (Γ b i.succ k).1.val ⊥ ∈ V b i k)
    (hmeet : ∀b i k, (V b i k ∩ B).Nonempty)
    (hdiam : ∀b i, Tendsto (fun k => Metric.diam (V b i k)) atTop (𝓝 0))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (r : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ) (M : ℝ≥0∞) (hM : M < ∞)
    (hbudget : ∀k, (∑b, ((∑j, physicalTollCost d g m (Γ b j k).1) +
      ∑i, fixedWidthJumpToll B m r τ (V b i k))) + (∑i, T i) ≤ M)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃x ∈ E 0 ∩ d.quotientDomain, ∃y ∈ E (Fin.last (q+1)) ∩ d.quotientDomain,
      ∃c : ℝ≥0∞,
        PaidChain (physicalJumpEdge d ν N g m (fun i : Fin q => E i.succ.castSucc) T) x y c ∧
        c ≤ M + ENNReal.ofReal η := by
  let I := Σb : Fin (q+1), Fin (shape b)
  let P := Σb : Fin (q+1), Fin (shape b + 1)
  let V' : I → ℕ → Set Sphere := fun i k => V i.1 i.2 k
  let x' : I → ℕ → Sphere := fun i k => (Γ i.1 i.2.castSucc k).1.val ⊤
  let y' : I → ℕ → Sphere := fun i k => (Γ i.1 i.2.succ k).1.val ⊥
  let c' : P → ℕ → ℝ≥0∞ := fun i k => physicalTollCost d g m (Γ i.1 i.2 k).1
  have hb (k : ℕ) : (∑i, c' i k) + (∑i, fixedWidthJumpToll B m r τ (V' i k)) +
      (∑i, T i) ≤ M := by
    simpa only [I, P, V', c', Fintype.sum_sigma, Finset.sum_add_distrib] using hbudget k
  obtain ⟨s, p, A, J, hs, hpB, hend, hstart, hcost, hJcost, hpaid, htotal⟩ :=
    exists_joint_finite_jump_limits B hB m r hτ V' x' y' c'
      (fun i k => hleft i.1 i.2 k) (fun i k => hright i.1 i.2 k)
      (fun i k => hmeet i.1 i.2 k) (fun i => hdiam i.1 i.2) (∑i, T i) M hb
  have hp (i : I) : p i ≠ π OnePoint.infty := fun heq => hinfty (heq ▸ hpB i)
  have hA (i : P) : A i < ∞ := by
    have hi : A i ≤ ∑j, A j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
    exact lt_of_le_of_lt (hi.trans ((le_add_right (le_add_right le_rfl)).trans htotal)) hM
  let C : Fin (q+1) → ℝ≥0∞ := fun b => (∑j, A ⟨b, j⟩) + (∑i, J ⟨b, i⟩)
  let R := physicalJumpEdge d ν N g m (fun i : Fin q => E i.succ.castSucc) T
  let E' : Fin (q+2) → Set Sphere := fun i => E i ∩ d.quotientDomain
  have hblocks (b : Fin (q+1)) (ε : ℝ) (hε : 0 < ε) :
      ∃x ∈ E' b.castSucc, ∃y ∈ E' b.succ, ∃c : ℝ≥0∞,
        PaidChain R x y c ∧ c ≤ C b + ENNReal.ofReal ε := by
    obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_path_replacing_finite_limit_block
      hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense
      ν N (E b.castSucc) (E b.succ) (hE _) (hE _) (shape b)
      (fun i => p ⟨b, i⟩) (fun i => hpB ⟨b, i⟩) (fun i => hp ⟨b, i⟩)
      (fun j k => Γ b j (s k)) (fun j k => hΓ b j (s k))
      (fun k => hΓF b (s k)) (fun k => hΓH b (s k))
      (fun i => hstart ⟨b, i⟩) (fun i => hend ⟨b, i⟩)
      g hg henergy m hm (fun j => A ⟨b, j⟩) (fun j => hA ⟨b, j⟩)
      (fun j => hcost ⟨b, j⟩) (fun i => J ⟨b, i⟩) (fun i => hpaid ⟨b, i⟩)
      w hw hpos hpoint hε
    exact ⟨ρ.val ⊥, hρ0, ρ.val ⊤, hρ1, physicalTollCost d g m ρ,
      PaidChain.single (physicalJumpEdge_of_path d ν N g m _ T (ρ, θ) hρ hρ0.2 hρ1.2), hc⟩
  have hjumps (i : Fin q) (x : Sphere) (hx : x ∈ E' i.succ.castSucc)
      (y : Sphere) (hy : y ∈ E' i.succ.castSucc) : R x y (T i) :=
    physicalJumpEdge_of_jump d ν N g m _ T i hx hy
  obtain ⟨x, hx, y, hy, c, hc, hbound⟩ :=
    exists_paid_chain_from_approximate_blocks R q E' C T hjumps hblocks hη
  refine ⟨x, hx, y, hy, c, hc, hbound.trans ?_⟩
  apply add_le_add _ le_rfl
  simpa only [C, P, I, Fintype.sum_sigma, Finset.sum_add_distrib] using htotal
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BoundedJumpRemoval ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {I : Type*} [Fintype I] [MeasurableSpace C(PathTime, Sphere)]
theorem exists_mesh_preserving_bounded_chain_lower_bound
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (O : I → Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (hO : ∀i, frontier (O i) ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (r : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ) (T : I → ℝ≥0∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {β Δ : ℝ} (hΔ : 0 < Δ) (hΔβ : Δ < β)
    (hlower : ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
      PaidChain (physicalJumpEdge d ν N g m O T) x y c → ENNReal.ofReal β ≤ c)
    (n : ℕ) :
    ∃ε : ℝ, 0 < ε ∧ ∀P : BoundedBlockPattern I n, ∀Z : JumpBlockCode d P,
      IsJumpBlockCode d ν N B F H O P Z →
      (∀b i, Metric.diam (Z.disks b i) ≤ ε) →
      ENNReal.ofReal (β-Δ) ≤ jumpBlockCost d B g m r τ T P Z := by
  classical
  by_contra h
  push Not at h
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  choose P hP using (fun k => h (ε k) (hε k))
  obtain ⟨P₀, s, hs, heq⟩ := exists_constant_finite_pattern_subsequence P
  have hviolations (k : ℕ) : ∃Z : JumpBlockCode d P₀,
      IsJumpBlockCode d ν N B F H O P₀ Z ∧
      (∀b i, Metric.diam (Z.disks b i) ≤ ε (s k)) ∧
      jumpBlockCost d B g m r τ T P₀ Z < ENNReal.ofReal (β-Δ) := by
    have hk := hP (s k)
    rw [heq k] at hk
    exact hk
  choose Z hZ hmesh hcost using hviolations
  have heps : Tendsto (ε ∘ s) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop
  have hdiam (b : Fin (P₀.1.val+1)) (i : Fin (P₀.2.2 b).val) :
      Tendsto (fun k => Metric.diam ((Z k).disks b i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.diam_nonneg) (fun k => hmesh k b i) heps
  let E := blockAnchors F H O P₀
  let T' : Fin P₀.1.val → ℝ≥0∞ := fun i => T (P₀.2.1 i)
  have hbudget (k : ℕ) :
      (∑b, ((∑j, physicalTollCost d g m ((Z k).paths b j).1) +
        ∑i, fixedWidthJumpToll B m r τ ((Z k).disks b i))) + (∑i, T' i) ≤
      ENNReal.ofReal (β-Δ) := (hcost k).le
  have hhalf : 0 < Δ/2 := by positivity
  obtain ⟨x, hx, y, hy, c, hc, hcb⟩ := exists_old_chain_of_shrinking_blocks
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N P₀.1.val E (blockAnchors_frontier F H d.quotientDomain O P₀ hF hH hO) T'
    (fun b => (P₀.2.2 b).val) (fun b j k => (Z k).paths b j)
    (fun b j k => (hZ k).allowed b j) (fun b k => (hZ k).start b)
    (fun b k => (hZ k).finish b) (fun b i k => (Z k).disks b i)
    (fun b i k => (hZ k).left b i) (fun b i k => (hZ k).right b i)
    (fun b i k => (hZ k).meets b i) hdiam
    g hg henergy m hm r hτ (ENNReal.ofReal (β-Δ)) ENNReal.ofReal_lt_top hbudget
    w hw hpos hpoint hhalf
  have hcOld : PaidChain (physicalJumpEdge d ν N g m O T) x y c := by
    clear hx hy hcb
    induction hc with
    | refl x => exact PaidChain.refl x
    | @cons x y z a b hxy _ ih =>
      apply PaidChain.cons ?_ ih
      rcases hxy with hpath | ⟨i, hxi, hyi, ha⟩
      · exact Or.inl hpath
      · change x ∈ blockAnchors F H O P₀ i.succ.castSucc ∩ d.quotientDomain at hxi
        change y ∈ blockAnchors F H O P₀ i.succ.castSucc ∩ d.quotientDomain at hyi
        rw [blockAnchors_internal] at hxi hyi
        exact Or.inr ⟨P₀.2.1 i, hxi, hyi, ha⟩
  have hxF : x ∈ F ∩ d.quotientDomain := by simpa [E] using hx
  have hyH : y ∈ H ∩ d.quotientDomain := by simpa [E] using hy
  have hstrict : ENNReal.ofReal (β-Δ) + ENNReal.ofReal (Δ/2) < ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_add (by linarith : 0 ≤ β-Δ) hhalf.le]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < β) |>.mpr (by linarith)
  exact (hlower x hxF y hyH c hcOld).not_gt (hcb.trans_lt hstrict)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.JumpBlockCountBound ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
omit [MeasurableSpace X] in
theorem exists_uniform_block_pattern_bound
    (d : PathCodeData X Y) (B : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ)
    (hr : ENNReal.ofReal δ ≤ r) (hT : ∀i, ENNReal.ofReal δ ≤ T i)
    {M : ℝ≥0∞} (hM : M < ∞) :
    ∃N : ℕ, ∀n : ℕ, ∀P : BoundedBlockPattern I n, ∀Z : JumpBlockCode d P,
      jumpBlockCost d B g m r τ T P Z ≤ M →
      P.1.val ≤ N ∧ ∀b, (P.2.2 b).val ≤ N := by
  obtain ⟨N, hN⟩ := exists_uniform_jump_count_bound hδ hM
  refine ⟨N, fun n P Z hc => ⟨?_, fun b => ?_⟩⟩
  · apply hN P.1.val (fun i => T (P.2.1 i)) (fun i => hT (P.2.1 i))
    exact (le_add_left le_rfl).trans hc
  · apply hN (P.2.2 b).val (fun i => fixedWidthJumpToll B m r τ (Z.disks b i))
      (fun i => hr.trans (fixedWidthJumpToll_ge_floor B m r τ (Z.disks b i)))
    have hsingle : (∑j, physicalTollCost d g m (Z.paths b j).1) +
        (∑i, fixedWidthJumpToll B m r τ (Z.disks b i)) ≤
        ∑a, ((∑j, physicalTollCost d g m (Z.paths a j).1) +
          (∑i, fixedWidthJumpToll B m r τ (Z.disks a i))) :=
      Finset.single_le_sum
        (f := fun a : Fin (P.1.val+1) => (∑j, physicalTollCost d g m (Z.paths a j).1) +
          (∑i, fixedWidthJumpToll B m r τ (Z.disks a i)))
        (fun _ _ => zero_le) (Finset.mem_univ b)
    exact (le_add_left le_rfl).trans (hsingle.trans ((le_add_right le_rfl).trans hc))
public def reboundBlockPattern {n N : ℕ} (P : BoundedBlockPattern I n)
    (hold : P.1.val ≤ N) (hnew : ∀b, (P.2.2 b).val ≤ N) : BoundedBlockPattern I N :=
  ⟨⟨P.1.val, Nat.lt_succ_of_le hold⟩, P.2.1,
    fun b => ⟨(P.2.2 b).val, Nat.lt_succ_of_le (hnew b)⟩⟩
public def reboundJumpBlock (d : PathCodeData X Y) {n N : ℕ} (P : BoundedBlockPattern I n)
    (hold : P.1.val ≤ N) (hnew : ∀b, (P.2.2 b).val ≤ N) (Z : JumpBlockCode d P) :
    JumpBlockCode d (reboundBlockPattern P hold hnew) := ⟨Z.paths, Z.disks⟩
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem reboundJumpBlock_valid (d : PathCodeData X Y) (ν : Measure X)
    (Ntags : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (B F H : Set X) (O : I → Set X) {n N : ℕ} (P : BoundedBlockPattern I n)
    (hold : P.1.val ≤ N) (hnew : ∀b, (P.2.2 b).val ≤ N) (Z : JumpBlockCode d P)
    (hZ : IsJumpBlockCode d ν Ntags B F H O P Z) :
    IsJumpBlockCode d ν Ntags B F H O (reboundBlockPattern P hold hnew)
      (reboundJumpBlock d P hold hnew Z) :=
  ⟨hZ.allowed, hZ.start, hZ.finish, hZ.left, hZ.right, hZ.meets⟩
omit [MeasurableSpace X] in
@[simp] theorem reboundJumpBlock_cost (d : PathCodeData X Y) (B : Set X)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (r : ℝ≥0∞) (τ : ℝ) (T : I → ℝ≥0∞)
    {n N : ℕ} (P : BoundedBlockPattern I n) (hold : P.1.val ≤ N)
    (hnew : ∀b, (P.2.2 b).val ≤ N) (Z : JumpBlockCode d P) :
    jumpBlockCost d B g m r τ T (reboundBlockPattern P hold hnew)
      (reboundJumpBlock d P hold hnew Z) = jumpBlockCost d B g m r τ T P Z := rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.JumpLevelRemoval ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {I : Type*} [Fintype I] [MeasurableSpace C(PathTime, Sphere)]
theorem exists_mesh_preserving_chain_lower_bound
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (O : I → Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (hO : ∀i, frontier (O i) ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (r : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ) (T : I → ℝ≥0∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {β Δ : ℝ} (hΔ : 0 < Δ) (hΔβ : Δ < β)
    (hlower : ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
      PaidChain (physicalJumpEdge d ν N g m O T) x y c → ENNReal.ofReal β ≤ c)
    {δ : ℝ} (hδ : 0 < δ) (hrfloor : ENNReal.ofReal δ ≤ r)
    (hT : ∀i, ENNReal.ofReal δ ≤ T i) :
    ∃ε : ℝ, 0 < ε ∧ ∀n : ℕ, ∀P : BoundedBlockPattern I n, ∀Z : JumpBlockCode d P,
      IsJumpBlockCode d ν N B F H O P Z →
      (∀b i, Metric.diam (Z.disks b i) ≤ ε) →
      ENNReal.ofReal (β-Δ) ≤ jumpBlockCost d B g m r τ T P Z := by
  obtain ⟨K, hK⟩ := exists_uniform_block_pattern_bound d B g m r τ T hδ hrfloor hT
    (M := ENNReal.ofReal (β-Δ)) ENNReal.ofReal_lt_top
  obtain ⟨ε, hε, hmeshBound⟩ := exists_mesh_preserving_bounded_chain_lower_bound
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N F H O hF hH hO g hg henergy m hm r hτ T w hw hpos hpoint hΔ hΔβ hlower K
  refine ⟨ε, hε, fun n P Z hZ hmesh => ?_⟩
  by_contra hlow
  have hc : jumpBlockCost d B g m r τ T P Z < ENNReal.ofReal (β-Δ) := lt_of_not_ge hlow
  obtain ⟨hold, hnew⟩ := hK n P Z hc.le
  have hc' := hmeshBound (reboundBlockPattern P hold hnew) (reboundJumpBlock d P hold hnew Z)
    (reboundJumpBlock_valid d ν N B F H O P hold hnew Z hZ) hmesh
  exact hc.not_ge (by simpa using hc')
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PositiveTollJumpRemoval ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {I : Type*} [Fintype I] [MeasurableSpace C(PathTime, Sphere)]
theorem exists_mesh_preserving_positive_toll_chain_lower_bound
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (O : I → Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (hO : ∀i, frontier (O i) ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (r : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ) (T : I → ℝ≥0∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {β Δ : ℝ} (hΔ : 0 < Δ) (hΔβ : Δ < β)
    (hlower : ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
      PaidChain (physicalJumpEdge d ν N g m O T) x y c → ENNReal.ofReal β ≤ c)
    (hrpos : 0 < r) (hTpos : ∀i, 0 < T i) :
    ∃ε : ℝ, 0 < ε ∧ ∀n : ℕ, ∀P : BoundedBlockPattern I n, ∀Z : JumpBlockCode d P,
      IsJumpBlockCode d ν N B F H O P Z →
      (∀b i, Metric.diam (Z.disks b i) ≤ ε) →
      ENNReal.ofReal (β-Δ) ≤ jumpBlockCost d B g m r τ T P Z := by
  obtain ⟨δ, hδ, hrfloor, hT⟩ := exists_common_positive_jump_floor r hrpos T hTpos
  exact exists_mesh_preserving_chain_lower_bound
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N F H O hF hH hO g hg henergy m hm r hτ T w hw hpos hpoint hΔ hΔβ hlower hδ hrfloor hT
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PaidChainJumpRemoval ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {I K : Type*} [Fintype I] [MeasurableSpace C(PathTime, Sphere)]
theorem exists_mesh_preserving_mixed_chain_lower_bound
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (O : I → Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (hO : ∀i, frontier (O i) ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (r : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ) (T : I → ℝ≥0∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {β Δ : ℝ} (hΔ : 0 < Δ) (hΔβ : Δ < β)
    (hlower : ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
      PaidChain (physicalJumpEdge d ν N g m O T) x y c → ENNReal.ofReal β ≤ c)
    (hrpos : 0 < r) (hTpos : ∀i, 0 < T i) :
    ∃ε : ℝ, 0 < ε ∧ ∀W : K → Set Sphere,
      (∀k, (W k ∩ B).Nonempty) → (∀k, Metric.diam (W k) ≤ ε) →
      ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
        PaidChain (physicalJumpEdge d ν N g m (Sum.elim O W)
          (Sum.elim T (fun k => fixedWidthJumpToll B m r τ (W k)))) x y c →
        ENNReal.ofReal (β-Δ) ≤ c := by
  obtain ⟨ε, hε, hbound⟩ := exists_mesh_preserving_positive_toll_chain_lower_bound
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N F H O hF hH hO g hg henergy m hm r hτ T w hw hpos hpoint hΔ hΔβ hlower hrpos hTpos
  refine ⟨ε, hε, ?_⟩
  intro W hW hmesh x hx y hy c hc
  obtain ⟨n, P, Z, hZ, hcost, _, hfrom⟩ := exists_grouped_code_of_paid_chain
    d hU hdisj ν N B O W hW T r τ g hg m hm hpoint hc hx.2 hy.2
  have hstart := jumpBlockCode_initial_eq d ν N B {y} O P Z hZ
  have hend := jumpBlockCode_terminal_eq d ν N B {x} O P Z hZ
  have hZa := reanchor_jumpBlockCode d ν N B {x} {y} F H O P Z hZ
    (hstart.symm ▸ hx) (hend.symm ▸ hy)
  have hmeshZ : ∀b i, Metric.diam (Z.disks b i) ≤ ε := by
    intro b i
    obtain ⟨k, hk⟩ := hfrom b i
    rw [hk]
    exact hmesh k
  rw [← hcost]
  exact hbound n P Z hZa hmeshZ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SafeDustCover ===
section
open Set Metric Function Filter
open scoped Topology
namespace CircleDomainRigidity
theorem exists_safe_small_dust_cover
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {B W : Set X} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hW : IsOpen W) (hBW : B ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃n : ℕ, ∃V : Fin n → Set X,
      (∀i, IsOpen (V i)) ∧ B ⊆ ⋃i, V i ∧
      Pairwise (Disjoint on fun i => closure (V i)) ∧
      (∀i, closure (V i) ⊆ W) ∧
      (∀i, diam (V i) < ε) ∧
      (∀i, (V i ∩ B).Nonempty) ∧
      (∀i, Disjoint (frontier (V i)) B) := by
  classical
  obtain ⟨A, hAo, hBA, hAW⟩ := hB.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hBW)
  obtain ⟨n, U, hUo, hBU, hUd, hdiam⟩ :=
    exists_small_disjoint_open_cover_of_compact_dust hB hTD hε
  let V₀ : Fin n → Set X := fun i => U i ∩ A
  let J := {i : Fin n // (V₀ i ∩ B).Nonempty}
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let V : Fin (Fintype.card J) → Set X := fun i => V₀ (e.symm i).val
  have hsub (i : Fin (Fintype.card J)) : closure (V i) ⊆ closure (U (e.symm i).val) :=
    closure_mono inter_subset_left
  have hcover : B ⊆ ⋃i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hBU hx)
    let j : J := ⟨i, ⟨x, ⟨hi, hBA hx⟩, hx⟩⟩
    exact mem_iUnion.mpr ⟨e j, by simpa only [V, e.symm_apply_apply] using (show x ∈ V₀ i from ⟨hi, hBA hx⟩)⟩
  have hpair : Pairwise (Disjoint on fun i => closure (V i)) := by
    intro i j hij
    apply (hUd (show (e.symm i).val ≠ (e.symm j).val from ?_)).mono (hsub i) (hsub j)
    intro h
    exact hij (e.symm.injective (Subtype.ext h))
  refine ⟨Fintype.card J, V, fun i => (hUo _).inter hAo, hcover, hpair, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (closure_mono (show V i ⊆ A from inter_subset_right)).trans hAW
  · intro i
    exact (diam_mono ((subset_closure : V i ⊆ closure (V i)).trans (hsub i))
      (isClosed_closure.isCompact.isBounded)).trans_lt (hdiam _)
  · intro i
    exact (e.symm i).property
  · intro i
    apply Set.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hxB)
    by_cases hij : i = j
    · subst j
      have hVo : IsOpen (V i) := (hUo _).inter hAo
      rw [hVo.frontier_eq] at hx
      exact hx.2 hj
    · exact Set.disjoint_left.mp (hpair hij) (frontier_subset_closure hx) (subset_closure hj)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NewJumpLevel ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {I : Type*} [Fintype I] [MeasurableSpace C(PathTime, Sphere)]
theorem exists_safe_new_jump_level
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere) (O : I → Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (hO : ∀i, frontier (O i) ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (r : ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ) (T : I → ℝ≥0∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {β Δ : ℝ} (hΔ : 0 < Δ) (hΔβ : Δ < β)
    (hlower : ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
      PaidChain (physicalJumpEdge d ν N g m O T) x y c → ENNReal.ofReal β ≤ c)
    (hrpos : 0 < r) (hTpos : ∀i, 0 < T i)
    (hBU : Bᶜ ⊆ d.quotientDomain) (S : Set Sphere) (hS : IsOpen S) (hBS : B ⊆ S)
    {mesh : ℝ} (hmesh : 0 < mesh) :
    ∃n : ℕ, ∃V : Fin n → Set Sphere,
      (∀i, IsOpen (V i)) ∧ B ⊆ ⋃i, V i ∧
      Pairwise (Disjoint on fun i => closure (V i)) ∧
      (∀i, closure (V i) ⊆ S) ∧ (∀i, Metric.diam (V i) < mesh) ∧
      (∀i, (V i ∩ B).Nonempty) ∧
      (∀i, frontier (V i) ⊆ d.quotientDomain) ∧
      (∀i, 0 < fixedWidthJumpToll B m r τ (V i)) ∧
      ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
        PaidChain (physicalJumpEdge d ν N g m (Sum.elim O V)
          (Sum.elim T (fun i => fixedWidthJumpToll B m r τ (V i)))) x y c →
        ENNReal.ofReal (β-Δ) ≤ c := by
  obtain ⟨ε, hε, hbound⟩ := exists_mesh_preserving_positive_toll_chain_lower_bound
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N F H O hF hH hO g hg henergy m hm r hτ T w hw hpos hpoint hΔ hΔβ hlower hrpos hTpos
  obtain ⟨n, V, hVo, hcover, hpair, hsafe, hdiam, hmeet, hfront⟩ :=
    exists_safe_small_dust_cover hB.isCompact hTD hS hBS (lt_min hε hmesh)
  refine ⟨n, V, hVo, hcover, hpair, hsafe, fun i => (hdiam i).trans_le (min_le_right _ _),
    hmeet, ?_, ?_, ?_⟩
  · intro i x hx
    apply hBU
    exact fun hxB => Set.disjoint_left.mp (hfront i) hx hxB
  · intro i
    exact hrpos.trans_le (le_max_left _ _)
  · intro x hx y hy c hc
    obtain ⟨k, P, Z, hZ, hcost, _, hfrom⟩ := exists_grouped_code_of_paid_chain
      d hU hdisj ν N B O V hmeet T r τ g hg m hm hpoint hc hx.2 hy.2
    have hstart := jumpBlockCode_initial_eq d ν N B {y} O P Z hZ
    have hend := jumpBlockCode_terminal_eq d ν N B {x} O P Z hZ
    have hZa := reanchor_jumpBlockCode d ν N B {x} {y} F H O P Z hZ
      (hstart.symm ▸ hx) (hend.symm ▸ hy)
    rw [← hcost]
    apply hbound k P Z hZa
    intro b i
    obtain ⟨j, hj⟩ := hfrom b i
    rw [hj]
    exact (hdiam j).le.trans (min_le_left _ _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.IncreasingChainRelations ===
section
open Set
open scoped ENNReal
namespace CircleDomainRigidity
namespace PaidChain
variable {X : Type*} {R S : X → X → ℝ≥0∞ → Prop}
theorem mono_relation (hRS : ∀x y c, R x y c → S x y c)
    {x y : X} {c : ℝ≥0∞} (hc : PaidChain R x y c) : PaidChain S x y c := by
  induction hc with
  | refl x => exact .refl x
  | cons h _ ih => exact .cons (hRS _ _ _ h) ih
theorem exists_stage {R : ℕ → X → X → ℝ≥0∞ → Prop}
    (hmono : ∀n k, n ≤ k → ∀x y c, R n x y c → R k x y c)
    {x y : X} {c : ℝ≥0∞}
    (hc : PaidChain (fun x y c => ∃n, R n x y c) x y c) :
    ∃n, PaidChain (R n) x y c := by
  induction hc with
  | refl x => exact ⟨0, .refl x⟩
  | @cons x y z a b h _ ih =>
      obtain ⟨n, hn⟩ := h
      obtain ⟨k, hk⟩ := ih
      exact ⟨max n k, .cons (hmono n _ (le_max_left _ _) _ _ _ hn)
        (hk.mono_relation (hmono k _ (le_max_right _ _)))⟩
end PaidChain
theorem increasing_union_chain_lower_bound {X : Type*}
    (R : ℕ → X → X → ℝ≥0∞ → Prop)
    (hmono : ∀n k, n ≤ k → ∀x y c, R n x y c → R k x y c)
    (F H : Set X) (β : ℝ≥0∞)
    (hlower : ∀n x, x ∈ F → ∀y, y ∈ H → ∀c, PaidChain (R n) x y c → β ≤ c) :
    ∀x ∈ F, ∀y ∈ H, ∀c,
      PaidChain (fun x y c => ∃n, R n x y c) x y c → β ≤ c := by
  intro x hx y hy c hc
  obtain ⟨n, hn⟩ := hc.exists_stage hmono
  exact hlower n x hx y hy c hn
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteJumpSystems ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure FiniteJumpSystem (X : Type*) where
  Label : Type
  finite : Fintype Label
  region : Label → Set X
  toll : Label → ℝ≥0∞
namespace FiniteJumpSystem
variable {X : Type*}
public def empty : FiniteJumpSystem X :=
  ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim⟩
public def append (A : FiniteJumpSystem X) (n : ℕ) (V : Fin n → Set X)
    (T : Fin n → ℝ≥0∞) : FiniteJumpSystem X := by
  letI := A.finite
  exact ⟨A.Label ⊕ Fin n, inferInstance, Sum.elim A.region V, Sum.elim A.toll T⟩
variable {Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def edge (A : FiniteJumpSystem X) (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) : X → X → ℝ≥0∞ → Prop :=
  physicalJumpEdge d ν N g m A.region A.toll
theorem edge_append_old (A : FiniteJumpSystem X) (n : ℕ) (V : Fin n → Set X)
    (T : Fin n → ℝ≥0∞) (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) {x y : X} {a : ℝ≥0∞}
    (h : A.edge d ν N g m x y a) : (A.append n V T).edge d ν N g m x y a := by
  rcases h with h | ⟨i, hx, hy, ha⟩
  · exact Or.inl h
  · exact Or.inr ⟨Sum.inl i, hx, hy, ha⟩
theorem edge_append_new (A : FiniteJumpSystem X) (n : ℕ) (V : Fin n → Set X)
    (T : Fin n → ℝ≥0∞) (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (i : Fin n) {x y : X}
    (hx : x ∈ V i ∩ d.quotientDomain) (hy : y ∈ V i ∩ d.quotientDomain) :
    (A.append n V T).edge d ν N g m x y (T i) :=
  Or.inr ⟨Sum.inr i, hx, hy, rfl⟩
end FiniteJumpSystem
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TrueChainConcatenation ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_path_of_true_paid_chain
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {x y : X} {c : ℝ≥0∞}
    (hc : PaidChain ((FiniteJumpSystem.empty : FiniteJumpSystem X).edge d ν N g m) x y c)
    (hx : x ∈ d.quotientDomain) (hy : y ∈ d.quotientDomain) :
    ∃Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) ∧
      Γ.1.val ⊥ = x ∧ Γ.1.val ⊤ = y ∧ physicalTollCost d g m Γ.1 = c := by
  induction hc with
  | refl x =>
      obtain ⟨γ, θ, hγ, heq, hcost⟩ := exists_allowed_constant_physical_path
        d hdisj ν N hx g m (hm _ hx)
      exact ⟨(γ, θ), hγ, heq ⊥, heq ⊤, hcost⟩
  | @cons x y z a b hedge _ ih =>
      rcases hedge with ⟨Γ, hΓ, hΓ0, hΓ1, hxU, hyU, hΓcost⟩ | ⟨i, _⟩
      · obtain ⟨Δ, hΔ, hΔ0, hΔ1, hΔcost⟩ := ih hyU hy
        obtain ⟨ρ, hρ, hρ0, hρ1, hρcost⟩ := exists_allowed_joined_full_cost
          d hU ν N g hg m hm Γ Δ hΓ hΔ (hΓ0.symm ▸ hxU) (hΓ1.symm ▸ hyU)
          (hΔ1.symm ▸ hy) (hΓ1.trans hΔ0.symm) hpoint
        refine ⟨ρ, hρ, hρ0.trans hΓ0, hρ1.trans hΔ1, ?_⟩
        rw [hρcost, hΓcost, hΔcost]
      · exact PEmpty.elim i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProgressiveJumpSystems ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_progressive_barrier_jump_system
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    (htrue : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ F → Γ.1.val ⊤ ∈ H → ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1)
    (hBU : Bᶜ ⊆ d.quotientDomain) (S : Set Sphere) (hS : IsOpen S) (hBS : B ⊆ S)
    (ρ : ℕ → ℝ≥0∞) (hρ : ∀n, 0 < ρ n)
    (τ mesh : ℕ → ℝ) (hτ : ∀n, 0 < τ n) (hmesh : ∀n, 0 < mesh n) :
    ∃J : ℕ → FiniteJumpSystem Sphere,
      (∀n i, frontier ((J n).region i) ⊆ d.quotientDomain) ∧
      (∀n i, 0 < (J n).toll i) ∧
      (∀n x y c, (J n).edge d ν N g m x y c → (J (n+1)).edge d ν N g m x y c) ∧
      (∀n, ∃k : ℕ, ∃V : Fin k → Set Sphere,
        (∀i, IsOpen (V i)) ∧ B ⊆ ⋃i, V i ∧
        Pairwise (Disjoint on fun i => closure (V i)) ∧
        (∀i, closure (V i) ⊆ S) ∧ (∀i, Metric.diam (V i) < mesh n) ∧
        (∀i, (V i ∩ B).Nonempty) ∧
        ∀i x, x ∈ V i ∩ d.quotientDomain → ∀y, y ∈ V i ∩ d.quotientDomain →
          (J (n+1)).edge d ν N g m x y (fixedWidthJumpToll B m (ρ n) (τ n) (V i))) ∧
      ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
        PaidChain (fun x y c => ∃n, (J n).edge d ν N g m x y c) x y c →
          ENNReal.ofReal ((1 : ℝ)/4) ≤ c := by
  classical
  let Good (n : ℕ) (A : FiniteJumpSystem Sphere) : Prop :=
    (∀i, frontier (A.region i) ⊆ d.quotientDomain) ∧ (∀i, 0 < A.toll i) ∧
    ∀x ∈ F ∩ d.quotientDomain, ∀y ∈ H ∩ d.quotientDomain, ∀c,
      PaidChain (A.edge d ν N g m) x y c → ENNReal.ofReal (barrierStageLower n) ≤ c
  let Stage (n : ℕ) := {A : FiniteJumpSystem Sphere // Good n A}
  let Step (n : ℕ) (A C : FiniteJumpSystem Sphere) : Prop :=
    (∀x y c, A.edge d ν N g m x y c → C.edge d ν N g m x y c) ∧
    ∃k : ℕ, ∃V : Fin k → Set Sphere,
      (∀i, IsOpen (V i)) ∧ B ⊆ ⋃i, V i ∧
      Pairwise (Disjoint on fun i => closure (V i)) ∧
      (∀i, closure (V i) ⊆ S) ∧ (∀i, Metric.diam (V i) < mesh n) ∧
      (∀i, (V i ∩ B).Nonempty) ∧
      ∀i x, x ∈ V i ∩ d.quotientDomain → ∀y, y ∈ V i ∩ d.quotientDomain →
        C.edge d ν N g m x y (fixedWidthJumpToll B m (ρ n) (τ n) (V i))
  have hnext (n : ℕ) (A : Stage n) : ∃C : Stage (n+1), Step n A.val C.val := by
    let := A.val.finite
    obtain ⟨k, V, hVo, hcover, hpair, hsafe, hdiam, hmeet, hfront, hpositive, hlower⟩ :=
      exists_safe_new_jump_level hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj
        hr he hB hTD hbad hUB hdense hinfty ν N F H A.val.region hF hH A.property.1
        g hg henergy m hm (ρ n) (hτ n) A.val.toll w hw hpos hpoint
        (barrierStageLoss_pos n) (barrierStageLoss_lt n) A.property.2.2
        (hρ n) A.property.2.1 hBU S hS hBS (hmesh n)
    let C := A.val.append k V (fun i => fixedWidthJumpToll B m (ρ n) (τ n) (V i))
    have hC : Good (n+1) C := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        change A.val.Label ⊕ Fin k at i
        cases i with
        | inl i => exact A.property.1 i
        | inr i => exact hfront i
      · intro i
        change A.val.Label ⊕ Fin k at i
        cases i with
        | inl i => exact A.property.2.1 i
        | inr i => exact hpositive i
      · intro x hx y hy c hc
        have h := hlower x hx y hy c hc
        rw [barrierStageLower_sub_loss] at h
        exact h
    refine ⟨⟨C, hC⟩, ?_, k, V, hVo, hcover, hpair, hsafe, hdiam, hmeet, ?_⟩
    · intro x y c hc
      exact A.val.edge_append_old k V _ d ν N g m hc
    · intro i x hx y hy
      exact A.val.edge_append_new k V _ d ν N g m i hx hy
  have hzero : Good 0 FiniteJumpSystem.empty := by
    refine ⟨fun i => PEmpty.elim i, fun i => PEmpty.elim i, ?_⟩
    intro x hx y hy c hc
    obtain ⟨Γ, hΓ, hΓ0, hΓ1, hcost⟩ := exists_path_of_true_paid_chain
      d hU hdisj ν N g hg m hm hpoint hc hx.2 hy.2
    rw [barrierStageLower_zero, ← hcost]
    exact htrue Γ hΓ (hΓ0.symm ▸ hx.1) (hΓ1.symm ▸ hy.1)
  let A₀ : Stage 0 := ⟨FiniteJumpSystem.empty, hzero⟩
  let A : ∀n, Stage n := fun n => Nat.rec A₀ (fun n C => Classical.choose (hnext n C)) n
  have hstep (n : ℕ) : Step n (A n).val (A (n+1)).val :=
    Classical.choose_spec (hnext n (A n))
  let J : ℕ → FiniteJumpSystem Sphere := fun n => (A n).val
  have hmono (n k : ℕ) (hnk : n ≤ k) :
      ∀x y c, (J n).edge d ν N g m x y c → (J k).edge d ν N g m x y c := by
    induction k, hnk using Nat.le_induction with
    | base => exact fun _ _ _ h => h
    | succ k hk ih => exact fun x y c hc => (hstep k).1 x y c (ih x y c hc)
  refine ⟨J, fun n => (A n).property.1, fun n => (A n).property.2.1,
    fun n => (hstep n).1, fun n => (hstep n).2, ?_⟩
  intro x hx y hy c hc
  obtain ⟨n, hn⟩ := hc.exists_stage hmono
  exact (ENNReal.ofReal_le_ofReal (quarter_lt_barrierStageLower n).le).trans
    ((A n).property.2.2 x hx y hy c hn)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SupportedJumpTolls ===
section
open Set
open scoped ENNReal
namespace CircleDomainRigidity
variable {X : Type*}
theorem neighborhoodTollSup_inter_eq (B V : Set X) (m : X → ℝ≥0∞)
    (hm : ∀x ∉ B, m x = 0) : neighborhoodTollSup m (B ∩ V) = neighborhoodTollSup m V := by
  unfold neighborhoodTollSup
  apply le_antisymm
  · exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x (le_iSup_of_le hx.2 le_rfl)
  · refine iSup_le fun x => iSup_le fun hx => ?_
    by_cases hxB : x ∈ B
    · exact le_iSup_of_le x (le_iSup_of_le ⟨hxB, hx⟩ le_rfl)
    · rw [hm x hxB]
      exact bot_le
variable [MetricSpace X]
theorem fixedWidthJumpToll_eq_neighborhood (B : Set X) (V : Set X)
    (m : X → ℝ≥0∞) (hm : ∀x ∉ B, m x = 0) (ρ : ℝ≥0∞) (τ : ℝ) :
    fixedWidthJumpToll B m ρ τ V = max ρ (neighborhoodTollSup m (Metric.thickening τ V)) := by
  rw [fixedWidthJumpToll, neighborhoodTollSup_inter_eq B _ m hm]
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SymmetricJumpEdges ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem physicalJumpEdge_symmetric
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (V : I → Set X) (T : I → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {x y : X} {a : ℝ≥0∞} (h : physicalJumpEdge d ν N g m V T x y a) :
    physicalJumpEdge d ν N g m V T y x a := by
  rcases h with ⟨Γ, hΓ, hΓ0, hΓ1, hxU, hyU, hcost⟩ | ⟨i, hx, hy, ha⟩
  · refine Or.inl ⟨reversedTaggedPhysicalPath d Γ, ?_, ?_, ?_, hyU, hxU, ?_⟩
    · exact allowedTaggedPath_reversed d ν N (Γ.1.val, Γ.2) hΓ hpoint
    · change Γ.1.val (unitInterval.symm 0) = y
      rw [unitInterval.symm_zero]
      exact hΓ1
    · change Γ.1.val (unitInterval.symm 1) = x
      rw [unitInterval.symm_one]
      exact hΓ0
    · exact (physicalTollCost_reversed d g m Γ.1).trans hcost
  · exact Or.inr ⟨i, hy, hx, ha⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SeparatingChainPotential ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_separating_chain_potential
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F H : Set Sphere)
    (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    (htrue : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ F → Γ.1.val ⊤ ∈ H → ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1)
    (hBU : Bᶜ ⊆ d.quotientDomain) (S : Set Sphere) (hS : IsOpen S) (hBS : B ⊆ S)
    (hm₂ : (∑' x, m x ^ 2) ≠ ∞) :
    ∃u : Sphere → ℝ,
      (∀x, u x ∈ Icc 0 1) ∧
      (∀x ∈ F ∩ d.quotientDomain, u x = 0) ∧
      (∀x ∈ H ∩ d.quotientDomain, u x = 1) ∧
      (∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
        Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
        ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1) ∧
      ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
        liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s := by
  classical
  let q : ℕ → ℝ := fun n => (1/2)^n
  have hq (n : ℕ) : 0 < q n := pow_pos (by norm_num) n
  have hqlim : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hρlim : Tendsto (fun n => ENNReal.ofReal (q n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hqlim
  obtain ⟨J, _, _, _, hlevels, hlower⟩ := exists_progressive_barrier_jump_system
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N F H hF hH g hg henergy m hm w hw hpos hpoint htrue hBU S hS hBS
    (fun n => ENNReal.ofReal (q n)) (fun n => ENNReal.ofReal_pos.mpr (hq n)) q q hq hq
  let R : Sphere → Sphere → ℝ≥0∞ → Prop := fun x y c => ∃n, (J n).edge d ν N g m x y c
  have hR (x y : Sphere) (c : ℝ≥0∞) (h : R x y c) : R y x c := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, physicalJumpEdge_symmetric d ν N g m (J n).region (J n).toll hpoint hn⟩
  let E := F ∩ d.quotientDomain
  refine ⟨realChainPotential R E, realChainPotential_mem_Icc R E, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change (chainPotential R E x).toReal = 0
    rw [chainPotential_anchor R hx]
    rfl
  · intro y hy
    have hsep : chainPotential R E y = 1 := chainPotential_separated R (fun x hx c hc => by
      simpa using hlower x hx y hy c hc)
    change (chainPotential R E y).toReal = 1
    rw [hsep]
    rfl
  · intro Γ hΓ hx hy
    apply realChainPotential_difference R hR
    exact ⟨0, physicalJumpEdge_of_path d ν N g m (J 0).region (J 0).toll Γ hΓ hx hy⟩
  · intro s hs
    choose k V hVo hcover _ _ hdiam _ hedge using hlevels
    have hindex (n : ℕ) : ∃i, s ∈ V n i := mem_iUnion.mp (hcover n hs)
    choose i hi using hindex
    let W : ℕ → Set Sphere := fun n => V n (i n)
    have hW (n : ℕ) : W n ∈ 𝓝 s := (hVo n (i n)).mem_nhds (hi n)
    have hWsmall (n : ℕ) : W n ⊆ Metric.ball s (q n) := by
      intro x hx
      exact (Metric.dist_le_diam_of_mem (Bornology.IsBounded.subset isCompact_univ.isBounded (subset_univ _))
        hx (hi n)).trans_lt (hdiam n (i n))
    have hmsupport (x : Sphere) (hx : x ∉ B) : m x = 0 := hm x (hBU hx)
    have hj (n : ℕ) (x : Sphere) (hx : x ∈ d.quotientDomain ∩ W n)
        (y : Sphere) (hy : y ∈ d.quotientDomain ∩ W n) :
        R x y (max (ENNReal.ofReal (q n)) (neighborhoodTollSup m (Metric.thickening (q n) (W n)))) := by
      have h := hedge n (i n) x ⟨hx.2, hx.1⟩ y ⟨hy.2, hy.1⟩
      rw [fixedWidthJumpToll_eq_neighborhood B _ m hmsupport] at h
      exact ⟨n+1, h⟩
    have hsclosure : s ∈ closure d.quotientDomain := by
      rw [hdense.closure_eq]
      trivial
    exact chainPotential_boundary_band R hR E d.quotientDomain hm₂ hsclosure hW hWsmall
      hqlim hqlim hρlim hj
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RawGatedBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_raw_gated_barrier
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (hUB : Disjoint d.quotientDomain B) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (E H : Set Sphere) (hE : IsClosed E) (hH : IsClosed H)
    (hEU : E ⊆ d.quotientDomain) (hHU : H ⊆ d.quotientDomain)
    (k : ℕ) (C : ℕ → Set Sphere)
    (hC : ∀j ≤ k, IsCompact (C j)) (hCU : ∀j ≤ k, C j ⊆ d.quotientDomain)
    (hEC : ∀j ≤ k, Disjoint E (C j))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    (hgood : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ E → Γ.1.val ⊤ ∈ H →
      (∀j ≤ k, GateRule (C j) (Subtype.val '' (f ⁻¹' W₂)) Γ.1.val) →
      ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hm₂ : (∑' x, m x ^ 2) ≠ ∞) :
    ∃O : Set Sphere, ∃g₁ : Sphere → ℝ≥0∞, ∃u : Sphere → ℝ,
      IsOpen O ∧ closure O ⊆ d.quotientDomain ∧ Disjoint E (closure O) ∧
      (∀x : d.quotientDomain, x.val ∈ closure O → f x ∉ W₁) ∧
      Measurable g₁ ∧ (∀y, g y ≤ g₁ y) ∧ (∀y, π y ∉ O → g₁ y = g y) ∧
      (∫⁻y, g₁ y ^ 2 ∂sphericalArea) < ∞ ∧
      (∀x, u x ∈ Icc 0 1) ∧ (∀x ∈ E, u x = 0) ∧ (∀x ∈ H, u x = 1) ∧
      (∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
        Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
        ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g₁ m Γ.1) ∧
      ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
        liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s := by
  obtain ⟨O, g₁, hOo, hOU, hEO, hOW, hg₁, hgg₁, hoff, henergy, hlower⟩ :=
    exists_geometric_gate_penalty d hU π hπ he ν N E H hE k C hC hCU hEC
      f hf W₁ W₂ hW₁ hW₂ hW₁₂ g hg henergy m hgood
  let S := (E ∪ H)ᶜ
  have hSo : IsOpen S := (hE.union hH).isOpen_compl
  have hBS : B ⊆ S := by
    intro s hs hmem
    rcases hmem with hsE | hsH
    · exact Set.disjoint_left.mp hUB (hEU hsE) hs
    · exact Set.disjoint_left.mp hUB (hHU hsH) hs
  have hFE : frontier E ⊆ d.quotientDomain := by
    exact frontier_subset_closure.trans (by simpa only [hE.closure_eq] using hEU)
  have hFH : frontier H ⊆ d.quotientDomain := by
    exact frontier_subset_closure.trans (by simpa only [hH.closure_eq] using hHU)
  obtain ⟨u, hub, huE, huH, hupath, huband⟩ := exists_separating_chain_potential
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N E H hFE hFH g₁ hg₁ henergy m hm w hw (fun z hz => (hpos z hz).trans (hgg₁ z))
    hpoint hlower hBU S hSo hBS hm₂
  exact ⟨O, g₁, u, hOo, hOU, hEO, hOW, hg₁, hgg₁, hoff, henergy, hub,
    fun x hx => huE x ⟨hx, hEU hx⟩, fun x hx => huH x ⟨hx, hHU hx⟩, hupath, huband⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstEntryRange ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_first_entry_prefix_with_range
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    {W : Set X} (hW : IsOpen W) (hstart : Γ.1.val ⊥ ∉ closure W)
    (hend : Γ.1.val ⊤ ∈ closure W)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
      ρ.1.val ⊥ = Γ.1.val ⊥ ∧ ρ.1.val ⊤ ∈ frontier W ∧
      range ρ.1.val ⊆ Wᶜ ∧ range ρ.1.val ⊆ range Γ.1.val ∧
      physicalTollCost d g m ρ.1 ≤ physicalTollCost d g m Γ.1 := by
  let V := (closure W)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hstop : Γ.1.val ⊤ ∉ V := fun h => h hend
  have hpos := firstExit_pos Γ.1.val hV hstart hstop
  let ρ := restrictTaggedPhysicalPath d hU Γ hpos
  have hlast : ρ.1.val ⊤ = Γ.1.val (firstExitTime Γ.1.val V) :=
    restrictTaggedPhysicalPath_one d hU Γ hpos
  refine ⟨ρ, restrictTaggedPhysicalPath_allowed d hU ν N Γ hΓ hpoint hpos,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact restrictTaggedPhysicalPath_zero d hU Γ hpos
  · rw [hlast]
    have h := firstExit_frontier Γ.1.val hV hstart hstop
    rw [frontier_compl] at h
    exact frontier_closure_subset h
  · rw [restrictTaggedPhysicalPath_range d hU Γ hpos]
    rintro x ⟨t, ht, rfl⟩
    apply closure_minimal (compl_subset_compl.mpr subset_closure) hW.isClosed_compl
    exact firstExit_initial_segment Γ.1.val hV hstart hstop ht.2
  · rw [restrictTaggedPhysicalPath_range d hU Γ hpos]
    exact image_subset_range _ _
  · exact physicalTollCost_affine_le d hU Γ.1 hpos g hg m
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProjectedLevelTollZero ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_small_projected_regular_level_arcs_of_level_toll_zero
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    {f : ℂ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {t : ℝ}
    (hreg : IsPlanarRegularValue f t)
    (hgood : ∀z, f z = t → (z : Sphere) ∈ d.physicalDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hfinite : (∫⁻z in {z | f z = t}, g (z : Sphere) ∂(μH[1] : Measure ℂ)) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀z : ℂ, f z = t → m (π (z : Sphere)) = 0)
    {z : ℂ} (hz : f z = t) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : Set Sphere, IsOpen W ∧ π (z : Sphere) ∈ W ∧
      ∀a ∈ W ∩ (π '' (((↑) : ℂ → Sphere) '' {z | f z = t})),
      ∀b ∈ W ∩ (π '' (((↑) : ℂ → Sphere) '' {z | f z = t})),
        ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧
          range ρ.1.val ⊆ π '' (((↑) : ℂ → Sphere) '' {z | f z = t}) ∧
          physicalTollCost d g m ρ.1 < ε := by
  obtain ⟨V, hV, hzV, hsmall⟩ := exists_small_sphere_regular_level_arcs
    hf hreg g hg hfinite hz hε
  let W : Set Sphere := Subtype.val '' (d.domainEquiv '' (Subtype.val ⁻¹' V))
  have hW : IsOpen W := hU.isOpenMap_subtype_val _
    (d.domainEquiv.isOpenMap _ (hV.preimage continuous_subtype_val))
  have hzW : π (z : Sphere) ∈ W := by
    refine ⟨d.domainEquiv ⟨(z : Sphere), hgood z hz⟩, ?_, he _⟩
    exact ⟨⟨(z : Sphere), hgood z hz⟩, hzV, rfl⟩
  refine ⟨W, hW, hzW, ?_⟩
  intro a ha b hb
  obtain ⟨_, ⟨za, hza, rfl⟩, rfl⟩ := ha.2
  obtain ⟨_, ⟨zb, hzb, rfl⟩, rfl⟩ := hb.2
  have hpre : ∀w : ℂ, f w = t → π (w : Sphere) ∈ W → (w : Sphere) ∈ V := by
    intro w hw hWw
    obtain ⟨u, ⟨v, hv, rfl⟩, hval⟩ := hWw
    have heq : d.domainEquiv v = d.domainEquiv ⟨(w : Sphere), hgood w hw⟩ :=
      Subtype.ext (hval.trans (he ⟨(w : Sphere), hgood w hw⟩).symm)
    have hvw := congrArg Subtype.val (d.domainEquiv.injective heq)
    change (v : Sphere) = (w : Sphere) at hvw
    change (w : Sphere) ∈ V
    rw [← hvw]
    exact hv
  obtain ⟨α, hα0, hα1, hαrange, hαcost⟩ := hsmall (za : Sphere)
    ⟨hpre za hza ha.1, ⟨za, hza, rfl⟩⟩ (zb : Sphere)
    ⟨hpre zb hzb hb.1, ⟨zb, hzb, rfl⟩⟩
  have hα : ∀s, α.val s ∈ d.physicalDomain := by
    intro s
    obtain ⟨w, hw, heq⟩ := hαrange (mem_range_self s)
    exact heq ▸ hgood w hw
  let ρ := finiteProjectedPhysicalPath d.domainEquiv d.basePoint α hα
  have hρval (s : PathTime) : ρ.val s = π (α.val s) := he ⟨α.val s, hα s⟩
  have hzero : boundaryToll ρ.val m = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    rw [hρval]
    obtain ⟨w, hw, heq⟩ := hαrange (mem_range_self s)
    rw [← heq]
    exact hm w hw
  refine ⟨(ρ, fun _ => inactiveTag), projected_physical_path_allowed d hdisj ν N α hα,
    ?_, ?_, ?_, ?_⟩
  · exact (hρval ⊥).trans (congrArg π hα0)
  · exact (hρval ⊤).trans (congrArg π hα1)
  · rintro q ⟨s, rfl⟩
    exact ⟨α.val s, hαrange (mem_range_self s), (hρval s).symm⟩
  · change (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
      boundaryToll ρ.val m < ε
    rw [hzero, add_zero]
    change (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint
      (finiteProjectedPhysicalPath d.domainEquiv d.basePoint α hα)) < ε
    rwa [dyadicPhysicalOccupation_project]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCollarLevelTolls ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_small_weighted_collar_arcs_of_level_toll_zero
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞)
    {B : Set Sphere} {p : Sphere}
    (D : WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (hm : ∀z : ℂ, D.function z = D.level → m (π (z : Sphere)) = 0)
    (hD : IsOpen D.region) {T : Set Sphere}
    (hlevel : {z | D.function z = D.level} ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' T)
    {x : Sphere} (hx : x ∈ frontier D.region) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : Set Sphere, W ∈ 𝓝 x ∧
      ∀a ∈ W ∩ frontier D.region, ∀b ∈ W ∩ frontier D.region,
        ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
          ρ.1.val ⊥ = a ∧ ρ.1.val ⊤ = b ∧ range ρ.1.val ⊆ T ∧
          physicalTollCost d g m ρ.1 ≤ ε := by
  have hfront := D.frontier_region_subset hπ hD
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hfront hx
  obtain ⟨W, hW, hzW, hsmall⟩ := exists_small_projected_regular_level_arcs_of_level_toll_zero
    d hU hdisj π he ν N D.smooth D.regular
    (fun z hz => (D.level_good z hz).1) g hg D.cost_finite m hm hz hε
  refine ⟨W, hW.mem_nhds hzW, ?_⟩
  intro a ha b hb
  obtain ⟨ρ, hρ, hρ0, hρ1, hρrange, hρcost⟩ :=
    hsmall a ⟨ha.1, hfront ha.2⟩ b ⟨hb.1, hfront hb.2⟩
  refine ⟨ρ, hρ, hρ0, hρ1, hρrange.trans ?_, hρcost.le⟩
  rintro y ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact hlevel hw
namespace WeightedCollar
theorem frontier_toll_zero
    (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    {B : Set Sphere} {p : Sphere} {g : ℂ → ℝ≥0∞}
    (D : WeightedCollar d.physicalDomain π B p g) (hD : IsOpen D.region)
    (m : Sphere → ℝ≥0∞)
    (hm : ∀z : ℂ, D.function z = D.level → m (π (z : Sphere)) = 0) :
    ∀x ∈ frontier D.region, m x = 0 := by
  intro x hx
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := D.frontier_region_subset hπ hD hx
  exact hm z hz
end WeightedCollar
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedOneEndedLevelTolls ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_weighted_oneEnded_splicing_of_level_toll_zero
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hzero : ∀n, m ((Γ n).1.val ⊥) = 0)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (hm : ∀j z, (D j).function z = (D j).level → m (π (z : Sphere)) = 0)
    (hnest : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hshrink : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hlevel : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hDF : Disjoint F (closure (D 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η := by
  have hD (j : ℕ) : IsOpen (D j).region := (D j).isOpen_region hπ hclosed hsurj hr
  have hDn (j : ℕ) : (D j).region ∈ 𝓝 p :=
    (hD j).mem_nhds ((D j).point_mem_region hsurj hp)
  obtain ⟨s, hs, hsends⟩ := exists_subsequence_in_nested_endpoint_neighborhoods
    (fun n => (Γ n).1.val ⊤) (fun n => (Γ n).1.val ⊤) hend hend
    (fun j => (D j).region) (fun j => (D j).region) hDn hDn
  apply exists_actual_oneEnded_collar_splicing d hU hG ν N (fun n => Γ (s n))
    (fun n => hΓ (s n)) F (fun n => hstart (s n)) p (fun j => (D j).region)
    hD hnest hshrink
    (fun n hx => Set.disjoint_left.mp hDF (hstart (s n)) hx)
    (fun n => (hsends n).1) g hg m
    (fun j => (D j).frontier_toll_zero d π hπ (hD j) m (hm j))
    (fun n => hzero (s n)) A hA (hcost.comp hs.tendsto_atTop)
  · intro j z hz ε hε
    exact exists_small_weighted_collar_arcs_of_level_toll_zero d hU hdisj π hπ he ν N g hg m
      (D (j+1)) (hm (j+1)) (hD (j+1)) (T := closure (D j).region)
      (fun z hz => (show π (z : Sphere) ∈ closure (D j).region from subset_closure (hlevel j hz))) hz hε
  · intro z hz ε hε
    exact exists_small_weighted_collar_arcs_of_level_toll_zero d hU hdisj π hπ he ν N g hg m
      (D 0) (hm 0) (hD 0) (T := univ) (fun _ _ => mem_univ _) hz hε
  · exact hw
  · exact hpos
  · exact hpoint
  · exact hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedTwoEndedLevelTolls ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_weighted_twoEnded_splicing_of_level_toll_zero
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (E : ℕ → WeightedCollar d.physicalDomain π B q (fun z => g (z : Sphere)))
    (hmD : ∀j z, (D j).function z = (D j).level → m (π (z : Sphere)) = 0)
    (hmE : ∀j z, (E j).function z = (E j).level → m (π (z : Sphere)) = 0)
    (hnestD : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hnestE : ∀j, closure (E (j+1)).region ⊆ (E j).region)
    (hshrinkD : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hshrinkE : ∀O ∈ 𝓝 q, ∃k : ℕ, ∀j ≥ k, closure (E j).region ⊆ O)
    (hlevelD : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hlevelE : ∀j, {z | (E (j+1)).function z = (E (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (E j).region)
    (hDE : Disjoint (closure (D 0).region) (closure (E 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η := by
  have hD (j : ℕ) : IsOpen (D j).region := (D j).isOpen_region hπ hclosed hsurj hr
  have hE (j : ℕ) : IsOpen (E j).region := (E j).isOpen_region hπ hclosed hsurj hr
  obtain ⟨s, hs, hsends⟩ := exists_subsequence_in_nested_endpoint_neighborhoods
    (fun n => (Γ n).1.val ⊥) (fun n => (Γ n).1.val ⊤) hstart hend
    (fun j => (D j).region) (fun j => (E j).region)
    (fun j => (hD j).mem_nhds ((D j).point_mem_region hsurj hp))
    (fun j => (hE j).mem_nhds ((E j).point_mem_region hsurj hq))
  apply exists_actual_twoEnded_collar_splicing d hU hG ν N (fun n => Γ (s n))
    (fun n => hΓ (s n)) p q (fun j => (D j).region) (fun j => (E j).region)
    hD hE hnestD hnestE hshrinkD hshrinkE (fun n => (hsends n).1) (fun n => (hsends n).2)
    hDE g hg m
    (fun j => (D j).frontier_toll_zero d π hπ (hD j) m (hmD j))
    (fun j => (E j).frontier_toll_zero d π hπ (hE j) m (hmE j))
    A hA (hcost.comp hs.tendsto_atTop)
  · intro j z hz ε hε
    exact exists_small_weighted_collar_arcs_of_level_toll_zero d hU hdisj π hπ he ν N g hg m
      (D (j+1)) (hmD (j+1)) (hD (j+1)) (T := closure (D j).region)
      (fun z hz => (show π (z : Sphere) ∈ closure (D j).region from subset_closure (hlevelD j hz))) hz hε
  · intro j z hz ε hε
    exact exists_small_weighted_collar_arcs_of_level_toll_zero d hU hdisj π hπ he ν N g hg m
      (E (j+1)) (hmE (j+1)) (hE (j+1)) (T := closure (E j).region)
      (fun z hz => (show π (z : Sphere) ∈ closure (E j).region from subset_closure (hlevelE j hz))) hz hε
  · intro z hz ε hε
    exact exists_small_weighted_collar_arcs_of_level_toll_zero d hU hdisj π hπ he ν N g hg m
      (D 0) (hmD 0) (hD 0) (T := univ) (fun _ _ => mem_univ _) hz hε
  · intro z hz ε hε
    exact exists_small_weighted_collar_arcs_of_level_toll_zero d hU hdisj π hπ he ν N g hg m
      (E 0) (hmE 0) (hE 0) (T := univ) (fun _ _ => mem_univ _) hz hε
  · exact hw
  · exact hpos
  · exact hpoint
  · exact hη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCollarAvoidance ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
private theorem collar_level_exclusion_zero
    (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) {B : Set Sphere} {p : Sphere} {g : ℂ → ℝ≥0∞}
    (D : WeightedCollar d.physicalDomain π B p g)
    (havoid : ∀z, D.function z = D.level → π (z : Sphere) ∉ S) :
    ∀z, D.function z = D.level → exclusionToll S m (π (z : Sphere)) = 0 := by
  intro z hz
  rw [exclusionToll_eq S m (havoid z hz)]
  apply hm
  rw [← he ⟨(z : Sphere), (D.level_good z hz).1⟩]
  exact (d.domainEquiv _).property
theorem exists_weighted_oneEnded_splicing_avoiding_set
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) (havoid : ∀n t, (Γ n).1.val t ∉ S)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (hlevelAvoid : ∀j z, (D j).function z = (D j).level → π (z : Sphere) ∉ S)
    (hnest : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hshrink : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hlevel : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hDF : Disjoint F (closure (D 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η ∧
      ∀t < (⊤ : PathTime), ρ.val t ∉ S := by
  have hcostS : Tendsto (fun n => physicalTollCost d g (exclusionToll S m) (Γ n).1)
      atTop (𝓝 A) := by
    convert hcost using 1
    funext n
    exact physicalTollCost_exclusion d g m S (Γ n).1 (havoid n)
  have hzeroS (n : ℕ) : exclusionToll S m ((Γ n).1.val ⊥) = 0 := by
    rw [exclusionToll_eq S m (havoid n ⊥)]
    exact hm _ (hF (hstart n))
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC⟩ := exists_weighted_oneEnded_splicing_of_level_toll_zero
    d hU hG hdisj π hπ hclosed hsurj hr he ν N Γ hΓ F hstart p hp hend
    g hg (exclusionToll S m) hzeroS D
    (fun j => collar_level_exclusion_zero d π he m hm S (D j) (hlevelAvoid j))
    hnest hshrink hlevel hDF A hA hcostS w hw hpos hpoint hη
  have hfinite : preterminalToll ρ.val (exclusionToll S m) < ∞ :=
    (show preterminalToll ρ.val (exclusionToll S m) ≤
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
      preterminalToll ρ.val (exclusionToll S m) from le_add_self).trans_lt
      (hC.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.ofReal_lt_top⟩))
  refine ⟨ρ, θ, hρ, hρ0, hρ1,
    (add_le_add le_rfl (preterminalToll_mono ρ.val (le_exclusionToll S m))).trans hC, ?_⟩
  rw [preterminalToll_eq_timeToll] at hfinite
  exact avoids_of_finite_exclusionToll ρ.val _ S m hfinite
theorem exists_weighted_twoEnded_splicing_avoiding_set
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) (havoid : ∀n t, (Γ n).1.val t ∉ S)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (E : ℕ → WeightedCollar d.physicalDomain π B q (fun z => g (z : Sphere)))
    (havoidD : ∀j z, (D j).function z = (D j).level → π (z : Sphere) ∉ S)
    (havoidE : ∀j z, (E j).function z = (E j).level → π (z : Sphere) ∉ S)
    (hnestD : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hnestE : ∀j, closure (E (j+1)).region ⊆ (E j).region)
    (hshrinkD : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hshrinkE : ∀O ∈ 𝓝 q, ∃k : ℕ, ∀j ≥ k, closure (E j).region ⊆ O)
    (hlevelD : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hlevelE : ∀j, {z | (E (j+1)).function z = (E (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (E j).region)
    (hDE : Disjoint (closure (D 0).region) (closure (E 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η ∧
      ∀t ∈ Ioo (⊥ : PathTime) ⊤, ρ.val t ∉ S := by
  have hcostS : Tendsto (fun n => physicalTollCost d g (exclusionToll S m) (Γ n).1)
      atTop (𝓝 A) := by
    convert hcost using 1
    funext n
    exact physicalTollCost_exclusion d g m S (Γ n).1 (havoid n)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC⟩ := exists_weighted_twoEnded_splicing_of_level_toll_zero
    d hU hG hdisj π hπ hclosed hsurj hr he ν N Γ hΓ p q hp hq hstart hend
    g hg (exclusionToll S m) D E
    (fun j => collar_level_exclusion_zero d π he m hm S (D j) (havoidD j))
    (fun j => collar_level_exclusion_zero d π he m hm S (E j) (havoidE j))
    hnestD hnestE hshrinkD hshrinkE hlevelD hlevelE hDE A hA hcostS w hw hpos hpoint hη
  have hfinite : interiorPhysicalTollCost d g (exclusionToll S m) ρ < ∞ :=
    hC.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.ofReal_lt_top⟩)
  refine ⟨ρ, θ, hρ, hρ0, hρ1,
    (interiorPhysicalTollCost_mono_weight d g (le_exclusionToll S m) ρ).trans hC, ?_⟩
  apply avoids_of_finite_exclusionToll ρ.val _ S m
  exact (show timeToll ρ.val (Ioo (⊥ : PathTime) ⊤) (exclusionToll S m) ≤
    interiorPhysicalTollCost d g (exclusionToll S m) ρ from le_add_self).trans_lt hfinite
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GatedCollarSplicing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_weighted_oneEnded_splicing_preserving_gates
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain) (hstart : ∀n, (Γ n).1.val ⊥ ∈ F)
    (p : Sphere) (hp : p ≠ π OnePoint.infty)
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 p))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) (havoid : ∀n t, (Γ n).1.val t ∉ S)
    (C K : ℕ → Set Sphere) (hgate : ∀n, GateRules C K (Γ n).1.val)
    (hpgate : ∀i, p ∉ C i)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (hlevelAvoid : ∀j z, (D j).function z = (D j).level → π (z : Sphere) ∉ S)
    (hlevelGate : ∀j z, (D j).function z = (D j).level → ∀i, π (z : Sphere) ∉ C i)
    (hnest : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hshrink : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hlevel : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hDF : Disjoint F (closure (D 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m ≤ A + ENNReal.ofReal η ∧
      GateRules C K ρ.val ∧ ∀t < (⊤ : PathTime), ρ.val t ∉ S := by
  let T := S ∪ gateForbiddenSet C K
  have hΓT (n : ℕ) (t : PathTime) : (Γ n).1.val t ∉ T := by
    rintro (hs | hg)
    · exact havoid n t hs
    · exact (gateRules_iff_avoids C K (Γ n).1.val).mp (hgate n) t hg
  have hlevelT (j : ℕ) (z : ℂ) (hz : (D j).function z = (D j).level) :
      π (z : Sphere) ∉ T := by
    rintro (hs | hg)
    · exact hlevelAvoid j z hz hs
    · exact avoids_gateForbiddenSet_of_avoids_contours C K (hlevelGate j z hz) hg
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC, hρT⟩ := exists_weighted_oneEnded_splicing_avoiding_set
    d hU hG hdisj π hπ hclosed hsurj hr he ν N Γ hΓ F hF hstart p hp hend
    g hg m hm T hΓT D hlevelT hnest hshrink hlevel hDF A hA hcost w hw hpos hpoint hη
  refine ⟨ρ, θ, hρ, hρ0, hρ1, hC, ?_, ?_⟩
  · apply (gateRules_iff_avoids C K ρ.val).mpr
    intro t ht
    by_cases htop : t = ⊤
    · rw [htop, hρ1] at ht
      exact avoids_gateForbiddenSet_of_avoids_contours C K hpgate ht
    · exact hρT t (lt_top_iff_ne_top.mpr htop) (Or.inr ht)
  · intro t ht hs
    exact hρT t ht (Or.inl hs)
theorem exists_weighted_twoEnded_splicing_preserving_gates
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : ℕ → TaggedPhysicalPath d) (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (p q : Sphere) (hp : p ≠ π OnePoint.infty) (hq : q ≠ π OnePoint.infty)
    (hstart : Tendsto (fun n => (Γ n).1.val ⊥) atTop (𝓝 p))
    (hend : Tendsto (fun n => (Γ n).1.val ⊤) atTop (𝓝 q))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (S : Set Sphere) (havoid : ∀n t, (Γ n).1.val t ∉ S)
    (C K : ℕ → Set Sphere) (hgate : ∀n, GateRules C K (Γ n).1.val)
    (hpgate : ∀i, p ∉ C i) (hqgate : ∀i, q ∉ C i)
    {B : Set Sphere}
    (D : ℕ → WeightedCollar d.physicalDomain π B p (fun z => g (z : Sphere)))
    (E : ℕ → WeightedCollar d.physicalDomain π B q (fun z => g (z : Sphere)))
    (havoidD : ∀j z, (D j).function z = (D j).level → π (z : Sphere) ∉ S)
    (havoidE : ∀j z, (E j).function z = (E j).level → π (z : Sphere) ∉ S)
    (hgateD : ∀j z, (D j).function z = (D j).level → ∀i, π (z : Sphere) ∉ C i)
    (hgateE : ∀j z, (E j).function z = (E j).level → ∀i, π (z : Sphere) ∉ C i)
    (hnestD : ∀j, closure (D (j+1)).region ⊆ (D j).region)
    (hnestE : ∀j, closure (E (j+1)).region ⊆ (E j).region)
    (hshrinkD : ∀O ∈ 𝓝 p, ∃k : ℕ, ∀j ≥ k, closure (D j).region ⊆ O)
    (hshrinkE : ∀O ∈ 𝓝 q, ∃k : ℕ, ∀j ≥ k, closure (E j).region ⊆ O)
    (hlevelD : ∀j, {z | (D (j+1)).function z = (D (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D j).region)
    (hlevelE : ∀j, {z | (E (j+1)).function z = (E (j+1)).level} ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (E j).region)
    (hDE : Disjoint (closure (D 0).region) (closure (E 0).region))
    (A : ℝ≥0∞) (hA : A < ∞)
    (hcost : Tendsto (fun n => physicalTollCost d g m (Γ n).1) atTop (𝓝 A))
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = p ∧ ρ.val ⊤ = q ∧
      interiorPhysicalTollCost d g m ρ ≤ A + ENNReal.ofReal η ∧
      GateRules C K ρ.val ∧ ∀t ∈ Ioo (⊥ : PathTime) ⊤, ρ.val t ∉ S := by
  let T := S ∪ gateForbiddenSet C K
  have hΓT (n : ℕ) (t : PathTime) : (Γ n).1.val t ∉ T := by
    rintro (hs | hg)
    · exact havoid n t hs
    · exact (gateRules_iff_avoids C K (Γ n).1.val).mp (hgate n) t hg
  have hDT (j : ℕ) (z : ℂ) (hz : (D j).function z = (D j).level) :
      π (z : Sphere) ∉ T := by
    rintro (hs | hg)
    · exact havoidD j z hz hs
    · exact avoids_gateForbiddenSet_of_avoids_contours C K (hgateD j z hz) hg
  have hET (j : ℕ) (z : ℂ) (hz : (E j).function z = (E j).level) :
      π (z : Sphere) ∉ T := by
    rintro (hs | hg)
    · exact havoidE j z hz hs
    · exact avoids_gateForbiddenSet_of_avoids_contours C K (hgateE j z hz) hg
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC, hρT⟩ := exists_weighted_twoEnded_splicing_avoiding_set
    d hU hG hdisj π hπ hclosed hsurj hr he ν N Γ hΓ p q hp hq hstart hend
    g hg m hm T hΓT D E hDT hET hnestD hnestE hshrinkD hshrinkE hlevelD hlevelE hDE
    A hA hcost w hw hpos hpoint hη
  refine ⟨ρ, θ, hρ, hρ0, hρ1, hC, ?_, ?_⟩
  · apply (gateRules_iff_avoids C K ρ.val).mpr
    intro t ht
    by_cases hbot : t = ⊥
    · rw [hbot, hρ0] at ht
      exact avoids_gateForbiddenSet_of_avoids_contours C K hpgate ht
    by_cases htop : t = ⊤
    · rw [htop, hρ1] at ht
      exact avoids_gateForbiddenSet_of_avoids_contours C K hqgate ht
    exact hρT t ⟨bot_lt_iff_ne_bot.mpr hbot, lt_top_iff_ne_top.mpr htop⟩ (Or.inr ht)
  · intro t ht hs
    exact hρT t ht (Or.inl hs)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCollarTopology ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem isConnected_sphere_jordan_exterior (H : ℂ ≃ₜ ℂ) :
    IsConnected ((((↑) : ℂ → Sphere) '' jordanInterior H)ᶜ) := by
  have hi : (H.onePointCongr : Sphere → Sphere) ''
      (((↑) : ℂ → Sphere) '' Metric.ball (0 : ℂ) 1) =
      ((↑) : ℂ → Sphere) '' jordanInterior H := by
    rw [image_image, jordanInterior, image_image]
    rfl
  rw [← hi, ← H.onePointCongr.image_compl]
  exact (isConnected_sphere_exterior_ball 0 zero_lt_one).image _ H.onePointCongr.continuous.continuousOn
namespace WeightedCollar
variable {G : Set Sphere} {π : Sphere → Sphere} {B : Set Sphere}
  {p : Sphere} {g : ℂ → ℝ≥0∞} (D : WeightedCollar G π B p g)
theorem isConnected_compl_region (hπ : Continuous π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsConnected D.regionᶜ := by
  let S : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior D.disk
  have hsat : π ⁻¹' (π '' S) = S := preimage_image_jordanInterior_of_component_collapse
    G π hsurj hr D.disk (fun z hz => (D.level_good z (D.frontier_level hz)).1)
  have heq : π '' Sᶜ = D.regionᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩ hx
      exact hz (hsat ▸ hx)
    · intro hx
      obtain ⟨z, rfl⟩ := hsurj x
      exact ⟨z, fun hz => hx ⟨z, hz, rfl⟩, rfl⟩
  rw [← heq]
  exact (isConnected_sphere_jordan_exterior D.disk).image π hπ.continuousOn
theorem infty_notMem_closure_region (hπ : Continuous π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    π OnePoint.infty ∉ closure D.region := by
  intro hinfty
  obtain ⟨_, ⟨z, hz, rfl⟩, heq⟩ := D.closure_region_subset_image hπ hinfty
  have hsat := preimage_image_jordanInterior_of_component_collapse
    G π hsurj hr D.disk (fun z hz => (D.level_good z (D.frontier_level hz)).1)
  have hznot : z ∉ jordanInterior D.disk := by
    intro hzin
    have hi : π OnePoint.infty ∈ D.region := heq ▸ ⟨(z : Sphere), ⟨z, hzin, rfl⟩, rfl⟩
    have hi' : OnePoint.infty ∈ π ⁻¹' (π '' (((↑) : ℂ → Sphere) '' jordanInterior D.disk)) := hi
    rw [hsat] at hi'
    exact OnePoint.infty_notMem_image_coe hi'
  have hzfront : z ∈ frontier (jordanInterior D.disk) := by
    rw [(jordanInterior_isOpen D.disk).frontier_eq]
    exact ⟨hz, hznot⟩
  rcases (hr (z : Sphere) OnePoint.infty).mp heq with h | ⟨h, _⟩
  · exact OnePoint.coe_ne_infty z h
  · exact h (D.level_good z (D.frontier_level hzfront)).1
end WeightedCollar
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedAnnularCollars ===
section
open Set Function MeasureTheory
open scoped Topology Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
private theorem isClosed_diff_of_frontier_disjoint {X : Type*} [TopologicalSpace X]
    {A F : Set X} (hA : IsClosed A) (hF : IsClosed F) (hFA : Disjoint F (frontier A)) :
    IsClosed (F \ A) := by
  have heq : F \ A = F \ interior A := by
    ext x
    constructor
    · intro h
      exact ⟨h.1, fun hx => h.2 (interior_subset hx)⟩
    · rintro ⟨hxF, hxI⟩
      refine ⟨hxF, ?_⟩
      intro hxA
      exact Set.disjoint_left.mp hFA hxF ⟨hA.closure_eq.symm ▸ hxA, hxI⟩
  rw [heq]
  exact hF.inter isOpen_interior.isClosed_compl
theorem exists_weighted_collar_around_compact
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    {A F V : Set ℂ} (hA : IsCompact A) (hconn : IsConnected A)
    (hF : IsClosed F) (hFA : Disjoint F (frontier A))
    (hV : IsOpen V) (hAV : A ⊆ V)
    (hVc : IsPreconnected Vᶜ) (hVun : ¬ Bornology.IsBounded Vᶜ)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ) (f : ℂ → ℝ) (t : ℝ),
      A ⊆ jordanInterior H ∧ closure (jordanInterior H) ⊆ V ∧
      ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) (↑(⊤ : ℕ∞)) γ ∧ Topology.IsEmbedding γ ∧
      frontier (jordanInterior H) = range γ ∧
      frontier (jordanInterior H) ⊆ {z | f z = t} ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ IsPlanarRegularValue f t ∧
      {z | f z = t} ⊆ V \ (A ∪ F) ∧
      (∫⁻z in {z | f z = t}, g z ∂(μH[1] : Measure ℂ)) < ∞ := by
  have hdiff : IsClosed ((A ∪ F) \ A) := by
    simpa only [union_sdiff_distrib, sdiff_self, empty_union] using
      isClosed_diff_of_frontier_disjoint hA.isClosed hF hFA
  obtain ⟨f, t, γ, H, s, hf, hreg, hlevel, havoid, hcost, _, hcover, hpair,
    hinside, hcurves⟩ := exists_finite_weighted_jordan_cover hcoarea hsard hsch
      hA subset_union_left hdiff hV hAV hVc hVun g hg hg2
  have hpair' : Pairwise (Disjoint on fun i : s => jordanInterior (H i)) := by
    intro i j hij
    exact (hpair i.property j.property (fun h => hij (Subtype.ext h))).mono
      subset_closure subset_closure
  have hcover' : A ⊆ ⋃i : s, jordanInterior (H i) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcover hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨i, hi⟩ := exists_member_containing_connected_set hconn
    (fun i : s => jordanInterior (H i)) (fun i => jordanInterior_isOpen (H i)) hpair' hcover'
  obtain ⟨hγ, hemb, hfront, _, hfrontlevel⟩ := hcurves i i.property
  refine ⟨H i, γ i, f, t, hi, hinside i i.property, hγ, hemb, hfront,
    hfrontlevel, hf, hreg, ?_, hcost⟩
  intro z hz
  exact ⟨hlevel hz, fun h => Set.disjoint_left.mp havoid hz h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedIntermediateCollar ===
section
open Set Function MeasureTheory
open scoped Topology Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_weighted_intermediate_collar
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hbad : ∀x ∈ Gᶜ, π x ∈ B)
    {p : Sphere} {g₀ : ℂ → ℝ≥0∞} (D : WeightedCollar G π B p g₀)
    {V : Set Sphere} (hV : IsOpen V) (hVc : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hinside : closure (jordanInterior D.disk) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ E : WeightedCollar G π B p g,
      closure D.region ⊆ E.region ∧ closure E.region ⊆ V ∧
      {z | E.function z = E.level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (V \ closure D.region) := by
  let A := closure (jordanInterior D.disk)
  let F := (fun z : ℂ => π (z : Sphere)) ⁻¹' B
  let U := (fun z : ℂ => π (z : Sphere)) ⁻¹' V
  have hq : Continuous (fun z : ℂ => π (z : Sphere)) := hπ.comp OnePoint.continuous_coe
  have hA : IsCompact A := isCompact_closure_jordanInterior D.disk
  have hFA : Disjoint F (frontier A) := by
    apply Set.disjoint_left.mpr
    intro z hzF hzA
    exact (D.level_good z (D.frontier_level (frontier_closure_subset hzA))).2 hzF
  obtain ⟨hUconn, hUun⟩ := physical_exterior_connected_unbounded_of_component_collapse
    G π hπ hclosed hsurj hr hV hVc hinfty
  obtain ⟨H, γ, f, t, hAH, hHV, hγ, hemb, hfront, hfrontlevel,
    hf, hreg, hlevel, hcost⟩ := exists_weighted_collar_around_compact
      hcoarea hsard hsch hA (isConnected_jordanInterior D.disk).closure
      (hB.preimage hq) hFA (hV.preimage hq) hinside hUconn hUun g hg hg2
  have hgood (z : ℂ) (hz : f z = t) : (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B := by
    have hnot : π (z : Sphere) ∉ B := fun h => (hlevel hz).2 (Or.inr h)
    refine ⟨?_, hnot⟩
    by_contra h
    exact hnot (hbad _ h)
  let E : WeightedCollar G π B p g :=
    ⟨H, γ, f, t, D.fiber_inside.trans (subset_closure.trans hAH),
      hγ, hemb, hfront, hfrontlevel, hf, hreg, hgood, hcost⟩
  refine ⟨E, ?_, E.closure_region_subset hπ hHV, ?_⟩
  · intro x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := D.closure_region_subset_image hπ hx
    exact ⟨(z : Sphere), ⟨z, hAH hz, rfl⟩, rfl⟩
  · intro z hz
    refine ⟨(hlevel hz).1, ?_⟩
    intro hx
    obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := D.closure_region_subset_image hπ hx
    have hzu : (z : Sphere) = (u : Sphere) := by
      rcases (hr (z : Sphere) (u : Sphere)).mp heq.symm with h | ⟨h, _⟩
      · exact h
      · exact (h ((hgood z hz).1)).elim
    have hzu' : z = u := OnePoint.coe_injective hzu
    exact (hlevel hz).2 (Or.inl (hzu'.symm ▸ hu))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.InterposedWeightedCollars ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_interposed_weighted_collars
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hbad : ∀x ∈ Gᶜ, π x ∈ B)
    {p : Sphere} {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar G π B p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ E : ℕ → WeightedCollar G π B p g,
      closure (E 0).region ⊆ (D 0).region ∧
      (∀n, closure (E (n+1)).region ⊆ (E n).region) ∧
      (∀n, {z | (E (n+1)).function z = (E (n+1)).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (E n).region) ∧
      (∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (E n).region ⊆ V) ∧
      (∀n z, (E n).function z = (E n).level → ∀j, π (z : Sphere) ∉ frontier (D j).region) ∧
      (∀n, {z | (E n).function z = (E n).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (D 0).region) := by
  have ha : Antitone (fun n => (D n).region) :=
    antitone_nat_of_succ_le (fun n => subset_closure.trans (hnest n))
  have hq : Continuous (fun z : ℂ => π (z : Sphere)) := hπ.comp OnePoint.continuous_coe
  have hphysical (n : ℕ) : closure (jordanInterior (D (2*n+1)).disk) ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' (D (2*n)).region := by
    intro z hz
    have hm := (image_closure_subset_closure_image hq) ⟨z, hz, rfl⟩
    have heq : (fun z : ℂ => π (z : Sphere)) '' jordanInterior (D (2*n+1)).disk =
        (D (2*n+1)).region := by
      simp only [WeightedCollar.region, image_image]
    rw [heq] at hm
    exact hnest (2*n) hm
  have hex (n : ℕ) := exists_weighted_intermediate_collar hcoarea hsard hsch
    G π hπ hclosed hsurj hr hB hbad (D (2*n+1))
    ((D (2*n)).isOpen_region hπ hclosed hsurj hr) ((D (2*n)).isConnected_compl_region hπ hsurj hr)
    ((D (2*n)).infty_notMem_closure_region hπ hsurj hr)
    (hphysical n) g hg hg2
  choose E hEin hEout hElev using hex
  have hstep (n : ℕ) : (D (2*(n+1))).region ⊆ (E n).region :=
    (ha (by omega : 2*n+1 ≤ 2*(n+1))).trans (subset_closure.trans (hEin n))
  refine ⟨E, hEout 0, fun n => (hEout (n+1)).trans (hstep n), ?_, ?_, ?_, ?_⟩
  · intro n z hz
    exact hstep n (hElev (n+1) hz).1
  · intro V hV
    obtain ⟨k, hk⟩ := hshrink V hV
    refine ⟨k, fun n hn => (hEout n).trans ?_⟩
    exact (subset_closure.trans (hk (2*n) (by omega)))
  · intro n z hz j hj
    have hloc := hElev n hz
    by_cases hle : j ≤ 2*n
    · have hm := ha hle hloc.1
      have ho := (D j).isOpen_region hπ hclosed hsurj hr
      exact (ho.frontier_eq ▸ hj).2 hm
    · have hle' : 2*n+1 ≤ j := by omega
      exact hloc.2 (closure_mono (ha hle') (frontier_subset_closure hj))
  · intro n z hz
    exact ha (Nat.zero_le _) (hElev n hz).1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LocalInterposedCollars ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_interposed_weighted_collars_of_local_energy
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hbad : ∀x ∈ Gᶜ, π x ∈ B)
    {p : Sphere} {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar G π B p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' (D 0).region, g z ^ 2) < ∞) :
    ∃ E : ℕ → WeightedCollar G π B p g,
      closure (E 0).region ⊆ (D 0).region ∧
      (∀n, closure (E (n+1)).region ⊆ (E n).region) ∧
      (∀n, {z | (E (n+1)).function z = (E (n+1)).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (E n).region) ∧
      (∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (E n).region ⊆ V) ∧
      (∀n z, (E n).function z = (E n).level → ∀j, π (z : Sphere) ∉ frontier (D j).region) ∧
      (∀n, {z | (E n).function z = (E n).level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' (D 0).region) := by
  let P := (fun z : ℂ => π (z : Sphere)) ⁻¹' (D 0).region
  have hP : MeasurableSet P :=
    (((D 0).isOpen_region hπ hclosed hsurj hr).preimage
      (hπ.comp OnePoint.continuous_coe)).measurableSet
  let q := P.indicator g
  have hq : Measurable q := hg.indicator hP
  have hq2 : (∫⁻z, q z ^ 2) < ∞ := by
    have heq : (fun z => q z ^ 2) = P.indicator (fun z => g z ^ 2) := by
      funext z
      by_cases hz : z ∈ P <;> simp [q, hz]
    rw [heq, lintegral_indicator hP]
    exact hg2
  obtain ⟨E, hE0, hEn, hEl, hEs, hEa, hEp⟩ := exists_interposed_weighted_collars
    hcoarea hsard hsch G π hπ hclosed hsurj hr hB hbad D hnest hshrink q hq hq2
  have hcost (n : ℕ) : (∫⁻z in {z | (E n).function z = (E n).level}, g z ∂(μH[1] : Measure ℂ)) < ∞ := by
    have hm : MeasurableSet {z | (E n).function z = (E n).level} :=
      (isClosed_eq (E n).smooth.continuous continuous_const).measurableSet
    have heq : (∫⁻z in {z | (E n).function z = (E n).level}, g z ∂(μH[1] : Measure ℂ)) =
        ∫⁻z in {z | (E n).function z = (E n).level}, q z ∂(μH[1] : Measure ℂ) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      exact (indicator_of_mem (hEp n hz) g).symm
    rw [heq]
    exact (E n).cost_finite
  let H : ℕ → WeightedCollar G π B p g := fun n =>
    ⟨(E n).disk, (E n).curve, (E n).function, (E n).level, (E n).fiber_inside,
      (E n).curve_smooth, (E n).curve_embedding, (E n).frontier_eq, (E n).frontier_level,
      (E n).smooth, (E n).regular, (E n).level_good, hcost n⟩
  exact ⟨H, hE0, hEn, hEl, hEs, hEa, hEp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteGatedCollarSeparation ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_finite_gated_collar_cost_lower_bound
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (F : Set Sphere) (hF : F ⊆ d.quotientDomain)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π B p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hFD : Disjoint F (closure (D 0).region)) (K : ℕ → Set Sphere)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    (hunit : ∀(ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) → ρ.val ⊥ ∈ F → ρ.val ⊤ = p →
      (∀t < (⊤ : PathTime), ρ.val t ≠ p) →
      GateRules (fun j => frontier (D j).region) K ρ.val →
      1 ≤ (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m) :
    ∃k : ℕ, ∀Γ : TaggedPhysicalPath d,
      AllowedTaggedPath d ν N (Γ.1.val, Γ.2) → Γ.1.val ⊥ ∈ F →
      Γ.1.val ⊤ ∈ frontier (D k).region →
      (∀j ≤ k, GateRule (frontier (D j).region) (K j) Γ.1.val) →
      ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1 := by
  classical
  by_contra hn
  push Not at hn
  choose Γ hΓ hΓF hΓend hΓgate hΓcost using hn
  have hD (n : ℕ) := (D n).isOpen_region hπ hclosed hsurj hr
  have hpD (n : ℕ) := (D n).point_mem_region hsurj hp
  have ha : Antitone (fun n => (D n).region) :=
    antitone_nat_of_succ_le (fun n => subset_closure.trans (hnest n))
  have hFDn (n : ℕ) : Disjoint F (closure (D n).region) :=
    hFD.mono_right (closure_mono (ha (Nat.zero_le n)))
  have hprefix (n : ℕ) := exists_allowed_first_entry_prefix_with_range d hU ν N (Γ n) (hΓ n)
    (hD n) (fun h => Set.disjoint_left.mp (hFDn n) (hΓF n) h)
    (frontier_subset_closure (hΓend n)) g hg m hpoint
  choose Δ hΔ hΔstart hΔend hΔrange hΔsub hΔcost using hprefix
  have hΔgate (n : ℕ) : GateRules (fun j => frontier (D j).region) K (Δ n).1.val := by
    intro j t ht
    by_cases hj : j ≤ n
    · obtain ⟨s, hs⟩ := hΔsub n (mem_range_self t)
      exact hs ▸ hΓgate n j hj s (hs.symm ▸ ht)
    · have hm := hnest n (closure_mono (ha (by omega : n+1 ≤ j)) (frontier_subset_closure ht))
      exact ((hΔrange n (mem_range_self t)) hm).elim
  have hcost (n : ℕ) : physicalTollCost d g m (Δ n).1 < ENNReal.ofReal ((1 : ℝ)/2) :=
    (hΔcost n).trans_lt (hΓcost n)
  obtain ⟨A, hA, s, hs, hlim⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (show physicalTollCost d g m (Δ n).1 ∈ Icc 0 (ENNReal.ofReal ((1 : ℝ)/2)) from
      ⟨bot_le, (hcost n).le⟩))
  have hend : Tendsto (fun n => (Δ n).1.val ⊤) atTop (𝓝 p) := by
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨k, hk⟩ := hshrink V hV
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hk n hn (frontier_subset_closure (hΔend n))
  have havoid (n : ℕ) (t : PathTime) : (Δ n).1.val t ≠ p := by
    intro ht
    exact (hΔrange n (mem_range_self t)) (ht ▸ hpD n)
  have hgD := planar_energy_quotient_neighborhood_finite π hπ
    ((D 0).infty_notMem_closure_region hπ hsurj hr) g hg henergy
  obtain ⟨E, hE0, hEn, hEl, hEs, hEa, _⟩ := exists_interposed_weighted_collars_of_local_energy
    hcoarea hsard hsch d.physicalDomain π hπ hclosed hsurj hr hB hbad D
    hnest hshrink (fun z : ℂ => g (z : Sphere))
    (hg.comp OnePoint.continuous_coe.measurable) hgD
  have hlevelAvoid (j : ℕ) (z : ℂ) (hz : (E j).function z = (E j).level) :
      π (z : Sphere) ∉ ({p} : Set Sphere) := by
    intro heq
    have hx : π (z : Sphere) ∈ d.quotientDomain := by
      rw [← he ⟨(z : Sphere), ((E j).level_good z hz).1⟩]
      exact (d.domainEquiv _).property
    exact Set.disjoint_left.mp hdisj ((mem_singleton_iff.mp heq) ▸ hx) hpDust
  have hpgate (j : ℕ) : p ∉ frontier (D j).region := by
    rw [(hD j).frontier_eq]
    exact fun h => h.2 (hpD j)
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hC, hgate, hfirst'⟩ :=
    exists_weighted_oneEnded_splicing_preserving_gates d hU hG hdisj π hπ hclosed hsurj hr he
      ν N (fun n => Δ (s n)) (fun n => hΔ (s n)) F hF
      (fun n => (hΔstart (s n)) ▸ hΓF (s n)) p hp (hend.comp hs.tendsto_atTop)
      g hg m hm {p} (fun n t => havoid (s n) t)
      (fun j => frontier (D j).region) K (fun n => hΔgate (s n)) hpgate
      E hlevelAvoid hEa hEn hEs hEl
      (hFD.mono_right (hE0.trans subset_closure))
      A (hA.2.trans_lt ENNReal.ofReal_lt_top) hlim w hw hpos hpoint
      (η := (1 : ℝ)/4) (by norm_num)
  have hfirst (t : PathTime) (ht : t < ⊤) : ρ.val t ≠ p := hfirst' t ht
  have hcontr : (1 : ℝ≥0∞) < 1 := calc
    1 ≤ _ := hunit ρ θ hρ hρ0 hρ1 hfirst hgate
    _ ≤ A + ENNReal.ofReal ((1 : ℝ)/4) := hC
    _ ≤ ENNReal.ofReal ((1 : ℝ)/2) + ENNReal.ofReal ((1 : ℝ)/4) :=
      add_le_add hA.2 le_rfl
    _ < 1 := by
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (0 : ℝ) ≤ 1/4), ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      norm_num
  exact (lt_irrefl _) hcontr
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FirstArrivalBarrierPotential ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_first_arrival_barrier_potential
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hUB : Disjoint d.quotientDomain B) (hBU : Bᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (E : Set Sphere) (hE : IsClosed E) (hEU : E ⊆ d.quotientDomain)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π B p g₀)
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
        preterminalToll ρ.val m) :
    ∃k : ℕ, ∃O : Set Sphere, ∃g₁ : Sphere → ℝ≥0∞, ∃u : Sphere → ℝ,
      IsOpen O ∧ closure O ⊆ d.quotientDomain ∧ Disjoint E (closure O) ∧
      (∀x : d.quotientDomain, x.val ∈ closure O → f x ∉ W₁) ∧
      Measurable g₁ ∧ (∀y, g y ≤ g₁ y) ∧ (∀y, π y ∉ O → g₁ y = g y) ∧
      (∫⁻y, g₁ y ^ 2 ∂sphericalArea) < ∞ ∧
      (∀x, u x ∈ Icc 0 1) ∧ (∀x ∈ E, u x = 0) ∧
      (∀x ∈ frontier (D k).region, u x = 1) ∧
      (∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
        Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
        ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g₁ m Γ.1) ∧
      ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
        liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s := by
  let K : ℕ → Set Sphere := fun _ => Subtype.val '' (f ⁻¹' closure W₂)
  obtain ⟨k, hk⟩ := exists_finite_gated_collar_cost_lower_bound
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hbad ν N
    E hEU p hpDust hp D hnest hshrink hED K g hg henergy m hm w hw hpos hpoint hunit
  have hDo (j : ℕ) : IsOpen (D j).region := (D j).isOpen_region hπ hclosed hsurj hr
  have hDsub (j : ℕ) : frontier (D j).region ⊆ d.quotientDomain :=
    (D j).frontier_region_subset_quotient d π hπ he (hDo j)
  have ha : Antitone (fun j => (D j).region) :=
    antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  have hEDj (j : ℕ) : Disjoint E (frontier (D j).region) :=
    hED.mono_right (frontier_subset_closure.trans (closure_mono (ha (Nat.zero_le j))))
  have hgood : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ E → Γ.1.val ⊤ ∈ frontier (D k).region →
      (∀j ≤ k, GateRule (frontier (D j).region) (Subtype.val '' (f ⁻¹' W₂)) Γ.1.val) →
      ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1 := by
    intro Γ hΓ hΓ0 hΓ1 hgates
    apply hk Γ hΓ hΓ0 hΓ1
    intro j hj t ht
    exact image_mono (preimage_mono subset_closure) (hgates j hj t ht)
  obtain ⟨O, g₁, u, h⟩ := exists_raw_gated_barrier
    hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hbad hUB hdense hinfty
    ν N E (frontier (D k).region) hE isClosed_frontier hEU (hDsub k)
    k (fun j => frontier (D j).region) (fun _ _ => isClosed_frontier.isCompact)
    (fun j _ => hDsub j) (fun j _ => hEDj j) f hf W₁ W₂ hW₁ hW₂ hW₁₂
    g hg henergy m hm w hw hpos hpoint hgood hBU hm₂
  exact ⟨k, O, g₁, u, h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FillRegionPotential ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*}
public def fillRegionOne (V : Set X) (u : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ V then 1 else u x
theorem fillRegionOne_mem_Icc (V : Set X) (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1) (x : X) :
    fillRegionOne V u x ∈ Icc 0 1 := by
  by_cases hx : x ∈ V
  · simp [fillRegionOne, hx]
  · simpa only [fillRegionOne, if_neg hx] using hu x
variable {Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem one_sided_cost_to_constant_frontier
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (V : Set X) (hV : IsOpen V) (hfront : frontier V ⊆ d.quotientDomain)
    (u : X → ℝ) (hone : ∀x ∈ frontier V, u x = 1)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (hineq : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hx : Γ.1.val ⊥ ∈ d.quotientDomain)
    (hstart : Γ.1.val ⊥ ∉ V) (hend : Γ.1.val ⊤ ∈ V) :
    ENNReal.ofReal |1 - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1 := by
  by_cases hcl : Γ.1.val ⊥ ∈ closure V
  · have hf : Γ.1.val ⊥ ∈ frontier V := by
      rw [hV.frontier_eq]
      exact ⟨hcl, hstart⟩
    rw [hone _ hf, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  · obtain ⟨ρ, hρ, hρ0, hρ1, _, _, hcost⟩ := exists_allowed_first_entry_prefix_with_range
      d hU ν N Γ hΓ hV hcl (subset_closure hend) g hg m hpoint
    have hi := hineq ρ hρ (hρ0.symm ▸ hx) (hfront hρ1)
    rw [hone _ hρ1, hρ0] at hi
    exact hi.trans (mul_le_mul' le_rfl hcost)
theorem fillRegionOne_path_inequality
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (V : Set X) (hV : IsOpen V) (hfront : frontier V ⊆ d.quotientDomain)
    (u : X → ℝ) (hone : ∀x ∈ frontier V, u x = 1)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (hineq : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hx : Γ.1.val ⊥ ∈ d.quotientDomain) (hy : Γ.1.val ⊤ ∈ d.quotientDomain) :
    ENNReal.ofReal |fillRegionOne V u (Γ.1.val ⊤) - fillRegionOne V u (Γ.1.val ⊥)| ≤
      4 * physicalTollCost d g m Γ.1 := by
  by_cases h0 : Γ.1.val ⊥ ∈ V
  · by_cases h1 : Γ.1.val ⊤ ∈ V
    · simp [fillRegionOne, h0, h1]
    · let Δ := reversedTaggedPhysicalPath d Γ
      have hΔ : AllowedTaggedPath d ν N (Δ.1.val, Δ.2) :=
        allowedTaggedPath_reversed d ν N (Γ.1.val, Γ.2) hΓ hpoint
      have hΔ0 : Δ.1.val ⊥ = Γ.1.val ⊤ := reversedPath_zero Γ.1.val
      have hΔ1 : Δ.1.val ⊤ = Γ.1.val ⊥ := reversedPath_one Γ.1.val
      have hi := one_sided_cost_to_constant_frontier d hU ν N V hV hfront u hone g hg m hpoint hineq
        Δ hΔ (hΔ0.symm ▸ hy) (hΔ0.symm ▸ h1) (hΔ1.symm ▸ h0)
      have he : physicalTollCost d g m Δ.1 = physicalTollCost d g m Γ.1 :=
        physicalTollCost_reversed d g m Γ.1
      rw [hΔ0, he] at hi
      simpa only [fillRegionOne, if_pos h0, if_neg h1, abs_sub_comm] using hi
  · by_cases h1 : Γ.1.val ⊤ ∈ V
    · simpa only [fillRegionOne, if_neg h0, if_pos h1] using
        one_sided_cost_to_constant_frontier d hU ν N V hV hfront u hone g hg m hpoint hineq Γ hΓ hx h0 h1
    · simpa only [fillRegionOne, if_neg h0, if_neg h1] using hineq Γ hΓ hx hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FillRegionBands ===
section
open Set Filter
open scoped Topology ENNReal
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem fillRegionOne_band
    (G V : Set X) (hV : IsOpen V) (u : X → ℝ) {s : X}
    (hs : s ∈ closure G) (hsfront : s ∉ frontier V) (a : ℝ≥0∞)
    (hband : ENNReal.ofReal (limsup u (𝓝[G] s) - liminf u (𝓝[G] s)) ≤ a) :
    ENNReal.ofReal (limsup (fillRegionOne V u) (𝓝[G] s) -
      liminf (fillRegionOne V u) (𝓝[G] s)) ≤ a := by
  let : NeBot (𝓝[G] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
  by_cases hsV : s ∈ V
  · have hev : ∀ᶠx in 𝓝[G] s, x ∈ V := nhdsWithin_le_nhds (hV.mem_nhds hsV)
    have heq : fillRegionOne V u =ᶠ[𝓝[G] s] fun _ => (1 : ℝ) := by
      filter_upwards [hev] with x hx
      exact if_pos hx
    rw [limsup_congr heq, liminf_congr heq, limsup_const, liminf_const,
      sub_self, ENNReal.ofReal_zero]
    exact bot_le
  · have hscl : s ∉ closure V := by
      intro h
      apply hsfront
      rw [hV.frontier_eq]
      exact ⟨h, hsV⟩
    have hev : ∀ᶠx in 𝓝[G] s, x ∉ closure V :=
      nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hscl)
    have heq : fillRegionOne V u =ᶠ[𝓝[G] s] u := by
      filter_upwards [hev] with x hx
      exact if_neg (fun h => hx (subset_closure h))
    rwa [limsup_congr heq, liminf_congr heq]
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FilledFirstArrivalBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_filled_first_arrival_barrier_potential
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hUB : Disjoint d.quotientDomain B) (hBU : Bᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ B)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ B)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (E : Set Sphere) (hE : IsClosed E) (hEU : E ⊆ d.quotientDomain)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π B p g₀)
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
        preterminalToll ρ.val m) :
    ∃k : ℕ, ∃O : Set Sphere, ∃g₁ : Sphere → ℝ≥0∞, ∃u : Sphere → ℝ,
      IsOpen O ∧ closure O ⊆ d.quotientDomain ∧ Disjoint E (closure O) ∧
      (∀x : d.quotientDomain, x.val ∈ closure O → f x ∉ W₁) ∧
      Measurable g₁ ∧ (∀y, g y ≤ g₁ y) ∧ (∀y, π y ∉ O → g₁ y = g y) ∧
      (∫⁻y, g₁ y ^ 2 ∂sphericalArea) < ∞ ∧
      (∀x, u x ∈ Icc 0 1) ∧ (∀x ∈ E, u x = 0) ∧
      (∀x ∈ closure (D k).region, u x = 1) ∧
      (∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
        Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
        ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g₁ m Γ.1) ∧
      ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
        liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s := by
  obtain ⟨k, O, g₁, u, hO, hOU, hEO, hfO, hg₁, hgg₁, hagree, henergy₁,
    hu, huE, huD, hpath, hband⟩ := exists_first_arrival_barrier_potential
      hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hUB hBU
      hdense hinfty hbad ν N E hE hEU p hpDust hp D hnest hshrink hED f hf W₁ W₂
      hW₁ hW₂ hW₁₂ g hg henergy m hm hm₂ w hw hpos hpoint hunit
  have hDo : IsOpen (D k).region := (D k).isOpen_region hπ hclosed hsurj hr
  have hDU : frontier (D k).region ⊆ d.quotientDomain :=
    (D k).frontier_region_subset_quotient d π hπ he hDo
  have ha : Antitone (fun j => (D j).region) :=
    antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  have hEk : Disjoint E (D k).region :=
    hED.mono_right ((ha (Nat.zero_le k)).trans subset_closure)
  refine ⟨k, O, g₁, fillRegionOne (D k).region u, hO, hOU, hEO, hfO,
    hg₁, hgg₁, hagree, henergy₁, fillRegionOne_mem_Icc _ _ hu, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxD : x ∉ (D k).region := fun h => Set.disjoint_left.mp hEk hx h
    simpa only [fillRegionOne, if_neg hxD] using huE x hx
  · intro x hx
    by_cases hxD : x ∈ (D k).region
    · exact if_pos hxD
    · have hxf : x ∈ frontier (D k).region := by
        rw [hDo.frontier_eq]
        exact ⟨hx, hxD⟩
      simpa only [fillRegionOne, if_neg hxD] using huD x hxf
  · exact fillRegionOne_path_inequality d hU ν N (D k).region hDo hDU u huD
      g₁ hg₁ m hpoint hpath
  · intro s hs
    apply fillRegionOne_band d.quotientDomain (D k).region hDo u
      (by simpa only [hdense.closure_eq] using (Set.mem_univ s))
      (fun hf => Set.disjoint_left.mp hUB (hDU hf) hs) (4 * m s)
    exact hband s hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SphericalDensityNorm ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem global_spherical_weighted_density_eLpNorm_le
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    eLpNorm (fun z : ℂ => (g (z : Sphere)).toReal / (1 + ‖z‖ ^ 2)) 2 volume ≤
      (∫⁻x, g x ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) := by
  let F : ℂ → ℝ := fun z => (g (z : Sphere)).toReal / (1 + ‖z‖ ^ 2)
  let k : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2)) * g (z : Sphere)
  have hF := global_spherical_weighted_density_memLp g hg he
  have hnorm (z : ℂ) : ‖F z‖ₑ ≤ k z := by
    calc
      _ = ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2)) * ENNReal.ofReal (g (z : Sphere)).toReal := by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 + ‖z‖ ^ 2))]
        congr 1
        dsimp [F]
        ring
      _ ≤ _ := mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    _ ≤ ∫⁻z : ℂ, k z ^ 2 := lintegral_mono fun z => pow_le_pow_left' (hnorm z) 2
    _ ≤ ∫⁻x, g x ^ 2 ∂sphericalArea := by
      rw [lintegral_sphericalArea _ (hg.pow_const 2)]
      apply lintegral_mono
      intro z
      dsimp [k]
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / (1 + ‖z‖ ^ 2))]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (spherical_weight_sq_le_areaDensity z)) le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LocalizedDensityNorm ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem spherical_weighted_density_eLpNorm_euclidean_le
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞) :
    eLpNorm (fun x : EuclideanPlane =>
      (g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2)) 2 volume ≤
      (∫⁻y, g y ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) := by
  have hmp : MeasurePreserving complexPlaneCoordinates volume volume :=
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
      euclideanPlaneCoordinates_measurePreserving
  rw [show (fun x : EuclideanPlane =>
      (g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2)) =
    (fun z : ℂ => (g (z : Sphere)).toReal / (1 + ‖z‖ ^ 2)) ∘
      complexPlaneCoordinates from rfl]
  rw [eLpNorm_comp_measurePreserving
    (global_spherical_weighted_density_memLp g hg he).aestronglyMeasurable hmp]
  exact global_spherical_weighted_density_eLpNorm_le g hg he
theorem localized_perturbed_density_eLpNorm_le
    {X : Type*} (π : Sphere → X) (O : Set X) (S : Set EuclideanPlane)
    (hS : MeasurableSet S) (hSO : ∀x ∈ S, π (planeSphere x) ∉ O)
    (g g₁ : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞)
    (hagree : ∀y, π y ∉ O → g₁ y = g y) (C : ℝ) (hC : 0 ≤ C) :
    eLpNorm (fun x : EuclideanPlane => C *
      ((g₁ (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2)))
        2 (volume.restrict S) ≤
      ENNReal.ofReal C * (∫⁻y, g y ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) := by
  have heq : (fun x : EuclideanPlane => C *
      ((g₁ (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2))) =ᵐ[volume.restrict S]
      (fun x => C * ((g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2))) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hagree _ (hSO x hx)]
  rw [eLpNorm_congr_ae heq]
  calc
    _ ≤ eLpNorm (fun x : EuclideanPlane => C *
        ((g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2))) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ENNReal.ofReal C * eLpNorm (fun x : EuclideanPlane =>
        (g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2)) 2 volume := by
      rw [show (fun x : EuclideanPlane => C *
          ((g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2))) =
        C • (fun x : EuclideanPlane =>
          (g (planeSphere x)).toReal / (1 + ‖complexPlaneCoordinates x‖ ^ 2)) from rfl,
        eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC]
    _ ≤ _ := mul_le_mul' le_rfl (spherical_weighted_density_eLpNorm_euclidean_le g hg he)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalizedRealGradientNorm ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem real_chart_partial_eLpNorm_on
    {D S : Set (ℝ × ℝ)} (hD : IsOpen D) (hS : MeasurableSet S) (hSD : S ⊆ D)
    {w : EuclideanPlane → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (euclideanPlaneCoordinates ⁻¹' D))
    (i : Fin 2)
    (hi : MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' S))) :
    eLpNorm (fun p => (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p)
        (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict S) =
      eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
        2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' S)) := by
  have hpre : euclideanPlaneCoordinates.symm ⁻¹' (euclideanPlaneCoordinates ⁻¹' S) = S := by
    ext p; simp
  have hmp : MeasurePreserving euclideanPlaneCoordinates.symm (volume.restrict S)
      (volume.restrict (euclideanPlaneCoordinates ⁻¹' S)) := by
    rw [← hpre]
    exact euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage
      (hS.preimage euclideanPlaneCoordinates.continuous.measurable)
  have heq : (fun p => (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p)
      (if i = 0 then (1, 0) else (0, 1))) =ᵐ[volume.restrict S]
      (fun p => (fderiv ℝ w (euclideanPlaneCoordinates.symm p)) (EuclideanSpace.single i 1)) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    exact real_chart_partial_derivative hD hw (hSD hp) i
  exact (eLpNorm_congr_ae heq).trans
    (eLpNorm_comp_measurePreserving (g := fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      hi.aestronglyMeasurable hmp)
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem physical_coordinate_partial_eLpNorm_on
    {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (w : EuclideanPlane → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (physicalPlaneDomain d.physicalDomain))
    (Q : PhysicalRealCoordinate d π) (hQ : Q.quotient = quotientPlaneRepresentative d w)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSD : S ⊆ FiniteTransfer.realChartDomain d.physicalDomain)
    (i : Fin 2)
    (hi : MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' S))) :
    eLpNorm (fun p => (fderiv ℝ Q.physical p)
        (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict S) =
      eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
        2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' S)) := by
  let D := FiniteTransfer.realChartDomain d.physicalDomain
  have hD : IsOpen D := FiniteTransfer.isOpen_realChartDomain hG
  have hq : EqOn Q.physical (w ∘ euclideanPlaneCoordinates.symm) D := by
    intro p hp
    let x := euclideanPlaneCoordinates.symm p
    have hx : x ∈ physicalPlaneDomain d.physicalDomain := by
      change (Complex.equivRealProdCLM.symm p : Sphere) ∈ d.physicalDomain at hp
      change (Complex.equivRealProdCLM.symm (euclideanPlaneCoordinates x) : Sphere) ∈ d.physicalDomain
      simpa only [x, ContinuousLinearEquiv.apply_symm_apply] using hp
    have hpull := Q.pullback (complexPlaneCoordinates x) hx
    have hpx : Complex.equivRealProdCLM (complexPlaneCoordinates x) = p := by
      simp [complexPlaneCoordinates, x]
    rw [hpx, hQ] at hpull
    exact hpull.trans (quotientPlaneRepresentative_plane d w π he hx)
  have heq : (fun p => (fderiv ℝ Q.physical p) (if i = 0 then (1, 0) else (0, 1)))
      =ᵐ[volume.restrict S] (fun p => (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p)
        (if i = 0 then (1, 0) else (0, 1))) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    have hlocal : Q.physical =ᶠ[𝓝 p] w ∘ euclideanPlaneCoordinates.symm := by
      filter_upwards [hD.mem_nhds (hSD hp)] with y hy using hq hy
    rw [hlocal.fderiv_eq]
  rw [eLpNorm_congr_ae heq]
  exact real_chart_partial_eLpNorm_on hD hS hSD hw i hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierPlateauGeometry ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_compact_plane_exterior_of_nhds
    {V : Set Sphere} (hV : V ∈ 𝓝 OnePoint.infty) :
    ∃K : Set EuclideanPlane, IsCompact K ∧ ∀x ∉ K, planeSphere x ∈ V := by
  obtain ⟨S, ⟨_, hS⟩, hSV⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hV
  refine ⟨complexPlaneCoordinates.symm '' S, hS.image complexPlaneCoordinates.symm.continuous, ?_⟩
  intro x hx
  apply hSV
  left
  refine ⟨complexPlaneCoordinates x, ?_, rfl⟩
  intro hz
  exact hx ⟨complexPlaneCoordinates x, hz, complexPlaneCoordinates.symm_apply_apply x⟩
theorem physical_plateau_relative_complement_open
    {X : Type*} [TopologicalSpace X] {G : Set Sphere} (hG : IsOpen G)
    {π : Sphere → X} (hπ : Continuous π) {A : Set X} (hA : IsClosed A) :
    IsOpen (physicalPlaneDomain G \
      (physicalPlaneDomain G ∩ (π ∘ planeSphere) ⁻¹' A)) := by
  have heq : physicalPlaneDomain G \
      (physicalPlaneDomain G ∩ (π ∘ planeSphere) ⁻¹' A) =
      physicalPlaneDomain G ∩ (π ∘ planeSphere) ⁻¹' Aᶜ := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff]
    tauto
  rw [heq]
  exact (isOpen_physicalPlaneDomain hG).inter (hA.isOpen_compl.preimage
    (hπ.comp continuous_planeSphere))
theorem exists_closed_anchor_plateau
    {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {E F : Set X} (hF : IsCompact F) (hFE : F ⊆ interior E) :
    ∃A V : Set X, IsClosed A ∧ IsOpen V ∧ F ⊆ interior A ∧ A ⊆ V ∧ V ⊆ E := by
  obtain ⟨U, hU, hFU, hUE⟩ := hF.exists_isOpen_closure_subset
    (isOpen_interior.mem_nhdsSet.mpr hFE)
  refine ⟨closure U, interior E, isClosed_closure, isOpen_interior, ?_, hUE, interior_subset⟩
  exact hFU.trans (hU.subset_interior_closure)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PotentialRectangleMeasurability ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_rectangle_aestronglyMeasurable
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a < b) (hce : c < e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => v ((⟨p.1, p.2⟩ : ℂ) : Sphere))
      (volume.restrict (Ioo a b ×ˢ Ioo c e)) := by
  obtain ⟨hh, hvv⟩ := potential_rectangle_ACL d hdisj ν N u g hg henergy m hm hpath v hv
    hab.le hce.le hrect
  exact aestronglyMeasurable_on_rectangle_of_ACL _ hab hce hh hvv
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.IncrementDerivativeBound ===
section
open Set Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem abs_derivative_le_of_increment_domination
    {f F : ℝ → ℝ} {x f' F' : ℝ}
    (hf : HasDerivAt f f' x) (hF : HasDerivAt F F' x)
    (h : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ |F y - F x|) : |f'| ≤ |F'| := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope.abs hF.tendsto_slope.abs
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
  simp only [slope, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
theorem ae_abs_deriv_le_of_integral_bound
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hgnonneg : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ g x)
    (hbound : ∀x ∈ Icc a b, ∀y ∈ Icc a b,
      |f x - f y| ≤ ∫t in uIoc x y, g t) :
    ∀ᵐ x ∂volume.restrict (Icc a b), |deriv f x| ≤ g x := by
  have hac : AbsolutelyContinuousOnInterval f a b :=
    absolutelyContinuousOnInterval_of_integral_bound hg (by
      simpa only [uIcc_of_le hab, Real.dist_eq] using hbound)
  have hd := hac.ae_differentiableAt
  have hH := hg.ae_hasDerivAt_integral
  have hi : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ a by simp [ae_iff], show ∀ᵐ x : ℝ, x ≠ b by simp [ae_iff]] with x hxa hxb hx
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_of_ae hH, hgnonneg, hi] with x hdx hHx hpos hx
  have hdx' : DifferentiableAt ℝ f x := hdx (by simpa only [uIcc_of_le hab] using ⟨hx.1.le, hx.2.le⟩)
  have hHx' := hHx (by simpa only [uIcc_of_le hab] using (show x ∈ Icc a b from ⟨hx.1.le, hx.2.le⟩))
    a left_mem_uIcc
  have hdom : ∀ᶠ y in 𝓝 x, |f y - f x| ≤
      |(∫t in a..y, g t) - ∫t in a..x, g t| := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    apply (hbound y ⟨hy.1.le, hy.2.le⟩ x ⟨hx.1.le, hx.2.le⟩).trans
    rw [intervalIntegral.integral_interval_sub_left
      (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc left_mem_uIcc (by simpa only [uIcc_of_le hab] using (show y ∈ Icc a b from ⟨hy.1.le, hy.2.le⟩)))))
      (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc left_mem_uIcc (by simpa only [uIcc_of_le hab] using (show x ∈ Icc a b from ⟨hx.1.le, hx.2.le⟩))))),
      intervalIntegral.abs_intervalIntegral_eq]
    simpa only [uIoc_comm x y] using (le_abs_self (∫t in uIoc y x, g t))
  simpa only [abs_of_nonneg hpos] using
    abs_derivative_le_of_increment_domination hdx'.hasDerivAt hHx' hdom
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LineLIntegralDerivativeBound ===
section
open Set Filter MeasureTheory
open scoped ENNReal
namespace CircleDomainRigidity
theorem ae_abs_deriv_le_of_lintegral_bound
    {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b)
    (hg : Measurable g) (hfinite : (∫⁻t in Icc a b, g t) < ∞)
    (hbound : ∀x ∈ Icc a b, ∀y ∈ Icc a b,
      ENNReal.ofReal |f x - f y| ≤ ∫⁻t in uIoc x y, g t) :
    ∀ᵐ x ∂volume.restrict (Icc a b), |deriv f x| ≤ (g x).toReal := by
  have hgint : Integrable (fun t => (g t).toReal) (volume.restrict (Icc a b)) :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable hfinite.ne
  apply ae_abs_deriv_le_of_integral_bound hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hgint)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  intro x hx y hy
  have hsub : uIoc x y ⊆ Icc a b :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)
  have hfin : (∫⁻t in uIoc x y, g t) < ∞ :=
    (lintegral_mono_set hsub).trans_lt hfinite
  have hreal : |f x - f y| ≤ (∫⁻t in uIoc x y, g t).toReal := by
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 (hbound x hx y hy)
  rw [integral_toReal hg.aemeasurable (ae_lt_top hg hfin.ne)]
  exact hreal
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialLineDerivativeBound ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem potential_chart_lintegral_increment_bound
    (d : PathCodeData X Y) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Y → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    (φ : ℝ → Y) (hφ : Measurable φ) {a b : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) (hdom : MapsTo φ (Icc a b) d.physicalDomain) :
    ∀x ∈ Icc a b, ∀y ∈ Icc a b,
      ENNReal.ofReal |v (φ x) - v (φ y)| ≤
        ∫⁻t in uIoc x y, 4 * ((L : ℝ≥0∞) * g (φ t)) := by
  have hseg (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      ENNReal.ofReal |v (φ y) - v (φ x)| ≤
        ∫⁻t in uIoc x y, 4 * ((L : ℝ≥0∞) * g (φ t)) := by
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hi := potential_chart_interval_bound d hdisj ν N u g hg m hm hpath v hv
      φ hφ hxy (hL.mono hsub) (fun t ht => hdom (hsub ht))
    rw [uIoc_of_le hxy.le,
      lintegral_const_mul' 4 (fun t => (L : ℝ≥0∞) * g (φ t)) (by norm_num),
      lintegral_const_mul' (L : ℝ≥0∞) (fun t => g (φ t)) ENNReal.coe_ne_top]
    rwa [show (∫⁻t in Ioc x y, g (φ t)) = ∫⁻t in Icc x y, g (φ t) from
      setLIntegral_congr Ioc_ae_eq_Icc]
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa only [abs_sub_comm] using hseg x y hx hy hxy
  · simp
  · simpa only [uIoc_comm y x] using hseg y x hy hx hyx
theorem potential_chart_derivative_bound
    (d : PathCodeData X Y) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Y → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    (φ : ℝ → Y) (hφ : Measurable φ) {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) (hdom : MapsTo φ (Icc a b) d.physicalDomain)
    (hfinite : (∫⁻t in Icc a b, g (φ t)) < ∞) :
    ∀ᵐ x ∂volume.restrict (Icc a b),
      |deriv (v ∘ φ) x| ≤ 4 * ((L : ℝ) * (g (φ x)).toReal) := by
  let ρ : ℝ → ℝ≥0∞ := fun t => 4 * ((L : ℝ≥0∞) * g (φ t))
  have hρ : Measurable ρ := measurable_const.mul (measurable_const.mul (hg.comp hφ))
  have hfin : (∫⁻t in Icc a b, ρ t) < ∞ := by
    dsimp [ρ]
    rw [lintegral_const_mul' 4 (fun t => (L : ℝ≥0∞) * g (φ t)) (by norm_num),
      lintegral_const_mul' (L : ℝ≥0∞) (fun t => g (φ t)) ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.coe_lt_top hfinite)
  have hi := ae_abs_deriv_le_of_lintegral_bound hab hρ hfin
    (potential_chart_lintegral_increment_bound d hdisj ν N u g hg m hm hpath v hv φ hφ hL hdom)
  simpa only [ρ, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    Function.comp_def] using hi
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialRectangleDerivativeBounds ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_rectangle_derivative_bounds
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain) :
    ∃ L : ℝ≥0,
      (∀ᵐ y ∂volume.restrict (Icc c e), ∀ᵐ x ∂volume.restrict (Icc a b),
        |deriv (fun t => v ((⟨t, y⟩ : ℂ) : Sphere)) x| ≤
          4 * ((L : ℝ) * (g ((⟨x, y⟩ : ℂ) : Sphere)).toReal)) ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c e),
        |deriv (fun t => v ((⟨x, t⟩ : ℂ) : Sphere)) y| ≤
          4 * ((L : ℝ) * (g ((⟨x, y⟩ : ℂ) : Sphere)).toReal)) := by
  let K := closedComplexRectangle a b c e
  have hK : IsCompact K := isCompact_closedComplexRectangle a b c e
  obtain ⟨L, hL⟩ := finite_sphere_chart_lipschitz_on_compact hK
  obtain ⟨hh, hvv⟩ := ae_finite_planar_density_slices g hg henergy hK
  refine ⟨L, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem measurableSet_Icc] with y hy hyI
    let φ : ℝ → Sphere := fun x => ((⟨x, y⟩ : ℂ) : Sphere)
    have hφ : Measurable φ := by
      have hc : Continuous (fun t : ℝ => (⟨t, y⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
      exact (OnePoint.continuous_coe.comp hc).measurable
    have hLip : LipschitzOnWith L φ (Icc a b) := by
      intro x hx x' hx'
      have h := hL (mk_mem_closedComplexRectangle hx hyI) (mk_mem_closedComplexRectangle hx' hyI)
      simpa only [Complex.edist_of_im_eq (show (⟨x, y⟩ : ℂ).im = (⟨x', y⟩ : ℂ).im from rfl)] using h
    have hfin : (∫⁻x in Icc a b, g (φ x)) < ∞ := by
      have he : (∫⁻x in Icc a b, g (φ x)) =
          ∫⁻x in Icc a b, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact (indicator_of_mem (mk_mem_closedComplexRectangle hx hyI)
          (fun z : ℂ => g (z : Sphere))).symm
      rw [he]
      exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hy
    simpa only [Function.comp_def] using potential_chart_derivative_bound d hdisj ν N u g hg m hm hpath
      v hv φ hφ hab hLip (fun x hx => hrect _ (mk_mem_closedComplexRectangle hx hyI)) hfin
  · filter_upwards [ae_restrict_of_ae hvv, ae_restrict_mem measurableSet_Icc] with x hx hxI
    let φ : ℝ → Sphere := fun y => ((⟨x, y⟩ : ℂ) : Sphere)
    have hφ : Measurable φ := by
      have hc : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
      exact (OnePoint.continuous_coe.comp hc).measurable
    have hLip : LipschitzOnWith L φ (Icc c e) := by
      intro y hy y' hy'
      have h := hL (mk_mem_closedComplexRectangle hxI hy) (mk_mem_closedComplexRectangle hxI hy')
      simpa only [Complex.edist_of_re_eq (show (⟨x, y⟩ : ℂ).re = (⟨x, y'⟩ : ℂ).re from rfl)] using h
    have hfin : (∫⁻y in Icc c e, g (φ y)) < ∞ := by
      have he : (∫⁻y in Icc c e, g (φ y)) =
          ∫⁻y in Icc c e, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact (indicator_of_mem (mk_mem_closedComplexRectangle hxI hy)
          (fun z : ℂ => g (z : Sphere))).symm
      rw [he]
      exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hx
    simpa only [Function.comp_def] using potential_chart_derivative_bound d hdisj ν N u g hg m hm hpath
      v hv φ hφ hce hLip (fun y hy => hrect _ (mk_mem_closedComplexRectangle hxI hy)) hfin
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MeasurableLineDerivatives ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddRightInvariant μ]
theorem aestronglyMeasurable_lineDeriv_of_ae_lineDifferentiable
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (v : E)
    (hf : AEStronglyMeasurable f (μ.restrict U))
    (hd : ∀ᵐ x ∂μ.restrict U, LineDifferentiableAt ℝ f x v) :
    AEStronglyMeasurable (fun x => lineDeriv ℝ f x v) (μ.restrict U) := by
  let F : E → ℝ := U.indicator f
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let q : ℕ → E → ℝ := fun n x => (h n)⁻¹ * (F (x + h n • v) - F x)
  have hF : AEStronglyMeasurable F μ :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).2 hf
  have hq (n : ℕ) : AEStronglyMeasurable (q n) (μ.restrict U) := by
    have ht : AEStronglyMeasurable (fun x => F (x + h n • v)) μ :=
      hF.comp_quasiMeasurePreserving
        (measurePreserving_add_right μ (h n • v)).quasiMeasurePreserving
    exact ((ht.sub hF).const_mul (h n)⁻¹).mono_measure Measure.restrict_le_self
  have hh : Tendsto h atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hhne : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall (fun n => by
      change 1 / ((n : ℝ) + 1) ≠ 0
      positivity)⟩
  apply aestronglyMeasurable_of_tendsto_ae atTop hq
  filter_upwards [hd, ae_restrict_mem hU.measurableSet] with x hdx hx
  have hlim := hdx.hasDerivAt.tendsto_slope_zero.comp hhne
  have hin : ∀ᶠ n in atTop, x + h n • v ∈ U := by
    have ht : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
    exact ht (hU.mem_nhds hx)
  apply hlim.congr'
  filter_upwards [hin] with n hn
  simp [q, F, indicator_of_mem hn, indicator_of_mem hx, smul_eq_mul]
theorem exists_measurable_lineDeriv_representative
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (v : E)
    (hf : AEStronglyMeasurable f (μ.restrict U)) :
    ∃ G : E → ℝ, Measurable G ∧
      ∀ᵐ x ∂μ, x ∈ U → LineDifferentiableAt ℝ f x v →
        G x = lineDeriv ℝ f x v := by
  let F : E → ℝ := U.indicator f
  have hF : AEStronglyMeasurable F μ :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).2 hf
  let F₀ := hF.mk F
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let q : ℕ → E → ℝ := fun n x => (h n)⁻¹ * (F₀ (x + h n • v) - F₀ x)
  have hq (n : ℕ) : Measurable (q n) :=
    ((hF.measurable_mk.comp (continuous_id.add continuous_const).measurable).sub
      hF.measurable_mk).const_mul _
  refine ⟨fun x => limsup (fun n => q n x) atTop, Measurable.limsup hq, ?_⟩
  have he (n : ℕ) : ∀ᵐ x ∂μ, F (x + h n • v) = F₀ (x + h n • v) :=
    (measurePreserving_add_right μ (h n • v)).quasiMeasurePreserving.ae hF.ae_eq_mk
  filter_upwards [hF.ae_eq_mk, ae_all_iff.2 he] with x hx₀ hx₁ hx hd
  have hx₀' : F x = F₀ x := hx₀
  have hh : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => by
        change 1 / ((n : ℝ) + 1) ≠ 0
        positivity)⟩
  have hlim := hd.hasDerivAt.tendsto_slope_zero.comp hh
  have hin : ∀ᶠ n in atTop, x + h n • v ∈ U := by
    have ht : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using
        tendsto_const_nhds.add ((tendsto_nhds_of_tendsto_nhdsWithin hh).smul_const v)
    exact ht (hU.mem_nhds hx)
  have hq_lim : Tendsto (fun n => q n x) atTop (𝓝 (lineDeriv ℝ f x v)) := by
    apply hlim.congr'
    filter_upwards [hin] with n hn
    simp only [q, ← hx₀', ← hx₁ n, F, indicator_of_mem hn,
      indicator_of_mem hx, zero_add, zero_smul, add_zero, smul_eq_mul, Function.comp_apply]
  exact hq_lim.limsup_eq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RectangleDerivativeRepresentatives ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem ae_mem_Ioo_of_Icc (a b : ℝ) :
    ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ a by simp [ae_iff],
    show ∀ᵐ x : ℝ, x ≠ b by simp [ae_iff]] with x hxa hxb hx
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
theorem lineDeriv_horizontal (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lineDeriv ℝ f p (1, 0) = deriv (fun t => f (t, p.2)) p.1 := by
  rcases p with ⟨x, y⟩
  simp only [lineDeriv, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero]
  simpa only [add_zero] using deriv_comp_const_add (fun t => f (t, y)) x 0
theorem lineDeriv_vertical (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lineDeriv ℝ f p (0, 1) = deriv (fun t => f (p.1, t)) p.2 := by
  rcases p with ⟨x, y⟩
  simp only [lineDeriv, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero]
  simpa only [add_zero] using deriv_comp_const_add (fun t => f (x, t)) y 0
theorem exists_measurable_horizontal_derivative
    (f : ℝ × ℝ → ℝ) {a b c d : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)))
    (hac : ∀ᵐ y ∂volume.restrict (Icc c d),
      AbsolutelyContinuousOnInterval (fun x => f (x, y)) a b) :
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      ∀ᵐ y ∂volume.restrict (Icc c d), ∀ᵐ x ∂volume.restrict (Icc a b),
        G (x, y) = deriv (fun t => f (t, y)) x := by
  let : Measure.IsAddRightInvariant (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨G, hG, hrep⟩ := exists_measurable_lineDeriv_representative
    (isOpen_Ioo.prod isOpen_Ioo) (1, 0) hf
  have hrep' : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume,
      (x, y) ∈ Ioo a b ×ˢ Ioo c d → LineDifferentiableAt ℝ f (x, y) (1, 0) →
        G (x, y) = lineDeriv ℝ f (x, y) (1, 0) := by
    have hr := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae (by
        simpa only [Measure.volume_eq_prod] using hrep)
    exact Measure.ae_ae_of_ae_prod hr
  refine ⟨G, hG, ?_⟩
  filter_upwards [hac, ae_mem_Ioo_of_Icc c d, ae_restrict_of_ae hrep'] with y hy hyI hyr
  filter_upwards [ae_mem_Ioo_of_Icc a b,
    ae_restrict_of_ae hy.ae_differentiableAt, ae_restrict_of_ae hyr] with x hxI hxd hxr
  have hd := hxd (Icc_subset_uIcc ⟨hxI.1.le, hxI.2.le⟩)
  have hline : LineDifferentiableAt ℝ f (x, y) (1, 0) := by
    have h : HasDerivAt (fun t => f (t, y)) (deriv (fun t => f (t, y)) x) (x + 0) := by
      simpa only [add_zero] using hd.hasDerivAt
    have ht := h.comp_const_add x 0
    simpa only [LineDifferentiableAt, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero, Prod.mk_add_mk, add_zero] using ht.differentiableAt
  exact (hxr ⟨hxI, hyI⟩ hline).trans (lineDeriv_horizontal f (x, y))
theorem exists_measurable_vertical_derivative
    (f : ℝ × ℝ → ℝ) {a b c d : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)))
    (hac : ∀ᵐ x ∂volume.restrict (Icc a b),
      AbsolutelyContinuousOnInterval (fun y => f (x, y)) c d) :
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c d),
        G (x, y) = deriv (fun t => f (x, t)) y := by
  let : Measure.IsAddRightInvariant (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨G, hG, hrep⟩ := exists_measurable_lineDeriv_representative
    (isOpen_Ioo.prod isOpen_Ioo) (0, 1) hf
  have hrep' : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume,
      (x, y) ∈ Ioo a b ×ˢ Ioo c d → LineDifferentiableAt ℝ f (x, y) (0, 1) →
        G (x, y) = lineDeriv ℝ f (x, y) (0, 1) :=
    Measure.ae_ae_of_ae_prod (by simpa only [Measure.volume_eq_prod] using hrep)
  refine ⟨G, hG, ?_⟩
  filter_upwards [hac, ae_mem_Ioo_of_Icc a b, ae_restrict_of_ae hrep'] with x hx hxI hxr
  filter_upwards [ae_mem_Ioo_of_Icc c d,
    ae_restrict_of_ae hx.ae_differentiableAt, ae_restrict_of_ae hxr] with y hyI hyd hyr
  have hd := hyd (Icc_subset_uIcc ⟨hyI.1.le, hyI.2.le⟩)
  have hline : LineDifferentiableAt ℝ f (x, y) (0, 1) := by
    have h : HasDerivAt (fun t => f (x, t)) (deriv (fun t => f (x, t)) y) (y + 0) := by
      simpa only [add_zero] using hd.hasDerivAt
    have ht := h.comp_const_add y 0
    simpa only [LineDifferentiableAt, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero, Prod.mk_add_mk, add_zero] using ht.differentiableAt
  exact (hyr ⟨hxI, hyI⟩ hline).trans (lineDeriv_vertical f (x, y))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ACLWeakDerivatives ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem integral_mul_horizontal_deriv_eq_neg
    {f G : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : Integrable f (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hG : Integrable G (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hac : ∀ᵐ y ∂volume.restrict (Icc c d),
      AbsolutelyContinuousOnInterval (fun x => f (x, y)) a b)
    (hrep : ∀ᵐ y ∂volume.restrict (Icc c d), ∀ᵐ x ∂volume.restrict (Icc a b),
      G (x, y) = deriv (fun t => f (t, y)) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ioo a b ×ˢ Ioo c d) :
    (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (1, 0)) =
      -(∫p in Icc a b ×ˢ Icc c d, G p * φ p) := by
  have hcD : Continuous (fun p => (fderiv ℝ φ p) (1, 0)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hcD.bounded_above_of_compact_support (hsupp.fderiv_apply (𝕜 := ℝ) (1, 0))
  obtain ⟨D, hD⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
  have hl : Integrable (fun p => f p * (fderiv ℝ φ p) (1, 0))
      (volume.restrict (Icc a b ×ˢ Icc c d)) :=
    hf.mul_bdd hcD.aestronglyMeasurable (Eventually.of_forall hC)
  have hr : Integrable (fun p => G p * φ p)
      (volume.restrict (Icc a b ×ˢ Icc c d)) :=
    hG.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have hp (x y : ℝ) : deriv (fun t => φ (t, y)) x = (fderiv ℝ φ (x, y)) (1, 0) := by
    exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
  have hzero (x y : ℝ) (hx : x ∉ Ioo a b) : φ (x, y) = 0 := by
    by_contra hn
    exact hx (hsub (subset_tsupport φ hn)).1
  have hline : ∀ᵐ y ∂volume.restrict (Icc c d),
      (∫x in Icc a b, f (x, y) * (fderiv ℝ φ (x, y)) (1, 0)) =
        -(∫x in Icc a b, G (x, y) * φ (x, y)) := by
    filter_upwards [hac, hrep] with y hy hyr
    have hφline : AbsolutelyContinuousOnInterval (fun x => φ (x, y)) a b :=
      ((hφ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hi := hy.integral_mul_deriv_eq_deriv_mul hφline
    rw [hzero b y (by simp), hzero a y (by simp), mul_zero, mul_zero, sub_self,
      zero_sub] at hi
    simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hi
    calc
      _ = ∫x in Icc a b, f (x, y) * deriv (fun t => φ (t, y)) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => congrArg (fun z => f (x, y) * z) (hp x y).symm
      _ = -(∫x in Icc a b, deriv (fun t => f (t, y)) x * φ (x, y)) := hi
      _ = -(∫x in Icc a b, G (x, y) * φ (x, y)) := by
        congr 1
        exact integral_congr_ae (hyr.mono fun x hx => congrArg (fun z => z * φ (x, y)) hx.symm)
  have he : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c d) =
      (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [he] at hl hr ⊢
  rw [integral_prod_symm _ hl, integral_prod_symm _ hr, ← integral_neg]
  exact integral_congr_ae hline
theorem integral_mul_vertical_deriv_eq_neg
    {f G : ℝ × ℝ → ℝ} {a b c d : ℝ} (hcd : c ≤ d)
    (hf : Integrable f (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hG : Integrable G (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hac : ∀ᵐ x ∂volume.restrict (Icc a b),
      AbsolutelyContinuousOnInterval (fun y => f (x, y)) c d)
    (hrep : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c d),
      G (x, y) = deriv (fun t => f (x, t)) y)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ioo a b ×ˢ Ioo c d) :
    (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (0, 1)) =
      -(∫p in Icc a b ×ˢ Icc c d, G p * φ p) := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hswap : MeasurePreserving e
      (volume.restrict (Icc c d ×ˢ Icc a b))
      (volume.restrict (Icc a b ×ˢ Icc c d)) := by
    change MeasurePreserving Prod.swap _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact Measure.measurePreserving_swap
  have hs : tsupport (φ ∘ e) ⊆ Ioo c d ×ˢ Ioo a b := by
    change tsupport (φ ∘ e.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage φ e.toHomeomorph]
    intro p hp
    exact ⟨(hsub hp).2, (hsub hp).1⟩
  have hi := integral_mul_horizontal_deriv_eq_neg hcd
    (hswap.integrable_comp_of_integrable hf) (hswap.integrable_comp_of_integrable hG)
    hac hrep (hφ.comp e.contDiff) (hsupp.comp_homeomorph e.toHomeomorph) hs
  have hd (p : ℝ × ℝ) :
      (fderiv ℝ (φ ∘ e) p) (1, 0) = (fderiv ℝ φ (e p)) (0, 1) := by
    rw [fderiv_comp p (hφ.differentiable (by simp)).differentiableAt e.differentiableAt,
      e.fderiv]
    rfl
  simp only [Function.comp_apply, hd] at hi
  calc
    _ = ∫p in Icc c d ×ˢ Icc a b, f (e p) * (fderiv ℝ φ (e p)) (0, 1) :=
      (hswap.integral_comp e.toHomeomorph.measurableEmbedding _).symm
    _ = -(∫p in Icc c d ×ˢ Icc a b, G (e p) * φ (e p)) := hi
    _ = _ := congrArg Neg.neg (hswap.integral_comp e.toHomeomorph.measurableEmbedding
      (fun p => G p * φ p))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RectangleSobolev ===
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem rectangle_restrict_Ioo_eq_Icc (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
      volume.restrict (Icc a b ×ˢ Icc c d) := by
  rw [Measure.volume_eq_prod]
  exact Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
theorem exists_rectangle_weak_gradient
    {f ρ : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hρ : Measurable ρ) (hρ₂ : MemLp ρ 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hacx : ∀ᵐ y ∂volume.restrict (Icc c d),
      AbsolutelyContinuousOnInterval (fun x => f (x, y)) a b)
    (hacy : ∀ᵐ x ∂volume.restrict (Icc a b),
      AbsolutelyContinuousOnInterval (fun y => f (x, y)) c d)
    (hbx : ∀ᵐ y ∂volume.restrict (Icc c d), ∀ᵐ x ∂volume.restrict (Icc a b),
      |deriv (fun t => f (t, y)) x| ≤ ρ (x, y))
    (hby : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c d),
      |deriv (fun t => f (x, t)) y| ≤ ρ (x, y)) :
    ∃ Gx Gy : ℝ × ℝ → ℝ, Measurable Gx ∧ Measurable Gy ∧
      MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
      MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
      (∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d), |Gx p| ≤ ρ p ∧ |Gy p| ≤ ρ p) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ioo c d →
        (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (1, 0)) =
          -(∫p in Icc a b ×ˢ Icc c d, Gx p * φ p) ∧
        (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (0, 1)) =
          -(∫p in Icc a b ×ˢ Icc c d, Gy p * φ p) := by
  let : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c d)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)) := by
    rw [rectangle_restrict_Ioo_eq_Icc]
    exact hf.aestronglyMeasurable
  obtain ⟨Gx, hGx, hrx⟩ := exists_measurable_horizontal_derivative f hfmeas hacx
  obtain ⟨Gy, hGy, hry⟩ := exists_measurable_vertical_derivative f hfmeas hacy
  have hx : ∀ᵐ y ∂volume.restrict (Icc c d), ∀ᵐ x ∂volume.restrict (Icc a b),
      |Gx (x, y)| ≤ ρ (x, y) := by
    filter_upwards [hrx, hbx] with y hy hb
    filter_upwards [hy, hb] with x hx hb
    simpa only [hx] using hb
  have hy : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c d),
      |Gy (x, y)| ≤ ρ (x, y) := by
    filter_upwards [hry, hby] with x hx hb
    filter_upwards [hx, hb] with y hy hb
    simpa only [hy] using hb
  have hmeasx : MeasurableSet {p : ℝ × ℝ | |Gx p| ≤ ρ p} :=
    by simpa only [Real.norm_eq_abs] using measurableSet_le hGx.norm hρ
  have hmeasy : MeasurableSet {p : ℝ × ℝ | |Gy p| ≤ ρ p} :=
    by simpa only [Real.norm_eq_abs] using measurableSet_le hGy.norm hρ
  have hBx : ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d), |Gx p| ≤ ρ p := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.ae_prod_iff_ae_ae hmeasx).2 ((Measure.ae_ae_comm hmeasx).2 hx)
  have hBy : ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d), |Gy p| ≤ ρ p := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.ae_prod_iff_ae_ae hmeasy).2 hy
  have hx₂ : MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)) :=
    hρ₂.of_le hGx.aestronglyMeasurable (hBx.mono fun p hp => by
      simpa only [Real.norm_eq_abs] using hp.trans (le_abs_self _))
  have hy₂ : MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)) :=
    hρ₂.of_le hGy.aestronglyMeasurable (hBy.mono fun p hp => by
      simpa only [Real.norm_eq_abs] using hp.trans (le_abs_self _))
  refine ⟨Gx, Gy, hGx, hGy, hx₂, hy₂, hBx.and hBy, ?_⟩
  intro φ hφ hs hsub
  exact ⟨integral_mul_horizontal_deriv_eq_neg hab (hf.integrable (by norm_num))
    (hx₂.integrable (by norm_num)) hacx hrx hφ hs hsub,
    integral_mul_vertical_deriv_eq_neg hcd (hf.integrable (by norm_num))
    (hy₂.integrable (by norm_num)) hacy hry hφ hs hsub⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialRectangleSobolev ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_rectangle_weak_gradient
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a < b) (hce : c < e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain) :
    let f : ℝ × ℝ → ℝ := fun p => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)
    MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c e)) ∧
    ∃ (L : ℝ≥0) (Gx Gy : ℝ × ℝ → ℝ), Measurable Gx ∧ Measurable Gy ∧
      MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c e)) ∧
      MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c e)) ∧
      (∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c e),
        |Gx p| ≤ 4 * ((L : ℝ) * (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal) ∧
        |Gy p| ≤ 4 * ((L : ℝ) * (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal)) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ioo c e →
        (∫p in Icc a b ×ˢ Icc c e, f p * (fderiv ℝ φ p) (1, 0)) =
          -(∫p in Icc a b ×ˢ Icc c e, Gx p * φ p) ∧
        (∫p in Icc a b ×ˢ Icc c e, f p * (fderiv ℝ φ p) (0, 1)) =
          -(∫p in Icc a b ×ˢ Icc c e, Gy p * φ p) := by
  let f : ℝ × ℝ → ℝ := fun p => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)
  let : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c e)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Icc a b ×ˢ Icc c e)) := by
    rw [← rectangle_restrict_Ioo_eq_Icc]
    exact potential_rectangle_aestronglyMeasurable d hdisj ν N u g hg henergy m hm hpath
      v hv hab hce hrect
  have hfunit : ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c e), f p ∈ Icc 0 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp [f]
    rw [hv _ (hrect _ (mk_mem_closedComplexRectangle hp.1 hp.2))]
    exact hu _
  have hf₂ : MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c e)) :=
    memLp_of_bounded hfunit hfmeas 2
  obtain ⟨hacx, hacy⟩ := potential_rectangle_ACL d hdisj ν N u g hg henergy m hm hpath
    v hv hab.le hce.le hrect
  obtain ⟨L, hbx, hby⟩ := potential_rectangle_derivative_bounds d hdisj ν N u g hg henergy
    m hm hpath v hv hab.le hce.le hrect
  let ρ : ℝ × ℝ → ℝ := fun p => 4 * ((L : ℝ) * (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal)
  have hρ : Measurable ρ := by
    have hmap : Measurable (fun p : ℝ × ℝ => ((⟨p.1, p.2⟩ : ℂ) : Sphere)) :=
      OnePoint.continuous_coe.measurable.comp Complex.measurableEquivRealProd.symm.measurable
    exact measurable_const.mul (measurable_const.mul (hg.comp hmap).ennreal_toReal)
  have hρ₂ : MemLp ρ 2 (volume.restrict (Icc a b ×ˢ Icc c e)) :=
    ((physical_density_memLp_rectangle g hg henergy a b c e).const_mul (L : ℝ)).const_mul 4
  obtain ⟨Gx, Gy, hGx, hGy, hx₂, hy₂, hbound, hweak⟩ :=
    exists_rectangle_weak_gradient hab.le hce.le hf₂ hρ hρ₂ hacx hacy hbx hby
  exact ⟨hf₂, L, Gx, Gy, hGx, hGy, hx₂, hy₂, hbound, hweak⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PotentialPrescribedChartBound ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_rectangle_derivative_bounds_with_constant
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain)
    (L : ℝ≥0) (hL : LipschitzOnWith L ((↑) : ℂ → Sphere)
      (closedComplexRectangle a b c e)) :
      (∀ᵐ y ∂volume.restrict (Icc c e), ∀ᵐ x ∂volume.restrict (Icc a b),
        |deriv (fun t => v ((⟨t, y⟩ : ℂ) : Sphere)) x| ≤
          4 * ((L : ℝ) * (g ((⟨x, y⟩ : ℂ) : Sphere)).toReal)) ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c e),
        |deriv (fun t => v ((⟨x, t⟩ : ℂ) : Sphere)) y| ≤
          4 * ((L : ℝ) * (g ((⟨x, y⟩ : ℂ) : Sphere)).toReal)) := by
  let K := closedComplexRectangle a b c e
  have hK : IsCompact K := isCompact_closedComplexRectangle a b c e
  obtain ⟨hh, hvv⟩ := ae_finite_planar_density_slices g hg henergy hK
  constructor
  · filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem measurableSet_Icc] with y hy hyI
    let φ : ℝ → Sphere := fun x => ((⟨x, y⟩ : ℂ) : Sphere)
    have hφ : Measurable φ := by
      have hc : Continuous (fun t : ℝ => (⟨t, y⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
      exact (OnePoint.continuous_coe.comp hc).measurable
    have hLip : LipschitzOnWith L φ (Icc a b) := by
      intro x hx x' hx'
      have h := hL (mk_mem_closedComplexRectangle hx hyI) (mk_mem_closedComplexRectangle hx' hyI)
      simpa only [Complex.edist_of_im_eq (show (⟨x, y⟩ : ℂ).im = (⟨x', y⟩ : ℂ).im from rfl)] using h
    have hfin : (∫⁻x in Icc a b, g (φ x)) < ∞ := by
      have he : (∫⁻x in Icc a b, g (φ x)) =
          ∫⁻x in Icc a b, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact (indicator_of_mem (mk_mem_closedComplexRectangle hx hyI)
          (fun z : ℂ => g (z : Sphere))).symm
      rw [he]
      exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hy
    simpa only [Function.comp_def] using potential_chart_derivative_bound d hdisj ν N u g hg m hm hpath
      v hv φ hφ hab hLip (fun x hx => hrect _ (mk_mem_closedComplexRectangle hx hyI)) hfin
  · filter_upwards [ae_restrict_of_ae hvv, ae_restrict_mem measurableSet_Icc] with x hx hxI
    let φ : ℝ → Sphere := fun y => ((⟨x, y⟩ : ℂ) : Sphere)
    have hφ : Measurable φ := by
      have hc : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
      exact (OnePoint.continuous_coe.comp hc).measurable
    have hLip : LipschitzOnWith L φ (Icc c e) := by
      intro y hy y' hy'
      have h := hL (mk_mem_closedComplexRectangle hxI hy) (mk_mem_closedComplexRectangle hxI hy')
      simpa only [Complex.edist_of_re_eq (show (⟨x, y⟩ : ℂ).re = (⟨x, y'⟩ : ℂ).re from rfl)] using h
    have hfin : (∫⁻y in Icc c e, g (φ y)) < ∞ := by
      have he : (∫⁻y in Icc c e, g (φ y)) =
          ∫⁻y in Icc c e, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact (indicator_of_mem (mk_mem_closedComplexRectangle hxI hy)
          (fun z : ℂ => g (z : Sphere))).symm
      rw [he]
      exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hx
    simpa only [Function.comp_def] using potential_chart_derivative_bound d hdisj ν N u g hg m hm hpath
      v hv φ hφ hce hLip (fun y hy => hrect _ (mk_mem_closedComplexRectangle hxI hy)) hfin
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialWeightedSobolev ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_rectangle_weighted_weak_gradient
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a < b) (hce : c < e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain)
    (L : ℝ≥0) (hL : LipschitzOnWith L ((↑) : ℂ → Sphere)
      (closedComplexRectangle a b c e))
    (C : ℝ) (hLC : ∀z ∈ closedComplexRectangle a b c e,
      (L : ℝ) ≤ C / (1 + ‖z‖ ^ 2)) :
    let f : ℝ × ℝ → ℝ := fun p => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)
    MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c e)) ∧
    ∃ (Gx Gy : ℝ × ℝ → ℝ), Measurable Gx ∧ Measurable Gy ∧
      MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c e)) ∧
      MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c e)) ∧
      (∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c e),
        |Gx p| ≤ 4 * C * ((g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2)) ∧
        |Gy p| ≤ 4 * C * ((g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2))) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ioo c e →
        (∫p in Icc a b ×ˢ Icc c e, f p * (fderiv ℝ φ p) (1, 0)) =
          -(∫p in Icc a b ×ˢ Icc c e, Gx p * φ p) ∧
        (∫p in Icc a b ×ˢ Icc c e, f p * (fderiv ℝ φ p) (0, 1)) =
          -(∫p in Icc a b ×ˢ Icc c e, Gy p * φ p) := by
  let f : ℝ × ℝ → ℝ := fun p => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)
  let : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c e)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Icc a b ×ˢ Icc c e)) := by
    rw [← rectangle_restrict_Ioo_eq_Icc]
    exact potential_rectangle_aestronglyMeasurable d hdisj ν N u g hg henergy m hm hpath
      v hv hab hce hrect
  have hfunit : ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c e), f p ∈ Icc 0 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp [f]
    rw [hv _ (hrect _ (mk_mem_closedComplexRectangle hp.1 hp.2))]
    exact hu _
  have hf₂ : MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c e)) :=
    memLp_of_bounded hfunit hfmeas 2
  obtain ⟨hacx, hacy⟩ := potential_rectangle_ACL d hdisj ν N u g hg henergy m hm hpath
    v hv hab.le hce.le hrect
  obtain ⟨hbx, hby⟩ := potential_rectangle_derivative_bounds_with_constant
    d hdisj ν N u g hg henergy m hm hpath v hv hab.le hce.le hrect L hL
  let ρ : ℝ × ℝ → ℝ := fun p => 4 * C * ((g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2))
  have hρ : Measurable ρ := by
    have hmap : Measurable (fun p : ℝ × ℝ => ((⟨p.1, p.2⟩ : ℂ) : Sphere)) :=
      OnePoint.continuous_coe.measurable.comp Complex.measurableEquivRealProd.symm.measurable
    have hc : Continuous (fun p : ℝ × ℝ => 1 + ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2) :=
      continuous_const.add ((Complex.equivRealProdCLM.symm.continuous.norm).pow 2)
    exact measurable_const.mul ((hg.comp hmap).ennreal_toReal.div hc.measurable)
  have hρ₂ : MemLp ρ 2 (volume.restrict (Icc a b ×ˢ Icc c e)) :=
    ((global_spherical_weighted_density_memLp_realProd g hg henergy).const_mul
      (4 * C)).restrict _
  have hb (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc c e) :
      4 * ((L : ℝ) * (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal) ≤ ρ p := by
    have hh := mul_le_mul_of_nonneg_right
      (hLC _ (mk_mem_closedComplexRectangle hp.1 hp.2))
      (ENNReal.toReal_nonneg (a := g ((⟨p.1, p.2⟩ : ℂ) : Sphere)))
    dsimp [ρ]
    calc
      _ ≤ 4 * (C / (1 + ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2) *
          (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hbx' : ∀ᵐ y ∂volume.restrict (Icc c e), ∀ᵐ x ∂volume.restrict (Icc a b),
      |deriv (fun t => f (t, y)) x| ≤ ρ (x, y) := by
    filter_upwards [hbx, ae_restrict_mem measurableSet_Icc] with y hy hyI
    filter_upwards [hy, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact hx.trans (hb (x, y) ⟨hxI, hyI⟩)
  have hby' : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c e),
      |deriv (fun t => f (x, t)) y| ≤ ρ (x, y) := by
    filter_upwards [hby, ae_restrict_mem measurableSet_Icc] with x hx hxI
    filter_upwards [hx, ae_restrict_mem measurableSet_Icc] with y hy hyI
    exact hy.trans (hb (x, y) ⟨hxI, hyI⟩)
  obtain ⟨Gx, Gy, hGx, hGy, hx₂, hy₂, hbound, hweak⟩ :=
    exists_rectangle_weak_gradient hab.le hce.le hf₂ hρ hρ₂ hacx hacy hbx' hby'
  exact ⟨hf₂, Gx, Gy, hGx, hGy, hx₂, hy₂, hbound, hweak⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PlanarSobolevTransport ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem weakPartial_of_planar_identity
    {f G : ℝ × ℝ → ℝ} {a b c d : ℝ} (i : Fin 2) (v : ℝ × ℝ)
    (hv : euclideanPlaneCoordinates (EuclideanSpace.single i 1) = v)
    (hweak : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ ψ p) v) =
        -(∫p in Icc a b ×ˢ Icc c d, G p * ψ p)) :
    DeGiorgi.HasWeakPartialDeriv i (G ∘ euclideanPlaneCoordinates)
      (f ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)) := by
  intro φ hφ hs hsub
  let e := euclideanPlaneCoordinates
  change (∫x in e ⁻¹' (Ioo a b ×ˢ Ioo c d),
    f (e x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      -(∫x in e ⁻¹' (Ioo a b ×ˢ Ioo c d), G (e x) * φ x)
  change e (EuclideanSpace.single i 1) = v at hv
  let ψ : ℝ × ℝ → ℝ := φ ∘ e.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp e.symm.contDiff
  have hsψ : HasCompactSupport ψ := hs.comp_homeomorph e.symm.toHomeomorph
  have hsubψ : tsupport ψ ⊆ Ioo a b ×ˢ Ioo c d := by
    change tsupport (φ ∘ e.symm.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro p hp
    have hh := hsub hp
    change e (e.symm p) ∈ Ioo a b ×ˢ Ioo c d at hh
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh
  have hd (p : ℝ × ℝ) :
      (fderiv ℝ ψ p) v = (fderiv ℝ φ (e.symm p)) (EuclideanSpace.single i 1) := by
    rw [fderiv_comp p (hφ.differentiable (by simp)).differentiableAt e.symm.differentiableAt,
      e.symm.fderiv]
    change (fderiv ℝ φ (e.symm p)) (e.symm v) = _
    rw [← hv, ContinuousLinearEquiv.symm_apply_apply]
  have hp := hweak ψ hψ hsψ hsubψ
  rw [← rectangle_restrict_Ioo_eq_Icc] at hp
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' (Ioo a b ×ˢ Ioo c d)))
      (volume.restrict (Ioo a b ×ˢ Ioo c d)) :=
    euclideanPlaneCoordinates_measurePreserving.restrict_preimage
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  calc
    _ = ∫x in e ⁻¹' (Ioo a b ×ˢ Ioo c d), f (e x) * (fderiv ℝ ψ (e x)) v := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by simp only [hd,
        ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫p in Ioo a b ×ˢ Ioo c d, f p * (fderiv ℝ ψ p) v :=
      hmp.integral_comp e.toHomeomorph.measurableEmbedding
        (fun p => f p * (fderiv ℝ ψ p) v)
    _ = -(∫p in Ioo a b ×ˢ Ioo c d, G p * ψ p) := hp
    _ = _ := by
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding (fun p => G p * ψ p)]
      simp only [ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
theorem memW1p_of_rectangle_weak_gradient
    {f Gx Gy : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hx : MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hy : MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (1, 0)) =
        -(∫p in Icc a b ×ˢ Icc c d, Gx p * φ p) ∧
      (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (0, 1)) =
        -(∫p in Icc a b ×ˢ Icc c d, Gy p * φ p)) :
    DeGiorgi.MemW1p 2 (f ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)) := by
  have hmp := euclideanPlaneCoordinates_measurePreserving.restrict_preimage (s := Ioo a b ×ˢ Ioo c d)
    (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hf' : MemLp f 2 (volume.restrict (Ioo a b ×ˢ Ioo c d)) := by
    rwa [rectangle_restrict_Ioo_eq_Icc]
  have hx' : MemLp Gx 2 (volume.restrict (Ioo a b ×ˢ Ioo c d)) := by
    rwa [rectangle_restrict_Ioo_eq_Icc]
  have hy' : MemLp Gy 2 (volume.restrict (Ioo a b ×ˢ Ioo c d)) := by
    rwa [rectangle_restrict_Ioo_eq_Icc]
  refine ⟨hf'.comp_measurePreserving hmp, ?_⟩
  intro i
  fin_cases i
  · refine ⟨Gx ∘ euclideanPlaneCoordinates, hx'.comp_measurePreserving hmp, ?_⟩
    exact weakPartial_of_planar_identity 0 (1, 0) euclideanPlaneCoordinates_single_zero
      (fun φ hφ hs hsub => (hweak φ hφ hs hsub).1)
  · refine ⟨Gy ∘ euclideanPlaneCoordinates, hy'.comp_measurePreserving hmp, ?_⟩
    exact weakPartial_of_planar_identity 1 (0, 1) euclideanPlaneCoordinates_single_one
      (fun φ hφ hs hsub => (hweak φ hφ hs hsub).2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedSobolevTransport ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_bounded_rectangle_sobolev_witness
    {f Gx Gy r : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hx : MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hy : MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
    (hbound : ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d),
      |Gx p| ≤ r p ∧ |Gy p| ≤ r p)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (1, 0)) =
        -(∫p in Icc a b ×ˢ Icc c d, Gx p * φ p) ∧
      (∫p in Icc a b ×ˢ Icc c d, f p * (fderiv ℝ φ p) (0, 1)) =
        -(∫p in Icc a b ×ˢ Icc c d, Gy p * φ p)) :
    ∃H : DeGiorgi.MemW1pWitness 2 (f ∘ euclideanPlaneCoordinates)
        (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)),
      ∀i : Fin 2, ∀ᵐ x ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)),
        |H.weakGrad x i| ≤ r (euclideanPlaneCoordinates x) := by
  let W := Ioo a b ×ˢ Ioo c d
  have hmp := euclideanPlaneCoordinates_measurePreserving.restrict_preimage (s := W)
    (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hf' : MemLp f 2 (volume.restrict W) := by rwa [rectangle_restrict_Ioo_eq_Icc]
  have hx' : MemLp Gx 2 (volume.restrict W) := by rwa [rectangle_restrict_Ioo_eq_Icc]
  have hy' : MemLp Gy 2 (volume.restrict W) := by rwa [rectangle_restrict_Ioo_eq_Icc]
  have hb' : ∀ᵐ p ∂volume.restrict W, |Gx p| ≤ r p ∧ |Gy p| ≤ r p := by
    rwa [rectangle_restrict_Ioo_eq_Icc]
  let G : EuclideanPlane → EuclideanPlane := fun x =>
    WithLp.toLp 2 fun i => if i = 0 then Gx (euclideanPlaneCoordinates x)
      else Gy (euclideanPlaneCoordinates x)
  let H : DeGiorgi.MemW1pWitness 2 (f ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' W) := {
    memLp := hf'.comp_measurePreserving hmp
    weakGrad := G
    weakGrad_component_memLp := by
      intro i
      fin_cases i
      · exact hx'.comp_measurePreserving hmp
      · exact hy'.comp_measurePreserving hmp
    isWeakGrad := by
      intro i
      fin_cases i
      · exact weakPartial_of_planar_identity 0 (1, 0) euclideanPlaneCoordinates_single_zero
          (fun φ hφ hs hsub => (hweak φ hφ hs hsub).1)
      · exact weakPartial_of_planar_identity 1 (0, 1) euclideanPlaneCoordinates_single_one
          (fun φ hφ hs hsub => (hweak φ hφ hs hsub).2) }
  refine ⟨H, ?_⟩
  intro i
  have hb := hmp.quasiMeasurePreserving.ae hb'
  filter_upwards [hb] with x hx
  fin_cases i
  · exact hx.1
  · exact hx.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PotentialWeightedWitness ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_small_rectangle_sobolev_witness
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a < b) (hce : c < e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (hdiam : ∀x ∈ closedComplexRectangle a b c e,
      ∀y ∈ closedComplexRectangle a b c e, dist x y ≤ 1) :
    ∃H : DeGiorgi.MemW1pWitness 2
        ((fun p : ℝ × ℝ => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)) ∘ euclideanPlaneCoordinates)
        (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c e)),
      ∀i : Fin 2, ∀ᵐ x ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c e)),
        |H.weakGrad x i| ≤ 4 * (9 * C) *
          ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)) := by
  have hconv : Convex ℝ (closedComplexRectangle a b c e) :=
    ((convex_Icc a b).prod (convex_Icc c e)).linear_image
      Complex.equivRealProdCLM.symm.toLinearMap
  have hne : (closedComplexRectangle a b c e).Nonempty :=
    ⟨⟨a, c⟩, mk_mem_closedComplexRectangle ⟨le_rfl, hab.le⟩ ⟨le_rfl, hce.le⟩⟩
  obtain ⟨L, hL, hLC⟩ := finite_sphere_chart_lipschitz_on_small_convex hC hderiv hconv hne hdiam
  obtain ⟨hf, Gx, Gy, _, _, hx, hy, hb, hw⟩ :=
    potential_rectangle_weighted_weak_gradient d hdisj ν N u hu g hg henergy m hm hpath v hv
      hab hce hrect L hL (9 * C) hLC
  obtain ⟨H, hH⟩ := exists_bounded_rectangle_sobolev_witness hf hx hy hb hw
  exact ⟨H, hH⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalizedPartitionEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem partition_smooth_gradient_energy_on
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, MeasurableSet (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (G : ι → EuclideanPlane → ℝ)
    (hGm : ∀j, AEStronglyMeasurable (G j) (volume.restrict (W j)))
    (g : EuclideanPlane → ℝ)
    (hG : ∀j, ∀ᵐx ∂volume.restrict (W j), |G j x| ≤ g x)
    {w : EuclideanPlane → ℝ} (i : Fin 2) {ε : ℝ≥0∞}
    (herr : eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1) -
      ∑ᶠj, ρ.weight j x * G j x) 2 (volume.restrict Ω) < ε)
    (S : Set EuclideanPlane) (hS : S ⊆ Ω) :
    eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict S) ≤
      ε + eLpNorm g 2 (volume.restrict S) := by
  let P : EuclideanPlane → ℝ := fun x => ∑ᶠj, ρ.weight j x * G j x
  let D : EuclideanPlane → ℝ := fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)
  have hμ : volume.restrict S ≤ volume.restrict (Ω : Set EuclideanPlane) :=
    Measure.restrict_mono_set volume hS
  have hP : AEStronglyMeasurable P (volume.restrict S) :=
    (partition_component_aestronglyMeasurable ρ W hW hsub G hGm).mono_measure
      Measure.restrict_le_self
  have hnormP : eLpNorm P 2 (volume.restrict S) ≤ eLpNorm g 2 (volume.restrict S) := by
    apply eLpNorm_mono_ae_real
    exact (ae_mono hμ) (partition_component_bound ρ W hW hsub G g hG)
  calc
    _ = eLpNorm (fun x => (D x - P x) + P x) 2 (volume.restrict S) := by
      congr 1
      funext x
      exact (sub_add_cancel _ _).symm
    _ ≤ eLpNorm (fun x => D x - P x) 2 (volume.restrict S) +
        eLpNorm P 2 (volume.restrict S) := eLpNorm_add_le ((measurable_fderiv_apply_const ℝ w (EuclideanSpace.single i 1)).aestronglyMeasurable.sub hP) hP (by norm_num)
    _ ≤ ε + eLpNorm g 2 (volume.restrict S) := add_le_add
      ((eLpNorm_mono_measure _ hμ).trans herr.le) hnormP
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalizedPotentialSmoothing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_positive_partition_smoothing_with_local_energy
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (a b c e : ι → ℝ)
    (hab : ∀j, a j < b j) (hce : ∀j, c j < e j)
    (hrect : ∀j z, z ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
      (z : Sphere) ∈ d.physicalDomain)
    (hsub : ∀j, tsupport (ρ.weight j) ⊆
      euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j)))
    (hdiam : ∀j x, x ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
      ∀y ∈ closedComplexRectangle (a j) (b j) (c j) (e j), dist x y ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (S : Set EuclideanPlane) (hS : S ⊆ Ω)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let f : EuclideanPlane → ℝ :=
      (fun p : ℝ × ℝ => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)) ∘ euclideanPlaneCoordinates
    let W : ι → Set EuclideanPlane := fun j =>
      euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
    ∃w : EuclideanPlane → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧ (∀x ∈ Ω, w x ∈ Icc 0 1) ∧
      (∀x ∈ Ω, ∀r s : ℝ,
        (∀j, ρ.weight j x ≠ 0 → ∀y ∈ W j, f y ∈ Icc r s) → w x ∈ Icc r s) ∧
      ∀i : Fin 2,
        MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2))) 2 volume ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict S) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)))
              2 (volume.restrict S) := by
  let f : EuclideanPlane → ℝ :=
    (fun p : ℝ × ℝ => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)) ∘ euclideanPlaneCoordinates
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
  have hW (j : ι) : IsOpen (W j) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous
  have hlocal (j : ι) : ∃H : DeGiorgi.MemW1pWitness 2 f (W j),
      ∀i : Fin 2, ∀ᵐ x ∂volume.restrict (W j), |H.weakGrad x i| ≤ 4 * (9 * C) *
        ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)) :=
    potential_small_rectangle_sobolev_witness d hdisj ν N u hu g hg henergy m hm hpath v hv
      (hab j) (hce j) (hrect j) C hC hderiv (hdiam j)
  choose H hH using hlocal
  have hfunit (j : ι) (x : EuclideanPlane) (hx : x ∈ W j) : f x ∈ Icc 0 1 := by
    have hp : euclideanPlaneCoordinates x ∈ Ioo (a j) (b j) ×ˢ Ioo (c j) (e j) := hx
    have hphys := hrect j _ (mk_mem_closedComplexRectangle
      ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩)
    change v ((⟨(euclideanPlaneCoordinates x).1,
      (euclideanPlaneCoordinates x).2⟩ : ℂ) : Sphere) ∈ Icc 0 1
    rw [hv _ hphys]
    exact hu _
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  obtain ⟨w, hs, hunit, hinterval, herr⟩ :=
    exists_positive_partition_smoothing ρ W hW hsub f H hfunit δ hδ
  refine ⟨w, hs, hunit, hinterval, ?_⟩
  intro i
  have hdensity := (global_spherical_weighted_density_memLp_euclidean g hg henergy).const_mul
    (4 * (9 * C))
  have hEn := partition_smooth_gradient_energy ρ W (fun j => (hW j).measurableSet) hsub
    (fun j x => (H j).weakGrad x i)
    (fun j => (H j).weakGrad_component_memLp i |>.aestronglyMeasurable)
    (hdensity.restrict Ω) (fun j => hH j i) i ((herr i).trans_lt hsum)
  refine ⟨hEn.1, hEn.2.trans (add_le_add le_rfl
    (eLpNorm_mono_measure _ Measure.restrict_le_self)), ?_⟩
  exact partition_smooth_gradient_energy_on ρ W (fun j => (hW j).measurableSet) hsub
    (fun j x => (H j).weakGrad x i)
    (fun j => (H j).weakGrad_component_memLp i |>.aestronglyMeasurable)
    _ (fun j => hH j i) i ((herr i).trans_lt hsum) S hS
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientFinitePlane ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem quotient_injOn_physical_domain
    (d : PathCodeData X Sphere) (π : Sphere → X)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val) :
    InjOn π d.physicalDomain := by
  intro x hx y hy hxy
  have h : d.domainEquiv ⟨x, hx⟩ = d.domainEquiv ⟨y, hy⟩ := by
    apply Subtype.ext
    simpa only [he] using hxy
  exact congrArg Subtype.val (d.domainEquiv.injective h)
theorem quotient_finite_plane_mapsTo
    (d : PathCodeData X Sphere) (π : Sphere → X)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hinf : OnePoint.infty ∈ d.physicalDomain) :
    MapsTo (π ∘ planeSphere) (physicalPlaneDomain d.physicalDomain)
      (d.quotientDomain \ {π OnePoint.infty}) := by
  intro x hx
  have hp : planeSphere x ∈ d.physicalDomain := hx
  constructor
  · change π (planeSphere x) ∈ d.quotientDomain
    rw [← he ⟨planeSphere x, hp⟩]
    exact (d.domainEquiv ⟨planeSphere x, hp⟩).property
  · intro hh
    have heq := quotient_injOn_physical_domain d π he hp hinf hh
    exact OnePoint.coe_ne_infty (complexPlaneCoordinates x) heq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PositiveLocalAverages ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MeasurableSpace X]
theorem integral_mem_Icc_of_ae
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X → ℝ)
    (hu : Integrable u μ) {a b : ℝ} (hab : ∀ᵐ y ∂μ, u y ∈ Icc a b) :
    (∫y, u y ∂μ) ∈ Icc a b := by
  constructor
  · have h := integral_mono_ae (integrable_const a) hu (hab.mono fun _ h => h.1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono_ae hu (integrable_const b) (hab.mono fun _ h => h.2)
    simpa only [integral_const, probReal_univ, one_smul] using h
variable [TopologicalSpace X]
public def LocalAverageSupport (G : Set X) (μ : X → Measure X) (s : X) : Prop :=
  ∀V ∈ 𝓝 s, ∀ᶠ x in 𝓝[G] s, ∀ᵐ y ∂μ x, y ∈ G ∩ V
theorem local_average_eventual_bounds
    (G : Set X) (μ : X → Measure X) [∀x, IsProbabilityMeasure (μ x)]
    (u : X → ℝ) (hu : ∀x, Integrable u (μ x)) {s : X}
    (hs : LocalAverageSupport G μ s) {a b : ℝ}
    (hab : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc a b) :
    ∀ᶠ x in 𝓝[G] s, (∫y, u y ∂μ x) ∈ Icc a b := by
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hab
  filter_upwards [hs V hV] with x hx
  exact integral_mem_Icc_of_ae (μ x) u (hu x) (hx.mono fun y hy => hsub ⟨hy.2, hy.1⟩)
theorem local_average_tendsto
    (G : Set X) (μ : X → Measure X) [∀x, IsProbabilityMeasure (μ x)]
    (u : X → ℝ) (hu : ∀x, Integrable u (μ x)) {s : X} {c : ℝ}
    (hs : LocalAverageSupport G μ s) (hc : Tendsto u (𝓝[G] s) (𝓝 c)) :
    Tendsto (fun x => ∫y, u y ∂μ x) (𝓝[G] s) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc (c - ε / 2) (c + ε / 2) := by
    filter_upwards [(Metric.tendsto_nhds.mp hc) (ε / 2) (half_pos hε)] with y hy
    rw [Real.dist_eq] at hy
    have ha := abs_lt.mp hy
    constructor <;> linarith
  filter_upwards [local_average_eventual_bounds G μ u hu hs he] with x hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]
theorem local_average_band_inclusion
    (G : Set X) (μ : X → Measure X) [∀x, IsProbabilityMeasure (μ x)]
    (u : X → ℝ) (hu : ∀x, Integrable u (μ x))
    (hb : ∀x, u x ∈ Icc 0 1) {s : X} (hGs : s ∈ closure G)
    (hs : LocalAverageSupport G μ s) :
    liminf u (𝓝[G] s) ≤ liminf (fun x => ∫y, u y ∂μ x) (𝓝[G] s) ∧
    limsup (fun x => ∫y, u y ∂μ x) (𝓝[G] s) ≤ limsup u (𝓝[G] s) := by
  let : NeBot (𝓝[G] s) := mem_closure_iff_nhdsWithin_neBot.mp hGs
  let v : X → ℝ := fun x => ∫y, u y ∂μ x
  have hv (x : X) : v x ∈ Icc 0 1 :=
    integral_mem_Icc_of_ae (μ x) u (hu x) (Eventually.of_forall hb)
  have hul : IsBoundedUnder (· ≥ ·) (𝓝[G] s) u :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x => (hb x).1)
  have huu : IsBoundedUnder (· ≤ ·) (𝓝[G] s) u :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (hb x).2)
  have hvl : IsBoundedUnder (· ≥ ·) (𝓝[G] s) v :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x => (hv x).1)
  have hvu : IsBoundedUnder (· ≤ ·) (𝓝[G] s) v :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (hv x).2)
  constructor
  · apply (le_liminf_iff' hvu.isCoboundedUnder_ge hvl).2
    intro a ha
    have he : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc a 1 := by
      filter_upwards [eventually_lt_of_lt_liminf ha hul] with y hy
      exact ⟨hy.le, (hb y).2⟩
    exact (local_average_eventual_bounds G μ u hu hs he).mono fun _ h => h.1
  · apply (limsup_le_iff' hvl.isCoboundedUnder_le hvu).2
    intro b hb'
    have he : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc 0 b := by
      filter_upwards [eventually_lt_of_limsup_lt hb' huu] with y hy
      exact ⟨(hb y).1, hy.le⟩
    exact (local_average_eventual_bounds G μ u hu hs he).mono fun _ h => h.2
theorem local_average_band_bound
    (G : Set X) (μ : X → Measure X) [∀x, IsProbabilityMeasure (μ x)]
    (u : X → ℝ) (hu : ∀x, Integrable u (μ x))
    (hb : ∀x, u x ∈ Icc 0 1) {s : X} (hGs : s ∈ closure G)
    (hs : LocalAverageSupport G μ s) (a : ℝ≥0∞)
    (ha : ENNReal.ofReal (limsup u (𝓝[G] s) - liminf u (𝓝[G] s)) ≤ a) :
    ENNReal.ofReal (limsup (fun x => ∫y, u y ∂μ x) (𝓝[G] s) -
      liminf (fun x => ∫y, u y ∂μ x) (𝓝[G] s)) ≤ a := by
  obtain ⟨hl, hr⟩ := local_average_band_inclusion G μ u hu hb hGs hs
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub hr hl)).trans ha
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PatchBandPreservation ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X ι : Type*}
section Topological
variable [TopologicalSpace X]
public def LocalPatchSupport (G : Set X) (w : ι → X → ℝ) (W : ι → Set X) (s : X) : Prop :=
  ∀V ∈ 𝓝 s, ∀ᶠ x in 𝓝[G] s, ∀i, w i x ≠ 0 → W i ⊆ G ∩ V
theorem positive_patch_eventual_bounds
    (G : Set X) (w v : ι → X → ℝ) (W : ι → Set X) (u : X → ℝ)
    (hw : ∀i x, 0 ≤ w i x) (hsum : ∀x ∈ G, ∑ᶠ i, w i x = 1)
    (hav : ∀i x, x ∈ G → w i x ≠ 0 → ∀a b : ℝ,
      (∀y ∈ W i, u y ∈ Icc a b) → v i x ∈ Icc a b)
    {s : X} (hs : LocalPatchSupport G w W s) {a b : ℝ}
    (hab : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc a b) :
    ∀ᶠ x in 𝓝[G] s, (∑ᶠ i, w i x * v i x) ∈ Icc a b := by
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hab
  filter_upwards [self_mem_nhdsWithin, hs V hV] with x hx hpatch
  simpa only [smul_eq_mul] using (convex_Icc a b).finsum_mem
    (fun i => hw i x) (hsum x hx) (fun i hi => hav i x hx hi a b
      (fun y hy => hsub ⟨(hpatch i hi hy).2, (hpatch i hi hy).1⟩))
theorem band_inclusion_of_eventual_interval_preservation
    (G : Set X) (u v : X → ℝ) {s : X} (hGs : s ∈ closure G)
    (hb : ∀x, u x ∈ Icc 0 1)
    (htransfer : ∀a b : ℝ, (∀ᶠ y in 𝓝[G] s, u y ∈ Icc a b) →
      ∀ᶠ x in 𝓝[G] s, v x ∈ Icc a b) :
    liminf u (𝓝[G] s) ≤ liminf v (𝓝[G] s) ∧
      limsup v (𝓝[G] s) ≤ limsup u (𝓝[G] s) := by
  let : NeBot (𝓝[G] s) := mem_closure_iff_nhdsWithin_neBot.mp hGs
  have hv := htransfer 0 1 (Eventually.of_forall hb)
  have hul : IsBoundedUnder (· ≥ ·) (𝓝[G] s) u :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x => (hb x).1)
  have huu : IsBoundedUnder (· ≤ ·) (𝓝[G] s) u :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (hb x).2)
  have hvl : IsBoundedUnder (· ≥ ·) (𝓝[G] s) v :=
    isBoundedUnder_of_eventually_ge (hv.mono fun _ h => h.1)
  have hvu : IsBoundedUnder (· ≤ ·) (𝓝[G] s) v :=
    isBoundedUnder_of_eventually_le (hv.mono fun _ h => h.2)
  constructor
  · apply (le_liminf_iff' hvu.isCoboundedUnder_ge hvl).2
    intro a ha
    have he : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc a 1 := by
      filter_upwards [eventually_lt_of_lt_liminf ha hul] with y hy
      exact ⟨hy.le, (hb y).2⟩
    exact (htransfer a 1 he).mono fun _ h => h.1
  · apply (limsup_le_iff' hvl.isCoboundedUnder_le hvu).2
    intro b hb'
    have he : ∀ᶠ y in 𝓝[G] s, u y ∈ Icc 0 b := by
      filter_upwards [eventually_lt_of_limsup_lt hb' huu] with y hy
      exact ⟨(hb y).1, hy.le⟩
    exact (htransfer 0 b he).mono fun _ h => h.2
theorem positive_patch_band_inclusion
    (G : Set X) (w v : ι → X → ℝ) (W : ι → Set X) (u : X → ℝ)
    (hw : ∀i x, 0 ≤ w i x) (hsum : ∀x ∈ G, ∑ᶠ i, w i x = 1)
    (hav : ∀i x, x ∈ G → w i x ≠ 0 → ∀a b : ℝ,
      (∀y ∈ W i, u y ∈ Icc a b) → v i x ∈ Icc a b)
    {s : X} (hGs : s ∈ closure G) (hb : ∀x, u x ∈ Icc 0 1)
    (hs : LocalPatchSupport G w W s) :
    liminf u (𝓝[G] s) ≤ liminf (fun x => ∑ᶠ i, w i x * v i x) (𝓝[G] s) ∧
      limsup (fun x => ∑ᶠ i, w i x * v i x) (𝓝[G] s) ≤ limsup u (𝓝[G] s) :=
  band_inclusion_of_eventual_interval_preservation G u _ hGs hb
    (fun _ _ => positive_patch_eventual_bounds G w v W u hw hsum hav hs)
end Topological
section Metric
variable [MetricSpace X]
theorem localPatchSupport_of_tendsto_radius
    (G : Set X) (w : ι → X → ℝ) (W : ι → Set X) (r : X → ℝ) {s : X}
    (hr : Tendsto r (𝓝[G] s) (𝓝 0))
    (hW : ∀x ∈ G, ∀i, w i x ≠ 0 → ∀y ∈ W i, y ∈ G ∧ dist y x ≤ r x) :
    LocalPatchSupport G w W s := by
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hr' := (tendsto_order.mp hr).2 (ε / 2) (half_pos hε)
  have hx' : ∀ᶠ x in 𝓝[G] s, dist x s < ε / 2 :=
    nhdsWithin_le_nhds (ball_mem_nhds s (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hr', hx'] with x hx hrx hxs i hi y hy
  obtain ⟨hyG, hyx⟩ := hW x hx i hi y hy
  refine ⟨hyG, hball ?_⟩
  change dist y s < ε
  linarith [dist_triangle y x s]
theorem localPatchSupport_of_dust_distance
    (G B : Set X) (w : ι → X → ℝ) (W : ι → Set X) {C : ℝ} {s : X}
    (hs : s ∈ B)
    (hW : ∀x ∈ G, ∀i, w i x ≠ 0 → ∀y ∈ W i,
      y ∈ G ∧ dist y x ≤ C * infDist x B) : LocalPatchSupport G w W s := by
  apply localPatchSupport_of_tendsto_radius G w W (fun x => C * infDist x B) _ hW
  have h : Tendsto (fun x => infDist x B) (𝓝[G] s) (𝓝 (infDist s B)) :=
    ((continuous_infDist_pt B).tendsto s).mono_left nhdsWithin_le_nhds
  simpa only [infDist_zero_of_mem hs, mul_zero] using tendsto_const_nhds.mul h
end Metric
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientSamplingBands ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X ι : Type*} [MetricSpace X]
theorem quotient_sampling_eventual_bounds
    (Ω : Set EuclideanPlane) (U B : Set X) (q : EuclideanPlane → X)
    (weight : ι → EuclideanPlane → ℝ) (W : ι → Set EuclideanPlane)
    (u v : X → ℝ) (w : EuclideanPlane → ℝ)
    (hq : MapsTo q Ω U) (hcover : U ⊆ q '' Ω)
    (hvalue : ∀x ∈ Ω, v (q x) = w x)
    (hW : ∀j, W j ⊆ Ω)
    (hclose : ∀x ∈ Ω, ∀j, weight j x ≠ 0 → ∀y ∈ W j,
      dist (q y) (q x) ≤ infDist (q x) B)
    (hpreserve : ∀x ∈ Ω, ∀a b : ℝ,
      (∀j, weight j x ≠ 0 → ∀y ∈ W j, u (q y) ∈ Icc a b) → w x ∈ Icc a b)
    {s : X} (hs : s ∈ B) {a b : ℝ}
    (hu : ∀ᶠ y in 𝓝[U] s, u y ∈ Icc a b) :
    ∀ᶠ y in 𝓝[U] s, v y ∈ Icc a b := by
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hnear : ∀ᶠ z in 𝓝[U] s, dist z s < ε / 2 :=
    nhdsWithin_le_nhds (ball_mem_nhds s (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hnear] with z hz hzs
  obtain ⟨x, hx, rfl⟩ := hcover hz
  rw [hvalue x hx]
  apply hpreserve x hx a b
  intro j hj y hy
  apply hVU
  refine ⟨hball ?_, hq (hW j hy)⟩
  change dist (q y) s < ε
  have hdist := hclose x hx j hj y hy
  have hi : infDist (q x) B ≤ dist (q x) s := infDist_le_dist_of_mem hs
  linarith [dist_triangle (q y) (q x) s]
theorem quotient_sampling_band_inclusion
    (Ω : Set EuclideanPlane) (U B : Set X) (q : EuclideanPlane → X)
    (weight : ι → EuclideanPlane → ℝ) (W : ι → Set EuclideanPlane)
    (u v : X → ℝ) (w : EuclideanPlane → ℝ)
    (hq : MapsTo q Ω U) (hcover : U ⊆ q '' Ω)
    (hvalue : ∀x ∈ Ω, v (q x) = w x)
    (hW : ∀j, W j ⊆ Ω)
    (hclose : ∀x ∈ Ω, ∀j, weight j x ≠ 0 → ∀y ∈ W j,
      dist (q y) (q x) ≤ infDist (q x) B)
    (hpreserve : ∀x ∈ Ω, ∀a b : ℝ,
      (∀j, weight j x ≠ 0 → ∀y ∈ W j, u (q y) ∈ Icc a b) → w x ∈ Icc a b)
    (hu : ∀x, u x ∈ Icc 0 1) {s : X} (hs : s ∈ B) (hUs : s ∈ closure U) :
    liminf u (𝓝[U] s) ≤ liminf v (𝓝[U] s) ∧
      limsup v (𝓝[U] s) ≤ limsup u (𝓝[U] s) := by
  apply band_inclusion_of_eventual_interval_preservation U u v hUs hu
  intro a b hab
  exact quotient_sampling_eventual_bounds Ω U B q weight W u v w
    hq hcover hvalue hW hclose hpreserve hs hab
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalPartitionBands ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem physical_partition_band_inclusion
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hinf : OnePoint.infty ∈ d.physicalDomain) (hinfB : π OnePoint.infty ∉ d.dust)
    {ι : Type*} (ρ : OpenPlanePartition (physicalPlaneOpens d.physicalDomain hG) ι)
    (a b c e : ι → ℝ)
    (hphys : ∀j z, z ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
      (z : Sphere) ∈ d.physicalDomain)
    (hsub : ∀j, tsupport (ρ.weight j) ⊆
      euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j)))
    (hpair : ∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) →
      ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)),
        dist (π (planeSphere y)) (π (planeSphere x)) ≤ Metric.infDist (π (planeSphere x)) d.dust)
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1) (w : EuclideanPlane → ℝ)
    (hinter : ∀x ∈ physicalPlaneDomain d.physicalDomain, ∀r s : ℝ,
      (∀j, ρ.weight j x ≠ 0 → ∀y ∈
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j)),
        u (π (planeSphere y)) ∈ Icc r s) → w x ∈ Icc r s) :
    ∀s ∈ d.dust, s ∈ closure d.quotientDomain →
      liminf u (𝓝[d.quotientDomain] s) ≤
        liminf (quotientPlaneRepresentative d w) (𝓝[d.quotientDomain] s) ∧
      limsup (quotientPlaneRepresentative d w) (𝓝[d.quotientDomain] s) ≤
        limsup u (𝓝[d.quotientDomain] s) := by
  let Ω := physicalPlaneOpens d.physicalDomain hG
  let q : EuclideanPlane → X := π ∘ planeSphere
  intro s hs hscl
  have hsne : s ≠ π OnePoint.infty := by
    intro heq
    exact hinfB (heq ▸ hs)
  let U := d.quotientDomain \ {π OnePoint.infty}
  have hnhds : 𝓝[U] s = 𝓝[d.quotientDomain] s :=
    hsne.nhdsWithin_sdiff_singleton d.quotientDomain
  have hsclU : s ∈ closure U := by
    rw [mem_closure_iff_nhdsWithin_neBot, hnhds]
    exact mem_closure_iff_nhdsWithin_neBot.mp hscl
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
  have hclosed (j : ι) : W j ⊆
      euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) := by
    intro x hx
    exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hWO (j : ι) : W j ⊆ Ω := by
    intro x hx
    exact hphys j _ (mk_mem_closedComplexRectangle (hclosed j hx).1 (hclosed j hx).2)
  have hbound := quotient_sampling_band_inclusion (Ω : Set EuclideanPlane) U d.dust q
    ρ.weight W u (quotientPlaneRepresentative d w) w
    (quotient_finite_plane_mapsTo d π he hinf) (quotient_finite_plane_covers d π he)
    (fun x hx => quotientPlaneRepresentative_plane d w π he hx) hWO
    (by
      intro x hx j hj y hy
      exact hpair j x (hclosed j (hsub j (subset_tsupport (ρ.weight j) hj))) y (hclosed j hy))
    hinter hu hs hsclU
  simpa only [hnhds] using hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialGlobalSmoothing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_positive_partition_smoothing_with_energy
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (a b c e : ι → ℝ)
    (hab : ∀j, a j < b j) (hce : ∀j, c j < e j)
    (hrect : ∀j z, z ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
      (z : Sphere) ∈ d.physicalDomain)
    (hsub : ∀j, tsupport (ρ.weight j) ⊆
      euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j)))
    (hdiam : ∀j x, x ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
      ∀y ∈ closedComplexRectangle (a j) (b j) (c j) (e j), dist x y ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let f : EuclideanPlane → ℝ :=
      (fun p : ℝ × ℝ => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)) ∘ euclideanPlaneCoordinates
    let W : ι → Set EuclideanPlane := fun j =>
      euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
    ∃w : EuclideanPlane → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧ (∀x ∈ Ω, w x ∈ Icc 0 1) ∧
      (∀x ∈ Ω, ∀r s : ℝ,
        (∀j, ρ.weight j x ≠ 0 → ∀y ∈ W j, f y ∈ Icc r s) → w x ∈ Icc r s) ∧
      ∀i : Fin 2,
        MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2))) 2 volume := by
  let f : EuclideanPlane → ℝ :=
    (fun p : ℝ × ℝ => v ((⟨p.1, p.2⟩ : ℂ) : Sphere)) ∘ euclideanPlaneCoordinates
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
  have hW (j : ι) : IsOpen (W j) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous
  have hlocal (j : ι) : ∃H : DeGiorgi.MemW1pWitness 2 f (W j),
      ∀i : Fin 2, ∀ᵐ x ∂volume.restrict (W j), |H.weakGrad x i| ≤ 4 * (9 * C) *
        ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)) :=
    potential_small_rectangle_sobolev_witness d hdisj ν N u hu g hg henergy m hm hpath v hv
      (hab j) (hce j) (hrect j) C hC hderiv (hdiam j)
  choose H hH using hlocal
  have hfunit (j : ι) (x : EuclideanPlane) (hx : x ∈ W j) : f x ∈ Icc 0 1 := by
    have hp : euclideanPlaneCoordinates x ∈ Ioo (a j) (b j) ×ˢ Ioo (c j) (e j) := hx
    have hphys := hrect j _ (mk_mem_closedComplexRectangle
      ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩)
    change v ((⟨(euclideanPlaneCoordinates x).1,
      (euclideanPlaneCoordinates x).2⟩ : ℂ) : Sphere) ∈ Icc 0 1
    rw [hv _ hphys]
    exact hu _
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  obtain ⟨w, hs, hunit, hinterval, herr⟩ :=
    exists_positive_partition_smoothing ρ W hW hsub f H hfunit δ hδ
  refine ⟨w, hs, hunit, hinterval, ?_⟩
  intro i
  have hdensity := (global_spherical_weighted_density_memLp_euclidean g hg henergy).const_mul
    (4 * (9 * C))
  have hEn := partition_smooth_gradient_energy ρ W (fun j => (hW j).measurableSet) hsub
    (fun j x => (H j).weakGrad x i)
    (fun j => (H j).weakGrad_component_memLp i |>.aestronglyMeasurable)
    (hdensity.restrict Ω) (fun j => hH j i) i ((herr i).trans_lt hsum)
  exact ⟨hEn.1, hEn.2.trans (add_le_add le_rfl
    (eLpNorm_mono_measure _ Measure.restrict_le_self))⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialPhysicalSmoothing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_physical_smoothing
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hinf : OnePoint.infty ∈ d.physicalDomain) (hinfB : π OnePoint.infty ∉ d.dust)
    (hB : IsClosed d.dust) (hne : d.dust.Nonempty)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let Ω := physicalPlaneOpens d.physicalDomain hG
    ∃w : EuclideanPlane → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧ (∀x ∈ Ω, w x ∈ Icc 0 1) ∧
      (∀i : Fin 2,
        MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2))) 2 volume) ∧
      ∀s ∈ d.dust, s ∈ closure d.quotientDomain →
        liminf u (𝓝[d.quotientDomain] s) ≤
          liminf (quotientPlaneRepresentative d w) (𝓝[d.quotientDomain] s) ∧
        limsup (quotientPlaneRepresentative d w) (𝓝[d.quotientDomain] s) ≤
          limsup u (𝓝[d.quotientDomain] s) := by
  let Ω := physicalPlaneOpens d.physicalDomain hG
  let q : EuclideanPlane → X := π ∘ planeSphere
  obtain ⟨ι, hι, ρ, a, b, c, e, hlt, hphys, hsub, hpair, hdiam⟩ :=
    exists_physical_sampling_partition d hG hdisj π hπ he hB hne
  let : Countable ι := hι
  have hv : ∀y (hy : y ∈ d.physicalDomain),
      (u ∘ π) y = u (d.domainEquiv ⟨y, hy⟩).val := by
    intro y hy
    rw [he]
    rfl
  obtain ⟨w, hw, hunit, hinter, henergyw⟩ :=
    potential_positive_partition_smoothing_with_energy d hdisj ν N u hu g hg henergy
      m hm hpath (u ∘ π) hv ρ a b c e (fun j => (hlt j).1) (fun j => (hlt j).2)
      hphys hsub hdiam C hC hderiv hε
  refine ⟨w, hw, hunit, henergyw, ?_⟩
  intro s hs hscl
  have hsne : s ≠ π OnePoint.infty := by
    intro heq
    exact hinfB (heq ▸ hs)
  let U := d.quotientDomain \ {π OnePoint.infty}
  have hnhds : 𝓝[U] s = 𝓝[d.quotientDomain] s :=
    hsne.nhdsWithin_sdiff_singleton d.quotientDomain
  have hsclU : s ∈ closure U := by
    rw [mem_closure_iff_nhdsWithin_neBot, hnhds]
    exact mem_closure_iff_nhdsWithin_neBot.mp hscl
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
  have hclosed (j : ι) : W j ⊆
      euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) := by
    intro x hx
    exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hWO (j : ι) : W j ⊆ Ω := by
    intro x hx
    exact hphys j _ (mk_mem_closedComplexRectangle (hclosed j hx).1 (hclosed j hx).2)
  have hbound := quotient_sampling_band_inclusion (Ω : Set EuclideanPlane) U d.dust q
    ρ.weight W u (quotientPlaneRepresentative d w) w
    (quotient_finite_plane_mapsTo d π he hinf) (quotient_finite_plane_covers d π he)
    (fun x hx => quotientPlaneRepresentative_plane d w π he hx) hWO
    (by
      intro x hx j hj y hy
      exact hpair j x (hclosed j (hsub j (subset_tsupport (ρ.weight j) hj))) y (hclosed j hy))
    hinter hu hs hsclU
  simpa only [hnhds] using hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RefinedShrinkingRectanglePartition ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_small_shrinking_partition_refining_neighborhoods
    {X : Type*} [MetricSpace X] (Ω : TopologicalSpace.Opens EuclideanPlane)
    (q : EuclideanPlane → X) (hq : ContinuousOn q Ω)
    (B : Set X) (hB : IsClosed B) (hne : B.Nonempty) (hqB : ∀x ∈ Ω, q x ∉ B)
    (N : Ω → Set EuclideanPlane) (hN : ∀x, IsOpen (N x)) (hxN : ∀x : Ω, x.val ∈ N x) :
    ∃ (ι : Type) (_ : Countable ι) (ρ : OpenPlanePartition Ω ι) (center : ι → Ω)
      (a b c d : ι → ℝ),
      (∀j, a j < b j ∧ c j < d j) ∧
      (∀j, euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) ⊆ Ω ∩ N (center j)) ∧
      (∀j, tsupport (ρ.weight j) ⊆
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j))) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)),
          dist (q y) (q x) ≤ Metric.infDist (q x) B) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)),
          dist (⟨x 0, x 1⟩ : ℂ) (⟨y 0, y 1⟩ : ℂ) ≤ 1) := by
  choose a b c d hab hcd hpoint hrect hpair hdiam using
    fun x : Ω => exists_small_closed_coordinate_rectangle_with_diameter
      (Ω.isOpen.inter (hN x)) q (hq.mono inter_subset_left) B hB hne
      (show x.val ∈ (Ω : Set EuclideanPlane) ∩ N x from ⟨x.property, hxN x⟩)
      (hqB x x.property)
  let U : Ω → Set Ω := fun x => (fun y : Ω => euclideanPlaneCoordinates y) ⁻¹'
    (Ioo (a x) (b x) ×ˢ Ioo (c x) (d x))
  have hU (x : Ω) : U x ∈ 𝓝 x := by
    apply IsOpen.mem_nhds
    · exact (isOpen_Ioo.prod isOpen_Ioo).preimage
        (euclideanPlaneCoordinates.continuous.comp continuous_subtype_val)
    · exact hpoint x
  obtain ⟨ι, hι, ρ, center, hsub⟩ := exists_openPlanePartition Ω U hU
  refine ⟨ι, hι, ρ, center, a ∘ center, b ∘ center, c ∘ center, d ∘ center,
    fun j => ⟨hab (center j), hcd (center j)⟩, fun j => hrect (center j), ?_, ?_, ?_⟩
  · intro j x hx
    obtain ⟨y, hy, rfl⟩ := hsub j hx
    exact hy
  · intro j x hx y hy
    exact hpair (center j) y hy x hx
  · intro j x hx y hy
    exact hdiam (center j) x hx y hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RefinedPhysicalSampling ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem exists_refined_physical_sampling_partition
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → X) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hne : d.dust.Nonempty)
    (N : physicalPlaneOpens d.physicalDomain hG → Set EuclideanPlane)
    (hN : ∀x, IsOpen (N x)) (hxN : ∀x, x.val ∈ N x) :
    ∃ (ι : Type) (_ : Countable ι)
      (ρ : OpenPlanePartition (physicalPlaneOpens d.physicalDomain hG) ι)
      (center : ι → physicalPlaneOpens d.physicalDomain hG) (a b c e : ι → ℝ),
      (∀j, a j < b j ∧ c j < e j) ∧
      (∀j z, z ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
        (z : Sphere) ∈ d.physicalDomain) ∧
      (∀j, tsupport (ρ.weight j) ⊆
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)),
          dist (π (planeSphere y)) (π (planeSphere x)) ≤ Metric.infDist (π (planeSphere x)) d.dust) ∧
      (∀j x, x ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
        ∀y ∈ closedComplexRectangle (a j) (b j) (c j) (e j), dist x y ≤ 1) ∧
      (∀j, euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) ⊆ N (center j)) := by
  let Ω := physicalPlaneOpens d.physicalDomain hG
  let q : EuclideanPlane → X := π ∘ planeSphere
  have hq : ContinuousOn q Ω := (hπ.comp continuous_planeSphere).continuousOn
  have havoid (x : EuclideanPlane) (hx : x ∈ Ω) : q x ∉ d.dust := by
    have hp : planeSphere x ∈ d.physicalDomain := hx
    have hu : q x ∈ d.quotientDomain := by
      change π (planeSphere x) ∈ d.quotientDomain
      rw [← he ⟨planeSphere x, hp⟩]
      exact (d.domainEquiv ⟨planeSphere x, hp⟩).property
    exact fun hb => Set.disjoint_left.mp hdisj hu hb
  obtain ⟨ι, hι, ρ, center, a, b, c, e, hlt, hrect, hsub, hpair, hdiam⟩ :=
    exists_small_shrinking_partition_refining_neighborhoods Ω q hq d.dust hB hne havoid N hN hxN
  refine ⟨ι, hι, ρ, center, a, b, c, e, hlt, ?_, hsub, hpair, ?_, ?_⟩
  · intro j
    exact physical_closed_rectangle_of_coordinate_subset ((hrect j).trans inter_subset_left)
  · intro j
    exact complex_rectangle_diameter_of_coordinate_diameter (hdiam j)
  · intro j
    exact (hrect j).trans inter_subset_right
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlateauNeighborhoods ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
public def plateauNeighborhood (A V : Set EuclideanPlane) (x : EuclideanPlane) : Set EuclideanPlane := by
  classical
  exact if x ∈ A then V else Aᶜ
theorem isOpen_plateauNeighborhood {A V : Set EuclideanPlane}
    (hA : IsClosed A) (hV : IsOpen V) (x : EuclideanPlane) :
    IsOpen (plateauNeighborhood A V x) := by
  by_cases hx : x ∈ A
  · simpa only [plateauNeighborhood, if_pos hx] using hV
  · simpa only [plateauNeighborhood, if_neg hx] using hA.isOpen_compl
theorem self_mem_plateauNeighborhood {A V : Set EuclideanPlane}
    (hAV : A ⊆ V) (x : EuclideanPlane) : x ∈ plateauNeighborhood A V x := by
  by_cases hx : x ∈ A
  · simpa only [plateauNeighborhood, if_pos hx] using hAV hx
  · simpa only [plateauNeighborhood, if_neg hx, mem_compl_iff] using hx
theorem plateauNeighborhood_subset_of_meets {A V : Set EuclideanPlane} {x y : EuclideanPlane}
    (hy : y ∈ plateauNeighborhood A V x) (hyA : y ∈ A) :
    plateauNeighborhood A V x ⊆ V := by
  by_cases hx : x ∈ A
  · simp only [plateauNeighborhood, if_pos hx, subset_refl]
  · have hn : y ∉ A := by simpa only [plateauNeighborhood, if_neg hx, mem_compl_iff] using hy
    exact (hn hyA).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionPlateaus ===
section
open Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem partition_samples_within_plateau
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (center : ι → EuclideanPlane) (A V : Set EuclideanPlane)
    (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (hW : ∀j, W j ⊆ plateauNeighborhood A V (center j)) :
    ∀x ∈ A, ∀j, ρ.weight j x ≠ 0 → W j ⊆ V := by
  intro x hx j hj
  have hxW := hsub j (subset_tsupport (ρ.weight j) hj)
  exact (hW j).trans (plateauNeighborhood_subset_of_meets (hW j hxW) hx)
theorem interval_smoothing_eq_on_plateau
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (f w : EuclideanPlane → ℝ) (A V : Set EuclideanPlane) (c : ℝ)
    (hA : A ⊆ Ω) (hf : ∀x ∈ V, f x = c)
    (hpatch : ∀x ∈ A, ∀j, ρ.weight j x ≠ 0 → W j ⊆ V)
    (hinterval : ∀x ∈ Ω, ∀r s : ℝ,
      (∀j, ρ.weight j x ≠ 0 → ∀y ∈ W j, f y ∈ Icc r s) → w x ∈ Icc r s) :
    ∀x ∈ A, w x = c := by
  intro x hx
  have hh := hinterval x (hA hx) c c (by
    intro j hj y hy
    rw [hf y (hpatch x hx j hj hy)]
    exact ⟨le_rfl, le_rfl⟩)
  exact le_antisymm hh.2 hh.1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RelativePlateauNeighborhoods ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
public def relativePlateauNeighborhood (D A V : Set EuclideanPlane)
    (x : EuclideanPlane) : Set EuclideanPlane := by
  classical
  exact if x ∈ A then V else D \ A
theorem isOpen_relativePlateauNeighborhood {D A V : Set EuclideanPlane}
    (hA : IsOpen (D \ A)) (hV : IsOpen V) (x : EuclideanPlane) :
    IsOpen (relativePlateauNeighborhood D A V x) := by
  by_cases hx : x ∈ A
  · simpa only [relativePlateauNeighborhood, if_pos hx] using hV
  · simpa only [relativePlateauNeighborhood, if_neg hx] using hA
theorem self_mem_relativePlateauNeighborhood {D A V : Set EuclideanPlane}
    (hAV : A ⊆ V) {x : EuclideanPlane} (hxD : x ∈ D) :
    x ∈ relativePlateauNeighborhood D A V x := by
  by_cases hx : x ∈ A
  · simpa only [relativePlateauNeighborhood, if_pos hx] using hAV hx
  · simpa only [relativePlateauNeighborhood, if_neg hx] using (show x ∈ D \ A from ⟨hxD, hx⟩)
theorem relativePlateauNeighborhood_subset_of_meets
    {D A V : Set EuclideanPlane} {x y : EuclideanPlane}
    (hy : y ∈ relativePlateauNeighborhood D A V x) (hyA : y ∈ A) :
    relativePlateauNeighborhood D A V x ⊆ V := by
  by_cases hx : x ∈ A
  · simp only [relativePlateauNeighborhood, if_pos hx, subset_refl]
  · have hn : y ∈ D \ A := by
      simpa only [relativePlateauNeighborhood, if_neg hx] using hy
    exact (hn.2 hyA).elim
theorem partition_samples_within_relative_plateau
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (center : ι → EuclideanPlane) (A V : Set EuclideanPlane)
    (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (hW : ∀j, W j ⊆ relativePlateauNeighborhood Ω A V (center j)) :
    ∀x ∈ A, ∀j, ρ.weight j x ≠ 0 → W j ⊆ V := by
  intro x hx j hj
  have hxW := hsub j (subset_tsupport (ρ.weight j) hj)
  exact (hW j).trans (relativePlateauNeighborhood_subset_of_meets (hW j hxW) hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalizedPhysicalPlateaus ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_physical_smoothing_with_localized_plateaus
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hinf : OnePoint.infty ∈ d.physicalDomain) (hinfB : π OnePoint.infty ∉ d.dust)
    (hB : IsClosed d.dust) (hne : d.dust.Nonempty)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (A₀ V₀ A₁ V₁ : Set EuclideanPlane)
    (hA₀ : IsOpen (physicalPlaneDomain d.physicalDomain \ A₀)) (hV₀ : IsOpen V₀) (hA₀V₀ : A₀ ⊆ V₀)
    (hA₁ : IsOpen (physicalPlaneDomain d.physicalDomain \ A₁)) (hV₁ : IsOpen V₁) (hA₁V₁ : A₁ ⊆ V₁)
    (hA₀Ω : A₀ ⊆ physicalPlaneDomain d.physicalDomain)
    (hA₁Ω : A₁ ⊆ physicalPlaneDomain d.physicalDomain)
    (hzero : ∀x ∈ V₀, u (π (planeSphere x)) = 0)
    (hone : ∀x ∈ V₁, u (π (planeSphere x)) = 1)
    (S : Set EuclideanPlane) (hS : S ⊆ physicalPlaneDomain d.physicalDomain)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let Ω := physicalPlaneOpens d.physicalDomain hG
    ∃w : EuclideanPlane → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) w Ω ∧ (∀x ∈ Ω, w x ∈ Icc 0 1) ∧
      (∀x ∈ A₀, w x = 0) ∧ (∀x ∈ A₁, w x = 1) ∧
      (∀i : Fin 2,
        MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2))) 2 volume ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict S) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)))
              2 (volume.restrict S)) ∧
      ∀s ∈ d.dust, s ∈ closure d.quotientDomain →
        liminf u (𝓝[d.quotientDomain] s) ≤
          liminf (quotientPlaneRepresentative d w) (𝓝[d.quotientDomain] s) ∧
        limsup (quotientPlaneRepresentative d w) (𝓝[d.quotientDomain] s) ≤
          limsup u (𝓝[d.quotientDomain] s) := by
  let Ω := physicalPlaneOpens d.physicalDomain hG
  let P : Ω → Set EuclideanPlane := fun x =>
    relativePlateauNeighborhood Ω A₀ V₀ x ∩ relativePlateauNeighborhood Ω A₁ V₁ x
  have hP (x : Ω) : IsOpen (P x) :=
    (isOpen_relativePlateauNeighborhood hA₀ hV₀ x).inter (isOpen_relativePlateauNeighborhood hA₁ hV₁ x)
  have hxP (x : Ω) : x.val ∈ P x :=
    ⟨self_mem_relativePlateauNeighborhood hA₀V₀ x.property, self_mem_relativePlateauNeighborhood hA₁V₁ x.property⟩
  obtain ⟨ι, hι, ρ, center, a, b, c, e, hlt, hphys, hsub, hpair, hdiam, hrefine⟩ :=
    exists_refined_physical_sampling_partition d hG hdisj π hπ he hB hne P hP hxP
  let : Countable ι := hι
  have hv : ∀y (hy : y ∈ d.physicalDomain),
      (u ∘ π) y = u (d.domainEquiv ⟨y, hy⟩).val := by
    intro y hy
    rw [he]
    rfl
  obtain ⟨w, hw, hunit, hinter, henergyw⟩ :=
    potential_positive_partition_smoothing_with_local_energy d hdisj ν N u hu g hg henergy
      m hm hpath (u ∘ π) hv ρ a b c e (fun j => (hlt j).1) (fun j => (hlt j).2)
      hphys hsub hdiam C hC hderiv S hS hε
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))
  have hclosed (j : ι) : W j ⊆
      euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) := by
    intro x hx
    exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hsample₀ : ∀j, W j ⊆ relativePlateauNeighborhood Ω A₀ V₀ (center j) :=
    fun j => ((hclosed j).trans (hrefine j)).trans inter_subset_left
  have hsample₁ : ∀j, W j ⊆ relativePlateauNeighborhood Ω A₁ V₁ (center j) :=
    fun j => ((hclosed j).trans (hrefine j)).trans inter_subset_right
  refine ⟨w, hw, hunit, ?_, ?_, henergyw, ?_⟩
  · exact interval_smoothing_eq_on_plateau ρ W (fun x => u (π (planeSphere x))) w A₀ V₀ 0
      hA₀Ω hzero (partition_samples_within_relative_plateau ρ W (fun j => center j) A₀ V₀ hsub hsample₀) hinter
  · exact interval_smoothing_eq_on_plateau ρ W (fun x => u (π (planeSphere x))) w A₁ V₁ 1
      hA₁Ω hone (partition_samples_within_relative_plateau ρ W (fun j => center j) A₁ V₁ hsub hsample₁) hinter
  · exact physical_partition_band_inclusion d hG π he hinf hinfB ρ a b c e
      hphys hsub hpair u hu w hinter
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalizedContinuousCoordinate ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_continuous_physical_coordinate_localized
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hinf : OnePoint.infty ∈ d.physicalDomain) (hinfB : π OnePoint.infty ∉ d.dust)
    (hB : IsClosed d.dust) (hne : d.dust.Nonempty)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (A₀ V₀ A₁ V₁ : Set EuclideanPlane)
    (hA₀ : IsOpen (physicalPlaneDomain d.physicalDomain \ A₀)) (hV₀ : IsOpen V₀) (hA₀V₀ : A₀ ⊆ V₀)
    (hA₁ : IsOpen (physicalPlaneDomain d.physicalDomain \ A₁)) (hV₁ : IsOpen V₁) (hA₁V₁ : A₁ ⊆ V₁)
    (hA₀Ω : A₀ ⊆ physicalPlaneDomain d.physicalDomain)
    (hA₁Ω : A₁ ⊆ physicalPlaneDomain d.physicalDomain)
    (hzero : ∀x ∈ V₀, u (π (planeSphere x)) = 0)
    (hone : ∀x ∈ V₁, u (π (planeSphere x)) = 1)
    (K : Set EuclideanPlane) (hK : IsCompact K) (hKA₀ : Kᶜ ⊆ A₀)
    (S : Set EuclideanPlane) (hS : S ⊆ physicalPlaneDomain d.physicalDomain)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (w : EuclideanPlane → ℝ) (Q : PhysicalRealCoordinate d π),
      ContDiffOn ℝ (⊤ : ℕ∞) w (physicalPlaneDomain d.physicalDomain) ∧
      Q.quotient = quotientPlaneRepresentative d w ∧
      (∀i : Fin 2, eLpNorm (fun p => (fderiv ℝ Q.physical p)
        (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain)) =
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain))) ∧
      (∀i : Fin 2,
        MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain)) ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain)) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2))) 2 volume ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict S) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)))
              2 (volume.restrict S)) ∧
      (∀x ∈ A₀, Q.quotient (π (planeSphere x)) = 0) ∧
      (∀x ∈ A₁, Q.quotient (π (planeSphere x)) = 1) ∧
      ∀s ∈ d.dust, s ∈ closure d.quotientDomain →
        liminf u (𝓝[d.quotientDomain] s) ≤ liminf Q.quotient (𝓝[d.quotientDomain] s) ∧
        limsup Q.quotient (𝓝[d.quotientDomain] s) ≤ limsup u (𝓝[d.quotientDomain] s) := by
  obtain ⟨w, hw, hunit, hwzero, hwone, henergyw, hband⟩ :=
    potential_physical_smoothing_with_localized_plateaus d hdisj ν N u hu g hg henergy m hm hpath
      hG π hπ he hinf hinfB hB hne C hC hderiv A₀ V₀ A₁ V₁ hA₀ hV₀ hA₀V₀ hA₁ hV₁ hA₁V₁
      hA₀Ω hA₁Ω hzero hone S hS hε
  obtain ⟨Q, hQ, hnorm⟩ := physicalRealCoordinate_of_plane_smoothing d hG π he w hw hunit
    (fun i => (henergyw i).1) hK (fun x hx => hwzero x (hKA₀ hx))
  refine ⟨w, Q, hw, hQ, hnorm, henergyw, ?_, ?_, ?_⟩
  · intro x hx
    rw [hQ, quotientPlaneRepresentative_plane d w π he (hA₀Ω hx)]
    exact hwzero x hx
  · intro x hx
    rw [hQ, quotientPlaneRepresentative_plane d w π he (hA₁Ω hx)]
    exact hwone x hx
  · simpa only [hQ] using hband
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothedBarrierPlateaus ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem smooth_barrier_with_anchor_and_terminal
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → X) (hπ : Continuous π)
    (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hinf : OnePoint.infty ∈ d.physicalDomain) (hinfB : π OnePoint.infty ∉ d.dust)
    (hB : IsClosed d.dust) (hne : d.dust.Nonempty)
    (E EStar H V : Set X) (hEU : E ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior E)
    (hinfE : π OnePoint.infty ∈ interior E)
    (hH : IsClosed H) (hHV : H ⊆ V)
    (hV : IsOpen V) (hHinf : π OnePoint.infty ∉ H)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (huE : ∀x ∈ E, u x = 0) (huV : ∀x ∈ V, u x = 1)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞)
    (m : X → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (S : Set EuclideanPlane) (hS : S ⊆ physicalPlaneDomain d.physicalDomain)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (w : EuclideanPlane → ℝ) (Q : PhysicalRealCoordinate d π),
      ContDiffOn ℝ (⊤ : ℕ∞) w (physicalPlaneDomain d.physicalDomain) ∧
      Q.quotient = quotientPlaneRepresentative d w ∧
      (∀x ∈ EStar, Q.quotient x = 0) ∧ (∀x ∈ H ∩ d.quotientDomain, Q.quotient x = 1) ∧
      (∀s ∈ d.dust, s ∈ closure d.quotientDomain →
        liminf u (𝓝[d.quotientDomain] s) ≤ liminf Q.quotient (𝓝[d.quotientDomain] s) ∧
        limsup Q.quotient (𝓝[d.quotientDomain] s) ≤ limsup u (𝓝[d.quotientDomain] s)) ∧
      ∀i : Fin 2,
        MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain)) ∧
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict S) ≤
          ε + eLpNorm (fun x : EuclideanPlane => (4 * (9 * C)) *
            ((g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2)))
              2 (volume.restrict S) := by
  let F := EStar ∪ {π OnePoint.infty}
  have hF : IsCompact F := hEStar.union isCompact_singleton
  have hFE : F ⊆ interior E := union_subset hEStarE (singleton_subset_iff.mpr hinfE)
  obtain ⟨A, U, hA, hU, hFA, hAU, hUE⟩ := exists_closed_anchor_plateau hF hFE
  let Ω := physicalPlaneDomain d.physicalDomain
  let q := π ∘ planeSphere
  let A₀ := Ω ∩ q ⁻¹' A
  let V₀ := Ω ∩ q ⁻¹' U
  let A₁ := Ω ∩ q ⁻¹' H
  let V₁ := Ω ∩ q ⁻¹' V
  have hΩ : IsOpen Ω := isOpen_physicalPlaneDomain hG
  have hq : Continuous q := hπ.comp continuous_planeSphere
  have hV₀ : IsOpen V₀ := hΩ.inter (hU.preimage hq)
  have hV₁ : IsOpen V₁ := hΩ.inter (hV.preimage hq)
  have hA₀V₀ : A₀ ⊆ V₀ := fun _ hx => ⟨hx.1, hAU hx.2⟩
  have hA₁V₁ : A₁ ⊆ V₁ := fun _ hx => ⟨hx.1, hHV hx.2⟩
  have hzero : ∀x ∈ V₀, u (π (planeSphere x)) = 0 := fun _ hx => huE _ (hUE hx.2)
  have hone : ∀x ∈ V₁, u (π (planeSphere x)) = 1 := fun _ hx => huV _ hx.2
  have hAVinf : π OnePoint.infty ∈ interior A := hFA (Or.inr rfl)
  have hnhds : d.physicalDomain ∩ π ⁻¹' interior A ∈ 𝓝 OnePoint.infty :=
    (hG.inter (isOpen_interior.preimage hπ)).mem_nhds ⟨hinf, hAVinf⟩
  obtain ⟨K, hK, houtside⟩ := exists_compact_plane_exterior_of_nhds hnhds
  have hKA₀ : Kᶜ ⊆ A₀ := by
    intro x hx
    refine ⟨(houtside x hx).1, ?_⟩
    change π (planeSphere x) ∈ A
    exact interior_subset (show π (planeSphere x) ∈ interior A from (houtside x hx).2)
  obtain ⟨w, Q, hw, hQ, _, hnorm, hQ₀, hQ₁, hband⟩ :=
    potential_continuous_physical_coordinate_localized d hdisj ν N u hu g hg henergy m hm hpath
      hG π hπ he hinf hinfB hB hne C hC hderiv A₀ V₀ A₁ V₁
      (physical_plateau_relative_complement_open hG hπ hA) hV₀ hA₀V₀
      (physical_plateau_relative_complement_open hG hπ hH) hV₁ hA₁V₁
      inter_subset_left inter_subset_left hzero hone K hK hKA₀ S hS hε
  refine ⟨w, Q, hw, hQ, ?_, ?_, hband, fun i => ⟨(hnorm i).1, (hnorm i).2.2⟩⟩
  · intro x hx
    by_cases hxi : x = π OnePoint.infty
    · rw [hxi, hQ, ← he ⟨OnePoint.infty, hinf⟩,
        quotientPlaneRepresentative_on_domain d w OnePoint.infty hinf]
      simp [sphereFromPlaneFunction]
    · have hxU : x ∈ d.quotientDomain := hEU (interior_subset (hEStarE hx))
      obtain ⟨z, hz, hzq⟩ := quotient_finite_plane_covers d π he ⟨hxU, by simpa using hxi⟩
      change π (planeSphere z) = x at hzq
      rw [← hzq]
      apply hQ₀ z
      refine ⟨hz, ?_⟩
      change π (planeSphere z) ∈ A
      rw [hzq]
      exact interior_subset (hFA (Or.inl hx))
  · intro x hx
    have hxU := hx.2
    have hxi : x ≠ π OnePoint.infty := fun heq => hHinf (heq ▸ hx.1)
    obtain ⟨z, hz, hzq⟩ := quotient_finite_plane_covers d π he ⟨hxU, by simpa using hxi⟩
    change π (planeSphere z) = x at hzq
    rw [← hzq]
    apply hQ₁ z
    refine ⟨hz, ?_⟩
    change π (planeSphere z) ∈ H
    simpa only [hzq] using hx.1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FilledSmoothBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_compatible_smooth_first_arrival_barrier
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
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
          (fun i => circleBandGraph d.quotientDomain (previous i).quotient) labels) = 0 := by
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
    apply smoothed_barrier_compatibility_with_physical_coordinates hcoarea hLusin d hU hG hdisj
      π hπ hsurj hfiber (fun y => (he y).symm) hB.isCompact hTD
      (by rintro _ ⟨y, hy, rfl⟩; exact hbad y hy) hBU hdisj
      (by rw [hdense.closure_eq]; exact subset_univ _) hF hFB harcs previous hlevels
      g₁ hg₁ henergy₁ m hm₂ hmF hweights hpoint ν N u hu hpath hband Q
      (fun s hs => hcontract s hs (by rw [hdense.closure_eq]; trivial)) n labels (hN n labels)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierConstruction ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_controlled_compatible_real_barrier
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
    (previous : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (previous i).quotient)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hN : ∀n labels, (Measure.pi (fun _ : Fin (n + 1) =>
      (volume : Measure UnitAddCircle))) (N n labels) = 0)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεfin : ε ≠ ∞) :
    ∃ R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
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
    exists_compatible_smooth_first_arrival_barrier hcoarea hLusin hsard hsch
      d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν N hinf
      d.anchor EStar hE hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED
      f hf W₁ W₂ hW₁ hW₂ hW₁₂ g hg henergy m hm hm₂ w hw hpos hpoint hunit
      hfiber harcs previous hlevels hweights hN F hF inter_subset_left hmF C hC hderiv hε
  have hweight : (∑'s, (4 * m s) ^ 2) < ∞ := by
    simp_rw [mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) hm₂.lt_top
  let R : CompatibleRealBarrier d π previous flags EStar (fun j => (D j).region) f W₁ := {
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


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ModulusNormBound ===
section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {A Z : Type*} [MeasurableSpace Z]
theorem le_modulus_of_admissible_norm_bound
    (σ : Measure Z) (K : A → FiniteMeasure Z) (c : ℝ≥0∞)
    (hbound : ∀h : Z → ℝ≥0∞, Measurable h →
      (∀a, 1 ≤ ∫⁻z, h z ∂(K a : Measure Z)) → c ≤ squareIntegralNorm σ h) :
    c ^ 2 ≤ measureFamilyModulus A Z σ K := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro hadm
  have hb := pow_le_pow_left' (hbound h hh hadm) 2
  have he : (squareIntegralNorm σ h) ^ 2 = ∫⁻z, h z ^ 2 ∂σ := by
    rw [squareIntegralNorm, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact hb.trans_eq he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ExtendedAtomicToll ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def extendAtomicToll {D X : Type*} (p : D → X) (m : D → ℝ≥0∞) : X → ℝ≥0∞ :=
  Function.extend p m 0
theorem extendAtomicToll_apply {D X : Type*} {p : D → X}
    (hp : Injective p) (m : D → ℝ≥0∞) (s : D) :
    extendAtomicToll p m (p s) = m s := hp.extend_apply m 0 s
theorem extendAtomicToll_zero {D X : Type*} (p : D → X) (m : D → ℝ≥0∞)
    {x : X} (hx : x ∉ range p) : extendAtomicToll p m x = 0 :=
  Function.extend_apply' (f := p) m (fun _ : X => 0) x hx
theorem support_extendAtomicToll_subset {D X : Type*} (p : D → X) (m : D → ℝ≥0∞) :
    support (extendAtomicToll p m) ⊆ range p := by
  intro x hx
  by_contra h
  exact hx (extendAtomicToll_zero p m h)
theorem countingSquareNorm_extendAtomicToll {D X : Type*} {p : D → X}
    (hp : Injective p) (m : D → ℝ≥0∞) :
    countingSquareNorm (extendAtomicToll p m) = countingSquareNorm m := by
  unfold countingSquareNorm
  congr 1
  calc
    (∑'x, extendAtomicToll p m x ^ 2) = ∑'s, extendAtomicToll p m (p s) ^ 2 := by
      symm
      apply hp.tsum_eq (f := fun x : X => extendAtomicToll p m x ^ 2)
      intro x hx
      by_contra h
      exact hx (by
        change extendAtomicToll p m x ^ 2 = 0
        rw [extendAtomicToll_zero p m h, zero_pow (by decide)])
    _ = _ := by simp only [extendAtomicToll_apply hp]
theorem preterminalToll_extendAtomicToll {D X : Type*} [MetricSpace X]
    (γ : C(PathTime, X)) {p : D → X} (hp : Injective p) (m : D → ℝ≥0∞) :
    preterminalToll γ (extendAtomicToll p m) =
      ∑'s, m s * preterminalVisitCount γ (p s) := by
  rw [preterminalToll_eq_visits]
  calc
    (∑'x, extendAtomicToll p m x * preterminalVisitCount γ x) =
        ∑'s, extendAtomicToll p m (p s) * preterminalVisitCount γ (p s) := by
      symm
      apply hp.tsum_eq (f := fun x : X => extendAtomicToll p m x * preterminalVisitCount γ x)
      intro x hx
      by_contra h
      exact hx (by
        change extendAtomicToll p m x * preterminalVisitCount γ x = 0
        rw [extendAtomicToll_zero p m h, zero_mul])
    _ = _ := by simp only [extendAtomicToll_apply hp]
theorem extendAtomicToll_eq_zero_on_disjoint {D X : Type*} {p : D → X}
    {U B : Set X} (hUB : Disjoint U B) (hp : range p ⊆ B)
    (m : D → ℝ≥0∞) {x : X} (hx : x ∈ U) : extendAtomicToll p m x = 0 := by
  apply extendAtomicToll_zero
  intro h
  exact Set.disjoint_left.mp hUB hx (hp h)
theorem perturbed_endpoint_cost_ge_one
    {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (p : D → X) (hp : Injective p) (c : D → ℝ≥0∞)
    (ν : Measure X) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (hadm : CostAdmissible d p c ν h) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot)
    (hΓ : EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) (ρ.val, θ)) :
    1 ≤ (∫⁻y, perturbedPhysicalDensity h δ y
      ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
      preterminalToll ρ.val (extendAtomicToll p (perturbedAtomicToll h c δ)) := by
  let Γ := forgetCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) ⟨(ρ.val, θ), hΓ⟩
  have hcost := perturbed_cost_ge_one d p c ν Γ h hh hΓ hadm hδ
  rw [preterminalToll_extendAtomicToll _ hp]
  exact hcost
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PerturbedBarrierData ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_perturbed_barrier_data
    {D : Type*} [TopologicalSpace D] [Countable D]
    [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace C(PathTime, Sphere)]
    (d : PathCodeData Sphere Sphere) (p : D → Sphere) (hp : Injective p)
    (c : D → ℝ≥0∞) (hc : (∑'s, c s ^ 2) < ∞)
    (ν : Measure Sphere) (τ : Measure LevelTuple)
    (h : PathCostSpace Sphere D → ℝ≥0∞) (hh : Measurable h)
    (hadm : CostAdmissible d p c ν h)
    (he : (∫⁻z, h z ^ 2 ∂pathCostReference sphericalArea c τ) < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεfin : ε ≠ ∞) :
    ∃(δ : ℝ≥0) (g : Sphere → ℝ≥0∞) (m : Sphere → ℝ≥0∞),
      0 < δ ∧ Measurable g ∧ (∀y, (δ : ℝ≥0∞) ≤ g y) ∧
      (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞ ∧ (∑'x, m x ^ 2) < ∞ ∧
      (∀x ∉ range p, m x = 0) ∧
      squareIntegralNorm sphericalArea g + countingSquareNorm m ≤
        2 * squareIntegralNorm (pathCostReference sphericalArea c τ) h + ε ∧
      ∀(ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) (ρ.val, θ) →
        1 ≤ (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
          preterminalToll ρ.val m := by
  obtain ⟨δ, hδ, hsize⟩ := exists_small_positive_perturbation sphericalArea c hc τ hh hε
  let g := perturbedPhysicalDensity h (δ : ℝ≥0∞)
  let a := perturbedAtomicToll h c (δ : ℝ≥0∞)
  let m := extendAtomicToll p a
  have hext : countingSquareNorm m = countingSquareNorm a := countingSquareNorm_extendAtomicToll hp a
  have hsize' : squareIntegralNorm sphericalArea g + countingSquareNorm m ≤
      2 * squareIntegralNorm (pathCostReference sphericalArea c τ) h + ε := by
    simpa only [hext] using hsize
  have hnorm : squareIntegralNorm sphericalArea g + countingSquareNorm m < ∞ :=
    lt_of_le_of_lt hsize' (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) he.ne)),
        lt_top_iff_ne_top.mpr hεfin⟩)
  have hgfinite : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞ := by
    have hn := lt_of_le_of_lt le_self_add hnorm
    by_contra ht
    have ht' : (∫⁻y, g y ^ 2 ∂sphericalArea) = ∞ := top_unique (not_lt.mp ht)
    simp [squareIntegralNorm, ht'] at hn
  have hmfinite : (∑'x, m x ^ 2) < ∞ := by
    have hn := lt_of_le_of_lt le_add_self hnorm
    by_contra ht
    have ht' : (∑'x, m x ^ 2) = ∞ := top_unique (not_lt.mp ht)
    simp [countingSquareNorm, ht'] at hn
  exact ⟨δ, g, m, hδ, (hh.comp measurable_costPhysical).add_const _,
    (fun _ => le_add_self), hgfinite, hmfinite,
    (fun _ hx => extendAtomicToll_zero p a hx), hsize',
    fun ρ θ hΓ => perturbed_endpoint_cost_ge_one d p hp c ν h hh hadm
      (ENNReal.coe_pos.mpr hδ) ρ θ hΓ⟩
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m13 : Prop := ∀ (H : ℂ ≃ₜ ℂ), IsConnected (OnePoint.some '' OAI.CircleDomainRigidity.jordanInterior H)ᶜ
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m13
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
