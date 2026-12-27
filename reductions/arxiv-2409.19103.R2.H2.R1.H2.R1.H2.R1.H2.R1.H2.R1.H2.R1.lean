import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Modulus.HyperspaceIncidence ===
section
open Set TopologicalSpace Metric
namespace CircleDomainRigidity
theorem isClosed_connected_nonemptyCompacts {X : Type*} [MetricSpace X] :
    IsClosed {K : NonemptyCompacts X | IsConnected (K : Set X)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro K hK
  have hn : ¬ IsPreconnected (K : Set X) := fun h => hK ⟨K.nonempty, h⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed] at hn
  push Not at hn
  obtain ⟨A, B, hA, hB, hcover, hdisj, hnA, hnB⟩ := hn
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hdisj
  have hKU : ((K : Set X) ∩ U).Nonempty := by
    obtain ⟨x, hx, hxB⟩ := not_subset.mp hnB
    exact ⟨x, hx, hAU ((hcover hx).resolve_right hxB)⟩
  have hKV : ((K : Set X) ∩ V).Nonempty := by
    obtain ⟨x, hx, hxA⟩ := not_subset.mp hnA
    exact ⟨x, hx, hBV ((hcover hx).resolve_left hxA)⟩
  let N : Set (NonemptyCompacts X) :=
    {L | (L : Set X) ⊆ U ∪ V} ∩
      ({L | ((L : Set X) ∩ U).Nonempty} ∩ {L | ((L : Set X) ∩ V).Nonempty})
  refine ⟨N, ?_, ?_, ?_⟩
  · intro L hL hconn
    obtain ⟨x, _, hxU, hxV⟩ := hconn.isPreconnected U V hU hV hL.1 hL.2.1 hL.2.2
    exact Set.disjoint_left.mp hUV hxU hxV
  · exact (NonemptyCompacts.isOpen_subsets_of_isOpen (hU.union hV)).inter
      ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).inter
        (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV))
  · exact ⟨hcover.trans (union_subset_union hAU hBV), hKU, hKV⟩
theorem isClosed_nonemptyCompacts_membership {X : Type*} [MetricSpace X] :
    IsClosed {p : X × NonemptyCompacts X | p.1 ∈ (p.2 : Set X)} := by
  have heq : {p : X × NonemptyCompacts X | p.1 ∈ (p.2 : Set X)} =
      {p | infDist p.1 (p.2 : Set X) = 0} := by
    ext p
    exact p.2.isCompact.isClosed.mem_iff_infDist_zero p.2.nonempty
  rw [heq]
  exact isClosed_eq lipschitz_infDist.continuous continuous_const
theorem isClosed_compact_subset_graph
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {R : Set (X × T)} (hR : IsClosed R) :
    IsClosed {p : NonemptyCompacts X × T | ∀ x ∈ (p.1 : Set X), (x, p.2) ∈ R} := by
  let F : NonemptyCompacts X × T → Compacts (X × T) :=
    fun p => p.1.toCompacts ×ˢ ({p.2} : Compacts T)
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have heq : {p : NonemptyCompacts X × T | ∀ x ∈ (p.1 : Set X), (x, p.2) ∈ R} =
      F ⁻¹' {K : Compacts (X × T) | (K : Set (X × T)) ⊆ R} := by
    ext p
    constructor
    · intro h
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht' : t = p.2 := ht
      subst t
      exact h x hx
    · intro h x hx
      exact h ⟨hx, rfl⟩
  rw [heq]
  exact (Compacts.isClosed_subsets_of_isClosed hR).preimage hF
public def positiveContinuumIncidence {X T : Type*} [PseudoMetricSpace X]
    (R : Set (X × T)) (ε : ℝ) : Set (X × T) :=
  {p | ∃ K : NonemptyCompacts X, IsConnected (K : Set X) ∧ p.1 ∈ (K : Set X) ∧
    (∀ x ∈ (K : Set X), (x, p.2) ∈ R) ∧
      ∃ u ∈ (K : Set X), ∃ v ∈ (K : Set X), ε ≤ dist u v}
theorem isClosed_positiveContinuumIncidence
    {X T : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace T]
    {R : Set (X × T)} (hR : IsClosed R) (ε : ℝ) :
    IsClosed (positiveContinuumIncidence R ε) := by
  let F : Set ((X × T) × (NonemptyCompacts X × (X × X))) :=
    {p | IsConnected (p.2.1 : Set X) ∧ p.1.1 ∈ (p.2.1 : Set X) ∧
      (∀ x ∈ (p.2.1 : Set X), (x, p.1.2) ∈ R) ∧
        p.2.2.1 ∈ (p.2.1 : Set X) ∧ p.2.2.2 ∈ (p.2.1 : Set X) ∧
          ε ≤ dist p.2.2.1 p.2.2.2}
  have hF : IsClosed F :=
    (isClosed_connected_nonemptyCompacts.preimage continuous_snd.fst).inter
      ((isClosed_nonemptyCompacts_membership.preimage
        (continuous_fst.fst.prodMk continuous_snd.fst)).inter
      ((isClosed_compact_subset_graph hR |>.preimage
        (continuous_snd.fst.prodMk continuous_fst.snd)).inter
      ((isClosed_nonemptyCompacts_membership.preimage
        (continuous_snd.snd.fst.prodMk continuous_snd.fst)).inter
      ((isClosed_nonemptyCompacts_membership.preimage
        (continuous_snd.snd.snd.prodMk continuous_snd.fst)).inter
      (isClosed_le continuous_const (continuous_snd.snd.fst.dist continuous_snd.snd.snd))))))
  have heq : positiveContinuumIncidence R ε = Prod.fst '' F := by
    ext p
    constructor
    · rintro ⟨K, hK, hx, hsub, u, hu, v, hv, hdist⟩
      exact ⟨(p, (K, (u, v))), ⟨hK, hx, hsub, hu, hv, hdist⟩, rfl⟩
    · rintro ⟨⟨p, K, u, v⟩, hp, rfl⟩
      exact ⟨K, hp.1, hp.2.1, hp.2.2.1, u, hp.2.2.2.1, v,
        hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace F hF
public def nontrivialFiberComponentRelation {X T : Type*} [TopologicalSpace X]
    (R : Set (X × T)) : Set (X × T) :=
  {p | (connectedComponentIn {x | (x, p.2) ∈ R} p.1).Nontrivial}
private theorem isClosed_connectedComponentIn_of_isClosed
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) (x : X) :
    IsClosed (connectedComponentIn A x) := by
  by_cases hx : x ∈ A
  · rw [connectedComponentIn_eq_image hx]
    exact hA.isClosedMap_subtype_val _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty
theorem nontrivialFiberComponentRelation_eq_iUnion
    {X T : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace T]
    {R : Set (X × T)} (hR : IsClosed R) :
    nontrivialFiberComponentRelation R =
      ⋃ n : ℕ, positiveContinuumIncidence R (1 / ((n : ℝ) + 1)) := by
  ext p
  constructor
  · intro hp
    let A : Set X := {x | (x, p.2) ∈ R}
    change (connectedComponentIn A p.1).Nontrivial at hp
    have hx : p.1 ∈ A := by
      by_contra hx
      have he := connectedComponentIn_eq_empty hx
      exact Set.not_nontrivial_empty (he ▸ hp)
    have hA : IsClosed A := hR.preimage (continuous_id.prodMk continuous_const)
    let K : NonemptyCompacts X :=
      ⟨⟨connectedComponentIn A p.1,
        (isClosed_connectedComponentIn_of_isClosed hA p.1).isCompact⟩,
        ⟨p.1, mem_connectedComponentIn hx⟩⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr huv)
    refine mem_iUnion.mpr ⟨n, K, isConnected_connectedComponentIn_iff.mpr hx,
      mem_connectedComponentIn hx, ?_, u, hu, v, hv, hn.le⟩
    exact fun _ hy => connectedComponentIn_subset A p.1 hy
  · intro hp
    obtain ⟨n, K, hK, hx, hsub, u, hu, v, hv, hdist⟩ := mem_iUnion.mp hp
    have hKsub := hK.isPreconnected.subset_connectedComponentIn hx hsub
    refine ⟨u, hKsub hu, v, hKsub hv, ?_⟩
    intro he
    have hpositive : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hzero : 0 < (0 : ℝ) := by simpa only [he, dist_self] using hpositive.trans_le hdist
    exact lt_irrefl 0 hzero
theorem measurableSet_nontrivialFiberComponentRelation
    {X T : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace T]
    [MeasurableSpace (X × T)] [BorelSpace (X × T)]
    {R : Set (X × T)} (hR : IsClosed R) :
    MeasurableSet (nontrivialFiberComponentRelation R) := by
  rw [nontrivialFiberComponentRelation_eq_iUnion hR]
  exact MeasurableSet.iUnion (fun n =>
    (isClosed_positiveContinuumIncidence hR (1 / ((n : ℝ) + 1))).measurableSet)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LevelIncidence ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
public def finiteLevelUnionGraph {X T J Λ : Type*} (R : Λ → Set (X × T))
    (labels : J → Λ) : Set (X × (J → T)) :=
  ⋃ j, (fun p : X × (J → T) => (p.1, p.2 j)) ⁻¹' R (labels j)
theorem isClosed_finiteLevelUnionGraph
    {X T J Λ : Type*} [TopologicalSpace X] [TopologicalSpace T] [Fintype J]
    {R : Λ → Set (X × T)} (hR : ∀ l, IsClosed (R l)) (labels : J → Λ) :
    IsClosed (finiteLevelUnionGraph R labels) := by
  apply isClosed_iUnion_of_finite
  intro j
  exact (hR (labels j)).preimage
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
theorem measurableSet_finiteLevel_nontrivial_components
    {X T J Λ : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace T]
    [Fintype J] [MeasurableSpace X] [MeasurableSpace T]
    [BorelSpace X] [BorelSpace T] [SecondCountableTopology T]
    {R : Λ → Set (X × T)} (hR : ∀ l, IsClosed (R l)) (labels : J → Λ) :
    MeasurableSet (nontrivialFiberComponentRelation (finiteLevelUnionGraph R labels)) :=
  measurableSet_nontrivialFiberComponentRelation (isClosed_finiteLevelUnionGraph hR labels)
public def freeComponentFailure {X T J Λ : Type*} [TopologicalSpace X]
    (F : Set X) (Rnew : Set (X × T)) (R : Λ → Set (X × T)) (labels : J → Λ) :
    Set (T × (J → T)) :=
  Prod.snd '' {p : X × (T × (J → T)) |
    p.1 ∈ F ∧ (p.1, p.2.1) ∈ Rnew ∧
      (p.1, p.2.2) ∈ nontrivialFiberComponentRelation (finiteLevelUnionGraph R labels)}
theorem analyticSet_freeComponentFailure
    {X T J Λ : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
    [TopologicalSpace T] [PolishSpace T] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace T] [BorelSpace X] [BorelSpace T]
    {F : Set X} (hF : MeasurableSet F) {Rnew : Set (X × T)} (hnew : IsClosed Rnew)
    {R : Λ → Set (X × T)} (hR : ∀ l, IsClosed (R l)) (labels : J → Λ) :
    AnalyticSet (freeComponentFailure F Rnew R labels) := by
  have hcomponents := measurableSet_finiteLevel_nontrivial_components hR labels
  have hbad : MeasurableSet {p : X × (T × (J → T)) |
      p.1 ∈ F ∧ (p.1, p.2.1) ∈ Rnew ∧
        (p.1, p.2.2) ∈ nontrivialFiberComponentRelation (finiteLevelUnionGraph R labels)} :=
    (hF.preimage measurable_fst).inter
      ((hnew.measurableSet.preimage (continuous_fst.prodMk continuous_snd.fst).measurable).inter
        (hcomponents.preimage (continuous_fst.prodMk continuous_snd.snd).measurable))
  exact hbad.analyticSet.image_of_continuous continuous_snd
theorem product_null_of_nullMeasurable_sections
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {E : Set (A × B)} (hE : NullMeasurableSet E (μ.prod ν))
    (hsections : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' E) = 0) :
    (μ.prod ν) E = 0 := by
  obtain ⟨s, hsE, hsm, hse⟩ := hE.exists_measurable_superset_ae_eq
  let t : Set (A × B) := toMeasurable (μ.prod ν) (s \ E)
  have ht0 : (μ.prod ν) t = 0 := by
    rw [measure_toMeasurable]
    exact measure_mono_null (fun p hp h => hp.2 (Eq.mp h hp.1)) (ae_iff.mp hse.eventually)
  have hsub : s \ t ⊆ E := fun p hp => by
    by_contra hpE
    exact hp.2 (subset_toMeasurable (μ.prod ν) (s \ E) ⟨hp.1, hpE⟩)
  have hmeas : MeasurableSet (s \ t) := hsm.diff (measurableSet_toMeasurable _ _)
  have heq : (μ.prod ν) E = (μ.prod ν) (s \ t) := by
    apply le_antisymm
    · calc (μ.prod ν) E ≤ (μ.prod ν) s := measure_mono hsE
        _ ≤ (μ.prod ν) (s \ t) + (μ.prod ν) t := by
          calc (μ.prod ν) s ≤ (μ.prod ν) ((s \ t) ∪ t) := measure_mono fun p hp => by
                by_cases h : p ∈ t <;> [exact Or.inr h; exact Or.inl ⟨hp, h⟩]
            _ ≤ _ := measure_union_le _ _
        _ = (μ.prod ν) (s \ t) := by rw [ht0, add_zero]
    · exact measure_mono hsub
  rw [heq, Measure.prod_apply hmeas]
  have h0 : ∫⁻ x, ν (Prod.mk x ⁻¹' (s \ t)) ∂μ ≤ ∫⁻ _x, (0 : ENNReal) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hsections] with x hx
    exact (measure_mono (preimage_mono hsub)).trans hx.le
  exact le_antisymm (h0.trans (by simp)) (bot_le)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.LengthArea ===
section
noncomputable section
open Set Classical
open scoped OnePoint
namespace CircleDomainRigidity
public abbrev Sphere := OnePoint ℂ
public abbrev Mobius := Matrix.GeneralLinearGroup (Fin 2) ℂ
public def sphereInv (p : Sphere) : Sphere :=
  p.elim (0 : ℂ) (fun z ↦ if z = 0 then ∞ else (z⁻¹ : ℂ))
public def finiteCoord (p : Sphere) : ℂ := p.elim 0 id
public def chart (p q : Sphere) : ℂ :=
  if p = ∞ then finiteCoord (sphereInv q) else finiteCoord q
public def chartSymm (p : Sphere) (z : ℂ) : Sphere :=
  if p = ∞ then sphereInv (z : Sphere) else (z : Sphere)
public def IsConformalAt (f : Sphere → Sphere) (p : Sphere) : Prop :=
  ContinuousAt f p ∧ ∃ d : ℂ, d ≠ 0 ∧
    HasDerivAt (fun z ↦ chart (f p) (f (chartSymm p z))) d (chart p p)
public def IsConformalOn (f : Sphere → Sphere) (U : Set Sphere) : Prop :=
  ∀ p ∈ U, IsConformalAt f p
public def IsConformalEquivalence (f : Sphere → Sphere) (U V : Set Sphere) : Prop :=
  IsConformalOn f U ∧ MapsTo f U V ∧ ∃ g : Sphere → Sphere,
    IsConformalOn g V ∧ MapsTo g V U ∧
    (∀ z ∈ U, g (f z) = z) ∧ (∀ w ∈ V, f (g w) = w)
public def IsRoundClosedDisk (K : Set Sphere) : Prop :=
  ∃ M : Mobius,
    K = (fun p : Sphere ↦ M • p) ''
      (((↑) : ℂ → Sphere) '' Metric.closedBall (0 : ℂ) 1)
public def IsCircleDomain (U : Set Sphere) : Prop :=
  IsOpen U ∧ IsConnected U ∧
    ∀ p ∈ Uᶜ, (∃ q : Sphere, connectedComponentIn Uᶜ p = {q}) ∨
      IsRoundClosedDisk (connectedComponentIn Uᶜ p)
public def OrientationPreserving (h : Sphere ≃ₜ Sphere) : Prop :=
  ContinuousMap.Homotopic (⟨h, h.continuous⟩ : C(Sphere, Sphere)) (ContinuousMap.id Sphere)
public def IsConformallyRemovable (E : Set Sphere) : Prop :=
  IsCompact E ∧ ∀ h : Sphere ≃ₜ Sphere, OrientationPreserving h →
    IsConformalOn h Eᶜ → ∃ M : Mobius, ∀ p : Sphere, h p = M • p
theorem IsConformalOn.mono {f : Sphere → Sphere} {U V : Set Sphere}
    (hf : IsConformalOn f U) (hVU : V ⊆ U) : IsConformalOn f V :=
  fun p hp ↦ hf p (hVU hp)
theorem IsConformallyRemovable.of_isCompact_subset {E K : Set Sphere}
    (hE : IsConformallyRemovable E) (hK : IsCompact K) (hKE : K ⊆ E) :
    IsConformallyRemovable K := by
  refine ⟨hK, fun h hor hconf ↦ ?_⟩
  exact hE.2 h hor (hconf.mono (compl_subset_compl.mpr hKE))
theorem isCircleDomain_univ : IsCircleDomain (univ : Set Sphere) := by
  refine ⟨isOpen_univ, isConnected_univ, ?_⟩
  intro p hp
  simp only [compl_univ, mem_empty_iff_false] at hp
end CircleDomainRigidity
open MeasureTheory Filter Bornology
open scoped Topology
namespace CircleDomainRigidity.LengthArea
theorem summable_mul_of_squares {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2)) :
    Summable (fun j ↦ r j * s j) := by
  apply (hr.add hs).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|r j| - |s j|), sq_abs (r j), sq_abs (s j),
    sq_nonneg (r j), sq_nonneg (s j)]
theorem hasSum_square_discrepancy {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2)) :
    HasSum (fun j ↦ (r j - s j) ^ 2)
      ((∑' j, r j ^ 2) - 2 * (∑' j, r j * s j) + (∑' j, s j ^ 2)) := by
  have hp := summable_mul_of_squares hr hs
  convert! (hr.hasSum.sub (hp.hasSum.mul_left 2)).add hs.hasSum using 1
  ext j
  ring
theorem discrepancy_nonpos {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} {r s : ι → ℝ} {A : ℝ}
    (hu : Integrable u μ) (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _, (1 : ℝ) ∂μ) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ x, u x ^ 2 ∂μ) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ x, u x ∂μ) + 2 * Real.pi * (∑' j, r j * s j)) :
    (∫ x, (u x - 1) ^ 2 ∂μ) + Real.pi * (∑' j, (r j - s j) ^ 2) ≤ 0 := by
  have hpoly : (fun x ↦ (u x - 1) ^ 2) =
      (fun x ↦ (u x ^ 2 - 2 * u x) + 1) := by
    funext x
    ring
  have hsub : Integrable (fun x ↦ u x ^ 2 - 2 * u x) μ := hu2.sub (hu.const_mul 2)
  rw [hpoly, integral_add hsub (integrable_const 1),
    integral_sub hu2 (hu.const_mul 2), integral_const_mul,
    (hasSum_square_discrepancy hr hs).tsum_eq]
  nlinarith
theorem equality_of_estimates {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} {r s : ι → ℝ} {A : ℝ}
    (hu : Integrable u μ) (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _, (1 : ℝ) ∂μ) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ x, u x ^ 2 ∂μ) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ x, u x ∂μ) + 2 * Real.pi * (∑' j, r j * s j)) :
    (u =ᵐ[μ] fun _ ↦ 1) ∧ (∀ j, r j = s j) := by
  have hd := discrepancy_nonpos hu hu2 hr hs hsource htarget hflux
  have hi : 0 ≤ ∫ x, (u x - 1) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have ht : 0 ≤ ∑' j, (r j - s j) ^ 2 := tsum_nonneg fun j ↦ sq_nonneg _
  have hp : 0 ≤ Real.pi * (∑' j, (r j - s j) ^ 2) := mul_nonneg Real.pi_pos.le ht
  have hiz : (∫ x, (u x - 1) ^ 2 ∂μ) = 0 := by linarith
  have htz : (∑' j, (r j - s j) ^ 2) = 0 := by nlinarith [Real.pi_pos]
  have hint : Integrable (fun x ↦ (u x - 1) ^ 2) μ := by
    convert! (hu2.sub (hu.const_mul 2)).add (integrable_const 1) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  constructor
  · have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (u x - 1)) hint).mp hiz
    filter_upwards [hae] with x hx
    have h : u x - 1 = 0 := sq_eq_zero_iff.mp hx
    linarith
  · intro j
    have hle := (hasSum_square_discrepancy hr hs).summable.le_tsum j
      (fun k _ ↦ sq_nonneg (r k - s k))
    rw [htz] at hle
    nlinarith [sq_nonneg (r j - s j)]
theorem norm_deriv_eq_one_of_ae {f : ℂ → ℂ} {D W : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hW : IsOpen W) (hWD : W ⊆ D)
    (hae : (fun z ↦ ‖deriv f z‖) =ᵐ[volume.restrict W] fun _ ↦ 1) :
    ∀ z ∈ W, ‖deriv f z‖ = 1 :=
  Measure.eqOn_open_of_ae_eq hae hW ((hf.deriv hD).continuousOn.norm.mono hWD) continuousOn_const
theorem affine_of_unit_derivative_on_open {f : ℂ → ℂ} {D W : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hW : IsOpen W) (hne : W.Nonempty) (hWD : W ⊆ D)
    (hnorm : ∀ z ∈ W, ‖deriv f z‖ = 1) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ D, f z = a * z + b := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hd : DifferentiableOn ℂ (deriv f) D := hf.deriv hD
  have hevent : (deriv f) =ᶠ[𝓝 z₀] fun _ ↦ deriv f z₀ := by
    apply Complex.eventually_eq_of_isLocalMax_norm
    · exact hd.eventually_differentiableAt (hD.mem_nhds (hWD hz₀))
    · filter_upwards [hW.mem_nhds hz₀] with z hz
      change ‖deriv f z‖ ≤ ‖deriv f z₀‖
      rw [hnorm z hz, hnorm z₀ hz₀]
  have heq : EqOn (deriv f) (fun _ ↦ deriv f z₀) D :=
    (hd.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hc (hWD hz₀) hevent
  have hlin : Differentiable ℂ (fun z : ℂ ↦ deriv f z₀ * z) :=
    differentiable_id.const_mul _
  have heq' : EqOn (deriv f) (deriv (fun z : ℂ ↦ deriv f z₀ * z)) D := by
    intro z hz
    simpa using heq hz
  obtain ⟨b, hb⟩ := hD.exists_eq_add_of_deriv_eq hc hf hlin.differentiableOn heq'
  exact ⟨deriv f z₀, b, hnorm z₀ hz₀, hb⟩
theorem affine_coefficients_of_principal_normalization {a b : ℂ}
    (hlim : Tendsto (fun z : ℂ ↦ a * z + b - z) (cobounded ℂ) (𝓝 0)) :
    a = 1 ∧ b = 0 := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hprod : Tendsto (fun z : ℂ ↦ (a * z + b - z) * z⁻¹)
      (cobounded ℂ) (𝓝 0) := by simpa using hlim.mul hinv
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := isBounded_singleton
  have heq : (fun z : ℂ ↦ (a * z + b - z) * z⁻¹) =ᶠ[cobounded ℂ]
      (fun z ↦ (a - 1) + b * z⁻¹) := by
    filter_upwards [hne] with z hz
    simp only [sub_mul, add_mul, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    ring
  have ha_lim : Tendsto (fun z : ℂ ↦ (a - 1) + b * z⁻¹)
      (cobounded ℂ) (𝓝 (a - 1)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul b)
  have ha : a = 1 := sub_eq_zero.mp (tendsto_nhds_unique ha_lim (hprod.congr' heq))
  refine ⟨ha, ?_⟩
  have hb_lim : Tendsto (fun _ : ℂ ↦ b) (cobounded ℂ) (𝓝 0) := by
    simpa [ha] using hlim
  exact tendsto_nhds_unique tendsto_const_nhds hb_lim
theorem eq_id_of_affine_and_principal_normalization {f : ℂ → ℂ}
    {D : Set ℂ} {a b : ℂ} (hD : IsBounded Dᶜ)
    (haffine : ∀ z ∈ D, f z = a * z + b)
    (hlim : Tendsto (fun z : ℂ ↦ f z - z) (cobounded ℂ) (𝓝 0)) :
    ∀ z ∈ D, f z = z := by
  have hmem : ∀ᶠ z : ℂ in cobounded ℂ, z ∈ D := by
    simpa only [eventually_mem_set, isBounded_def, compl_compl] using hD
  have he : (fun z : ℂ ↦ f z - z) =ᶠ[cobounded ℂ] (fun z ↦ a * z + b - z) := by
    filter_upwards [hmem] with z hz
    rw [haffine z hz]
  obtain ⟨ha, hb⟩ := affine_coefficients_of_principal_normalization (hlim.congr' he)
  intro z hz
  simpa [ha, hb] using haffine z hz
theorem affine_of_length_area_estimates {ι : Type*} {f : ℂ → ℂ} {D W : Set ℂ}
    {r s : ι → ℝ} {A : ℝ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hW : IsOpen W) (hne : W.Nonempty) (hbW : IsBounded W) (hWD : W ⊆ D)
    (hi : Integrable (fun z ↦ ‖deriv f z‖) (volume.restrict W))
    (hi2 : Integrable (fun z ↦ ‖deriv f z‖ ^ 2) (volume.restrict W))
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _ in W, (1 : ℝ)) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ z in W, ‖deriv f z‖ ^ 2) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ z in W, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j)) :
    (∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ D, f z = a * z + b) ∧ (∀ j, r j = s j) := by
  let : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.mpr hbW.measure_lt_top.ne
  obtain ⟨hae, heq⟩ := equality_of_estimates hi hi2 hr hs hsource htarget hflux
  have hnorm := norm_deriv_eq_one_of_ae hD hf hW hWD hae
  exact ⟨affine_of_unit_derivative_on_open hD hc hf hW hne hWD hnorm, heq⟩
theorem identity_of_length_area_estimates {ι : Type*} {f : ℂ → ℂ} {D W : Set ℂ}
    {r s : ι → ℝ} {A : ℝ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hDinf : IsBounded Dᶜ)
    (hlim : Tendsto (fun z : ℂ ↦ f z - z) (cobounded ℂ) (𝓝 0))
    (hW : IsOpen W) (hne : W.Nonempty) (hbW : IsBounded W) (hWD : W ⊆ D)
    (hi : Integrable (fun z ↦ ‖deriv f z‖) (volume.restrict W))
    (hi2 : Integrable (fun z ↦ ‖deriv f z‖ ^ 2) (volume.restrict W))
    (hr : Summable (fun j ↦ r j ^ 2)) (hs : Summable (fun j ↦ s j ^ 2))
    (hsource : (∫ _ in W, (1 : ℝ)) + Real.pi * (∑' j, r j ^ 2) ≤ A)
    (htarget : (∫ z in W, ‖deriv f z‖ ^ 2) + Real.pi * (∑' j, s j ^ 2) ≤ A)
    (hflux : 2 * A ≤ 2 * (∫ z in W, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j)) :
    (∀ z ∈ D, f z = z) ∧ (∀ j, r j = s j) := by
  obtain ⟨⟨a, b, _, hab⟩, heq⟩ :=
    affine_of_length_area_estimates hD hc hf hW hne hbW hWD
      hi hi2 hr hs hsource htarget hflux
  exact ⟨eq_id_of_affine_and_principal_normalization hDinf hab hlim, heq⟩
end CircleDomainRigidity.LengthArea
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentControl ===
section
namespace CircleDomainRigidity
public def IsComplementaryComponent (G K : Set Sphere) : Prop :=
  ∃ p ∈ Gᶜ, K = connectedComponentIn Gᶜ p
theorem IsComplementaryComponent.nonempty {G K : Set Sphere}
    (h : IsComplementaryComponent G K) : K.Nonempty := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, mem_connectedComponentIn hp⟩
theorem isCircleDomain_of_component_control
    {G : Set Sphere} (hopen : IsOpen G) (hconn : IsConnected G)
    {B : Type*} (component : B → Set Sphere) (marked : Set B)
    (coverage : ∀ K, IsComplementaryComponent G K → ∃ b, K = component b)
    (collapse : ∀ b, b ∉ marked → ∃ p, component b = {p})
    (filling : ∀ b, b ∈ marked → IsRoundClosedDisk (component b)) :
    IsCircleDomain G := by
  refine ⟨hopen, hconn, ?_⟩
  intro p hp
  obtain ⟨b, hb⟩ := coverage _ ⟨p, hp, rfl⟩
  rw [hb]
  by_cases hb : b ∈ marked
  · exact Or.inr (filling b hb)
  · exact Or.inl (collapse b hb)
theorem eq_zero_of_arbitrarily_small_bound {length C : ℝ}
    (hlength : 0 ≤ length) (hC : 0 ≤ C)
    (hbound : ∀ ε : ℝ, 0 < ε → length ≤ C * ε) : length = 0 := by
  by_contra hne
  have hpos : 0 < length := lt_of_le_of_ne hlength (Ne.symm hne)
  have hden : 0 < C + 1 := by linarith
  have heps : 0 < length / (2 * (C + 1)) :=
    div_pos hpos (mul_pos (by norm_num) hden)
  have hb := hbound _ heps
  have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).mp
    (show length ≤ (C * length) / (2 * (C + 1)) by
      simpa only [mul_div_assoc] using hb)
  nlinarith
theorem singleton_of_arbitrarily_small_dist {X : Type*} [MetricSpace X]
    {K : Set X} (hne : K.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ K, ∀ y ∈ K, ∀ ε : ℝ, 0 < ε → dist x y ≤ C * ε) :
    ∃ x, K = {x} := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hdist := eq_zero_of_arbitrarily_small_bound dist_nonneg hC
      (hbound y hy x hx)
    exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hdist)
  · exact Set.singleton_subset_iff.mpr hx
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentTopology ===
section
open Set Topology
namespace CircleDomainRigidity
theorem IsComplementaryComponent.disjoint_of_ne {G K L : Set Sphere}
    (hK : IsComplementaryComponent G K) (hL : IsComplementaryComponent G L)
    (hne : K ≠ L) : Disjoint K L := by
  obtain ⟨p, _, rfl⟩ := hK
  obtain ⟨q, _, rfl⟩ := hL
  apply Set.disjoint_left.mpr
  intro x hpx hqx
  exact hne ((connectedComponentIn_eq hpx).trans (connectedComponentIn_eq hqx).symm)
theorem countable_complementaryComponents_with_interior (G : Set Sphere) :
    {K : Set Sphere | IsComplementaryComponent G K ∧ (interior K).Nonempty}.Countable := by
  let : TopologicalSpace.SeparableSpace Sphere :=
    (OnePoint.isDenseEmbedding_coe (X := ℂ)).separableSpace
  let A := {K : Set Sphere | IsComplementaryComponent G K ∧ (interior K).Nonempty}
  have hdisj : A.PairwiseDisjoint id := by
    intro K hK L hL hne
    exact hK.1.disjoint_of_ne hL.1 hne
  exact hdisj.countable_of_nonempty_interior (fun _ hK => hK.2)
theorem totallyDisconnected_quotient_complement
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set X) (hG : IsOpen G) (π : X → Y) (hπ : IsQuotientMap π)
    (hsat : π ⁻¹' (π '' G) = G)
    (hfiber : ∀ y, IsConnected (π ⁻¹' {y}))
    (hcomponent : ∀ x ∈ Gᶜ, π ⁻¹' {π x} = connectedComponentIn Gᶜ x) :
    IsTotallyDisconnected (π '' G)ᶜ := by
  have hopen : IsOpen (π '' G) := hπ.isOpen_preimage.mp (by simpa only [hsat] using hG)
  intro A hAB hA y hy z hz
  have hcl : closure A ⊆ (π '' G)ᶜ :=
    hopen.isClosed_compl.closure_subset_iff.mpr hAB
  have hconn : IsConnected (closure A) := (show IsConnected A from ⟨⟨y, hy⟩, hA⟩).closure
  have hpre : IsConnected (π ⁻¹' closure A) :=
    IsCoinducing.isConnected_preimage_of_isClosed hfiber hπ.isCoinducing
      isClosed_closure hconn
  obtain ⟨p, hp⟩ := hπ.surjective y
  obtain ⟨q, hq⟩ := hπ.surjective z
  have hpA : p ∈ π ⁻¹' closure A := by simpa [hp] using subset_closure hy
  have hqA : q ∈ π ⁻¹' closure A := by simpa [hq] using subset_closure hz
  have hpreG : π ⁻¹' closure A ⊆ Gᶜ := by
    intro x hx hxG
    exact hcl hx ⟨x, hxG, rfl⟩
  have hpG : p ∈ Gᶜ := hpreG hpA
  have hsubset := hpre.isPreconnected.subset_connectedComponentIn hpA hpreG
  have hsame : q ∈ π ⁻¹' {π p} := by
    rw [hcomponent p hpG]
    exact hsubset hqA
  simpa only [mem_preimage, mem_singleton_iff, hp, hq] using hsame.symm
theorem totallyDisconnected_of_component_collapse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set X) (hG : IsOpen G) (π : X → Y) (hcont : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Function.Surjective π)
    (hrel : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsTotallyDisconnected (π '' G)ᶜ := by
  have hcomponent (x : X) (hx : x ∈ Gᶜ) :
      π ⁻¹' {π x} = connectedComponentIn Gᶜ x := by
    ext y
    constructor
    · intro hy
      have hxy : π x = π y := (show π y = π x from hy).symm
      rcases (hrel x y).mp hxy with heq | ⟨_, hmem⟩
      · simpa only [← heq] using mem_connectedComponentIn hx
      · exact hmem
    · intro hy
      exact ((hrel x y).mpr (Or.inr ⟨hx, hy⟩)).symm
  have hsingleton (x : X) (hx : x ∈ G) : π ⁻¹' {π x} = {x} := by
    ext y
    constructor
    · intro hy
      rcases (hrel x y).mp (show π x = π y from hy.symm) with hxy | ⟨hx', _⟩
      · exact hxy.symm
      · exact (hx' hx).elim
    · rintro rfl
      rfl
  have hsat : π ⁻¹' (π '' G) = G := by
    ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hxy : x ∈ π ⁻¹' {π y} := heq.symm
      rw [hsingleton y hy] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hfiber (y : Y) : IsConnected (π ⁻¹' {y}) := by
    obtain ⟨x, rfl⟩ := hsurj y
    by_cases hx : x ∈ G
    · rw [hsingleton x hx]
      exact isConnected_singleton
    · rw [hcomponent x hx]
      exact isConnected_connectedComponentIn_iff.mpr hx
  exact totallyDisconnected_quotient_complement G hG π
    (hclosed.isQuotientMap hcont hsurj) hsat hfiber hcomponent
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CollapseRelation ===
section
open Set Topology
namespace CircleDomainRigidity
theorem isClosed_componentCollapseRelation
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : Set X} (hF : IsClosed F) :
    IsClosed {p : X × X | p.1 = p.2 ∨
      (p.1 ∈ F ∧ p.2 ∈ connectedComponentIn F p.1)} := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let K : Set (F × F) := {p |
    ConnectedComponents.mk p.2 = ConnectedComponents.mk p.1}
  have hK : IsClosed K :=
    isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_snd)
      (ConnectedComponents.continuous_coe.comp continuous_fst)
  let valPair : F × F → X × X := fun p => (p.1.val, p.2.val)
  have hval : Continuous valPair :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have himage : IsClosed (valPair '' K) := (hK.isCompact.image hval).isClosed
  have hdiag : IsClosed {p : X × X | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  convert hdiag.union himage using 1
  ext p
  constructor
  · rintro (heq | ⟨hx, hy⟩)
    · exact Or.inl heq
    · right
      rw [connectedComponentIn_eq_image hx] at hy
      obtain ⟨y, hy, hvaly⟩ := hy
      refine ⟨(⟨p.1, hx⟩, y), ?_, ?_⟩
      · exact ConnectedComponents.coe_eq_coe'.mpr hy
      · exact Prod.ext rfl hvaly
  · rintro (heq | ⟨⟨x, y⟩, hxy, hpair⟩)
    · exact Or.inl heq
    · have hx : x.val = p.1 := congrArg Prod.fst hpair
      have hy : y.val = p.2 := congrArg Prod.snd hpair
      right
      refine ⟨hx ▸ x.property, ?_⟩
      have hmem : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.mp hxy
      have hin : y.val ∈ connectedComponentIn F x.val := by
        rw [connectedComponentIn_eq_image x.property]
        exact ⟨y, hmem, rfl⟩
      simpa only [hx, hy] using hin
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryBumping ===
section
open Set Topology
namespace CircleDomainRigidity
theorem component_meets_frontier
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] {F : Set X} (hF : IsClosed F) (hproper : F ≠ univ)
    {x : X} (hx : x ∈ F) :
    (connectedComponentIn F x ∩ frontier F).Nonempty := by
  classical
  by_contra hnonempty
  have hdisj : Disjoint (frontier F) (connectedComponentIn F x) :=
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnonempty)).symm
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let xf : F := ⟨x, hx⟩
  let K : Set F := (Subtype.val : F → X) ⁻¹' frontier F
  have hK : IsClosed K := isClosed_frontier.preimage continuous_subtype_val
  have hd : Disjoint K (connectedComponent xf) := by
    apply Set.disjoint_left.mpr
    intro z hzK hzC
    apply Set.disjoint_left.mp hdisj hzK
    rw [connectedComponentIn_eq_image hx]
    exact ⟨z, hzC, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen xf] at hd
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subfamily_closed
    (fun U : {U : Set F // IsClopen U ∧ xf ∈ U} => U.val)
    (fun U => U.property.1.isClosed) (Set.disjoint_iff_inter_eq_empty.mp hd)
  let U : Set F := ⋂ V ∈ s, (V : Set F)
  have hU : IsClopen U := isClopen_biInter_finset fun V _ => V.property.1
  have hxU : xf ∈ U := mem_iInter₂.mpr fun V _ => V.property.2
  let W : Set X := (Subtype.val : F → X) '' U
  have hWclosed : IsClosed W := hF.isClosedMap_subtype_val U hU.isClosed
  have hWF : W ⊆ F := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hWint : W ⊆ interior F := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hzi
    have hzK : z ∈ K := ⟨subset_closure z.property, hzi⟩
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hzK hz
  obtain ⟨O, hO, hWO⟩ :=
    Topology.IsInducing.subtypeVal.image_eq_isOpen_inter_range hU.isOpen
  change W = O ∩ range (Subtype.val : F → X) at hWO
  have hWeq : W = O ∩ interior F := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨(hWO ▸ hz).1, hWint hz⟩
    · intro z hz
      rw [hWO]
      exact ⟨hz.1, ⟨⟨z, interior_subset hz.2⟩, rfl⟩⟩
  have hWopen : IsOpen W := hWeq ▸ hO.inter isOpen_interior
  have hWuniv : W = univ := (show IsClopen W from ⟨hWclosed, hWopen⟩).eq_univ
    ⟨x, xf, hxU, rfl⟩
  apply hproper
  apply Set.eq_univ_of_univ_subset
  rw [← hWuniv]
  exact hWF
theorem continuum_subset_closed_of_totallyDisconnected
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {C F B : Set X} (hC : IsCompact C) (hconn : IsConnected C)
    (hnt : C.Nontrivial) (hF : IsClosed F) (hB : IsTotallyDisconnected B)
    (hsub : C ⊆ F ∪ B) : C ⊆ F := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : PreconnectedSpace C := Subtype.preconnectedSpace hconn.isPreconnected
  intro x hx
  by_contra hxF
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  let xc : C := ⟨x, hx⟩
  let yc : C := ⟨y, hy⟩
  let O : Set C := ((Subtype.val : C → X) ⁻¹' F)ᶜ ∩ {yc}ᶜ
  have hO : IsOpen O := (hF.preimage continuous_subtype_val).isOpen_compl.inter
    isClosed_singleton.isOpen_compl
  have hxO : xc ∈ O := ⟨hxF, fun h => hyx (congrArg Subtype.val h).symm⟩
  obtain ⟨N, hNnhds, hNclosed, hNO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
  have hxN : xc ∈ N := mem_of_mem_nhds hNnhds
  have hNproper : N ≠ univ := by
    intro h
    have hyN : yc ∈ N := by rw [h]; trivial
    exact (hNO hyN).2 rfl
  obtain ⟨z, hzC, hzfront⟩ := component_meets_frontier hNclosed hNproper hxN
  have hconnN : IsPreconnected (connectedComponentIn N xc) :=
    isPreconnected_connectedComponentIn
  have himageB : (Subtype.val : C → X) '' connectedComponentIn N xc ⊆ B := by
    rintro _ ⟨w, hw, rfl⟩
    have hwN := connectedComponentIn_subset N xc hw
    exact (hsub w.property).resolve_left (hNO hwN).1
  have hsingle := hB _ himageB (hconnN.image _ continuous_subtype_val.continuousOn)
  have hzxeq : z.val = x := hsingle ⟨z, hzC, rfl⟩
    ⟨xc, mem_connectedComponentIn hxN, rfl⟩
  have hzxc : z = xc := Subtype.ext hzxeq
  have hxfront : xc ∈ frontier N := hzxc ▸ hzfront
  exact hxfront.2 (mem_interior_iff_mem_nhds.mpr hNnhds)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FinitelySuslinian ===
section
open Set Filter Metric
open scoped Topology
namespace CircleDomainRigidity
public def HasFiniteLargeContinuumBound (X : Type*) [MetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Finset (Set X),
    (∀ C ∈ S, IsCompact C ∧ IsConnected C ∧ ε ≤ diam C) →
    (∀ C ∈ S, ∀ D ∈ S, C ≠ D → Disjoint C D) → S.card ≤ N
theorem finite_large_continuum_bound_of_measure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ]
    (hpayment : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ C : Set X, IsCompact C → IsConnected C → ε ≤ diam C → δ ≤ μ.real C) :
    HasFiniteLargeContinuumBound X := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hpay⟩ := hpayment ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (μ.real univ / δ)
  refine ⟨N, ?_⟩
  intro S hS hdisj
  have hsum : (S.card : ℝ) * δ ≤ ∑ C ∈ S, μ.real C := by
    calc
      (S.card : ℝ) * δ = ∑ C ∈ S, δ := by simp
      _ ≤ ∑ C ∈ S, μ.real C :=
        Finset.sum_le_sum (fun C hC => hpay C (hS C hC).1 (hS C hC).2.1 (hS C hC).2.2)
  have htotal : (∑ C ∈ S, μ.real C) ≤ μ.real univ :=
    MeasureTheory.sum_measureReal_le_measureReal_univ
      (fun C hC => (hS C hC).1.isClosed.measurableSet) hdisj
  have hcard : (S.card : ℝ) ≤ μ.real univ / δ :=
    (le_div_iff₀ hδ).mpr (hsum.trans htotal)
  exact_mod_cast (hcard.trans_lt hN).le
private theorem finite_large_continuum_family {X : Type*} [MetricSpace X]
    (hbound : HasFiniteLargeContinuumBound X) {ε : ℝ} (hε : 0 < ε)
    {S : Set (Set X)}
    (hS : ∀ C ∈ S, IsCompact C ∧ IsConnected C ∧ ε ≤ diam C)
    (hdisj : S.Pairwise Disjoint) : S.Finite := by
  classical
  obtain ⟨N, hN⟩ := hbound ε hε
  by_contra hinf
  obtain ⟨T, hTS, hcard⟩ := (show S.Infinite from hinf).exists_subset_card_eq (N + 1)
  have hle := hN T (fun C hC => hS C (hTS hC))
    (fun C hC D hD hne => hdisj (hTS hC) (hTS hD) hne)
  omega
private theorem closed_componentIn {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty
theorem countable_disjoint_nontrivial_subcontinua {X : Type*} [MetricSpace X]
    (hbound : HasFiniteLargeContinuumBound X) {S : Set (Set X)}
    (hS : ∀ C ∈ S, IsCompact C ∧ IsConnected C ∧ C.Nontrivial)
    (hdisj : S.Pairwise Disjoint) : S.Countable := by
  let T : ℕ → Set (Set X) := fun n => {C ∈ S | 1 / ((n : ℝ) + 1) ≤ diam C}
  have hfinite (n : ℕ) : (T n).Finite :=
    finite_large_continuum_family hbound (by positivity)
      (fun C hC => ⟨(hS C hC.1).1, (hS C hC.1).2.1, hC.2⟩)
      (hdisj.mono (fun _ hC => hC.1))
  apply (Set.countable_iUnion (fun n => (hfinite n).countable)).mono
  intro C hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (diam_pos (hS C hC).2.2 (hS C hC).1.isBounded)
  exact mem_iUnion.mpr ⟨n, hC, hn.le⟩
theorem countable_nontrivial_connectedComponents {X : Type*} [MetricSpace X]
    [CompactSpace X] (hbound : HasFiniteLargeContinuumBound X) :
    {C : Set X | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}.Countable := by
  apply countable_disjoint_nontrivial_subcontinua hbound
  · rintro C ⟨⟨x, rfl⟩, hC⟩
    exact ⟨isClosed_connectedComponent.isCompact, isConnected_connectedComponent, hC⟩
  · rintro C ⟨⟨x, rfl⟩, hx⟩ D ⟨⟨y, rfl⟩, hy⟩ hne
    apply Set.disjoint_left.mpr
    intro z hxz hyz
    exact hne ((connectedComponent_eq hxz).trans (connectedComponent_eq hyz).symm)
theorem closedBall_component_mem_nhds {X : Type*} [MetricSpace X]
    [CompactSpace X] [PreconnectedSpace X]
    (hbound : HasFiniteLargeContinuumBound X) (x : X) {r : ℝ} (hr : 0 < r) :
    connectedComponentIn (closedBall x r) x ∈ 𝓝 x := by
  classical
  let F := closedBall x r
  let C₀ := connectedComponentIn F x
  by_cases hproper : F = univ
  · change C₀ ∈ 𝓝 x
    simp only [C₀, hproper, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
    exact univ_mem
  have hF : IsClosed F := isClosed_closedBall
  let S : Set (Set X) := {C | ∃ y ∈ ball x (r / 2), C = connectedComponentIn F y}
  have hyF {y : X} (hy : y ∈ ball x (r / 2)) : y ∈ F := by
    change dist y x ≤ r
    have hdist : dist y x < r / 2 := hy
    linarith
  have hS : ∀ C ∈ S, IsCompact C ∧ IsConnected C ∧ r / 2 ≤ diam C := by
    rintro C ⟨y, hy, rfl⟩
    have hc : IsCompact (connectedComponentIn F y) := (closed_componentIn hF y).isCompact
    have hconn : IsConnected (connectedComponentIn F y) :=
      isConnected_connectedComponentIn_iff.mpr (hyF hy)
    obtain ⟨z, hzC, hzfront⟩ := component_meets_frontier hF hproper (hyF hy)
    have hzdist : dist z x = r := frontier_closedBall_subset_sphere hzfront
    have hyDist : dist y x < r / 2 := hy
    have hdiam := dist_le_diam_of_mem hc.isBounded hzC (mem_connectedComponentIn (hyF hy))
    have htri := dist_triangle z y x
    exact ⟨hc, hconn, by linarith⟩
  have hdisj : S.Pairwise Disjoint := by
    rintro C ⟨y, hy, rfl⟩ D ⟨z, hz, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro w hwy hwz
    exact hne ((connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwz).symm)
  have hSfinite : S.Finite := finite_large_continuum_family hbound (by positivity) hS hdisj
  let B : Set X := ⋃₀ (S \ {C₀})
  have hBclosed : IsClosed B :=
    by simpa only [B, sUnion_eq_biUnion] using (hSfinite.subset sdiff_subset).isClosed_biUnion (fun C hC => (hS C hC.1).1.isClosed)
  have hxnotB : x ∉ B := by
    rintro ⟨C, hC, hxC⟩
    have hne : C ≠ C₀ := by simpa using hC.2
    obtain ⟨y, hy, rfl⟩ := hC.1
    exact hne (connectedComponentIn_eq hxC)
  have hVnhds : ball x (r / 2) ∩ Bᶜ ∈ 𝓝 x :=
    inter_mem (ball_mem_nhds x (by positivity)) (hBclosed.isOpen_compl.mem_nhds hxnotB)
  apply Filter.mem_of_superset hVnhds
  rintro y ⟨hy, hyB⟩
  have hCy : connectedComponentIn F y ∈ S := ⟨y, hy, rfl⟩
  have hyelem := mem_connectedComponentIn (hyF hy)
  have heq : connectedComponentIn F y = C₀ := by
    by_contra hne
    apply hyB
    exact ⟨connectedComponentIn F y, ⟨hCy, by simpa using hne⟩, hyelem⟩
  change y ∈ C₀
  rwa [← heq]
theorem locallyConnectedSpace_of_finite_large_continuum_bound
    {X : Type*} [MetricSpace X] [CompactSpace X] [PreconnectedSpace X]
    (hbound : HasFiniteLargeContinuumBound X) : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact ⟨connectedComponentIn (closedBall x r) x,
    closedBall_component_mem_nhds hbound x hr, isPreconnected_connectedComponentIn,
    (connectedComponentIn_subset _ _).trans hsub⟩
theorem HasFiniteLargeContinuumBound.subtype {X : Type*} [MetricSpace X]
    (hbound : HasFiniteLargeContinuumBound X) (K : Set X) :
    HasFiniteLargeContinuumBound K := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := hbound ε hε
  refine ⟨N, ?_⟩
  intro S hS hdisj
  let e : Set K → Set X := Set.image Subtype.val
  have he : Function.Injective e := Subtype.val_injective.image_injective
  have hiso : Isometry ((↑) : K → X) := fun _ _ => rfl
  have hle := hN (S.image e) (by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hc, hconn, hdiam⟩ := hS D hD
    refine ⟨hc.image continuous_subtype_val,
      hconn.image Subtype.val continuous_subtype_val.continuousOn, ?_⟩
    simpa only [e, hiso.diam_image] using hdiam) (by
    intro C hC D hD hne
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hD
    exact (Set.disjoint_image_iff Subtype.val_injective).mpr
      (hdisj C' hC' D' hD' (fun h => hne (congrArg e h))))
  rwa [Finset.card_image_of_injective S he] at hle
theorem locallyConnected_subcontinuum_of_finite_large_continuum_bound
    {X : Type*} [MetricSpace X] (hbound : HasFiniteLargeContinuumBound X)
    {K : Set X} (hK : IsCompact K) (hconn : IsConnected K) :
    LocallyConnectedSpace K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : PreconnectedSpace K := Subtype.preconnectedSpace hconn.isPreconnected
  exact locallyConnectedSpace_of_finite_large_continuum_bound (hbound.subtype K)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.NullImage ===
section
open Set MeasureTheory Metric Function
open scoped ENNReal
namespace CircleDomainRigidity
theorem null_image_of_connected_open_oscillation
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.OuterRegular] {F : Set X} (hF : μ F = 0) (v : X → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hosc : ∀ U : Set X, IsOpen U → IsConnected U →
      ∀ x ∈ F ∩ U, ∀ y ∈ F ∩ U, |v x - v y| ≤ A * μ.real U) :
    volume (v '' F) = 0 := by
  classical
  have hbound (O : Set X) (hFO : F ⊆ O) (hO : IsOpen O) :
      volume (v '' F) ≤ ENNReal.ofReal A * μ O := by
    let C : Set (Set X) := {U | ∃ x ∈ O, U = connectedComponentIn O x}
    have hC (U : Set X) (hU : U ∈ C) : IsOpen U ∧ IsConnected U ∧ U ⊆ O := by
      obtain ⟨x, hx, rfl⟩ := hU
      exact ⟨hO.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hx,
        connectedComponentIn_subset O x⟩
    have hd : C.PairwiseDisjoint id := by
      rintro U ⟨x, hx, rfl⟩ V ⟨y, hy, rfl⟩ hne
      apply Set.disjoint_left.mpr
      intro z hzx hzy
      exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
    have hcount : C.Countable := hd.countable_of_nonempty_interior (fun U hU => by
      change (interior U).Nonempty
      rw [(hC U hU).1.interior_eq]
      exact (hC U hU).2.1.nonempty)
    let : Countable C := hcount.to_subtype
    have hcover : v '' F ⊆ ⋃ U : C, v '' (F ∩ U.val) := by
      rintro _ ⟨x, hx, rfl⟩
      let U : C := ⟨connectedComponentIn O x, x, hFO hx, rfl⟩
      exact mem_iUnion.mpr ⟨U, x, ⟨hx, mem_connectedComponentIn (hFO hx)⟩, rfl⟩
    have hpiece (U : C) : volume (v '' (F ∩ U.val)) ≤ ENNReal.ofReal A * μ U.val := by
      calc
        _ ≤ ediam (v '' (F ∩ U.val)) := Real.volume_le_diam _
        _ ≤ ENNReal.ofReal (A * μ.real U.val) := by
          apply Metric.ediam_le
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (hosc U.val (hC _ U.property).1
            (hC _ U.property).2.1 x hx y hy)
        _ = ENNReal.ofReal A * μ U.val := by
          rw [ENNReal.ofReal_mul hA, ofReal_measureReal]
    have hdc : Pairwise (Disjoint on fun U : C => U.val) := by
      intro U V hne
      exact hd U.property V.property (fun heq => hne (Subtype.ext heq))
    have hunion : (⋃ U : C, U.val) = O := by
      apply Subset.antisymm
      · exact iUnion_subset (fun U => (hC _ U.property).2.2)
      · intro x hx
        exact mem_iUnion.mpr ⟨⟨connectedComponentIn O x, x, hx, rfl⟩,
          mem_connectedComponentIn hx⟩
    calc
      volume (v '' F) ≤ volume (⋃ U : C, v '' (F ∩ U.val)) := measure_mono hcover
      _ ≤ ∑' U : C, volume (v '' (F ∩ U.val)) := measure_iUnion_le _
      _ ≤ ∑' U : C, ENNReal.ofReal A * μ U.val := ENNReal.tsum_le_tsum hpiece
      _ = ENNReal.ofReal A * ∑' U : C, μ U.val := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal A * μ O := by
        rw [← measure_iUnion hdc (fun U => (hC _ U.property).1.measurableSet), hunion]
  have hzero : volume (v '' F) ≤ ENNReal.ofReal A * μ F := by
    by_cases hAz : ENNReal.ofReal A = 0
    · simpa only [hAz, zero_mul] using hbound univ (subset_univ _) isOpen_univ
    · rw [F.measure_eq_iInf_isOpen μ]
      simp_rw [ENNReal.mul_iInf_of_ne hAz ENNReal.ofReal_ne_top]
      exact le_iInf (fun U => le_iInf (fun hFU => le_iInf (fun hU => hbound U hFU hU)))
  rw [hF, mul_zero] at hzero
  exact le_antisymm hzero bot_le
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LocalNullImage ===
section
open Set MeasureTheory Metric
namespace CircleDomainRigidity
theorem null_image_inter_open_of_connected_open_oscillation
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.OuterRegular] {F V : Set X} (hV : IsOpen V) (hF : μ (F ∩ V) = 0)
    (v : X → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hosc : ∀ U : Set X, U ⊆ V → IsOpen U → IsConnected U →
      ∀ x ∈ F ∩ U, ∀ y ∈ F ∩ U, |v x - v y| ≤ A * μ.real U) :
    volume (v '' (F ∩ V)) = 0 := by
  let ν : Measure V := μ.comap Subtype.val
  let : LocallyConnectedSpace V := hV.locallyConnectedSpace
  have hemb : MeasurableEmbedding (Subtype.val : V → X) :=
    MeasurableEmbedding.subtype_coe hV.measurableSet
  let : ν.OuterRegular := Measure.OuterRegular.comap' μ continuous_subtype_val hemb
  let Fv : Set V := Subtype.val ⁻¹' F
  have hnull : ν Fv = 0 := by
    rw [show ν Fv = μ (Subtype.val '' Fv) from hemb.comap_apply μ Fv]
    simpa only [Fv, Subtype.image_preimage_coe, inter_comm] using hF
  have hoscV : ∀ U : Set V, IsOpen U → IsConnected U →
      ∀ x ∈ Fv ∩ U, ∀ y ∈ Fv ∩ U,
        |v x.val - v y.val| ≤ A * ν.real U := by
    intro U hU hconn x hx y hy
    have hsub : Subtype.val '' U ⊆ V := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    have hopen : IsOpen (Subtype.val '' U) := hV.isOpenMap_subtype_val U hU
    have hconnected : IsConnected (Subtype.val '' U) :=
      hconn.image Subtype.val continuous_subtype_val.continuousOn
    have hb := hosc _ hsub hopen hconnected x.val
      ⟨hx.1, x, hx.2, rfl⟩ y.val ⟨hy.1, y, hy.2, rfl⟩
    have hmeasure : ν.real U = μ.real (Subtype.val '' U) := by
      simp only [measureReal_def, ν, hemb.comap_apply]
    rwa [hmeasure]
  have hz := null_image_of_connected_open_oscillation hnull
    (fun x : V => v x.val) hA hoscV
  have himage : (fun x : V => v x.val) '' Fv = v '' (F ∩ V) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hxF, hxV⟩, rfl⟩
      exact ⟨⟨x, hxV⟩, hxF, rfl⟩
  rwa [himage] at hz
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ArcNullImage ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
public def HasSimpleArcsInConnectedOpens (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → IsConnected U →
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ γ : Path x y, Function.Injective γ ∧ Set.range γ ⊆ U
theorem null_image_of_simple_arc_payment
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [LocallyConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.OuterRegular] (harcs : HasSimpleArcsInConnectedOpens X)
    {F V : Set X} (hV : IsOpen V) (hF : μ (F ∩ V) = 0)
    (v : X → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hpay : ∀ x ∈ F ∩ V, ∀ y ∈ F ∩ V,
      ∀ γ : Path x y, Function.Injective γ → range γ ⊆ V →
        |v x - v y| ≤ A * μ.real (range γ)) :
    volume (v '' (F ∩ V)) = 0 := by
  apply null_image_inter_open_of_connected_open_oscillation hV hF v hA
  intro U hUV hU hconn x hx y hy
  by_cases hxy : x = y
  · subst y
    simpa only [sub_self, abs_zero] using
      mul_nonneg hA (measureReal_nonneg (μ := μ) (s := U))
  obtain ⟨γ, hγ, hγU⟩ := harcs U hU hconn x hx.2 y hy.2 hxy
  exact (hpay x ⟨hx.1, hUV hx.2⟩ y ⟨hy.1, hUV hy.2⟩ γ hγ
    (hγU.trans hUV)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hγU) hA)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CircleNullImage ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
theorem volume_addCircle_image_eq_zero {A : Set ℝ} (hA : volume A = 0) :
    volume (((↑) : ℝ → AddCircle (1 : ℝ)) '' A) = 0 := by
  have hpiece (a : ℝ) :
      volume (((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ Ioc a (a + 1))) = 0 := by
    let e := AddCircle.measurableEquivIoc (1 : ℝ) a
    let S : Set (Ioc a (a + 1)) := Subtype.val ⁻¹' A
    have he : MeasurePreserving e volume (volume.comap Subtype.val) :=
      AddCircle.measurePreserving_equivIoc (1 : ℝ)
    have hset : e ⁻¹' S = ((↑) : ℝ → AddCircle (1 : ℝ)) '' (A ∩ Ioc a (a + 1)) := by
      ext y
      constructor
      · intro hy
        refine ⟨(e y).val, ⟨hy, (e y).property⟩, ?_⟩
        exact AddCircle.coe_equivIoc
      · rintro ⟨x, hx, rfl⟩
        change (AddCircle.equivIoc (1 : ℝ) a (x : AddCircle (1 : ℝ))).val ∈ A
        rw [AddCircle.equivIoc_coe_eq hx.2]
        exact hx.1
    rw [← hset, he.measure_preimage_equiv S,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
    apply measure_mono_null _ hA
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hcover : ((↑) : ℝ → AddCircle (1 : ℝ)) '' A ⊆
      ⋃ k : ℤ, ((↑) : ℝ → AddCircle (1 : ℝ)) ''
        (A ∩ Ioc ((k : ℝ) - 1) ((k : ℝ) - 1 + 1)) := by
    rintro y ⟨x, hx, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨⌈x⌉, x, ⟨hx, ?_⟩, rfl⟩
    have hlo := Int.ceil_lt_add_one x
    have hhi := Int.le_ceil x
    constructor <;> linarith
  apply measure_mono_null hcover
  exact measure_iUnion_null (fun k => hpiece ((k : ℝ) - 1))
theorem volume_eq_zero_of_countable_real_branches
    {X : Type*} (F : Set X) (w : X → AddCircle (1 : ℝ))
    (V : ℕ → Set X) (v : ℕ → X → ℝ)
    (hcover : F ⊆ ⋃ n, V n)
    (hbranch : ∀ n, ∀ x ∈ F ∩ V n, (v n x : AddCircle (1 : ℝ)) = w x)
    (hnull : ∀ n, volume (v n '' (F ∩ V n)) = 0) :
    volume (w '' F) = 0 := by
  have himage : w '' F ⊆ ⋃ n,
      ((↑) : ℝ → AddCircle (1 : ℝ)) '' (v n '' (F ∩ V n)) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨n, v n x, ⟨x, ⟨hx, hn⟩, rfl⟩, hbranch n x ⟨hx, hn⟩⟩
  exact measure_mono_null himage
    (measure_iUnion_null (fun n => volume_addCircle_image_eq_zero (hnull n)))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ComponentTrace ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
public def nontrivialComponentLocus (X : Type*) [TopologicalSpace X] : Set X :=
  {x | (connectedComponent x).Nontrivial}
theorem volume_trace_nontrivialComponentLocus_eq_zero
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (hbound : HasFiniteLargeContinuumBound X) (F : Set X)
    (w : X → AddCircle (1 : ℝ))
    (hnull : ∀ C : Set X, (∃ x, C = connectedComponent x) → C.Nontrivial →
      volume (w '' (F ∩ C)) = 0) :
    volume (w '' (F ∩ nontrivialComponentLocus X)) = 0 := by
  let S : Set (Set X) := {C | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}
  have hS : S.Countable := countable_nontrivial_connectedComponents hbound
  have hcover : w '' (F ∩ nontrivialComponentLocus X) ⊆
      ⋃ C ∈ S, w '' (F ∩ C) := by
    rintro t ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨connectedComponent x,
      mem_iUnion.mpr ⟨⟨⟨x, rfl⟩, hx.2⟩, x, ⟨hx.1, mem_connectedComponent⟩, rfl⟩⟩
  apply measure_mono_null hcover
  exact (measure_biUnion_null_iff hS).mpr (fun C hC => hnull C hC.1 hC.2)
theorem ae_new_level_avoids_nontrivial_components
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (hbound : HasFiniteLargeContinuumBound X) (F : Set X)
    (w : X → AddCircle (1 : ℝ)) (H : AddCircle (1 : ℝ) → Set X)
    (hlevel : ∀ x ∈ F, ∀ t, x ∈ H t ↔ w x = t)
    (hnull : ∀ C : Set X, (∃ x, C = connectedComponent x) → C.Nontrivial →
      volume (w '' (F ∩ C)) = 0) :
    ∀ᵐ t ∂volume, ∀ x ∈ F ∩ H t, x ∉ nontrivialComponentLocus X := by
  have hn := volume_trace_nontrivialComponentLocus_eq_zero hbound F w hnull
  have hae : ∀ᵐ t ∂volume, t ∉ w '' (F ∩ nontrivialComponentLocus X) :=
    (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hn))
  filter_upwards [hae] with t ht
  intro x hx hnontrivial
  exact ht ⟨x, ⟨hx.1, hnontrivial⟩, (hlevel x hx.1 t).mp hx.2⟩
theorem ae_product_compatibility_of_ae_sections
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [SFinite ν]
    (P : AddCircle (1 : ℝ) → T → Prop)
    (hP : MeasurableSet {z : AddCircle (1 : ℝ) × T | P z.1 z.2})
    (hsections : ∀ᵐ s ∂ν, ∀ᵐ t ∂volume, P t s) :
    ∀ᵐ z ∂(volume.prod ν), P z.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae hP).mpr
  exact (Measure.ae_ae_comm hP).mpr hsections
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LusinInput ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
public def FiniteTorusAnalyticMeasurability : Prop :=
  ∀ (d : ℕ) (E : Set (UnitAddCircle × (Fin d → UnitAddCircle))),
    AnalyticSet E →
      NullMeasurableSet E (volume.prod (Measure.pi (fun _ : Fin d => volume)))
theorem nontrivialComponentInLocus_eq_image
    {X : Type*} [TopologicalSpace X] (A : Set X) :
    {x | (connectedComponentIn A x).Nontrivial} =
      Subtype.val '' nontrivialComponentLocus A := by
  ext x
  constructor
  · intro hx
    change (connectedComponentIn A x).Nontrivial at hx
    have hxA : x ∈ A := by
      by_contra hn
      exact Set.not_nontrivial_empty (connectedComponentIn_eq_empty hn ▸ hx)
    rw [connectedComponentIn_eq_image hxA] at hx
    exact ⟨⟨x, hxA⟩, nontrivial_of_image _ _ hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    change (connectedComponentIn A x.val).Nontrivial
    rw [connectedComponentIn_eq_image x.property]
    exact hx.image Subtype.val_injective
theorem volume_trace_nontrivialComponentInLocus_eq_zero
    {X : Type*} [MetricSpace X] (A : Set X) [CompactSpace A]
    (hbound : HasFiniteLargeContinuumBound A) (F : Set X)
    (w : X → UnitAddCircle)
    (hnull : ∀ C : Set A, (∃ x, C = connectedComponent x) → C.Nontrivial →
      volume ((fun x : A => w x) '' ((Subtype.val ⁻¹' F) ∩ C)) = 0) :
    volume (w '' (F ∩ {x | (connectedComponentIn A x).Nontrivial})) = 0 := by
  have hn := volume_trace_nontrivialComponentLocus_eq_zero hbound
    (Subtype.val ⁻¹' F) (fun x : A => w x) hnull
  have heq : w '' (F ∩ {x | (connectedComponentIn A x).Nontrivial}) =
      (fun x : A => w x) '' ((Subtype.val ⁻¹' F) ∩ nontrivialComponentLocus A) := by
    rw [nontrivialComponentInLocus_eq_image]
    ext t
    constructor
    · rintro ⟨x, ⟨hxF, y, hy, rfl⟩, ht⟩
      exact ⟨y, ⟨hxF, hy⟩, ht⟩
    · rintro ⟨x, ⟨hxF, hxC⟩, ht⟩
      exact ⟨x, ⟨hxF, x, hxC, rfl⟩, ht⟩
  rwa [heq]
theorem product_null_of_nullMeasurable_swapped_sections
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {E : Set (A × B)} (hE : NullMeasurableSet E (μ.prod ν))
    (hsections : ∀ᵐ y ∂ν, μ ((fun x => (x, y)) ⁻¹' E) = 0) :
    (μ.prod ν) E = 0 := by
  have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have hpre : NullMeasurableSet (Prod.swap ⁻¹' E) (ν.prod μ) :=
    hE.preimage hswap.quasiMeasurePreserving
  have hzero : (ν.prod μ) (Prod.swap ⁻¹' E) = 0 :=
    product_null_of_nullMeasurable_sections hpre hsections
  rw [hswap.measure_preimage hE] at hzero
  exact hzero
theorem nullMeasurableSet_freeComponentFailure
    {X Λ : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hLusin : FiniteTorusAnalyticMeasurability) (d : ℕ)
    {F : Set X} (hF : MeasurableSet F)
    {Rnew : Set (X × UnitAddCircle)} (hnew : IsClosed Rnew)
    {R : Λ → Set (X × UnitAddCircle)} (hR : ∀ l, IsClosed (R l))
    (labels : Fin d → Λ) :
    NullMeasurableSet (freeComponentFailure F Rnew R labels)
      (volume.prod (Measure.pi (fun _ : Fin d => volume))) :=
  hLusin d _ (analyticSet_freeComponentFailure hF hnew hR labels)
theorem measure_new_level_failure_eq_zero
    {X Λ : Type*} [MetricSpace X] [CompactSpace X]
    (F : Set X) (Rnew : Set (X × UnitAddCircle))
    (R : Λ → Set (X × UnitAddCircle)) (d : ℕ) (labels : Fin d → Λ)
    (θ : Fin d → UnitAddCircle) (w : X → UnitAddCircle)
    (hlevel : ∀ x ∈ F, ∀ t, (x, t) ∈ Rnew ↔ w x = t)
    (hA : IsClosed {x | (x, θ) ∈ finiteLevelUnionGraph R labels})
    (hbound : HasFiniteLargeContinuumBound
      {x | (x, θ) ∈ finiteLevelUnionGraph R labels})
    (hnull : ∀ C : Set {x | (x, θ) ∈ finiteLevelUnionGraph R labels},
      (∃ x, C = connectedComponent x) → C.Nontrivial →
      volume ((fun x : {x | (x, θ) ∈ finiteLevelUnionGraph R labels} => w x) ''
        ((Subtype.val ⁻¹' F) ∩ C)) = 0) :
    volume ((fun t => (t, θ)) ⁻¹' freeComponentFailure F Rnew R labels) = 0 := by
  let A := {x | (x, θ) ∈ finiteLevelUnionGraph R labels}
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have htrace := volume_trace_nontrivialComponentInLocus_eq_zero A hbound F w hnull
  apply measure_mono_null (t := w '' (F ∩ {x | (connectedComponentIn A x).Nontrivial})) _ htrace
  intro t ht
  obtain ⟨⟨x, t', θ'⟩, hx, heq⟩ := ht
  cases heq
  exact ⟨x, ⟨hx.1, hx.2.2⟩, (hlevel x hx.1 t).mp hx.2.1⟩
theorem measure_freeComponentFailure_eq_zero
    {X Λ : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (hLusin : FiniteTorusAnalyticMeasurability) (d : ℕ)
    {F : Set X} (hF : MeasurableSet F)
    {Rnew : Set (X × UnitAddCircle)} (hnew : IsClosed Rnew)
    {R : Λ → Set (X × UnitAddCircle)} (hR : ∀ l, IsClosed (R l))
    (labels : Fin d → Λ) (w : X → UnitAddCircle)
    (hlevel : ∀ x ∈ F, ∀ t, (x, t) ∈ Rnew ↔ w x = t)
    (hgood : ∀ᵐ θ ∂Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)),
      HasFiniteLargeContinuumBound {x | (x, θ) ∈ finiteLevelUnionGraph R labels} ∧
      ∀ C : Set {x | (x, θ) ∈ finiteLevelUnionGraph R labels},
        (∃ x, C = connectedComponent x) → C.Nontrivial →
        volume ((fun x : {x | (x, θ) ∈ finiteLevelUnionGraph R labels} => w x) ''
          ((Subtype.val ⁻¹' F) ∩ C)) = 0) :
    (volume.prod (Measure.pi (fun _ : Fin d => volume)))
      (freeComponentFailure F Rnew R labels) = 0 := by
  apply product_null_of_nullMeasurable_swapped_sections
    (nullMeasurableSet_freeComponentFailure hLusin d hF hnew hR labels)
  filter_upwards [hgood] with θ hθ
  have hA : IsClosed {x | (x, θ) ∈ finiteLevelUnionGraph R labels} :=
    (isClosed_finiteLevelUnionGraph hR labels).preimage
      (continuous_id.prodMk continuous_const)
  exact measure_new_level_failure_eq_zero F Rnew R d labels θ w hlevel hA hθ.1 hθ.2
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AnalyticWordBranch ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def baireWordCylinder (s : List ℕ) : Set (ℕ → ℕ) :=
    {b | PiNat.res b s.length = s}
 theorem baireWordCylinder_nil : baireWordCylinder [] = univ := by
  ext b
  simp [baireWordCylinder]
 theorem baireWordCylinder_children (s : List ℕ) :
    (⋃ k, baireWordCylinder (k::s)) = baireWordCylinder s := by
  ext b
  simp only [mem_iUnion,baireWordCylinder,mem_ofPred_eq,List.length_cons,PiNat.res_succ]
  constructor
  · rintro ⟨k,hk⟩
    exact (List.cons.inj hk).2
  · intro hb
    exact ⟨b s.length,by rw [hb]⟩
 theorem isOpen_baireWordCylinder (s : List ℕ) : IsOpen (baireWordCylinder s) := by
  induction s with
  | nil => rw [baireWordCylinder_nil]; exact isOpen_univ
  | cons k s ih =>
    have he : baireWordCylinder (k::s) =
        (fun b : ℕ → ℕ => b s.length) ⁻¹' {k} ∩ baireWordCylinder s := by
      ext b
      simp only [baireWordCylinder,mem_ofPred_eq,List.length_cons,PiNat.res_succ,
        List.cons.injEq,mem_inter_iff,mem_preimage,mem_singleton_iff]
    rw [he]
    exact ((isOpen_discrete {k}).preimage (continuous_apply s.length)).inter ih
 theorem eq_of_prefix_closures {X : Type*} [MetricSpace X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) {b : ℕ → ℕ} {x : X}
    (hx : ∀ n, x ∈ closure (f '' PiNat.cylinder b n)) : x = f b := by
  by_contra hne
  have hd : 0 < dist x (f b) := dist_pos.mpr hne
  obtain ⟨V,⟨c,n,rfl⟩,hb,hV⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show b ∈ f ⁻¹' Metric.ball (f b) (dist x (f b)/2) from Metric.mem_ball_self (half_pos hd))
      (Metric.isOpen_ball.preimage hf)
  have he : PiNat.cylinder b n = PiNat.cylinder c n := PiNat.mem_cylinder_iff_eq.mp hb
  have hsub : f '' PiNat.cylinder b n ⊆ Metric.closedBall (f b) (dist x (f b)/2) := by
    rintro z ⟨a,ha,rfl⟩
    exact Metric.ball_subset_closedBall (hV (he ▸ ha))
  have hclosed := (closure_minimal hsub Metric.isClosed_closedBall) (hx n)
  exact (not_lt_of_ge (Metric.mem_closedBall.mp hclosed)) (half_lt_self hd)
 theorem mem_range_of_prefix_closures {X : Type*} [MetricSpace X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) {b : ℕ → ℕ} {x : X}
    (hx : ∀ n, x ∈ closure (f '' PiNat.cylinder b n)) : x ∈ range f :=
  ⟨b,(eq_of_prefix_closures hf hx).symm⟩
 theorem mem_range_of_word_hull_branch {X : Type*} [MetricSpace X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) (B : List ℕ → Set X) {x : X}
    (hroot : x ∈ B [])
    (hnext : ∀ s, x ∈ B s → ∃ k, x ∈ B (k::s))
    (hB : ∀ s, B s ⊆ closure (f '' baireWordCylinder s)) : x ∈ range f := by
  classical
  let pick (s : List ℕ) (hs : x ∈ B s) := Classical.choose (hnext s hs)
  have hpick (s : List ℕ) (hs : x ∈ B s) : x ∈ B (pick s hs :: s) :=
    Classical.choose_spec (hnext s hs)
  let p : ℕ → {s : List ℕ // x ∈ B s} :=
    Nat.rec ⟨[],hroot⟩ (fun _ s => ⟨pick s.val s.property :: s.val,hpick s.val s.property⟩)
  let b : ℕ → ℕ := fun n => pick (p n).val (p n).property
  have hres (n : ℕ) : PiNat.res b n = (p n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change b n :: PiNat.res b n = b n :: (p n).val
      rw [ih]
  apply mem_range_of_prefix_closures hf (b := b)
  intro n
  have hh := hB (p n).val (p n).property
  have he : baireWordCylinder (p n).val = PiNat.cylinder b n := by
    rw [← hres n,PiNat.cylinder_eq_res]
    ext c
    simp only [baireWordCylinder,PiNat.res_length,mem_ofPred_eq]
  rwa [he] at hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.AnalyticFiniteMeasurability ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem nullMeasurableSet_baire_image_finite {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : (ℕ → ℕ) → X) (hf : Continuous f) : NullMeasurableSet (range f) μ := by
  classical
  let A : List ℕ → Set X := fun s => f '' baireWordCylinder s
  let B : List ℕ → Set X := fun s => toMeasurable μ (A s) ∩ closure (A s)
  have hB (s : List ℕ) : MeasurableSet (B s) :=
    (measurableSet_toMeasurable μ (A s)).inter isClosed_closure.measurableSet
  have hAB (s : List ℕ) : A s ⊆ B s :=
    fun _ hx => ⟨subset_toMeasurable μ _ hx,subset_closure hx⟩
  have hmeasure (s : List ℕ) : μ (B s) = μ (A s) :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable (A s)))
      (measure_mono (hAB s))
  have hchildren (s : List ℕ) : (⋃ k, A (k::s)) = A s := by
    dsimp only [A]
    rw [← image_iUnion,baireWordCylinder_children]
  let N : List ℕ → Set X := fun s => B s \ ⋃ k, B (k::s)
  have hN (s : List ℕ) : μ (N s) = 0 := by
    have hc : A s ⊆ B s ∩ ⋃ k, B (k::s) := by
      intro x hx
      refine ⟨hAB s hx,?_⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp ((hchildren s).symm ▸ hx)
      exact mem_iUnion.mpr ⟨k,hAB (k::s) hk⟩
    have he : μ (B s ∩ ⋃ k, B (k::s)) = μ (B s) :=
      le_antisymm (measure_mono inter_subset_left)
        ((hmeasure s).le.trans (measure_mono hc))
    have hh := measure_sdiff inter_subset_left
      ((hB s).inter (MeasurableSet.iUnion (fun k => hB (k::s)))).nullMeasurableSet
      (measure_ne_top μ (B s ∩ ⋃ k, B (k::s)))
    rw [he,tsub_self] at hh
    simpa only [N,sdiff_inter,sdiff_self,empty_union] using hh
  have hnull : μ (⋃ s, N s) = 0 := measure_iUnion_null hN
  have heq : B [] =ᵐ[μ] range f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    apply propext
    constructor
    · intro hroot
      apply mem_range_of_word_hull_branch hf B hroot
      · intro s hs
        by_contra hn
        apply hx
        exact mem_iUnion.mpr ⟨s,hs,by simpa only [mem_iUnion,not_exists] using hn⟩
      · exact fun s => inter_subset_right
    · intro hx
      apply hAB []
      have hA : A [] = range f := by simp [A, baireWordCylinder_nil]
      rw [hA]; exact hx
  exact (hB []).nullMeasurableSet.congr heq
 theorem nullMeasurableSet_analytic_finite {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : AnalyticSet A) : NullMeasurableSet A μ := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · exact nullMeasurableSet_empty
  · exact nullMeasurableSet_baire_image_finite μ f hf
 theorem finiteTorusAnalyticMeasurability : FiniteTorusAnalyticMeasurability := by
  intro d E hE
  rw [AnalyticSet] at hE
  rcases hE with rfl | ⟨f,hf,rfl⟩
  · exact nullMeasurableSet_empty
  · exact nullMeasurableSet_baire_image_finite _ f hf
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakProbabilityMeasurability ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma measurable_measure_of_continuous_probability
    {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    {F : X → ProbabilityMeasure Z} (hF : Continuous F) :
    Measurable (fun x => (F x : Measure Z)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  intro S hS
  apply measurable_of_tendsto_metrizable
    (fun n => ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
      (hS.apprSeq n)).comp hF).measurable)
  apply tendsto_pi_nhds.mpr
  intro x
  exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hS (F x : Measure Z)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactFiniteMeasureMeasurability ===
section
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace CircleDomainRigidity
lemma measurable_measure_of_continuous_finite
    {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    {F : X → FiniteMeasure Z} (hF : Continuous F) :
    Measurable (fun x => (F x : Measure Z)) := by
  apply Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  · intro S hS
    apply measurable_of_tendsto_metrizable
      (fun n => ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction
        (hS.apprSeq n)).comp hF).measurable)
    apply tendsto_pi_nhds.mpr
    intro x
    exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hS (F x : Measure Z)
  · simpa only [← FiniteMeasure.ennreal_mass,Function.comp_def] using
      (ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hF)).measurable
lemma compact_finiteMeasure_measurable_le_borel
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [HasOuterApproxClosed Z] (S : Set (FiniteMeasure Z)) :
    (inferInstance : MeasurableSpace S) ≤ borel S := by
  have h : @Measurable S (Measure Z) (borel S) inferInstance
      (fun v => (v.val : Measure Z)) := by
    let : MeasurableSpace S := borel S
    let : BorelSpace S := ⟨rfl⟩
    exact measurable_measure_of_continuous_finite continuous_subtype_val
  change ((inferInstance : MeasurableSpace (Measure Z)).comap
    (fun v : FiniteMeasure Z => (v : Measure Z))).comap
      (fun v : S => v.val) ≤ borel S
  simpa only [MeasurableSpace.comap_comp,Function.comp_def] using h.comap_le
lemma measurable_finiteMeasure_integral
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : Z →ᵇ ℝ) : Measurable (fun v : FiniteMeasure Z => ∫ z, f z ∂(v : Measure Z)) := by
  have hv : Measurable (fun v : FiniteMeasure Z => (v : Measure Z)) := measurable_subtype_coe
  have hp := ((Measure.measurable_lintegral f.nnrealPart.measurable_coe_ennreal_comp).comp
    hv).ennreal_toReal
  have hn := ((Measure.measurable_lintegral (-f).nnrealPart.measurable_coe_ennreal_comp).comp
    hv).ennreal_toReal
  convert hp.sub hn using 1
  funext v
  rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub]
  simp only [Pi.sub_apply,Function.comp_def]
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PublishedMeasureDuality ===
section
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable (A Z : Type*) [MeasurableSpace A] [StandardBorelSpace A]
  [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
public def measureFamilyModulus (σ : Measure Z) (K : A → FiniteMeasure Z) : ℝ≥0∞ :=
  ⨅ (h : Z → ℝ≥0∞) (_ : Measurable h)
    (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)), ∫⁻ z, h z ^ 2 ∂σ
public def MeasureImageDuality (A Z : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] : Prop :=
  ∀ (K : A → FiniteMeasure Z), Measurable K →
  ∀ (σ : Measure Z), IsFiniteMeasure σ →
  ∀ (c : ℝ≥0), 0 < c → (c : ℝ≥0∞) < measureFamilyModulus A Z σ K →
  ∃ (η : ProbabilityMeasure (FiniteMeasure Z)) (q : Z → ℝ≥0∞),
    Measurable q ∧
    (∀ᵐ v ∂(η : Measure (FiniteMeasure Z)), v ∈ range K) ∧
    (∀ E, MeasurableSet E →
      (∫⁻ v, (v : Measure Z) E ∂(η : Measure (FiniteMeasure Z))) = σ.withDensity q E) ∧
    (∫⁻ z, q z ^ 2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹
public def MeasurePlanLifting (A Z : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] : Prop :=
  ∀ (K : A → FiniteMeasure Z) (hK : Measurable K),
  ∀ (η : ProbabilityMeasure (FiniteMeasure Z)),
    (∀ᵐ v ∂(η : Measure (FiniteMeasure Z)), v ∈ range K) →
    ∃ P : ProbabilityMeasure A, P.map hK.aemeasurable = η
theorem indexed_measure_duality (hdual : MeasureImageDuality A Z)
    (hlift : MeasurePlanLifting A Z) (K : A → FiniteMeasure Z) (hK : Measurable K)
    (σ : Measure Z) [IsFiniteMeasure σ] (c : ℝ≥0) (hc : 0 < c)
    (hmod : (c : ℝ≥0∞) < measureFamilyModulus A Z σ K) :
    ∃ (P : ProbabilityMeasure A) (q : Z → ℝ≥0∞), Measurable q ∧
      (∀ E, MeasurableSet E →
        (∫⁻ a, (K a : Measure Z) E ∂(P : Measure A)) = σ.withDensity q E) ∧
      (∫⁻ z, q z ^ 2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹ := by
  obtain ⟨η, q, hq, hrange, hbar, henergy⟩ := hdual K hK σ inferInstance c hc hmod
  obtain ⟨P, hP⟩ := hlift K hK η hrange
  refine ⟨P, q, hq, ?_, henergy⟩
  intro E hE
  have hev : Measurable (fun v : FiniteMeasure Z => (v : Measure Z) E) :=
    (Measure.measurable_coe hE).comp measurable_subtype_coe
  have hb := hbar E hE
  rw [← hP, ProbabilityMeasure.toMeasure_map, lintegral_map hev hK] at hb
  exact hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureMajorants ===
section
open Set MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
lemma compact_family_positive_mass {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S) :
    ∃ m : ℝ≥0, 0 < m ∧ ∀ v ∈ S, m ≤ v.mass := by
  obtain ⟨v,hv,hmin⟩ := hS.exists_isMinOn hne FiniteMeasure.continuous_mass.continuousOn
  refine ⟨v.mass,?_,hmin⟩
  exact pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff v).mpr (fun he => hz (he ▸ hv)))
public def compactMeasureTestOperator (S : Set (FiniteMeasure Z)) :
    (Z →ᵇ ℝ) →ₗ[ℝ] C(S,ℝ) where
  toFun f := ⟨fun v => ∫ z, f z ∂(v.val : Measure Z),
    (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_subtype_val⟩
  map_add' f g := by
    ext v
    exact integral_add (f.integrable (μ := (v.val : Measure Z)))
      (g.integrable (μ := (v.val : Measure Z)))
  map_smul' r f := by
    ext v
    exact integral_smul r f
lemma compactMeasureTestOperator_const (S : Set (FiniteMeasure Z)) (r : ℝ) (v : S) :
    compactMeasureTestOperator S (BoundedContinuousFunction.const Z r) v =
      r * (v.val.mass : ℝ) := by
  simp [compactMeasureTestOperator,integral_const,measureReal_def,
    ← FiniteMeasure.ennreal_mass,mul_comm]
lemma exists_compact_measure_constant_majorant {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (u : C(S,ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v : S,
      u v ≤ compactMeasureTestOperator S (BoundedContinuousFunction.const Z r) v := by
  obtain ⟨m,hm,hmass⟩ := compact_family_positive_mass hS hne hz
  have hm' : 0 < (m : ℝ) := hm
  refine ⟨‖u‖ / m,div_nonneg (norm_nonneg _) hm'.le,?_⟩
  intro v
  rw [compactMeasureTestOperator_const]
  have hv : (m : ℝ) ≤ v.val.mass := hmass v.val v.property
  calc
    u v ≤ ‖u‖ := u.apply_le_norm v
    _ = (‖u‖ / m) * m := (div_mul_cancel₀ _ hm'.ne').symm
    _ ≤ (‖u‖ / m) * (v.val.mass : ℝ) :=
      mul_le_mul_of_nonneg_left hv (div_nonneg (norm_nonneg _) hm'.le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureBarycenter ===
section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {S : Set (FiniteMeasure Z)}
public def compactMeasureBarycenter (P : ProbabilityMeasure S) : Measure Z :=
  (P : Measure S).bind (fun v => (v.val : Measure Z))
omit [TopologicalSpace Z] [BorelSpace Z] in
lemma measurable_compactMeasure_inclusion :
    Measurable (fun v : S => (v.val : Measure Z)) :=
  measurable_subtype_coe.comp measurable_subtype_coe
omit [TopologicalSpace Z] [BorelSpace Z] in
lemma compactMeasureBarycenter_apply (P : ProbabilityMeasure S)
    {E : Set Z} (hE : MeasurableSet E) :
    compactMeasureBarycenter P E = ∫⁻ v : S, (v.val : Measure Z) E ∂(P : Measure S) :=
  Measure.bind_apply hE measurable_compactMeasure_inclusion.aemeasurable
lemma compactMeasureBarycenter_finite (hS : IsCompact S) (P : ProbabilityMeasure S) :
    IsFiniteMeasure (compactMeasureBarycenter P) := by
  obtain ⟨C,hC⟩ := (hS.image FiniteMeasure.continuous_mass).bddAbove
  have hb : compactMeasureBarycenter P univ ≤ (C : ℝ≥0∞) := by
    rw [compactMeasureBarycenter_apply P MeasurableSet.univ]
    calc
      (∫⁻ v : S, (v.val : Measure Z) univ ∂(P : Measure S)) ≤
          ∫⁻ _v : S, (C : ℝ≥0∞) ∂(P : Measure S) := by
        apply lintegral_mono
        intro v
        change (v.val : Measure Z) univ ≤ (C : ℝ≥0∞)
        rw [← FiniteMeasure.ennreal_mass]
        exact_mod_cast hC (mem_image_of_mem FiniteMeasure.mass v.property)
      _ = C := by simp
  exact ⟨hb.trans_lt ENNReal.coe_lt_top⟩
omit [TopologicalSpace Z] [BorelSpace Z] in
lemma compactMeasureBarycenter_lintegral (P : ProbabilityMeasure S)
    {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂compactMeasureBarycenter P) =
      ∫⁻ v : S, (∫⁻ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S) :=
  Measure.lintegral_bind measurable_compactMeasure_inclusion.aemeasurable hf.aemeasurable
lemma compactMeasureBarycenter_integral_nonneg [CompactSpace S]
    (P : ProbabilityMeasure S) (f : Z →ᵇ ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∫ z, f z ∂compactMeasureBarycenter P) =
      ∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S) := by
  have hi (v : S) : 0 ≤ ∫ z, f z ∂(v.val : Measure Z) := integral_nonneg hf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf)
      f.continuous.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hi)
      ((measurable_finiteMeasure_integral f).comp measurable_subtype_coe).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  rw [compactMeasureBarycenter_lintegral P f.continuous.measurable.ennreal_ofReal]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun v =>
    (ofReal_integral_eq_lintegral_ofReal (f.integrable (μ := (v.val : Measure Z))) (Eventually.of_forall hf)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactPositiveFunctional ===
section
open Set MeasureTheory
open scoped CompactlySupported
noncomputable section
namespace CircleDomainRigidity
lemma exists_probability_of_compact_positive_functional
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (h1 : Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ = 1) :
    ∃ P : ProbabilityMeasure X, ∀ f : C_c(X,ℝ), ∫ x, f x ∂(P : Measure X) = Λ f := by
  let μ := RealRMK.rieszMeasure Λ
  have hm : μ univ = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    have hi := RealRMK.integral_rieszMeasure Λ
      (⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ : C_c(X,ℝ))
    rw [h1] at hi
    change (∫ _x : X, (1 : ℝ) ∂μ) = 1 at hi
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def] using hi
  let : IsProbabilityMeasure μ := ⟨hm⟩
  exact ⟨⟨μ,inferInstance⟩,RealRMK.integral_rieszMeasure Λ⟩
lemma exists_probability_of_compact_positive_functional_trim
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [m : MeasurableSpace X] (hm : m ≤ borel X)
    (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (h1 : Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ = 1) :
    ∃ P : ProbabilityMeasure X, ∀ f : C_c(X,ℝ), Measurable f →
      (∫ x, f x ∂(P : Measure X)) = Λ f := by
  have hex : ∃ μ : @Measure X (borel X), μ univ = 1 ∧
      ∀ f : C_c(X,ℝ), (∫ x, f x ∂μ) = Λ f := by
    let : MeasurableSpace X := borel X
    let : BorelSpace X := ⟨rfl⟩
    obtain ⟨P,hP⟩ := exists_probability_of_compact_positive_functional Λ h1
    exact ⟨(P : Measure X),measure_univ,hP⟩
  obtain ⟨μ,hμ,hint⟩ := hex
  let ν : Measure X := μ.trim hm
  have hn : ν univ = 1 := by
    change μ.trim hm univ = 1
    rw [trim_measurableSet_eq hm MeasurableSet.univ]
    exact hμ
  let : IsProbabilityMeasure ν := ⟨hn⟩
  refine ⟨⟨ν,inferInstance⟩,?_⟩
  intro f hf
  change (∫ x, f x ∂μ.trim hm) = Λ f
  rw [← integral_trim hm hf.stronglyMeasurable]
  exact hint f
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CompactMajorantSeparation ===
section
open Set MeasureTheory
open scoped CompactlySupported
noncomputable section
namespace CircleDomainRigidity
lemma exists_compact_positive_functional_of_majorant_cost
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (p : C_c(X, ℝ) → ℝ)
    (phom : ∀ c : ℝ, 0 < c → ∀ f, p (c • f) = c * p f)
    (padd : ∀ f g, p (f+g) ≤ p f + p g)
    (pneg : ∀ f, (∀ x, 0 ≤ f x) → p (-f) = 0)
    (c : ℝ)
    (pconst : ∀ r : ℝ, r*c ≤ p
      (r • (⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ : C_c(X,ℝ)))) :
    ∃ Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ,
      Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ = c ∧
      ∀ f, Λ f ≤ p f := by
  classical
  let oneX : C_c(X,ℝ) := ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩
  let V : Submodule ℝ C_c(X,ℝ) := Submodule.span ℝ {oneX}
  let x₀ : X := Classical.choice inferInstance
  let ev : C_c(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f x₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l : V →ₗ[ℝ] ℝ := c • (ev.comp V.subtype)
  have hl (f : V) : l f ≤ p f := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp f.property
    change c * ev f.val ≤ p f.val
    rw [← hr]
    simpa [ev,oneX,mul_comm] using pconst r
  obtain ⟨L,hL,hLp⟩ := exists_extension_of_le_sublinear
    (⟨V,l⟩ : C_c(X,ℝ) →ₗ.[ℝ] ℝ) p phom padd hl
  have hpos (f : C_c(X,ℝ)) (hf : 0 ≤ f) : 0 ≤ L f := by
    have hn := hLp (-f)
    rw [pneg f (fun x => hf x),map_neg] at hn
    linarith
  refine ⟨PositiveLinearMap.mk₀ L hpos,?_,hLp⟩
  have he := hL (⟨oneX,Submodule.mem_span_singleton_self oneX⟩ : V)
  change L oneX = c
  simpa [l,ev,oneX] using he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureMajorantCost ===
section
open Set MeasureTheory
open scoped CompactlySupported BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  (σ : Measure Z) [IsFiniteMeasure σ] (S : Set (FiniteMeasure Z))
private def majorantNorms (u : C_c(S,ℝ)) : Set ℝ :=
  {r | ∃ f : Z →ᵇ ℝ, (∀ v : S, u v ≤ compactMeasureTestOperator S f v) ∧
    ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ = r}
public def compactMeasureMajorantCost (u : C_c(S,ℝ)) : ℝ := sInf (majorantNorms σ S u)
private lemma majorantNorms_bddBelow (u : C_c(S,ℝ)) : BddBelow (majorantNorms σ S u) :=
  ⟨0,fun _ ⟨_,_,he⟩ => he ▸ norm_nonneg _⟩
variable {S}
private lemma majorantNorms_nonempty (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S] (u : C_c(S,ℝ)) :
    (majorantNorms σ S u).Nonempty := by
  obtain ⟨r,_,hr⟩ := exists_compact_measure_constant_majorant hS hne hz u.toContinuousMap
  exact ⟨_,BoundedContinuousFunction.const Z r,hr,rfl⟩
lemma compactMeasureMajorantCost_nonneg (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S] (u : C_c(S,ℝ)) :
    0 ≤ compactMeasureMajorantCost σ S u :=
  le_csInf (majorantNorms_nonempty σ hS hne hz u)
    (fun _ ⟨_,_,he⟩ => he ▸ norm_nonneg _)
lemma le_compactMeasureMajorantCost (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (u : C_c(S,ℝ)) {a : ℝ}
    (ha : ∀ f : Z →ᵇ ℝ, (∀ v : S, u v ≤ compactMeasureTestOperator S f v) →
      a ≤ ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) :
    a ≤ compactMeasureMajorantCost σ S u := by
  apply le_csInf (majorantNorms_nonempty σ hS hne hz u)
  rintro _ ⟨f,hf,rfl⟩
  exact ha f hf
lemma compactMeasureMajorantCost_le (u : C_c(S,ℝ)) (f : Z →ᵇ ℝ)
    (hf : ∀ v : S, u v ≤ compactMeasureTestOperator S f v) :
    compactMeasureMajorantCost σ S u ≤ ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ :=
  csInf_le (majorantNorms_bddBelow σ S u) ⟨f,hf,rfl⟩
lemma compactMeasureMajorantCost_nonpos (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (u : C_c(S,ℝ)) (hu : ∀ v, u v ≤ 0) : compactMeasureMajorantCost σ S u = 0 := by
  apply le_antisymm _ (compactMeasureMajorantCost_nonneg σ hS hne hz u)
  have hb := compactMeasureMajorantCost_le σ u (0 : Z →ᵇ ℝ)
    (fun v => by simpa using hu v)
  simpa using hb
lemma compactMeasureMajorantCost_smul_le (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (r : ℝ) (hr : 0 < r) (u : C_c(S,ℝ)) :
    compactMeasureMajorantCost σ S (r • u) ≤ r * compactMeasureMajorantCost σ S u := by
  have hdiv : compactMeasureMajorantCost σ S (r • u) / r ≤
      compactMeasureMajorantCost σ S u := by
    apply le_csInf (majorantNorms_nonempty σ hS hne hz u)
    rintro _ ⟨f,hf,rfl⟩
    apply (div_le_iff₀ hr).mpr
    have hb := compactMeasureMajorantCost_le σ (r • u) (r • f) (fun v => by
      simpa using mul_le_mul_of_nonneg_left (hf v) hr.le)
    simpa only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_eq_mul,mul_comm] using hb
  have hb := (div_le_iff₀ hr).mp hdiv
  simpa only [mul_comm] using hb
lemma compactMeasureMajorantCost_smul (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (r : ℝ) (hr : 0 < r) (u : C_c(S,ℝ)) :
    compactMeasureMajorantCost σ S (r • u) = r * compactMeasureMajorantCost σ S u := by
  apply le_antisymm (compactMeasureMajorantCost_smul_le σ hS hne hz r hr u)
  have hb := compactMeasureMajorantCost_smul_le σ hS hne hz r⁻¹ (inv_pos.mpr hr) (r • u)
  rw [inv_smul_smul₀ hr.ne'] at hb
  have hc := mul_le_mul_of_nonneg_left hb hr.le
  simpa only [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] using hc
lemma compactMeasureMajorantCost_add (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S] (u v : C_c(S,ℝ)) :
    compactMeasureMajorantCost σ S (u+v) ≤
      compactMeasureMajorantCost σ S u + compactMeasureMajorantCost σ S v := by
  have hb (f g : Z →ᵇ ℝ)
      (hf : ∀ a : S, u a ≤ compactMeasureTestOperator S f a)
      (hg : ∀ a : S, v a ≤ compactMeasureTestOperator S g a) :
      compactMeasureMajorantCost σ S (u+v) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ + ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖ := by
    have hfg := compactMeasureMajorantCost_le σ (u+v) (f+g) (fun a => by
      simpa using add_le_add (hf a) (hg a))
    have hn := norm_add_le (BoundedContinuousFunction.toLp 2 σ ℝ f)
      (BoundedContinuousFunction.toLp 2 σ ℝ g)
    exact hfg.trans (by simpa only [map_add] using hn)
  have hu (f : Z →ᵇ ℝ) (hf : ∀ a : S, u a ≤ compactMeasureTestOperator S f a) :
      compactMeasureMajorantCost σ S (u+v) - ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ≤
        compactMeasureMajorantCost σ S v := by
    apply le_csInf (majorantNorms_nonempty σ hS hne hz v)
    rintro _ ⟨g,hg,rfl⟩
    linarith [hb f g hf hg]
  have hv : compactMeasureMajorantCost σ S (u+v) - compactMeasureMajorantCost σ S v ≤
      compactMeasureMajorantCost σ S u := by
    apply le_csInf (majorantNorms_nonempty σ hS hne hz u)
    rintro _ ⟨f,hf,rfl⟩
    linarith [hu f hf]
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyModulusBasic ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {A B Z : Type*} [MeasurableSpace Z]
lemma measureFamilyModulus_le_admissible (σ : Measure Z) (K : A → FiniteMeasure Z)
    {h : Z → ℝ≥0∞} (hh : Measurable h)
    (ha : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤ ∫⁻ z, h z ^ 2 ∂σ :=
  iInf_le_of_le h (iInf_le_of_le hh (iInf_le_of_le ha le_rfl))
lemma exists_admissible_of_modulus_lt (σ : Measure Z) (K : A → FiniteMeasure Z)
    {ε : ℝ≥0∞} (hε : measureFamilyModulus A Z σ K < ε) :
    ∃ h : Z → ℝ≥0∞, Measurable h ∧
      (∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) ∧ (∫⁻ z, h z ^ 2 ∂σ) < ε := by
  simpa only [measureFamilyModulus,iInf_lt_iff,exists_prop] using hε
lemma measureFamilyModulus_zero_iff (σ : Measure Z) (K : A → FiniteMeasure Z) :
    measureFamilyModulus A Z σ K = 0 ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ h : Z → ℝ≥0∞, Measurable h ∧
        (∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) ∧ (∫⁻ z, h z ^ 2 ∂σ) < ε := by
  constructor
  · intro hm ε hε
    exact exists_admissible_of_modulus_lt σ K (hm ▸ hε)
  · intro he
    by_contra hm
    obtain ⟨h,hh,ha,hsmall⟩ := he (measureFamilyModulus A Z σ K) (pos_iff_ne_zero.mpr hm)
    exact (not_lt_of_ge (measureFamilyModulus_le_admissible σ K hh ha)) hsmall
lemma measureFamilyModulus_mono_range (σ : Measure Z)
    (K : A → FiniteMeasure Z) (L : B → FiniteMeasure Z) (hKL : range K ⊆ range L) :
    measureFamilyModulus A Z σ K ≤ measureFamilyModulus B Z σ L := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  apply measureFamilyModulus_le_admissible σ K hh
  intro a
  obtain ⟨b,hb⟩ := hKL (mem_range_self a)
  simpa only [hb] using ha b
lemma measureFamilyModulus_eq_of_range_eq (σ : Measure Z)
    (K : A → FiniteMeasure Z) (L : B → FiniteMeasure Z) (hKL : range K = range L) :
    measureFamilyModulus A Z σ K = measureFamilyModulus B Z σ L :=
  le_antisymm (measureFamilyModulus_mono_range σ K L hKL.subset)
    (measureFamilyModulus_mono_range σ L K hKL.symm.subset)
lemma measureFamilyModulus_mono_reference {σ τ : Measure Z} (hστ : σ ≤ τ)
    (K : A → FiniteMeasure Z) :
    measureFamilyModulus A Z σ K ≤ measureFamilyModulus A Z τ K := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  exact (measureFamilyModulus_le_admissible σ K hh ha).trans
    (lintegral_mono' hστ le_rfl)
lemma measureFamilyModulus_zero_of_charges_null_set
    (σ : Measure Z) (K : A → FiniteMeasure Z) {N : Set Z}
    (hN : MeasurableSet N) (hσN : σ N = 0) (hK : ∀ a, (K a : Measure Z) N ≠ 0) :
    measureFamilyModulus A Z σ K = 0 := by
  let h : Z → ℝ≥0∞ := N.indicator (fun _ => ∞)
  have hh : Measurable h := measurable_const.indicator hN
  have ha (a : A) : 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z) := by
    rw [lintegral_indicator hN]
    simp [lintegral_const, hK a]
  have he : ∫⁻ z, h z ^ 2 ∂σ = 0 := by
    have hp : (fun z => h z ^ 2) = h := by
      funext z
      by_cases hz : z ∈ N <;> simp [h,hz]
    rw [hp,lintegral_indicator hN]
    simp [lintegral_const,hσN]
  exact le_antisymm (he ▸ measureFamilyModulus_le_admissible σ K hh ha) bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ContinuousMeasureModulus ===
section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
lemma boundedContinuous_integral_sq_eq_norm_sq (f : Z →ᵇ ℝ) :
    (∫ z, f z ^ 2 ∂σ) = ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ^ 2 := by
  let F : Lp ℝ 2 σ := BoundedContinuousFunction.toLp 2 σ ℝ f
  have he : F =ᵐ[σ] f := BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f
  calc
    (∫ z, f z ^ 2 ∂σ) = ∫ z, (F z)^2 ∂σ := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
    _ = inner ℝ F F := by
      rw [L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    _ = ‖F‖^2 := real_inner_self_eq_norm_sq _
lemma measureFamilyModulus_le_boundedContinuous_norm {A : Type*}
    (K : A → FiniteMeasure Z) (f : Z →ᵇ ℝ)
    (ha : ∀ a, 1 ≤ ∫ z, f z ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤
      ENNReal.ofReal (‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ^ 2) := by
  let h : Z → ℝ≥0∞ := fun z => ENNReal.ofReal |f z|
  have hh : Measurable h := by
    simpa only [Real.norm_eq_abs] using f.continuous.norm.measurable.ennreal_ofReal
  have hb (a : A) : 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z) := by
    have hfi : Integrable f (K a : Measure Z) := f.integrable (μ := (K a : Measure Z))
    have hn : Integrable (fun z => |f z|) (K a : Measure Z) := by
      simpa only [Real.norm_eq_abs] using hfi.norm
    have hi : 1 ≤ ∫ z, |f z| ∂(K a : Measure Z) :=
      (ha a).trans (integral_mono hfi hn (fun z => le_abs_self (f z)))
    rw [← ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall (fun z => abs_nonneg (f z)))]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hi
  have he : (∫⁻ z, h z ^ 2 ∂σ) =
      ENNReal.ofReal (‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ^ 2) := by
    have hsq : (fun z => h z^2) = fun z => ENNReal.ofReal (f z^2) := by
      funext z
      simp only [h,← ENNReal.ofReal_pow (abs_nonneg _) 2,sq_abs]
    rw [hsq,← ofReal_integral_eq_lintegral_ofReal]
    · rw [boundedContinuous_integral_sq_eq_norm_sq σ f]
    · convert (f*f).integrable (μ := σ) using 1
      ext z
      simp only [pow_two,BoundedContinuousFunction.mul_apply]
    · exact Eventually.of_forall (fun z => sq_nonneg (f z))
  exact he ▸ measureFamilyModulus_le_admissible σ K hh hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureSeparation ===
section
open Set Filter MeasureTheory
open scoped CompactlySupported BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
lemma compactMeasureMajorantCost_const_lower
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (hmod : ENNReal.ofReal (c^2) < measureFamilyModulus S Z σ (fun v => v.val))
    (r : ℝ) : r*c ≤ compactMeasureMajorantCost σ S
      (r • (⟨1,HasCompactSupport.of_compactSpace (1 : C(S,ℝ))⟩ : C_c(S,ℝ))) := by
  by_cases hr : r ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr hc.le).trans
      (compactMeasureMajorantCost_nonneg σ hS hne hz _)
  have hr : 0 < r := lt_of_not_ge hr
  apply le_compactMeasureMajorantCost σ hS hne hz
  intro f hf
  let g : Z →ᵇ ℝ := r⁻¹ • f
  have ha (v : S) : 1 ≤ ∫ z, g z ∂(v.val : Measure Z) := by
    have hv : r ≤ ∫ z, f z ∂(v.val : Measure Z) := by
      simpa [compactMeasureTestOperator] using hf v
    have hb := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hr.le)
    simpa [g,BoundedContinuousFunction.smul_apply,integral_const_mul,
      inv_mul_cancel₀ hr.ne'] using hb
  have hb := measureFamilyModulus_le_boundedContinuous_norm σ (fun v : S => v.val) g ha
  have hsq : c^2 < ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖^2 :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp (hmod.trans_le hb)).1
  have hlin : c < ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖ := by
    nlinarith [norm_nonneg (BoundedContinuousFunction.toLp 2 σ ℝ g)]
  have hnorm : ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖ =
      r⁻¹ * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    simp only [g,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  rw [hnorm] at hlin
  have hmul := mul_lt_mul_of_pos_left hlin hr
  have hmul' : r*c < ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    simpa only [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] using hmul
  exact hmul'.le
lemma exists_compact_measure_separating_functional
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (hmod : ENNReal.ofReal (c^2) < measureFamilyModulus S Z σ (fun v => v.val)) :
    ∃ Λ : C_c(S,ℝ) →ₚ[ℝ] ℝ,
      Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(S,ℝ))⟩ = c ∧
      ∀ u, Λ u ≤ compactMeasureMajorantCost σ S u := by
  let : Nonempty S := hne.to_subtype
  apply exists_compact_positive_functional_of_majorant_cost
    (compactMeasureMajorantCost σ S)
  · exact fun r hr u => compactMeasureMajorantCost_smul σ hS hne hz r hr u
  · exact compactMeasureMajorantCost_add σ hS hne hz
  · intro u hu
    exact compactMeasureMajorantCost_nonpos σ hS hne hz (-u) (fun v => by
      simpa using neg_nonpos.mpr (hu v))
  · exact compactMeasureMajorantCost_const_lower σ hS hne hz c hc hmod
lemma exists_compact_measure_test_plan [PolishSpace Z]
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (hmod : ENNReal.ofReal (c^2) < measureFamilyModulus S Z σ (fun v => v.val)) :
    ∃ P : ProbabilityMeasure S, ∀ f : Z →ᵇ ℝ,
      c * (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
  obtain ⟨Λ,hΛ1,hΛ⟩ := exists_compact_measure_separating_functional σ hS hne hz c hc hmod
  let L : C_c(S,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (c⁻¹ • Λ.toLinearMap)
    (fun u hu => mul_nonneg (inv_nonneg.mpr hc.le) (Λ.map_nonneg hu))
  have hL1 : L ⟨1,HasCompactSupport.of_compactSpace (1 : C(S,ℝ))⟩ = 1 := by
    change c⁻¹ * Λ _ = 1
    rw [hΛ1,inv_mul_cancel₀ hc.ne']
  obtain ⟨P,hP⟩ := exists_probability_of_compact_positive_functional_trim
    (compact_finiteMeasure_measurable_le_borel S) L hL1
  refine ⟨P,?_⟩
  intro f
  let u : C_c(S,ℝ) := ⟨compactMeasureTestOperator S f,
    HasCompactSupport.of_compactSpace (compactMeasureTestOperator S f)⟩
  have hi : c * (∫ v : S, u v ∂(P : Measure S)) = Λ u := by
    rw [hP u ((measurable_finiteMeasure_integral f).comp measurable_subtype_coe)]
    change c * (c⁻¹ * Λ u) = Λ u
    rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have hb := (hΛ u).trans (compactMeasureMajorantCost_le σ u f (fun _ => le_rfl))
  rw [← hi] at hb
  exact hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedContinuousL2Dual ===
section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma exists_L2_pairing_of_boundedContinuous_bound
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (F : (Z →ᵇ ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ f, F f ≤ C * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) :
    ∃ g : Lp ℝ 2 σ, ‖g‖ ≤ C ∧
      ∀ f : Z →ᵇ ℝ, (∫ z, g z * f z ∂σ) = F f := by
  let Q : (Z →ᵇ ℝ) →ₗ[ℝ] Lp ℝ 2 σ :=
    (BoundedContinuousFunction.toLp 2 σ ℝ).toLinearMap
  have hbound (f : Z →ᵇ ℝ) : ‖F f‖ ≤ C * ‖Q f‖ := by
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,hF f⟩
    have hn := hF (-f)
    change -(C * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) ≤ F f
    simpa only [map_neg,norm_neg,neg_neg] using neg_le_neg hn
  have hk : Q.ker ≤ F.ker := by
    intro f hf
    change Q f = 0 at hf
    change F f = 0
    have hn := hbound f
    rw [hf,norm_zero,mul_zero] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  let L : Q.range →ₗ[ℝ] ℝ :=
    ((Q.ker).liftQ F hk).comp Q.quotKerEquivRange.symm.toLinearMap
  have hL (f : Z →ᵇ ℝ) : L ⟨Q f,LinearMap.mem_range_self Q f⟩ = F f := by
    simp [L]
  have hLb (v : Q.range) : ‖L v‖ ≤ C * ‖v‖ := by
    obtain ⟨f,hf⟩ := v.property
    have hv : v = ⟨Q f,LinearMap.mem_range_self Q f⟩ := Subtype.ext hf.symm
    rw [hv,hL]
    exact hbound f
  let Lc : Q.range →L[ℝ] ℝ := L.mkContinuous C hLb
  obtain ⟨G,hG,hGn⟩ := exists_extension_norm_eq Q.range Lc
  let g : Lp ℝ 2 σ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 σ)).symm G
  refine ⟨g,?_,?_⟩
  · have hnorm : ‖Lc‖ ≤ C := Lc.opNorm_le_bound hC hLb
    calc
      ‖g‖ = ‖G‖ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 σ)).symm.norm_map G
      _ = ‖Lc‖ := hGn
      _ ≤ C := hnorm
  · intro f
    have hq : Q f =ᵐ[σ] f := BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f
    calc
      (∫ z, g z * f z ∂σ) = inner ℝ g (Q f) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hq] with z hz
        simp only [Real.inner_apply,hz]
      _ = G (Q f) := InnerProductSpace.toDual_symm_apply
      _ = Lc ⟨Q f,LinearMap.mem_range_self Q f⟩ := hG ⟨Q f,LinearMap.mem_range_self Q f⟩
      _ = F f := hL f
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactMeasureL2Plan ===
section
open Set Filter MeasureTheory
open scoped CompactlySupported BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma exists_compact_measure_L2_test_plan
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (hmod : ENNReal.ofReal (c^2) < measureFamilyModulus S Z σ (fun v => v.val)) :
    ∃ (P : ProbabilityMeasure S) (g : Lp ℝ 2 σ), ‖g‖ ≤ c⁻¹ ∧
      ∀ f : Z →ᵇ ℝ,
        (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) =
          ∫ z, g z * f z ∂σ := by
  obtain ⟨P,hP⟩ := exists_compact_measure_test_plan σ hS hne hz c hc hmod
  have hI (f : Z →ᵇ ℝ) : Integrable
      (fun v : S => compactMeasureTestOperator S f v) (P : Measure S) := by
    apply (integrable_const ‖compactMeasureTestOperator S f‖).mono'
      ((measurable_finiteMeasure_integral f).comp measurable_subtype_coe).aestronglyMeasurable
    exact Eventually.of_forall (fun v => (compactMeasureTestOperator S f).norm_coe_le_norm v)
  let F : (Z →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v : S, compactMeasureTestOperator S f v ∂(P : Measure S)
      map_add' := by
        intro f g
        simp only [map_add,ContinuousMap.add_apply]
        exact integral_add (hI f) (hI g)
      map_smul' := by
        intro r f
        simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
        exact integral_const_mul r _ }
  have hF (f : Z →ᵇ ℝ) : F f ≤ c⁻¹ * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    have hb := mul_le_mul_of_nonneg_left (hP f) (inv_nonneg.mpr hc.le)
    change (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤ _
    simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hb
  obtain ⟨g,hg,hrep⟩ := exists_L2_pairing_of_boundedContinuous_bound σ F
    (inv_nonneg.mpr hc.le) hF
  exact ⟨P,g,hg,fun f => (hrep f).symm⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2PositiveTests ===
section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma boundedContinuous_toLp_posPart
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (f : Z →ᵇ ℝ) :
    BoundedContinuousFunction.toLp 2 σ ℝ f⁺ =
      Lp.posPart (BoundedContinuousFunction.toLp 2 σ ℝ f) := by
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f⁺,
    BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f,
    Lp.coeFn_posPart (BoundedContinuousFunction.toLp 2 σ ℝ f)] with z hp hf hq
  rw [hp,hq,hf]
  rfl
lemma L2_nonneg_of_boundedContinuous_tests
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormalSpace Z] [SecondCountableTopology Z]
    (σ : Measure Z) [IsFiniteMeasure σ] [σ.WeaklyRegular]
    (g : Lp ℝ 2 σ)
    (hg : ∀ f : Z →ᵇ ℝ, (∀ z, 0 ≤ f z) → 0 ≤ ∫ z, g z * f z ∂σ) :
    ∀ᵐ z ∂σ, 0 ≤ g z := by
  have hpos (v : Lp ℝ 2 σ) : 0 ≤ inner ℝ g (Lp.posPart v) := by
    refine (BoundedContinuousFunction.toLp_denseRange ℝ σ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on v ?_ ?_
    · exact isClosed_le continuous_const (continuous_const.inner Lp.continuous_posPart)
    · intro f
      rw [← boundedContinuous_toLp_posPart σ f, L2.inner_def]
      have heq : (∫ z, inner ℝ (g z)
          (BoundedContinuousFunction.toLp 2 σ ℝ f⁺ z) ∂σ) =
          ∫ z, g z * (f⁺) z ∂σ := by
        apply integral_congr_ae
        filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f⁺] with z hz
        simp only [hz,Real.inner_apply]
      rw [heq]
      apply hg
      intro z
      change 0 ≤ max (f z) 0
      exact le_max_right _ _
  let n : Lp ℝ 2 σ := Lp.negPart g
  have hn : inner ℝ g n = - inner ℝ n n := by
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max g] with z hz
    change n z = max (-g z) 0 at hz
    simp only [Real.inner_apply]
    rcases le_total 0 (g z) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h)] at hz
      rw [hz]
      ring
    · rw [max_eq_left (neg_nonneg.mpr h)] at hz
      rw [hz]
      ring
  have hz : n = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hp : 0 ≤ inner ℝ g n := hpos (-g)
    have hnn : 0 ≤ inner ℝ n n := real_inner_self_nonneg
    linarith
  filter_upwards [Lp.coeFn_negPart_eq_max g, Lp.coeFn_zero ℝ 2 σ] with z hn hzero
  change n z = max (-g z) 0 at hn
  rw [hz,hzero] at hn
  have h := le_max_left (-g z) 0
  rw [← hn] at h
  change -g z ≤ 0 at h
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureDensity ===
section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma L2_ofReal_energy_eq
    {Z : Type*} [MeasurableSpace Z] (σ : Measure Z)
    (g : Lp ℝ 2 σ) (hg : ∀ᵐ z ∂σ, 0 ≤ g z) :
    (∫⁻ z, (ENNReal.ofReal (g z))^2 ∂σ) = ENNReal.ofReal (‖g‖^2) := by
  calc
    (∫⁻ z, (ENNReal.ofReal (g z))^2 ∂σ) =
        ∫⁻ z, ENNReal.ofReal ((g z)^2) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [hg] with z hz
      exact (ENNReal.ofReal_pow hz 2).symm
    _ = ENNReal.ofReal (∫ z, (g z)^2 ∂σ) :=
      (ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
        (Eventually.of_forall (fun z => sq_nonneg (g z)))).symm
    _ = ENNReal.ofReal (‖g‖^2) := by
      congr 1
      rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by simp [pow_two])
lemma compactMeasureBarycenter_eq_withDensity
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) [CompactSpace S] (P : ProbabilityMeasure S)
    (g : Lp ℝ 2 σ)
    (hrep : ∀ f : Z →ᵇ ℝ,
      (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) =
        ∫ z, g z * f z ∂σ) :
    (∀ᵐ z ∂σ, 0 ≤ g z) ∧
      compactMeasureBarycenter P = σ.withDensity (fun z => ENNReal.ofReal (g z)) := by
  have hg : ∀ᵐ z ∂σ, 0 ≤ g z := by
    apply L2_nonneg_of_boundedContinuous_tests σ g
    intro f hf
    rw [← hrep f]
    exact integral_nonneg (fun v => integral_nonneg hf)
  refine ⟨hg,?_⟩
  let : IsFiniteMeasure (compactMeasureBarycenter P) := compactMeasureBarycenter_finite hS P
  have hgi : Integrable g σ := (Lp.memLp g).integrable (by norm_num)
  let : IsFiniteMeasure (σ.withDensity (fun z => ENNReal.ofReal (g z))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      (Lp.aestronglyMeasurable g) hg).mpr hgi)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  apply (ENNReal.toReal_eq_toReal_iff'
    (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (compactMeasureBarycenter P) f).ne
    (BoundedContinuousFunction.lintegral_lt_top_of_nnreal
      (σ.withDensity (fun z => ENNReal.ofReal (g z))) f).ne).mp
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
  let fR : Z →ᵇ ℝ := ⟨⟨fun z => (f z : ℝ), NNReal.continuous_coe.comp f.continuous⟩,
    f.map_bounded'⟩
  change (∫ z, fR z ∂compactMeasureBarycenter P) =
    ∫ z, fR z ∂σ.withDensity (fun z => ENNReal.ofReal (g z))
  rw [compactMeasureBarycenter_integral_nonneg P fR (fun z => (f z).coe_nonneg), hrep fR,
    integral_withDensity_eq_integral_toReal_smul (Lp.stronglyMeasurable g).measurable.ennreal_ofReal
      (Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hg] with z hz
  simp only [ENNReal.toReal_ofReal hz,smul_eq_mul]
lemma exists_compact_measure_density_plan
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (hmod : ENNReal.ofReal (c^2) < measureFamilyModulus S Z σ (fun v => v.val)) :
    ∃ (P : ProbabilityMeasure S) (q : Z → ℝ≥0∞), Measurable q ∧
      compactMeasureBarycenter P = σ.withDensity q ∧
      (∫⁻ z, q z^2 ∂σ) ≤ ENNReal.ofReal (c⁻¹^2) := by
  obtain ⟨P,g,hgn,hrep⟩ := exists_compact_measure_L2_test_plan σ hS hne hz c hc hmod
  obtain ⟨hg,hbar⟩ := compactMeasureBarycenter_eq_withDensity σ hS P g hrep
  refine ⟨P,fun z => ENNReal.ofReal (g z), (Lp.stronglyMeasurable g).measurable.ennreal_ofReal,
    hbar,?_⟩
  rw [L2_ofReal_energy_eq σ g hg]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg g) hgn 2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyExceptional ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {A Z : Type*} [MeasurableSpace Z]
lemma measureFamilyModulus_zero_of_infinite_integral
    (σ : Measure Z) (K : A → FiniteMeasure Z) {g : Z → ℝ≥0∞}
    (hg : Measurable g) (hE : (∫⁻ z, g z ^ 2 ∂σ) ≠ ∞)
    (hK : ∀ a, ∫⁻ z, g z ∂(K a : Measure Z) = ∞) :
    measureFamilyModulus A Z σ K = 0 := by
  by_contra hm
  obtain ⟨δ,hδ,hsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt hE hm
  let c : ℝ≥0 := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  have hc2 : c ^ 2 ≤ δ := by
    have hc1 : c ≤ 1 := min_le_right _ _
    have hcδ : c ≤ δ := min_le_left _ _
    calc
      c ^ 2 = c*c := pow_two c
      _ ≤ c := mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ c from zero_le) hc1
      _ ≤ δ := hcδ
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  let h : Z → ℝ≥0∞ := fun z => c * g z
  have hh : Measurable h := measurable_const.mul hg
  have ha (a : A) : 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z) := by
    rw [lintegral_const_mul _ hg,hK a,ENNReal.mul_top hc0]
    exact le_top
  have he : ∫⁻ z, h z ^ 2 ∂σ = (c : ℝ≥0∞)^2 * ∫⁻ z, g z ^ 2 ∂σ := by
    simp only [h,mul_pow]
    exact lintegral_const_mul _ (hg.pow_const 2)
  have hb := measureFamilyModulus_le_admissible σ K hh ha
  rw [he] at hb
  have hc2' : (c : ℝ≥0∞)^2 ≤ δ := by exact_mod_cast hc2
  exact (not_lt_of_ge (hb.trans (mul_le_mul_left hc2' _))) hsmall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyNullUnions ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureFamilyModulus_zero_of_countable_cover
    {A Z ι : Type*} [MeasurableSpace Z] [Countable ι]
    (σ : Measure Z) (K : A → FiniteMeasure Z) (S : ι → Set A)
    (hcover : ∀ a, ∃ i, a ∈ S i)
    (hz : ∀ i, measureFamilyModulus (S i) Z σ (fun a => K a.val) = 0) :
    measureFamilyModulus A Z σ K = 0 := by
  classical
  apply (measureFamilyModulus_zero_iff σ K).mpr
  intro ε hε
  obtain ⟨b,hb,hbsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  have hex (i : ι) := (measureFamilyModulus_zero_iff σ (fun a : S i => K a.val)).mp
    (hz i) (b i) (hb i)
  choose g hgm hga hge using hex
  let h : Z → ℝ≥0∞ := fun z => (∑' i, g i z ^ 2) ^ (1/2 : ℝ)
  have hh : Measurable h := (Measurable.tsum (fun i => (hgm i).pow_const 2)).pow_const (1/2 : ℝ)
  have hsq (z : Z) : h z ^ 2 = ∑' i, g i z ^ 2 := by
    dsimp only [h]
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have hdom (i : ι) (z : Z) : g i z ≤ h z := by
    have he : (g i z ^ 2) ^ (1/2 : ℝ) = g i z := by
      rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
      norm_num
    rw [← he]
    exact ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun j => g j z ^ 2) i) (by norm_num)
  refine ⟨h,hh,?_,?_⟩
  · intro a
    obtain ⟨i,hai⟩ := hcover a
    exact (hga i ⟨a,hai⟩).trans (lintegral_mono (hdom i))
  · simp_rw [hsq]
    rw [lintegral_tsum (fun i => ((hgm i).pow_const 2).aemeasurable)]
    exact (ENNReal.tsum_le_tsum (fun i => (hge i).le)).trans_lt hbsum
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyNullRemoval ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureFamilyModulus_le_admissible_off_null_family
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S : Set A) (hS : measureFamilyModulus S Z σ (fun a => K a.val) = 0)
    {h : Z → ℝ≥0∞} (hh : Measurable h)
    (ha : ∀ a, a ∉ S → 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤ ∫⁻ z, h z ^ 2 ∂σ := by
  have hroot : (measureFamilyModulus A Z σ K) ^ (1/2 : ℝ) ≤
      (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞)^2 := by positivity
    obtain ⟨g,hg,hga,hge⟩ := (measureFamilyModulus_zero_iff σ
      (fun a : S => K a.val)).mp hS _ hδ2
    have hsum : ∀ a, 1 ≤ ∫⁻ z, h z + g z ∂(K a : Measure Z) := by
      intro a
      by_cases has : a ∈ S
      · exact (hga ⟨a,has⟩).trans (lintegral_mono (fun _ => le_add_self))
      · exact (ha a has).trans (lintegral_mono (fun _ => le_self_add))
    have hnorm := ENNReal.lintegral_Lp_add_le (μ := σ) hh.aemeasurable hg.aemeasurable
      (p := (2 : ℝ)) (by norm_num)
    have hgroot : (∫⁻ z, g z ^ 2 ∂σ) ^ (1/2 : ℝ) ≤ δ := by
      have hle := ENNReal.rpow_le_rpow hge.le (by norm_num : (0 : ℝ) ≤ 1/2)
      simpa only [← ENNReal.rpow_two,← ENNReal.rpow_mul,
        show (2 : ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] using hle
    calc
      (measureFamilyModulus A Z σ K) ^ (1/2 : ℝ) ≤
          (∫⁻ z, (h z+g z)^2 ∂σ) ^ (1/2 : ℝ) :=
        ENNReal.rpow_le_rpow (measureFamilyModulus_le_admissible σ K (hh.add hg) hsum)
          (by norm_num)
      _ ≤ (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) +
          (∫⁻ z, g z ^ 2 ∂σ) ^ (1/2 : ℝ) := by
        simpa only [Pi.add_apply,ENNReal.rpow_two] using hnorm
      _ ≤ (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) + δ := add_le_add_right hgroot _
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1/2)).mp hroot
lemma measureFamilyModulus_remove_null_family
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S : Set A) (hS : measureFamilyModulus S Z σ (fun a => K a.val) = 0) :
    measureFamilyModulus A Z σ K =
      measureFamilyModulus (Sᶜ : Set A) Z σ (fun a => K a.val) := by
  apply le_antisymm
  · apply le_iInf
    intro h
    apply le_iInf
    intro hh
    apply le_iInf
    intro ha
    exact measureFamilyModulus_le_admissible_off_null_family σ K S hS hh
      (fun a has => ha ⟨a,has⟩)
  · apply measureFamilyModulus_mono_range
    rintro v ⟨a,rfl⟩
    exact mem_range_self a.val
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MetricEnergy ===
section
open Filter
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
noncomputable section
public def metricEnergy (a b τ : ℝ) : ℝ :=
  a * Real.sqrt (b + τ) / Real.sqrt (a + τ) +
    b * Real.sqrt (a + τ) / Real.sqrt (b + τ)
theorem metricEnergy_eq_density {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 < τ) :
    metricEnergy a b τ =
      (2 * a * b + τ * (a + b)) / Real.sqrt ((a + τ) * (b + τ)) := by
  have haτ : 0 < a + τ := add_pos_of_nonneg_of_pos ha hτ
  have hbτ : 0 < b + τ := add_pos_of_nonneg_of_pos hb hτ
  have hsa : Real.sqrt (a + τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 haτ)
  have hsb : Real.sqrt (b + τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hbτ)
  have hsa2 := Real.sq_sqrt haτ.le
  have hsb2 := Real.sq_sqrt hbτ.le
  rw [Real.sqrt_mul haτ.le]
  unfold metricEnergy
  field_simp
  nlinarith
theorem metricEnergy_le_trace {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 < τ) :
    metricEnergy a b τ ≤ a + b := by
  rw [metricEnergy_eq_density ha hb hτ]
  have hp : 0 < (a + τ) * (b + τ) :=
    mul_pos (add_pos_of_nonneg_of_pos ha hτ) (add_pos_of_nonneg_of_pos hb hτ)
  have hd : 0 < Real.sqrt ((a + τ) * (b + τ)) := Real.sqrt_pos.2 hp
  apply (div_le_iff₀ hd).2
  have hn : 0 ≤ 2 * a * b + τ * (a + b) := by positivity
  apply (sq_le_sq₀ hn (mul_nonneg (add_nonneg ha hb) hd.le)).mp
  rw [mul_pow, Real.sq_sqrt hp.le]
  have hgap : 0 ≤ (a - b) ^ 2 * (a * b + τ * (a + b)) := by positivity
  nlinarith
private theorem tendsto_energy_term {a b : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun τ : ℝ => a * Real.sqrt (b + τ) / Real.sqrt (a + τ)) (𝓝 0)
      (𝓝 (Real.sqrt a * Real.sqrt b)) := by
  by_cases ha0 : a = 0
  · subst a
    simp
  have hsa : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
  have hsqrt (c : ℝ) : Tendsto (fun τ : ℝ => Real.sqrt (c + τ)) (𝓝 0)
      (𝓝 (Real.sqrt c)) := by
    have hadd : Tendsto (fun τ : ℝ => c + τ) (𝓝 0) (𝓝 (c + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa only [Function.comp_def, add_zero] using
      (Real.continuous_sqrt.tendsto (c + 0)).comp hadd
  have h : Tendsto (fun τ : ℝ => a * Real.sqrt (b + τ) / Real.sqrt (a + τ)) (𝓝 0)
      (𝓝 (a * Real.sqrt b / Real.sqrt a)) :=
    (tendsto_const_nhds.mul (hsqrt b)).div (hsqrt a) hsa
  have heq : a * Real.sqrt b / Real.sqrt a = Real.sqrt a * Real.sqrt b := by
    apply (div_eq_iff hsa).2
    have hsq := Real.sq_sqrt ha
    calc
      a * Real.sqrt b = Real.sqrt a ^ 2 * Real.sqrt b := by rw [hsq]
      _ = Real.sqrt a * Real.sqrt b * Real.sqrt a := by ring
  rwa [heq] at h
theorem tendsto_metricEnergy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (metricEnergy a b) (𝓝[>] 0) (𝓝 (2 * Real.sqrt (a * b))) := by
  have h := (tendsto_energy_term (b := b) ha).add (tendsto_energy_term (b := a) hb)
  have heq : Real.sqrt a * Real.sqrt b + Real.sqrt b * Real.sqrt a =
      2 * Real.sqrt (a * b) := by rw [Real.sqrt_mul ha]; ring
  rw [heq] at h
  exact h.mono_left nhdsWithin_le_nhds
theorem tendsto_metricEnergy_rank_one {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hrank : a * b = 0) :
    Tendsto (metricEnergy a b) (𝓝[>] 0) (𝓝 0) := by
  simpa [hrank] using tendsto_metricEnergy ha hb
end
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MetricIntegral ===
section
open Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
noncomputable section
theorem measurable_metricEnergy {X : Type*} [MeasurableSpace X]
    {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) (τ : ℝ) :
    Measurable (fun x => metricEnergy (a x) (b x) τ) := by
  unfold metricEnergy
  exact ((ha.mul (hb.add_const τ).sqrt).div (ha.add_const τ).sqrt).add
    ((hb.mul (ha.add_const τ).sqrt).div (hb.add_const τ).sqrt)
theorem tendsto_integral_metricEnergy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (htrace : Integrable (fun x => a x + b x) μ) :
    Tendsto (fun τ : ℝ => ∫ x, metricEnergy (a x) (b x) τ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, 2 * Real.sqrt (a x * b x) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => a x + b x)
  · exact Filter.Eventually.of_forall fun τ => (measurable_metricEnergy ha hb τ).aestronglyMeasurable
  · have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    filter_upwards [hpos] with τ hτ
    apply Filter.Eventually.of_forall
    intro x
    have hn : 0 ≤ metricEnergy (a x) (b x) τ := by
      have hax := ha0 x
      have hbx := hb0 x
      unfold metricEnergy
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact metricEnergy_le_trace (ha0 x) (hb0 x) hτ
  · exact htrace
  · exact Filter.Eventually.of_forall fun x => tendsto_metricEnergy (ha0 x) (hb0 x)
theorem exists_metricEnergy_integral_lt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (htrace : Integrable (fun x => a x + b x) μ) {ε : ℝ}
    (hε : (∫ x, 2 * Real.sqrt (a x * b x) ∂μ) < ε) :
    ∃ τ : ℝ, 0 < τ ∧ (∫ x, metricEnergy (a x) (b x) τ ∂μ) < ε := by
  have hlim := tendsto_integral_metricEnergy ha hb ha0 hb0 htrace
  have hsmall := hlim.eventually (gt_mem_nhds hε)
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  exact (hpos.and hsmall).exists
theorem tendsto_integral_metricEnergy_rank_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (htrace : Integrable (fun x => a x + b x) μ) (hrank : ∀ x, a x * b x = 0) :
    Tendsto (fun τ : ℝ => ∫ x, metricEnergy (a x) (b x) τ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  simpa [hrank] using tendsto_integral_metricEnergy ha hb ha0 hb0 htrace
end
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WedgeEnergy ===
section
open Finset
namespace CircleDomainRigidity.FiniteTransfer
theorem gramDet_eq_wedgeSquares (x y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, x i ^ 2) * (∑ i ∈ range n, y i ^ 2) -
      (∑ i ∈ range n, x i * y i) ^ 2 =
    ∑ j ∈ range n, ∑ i ∈ range j, (x i * y j - x j * y i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : (∑ i ∈ range n, (x i * y n - x n * y i) ^ 2) =
        y n ^ 2 * (∑ i ∈ range n, x i ^ 2) +
        x n ^ 2 * (∑ i ∈ range n, y i ^ 2) -
        (2 * x n * y n) * (∑ i ∈ range n, x i * y i) := by
      calc
        _ = ∑ i ∈ range n, (y n ^ 2 * x i ^ 2 + x n ^ 2 * y i ^ 2 -
            (2 * x n * y n) * (x i * y i)) := by
          apply sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [sum_range_succ]
    rw [← ih, hsum]
    ring
theorem sqrt_gramDet_le_wedges (x y : ℕ → ℝ) (n : ℕ) :
    Real.sqrt ((∑ i ∈ range n, x i ^ 2) * (∑ i ∈ range n, y i ^ 2) -
      (∑ i ∈ range n, x i * y i) ^ 2) ≤
    ∑ j ∈ range n, ∑ i ∈ range j, |x i * y j - x j * y i| := by
  rw [gramDet_eq_wedgeSquares]
  have hinner (j : ℕ) :
      (∑ i ∈ range j, (x i * y j - x j * y i) ^ 2) ≤
        (∑ i ∈ range j, |x i * y j - x j * y i|) ^ 2 := by
    simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg
      (s := range j) (f := fun i => |x i * y j - x j * y i|)
      (fun i _ => abs_nonneg _)
  have hnonneg (j : ℕ) : 0 ≤ ∑ i ∈ range j, |x i * y j - x j * y i| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hsum := sum_le_sum (s := range n) (fun j _ => hinner j)
  have houter := sum_sq_le_sq_sum_of_nonneg (s := range n)
    (f := fun j => ∑ i ∈ range j, |x i * y j - x j * y i|) (fun j _ => hnonneg j)
  exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun j _ => hnonneg j), hsum.trans houter⟩
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.TensorEnergy ===
section
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def upperRoot (T D : ℝ) : ℝ := (T + Real.sqrt (T ^ 2 - 4 * D)) / 2
public def lowerRoot (T D : ℝ) : ℝ := (T - Real.sqrt (T ^ 2 - 4 * D)) / 2
theorem roots_nonneg {T D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D) :
    0 ≤ upperRoot T D ∧ 0 ≤ lowerRoot T D := by
  have hs : Real.sqrt (T ^ 2 - 4 * D) ≤ T :=
    Real.sqrt_le_iff.mpr ⟨hT, by nlinarith⟩
  constructor
  · unfold upperRoot
    positivity
  · unfold lowerRoot
    linarith
theorem roots_sum (T D : ℝ) : upperRoot T D + lowerRoot T D = T := by
  unfold upperRoot lowerRoot
  ring
theorem roots_product {T D : ℝ} (hdisc : 0 ≤ T ^ 2 - 4 * D) :
    upperRoot T D * lowerRoot T D = D := by
  have hs := Real.sq_sqrt hdisc
  unfold upperRoot lowerRoot
  nlinarith
public def tensorEnergy (T D τ : ℝ) : ℝ :=
  (2 * D + τ * T) / Real.sqrt (D + τ * T + τ ^ 2)
theorem tensorEnergy_eq_metricEnergy {T D τ : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hdisc : 0 ≤ T ^ 2 - 4 * D) (hτ : 0 < τ) :
    tensorEnergy T D τ = metricEnergy (upperRoot T D) (lowerRoot T D) τ := by
  obtain ⟨hhi, hlo⟩ := roots_nonneg hT hD
  have hp := roots_product hdisc
  have hs := roots_sum T D
  rw [metricEnergy_eq_density hhi hlo hτ]
  have hn : 2 * upperRoot T D * lowerRoot T D +
      τ * (upperRoot T D + lowerRoot T D) = 2 * D + τ * T := by
    rw [hs]
    nlinarith [hp]
  have hd : (upperRoot T D + τ) * (lowerRoot T D + τ) = D + τ * T + τ ^ 2 := by
    nlinarith [hp, hs]
  rw [hn, hd]
  rfl
theorem tensorEnergy_le_trace {T D τ : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hdisc : 0 ≤ T ^ 2 - 4 * D) (hτ : 0 < τ) :
    tensorEnergy T D τ ≤ T := by
  rw [tensorEnergy_eq_metricEnergy hT hD hdisc hτ]
  exact (metricEnergy_le_trace (roots_nonneg hT hD).1 (roots_nonneg hT hD).2 hτ).trans_eq
    (roots_sum T D)
theorem tendsto_tensorEnergy {T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hdisc : 0 ≤ T ^ 2 - 4 * D) :
    Tendsto (tensorEnergy T D) (𝓝[>] 0) (𝓝 (2 * Real.sqrt D)) := by
  have h := tendsto_metricEnergy (roots_nonneg hT hD).1 (roots_nonneg hT hD).2
  rw [roots_product hdisc] at h
  apply h.congr'
  filter_upwards [show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin] with τ hτ
  exact (tensorEnergy_eq_metricEnergy hT hD hdisc hτ).symm
theorem tendsto_integral_tensorEnergy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T D : X → ℝ} (hT : Measurable T) (hD : Measurable D)
    (hT0 : ∀ x, 0 ≤ T x) (hD0 : ∀ x, 0 ≤ D x)
    (hdisc : ∀ x, 0 ≤ T x ^ 2 - 4 * D x) (htrace : Integrable T μ) :
    Tendsto (fun τ : ℝ => ∫ x, tensorEnergy (T x) (D x) τ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, 2 * Real.sqrt (D x) ∂μ)) := by
  have hmeas (τ : ℝ) : Measurable (fun x => tensorEnergy (T x) (D x) τ) := by
    unfold tensorEnergy
    fun_prop
  apply tendsto_integral_filter_of_dominated_convergence T
  · exact Filter.Eventually.of_forall fun τ => (hmeas τ).aestronglyMeasurable
  · filter_upwards [show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin] with τ hτ
    apply Filter.Eventually.of_forall
    intro x
    have hn : 0 ≤ tensorEnergy (T x) (D x) τ := by
      have ht := hT0 x
      have hd := hD0 x
      unfold tensorEnergy
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact tensorEnergy_le_trace (hT0 x) (hD0 x) (hdisc x) hτ
  · exact htrace
  · exact Filter.Eventually.of_forall fun x => tendsto_tensorEnergy (hT0 x) (hD0 x) (hdisc x)
public def covectorTrace (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, x i ^ 2) + (∑ i ∈ Finset.range n, y i ^ 2)
public def covectorDet (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, x i ^ 2) * (∑ i ∈ Finset.range n, y i ^ 2) -
    (∑ i ∈ Finset.range n, x i * y i) ^ 2
theorem covectorTrace_nonneg (x y : ℕ → ℝ) (n : ℕ) : 0 ≤ covectorTrace x y n := by
  unfold covectorTrace
  positivity
theorem covectorDet_nonneg (x y : ℕ → ℝ) (n : ℕ) : 0 ≤ covectorDet x y n := by
  unfold covectorDet
  rw [gramDet_eq_wedgeSquares]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem covector_discriminant_nonneg (x y : ℕ → ℝ) (n : ℕ) :
    0 ≤ covectorTrace x y n ^ 2 - 4 * covectorDet x y n := by
  unfold covectorTrace covectorDet
  nlinarith [sq_nonneg ((∑ i ∈ Finset.range n, x i ^ 2) -
    (∑ i ∈ Finset.range n, y i ^ 2)), sq_nonneg (∑ i ∈ Finset.range n, x i * y i)]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteEnergy ===
section
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def covectorWedges (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range j, |x i * y j - x j * y i|
theorem exists_regularization_energy_lt
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (x y : ℕ → X → ℝ) (n : ℕ)
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (htrace : Integrable (fun z => covectorTrace (fun i => x i z) (fun i => y i z) n) μ)
    (hwedge : Integrable (fun z => covectorWedges (fun i => x i z) (fun i => y i z) n) μ)
    {ε : ℝ} (hε : (∫ z, 2 * covectorWedges (fun i => x i z) (fun i => y i z) n ∂μ) < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      (∫ z, tensorEnergy
        (covectorTrace (fun i => x i z) (fun i => y i z) n)
        (covectorDet (fun i => x i z) (fun i => y i z) n) τ ∂μ) < ε := by
  let T : X → ℝ := fun z => covectorTrace (fun i => x i z) (fun i => y i z) n
  let D : X → ℝ := fun z => covectorDet (fun i => x i z) (fun i => y i z) n
  let W : X → ℝ := fun z => covectorWedges (fun i => x i z) (fun i => y i z) n
  have hT : Measurable T := by
    dsimp [T, covectorTrace]
    fun_prop
  have hD : Measurable D := by
    dsimp [D, covectorDet]
    fun_prop
  have hpoint (z : X) : 2 * Real.sqrt (D z) ≤ 2 * W z := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sqrt_gramDet_le_wedges (fun i => x i z) (fun i => y i z) n
  have hi : Integrable (fun z => 2 * Real.sqrt (D z)) μ := by
    apply (hwedge.const_mul 2).mono'
      ((hD.sqrt.const_mul 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro z
    have hnonneg : 0 ≤ 2 * Real.sqrt (D z) := by positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hpoint z
  have hlimlt : (∫ z, 2 * Real.sqrt (D z) ∂μ) < ε :=
    (integral_mono hi (hwedge.const_mul 2) hpoint).trans_lt hε
  have hlim := tendsto_integral_tensorEnergy hT hD
    (fun z => covectorTrace_nonneg (fun i => x i z) (fun i => y i z) n)
    (fun z => covectorDet_nonneg (fun i => x i z) (fun i => y i z) n)
    (fun z => covector_discriminant_nonneg (fun i => x i z) (fun i => y i z) n) htrace
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  exact (hpos.and (hlim.eventually (gt_mem_nhds hlimlt))).exists
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MetricTensor ===
section
open Matrix
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def symmetricTensor (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]
public def regularizedTensor (a b c τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmetricTensor a b c + τ • 1
theorem regularizedTensor_posDef {a b c τ : ℝ}
    (hA : (symmetricTensor a b c).PosSemidef) (hτ : 0 < τ) :
    (regularizedTensor a b c τ).PosDef :=
  Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hτ)
theorem det_regularizedTensor (a b c τ : ℝ) :
    (regularizedTensor a b c τ).det = (a * c - b ^ 2) + τ * (a + c) + τ ^ 2 := by
  simp [regularizedTensor, symmetricTensor, Matrix.det_fin_two]
  ring
theorem det_regularizedTensor_pos {a b c τ : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 ≤ a * c - b ^ 2) (hτ : 0 < τ) :
    0 < (regularizedTensor a b c τ).det := by
  rw [det_regularizedTensor]
  exact add_pos_of_nonneg_of_pos (add_nonneg hD (mul_nonneg hτ.le (add_nonneg ha hc)))
    (sq_pos_of_pos hτ)
theorem trace_inverse_energy_eq_tensorEnergy {a b c τ : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 ≤ a * c - b ^ 2) (hτ : 0 < τ) :
    Matrix.trace ((regularizedTensor a b c τ)⁻¹ * symmetricTensor a b c) *
      Real.sqrt (regularizedTensor a b c τ).det =
      tensorEnergy (a + c) (a * c - b ^ 2) τ := by
  have hpos := det_regularizedTensor_pos ha hc hD hτ
  have hne := ne_of_gt hpos
  have hspos : 0 < Real.sqrt (regularizedTensor a b c τ).det := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  have htrace : Matrix.trace ((regularizedTensor a b c τ)⁻¹ * symmetricTensor a b c) =
      (2 * (a * c - b ^ 2) + τ * (a + c)) / (regularizedTensor a b c τ).det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    simp [regularizedTensor, symmetricTensor, Matrix.trace_fin_two, div_eq_mul_inv]
    ring
  rw [htrace, tensorEnergy, ← det_regularizedTensor]
  have hmul := congrArg (fun t : ℝ => (2 * (a * c - b ^ 2) + τ * (a + c)) * t) hsq
  field_simp [hne, hspos.ne']
  nlinarith only [hmul]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.GramMetric ===
section
open Matrix MeasureTheory Finset
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def gramTensor (x y : ℕ → ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmetricTensor (∑ i ∈ range n, x i ^ 2) (∑ i ∈ range n, x i * y i)
    (∑ i ∈ range n, y i ^ 2)
theorem gramTensor_eq_sum (x y : ℕ → ℝ) (n : ℕ) :
    gramTensor x y n = ∑ i ∈ range n, Matrix.vecMulVec ![x i, y i] ![x i, y i] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramTensor, symmetricTensor, Matrix.vecMulVec, Matrix.sum_apply, pow_two, mul_comm]
theorem gramTensor_posSemidef (x y : ℕ → ℝ) (n : ℕ) : (gramTensor x y n).PosSemidef := by
  rw [gramTensor_eq_sum]
  apply Matrix.posSemidef_sum
  intro i _
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star ![x i, y i]
theorem gramTensor_energy {τ : ℝ} (hτ : 0 < τ) (x y : ℕ → ℝ) (n : ℕ) :
    Matrix.trace ((gramTensor x y n + τ • 1)⁻¹ * gramTensor x y n) *
      Real.sqrt (gramTensor x y n + τ • 1).det =
      tensorEnergy (covectorTrace x y n) (covectorDet x y n) τ := by
  exact trace_inverse_energy_eq_tensorEnergy
    (sum_nonneg (fun _ _ => sq_nonneg _)) (sum_nonneg (fun _ _ => sq_nonneg _))
    (covectorDet_nonneg x y n) hτ
theorem exists_gramMetric_energy_lt
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (x y : ℕ → X → ℝ) (n : ℕ)
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (htrace : Integrable (fun z => covectorTrace (fun i => x i z) (fun i => y i z) n) μ)
    (hwedge : Integrable (fun z => covectorWedges (fun i => x i z) (fun i => y i z) n) μ)
    {ε : ℝ} (hε : (∫ z, 2 * covectorWedges (fun i => x i z) (fun i => y i z) n ∂μ) < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      (∀ z, (gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1).PosDef) ∧
      (∫ z, Matrix.trace
        ((gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1)⁻¹ *
          gramTensor (fun i => x i z) (fun i => y i z) n) *
        Real.sqrt (gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1).det ∂μ) < ε := by
  obtain ⟨τ, hτ, henergy⟩ := exists_regularization_energy_lt x y n hx hy htrace hwedge hε
  refine ⟨τ, hτ, fun z => ?_, ?_⟩
  · exact Matrix.PosDef.posSemidef_add (gramTensor_posSemidef _ _ _)
      (Matrix.PosDef.one.smul hτ)
  · simpa only [gramTensor_energy hτ] using henergy
theorem exists_smooth_gramMetric_on_bounded
    (x y : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S) {ε : ℝ}
    (hε : (∫ z in S, 2 * covectorWedges (fun i => x i z) (fun i => y i z) n) < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ContDiff ℝ ∞ (fun z => gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1) ∧
      (∀ z, (gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1).PosDef) ∧
      (∫ z in S, Matrix.trace
        ((gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1)⁻¹ *
          gramTensor (fun i => x i z) (fun i => y i z) n) *
        Real.sqrt (gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1).det) < ε := by
  have hT : Continuous (fun z => covectorTrace (fun i => x i z) (fun i => y i z) n) := by
    unfold covectorTrace
    fun_prop
  have hW : Continuous (fun z => covectorWedges (fun i => x i z) (fun i => y i z) n) := by
    unfold covectorWedges
    fun_prop
  have hTi : IntegrableOn (fun z => covectorTrace (fun i => x i z) (fun i => y i z) n) S :=
    (hT.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set subset_closure
  have hWi : IntegrableOn (fun z => covectorWedges (fun i => x i z) (fun i => y i z) n) S :=
    (hW.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set subset_closure
  obtain ⟨τ, hτ, hPD, hE⟩ := exists_gramMetric_energy_lt x y n
    (fun i => (hx i).continuous.measurable) (fun i => (hy i).continuous.measurable) hTi hWi hε
  refine ⟨τ, hτ, ?_, hPD, hE⟩
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [gramTensor, symmetricTensor]
    <;> fun_prop
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CutoffStaircase ===
section
open Filter
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def cutoffStaircase {X : Type*} (u χ : X → ℝ) (P : ℝ → ℝ) (x : X) : ℝ :=
  u x + χ x * (P (u x) - u x)
theorem hasFDerivAt_cutoffStaircase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u χ : E → ℝ} {P : ℝ → ℝ} {x : E} {du dχ : E →L[ℝ] ℝ} {p : ℝ}
    (hu : HasFDerivAt u du x) (hχ : HasFDerivAt χ dχ x) (hP : HasDerivAt P p (u x)) :
    HasFDerivAt (cutoffStaircase u χ P)
      ((1 - χ x + χ x * p) • du + (P (u x) - u x) • dχ) x := by
  have hd := hu.add (hχ.mul ((hP.comp_hasFDerivAt x hu).sub hu))
  have hderiv : ((1 - χ x + χ x * p) • du + (P (u x) - u x) • dχ) =
      du + (χ x • (p • du - du) + (P ∘ u - u) x • dχ) := by
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply,
      Function.comp_apply]
    ring
  rw [hderiv]
  exact hd
theorem contDiff_cutoffStaircase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {u χ : E → ℝ} {P : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hχ : ContDiff ℝ n χ) (hP : ContDiff ℝ n P) :
    ContDiff ℝ n (cutoffStaircase u χ P) :=
  hu.add (hχ.mul ((hP.comp hu).sub hu))
theorem cutoffStaircase_of_zero {X : Type*} {u χ : X → ℝ} {P : ℝ → ℝ} {x : X}
    (hχ : χ x = 0) : cutoffStaircase u χ P x = u x := by
  simp [cutoffStaircase, hχ]
theorem cutoffStaircase_of_one {X : Type*} {u χ : X → ℝ} {P : ℝ → ℝ} {x : X}
    (hχ : χ x = 1) : cutoffStaircase u χ P x = P (u x) := by
  simp [cutoffStaircase, hχ]
theorem cutoffStaircase_period {X : Type*} {u χ : X → ℝ} {P : ℝ → ℝ}
    (T : X → X) (hu : ∀ x, u (T x) = u x + 1) (hχ : ∀ x, χ (T x) = χ x)
    (hP : ∀ t, P (t + 1) = P t + 1) (x : X) :
    cutoffStaircase u χ P (T x) = cutoffStaircase u χ P x + 1 := by
  simp only [cutoffStaircase, hu, hχ, hP]
  ring
theorem abs_cutoffStaircase_sub_le {X : Type*} {u χ : X → ℝ} {P : ℝ → ℝ}
    {x : X} {h : ℝ} (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1)
    (hP : |P (u x) - u x| ≤ h) :
    |cutoffStaircase u χ P x - u x| ≤ h := by
  have hχ : |χ x| ≤ 1 := abs_le.mpr ⟨by linarith, hχ1⟩
  calc
    |cutoffStaircase u χ P x - u x| = |χ x| * |P (u x) - u x| := by
      simp [cutoffStaircase, abs_mul]
    _ ≤ 1 * h := mul_le_mul hχ hP (abs_nonneg _) (by norm_num)
    _ = h := one_mul h
theorem cutoff_multiplier_nonneg {P : ℝ → ℝ} (hP : Monotone P)
    {χ x : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    0 ≤ 1 - χ + χ * deriv P x :=
  add_nonneg (sub_nonneg.mpr hχ1) (mul_nonneg hχ0 hP.deriv_nonneg)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarExtension ===
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem contDiff_collar_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f χ : E → ℝ} {n : ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hχ : ContDiff ℝ n χ)
    (hzero : ∀ᶠ x in 𝓝ˢ Uᶜ, χ x = 0) (c : ℝ) :
    ContDiff ℝ n (fun x => c + χ x * (f x - c)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact contDiffAt_const.add
      (hχ.contDiffAt.mul ((hf.contDiffAt (hU.mem_nhds hx)).sub contDiffAt_const))
  · have heq : (fun y => c + χ y * (f y - c)) =ᶠ[𝓝 x] (fun _ => c) := by
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq heq
theorem exists_smooth_collar_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U A : Set E} (hU : IsOpen U) (hA : IsClosed A) (hAU : A ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝ˢ A] f ∧ ∀ x ∉ U, F x = c := by
  have hd : Disjoint Uᶜ A := Set.disjoint_left.mpr (fun x hx hxa => hx (hAU hxa))
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hA hd (n := (⊤ : ℕ∞))
  have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun x => c + χ x * (f x - c), contDiff_collar_cutoff hU hf hχ hzero c, ?_, ?_⟩
  · filter_upwards [hone] with x hx
    simp [hx]
  · intro x hx
    change c + χ x * (f x - c) = c
    rw [hzero.self_of_nhdsSet x hx]
    ring
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.Staircase ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def smoothStaircase (h δ x : ℝ) : ℝ :=
  h * ((⌊x / h⌋ : ℝ) + Real.smoothTransition
    ((x - h * (⌊x / h⌋ : ℝ) - (h / 2 - δ)) / (2 * δ)))
private theorem cell_lower {h : ℝ} (hh : 0 < h) (x : ℝ) :
    h * (⌊x / h⌋ : ℝ) ≤ x := by
  have hx := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
  simpa only [mul_comm] using hx
private theorem cell_upper {h : ℝ} (hh : 0 < h) (x : ℝ) :
    x < h * ((⌊x / h⌋ : ℝ) + 1) := by
  have hx := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
  simpa only [mul_comm] using hx
theorem smoothStaircase_lower {h : ℝ} (hh : 0 ≤ h) (δ x : ℝ) :
    h * (⌊x / h⌋ : ℝ) ≤ smoothStaircase h δ x := by
  unfold smoothStaircase
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Real.smoothTransition.nonneg _)) hh
theorem smoothStaircase_upper {h : ℝ} (hh : 0 ≤ h) (δ x : ℝ) :
    smoothStaircase h δ x ≤ h * ((⌊x / h⌋ : ℝ) + 1) := by
  unfold smoothStaircase
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (Real.smoothTransition.le_one _)) hh
theorem smoothStaircase_add_period {h : ℝ} (hh : 0 < h) (δ x : ℝ) :
    smoothStaircase h δ (x + h) = smoothStaircase h δ x + h := by
  have hfloor : ⌊(x + h) / h⌋ = ⌊x / h⌋ + 1 := by
    rw [add_div, div_self hh.ne', Int.floor_add_one]
  have hresid : x + h - h * ((⌊x / h⌋ : ℝ) + 1) = x - h * (⌊x / h⌋ : ℝ) := by
    ring
  simp only [smoothStaircase, hfloor, Int.cast_add, Int.cast_one, hresid]
  ring
theorem abs_smoothStaircase_sub_le {h : ℝ} (hh : 0 < h) (δ x : ℝ) :
    |smoothStaircase h δ x - x| ≤ h := by
  have hl := smoothStaircase_lower hh.le δ x
  have hu := smoothStaircase_upper hh.le δ x
  have hcl := cell_lower hh x
  have hcu := cell_upper hh x
  apply abs_le.mpr
  constructor <;> nlinarith
theorem monotone_smoothStaircase {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    Monotone (smoothStaircase h δ) := by
  intro x y hxy
  have hfloor := Int.floor_mono ((div_le_div_iff_of_pos_right hh).mpr hxy)
  rcases lt_or_eq_of_le hfloor with hlt | heq
  · have hi : ⌊x / h⌋ + 1 ≤ ⌊y / h⌋ := Int.add_one_le_iff.mpr hlt
    have hir : (⌊x / h⌋ : ℝ) + 1 ≤ (⌊y / h⌋ : ℝ) := by exact_mod_cast hi
    exact (smoothStaircase_upper hh.le δ x).trans
      ((mul_le_mul_of_nonneg_left hir hh.le).trans (smoothStaircase_lower hh.le δ y))
  · simp only [smoothStaircase, heq]
    apply mul_le_mul_of_nonneg_left _ hh.le
    apply add_le_add (le_refl _)
    apply Real.smoothTransition.monotone
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * δ)).mpr
    linarith
private theorem smoothStaircase_eq_near_lattice {h δ x : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (n : ℤ)
    (hl : h * n - h / 4 < x) (hu : x < h * n + h / 4) :
    smoothStaircase h δ x = h * n := by
  have hlow : n - 1 ≤ ⌊x / h⌋ := by
    apply Int.le_floor.mpr
    apply (le_div_iff₀ hh).mpr
    simp only [Int.cast_sub, Int.cast_one]
    nlinarith
  have hupp : ⌊x / h⌋ ≤ n := by
    apply Int.floor_le_iff.mpr
    apply (div_lt_iff₀ hh).mpr
    nlinarith
  have hcases : ⌊x / h⌋ = n - 1 ∨ ⌊x / h⌋ = n := by omega
  rcases hcases with hleft | hright
  · have harg : 1 ≤ (x - h * ((n - 1 : ℤ) : ℝ) - (h / 2 - δ)) / (2 * δ) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
      simp only [Int.cast_sub, Int.cast_one]
      nlinarith
    simp only [smoothStaircase, hleft]
    rw [Real.smoothTransition.one_of_one_le harg]
    push_cast
    ring
  · have harg : (x - h * (n : ℝ) - (h / 2 - δ)) / (2 * δ) ≤ 0 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr
      nlinarith
    simp only [smoothStaircase, hright, Real.smoothTransition.zero_of_nonpos harg, add_zero]
private theorem smoothStaircase_eventually_eq_lattice {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (n : ℤ) :
    smoothStaircase h δ =ᶠ[𝓝 (h * n)] (fun _ => h * n) := by
  filter_upwards [Ioo_mem_nhds (by linarith : h * (n : ℝ) - h / 4 < h * n)
    (by linarith : h * (n : ℝ) < h * n + h / 4)] with y hy
  exact smoothStaircase_eq_near_lattice hh hδ hδh n hy.1 hy.2
private theorem smoothStaircase_eventually_eq_cell {h δ x : ℝ}
    (hh : 0 < h) (n : ℤ) (hl : h * n < x) (hu : x < h * (n + 1)) :
    smoothStaircase h δ =ᶠ[𝓝 x] (fun y => h * ((n : ℝ) +
      Real.smoothTransition ((y - h * n - (h / 2 - δ)) / (2 * δ)))) := by
  filter_upwards [Ioo_mem_nhds hl hu] with y hy
  have hfloor : ⌊y / h⌋ = n := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hh).mpr
      nlinarith [hy.1]
    · apply (div_lt_iff₀ hh).mpr
      nlinarith [hy.2]
  simp only [smoothStaircase, hfloor]
theorem contDiff_smoothStaircase {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) :
    ContDiff ℝ ∞ (smoothStaircase h δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let n : ℤ := ⌊x / h⌋
  by_cases hx : x = h * n
  · have heq : smoothStaircase h δ =ᶠ[𝓝 x] (fun _ => h * n) := by
      simpa only [hx] using smoothStaircase_eventually_eq_lattice hh hδ hδh n
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hl : h * n < x := lt_of_le_of_ne (cell_lower hh x) (Ne.symm hx)
    have hu : x < h * (n + 1) := cell_upper hh x
    have hc : ContDiff ℝ ∞ (fun y : ℝ => h * ((n : ℝ) +
        Real.smoothTransition ((y - h * n - (h / 2 - δ)) / (2 * δ)))) := by
      fun_prop
    exact hc.contDiffAt.congr_of_eventuallyEq (smoothStaircase_eventually_eq_cell hh n hl hu)
private theorem transition_hasDerivAt_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt Real.smoothTransition 0 t := by
  have hd : HasDerivWithinAt Real.smoothTransition 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
      (fun y hy => Real.smoothTransition.zero_of_nonpos (hy.trans ht))
      (Real.smoothTransition.zero_of_nonpos ht)
  have hzero := hd.deriv_eq_zero (uniqueDiffWithinAt_Iic t)
  simpa only [hzero] using
    ((Real.smoothTransition.contDiff (n := 1)).differentiable_one t).hasDerivAt
private theorem transition_hasDerivAt_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt Real.smoothTransition 0 t := by
  have hd : HasDerivWithinAt Real.smoothTransition 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr
      (fun y hy => Real.smoothTransition.one_of_one_le (ht.trans hy))
      (Real.smoothTransition.one_of_one_le ht)
  have hzero := hd.deriv_eq_zero (uniqueDiffWithinAt_Ici t)
  simpa only [hzero] using
    ((Real.smoothTransition.contDiff (n := 1)).differentiable_one t).hasDerivAt
theorem deriv_smoothStaircase_nonneg {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ deriv (smoothStaircase h δ) x :=
  (monotone_smoothStaircase hh hδ).deriv_nonneg
theorem deriv_smoothStaircase_eq_zero {h δ x : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hfar : ∀ n : ℤ, δ ≤ |x - h * ((n : ℝ) + 1 / 2)|) :
    deriv (smoothStaircase h δ) x = 0 := by
  let n : ℤ := ⌊x / h⌋
  by_cases hx : x = h * n
  · have heq : smoothStaircase h δ =ᶠ[𝓝 x] (fun _ => h * n) := by
      simpa only [hx] using smoothStaircase_eventually_eq_lattice hh hδ hδh n
    exact ((hasDerivAt_const x (h * (n : ℝ))).congr_of_eventuallyEq heq).deriv
  · have hl : h * n < x := lt_of_le_of_ne (cell_lower hh x) (Ne.symm hx)
    have hu : x < h * (n + 1) := cell_upper hh x
    have htrans : HasDerivAt Real.smoothTransition 0
        ((x - h * n - (h / 2 - δ)) / (2 * δ)) := by
      rcases le_abs.mp (hfar n) with hr | hl
      · apply transition_hasDerivAt_zero_of_one_le
        apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
        nlinarith
      · apply transition_hasDerivAt_zero_of_nonpos
        apply (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr
        nlinarith
    have harg : HasDerivAt
        (fun y : ℝ => (y - h * n - (h / 2 - δ)) / (2 * δ)) (1 / (2 * δ)) x :=
      (((hasDerivAt_id x).sub_const (h * n)).sub_const (h / 2 - δ)).div_const (2 * δ)
    have hcell : HasDerivAt (fun y : ℝ => h * ((n : ℝ) +
        Real.smoothTransition ((y - h * n - (h / 2 - δ)) / (2 * δ)))) 0 x := by
      convert! ((htrans.comp x harg).const_add (n : ℝ)).const_mul h using 1
      simp
    exact (hcell.congr_of_eventuallyEq (smoothStaircase_eventually_eq_cell hh n hl hu)).deriv
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LinePayment ===
section
open MeasureTheory Set
namespace CircleDomainRigidity
theorem integral_sq_le_length_mul_integral_sq {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * (∫ x in a..b, g x ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let J := ∫ x in a..b, g x
  have hpoly : (fun x => ((b - a) * g x - J) ^ 2) =
      (fun x => (b - a) ^ 2 * g x ^ 2 - (2 * (b - a) * J) * g x + J ^ 2) := by
    funext x
    ring
  have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun x => sq_nonneg ((b - a) * g x - J))
  rw [hpoly, intervalIntegral.integral_add
      ((hg2.const_mul _).sub (hg.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (hg2.const_mul _) (hg.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hmul : (b - a) * J ^ 2 ≤
      (b - a) * ((b - a) * (∫ x in a..b, g x ^ 2)) := by
    dsimp [J] at *
    nlinarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hab)
theorem line_payment_of_hasDerivAt {f d : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hi : IntervalIntegrable d volume a b)
    (hi2 : IntervalIntegrable (fun x => d x ^ 2) volume a b)
    (ha : f a = 0) (hcone : f c = 1) :
    1 ≤ (b - a) * (∫ x in a..b, d x ^ 2) := by
  have hsub : uIcc a c ⊆ uIcc a b :=
    uIcc_subset_uIcc_left (by simpa [uIcc_of_le (hc.1.trans hc.2)] using hc)
  have hiac := hi.mono_set hsub
  have hi2ac := hi2.mono_set hsub
  have hFTC : (∫ x in a..c, d x) = f c - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1
      (hf.mono (Icc_subset_Icc le_rfl hc.2))
      (fun x hx => hd x ⟨hx.1, lt_of_lt_of_le hx.2 hc.2⟩) hiac
  have hmono : (∫ x in a..c, d x ^ 2) ≤ ∫ x in a..b, d x ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2
      (Filter.Eventually.of_forall (fun x => sq_nonneg (d x))) hi2
  have henergy : 0 ≤ ∫ x in a..b, d x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (hc.1.trans hc.2)
      (fun x => sq_nonneg (d x))
  calc
    1 = (∫ x in a..c, d x) ^ 2 := by rw [hFTC, hcone, ha]; norm_num
    _ ≤ (c - a) * (∫ x in a..c, d x ^ 2) :=
      integral_sq_le_length_mul_integral_sq hc.1 hiac hi2ac
    _ ≤ (c - a) * (∫ x in a..b, d x ^ 2) :=
      mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hc.1)
    _ ≤ (b - a) * (∫ x in a..b, d x ^ 2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hc.2 a) henergy
theorem line_payment_of_contDiff {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : c ∈ Icc a b)
    (ha : f a = 0) (hcone : f c = 1) :
    1 ≤ (b - a) * (∫ x in a..b, deriv f x ^ 2) := by
  exact line_payment_of_hasDerivAt hc hf.continuous.continuousOn
    (fun x _ => (hf.differentiable_one x).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable a b)
    ((hf.continuous_deriv_one.pow 2).intervalIntegrable a b) ha hcone
theorem line_payment_on_symmetric_interval {f : ℝ → ℝ} {L c : ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hc : c ∈ Icc (-L) L)
    (ha : f (-L) = 0) (hcone : f c = 1) :
    1 / (2 * L) ≤ ∫ x in (-L)..L, deriv f x ^ 2 := by
  apply (div_le_iff₀ (mul_pos (by norm_num) hL)).mpr
  have h := line_payment_of_contDiff hf hc ha hcone
  nlinarith
theorem line_payment_of_absolutelyContinuous {f : ℝ → ℝ} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hc : c ∈ Icc a b)
    (hi2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume a b)
    (ha : f a = 0) (hcone : f c = 1) :
    1 ≤ (b - a) * (∫ x in a..b, deriv f x ^ 2) := by
  have hsub : uIcc a c ⊆ uIcc a b :=
    uIcc_subset_uIcc_left (by simpa [uIcc_of_le (hc.1.trans hc.2)] using hc)
  have hiac := hf.intervalIntegrable_deriv.mono_set hsub
  have hi2ac := hi2.mono_set hsub
  have hFTC := (hf.mono hsub).integral_deriv_eq_sub
  have hmono : (∫ x in a..c, deriv f x ^ 2) ≤ ∫ x in a..b, deriv f x ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2
      (Filter.Eventually.of_forall (fun x => sq_nonneg (deriv f x))) hi2
  have henergy : 0 ≤ ∫ x in a..b, deriv f x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (hc.1.trans hc.2)
      (fun x => sq_nonneg (deriv f x))
  calc
    1 = (∫ x in a..c, deriv f x) ^ 2 := by rw [hFTC, hcone, ha]; norm_num
    _ ≤ (c - a) * (∫ x in a..c, deriv f x ^ 2) :=
      integral_sq_le_length_mul_integral_sq hc.1 hiac hi2ac
    _ ≤ (c - a) * (∫ x in a..b, deriv f x ^ 2) :=
      mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hc.1)
    _ ≤ (b - a) * (∫ x in a..b, deriv f x ^ 2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hc.2 a) henergy
theorem line_payment_on_symmetric_interval_of_absolutelyContinuous
    {f : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hf : AbsolutelyContinuousOnInterval f (-L) L) (hc : c ∈ Icc (-L) L)
    (hi2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume (-L) L)
    (ha : f (-L) = 0) (hcone : f c = 1) :
    1 / (2 * L) ≤ ∫ x in (-L)..L, deriv f x ^ 2 := by
  apply (div_le_iff₀ (mul_pos (by norm_num) hL)).mpr
  have h := line_payment_of_absolutelyContinuous hf hc hi2 ha hcone
  nlinarith
theorem integrated_line_payment_of_absolutelyContinuous
    {v : ℝ → ℝ → ℝ} {L a b : ℝ} (hL : 0 < L) (hab : a ≤ b)
    (hEnergy : Integrable (fun p : ℝ × ℝ => deriv (v p.1) p.2 ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-L) L))))
    (hSlices : ∀ᵐ y ∂volume.restrict (Ioc a b),
      AbsolutelyContinuousOnInterval (v y) (-L) L ∧ v y (-L) = 0 ∧
        ∃ c ∈ Icc (-L) L, v y c = 1) :
    (b - a) / (2 * L) ≤
      ∫ p : ℝ × ℝ, deriv (v p.1) p.2 ^ 2
        ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-L) L))) := by
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hLL : -L ≤ L := by linarith
  have hbound : ∀ᵐ y ∂volume.restrict (Ioc a b),
      1 / (2 * L) ≤ ∫ x in Ioc (-L) L, deriv (v y) x ^ 2 := by
    filter_upwards [hSlices, hEnergy.prod_right_ae] with y hy hiy
    obtain ⟨hAC, hzero, c, hc, hone⟩ := hy
    have hi2 : IntervalIntegrable (fun x => deriv (v y) x ^ 2) volume (-L) L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hLL).mpr hiy
    simpa only [intervalIntegral.integral_of_le hLL] using
      line_payment_on_symmetric_interval_of_absolutelyContinuous hL hAC hc hi2 hzero hone
  calc
    (b - a) / (2 * L) = ∫ _y in Ioc a b, (1 / (2 * L) : ℝ) := by
      simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        div_eq_mul_inv]
    _ ≤ ∫ y in Ioc a b, ∫ x in Ioc (-L) L, deriv (v y) x ^ 2 :=
      integral_mono_ae (integrable_const _) hEnergy.integral_prod_left hbound
    _ = _ := (integral_prod _ hEnergy).symm
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.StaircaseMean ===
section
open MeasureTheory
namespace CircleDomainRigidity.FiniteTransfer
theorem integral_shifted_deriv_eq_period {P : ℝ → ℝ} {h : ℝ}
    (hP : ContDiff ℝ 1 P) (hperiod : ∀ x, P (x + h) = P x + h) (x : ℝ) :
    (∫ θ in (0 : ℝ)..h, deriv P (x - θ)) = h := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero,
    intervalIntegral.integral_deriv_of_contDiffOn_uIcc hP.contDiffOn]
  have heq := hperiod (x - h)
  have hx : x - h + h = x := by ring
  rw [hx] at heq
  linarith
theorem average_shifted_deriv_eq_one {P : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hP : ContDiff ℝ 1 P)
    (hperiod : ∀ x, P (x + h) = P x + h) (x : ℝ) :
    (∫ θ in (0 : ℝ)..h, deriv P (x - θ)) / h = 1 := by
  rw [integral_shifted_deriv_eq_period hP hperiod, div_self hh.ne']
theorem integral_cutoff_multiplier {P : ℝ → ℝ} {h : ℝ}
    (hP : ContDiff ℝ 1 P) (hperiod : ∀ x, P (x + h) = P x + h)
    (x χ : ℝ) :
    (∫ θ in (0 : ℝ)..h, (1 - χ) + χ * deriv P (x - θ)) = h := by
  have hi : IntervalIntegrable (fun θ => deriv P (x - θ)) volume 0 h :=
    (hP.continuous_deriv_one.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul χ),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_shifted_deriv_eq_period hP hperiod]
  simp only [sub_zero, smul_eq_mul]
  ring
theorem integral_independent_cutoff_multipliers
    {P Q : ℝ → ℝ} {h : ℝ}
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hperiodP : ∀ x, P (x + h) = P x + h)
    (hperiodQ : ∀ x, Q (x + h) = Q x + h) (x y χ ψ : ℝ) :
    (∫ θ in (0 : ℝ)..h, ∫ φ in (0 : ℝ)..h,
      ((1 - χ) + χ * deriv P (x - θ)) *
        ((1 - ψ) + ψ * deriv Q (y - φ))) = h ^ 2 := by
  simp_rw [intervalIntegral.integral_const_mul,
    integral_cutoff_multiplier hQ hperiodQ]
  rw [intervalIntegral.integral_mul_const,
    integral_cutoff_multiplier hP hperiodP]
  ring
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ShiftedStaircase ===
section
open MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def shiftedStaircase (h δ θ x : ℝ) : ℝ :=
  smoothStaircase h δ ((x + h / 2) - θ) + θ - h / 2
theorem contDiff_shiftedStaircase {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (θ : ℝ) :
    ContDiff ℝ ∞ (shiftedStaircase h δ θ) := by
  have hP := contDiff_smoothStaircase hh hδ hδh
  unfold shiftedStaircase
  exact ((hP.comp ((contDiff_id.add contDiff_const).sub contDiff_const)).add
    contDiff_const).sub contDiff_const
theorem monotone_shiftedStaircase {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (θ : ℝ) :
    Monotone (shiftedStaircase h δ θ) := by
  intro x y hxy
  unfold shiftedStaircase
  exact sub_le_sub_right (add_le_add
    (monotone_smoothStaircase hh hδ (by linarith)) (le_refl θ)) (h / 2)
theorem abs_shiftedStaircase_sub_le {h : ℝ} (hh : 0 < h) (δ θ x : ℝ) :
    |shiftedStaircase h δ θ x - x| ≤ h := by
  have heq : shiftedStaircase h δ θ x - x =
      smoothStaircase h δ ((x + h / 2) - θ) - ((x + h / 2) - θ) := by
    unfold shiftedStaircase
    ring
  rw [heq]
  exact abs_smoothStaircase_sub_le hh δ _
theorem shiftedStaircase_add_period {h : ℝ} (hh : 0 < h) (δ θ x : ℝ) :
    shiftedStaircase h δ θ (x + h) = shiftedStaircase h δ θ x + h := by
  have heq : (x + h + h / 2) - θ = ((x + h / 2) - θ) + h := by ring
  simp only [shiftedStaircase, heq, smoothStaircase_add_period hh]
  ring
theorem shiftedStaircase_add_nat_mul_period {h : ℝ} (hh : 0 < h)
    (δ θ x : ℝ) (N : ℕ) :
    shiftedStaircase h δ θ (x + N * h) = shiftedStaircase h δ θ x + N * h := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : x + (↑(N + 1) : ℝ) * h = (x + N * h) + h := by push_cast; ring
    rw [heq, shiftedStaircase_add_period hh, ih]
    push_cast
    ring
theorem shiftedStaircase_add_one {N : ℕ} (hN : 0 < N) (δ θ x : ℝ) :
    shiftedStaircase (1 / (N : ℝ)) δ θ (x + 1) =
      shiftedStaircase (1 / (N : ℝ)) δ θ x + 1 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmul : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [ne_of_gt hNr]
  simpa only [hmul] using shiftedStaircase_add_nat_mul_period
    (div_pos zero_lt_one hNr) δ θ x N
theorem deriv_shiftedStaircase {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (θ x : ℝ) :
    deriv (shiftedStaircase h δ θ) x =
      deriv (smoothStaircase h δ) ((x + h / 2) - θ) := by
  have hP := (contDiff_smoothStaircase hh hδ hδh).differentiable (by simp)
  have harg : HasDerivAt (fun t : ℝ => (t + h / 2) - θ) 1 x :=
    ((hasDerivAt_id x).add_const (h / 2)).sub_const θ
  have hd := (((hP ((x + h / 2) - θ)).hasDerivAt.comp x harg).add_const θ).sub_const (h / 2)
  convert! hd.deriv using 1
  simp
theorem deriv_shiftedStaircase_nonneg {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (θ x : ℝ) :
    0 ≤ deriv (shiftedStaircase h δ θ) x :=
  (monotone_shiftedStaircase hh hδ θ).deriv_nonneg
theorem deriv_shiftedStaircase_eq_zero {h δ θ x : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hfar : ∀ n : ℤ, δ ≤ |x - (θ + h * n)|) :
    deriv (shiftedStaircase h δ θ) x = 0 := by
  rw [deriv_shiftedStaircase hh hδ hδh]
  apply deriv_smoothStaircase_eq_zero hh hδ hδh
  intro n
  convert hfar n using 1
  congr 1
  ring
theorem continuous_shiftedStaircase_deriv {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (x : ℝ) :
    Continuous (fun θ => deriv (shiftedStaircase h δ θ) x) := by
  simp_rw [deriv_shiftedStaircase hh hδ hδh]
  have hP : ContDiff ℝ 1 (smoothStaircase h δ) :=
    (contDiff_smoothStaircase hh hδ hδh).of_le (by simp)
  exact hP.continuous_deriv_one.comp (continuous_const.sub continuous_id)
theorem integral_shiftedStaircase_deriv {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (x : ℝ) :
    (∫ θ in (0 : ℝ)..h, deriv (shiftedStaircase h δ θ) x) = h := by
  simp_rw [deriv_shiftedStaircase hh hδ hδh]
  exact integral_shifted_deriv_eq_period
    ((contDiff_smoothStaircase hh hδ hδh).of_le (by simp))
    (smoothStaircase_add_period hh δ) (x + h / 2)
theorem average_shiftedStaircase_deriv {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (x : ℝ) :
    (∫ θ in (0 : ℝ)..h, deriv (shiftedStaircase h δ θ) x) / h = 1 := by
  rw [integral_shiftedStaircase_deriv hh hδ hδh, div_self hh.ne']
theorem integral_shiftedStaircase_cutoff_multiplier {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (x χ : ℝ) :
    (∫ θ in (0 : ℝ)..h, (1 - χ) + χ * deriv (shiftedStaircase h δ θ) x) = h := by
  simp_rw [deriv_shiftedStaircase hh hδ hδh]
  exact integral_cutoff_multiplier
    ((contDiff_smoothStaircase hh hδ hδh).of_le (by simp))
    (smoothStaircase_add_period hh δ) (x + h / 2) χ
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.WedgeEstimate ===
section
namespace CircleDomainRigidity.FiniteTransfer
public def planarWedge (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1
theorem planarWedge_cutoff_expansion (u v c : ℝ × ℝ) (q p r s : ℝ) :
    planarWedge (q • u + r • c) (p • v + s • c) =
      q * p * planarWedge u v + q * s * planarWedge u c + r * p * planarWedge c v := by
  simp only [planarWedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
theorem abs_planarWedge_cutoff_le (u v c : ℝ × ℝ) {q p r s h : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hr : |r| ≤ h) (hs : |s| ≤ h) :
    |planarWedge (q • u + r • c) (p • v + s • c)| ≤
      q * p * |planarWedge u v| + h * q * |planarWedge u c| +
        h * p * |planarWedge c v| := by
  rw [planarWedge_cutoff_expansion]
  calc
    |q * p * planarWedge u v + q * s * planarWedge u c + r * p * planarWedge c v| ≤
        |q * p * planarWedge u v| + |q * s * planarWedge u c| +
          |r * p * planarWedge c v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = q * p * |planarWedge u v| + |s| * q * |planarWedge u c| +
          |r| * p * |planarWedge c v| := by
      simp only [abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
      ring
    _ ≤ _ := by
      gcongr
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.WedgeMean ===
section
open MeasureTheory Set
namespace CircleDomainRigidity.FiniteTransfer
theorem integral_cutoff_wedge_le
    (u v c : ℝ × ℝ) {q p r s : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hq : Continuous q) (hp : Continuous p) (hr : Continuous r) (hs : Continuous s)
    (hq0 : ∀ t ∈ Icc 0 h, 0 ≤ q t) (hp0 : ∀ t ∈ Icc 0 h, 0 ≤ p t)
    (hrh : ∀ t ∈ Icc 0 h, |r t| ≤ h) (hsh : ∀ t ∈ Icc 0 h, |s t| ≤ h)
    (hqmean : (∫ t in Icc 0 h, q t) = h)
    (hpmean : (∫ t in Icc 0 h, p t) = h) :
    (∫ z in Icc 0 h ×ˢ Icc 0 h,
      |planarWedge (q z.1 • u + r z.1 • c) (p z.2 • v + s z.2 • c)|
      ∂volume.prod volume) ≤
      h ^ 2 * |planarWedge u v| + h ^ 3 *
        (|planarWedge u c| + |planarWedge c v|) := by
  let A := |planarWedge u v|
  let B := |planarWedge u c|
  let C := |planarWedge c v|
  let D := Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h
  have hcompact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hf : IntegrableOn (fun z : ℝ × ℝ =>
      |planarWedge (q z.1 • u + r z.1 • c) (p z.2 • v + s z.2 • c)|)
      D (volume.prod volume) := by
    apply ContinuousOn.integrableOn_compact hcompact
    unfold planarWedge
    fun_prop
  have hqp : IntegrableOn (fun z : ℝ × ℝ => (q z.1 * p z.2) * A)
      D (volume.prod volume) := by
    apply ContinuousOn.integrableOn_compact hcompact
    fun_prop
  have hq1 : IntegrableOn (fun z : ℝ × ℝ => (q z.1 * 1) * (h * B))
      D (volume.prod volume) := by
    apply ContinuousOn.integrableOn_compact hcompact
    fun_prop
  have h1p : IntegrableOn (fun z : ℝ × ℝ => (1 * p z.2) * (h * C))
      D (volume.prod volume) := by
    apply ContinuousOn.integrableOn_compact hcompact
    fun_prop
  have hbound := setIntegral_mono_on hf ((hqp.add hq1).add h1p) hcompact.measurableSet
    (fun z hz => (abs_planarWedge_cutoff_le u v c (hq0 _ hz.1)
      (hp0 _ hz.2) (hrh _ hz.1) (hsh _ hz.2)).trans_eq (by dsimp [A, B, C]; ring))
  have hone : (∫ t in Icc (0 : ℝ) h, (1 : ℝ)) = h := by
    simp [hh]
  have hqint : (∫ z in Icc 0 h ×ˢ Icc 0 h, q z.1 ∂volume.prod volume) = h * h := by
    simpa only [mul_one, hqmean, hone] using
      (setIntegral_prod_mul (μ := volume) (ν := volume)
        q (fun _ : ℝ => (1 : ℝ)) (Icc 0 h) (Icc 0 h))
  have hpint : (∫ z in Icc 0 h ×ˢ Icc 0 h, p z.2 ∂volume.prod volume) = h * h := by
    simpa only [one_mul, hpmean, hone] using
      (setIntegral_prod_mul (μ := volume) (ν := volume)
        (fun _ : ℝ => (1 : ℝ)) p (Icc 0 h) (Icc 0 h))
  calc
    _ ≤ (∫ z in D, (q z.1 * p z.2) * A + (q z.1 * 1) * (h * B) +
        (1 * p z.2) * (h * C) ∂volume.prod volume) := hbound
    _ = h ^ 2 * A + h ^ 3 * (B + C) := by
      have hadd := integral_add (hqp.add hq1) h1p
      have hadd' := integral_add hqp hq1
      simp only [Pi.add_apply] at hadd hadd'
      rw [hadd, hadd']
      simp only [D, integral_mul_const, setIntegral_prod_mul, hqmean, hpmean, hqint,
        one_mul, hpint]
      ring
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.StaircaseWedge ===
section
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem continuous_shiftedStaircase_value {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (x : ℝ) :
    Continuous (fun θ => shiftedStaircase h δ θ x) := by
  unfold shiftedStaircase
  exact (((contDiff_smoothStaircase hh hδ hδh).continuous.comp
    (continuous_const.sub continuous_id)).add continuous_id).sub continuous_const
theorem average_staircase_wedge_le (u v c : ℝ × ℝ) (x y : ℝ)
    {h δ χ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (∫ z in Icc 0 h ×ˢ Icc 0 h,
      |planarWedge
        (((1 - χ) + χ * deriv (shiftedStaircase h δ z.1) x) • u +
          (shiftedStaircase h δ z.1 x - x) • c)
        (((1 - χ) + χ * deriv (shiftedStaircase h δ z.2) y) • v +
          (shiftedStaircase h δ z.2 y - y) • c)| ∂volume.prod volume) / h ^ 2 ≤
      |planarWedge u v| + h * (|planarWedge u c| + |planarWedge c v|) := by
  let q := fun θ => (1 - χ) + χ * deriv (shiftedStaircase h δ θ) x
  let p := fun θ => (1 - χ) + χ * deriv (shiftedStaircase h δ θ) y
  let r := fun θ => shiftedStaircase h δ θ x - x
  let s := fun θ => shiftedStaircase h δ θ y - y
  have hq : Continuous q := continuous_const.add
    (continuous_const.mul (continuous_shiftedStaircase_deriv hh hδ hδh x))
  have hp : Continuous p := continuous_const.add
    (continuous_const.mul (continuous_shiftedStaircase_deriv hh hδ hδh y))
  have hr : Continuous r := (continuous_shiftedStaircase_value hh hδ hδh x).sub continuous_const
  have hs : Continuous s := (continuous_shiftedStaircase_value hh hδ hδh y).sub continuous_const
  have hq0 (θ : ℝ) : 0 ≤ q θ :=
    add_nonneg (sub_nonneg.mpr hχ1)
      (mul_nonneg hχ0 (deriv_shiftedStaircase_nonneg hh hδ θ x))
  have hp0 (θ : ℝ) : 0 ≤ p θ :=
    add_nonneg (sub_nonneg.mpr hχ1)
      (mul_nonneg hχ0 (deriv_shiftedStaircase_nonneg hh hδ θ y))
  have hqm : (∫ θ in Icc 0 h, q θ) = h := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
    exact integral_shiftedStaircase_cutoff_multiplier hh hδ hδh x χ
  have hpm : (∫ θ in Icc 0 h, p θ) = h := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
    exact integral_shiftedStaircase_cutoff_multiplier hh hδ hδh y χ
  have hbound := integral_cutoff_wedge_le u v c hh.le hq hp hr hs
    (fun θ _ => hq0 θ) (fun θ _ => hp0 θ)
    (fun θ _ => abs_shiftedStaircase_sub_le hh δ θ x)
    (fun θ _ => abs_shiftedStaircase_sub_le hh δ θ y) hqm hpm
  apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
  exact hbound.trans_eq (by ring)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RandomShifts ===
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def shiftLaw (h : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Icc 0 h)
theorem shiftLaw_eq (h : ℝ) :
    shiftLaw h = (ENNReal.ofReal h)⁻¹ • volume.restrict (Icc 0 h) := by
  simp only [shiftLaw, ProbabilityTheory.cond, Real.volume_Icc, sub_zero]
theorem shiftLaw_isProbabilityMeasure {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (shiftLaw h) := by
  apply cond_isProbabilityMeasure_of_finite
  · simp [Real.volume_Icc, hh]
  · simp [Real.volume_Icc]
theorem integral_shiftLaw_pair (h : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂(shiftLaw h).prod (shiftLaw h)) =
      (∫ z in Icc 0 h ×ˢ Icc 0 h, f z ∂volume.prod volume) / h ^ 2 := by
  rw [shiftLaw_eq, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← Measure.prod_restrict, integral_smul_measure]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul]
  by_cases hh : 0 ≤ h
  · rw [ENNReal.toReal_ofReal hh]
    ring
  · have he : Icc 0 h = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hh)
    simp [he]
theorem measurePreserving_grid_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun θ : Fin n → ℝ => (θ i, θ j))
      (Measure.pi (fun _ => μ)) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  have hind := (iIndepFun_pi (μ := fun _ : Fin n => μ)
    (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  have hmap := hind.map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : Fin n => μ) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq] using hmap
theorem integral_grid_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : ℝ × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    (∫ θ, f (θ i, θ j) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ z, f z ∂μ.prod μ := by
  have hp := measurePreserving_grid_pair μ hij
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf)).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GoodSample ===
section
open MeasureTheory Filter
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_good_sample {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f g : X → ℝ} {P : X → Prop} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hP : ∀ᵐ x ∂μ, P x)
    (hmean : (∫ x, f x ∂μ) / A + (∫ x, g x ∂μ) / B < 1) :
    ∃ x, P x ∧ f x < A ∧ g x < B := by
  by_contra hgood
  have hi := (hf.div_const A).add (hg.div_const B)
  have hpoint : ∀ᵐ x ∂μ, (1 : ℝ) ≤ f x / A + g x / B := by
    filter_upwards [hf0, hg0, hP] with x hfx hgx hPx
    have hfa : 0 ≤ f x / A := div_nonneg hfx hA.le
    have hgb : 0 ≤ g x / B := div_nonneg hgx hB.le
    rcases lt_or_ge (f x) A with hlt | hge
    · have hgB : B ≤ g x := le_of_not_gt fun hltg => hgood ⟨x, hPx, hlt, hltg⟩
      have hh : 1 ≤ g x / B := (le_div_iff₀ hB).mpr (by simpa using hgB)
      linarith
    · have hh : 1 ≤ f x / A := (le_div_iff₀ hA).mpr (by simpa using hge)
      linarith
  have hbound := integral_mono_ae (integrable_const (1 : ℝ)) hi hpoint
  simp only [Pi.add_apply] at hbound
  rw [integral_add (hf.div_const A) (hg.div_const B), integral_div, integral_div] at hbound
  have hge : (1 : ℝ) ≤ (∫ x, f x ∂μ) / A + (∫ x, g x ∂μ) / B := by
    simpa using hbound
  exact (not_lt_of_ge hge) hmean
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ReciprocalGridSelection ===
section
open Set MeasureTheory Filter
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
public noncomputable def reciprocalGridStep (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)
public noncomputable def reciprocalGridLaw (n N : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => shiftLaw (reciprocalGridStep N))
theorem reciprocalGridStep_pos (N : ℕ) : 0 < reciprocalGridStep N := by
  unfold reciprocalGridStep
  positivity
theorem reciprocalGridStep_le_one (N : ℕ) : reciprocalGridStep N ≤ 1 := by
  unfold reciprocalGridStep
  apply (div_le_one (by positivity : 0 < (N : ℝ) + 1)).mpr
  exact le_add_of_nonneg_left (Nat.cast_nonneg N)
theorem reciprocalGridStep_mul_denominator (N : ℕ) :
    reciprocalGridStep N * ((N : ℝ) + 1) = 1 := by
  unfold reciprocalGridStep
  exact div_mul_cancel₀ 1 (by positivity)
theorem reciprocalGridStep_tendsto_zero :
    Tendsto reciprocalGridStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
theorem reciprocalGridLaw_isProbabilityMeasure (n N : ℕ) :
    IsProbabilityMeasure (reciprocalGridLaw n N) := by
  let := shiftLaw_isProbabilityMeasure (reciprocalGridStep_pos N)
  unfold reciprocalGridLaw
  infer_instance
theorem exists_actual_compatible_good_grid {n : ℕ}
    (W J : ℕ → (Fin n → ℝ) → ℝ) (P : ℕ → (Fin n → ℝ) → Prop)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hWi : ∀ N, Integrable (W N) (reciprocalGridLaw n N))
    (hJi : ∀ N, Integrable (J N) (reciprocalGridLaw n N))
    (hW0 : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ W N θ)
    (hJ0 : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ J N θ)
    (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    (hWmean : ∀ᶠ N in atTop, (∫ θ, W N θ ∂reciprocalGridLaw n N) < η / 4)
    (hJmean : Tendsto
      (fun N => reciprocalGridStep N ^ 2 * (∫ θ, J N θ ∂reciprocalGridLaw n N))
      atTop (𝓝 0)) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < δ ∧ P N θ ∧ W N θ < η ∧
      reciprocalGridStep N * Real.sqrt (J N θ) < η := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hsmall : ∀ᶠ N in atTop,
      reciprocalGridStep N < δ ∧
      (∫ θ, W N θ ∂reciprocalGridLaw n N) < η / 4 ∧
      reciprocalGridStep N ^ 2 * (∫ θ, J N θ ∂reciprocalGridLaw n N) < η ^ 2 / 4 := by
    filter_upwards [reciprocalGridStep_tendsto_zero.eventually_lt_const hδ, hWmean,
      hJmean.eventually_lt_const (by positivity : 0 < η ^ 2 / 4)] with N hN hW hJ
    exact ⟨hN, hW, hJ⟩
  obtain ⟨N, hN, hW, hJ⟩ := hsmall.exists
  let := reciprocalGridLaw_isProbabilityMeasure n N
  have hGi : Integrable (fun θ => reciprocalGridStep N ^ 2 * J N θ)
      (reciprocalGridLaw n N) := (hJi N).const_mul _
  have hG0 : ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ reciprocalGridStep N ^ 2 * J N θ :=
    (hJ0 N).mono (fun θ hθ => mul_nonneg (sq_nonneg _) hθ)
  have hWr : (∫ θ, W N θ ∂reciprocalGridLaw n N) / η < (1 : ℝ) / 4 :=
    (div_lt_iff₀ hη).mpr (by nlinarith)
  have hJr : (∫ θ, reciprocalGridStep N ^ 2 * J N θ ∂reciprocalGridLaw n N) / η ^ 2 <
      (1 : ℝ) / 4 := by
    rw [integral_const_mul]
    exact (div_lt_iff₀ hη2).mpr (by nlinarith)
  obtain ⟨θ, hθP, hθW, hθJ⟩ := exists_good_sample hη hη2 (hWi N) hGi
    (hW0 N) hG0 ((hP N).and (hJ0 N)) (by linarith)
  refine ⟨N, θ, hN, hθP.1, hθW, ?_⟩
  have hsquare : (reciprocalGridStep N * Real.sqrt (J N θ)) ^ 2 < η ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hθP.2]
  exact (sq_lt_sq₀
    (mul_nonneg (reciprocalGridStep_pos N).le (Real.sqrt_nonneg _)) hη.le).mp hsquare
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ThinCollar ===
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem reciprocalGridStep_antitone : Antitone reciprocalGridStep := by
  intro m n hmn
  unfold reciprocalGridStep
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hmn 1
theorem iInter_outer_thickenings_eq_empty
    {E : Type*} [MetricSpace E] {K : Set E} (hK : IsClosed K) :
    (⋂ n : ℕ, thickening (reciprocalGridStep n) K \ K) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' := mem_iInter.mp hx
  have hxK : x ∈ closure K := by
    rw [closure_eq_iInter_thickening]
    apply mem_iInter₂.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (reciprocalGridStep_tendsto_zero.eventually
      (gt_mem_nhds hε)).exists
    exact thickening_mono hn.le K (hx' n).1
  exact (hx' 0).2 (hK.closure_eq ▸ hxK)
theorem tendsto_integral_outer_thickenings
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : Set E} (hK : IsClosed K)
    {f : E → ℝ} (hf : IntegrableOn f (thickening 1 K) μ) :
    Tendsto (fun n => ∫ x in thickening (reciprocalGridStep n) K \ K, f x ∂μ)
      atTop (𝓝 0) := by
  have ht := tendsto_setIntegral_of_antitone
    (fun n : ℕ => isOpen_thickening.measurableSet.diff hK.measurableSet)
    (fun m n hmn => sdiff_subset_sdiff_left (thickening_mono
      (reciprocalGridStep_antitone hmn) K))
    (f := f) (μ := μ) ⟨0, by
      simpa only [reciprocalGridStep, Nat.cast_zero, zero_add, div_one]
        using hf.mono_set sdiff_subset⟩
  simpa only [iInter_outer_thickenings_eq_empty hK, setIntegral_empty] using ht
theorem exists_smooth_interpolation_small_change
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K S U : Set E} (hK : IsCompact K) (hS : Bornology.IsBounded S)
    (hSm : MeasurableSet S) (hU : IsOpen U) (hKU : K ⊆ U)
    (H : E × ℝ → ℝ) (hH : ContinuousOn H (univ ×ˢ Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Set E) (χ : E → ℝ), IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 0) ∧ (∀ x ∉ N, χ x = 1) ∧
      (∫ x in S \ K, |H (x, χ x) - H (x, 1)| ∂μ) < ε := by
  have hbox := hK.cthickening (r := 1)
  have hprod : IsCompact (cthickening 1 K ×ˢ Icc (0 : ℝ) 1) := hbox.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hprod.exists_bound_of_continuousOn
    (hH.mono (prod_mono (subset_univ _) Subset.rfl))
  let C : ℝ := 2 * max B 0
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (le_max_right _ _)
  have hbound {x : E} (hx : x ∈ cthickening 1 K) {t : ℝ} (ht : t ∈ Icc 0 1) :
      |H (x,t) - H (x,1)| ≤ C := by
    calc
      |H (x,t) - H (x,1)| ≤ |H (x,t)| + |H (x,1)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB _ ⟨hx, ht⟩) (hB _ ⟨hx, by norm_num⟩)
      _ ≤ C := by dsimp [C]; linarith [le_max_left B 0]
  have hCi : IntegrableOn (fun _ : E => C) (thickening 1 K) μ :=
    (continuous_const.continuousOn.integrableOn_compact hbox).mono_set
      (thickening_subset_cthickening 1 K)
  have hsmall := (tendsto_integral_outer_thickenings hK.isClosed hCi).eventually
    (gt_mem_nhds hε)
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hthin := reciprocalGridStep_tendsto_zero.eventually (gt_mem_nhds hr)
  obtain ⟨n, hnsmall, hnthin⟩ := (hsmall.and hthin).exists
  let N := thickening (reciprocalGridStep n) K
  have hN : IsOpen N := isOpen_thickening
  have hKN : K ⊆ N := self_subset_thickening (reciprocalGridStep_pos n) K
  have hNU : N ⊆ U := (thickening_subset_cthickening _ K).trans
    ((cthickening_mono hnthin.le K).trans hrU)
  obtain ⟨χ, hzero, hone, hχrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hK.isClosed hN.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKN) (n := (⊤ : ℕ∞))
  have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  have hχone : ∀ x ∉ N, χ x = 1 := fun x hx => hone.self_of_nhdsSet x hx
  have h1 : Continuous (fun x : E => H (x,1)) :=
    hH.comp_continuous (by fun_prop) (by intro x; exact ⟨mem_univ x, by norm_num⟩)
  have hc : Continuous (fun x : E => H (x,χ x)) :=
    hH.comp_continuous (continuous_id.prodMk hχ.continuous)
      (fun x => ⟨mem_univ x, hχrange x⟩)
  let g : E → ℝ := fun x => |H (x,χ x) - H (x,1)|
  have hgi : IntegrableOn g (S \ K) μ :=
    ((hc.sub h1).abs.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set
      (sdiff_subset.trans subset_closure)
  have hT : MeasurableSet (S \ K) := hSm.diff hK.isClosed.measurableSet
  have heq : (∫ x in S \ K, g x ∂μ) = ∫ x in (S \ K) ∩ N, g x ∂μ := by
    have hz : (∫ x in (S \ K) \ N, g x ∂μ) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      simp only [g, hχone x hx.2, sub_self, abs_zero]
    have hadd := integral_inter_add_sdiff hN.measurableSet hgi
    rw [hz, add_zero] at hadd
    exact hadd.symm
  have hCNi : IntegrableOn (fun _ : E => C) (N \ K) μ :=
    hCi.mono_set (sdiff_subset.trans (thickening_mono (reciprocalGridStep_le_one n) K))
  refine ⟨N, χ, hN, hKN, hNU, hχ, hχrange, hzero, hχone, ?_⟩
  change (∫ x in S \ K, g x ∂μ) < ε
  rw [heq]
  calc
    (∫ x in (S \ K) ∩ N, g x ∂μ) ≤ ∫ x in (S \ K) ∩ N, C ∂μ := by
      apply setIntegral_mono_on (hgi.mono_set inter_subset_left)
        (hCNi.mono_set (by intro x hx; exact ⟨hx.2, hx.1.2⟩))
        (hT.inter hN.measurableSet)
      intro x hx
      exact hbound ((thickening_subset_cthickening _ K
        ((thickening_mono (reciprocalGridStep_le_one n) K) hx.2))) (hχrange x)
    _ ≤ ∫ x in N \ K, C ∂μ :=
      setIntegral_mono_set hCNi (Eventually.of_forall (fun _ => hC))
        (Eventually.of_forall (fun _ hx => ⟨hx.2, hx.1.2⟩))
    _ < ε := hnsmall
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MetricInterpolation ===
section
open Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public abbrev PlanarMetric := Matrix (Fin 2) (Fin 2) ℝ
public def matrixEnergy (A g : PlanarMetric) : ℝ :=
  Matrix.trace (g⁻¹ * A) * Real.sqrt g.det
public def blendMetric (g : PlanarMetric) (t : ℝ) : PlanarMetric :=
  (1 - t) • 1 + t • g
@[simp] theorem blendMetric_zero (g : PlanarMetric) : blendMetric g 0 = 1 := by
  simp [blendMetric]
@[simp] theorem blendMetric_one (g : PlanarMetric) : blendMetric g 1 = g := by
  simp [blendMetric]
theorem blendMetric_posDef {g : PlanarMetric} (hg : g.PosDef)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (blendMetric g t).PosDef := by
  by_cases hz : t = 0
  · simpa only [hz, blendMetric_zero] using (Matrix.PosDef.one : (1 : PlanarMetric).PosDef)
  · exact Matrix.PosDef.posSemidef_add
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht.2))
      (hg.smul (lt_of_le_of_ne ht.1 (Ne.symm hz)))
theorem continuousOn_matrixEnergy
    {X : Type*} [TopologicalSpace X] {D : Set X}
    {A g : X → PlanarMetric} (hA : Continuous A) (hg : Continuous g)
    (hPD : ∀ x ∈ D, (g x).PosDef) :
    ContinuousOn (fun x => matrixEnergy (A x) (g x)) D := by
  have hi : ContinuousOn (fun x => (g x).det⁻¹) D :=
    hg.matrix_det.continuousOn.inv₀ (fun x hx => (hPD x hx).det_pos.ne')
  have hiMat : ContinuousOn (fun x => (g x).det⁻¹ • (g x).adjugate) D :=
    hi.smul hg.matrix_adjugate.continuousOn
  have hm : ContinuousOn (fun x => ((g x).det⁻¹ • (g x).adjugate) * A x) D :=
    hiMat.mul hA.continuousOn
  have ht : ContinuousOn (fun x => Matrix.trace (((g x).det⁻¹ • (g x).adjugate) * A x)) D :=
    (continuous_id.matrix_trace : Continuous (Matrix.trace : PlanarMetric → ℝ)).comp_continuousOn hm
  simpa only [matrixEnergy, Matrix.inv_def, Ring.inverse_eq_inv, Pi.mul_def] using
    ht.mul hg.matrix_det.sqrt.continuousOn
theorem exists_core_preserving_metric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K S U : Set E} (hK : IsCompact K) (hS : Bornology.IsBounded S)
    (hSm : MeasurableSet S) (hU : IsOpen U) (hKU : K ⊆ U)
    (A g : E → PlanarMetric) (hA : Continuous A) (hg : ContDiff ℝ ∞ g)
    (hPD : ∀ x, (g x).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Set E) (g' : E → PlanarMetric), IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧
      ContDiff ℝ ∞ g' ∧ (∀ x, (g' x).PosDef) ∧
      (∀ᶠ x in 𝓝ˢ K, g' x = 1) ∧ (∀ x ∉ N, g' x = g x) ∧
      (∫ x in S \ K, |matrixEnergy (A x) (g' x) - matrixEnergy (A x) (g x)| ∂μ) < ε := by
  let H : E × ℝ → ℝ := fun p => matrixEnergy (A p.1) (blendMetric (g p.1) p.2)
  have hblend : Continuous (fun p : E × ℝ => blendMetric (g p.1) p.2) := by
    unfold blendMetric
    fun_prop
  have hH : ContinuousOn H (univ ×ˢ Icc 0 1) :=
    continuousOn_matrixEnergy (hA.comp continuous_fst) hblend
      (fun p hp => blendMetric_posDef (hPD p.1) hp.2)
  obtain ⟨N, χ, hN, hKN, hNU, hχ, hrange, hzero, hone, hchange⟩ :=
    exists_smooth_interpolation_small_change (μ := μ) hK hS hSm hU hKU H hH hε
  let g' : E → PlanarMetric := fun x => blendMetric (g x) (χ x)
  refine ⟨N, g', hN, hKN, hNU, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [g', blendMetric]
    exact (contDiff_const.sub hχ).smul contDiff_const |>.add (hχ.smul hg)
  · exact fun x => blendMetric_posDef (hPD x) (hrange x)
  · filter_upwards [hzero] with x hx
    simp only [g', hx, blendMetric_zero]
  · intro x hx
    simp only [g', hone x hx, blendMetric_one]
  · simpa only [H, g', blendMetric_one] using hchange
theorem continuous_matrixEnergy
    {X : Type*} [TopologicalSpace X] {A g : X → PlanarMetric}
    (hA : Continuous A) (hg : Continuous g) (hPD : ∀ x, (g x).PosDef) :
    Continuous (fun x => matrixEnergy (A x) (g x)) :=
  continuousOn_univ.mp (continuousOn_matrixEnergy hA hg (fun x _ => hPD x))
theorem integral_lt_of_abs_sub_lt
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {ε b : ℝ}
    (hchange : (∫ x, |f x - g x| ∂μ) < ε)
    (hbase : (∫ x, g x ∂μ) < b) :
    (∫ x, f x ∂μ) < b + ε := by
  have hle : (∫ x, f x ∂μ) - (∫ x, g x ∂μ) ≤ ∫ x, |f x - g x| ∂μ := by
    rw [← integral_sub hf hg]
    exact integral_mono (hf.sub hg) (hf.sub hg).abs (fun x => le_abs_self _)
  linarith
theorem exists_smooth_core_gramMetric
    (x y : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    {K S U : Set (ℝ × ℝ)} (hK : IsCompact K) (hS : Bornology.IsBounded S)
    (hSm : MeasurableSet S) (hU : IsOpen U) (hKU : K ⊆ U) {ε : ℝ}
    (hε : (∫ z in S \ K, 2 * covectorWedges (fun i => x i z) (fun i => y i z) n) < ε) :
    ∃ (τ : ℝ) (N : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → PlanarMetric),
      0 < τ ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧ (∀ᶠ z in 𝓝ˢ K, g z = 1) ∧
      (∀ z ∉ N, g z = gramTensor (fun i => x i z) (fun i => y i z) n + τ • 1) ∧
      (∫ z in S \ K, matrixEnergy (gramTensor (fun i => x i z) (fun i => y i z) n) (g z)) < ε := by
  let A := fun z => gramTensor (fun i => x i z) (fun i => y i z) n
  obtain ⟨τ, hτ, hreg, hPD, henergy⟩ := exists_smooth_gramMetric_on_bounded x y n hx hy
    (hS.subset sdiff_subset) hε
  let g₀ := fun z => A z + τ • 1
  change ContDiff ℝ ∞ g₀ at hreg
  change (∫ z in S \ K, matrixEnergy (A z) (g₀ z)) < ε at henergy
  have hAc : Continuous A := by
    have h := hreg.continuous.sub (continuous_const (y := τ • (1 : PlanarMetric)))
    change Continuous (fun z => A z + τ • 1 - τ • 1) at h
    simpa only [add_sub_cancel_right] using h
  have hci := continuous_matrixEnergy hAc hreg.continuous hPD
  let I := ∫ z in S \ K, matrixEnergy (A z) (g₀ z)
  obtain ⟨N, g, hN, hKN, hNU, hg, hgPD, hcore, hout, hchange⟩ :=
    exists_core_preserving_metric (μ := volume) hK hS hSm hU hKU A g₀ hAc hreg hPD
      (sub_pos.mpr henergy)
  have hgi := continuous_matrixEnergy hAc hg.continuous hgPD
  have hbasei : IntegrableOn (fun z => matrixEnergy (A z) (g₀ z)) (S \ K) :=
    (hci.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set
      (sdiff_subset.trans subset_closure)
  have hnewi : IntegrableOn (fun z => matrixEnergy (A z) (g z)) (S \ K) :=
    (hgi.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set
      (sdiff_subset.trans subset_closure)
  refine ⟨τ, N, g, hτ, hN, hKN, hNU, hg, hgPD, hcore, hout, ?_⟩
  have hle : (∫ z in S \ K, matrixEnergy (A z) (g z)) - I ≤
      ∫ z in S \ K, |matrixEnergy (A z) (g z) - matrixEnergy (A z) (g₀ z)| := by
    dsimp only [I]
    rw [← integral_sub hnewi hbasei]
    exact integral_mono (hnewi.sub hbasei) (hnewi.sub hbasei).abs
      (fun _ => le_abs_self _)
  change (∫ z in S \ K, |matrixEnergy (A z) (g z) - matrixEnergy (A z) (g₀ z)|) < ε - I
    at hchange
  linarith
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoordinateEnergy ===
section
open Matrix Finset
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def covectorEnergy (v : Fin 2 → ℝ) (g : PlanarMetric) : ℝ :=
  v ⬝ᵥ (g⁻¹ *ᵥ v) * Real.sqrt g.det
theorem covectorEnergy_eq_matrixEnergy (v : Fin 2 → ℝ) (g : PlanarMetric) :
    covectorEnergy v g = matrixEnergy (Matrix.vecMulVec v v) g := by
  rw [matrixEnergy, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  exact congrArg (fun a : ℝ => a * Real.sqrt g.det) (dotProduct_comm _ _)
theorem covectorEnergy_nonneg (v : Fin 2 → ℝ) {g : PlanarMetric} (hg : g.PosDef) :
    0 ≤ covectorEnergy v g := by
  apply mul_nonneg _ (Real.sqrt_nonneg _)
  simpa only [star_trivial] using hg.inv.posSemidef.dotProduct_mulVec_nonneg v
@[simp] theorem covectorEnergy_identity (a b : ℝ) :
    covectorEnergy ![a,b] 1 = a ^ 2 + b ^ 2 := by
  simp [covectorEnergy, dotProduct, Fin.sum_univ_two, pow_two]
theorem gramEnergy_eq_sum_covectorEnergy (x y : ℕ → ℝ) (n : ℕ) (g : PlanarMetric) :
    matrixEnergy (gramTensor x y n) g =
      ∑ i ∈ range n, covectorEnergy ![x i,y i] g := by
  rw [gramTensor_eq_sum]
  simp only [covectorEnergy_eq_matrixEnergy, matrixEnergy, Finset.mul_sum,
    Matrix.trace_sum, Finset.sum_mul]
theorem covectorEnergy_le_gramEnergy (x y : ℕ → ℝ) {i n : ℕ} (hi : i < n)
    {g : PlanarMetric} (hg : g.PosDef) :
    covectorEnergy ![x i,y i] g ≤ matrixEnergy (gramTensor x y n) g := by
  rw [gramEnergy_eq_sum_covectorEnergy]
  exact single_le_sum (f := fun j => covectorEnergy ![x j,y j] g)
    (fun j _ => covectorEnergy_nonneg _ hg) (mem_range.mpr hi)
theorem gramEnergy_nonneg (x y : ℕ → ℝ) (n : ℕ) {g : PlanarMetric} (hg : g.PosDef) :
    0 ≤ matrixEnergy (gramTensor x y n) g := by
  rw [gramEnergy_eq_sum_covectorEnergy]
  exact sum_nonneg (fun i _ => covectorEnergy_nonneg _ hg)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.EnergyLocalization ===
section
open Set MeasureTheory Filter
namespace CircleDomainRigidity.FiniteTransfer
theorem localized_energy_lt
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S K E : Set X} (hS : MeasurableSet S) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hEK : E ⊆ K)
    {f g T : X → ℝ} (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (hT : IntegrableOn T (S \ K) μ)
    (hcore : ∀ x ∈ S ∩ K, f x = g x)
    (hg0 : ∀ x ∈ S, 0 ≤ g x) (htail : ∀ x ∈ S \ K, f x ≤ T x)
    {ε : ℝ} (hε : (∫ x in S \ K, T x ∂μ) < ε) :
    (∫ x in S \ E, f x ∂μ) < (∫ x in S \ E, g x ∂μ) + ε := by
  have hdiff : (S \ E) \ K = S \ K := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · exact fun hx => ⟨⟨hx.1, fun he => hx.2 (hEK he)⟩, hx.2⟩
  have heq : (∫ x in (S \ E) ∩ K, f x ∂μ) = ∫ x in (S \ E) ∩ K, g x ∂μ :=
    setIntegral_congr_fun ((hS.diff hE).inter hK)
      (fun x hx => hcore x ⟨hx.1.1, hx.2⟩)
  have hsplit := integral_inter_add_sdiff hK (hf.mono_set (s := S \ E) sdiff_subset)
  rw [hdiff, heq] at hsplit
  have htail' : (∫ x in S \ K, f x ∂μ) < ε :=
    (setIntegral_mono_on (hf.mono_set sdiff_subset) hT (hS.diff hK) htail).trans_lt hε
  have hcore' : (∫ x in (S \ E) ∩ K, g x ∂μ) ≤ ∫ x in S \ E, g x ∂μ :=
    setIntegral_mono_set (hg.mono_set sdiff_subset)
      ((ae_restrict_mem (hS.diff hE)).mono (fun x hx => hg0 x hx.1))
      (Eventually.of_forall (fun _ hx => hx.1))
  linarith
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RankOneFilling ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def planarGradient (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))
@[simp] theorem planarGradient_const (c : ℝ) (x : ℝ × ℝ) :
    planarGradient (fun _ => c) x = 0 := by
  simp [planarGradient]
theorem exists_rank_one_collar_extension {ι : Type*} (k : ι)
    {U A : Set (ℝ × ℝ)} (hU : IsOpen U) (hA : IsClosed A) (hAU : A ⊆ U)
    (f : ι → (ℝ × ℝ) → ℝ) (c : ι → ℝ)
    (hfk : ContDiffOn ℝ ∞ (f k) U)
    (hinactive : ∀ i, i ≠ k → EqOn (f i) (fun _ => c i) U) :
    ∃ F : ι → (ℝ × ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (F i)) ∧
      (∀ᶠ x in 𝓝ˢ A, ∀ i, F i x = f i x) ∧
      (∀ i x, x ∉ U → F i x = c i) ∧
      (∀ i j, i ≠ j → ∀ x, planarWedge (planarGradient (F i) x)
        (planarGradient (F j) x) = 0) := by
  classical
  obtain ⟨g, hg, hag, hgc⟩ := exists_smooth_collar_extension hU hA hAU hfk (c k)
  let F : ι → (ℝ × ℝ) → ℝ := fun i => if i = k then g else fun _ => c i
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · simpa [F, hi] using hg
    · simpa [F, hi] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => c i))
  · have hUnhds : U ∈ 𝓝ˢ A := hU.mem_nhdsSet.mpr hAU
    filter_upwards [hag, hUnhds] with x hx hxU i
    by_cases hi : i = k
    · simpa [F, hi] using hx
    · simpa [F, hi] using (hinactive i hi hxU).symm
  · intro i x hx
    by_cases hi : i = k
    · simpa [F, hi] using hgc x hx
    · simp [F, hi]
  · intro i j hij x
    by_cases hi : i = k
    · have hj : j ≠ k := fun hj => hij (hi.trans hj.symm)
      simp [F, hj, planarWedge]
    · simp [F, hi, planarWedge]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalCoordinateMetric ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def coordinateGram (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) (z : ℝ × ℝ) : PlanarMetric :=
  gramTensor (fun i => (planarGradient (f i) z).1) (fun i => (planarGradient (f i) z).2) n
public def coordinateWedges (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  covectorWedges (fun i => (planarGradient (f i) z).1)
    (fun i => (planarGradient (f i) z).2) n
theorem exists_metric_for_local_coordinates
    (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) {Ω Q K U : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {ε : ℝ}
    (hε : (∫ z in Q \ K, 2 * coordinateWedges f n z) < ε) :
    ∃ (τ : ℝ) (N : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → PlanarMetric),
      0 < τ ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧ (∀ᶠ z in 𝓝ˢ K, g z = 1) ∧
      (∀ z ∈ Q \ N, g z = coordinateGram f n z + τ • 1) ∧
      (∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z)) < ε := by
  choose F hF hFeq hFoff using fun i =>
    exists_smooth_collar_extension hΩ hQ.isClosed hQΩ (hf i) 0
  have hgrad (i : ℕ) {z : ℝ × ℝ} (hz : z ∈ Q) :
      planarGradient (F i) z = planarGradient (f i) z := by
    have heq := ((hFeq i).filter_mono (nhds_le_nhdsSet hz)).fderiv_eq (𝕜 := ℝ)
    simp only [planarGradient, heq]
  let x : ℕ → (ℝ × ℝ) → ℝ := fun i z => (planarGradient (F i) z).1
  let y : ℕ → (ℝ × ℝ) → ℝ := fun i z => (planarGradient (F i) z).2
  have hx (i : ℕ) : ContDiff ℝ ∞ (x i) :=
    ((hF i).fderiv_right (by simp)).clm_apply contDiff_const
  have hy (i : ℕ) : ContDiff ℝ ∞ (y i) :=
    ((hF i).fderiv_right (by simp)).clm_apply contDiff_const
  have hG {z : ℝ × ℝ} (hz : z ∈ Q) :
      gramTensor (fun i => x i z) (fun i => y i z) n = coordinateGram f n z := by
    dsimp [x, y, coordinateGram]
    simp only [hgrad _ hz]
  have hW {z : ℝ × ℝ} (hz : z ∈ Q) :
      covectorWedges (fun i => x i z) (fun i => y i z) n = coordinateWedges f n z := by
    dsimp [x, y, coordinateWedges]
    simp only [hgrad _ hz]
  have hε' : (∫ z in Q \ K, 2 * covectorWedges (fun i => x i z) (fun i => y i z) n) < ε := by
    have heq : (∫ z in Q \ K, 2 * covectorWedges (fun i => x i z) (fun i => y i z) n) =
        ∫ z in Q \ K, 2 * coordinateWedges f n z :=
      setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.isClosed.measurableSet)
        (fun z hz => congrArg (fun a : ℝ => 2 * a) (hW hz.1))
    exact heq.trans_lt hε
  obtain ⟨τ, N, g, hτ, hN, hKN, hNU, hg, hgPD, hcore, hout, henergy⟩ :=
    exists_smooth_core_gramMetric x y n hx hy hK hQ.isBounded
      hQ.isClosed.measurableSet hU hKU hε'
  refine ⟨τ, N, g, hτ, hN, hKN, hNU, hg, hgPD, hcore, ?_, ?_⟩
  · intro z hz
    rw [hout z hz.2, hG hz.1]
  · have heq : (∫ z in Q \ K, matrixEnergy
        (gramTensor (fun i => x i z) (fun i => y i z) n) (g z)) =
        ∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z) :=
      setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.isClosed.measurableSet)
        (fun z hz => congrArg (fun A => matrixEnergy A (g z)) (hG hz.1))
    exact heq.symm.trans_lt henergy
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BandIncidence ===
section
open Set MeasureTheory Filter
open scoped ENNReal
namespace CircleDomainRigidity
public noncomputable def weightedBandIncidence {T ι : Type*}
    (E : ι → Set T) (m : ι → ℝ) (t : T) : ℝ≥0∞ :=
  ∑' s, (E s).indicator (fun _ => ENNReal.ofReal (m s)) t
theorem measurable_weightedBandIncidence {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (E : ι → Set T) (m : ι → ℝ) (hE : ∀ s, MeasurableSet (E s)) :
    Measurable (weightedBandIncidence E m) :=
  Measurable.tsum (fun s => measurable_const.indicator (hE s))
theorem weightedBandIncidence_toReal_eq {T ι : Type*}
    (E : ι → Set T) (m : ι → ℝ) (hm : ∀ s, 0 ≤ m s) (t : T) :
    (weightedBandIncidence E m t).toReal = ∑' s, (E s).indicator (fun _ => m s) t := by
  classical
  rw [weightedBandIncidence, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro s
    by_cases ht : t ∈ E s
    · simp only [indicator_of_mem ht, ENNReal.toReal_ofReal (hm s)]
    · simp only [indicator_of_notMem ht, ENNReal.toReal_zero]
  · intro s
    by_cases ht : t ∈ E s
    · simpa only [indicator_of_mem ht] using ENNReal.ofReal_ne_top
    · simp only [indicator_of_notMem ht, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
theorem lintegral_weightedBandIncidence {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m : ι → ℝ) (hE : ∀ s, MeasurableSet (E s)) :
    ∫⁻ t, weightedBandIncidence E m t ∂ν = ∑' s, ENNReal.ofReal (m s) * ν (E s) := by
  unfold weightedBandIncidence
  rw [lintegral_tsum]
  · apply tsum_congr
    intro s
    exact lintegral_indicator_const (hE s) _
  · intro s
    exact (measurable_const.indicator (hE s)).aemeasurable
theorem lintegral_weightedBandIncidence_le {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m a : ι → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, ν (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    ∫⁻ t, weightedBandIncidence E m t ∂ν ≤ ENNReal.ofReal (∑' s, m s * a s) := by
  rw [lintegral_weightedBandIncidence ν E m hE]
  have hs := LengthArea.summable_mul_of_squares hm2 ha2
  have hnonneg (s) : 0 ≤ m s * a s := mul_nonneg (hm s) (ha s)
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
  apply ENNReal.tsum_le_tsum
  intro s
  rw [ENNReal.ofReal_mul (hm s)]
  exact mul_le_mul_right (hband s) _
theorem tsum_mul_le_sqrt_square_sums {ι : Type*} (m a : ι → ℝ)
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    (∑' s, m s * a s) ≤ Real.sqrt (∑' s, m s ^ 2) * Real.sqrt (∑' s, a s ^ 2) := by
  apply hasSum_le_of_sum_le (LengthArea.summable_mul_of_squares hm2 ha2).hasSum
  intro F
  apply (Real.sum_mul_le_sqrt_mul_sqrt F m a).trans
  exact mul_le_mul
    (Real.sqrt_le_sqrt (hm2.sum_le_tsum F (fun s _ => sq_nonneg (m s))))
    (Real.sqrt_le_sqrt (ha2.sum_le_tsum F (fun s _ => sq_nonneg (a s))))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
theorem lintegral_weightedBandIncidence_lt_top
    {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m a : ι → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, ν (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    ∫⁻ t, weightedBandIncidence E m t ∂ν < ∞ :=
  (lintegral_weightedBandIncidence_le ν E m a hE hm ha hband hm2 ha2).trans_lt
    ENNReal.ofReal_lt_top
theorem ae_summable_weighted_band_series
    {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m a : ι → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, ν (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    ∀ᵐ t ∂ν, Summable (fun s => (E s).indicator (fun _ => m s) t) := by
  have hfinite := lintegral_weightedBandIncidence_lt_top ν E m a hE hm ha hband hm2 ha2
  filter_upwards [ae_lt_top (measurable_weightedBandIncidence E m hE) hfinite.ne] with t ht
  change (∑' s, (E s).indicator (fun _ => ENNReal.ofReal (m s)) t) < ∞ at ht
  apply (ENNReal.summable_toReal ht.ne).congr
  intro s
  by_cases hts : t ∈ E s
  · simp only [indicator_of_mem hts, ENNReal.toReal_ofReal (hm s)]
  · simp only [indicator_of_notMem hts, ENNReal.toReal_zero]
theorem lintegral_weightedBandIncidence_le_cauchySchwarz
    {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m a : ι → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, ν (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    ∫⁻ t, weightedBandIncidence E m t ∂ν ≤
      ENNReal.ofReal (Real.sqrt (∑' s, m s ^ 2) * Real.sqrt (∑' s, a s ^ 2)) :=
  (lintegral_weightedBandIncidence_le ν E m a hE hm ha hband hm2 ha2).trans
    (ENNReal.ofReal_le_ofReal (tsum_mul_le_sqrt_square_sums m a hm2 ha2))
theorem integral_weightedBandIncidence_toReal_le
    {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m a : ι → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, ν (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    Integrable (fun t => (weightedBandIncidence E m t).toReal) ν ∧
      (∫ t, (weightedBandIncidence E m t).toReal ∂ν) ≤ ∑' s, m s * a s := by
  have hmeas := measurable_weightedBandIncidence E m hE
  have hfinite := lintegral_weightedBandIncidence_lt_top ν E m a hE hm ha hband hm2 ha2
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfinite.ne, ?_⟩
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite.ne)]
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_weightedBandIncidence_le ν E m a hE hm ha hband hm2 ha2)
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun s => mul_nonneg (hm s) (ha s)))]
    using hb
theorem integral_weighted_band_series_le
    {T ι : Type*} [MeasurableSpace T] [Countable ι]
    (ν : Measure T) (E : ι → Set T) (m a : ι → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, ν (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    Integrable (fun t => ∑' s, (E s).indicator (fun _ => m s) t) ν ∧
      (∫ t, ∑' s, (E s).indicator (fun _ => m s) t ∂ν) ≤ ∑' s, m s * a s := by
  simpa only [weightedBandIncidence_toReal_eq E m hm] using
    integral_weightedBandIncidence_toReal_le ν E m a hE hm ha hband hm2 ha2
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BandGraph ===
section
open Set
namespace CircleDomainRigidity
public def clusterGraph {X : Type*} [TopologicalSpace X] (G : Set X) (f : X → ℝ) : Set (X × ℝ) :=
  closure ((fun x => (x, f x)) '' G)
public def intervalFiberHull {X : Type*} (K : Set (X × ℝ)) : Set (X × ℝ) :=
  (fun p : (X × ℝ) × (X × ℝ) × ℝ =>
    (p.1.1, (1 - p.2.2) * p.1.2 + p.2.2 * p.2.1.2)) ''
      ((K ×ˢ (K ×ˢ Icc 0 1)) ∩ {p | p.1.1 = p.2.1.1})
theorem isCompact_clusterGraph {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ x ∈ G, |f x| ≤ M) :
    IsCompact (clusterGraph G f) := by
  apply (isCompact_univ.prod (isCompact_Icc : IsCompact (Icc (-M) M))).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ (isClosed_univ.prod isClosed_Icc)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mem_univ x, abs_le.mp (hM x hx)⟩
theorem isCompact_intervalFiberHull {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set (X × ℝ)} (hK : IsCompact K) : IsCompact (intervalFiberHull K) := by
  apply ((hK.prod (hK.prod isCompact_Icc)).inter_right
    (isClosed_eq (continuous_fst.fst) (continuous_snd.fst.fst))).image
  exact continuous_fst.fst.prodMk
    (((continuous_const.sub continuous_snd.snd).mul continuous_fst.snd).add
      (continuous_snd.snd.mul continuous_snd.fst.snd))
theorem mem_intervalFiberHull_iff {X : Type*} {K : Set (X × ℝ)} {x : X} {t : ℝ} :
    (x, t) ∈ intervalFiberHull K ↔
      ∃ a b s : ℝ, (x, a) ∈ K ∧ (x, b) ∈ K ∧ s ∈ Icc 0 1 ∧
        t = (1 - s) * a + s * b := by
  constructor
  · rintro ⟨⟨⟨y, a⟩, ⟨z, b⟩, s⟩, ⟨⟨ha, hb, hs⟩, heq⟩, hout⟩
    obtain ⟨rfl, ht⟩ := Prod.mk.inj hout
    change y = z at heq
    subst z
    exact ⟨a, b, s, ha, hb, hs, ht.symm⟩
  · rintro ⟨a, b, s, ha, hb, hs, rfl⟩
    exact ⟨((x, a), (x, b), s), ⟨⟨ha, hb, hs⟩, rfl⟩, rfl⟩
theorem subset_intervalFiberHull {X : Type*} (K : Set (X × ℝ)) :
    K ⊆ intervalFiberHull K := by
  rintro ⟨x, t⟩ ht
  apply mem_intervalFiberHull_iff.mpr
  exact ⟨t, t, 0, ht, ht, by norm_num, by ring⟩
theorem isCompact_real_fiber {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set (X × ℝ)} (hK : IsCompact K) (x : X) :
    IsCompact {t : ℝ | (x, t) ∈ K} := by
  have hc : IsCompact (Prod.snd '' (K ∩ {p | p.1 = x})) :=
    (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  convert hc using 1
  ext t
  constructor
  · intro ht
    exact ⟨(x, t), ⟨ht, rfl⟩, rfl⟩
  · rintro ⟨⟨y, a⟩, ⟨ha, heq⟩, rfl⟩
    change y = x at heq
    change (x, a) ∈ K
    simpa only [heq] using ha
theorem intervalFiberHull_fiber_eq_Icc
    {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set (X × ℝ)}
    (hK : IsCompact K) (x : X) (hne : {t : ℝ | (x, t) ∈ K}.Nonempty) :
    {t : ℝ | (x, t) ∈ intervalFiberHull K} =
      Icc (sInf {t : ℝ | (x, t) ∈ K}) (sSup {t : ℝ | (x, t) ∈ K}) := by
  let F : Set ℝ := {t | (x, t) ∈ K}
  have hlo := (isCompact_real_fiber hK x).isLeast_sInf hne
  have hhi := (isCompact_real_fiber hK x).isGreatest_sSup hne
  ext t
  constructor
  · intro ht
    obtain ⟨a, b, s, ha, hb, hs, rfl⟩ := mem_intervalFiberHull_iff.mp ht
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hlo.2 ha)),
        mul_nonneg hs.1 (sub_nonneg.mpr (hlo.2 hb))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hhi.2 ha)),
        mul_nonneg hs.1 (sub_nonneg.mpr (hhi.2 hb))]
  · intro ht
    apply mem_intervalFiberHull_iff.mpr
    by_cases heq : sInf F = sSup F
    · have htEq : t = sInf F := le_antisymm (ht.2.trans_eq heq.symm) ht.1
      refine ⟨sInf F, sSup F, 0, hlo.1, hhi.1, by norm_num, ?_⟩
      rw [htEq]
      ring
    · have hlt : sInf F < sSup F := lt_of_le_of_ne (hlo.2 hhi.1) heq
      have hd : 0 < sSup F - sInf F := sub_pos.mpr hlt
      refine ⟨sInf F, sSup F, (t - sInf F) / (sSup F - sInf F), hlo.1, hhi.1,
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (by linarith [ht.2])⟩, ?_⟩
      field_simp
      ring
theorem clusterGraph_fiber_nonempty_of_mem_closure
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ x ∈ G, |f x| ≤ M)
    {x : X} (hx : x ∈ closure G) : {t : ℝ | (x, t) ∈ clusterGraph G f}.Nonempty := by
  have hsub : closure G ⊆ Prod.fst '' clusterGraph G f := by
    apply closure_minimal _ ((isCompact_clusterGraph hM).image continuous_fst).isClosed
    intro y hy
    exact ⟨(y, f y), subset_closure ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨⟨y, t⟩, ht, heq⟩ := hsub hx
  change y = x at heq
  exact ⟨t, heq ▸ ht⟩
theorem clusterGraph_fiber_eq_of_continuousAt
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) {t : ℝ} (ht : (x, t) ∈ clusterGraph G f) : t = f x := by
  have hc : ContinuousAt (fun p : X × ℝ => p.2 - f p.1) (x, t) :=
    continuousAt_snd.sub (hf.comp continuousAt_fst)
  have hz : t - f x ∈ closure ({0} : Set ℝ) := hc.continuousWithinAt.mem_closure ht (by
    rintro _ ⟨y, hy, rfl⟩
    simp)
  simpa only [closure_singleton, mem_singleton_iff, sub_eq_zero] using hz
theorem intervalFiberHull_clusterGraph_on_open
    {X : Type*} [TopologicalSpace X] {G : Set X} (hG : IsOpen G) {f : X → ℝ}
    (hf : ContinuousOn f G) {x : X} (hx : x ∈ G) {t : ℝ} :
    (x, t) ∈ intervalFiberHull (clusterGraph G f) ↔ t = f x := by
  constructor
  · intro ht
    obtain ⟨a, b, s, ha, hb, _, ht⟩ := mem_intervalFiberHull_iff.mp ht
    have hfx := hf.continuousAt (hG.mem_nhds hx)
    rw [clusterGraph_fiber_eq_of_continuousAt hfx ha,
      clusterGraph_fiber_eq_of_continuousAt hfx hb] at ht
    nlinarith [ht]
  · rintro rfl
    exact subset_intervalFiberHull _ (subset_closure ⟨x, hx, rfl⟩)
public def circleBandGraph {X : Type*} [TopologicalSpace X] (G : Set X) (f : X → ℝ) :
    Set (X × AddCircle (1 : ℝ)) :=
  (fun p : X × ℝ => (p.1, (p.2 : AddCircle (1 : ℝ)))) ''
    intervalFiberHull (clusterGraph G f)
theorem isCompact_circleBandGraph {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ x ∈ G, |f x| ≤ M) :
    IsCompact (circleBandGraph G f) := by
  exact (isCompact_intervalFiberHull (isCompact_clusterGraph hM)).image
    (continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
theorem circleBandGraph_on_open {X : Type*} [TopologicalSpace X]
    {G : Set X} (hG : IsOpen G) {f : X → ℝ} (hf : ContinuousOn f G)
    {x : X} (hx : x ∈ G) {t : AddCircle (1 : ℝ)} :
    (x, t) ∈ circleBandGraph G f ↔ (f x : AddCircle (1 : ℝ)) = t := by
  constructor
  · rintro ⟨⟨y, a⟩, ha, hout⟩
    obtain ⟨rfl, ht⟩ := Prod.mk.inj hout
    rwa [(intervalFiberHull_clusterGraph_on_open hG hf hx).mp ha] at ht
  · intro ht
    exact ⟨(x, f x), (intervalFiberHull_clusterGraph_on_open hG hf hx).mpr rfl,
      Prod.ext rfl ht⟩
theorem isCompact_circleBandLevel {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ x ∈ G, |f x| ≤ M)
    (t : AddCircle (1 : ℝ)) : IsCompact {x | (x, t) ∈ circleBandGraph G f} :=
  ((isCompact_circleBandGraph hM).isClosed.preimage (continuous_id.prodMk continuous_const)).isCompact
theorem isCompact_circleBandIncidence {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ x ∈ G, |f x| ≤ M)
    (x : X) : IsCompact {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} :=
  ((isCompact_circleBandGraph hM).isClosed.preimage (continuous_const.prodMk continuous_id)).isCompact
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.BandLimits ===
section
open Set Filter
open scoped Topology
namespace CircleDomainRigidity
theorem mem_clusterGraph_iff_mapClusterPt
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {G : Set X} {f : X → ℝ} {x : X} {t : ℝ} :
    (x, t) ∈ clusterGraph G f ↔ MapClusterPt t (𝓝[G] x) f := by
  constructor
  · intro ht
    obtain ⟨z, hz, hzt⟩ := mem_closure_iff_seq_limit.mp ht
    let v : ℕ → X := fun n => (z n).1
    have hvG : ∀ n, v n ∈ G := by
      intro n
      obtain ⟨y, hy, heq⟩ := hz n
      simpa only [v, ← heq] using hy
    have hv : Tendsto v atTop (𝓝[G] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.tendsto (x, t) |>.comp hzt,
        Eventually.of_forall hvG⟩
    have hfz : Tendsto (f ∘ v) atTop (𝓝 t) := by
      convert continuous_snd.tendsto (x, t) |>.comp hzt using 1
      funext n
      obtain ⟨y, hy, heq⟩ := hz n
      simp only [Function.comp_apply, v, ← heq]
    exact hfz.mapClusterPt.of_comp hv
  · intro ht
    obtain ⟨v, hfv, hv⟩ := ht.exists_seq_tendsto
    have hpair : Tendsto (fun n => (v n, f (v n))) atTop (𝓝 (x, t)) :=
      (tendsto_nhdsWithin_iff.mp hv).1.prodMk_nhds hfv
    apply mem_closure_of_tendsto hpair
    filter_upwards [(tendsto_nhdsWithin_iff.mp hv).2] with n hn
    exact ⟨v n, hn, rfl⟩
theorem intervalFiberHull_clusterGraph_eq_boundary_band
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ x ∈ G, |f x| ≤ M)
    {x : X} (hx : x ∈ closure G) :
    {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph G f)} =
      Icc (liminf f (𝓝[G] x)) (limsup f (𝓝[G] x)) := by
  let : NeBot (𝓝[G] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hbounds : ∀ᶠ y in 𝓝[G] x, -M ≤ f y ∧ f y ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact abs_le.mp (hM y hy)
  have hlower : IsBoundedUnder (· ≥ ·) (𝓝[G] x) f :=
    isBoundedUnder_of_eventually_ge (hbounds.mono (fun _ hy => hy.1))
  have hupper : IsBoundedUnder (· ≤ ·) (𝓝[G] x) f :=
    isBoundedUnder_of_eventually_le (hbounds.mono (fun _ hy => hy.2))
  have hleast := isLeast_mapClusterPt_liminf hupper.isCoboundedUnder_ge hlower
  have hgreatest := isGreatest_mapClusterPt_limsup hlower.isCoboundedUnder_le hupper
  have heq : {t : ℝ | (x, t) ∈ clusterGraph G f} =
      {t | MapClusterPt t (𝓝[G] x) f} :=
    Set.ext (fun _ => mem_clusterGraph_iff_mapClusterPt)
  have hcompact := isCompact_real_fiber (isCompact_clusterGraph hM) x
  have hnonempty := clusterGraph_fiber_nonempty_of_mem_closure hM hx
  have hlo := hcompact.isLeast_sInf hnonempty
  have hhi := hcompact.isGreatest_sSup hnonempty
  rw [heq] at hlo hhi
  rw [intervalFiberHull_fiber_eq_Icc (isCompact_clusterGraph hM) x hnonempty]
  simpa only [heq] using congrArg₂ Icc (hlo.unique hleast) (hhi.unique hgreatest)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.BandMeasure ===
section
open Set MeasureTheory Metric
open scoped Topology
namespace CircleDomainRigidity
theorem addCircle_image_Icc_subset_closedBall (a b : ℝ) :
    ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc a b ⊆
      closedBall (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ)) ((b - a) / 2) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem volume_addCircle_image_Icc_le (a b : ℝ) :
    volume (((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc a b) ≤
      ENNReal.ofReal (min 1 (b - a)) := by
  calc
    _ ≤ volume (closedBall (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ)) ((b - a) / 2)) :=
      measure_mono (addCircle_image_Icc_subset_closedBall a b)
    _ = _ := by rw [AddCircle.volume_closedBall]; congr 2; ring
theorem circleBandGraph_fiber_eq_image_realFiber
    {X : Type*} [TopologicalSpace X] (G : Set X) (f : X → ℝ) (x : X) :
    {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ''
        {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph G f)} := by
  ext t
  constructor
  · rintro ⟨⟨y, r⟩, hr, he⟩
    have hy : y = x := congrArg Prod.fst he
    subst y
    exact ⟨r, hr, congrArg Prod.snd he⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(x, r), hr, rfl⟩
theorem measurableSet_circleBandIncidence
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ y ∈ G, |f y| ≤ M) (x : X) :
    MeasurableSet {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} :=
  (isCompact_circleBandIncidence hM x).isClosed.measurableSet
theorem volume_circleBandGraph_incidence_le_budget
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ y ∈ G, |f y| ≤ M)
    {x : X} (hx : x ∈ closure G) {a : ℝ}
    (hbudget : Filter.limsup f (𝓝[G] x) - Filter.liminf f (𝓝[G] x) ≤ a) :
    volume {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} ≤
      ENNReal.ofReal a := by
  rw [circleBandGraph_fiber_eq_image_realFiber,
    intervalFiberHull_clusterGraph_eq_boundary_band hM hx]
  exact (volume_addCircle_image_Icc_le _ _).trans
    (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans hbudget))
theorem volume_circleBandGraph_fiber_le
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ y ∈ G, |f y| ≤ M)
    {x : X} (hx : x ∈ closure G) {a : ℝ}
    (hbudget : sSup {t : ℝ | (x, t) ∈ clusterGraph G f} -
      sInf {t : ℝ | (x, t) ∈ clusterGraph G f} ≤ a) :
    volume {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} ≤
      ENNReal.ofReal a := by
  have heq : {t : AddCircle (1 : ℝ) | (x, t) ∈ circleBandGraph G f} =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ''
        Icc (sInf {t : ℝ | (x, t) ∈ clusterGraph G f})
          (sSup {t : ℝ | (x, t) ∈ clusterGraph G f}) := by
    rw [← intervalFiberHull_fiber_eq_Icc (isCompact_clusterGraph hM) x
      (clusterGraph_fiber_nonempty_of_mem_closure hM hx)]
    ext t
    constructor
    · rintro ⟨⟨y, r⟩, hr, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(x, r), hr, rfl⟩
  rw [heq]
  exact (volume_addCircle_image_Icc_le _ _).trans
    (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans hbudget))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.GridIncidence ===
section
open Set MeasureTheory Metric
namespace CircleDomainRigidity.FiniteTransfer
public def latticeBandIncidence (h a b : ℝ) : Set ℝ :=
  {θ | ∃ k : ℤ, θ + (k : ℝ) * h ∈ Icc a b}
theorem addCircle_eq_iff_exists_int (h a b : ℝ) :
    (a : AddCircle h) = (b : AddCircle h) ↔ ∃ k : ℤ, a = b + (k : ℝ) * h := by
  rw [← AddCommGroup.modEq_iff_eq_mod_zmultiples, AddCommGroup.modEq_comm,
    AddCommGroup.modEq_iff_eq_add_zsmul]
  simp only [zsmul_eq_mul]
theorem latticeBandIncidence_eq_preimage (h a b : ℝ) :
    latticeBandIncidence h a b =
      ((↑) : ℝ → AddCircle h) ⁻¹' (((↑) : ℝ → AddCircle h) '' Icc a b) := by
  ext θ
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨θ + (k : ℝ) * h, hk, ?_⟩
    exact (addCircle_eq_iff_exists_int h _ _).mpr ⟨k, rfl⟩
  · rintro ⟨x, hx, heq⟩
    obtain ⟨k, hk⟩ := (addCircle_eq_iff_exists_int h x θ).mp heq
    exact ⟨k, hk ▸ hx⟩
theorem measurableSet_latticeBandIncidence {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    MeasurableSet (latticeBandIncidence h a b) := by
  let : Fact (0 < h) := ⟨hh⟩
  rw [latticeBandIncidence_eq_preimage]
  exact ((isCompact_Icc.image (AddCircle.continuous_mk' h)).isClosed.measurableSet).preimage
    (AddCircle.continuous_mk' h).measurable
theorem volume_addCircle_interval_le {h : ℝ} [Fact (0 < h)] (a b : ℝ) :
    volume (((↑) : ℝ → AddCircle h) '' Icc a b) ≤
      ENNReal.ofReal (min h (b - a)) := by
  have hsub : ((↑) : ℝ → AddCircle h) '' Icc a b ⊆
      closedBall (((a + b) / 2 : ℝ) : AddCircle h) ((b - a) / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    apply QuotientAddGroup.norm_mk_le_norm.trans
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  calc
    _ ≤ volume (closedBall (((a + b) / 2 : ℝ) : AddCircle h) ((b - a) / 2)) :=
      measure_mono hsub
    _ = _ := by rw [AddCircle.volume_closedBall]; congr 2; ring
theorem shiftLaw_latticeBandIncidence_eq {h : ℝ} [Fact (0 < h)] (a b : ℝ) :
    shiftLaw h (latticeBandIncidence h a b) =
      volume (((↑) : ℝ → AddCircle h) '' Icc a b) / ENNReal.ofReal h := by
  have hmeas : MeasurableSet (((↑) : ℝ → AddCircle h) '' Icc a b) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' h)).isClosed.measurableSet
  have hpush := (AddCircle.measurePreserving_mk (T := h) 0).measure_preimage
    hmeas.nullMeasurableSet
  change (volume.restrict (Ioc 0 (0 + h)))
    (((↑) : ℝ → AddCircle h) ⁻¹' (((↑) : ℝ → AddCircle h) '' Icc a b)) = _ at hpush
  rw [shiftLaw_eq, Measure.smul_apply, smul_eq_mul,
    ← restrict_Ioc_eq_restrict_Icc, latticeBandIncidence_eq_preimage]
  rw [zero_add] at hpush
  rw [hpush, div_eq_mul_inv, mul_comm]
theorem shiftLaw_latticeBandIncidence_le {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    shiftLaw h (latticeBandIncidence h a b) ≤
      ENNReal.ofReal (min 1 ((b - a) / h)) := by
  let : Fact (0 < h) := ⟨hh⟩
  rw [shiftLaw_latticeBandIncidence_eq]
  calc
    _ ≤ ENNReal.ofReal (min h (b - a)) / ENNReal.ofReal h :=
      ENNReal.div_le_div_right (volume_addCircle_interval_le a b) _
    _ = ENNReal.ofReal (min h (b - a) / h) := (ENNReal.ofReal_div_of_pos hh).symm
    _ = _ := by rw [← min_div_div_right hh.le, div_self hh.ne']
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridSummability ===
section
open Filter
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
theorem min_mul_min_norm_le {ι : Type*} {a b : ι → ℝ} {h : ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (hh : 0 ≤ h) (s : ι) :
    ‖min h (a s) * min h (b s)‖ ≤ a s * b s := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (le_min hh (ha s)) (le_min hh (hb s)))]
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (le_min hh (hb s)) (ha s)
theorem summable_min_mul_min {ι : Type*} {a b : ι → ℝ} {h : ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (ha2 : Summable (fun s => a s ^ 2)) (hb2 : Summable (fun s => b s ^ 2))
    (hh : 0 ≤ h) : Summable (fun s => min h (a s) * min h (b s)) :=
  (LengthArea.summable_mul_of_squares ha2 hb2).of_norm_bounded
    (min_mul_min_norm_le ha hb hh)
theorem tendsto_tsum_min_mul_min_zero {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (ha2 : Summable (fun s => a s ^ 2)) (hb2 : Summable (fun s => b s ^ 2)) :
    Tendsto (fun h : ℝ => ∑' s, min h (a s) * min h (b s))
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpoint : ∀ s, Tendsto (fun h : ℝ => min h (a s) * min h (b s))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    intro s
    have hmina : Tendsto (fun h : ℝ => min h (a s)) (𝓝[>] 0) (𝓝 (min 0 (a s))) :=
      hid.min tendsto_const_nhds
    have hminb : Tendsto (fun h : ℝ => min h (b s)) (𝓝[>] 0) (𝓝 (min 0 (b s))) :=
      hid.min tendsto_const_nhds
    simpa only [min_eq_left (ha s), min_eq_left (hb s), zero_mul] using
      hmina.mul hminb
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s,
      ‖min h (a s) * min h (b s)‖ ≤ a s * b s := by
    filter_upwards [hpos] with h hh
    exact min_mul_min_norm_le ha hb hh.le
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (LengthArea.summable_mul_of_squares ha2 hb2) hpoint hbound
theorem terminal_mean_bound_tendsto_zero {κ τ ι : Type*}
    (F : Finset κ) (P : Finset τ) (a b : τ → ι → ℝ)
    (ha : ∀ p ∈ P, ∀ s, 0 ≤ a p s) (hb : ∀ p ∈ P, ∀ s, 0 ≤ b p s)
    (ha2 : ∀ p ∈ P, Summable (fun s => a p s ^ 2))
    (hb2 : ∀ p ∈ P, Summable (fun s => b p s ^ 2)) :
    Tendsto (fun h : ℝ => h ^ 2 * (F.card : ℝ) +
      ∑ p ∈ P, ∑' s, min h (a p s) * min h (b p s)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfinite := tendsto_finsetSum P (fun p hp =>
    tendsto_tsum_min_mul_min_zero (ha p hp) (hb p hp) (ha2 p hp) (hb2 p hp))
  have hcard := (hid.pow 2).mul (tendsto_const_nhds (x := (F.card : ℝ)))
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, Finset.sum_const_zero,
    zero_add] using hcard.add hfinite
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridCollisions ===
section
open Set MeasureTheory Function
open scoped ENNReal
namespace CircleDomainRigidity.FiniteTransfer
public def pairedLatticeIncidence {n : ℕ} (h a b c d : ℝ) (i j : Fin n) :
    Set (Fin n → ℝ) :=
  {θ | θ i ∈ latticeBandIncidence h a b ∧ θ j ∈ latticeBandIncidence h c d}
theorem measurableSet_pairedLatticeIncidence {n : ℕ} {h : ℝ} (hh : 0 < h)
    (a b c d : ℝ) (i j : Fin n) :
    MeasurableSet (pairedLatticeIncidence h a b c d i j) :=
  ((measurableSet_latticeBandIncidence hh a b).preimage (measurable_pi_apply i)).inter
    ((measurableSet_latticeBandIncidence hh c d).preimage (measurable_pi_apply j))
theorem measure_pairedLatticeIncidence_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    (a b c d : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n => shiftLaw h)) (pairedLatticeIncidence h a b c d i j) ≤
      ENNReal.ofReal (min 1 ((b - a) / h)) * ENNReal.ofReal (min 1 ((d - c) / h)) := by
  let := shiftLaw_isProbabilityMeasure hh
  have hprod := (measurePreserving_grid_pair (shiftLaw h) hij).measure_preimage
    (((measurableSet_latticeBandIncidence hh a b).prod
      (measurableSet_latticeBandIncidence hh c d)).nullMeasurableSet)
  change (Measure.pi (fun _ : Fin n => shiftLaw h))
    (pairedLatticeIncidence h a b c d i j) = _ at hprod
  rw [hprod, Measure.prod_prod]
  exact mul_le_mul' (shiftLaw_latticeBandIncidence_le hh a b)
    (shiftLaw_latticeBandIncidence_le hh c d)
public noncomputable def gridCollisionCount {n : ℕ} {P S : Type*}
    (h : ℝ) (pairs : P → Fin n × Fin n) (a b : Fin n → S → ℝ)
    (θ : Fin n → ℝ) : ℝ≥0∞ :=
  weightedBandIncidence
    (fun ps : P × S => pairedLatticeIncidence h (a (pairs ps.1).1 ps.2)
      (b (pairs ps.1).1 ps.2) (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
      (pairs ps.1).1 (pairs ps.1).2) (fun _ => 1) θ
theorem lintegral_gridCollisionCount_le {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] {h : ℝ} (hh : 0 < h)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ) :
    (∫⁻ θ, gridCollisionCount h pairs a b θ
      ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
      ∑ p, ∑' s, ENNReal.ofReal (min 1 ((b (pairs p).1 s - a (pairs p).1 s) / h)) *
        ENNReal.ofReal (min 1 ((b (pairs p).2 s - a (pairs p).2 s) / h)) := by
  unfold gridCollisionCount
  rw [lintegral_weightedBandIncidence]
  · simp only [ENNReal.ofReal_one, one_mul]
    rw [ENNReal.tsum_prod', tsum_fintype]
    exact Finset.sum_le_sum (fun p _ => ENNReal.tsum_le_tsum fun s =>
      measure_pairedLatticeIncidence_le hh _ _ _ _ (hpairs p))
  · intro ps
    exact measurableSet_pairedLatticeIncidence hh _ _ _ _ _ _
theorem summable_grid_pair_probabilities {S : Type*} {h : ℝ} (hh : 0 < h)
    (a b : S → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (ha2 : Summable (fun s => a s ^ 2)) (hb2 : Summable (fun s => b s ^ 2)) :
    Summable (fun s => min 1 (a s / h) * min 1 (b s / h)) := by
  have hs := (LengthArea.summable_mul_of_squares ha2 hb2).div_const (h * h)
  apply hs.of_norm_bounded
  intro s
  have hma : 0 ≤ min 1 (a s / h) := le_min zero_le_one (div_nonneg (ha s) hh.le)
  have hmb : 0 ≤ min 1 (b s / h) := le_min zero_le_one (div_nonneg (hb s) hh.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hma hmb)]
  calc
    _ ≤ (a s / h) * (b s / h) :=
      mul_le_mul (min_le_right _ _) (min_le_right _ _) hmb (div_nonneg (ha s) hh.le)
    _ = (a s * b s) / (h * h) := by ring
theorem tsum_grid_pair_probabilities_lt_top {S : Type*} {h : ℝ} (hh : 0 < h)
    (a b : S → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (ha2 : Summable (fun s => a s ^ 2)) (hb2 : Summable (fun s => b s ^ 2)) :
    (∑' s, ENNReal.ofReal (min 1 (a s / h)) * ENNReal.ofReal (min 1 (b s / h))) < ∞ := by
  have hnonneg (s) : 0 ≤ min 1 (a s / h) * min 1 (b s / h) :=
    mul_nonneg (le_min zero_le_one (div_nonneg (ha s) hh.le))
      (le_min zero_le_one (div_nonneg (hb s) hh.le))
  have heq : (∑' s, ENNReal.ofReal (min 1 (a s / h)) *
      ENNReal.ofReal (min 1 (b s / h))) =
      ENNReal.ofReal (∑' s, min 1 (a s / h) * min 1 (b s / h)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg
      (summable_grid_pair_probabilities hh a b ha hb ha2 hb2)]
    apply tsum_congr
    intro s
    exact (ENNReal.ofReal_mul (le_min zero_le_one (div_nonneg (ha s) hh.le))).symm
  rw [heq]
  exact ENNReal.ofReal_lt_top
theorem lintegral_gridCollisionCount_lt_top {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] {h : ℝ} (hh : 0 < h)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2)) :
    (∫⁻ θ, gridCollisionCount h pairs a b θ
      ∂Measure.pi (fun _ : Fin n => shiftLaw h)) < ∞ := by
  apply (lintegral_gridCollisionCount_le hh pairs hpairs a b).trans_lt
  apply ENNReal.sum_lt_top.mpr
  intro p _
  exact tsum_grid_pair_probabilities_lt_top hh
    (fun s => b (pairs p).1 s - a (pairs p).1 s)
    (fun s => b (pairs p).2 s - a (pairs p).2 s)
    (hwidth (pairs p).1) (hwidth (pairs p).2)
    (hwidth2 (pairs p).1) (hwidth2 (pairs p).2)
theorem ae_finite_grid_collision_flags {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] {h : ℝ} (hh : 0 < h)
    (pairs : P → Fin n × Fin n) (a b : Fin n → S → ℝ)
    (hfinite : (∫⁻ θ, gridCollisionCount h pairs a b θ
      ∂Measure.pi (fun _ : Fin n => shiftLaw h)) < ∞) :
    ∀ᵐ θ ∂Measure.pi (fun _ : Fin n => shiftLaw h),
      {s | ∃ p, θ ∈ pairedLatticeIncidence h (a (pairs p).1 s) (b (pairs p).1 s)
        (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}.Finite := by
  have hmeas : Measurable (gridCollisionCount h pairs a b) :=
    measurable_weightedBandIncidence _ _ (fun ps =>
      measurableSet_pairedLatticeIncidence hh _ _ _ _ _ _)
  filter_upwards [ae_lt_top hmeas hfinite.ne] with θ hθ
  have hactive : {ps : P × S | θ ∈ pairedLatticeIncidence h
      (a (pairs ps.1).1 ps.2) (b (pairs ps.1).1 ps.2)
      (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
      (pairs ps.1).1 (pairs ps.1).2}.Finite := by
    have hf := ENNReal.finite_const_le_of_tsum_ne_top hθ.ne (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    apply hf.subset
    intro ps hps
    change θ ∈ pairedLatticeIncidence h
      (a (pairs ps.1).1 ps.2) (b (pairs ps.1).1 ps.2)
      (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
      (pairs ps.1).1 (pairs ps.1).2 at hps
    change 1 ≤ (pairedLatticeIncidence h
      (a (pairs ps.1).1 ps.2) (b (pairs ps.1).1 ps.2)
      (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2)
      (pairs ps.1).1 (pairs ps.1).2).indicator (fun _ => ENNReal.ofReal 1) θ
    simp only [indicator_of_mem hps, ENNReal.ofReal_one, le_refl]
  convert hactive.image Prod.snd using 1
  ext s
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(p, s), hp, rfl⟩
  · rintro ⟨⟨p, s'⟩, hp, rfl⟩
    exact ⟨p, hp⟩
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridCollisionEstimate ===
section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace CircleDomainRigidity.FiniteTransfer
theorem scaled_pair_probability_eq {h a b : ℝ} (hh : 0 < h) :
    h ^ 2 * (min 1 (a / h) * min 1 (b / h)) = min h a * min h b := by
  have ha : min 1 (a / h) = min h a / h := by
    rw [← min_div_div_right hh.le, div_self hh.ne']
  have hb : min 1 (b / h) = min h b / h := by
    rw [← min_div_div_right hh.le, div_self hh.ne']
  rw [ha, hb]
  field_simp
theorem scaled_lintegral_gridCollisionCount_le {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] {h : ℝ} (hh : 0 < h)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2)) :
    ENNReal.ofReal (h ^ 2) *
      (∫⁻ θ, gridCollisionCount h pairs a b θ
        ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
      ENNReal.ofReal (∑ p, ∑' s,
        min h (b (pairs p).1 s - a (pairs p).1 s) *
          min h (b (pairs p).2 s - a (pairs p).2 s)) := by
  have hterm (p : P) (s : S) :
      ENNReal.ofReal (h ^ 2) *
        (ENNReal.ofReal (min 1 ((b (pairs p).1 s - a (pairs p).1 s) / h)) *
          ENNReal.ofReal (min 1 ((b (pairs p).2 s - a (pairs p).2 s) / h))) =
      ENNReal.ofReal (min h (b (pairs p).1 s - a (pairs p).1 s) *
        min h (b (pairs p).2 s - a (pairs p).2 s)) := by
    rw [← ENNReal.ofReal_mul (le_min zero_le_one
      (div_nonneg (hwidth (pairs p).1 s) hh.le)),
      ← ENNReal.ofReal_mul (sq_nonneg h), scaled_pair_probability_eq hh]
  calc
    _ ≤ ENNReal.ofReal (h ^ 2) *
        (∑ p, ∑' s, ENNReal.ofReal (min 1 ((b (pairs p).1 s - a (pairs p).1 s) / h)) *
          ENNReal.ofReal (min 1 ((b (pairs p).2 s - a (pairs p).2 s) / h))) :=
      mul_le_mul_right (lintegral_gridCollisionCount_le hh pairs hpairs a b) _
    _ = ∑ p, ∑' s, ENNReal.ofReal
        (min h (b (pairs p).1 s - a (pairs p).1 s) *
          min h (b (pairs p).2 s - a (pairs p).2 s)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr (hterm p)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro p _
        exact (ENNReal.ofReal_tsum_of_nonneg
          (fun s => mul_nonneg (le_min hh.le (hwidth (pairs p).1 s))
            (le_min hh.le (hwidth (pairs p).2 s)))
          (summable_min_mul_min (hwidth (pairs p).1) (hwidth (pairs p).2)
            (hwidth2 (pairs p).1) (hwidth2 (pairs p).2) hh.le)).symm
      · intro p _
        exact tsum_nonneg (fun s => mul_nonneg (le_min hh.le (hwidth (pairs p).1 s))
          (le_min hh.le (hwidth (pairs p).2 s)))
theorem scaled_integral_gridCollisionCount_le {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] {h : ℝ} (hh : 0 < h)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2)) :
    Integrable (fun θ => (gridCollisionCount h pairs a b θ).toReal)
      (Measure.pi (fun _ : Fin n => shiftLaw h)) ∧
    h ^ 2 * (∫ θ, (gridCollisionCount h pairs a b θ).toReal
      ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
      ∑ p, ∑' s, min h (b (pairs p).1 s - a (pairs p).1 s) *
        min h (b (pairs p).2 s - a (pairs p).2 s) := by
  have hmeas : Measurable (gridCollisionCount h pairs a b) :=
    measurable_weightedBandIncidence _ _ (fun ps =>
      measurableSet_pairedLatticeIncidence hh _ _ _ _ _ _)
  have hfinite := lintegral_gridCollisionCount_lt_top hh pairs hpairs a b hwidth hwidth2
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfinite.ne, ?_⟩
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite.ne)]
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (scaled_lintegral_gridCollisionCount_le hh pairs hpairs a b hwidth hwidth2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg h),
    ENNReal.toReal_ofReal] at hb
  · exact hb
  · exact Finset.sum_nonneg (fun p _ => tsum_nonneg (fun s =>
      mul_nonneg (le_min hh.le (hwidth (pairs p).1 s))
        (le_min hh.le (hwidth (pairs p).2 s))))
theorem scaled_gridCollisionCount_mean_tendsto_zero {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S]
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2)) :
    Tendsto (fun N => reciprocalGridStep N ^ 2 *
      (∫ θ, (gridCollisionCount (reciprocalGridStep N) pairs a b θ).toReal
        ∂reciprocalGridLaw n N)) atTop (𝓝 0) := by
  have hstep : Tendsto reciprocalGridStep atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨reciprocalGridStep_tendsto_zero,
      Eventually.of_forall reciprocalGridStep_pos⟩
  have hboundlim : Tendsto (fun N => ∑ p, ∑' s,
      min (reciprocalGridStep N) (b (pairs p).1 s - a (pairs p).1 s) *
        min (reciprocalGridStep N) (b (pairs p).2 s - a (pairs p).2 s))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Function.comp_apply] using
      tendsto_finsetSum Finset.univ (fun p _ =>
        (tendsto_tsum_min_mul_min_zero (hwidth (pairs p).1) (hwidth (pairs p).2)
          (hwidth2 (pairs p).1) (hwidth2 (pairs p).2)).comp hstep)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundlim
  · intro N
    exact mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => ENNReal.toReal_nonneg))
  · intro N
    exact (scaled_integral_gridCollisionCount_le (reciprocalGridStep_pos N)
      pairs hpairs a b hwidth hwidth2).2
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FatouSelection ===
section
open MeasureTheory Filter
open scoped ENNReal
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_compatible_frequently_small_cost
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : ℕ → X → ℝ≥0∞) (hF : ∀ n, AEMeasurable (F n) μ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) {c : ℝ≥0∞} (hc : c < 1)
    (hmean : ∀ n, (∫⁻ x, F n x ∂μ) ≤ c) :
    ∃ x, P x ∧ ∃ᶠ n in atTop, F n x < 1 := by
  have hlim : (∫⁻ x, liminf (fun n => F n x) atTop ∂μ) ≤ c := by
    apply (lintegral_liminf_le' hF).trans
    exact liminf_le_of_frequently_le' (Frequently.of_forall hmean)
  have hgood : ∃ x, P x ∧ liminf (fun n => F n x) atTop < 1 := by
    by_contra hno
    push Not at hno
    have hpoint : ∀ᵐ x ∂μ, (1 : ℝ≥0∞) ≤ liminf (fun n => F n x) atTop :=
      hP.mono (fun x hx => hno x hx)
    have hge := lintegral_mono_ae hpoint
    have hge' : (1 : ℝ≥0∞) ≤ ∫⁻ x, liminf (fun n => F n x) atTop ∂μ := by
      simpa using hge
    exact (not_lt_of_ge (hge'.trans hlim)) hc
  obtain ⟨x, hx, hsmall⟩ := hgood
  exact ⟨x, hx, frequently_lt_of_liminf_lt (by isBoundedDefault) hsmall⟩
theorem exists_compatible_frequently_small_pair
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (W : ℕ → X → ℝ≥0∞) (J : X → ℝ≥0∞)
    (hW : ∀ n, AEMeasurable (W n) μ) (hJ : AEMeasurable J μ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) {c : ℝ≥0∞} (hc : c < 1)
    (hmean : ∀ n, (∫⁻ x, W n x + J x ∂μ) ≤ c) :
    ∃ x, P x ∧ J x < 1 ∧ ∃ᶠ n in atTop, W n x < 1 := by
  obtain ⟨x, hx, hgood⟩ := exists_compatible_frequently_small_cost
    (fun n x => W n x + J x) (fun n => (hW n).add hJ) hP hc hmean
  obtain ⟨n, hn⟩ := hgood.exists
  refine ⟨x, hx, (le_add_left le_rfl).trans_lt hn, ?_⟩
  exact hgood.mono (fun n hn => (le_add_right le_rfl).trans_lt hn)
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridWidthSelection ===
section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_compatible_frequently_small_real_pair
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (W : ℕ → X → ℝ) (J : X → ℝ) {P : X → Prop} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hWi : ∀ k, Integrable (W k) μ) (hJi : Integrable J μ)
    (hW0 : ∀ k, ∀ᵐ x ∂μ, 0 ≤ W k x) (hJ0 : ∀ᵐ x ∂μ, 0 ≤ J x)
    (hP : ∀ᵐ x ∂μ, P x)
    (hWmean : ∀ k, (∫ x, W k x ∂μ) < A / 4)
    (hJmean : (∫ x, J x ∂μ) < B / 4) :
    ∃ x, P x ∧ J x < B ∧ ∃ᶠ k in atTop, W k x < A := by
  let U : ℕ → X → ℝ≥0∞ := fun k x => ENNReal.ofReal (W k x / A)
  let V : X → ℝ≥0∞ := fun x => ENNReal.ofReal (J x / B)
  have hU k : AEMeasurable (U k) μ :=
    ((hWi k).div_const A).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hV : AEMeasurable V μ :=
    (hJi.div_const B).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmean k : (∫⁻ x, U k x + V x ∂μ) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [lintegral_add_left' (hU k)]
    have hWu : (∫⁻ x, U k x ∂μ) = ENNReal.ofReal ((∫ x, W k x ∂μ) / A) := by
      dsimp [U]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hWi k).div_const A)
        ((hW0 k).mono (fun _ hx => div_nonneg hx hA.le)), integral_div]
    have hJv : (∫⁻ x, V x ∂μ) = ENNReal.ofReal ((∫ x, J x ∂μ) / B) := by
      dsimp [V]
      rw [← ofReal_integral_eq_lintegral_ofReal (hJi.div_const B)
        (hJ0.mono (fun _ hx => div_nonneg hx hB.le)), integral_div]
    rw [hWu, hJv, ← ENNReal.ofReal_add
      (div_nonneg (integral_nonneg_of_ae (hW0 k)) hA.le)
      (div_nonneg (integral_nonneg_of_ae hJ0) hB.le)]
    apply ENNReal.ofReal_le_ofReal
    have hWlt : (∫ x, W k x ∂μ) / A < 1 / 4 :=
      (div_lt_iff₀ hA).mpr (by linarith [hWmean k])
    have hJlt : (∫ x, J x ∂μ) / B < 1 / 4 :=
      (div_lt_iff₀ hB).mpr (by linarith [hJmean])
    linarith
  obtain ⟨x, hxP, hxJ, hxW⟩ := exists_compatible_frequently_small_pair U V hU hV hP
    (ENNReal.ofReal_lt_one.mpr (by norm_num : (1 / 2 : ℝ) < 1)) hmean
  refine ⟨x, hxP, ?_, ?_⟩
  · exact (div_lt_one hB).mp (ENNReal.ofReal_lt_one.mp hxJ)
  · exact hxW.mono (fun k hk => (div_lt_one hA).mp (ENNReal.ofReal_lt_one.mp hk))
theorem exists_reciprocal_grid_with_frequently_small_widths {n : ℕ}
    (W : ℕ → ℕ → (Fin n → ℝ) → ℝ) (J : ℕ → (Fin n → ℝ) → ℝ)
    (P : ℕ → (Fin n → ℝ) → Prop) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hWi : ∀ N k, Integrable (W N k) (reciprocalGridLaw n N))
    (hJi : ∀ N, Integrable (J N) (reciprocalGridLaw n N))
    (hW0 : ∀ N k, ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ W N k θ)
    (hJ0 : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ J N θ)
    (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    (hWmean : ∀ᶠ N in atTop, ∀ k,
      (∫ θ, W N k θ ∂reciprocalGridLaw n N) < η / 4)
    (hJmean : Tendsto
      (fun N => reciprocalGridStep N ^ 2 * (∫ θ, J N θ ∂reciprocalGridLaw n N))
      atTop (𝓝 0)) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < δ ∧ P N θ ∧
      reciprocalGridStep N * Real.sqrt (J N θ) < η ∧
      ∃ᶠ k in atTop, W N k θ < η := by
  have hsmall : ∀ᶠ N in atTop,
      reciprocalGridStep N < δ ∧
      (∀ k, (∫ θ, W N k θ ∂reciprocalGridLaw n N) < η / 4) ∧
      reciprocalGridStep N ^ 2 * (∫ θ, J N θ ∂reciprocalGridLaw n N) < η ^ 2 / 4 := by
    filter_upwards [reciprocalGridStep_tendsto_zero.eventually_lt_const hδ, hWmean,
      hJmean.eventually_lt_const (by positivity : 0 < η ^ 2 / 4)] with N hN hW hJ
    exact ⟨hN, hW, hJ⟩
  obtain ⟨N, hN, hW, hJ⟩ := hsmall.exists
  let := reciprocalGridLaw_isProbabilityMeasure n N
  let C : (Fin n → ℝ) → ℝ := fun θ => reciprocalGridStep N ^ 2 * J N θ
  have hCi : Integrable C (reciprocalGridLaw n N) := (hJi N).const_mul _
  have hC0 : ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ C θ :=
    (hJ0 N).mono (fun _ hx => mul_nonneg (sq_nonneg _) hx)
  have hCmean : (∫ θ, C θ ∂reciprocalGridLaw n N) < η ^ 2 / 4 := by
    simpa only [C, integral_const_mul] using hJ
  obtain ⟨θ, hθ, hθC, hθW⟩ := exists_compatible_frequently_small_real_pair
    (W N) C hη (sq_pos_of_pos hη) (hWi N) hCi (hW0 N) hC0
    ((hP N).and (hJ0 N)) hW hCmean
  refine ⟨N, θ, hN, hθ.1, ?_, hθW⟩
  have hsquare : (reciprocalGridStep N * Real.sqrt (J N θ)) ^ 2 < η ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hθ.2]
  exact (sq_lt_sq₀
    (mul_nonneg (reciprocalGridStep_pos N).le (Real.sqrt_nonneg _)) hη.le).mp hsquare
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TerminalCounts ===
section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace CircleDomainRigidity.FiniteTransfer
theorem finite_active_of_weighted_count_ne_top {T I : Type*}
    (E : I → Set T) (t : T)
    (hfinite : weightedBandIncidence E (fun _ => 1) t ≠ ∞) :
    {i | t ∈ E i}.Finite := by
  have hf := ENNReal.finite_const_le_of_tsum_ne_top hfinite
    (by norm_num : (1 : ℝ≥0∞) ≠ 0)
  apply hf.subset
  intro i hi
  have hi' : t ∈ E i := hi
  change 1 ≤ (E i).indicator (fun _ => ENNReal.ofReal 1) t
  rw [indicator_of_mem hi', ENNReal.ofReal_one]
theorem weighted_count_toReal_eq_ncard {T I : Type*}
    (E : I → Set T) (t : T) (hfinite : {i | t ∈ E i}.Finite) :
    (weightedBandIncidence E (fun _ => 1) t).toReal = ({i | t ∈ E i}.ncard : ℝ) := by
  classical
  rw [weightedBandIncidence_toReal_eq E (fun _ => 1) (fun _ => zero_le_one),
    tsum_eq_sum (s := hfinite.toFinset)]
  · rw [ncard_eq_toFinset_card _ hfinite]
    calc
      _ = ∑ _i ∈ hfinite.toFinset, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact indicator_of_mem (show t ∈ E i from hfinite.mem_toFinset.mp hi) _
      _ = _ := by simp
  · intro i hi
    exact indicator_of_notMem (s := E i)
      (fun h => hi (hfinite.mem_toFinset.mpr h)) _
public def gridTerminalIndices {n : ℕ} {P S : Type*} (F : Set S)
    (h : ℝ) (pairs : P → Fin n × Fin n) (a b : Fin n → S → ℝ)
    (θ : Fin n → ℝ) : Set S :=
  F ∪ {s | ∃ p, θ ∈ pairedLatticeIncidence h
    (a (pairs p).1 s) (b (pairs p).1 s)
    (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
public noncomputable def gridTerminalCost {n : ℕ} {P S : Type*} (F : Set S)
    (h : ℝ) (pairs : P → Fin n × Fin n) (a b : Fin n → S → ℝ)
    (θ : Fin n → ℝ) : ℝ :=
  (F.ncard : ℝ) + (gridCollisionCount h pairs a b θ).toReal
theorem finite_gridTerminalIndices_and_card_le {n : ℕ} {P S : Type*}
    (F : Set S) (hF : F.Finite) (h : ℝ)
    (pairs : P → Fin n × Fin n) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (hfinite : gridCollisionCount h pairs a b θ ≠ ∞) :
    (gridTerminalIndices F h pairs a b θ).Finite ∧
      ((gridTerminalIndices F h pairs a b θ).ncard : ℝ) ≤
        gridTerminalCost F h pairs a b θ := by
  let E : P × S → Set (Fin n → ℝ) := fun ps => pairedLatticeIncidence h
    (a (pairs ps.1).1 ps.2) (b (pairs ps.1).1 ps.2)
    (a (pairs ps.1).2 ps.2) (b (pairs ps.1).2 ps.2) (pairs ps.1).1 (pairs ps.1).2
  let A : Set (P × S) := {ps | θ ∈ E ps}
  have hA : A.Finite := finite_active_of_weighted_count_ne_top E θ hfinite
  have hset : gridTerminalIndices F h pairs a b θ = F ∪ Prod.snd '' A := by
    ext s
    simp only [gridTerminalIndices, mem_union, mem_ofPred_eq, mem_image, Prod.exists,
      A, E, exists_eq_right]
  refine ⟨hset ▸ hF.union (hA.image _), ?_⟩
  have hcount : (gridCollisionCount h pairs a b θ).toReal = (A.ncard : ℝ) :=
    weighted_count_toReal_eq_ncard E θ hA
  rw [gridTerminalCost, hcount, hset]
  exact_mod_cast (ncard_union_le F (Prod.snd '' A)).trans
    (Nat.add_le_add_left (ncard_image_le hA) F.ncard)
theorem integrable_gridTerminalCost {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] (F : Set S) {h : ℝ} (hh : 0 < h)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ) (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2)) :
    Integrable (gridTerminalCost F h pairs a b)
      (Measure.pi (fun _ : Fin n => shiftLaw h)) := by
  let := shiftLaw_isProbabilityMeasure hh
  exact (integrable_const _).add
    (scaled_integral_gridCollisionCount_le hh pairs hpairs a b hwidth hwidth2).1
theorem gridTerminalCost_nonneg {n : ℕ} {P S : Type*} (F : Set S) (h : ℝ)
    (pairs : P → Fin n × Fin n) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ) :
    0 ≤ gridTerminalCost F h pairs a b θ :=
  add_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
theorem scaled_gridTerminalCost_mean_tendsto_zero {n : ℕ} {P S : Type*}
    [Fintype P] [Countable S] (F : Set S)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ) (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2)) :
    Tendsto (fun N => reciprocalGridStep N ^ 2 *
      (∫ θ, gridTerminalCost F (reciprocalGridStep N) pairs a b θ
        ∂reciprocalGridLaw n N)) atTop (𝓝 0) := by
  have hconst : Tendsto (fun N => reciprocalGridStep N ^ 2 * (F.ncard : ℝ))
      atTop (𝓝 0) := by
    simpa using (reciprocalGridStep_tendsto_zero.pow 2).mul_const (F.ncard : ℝ)
  have hsum := hconst.add
    (scaled_gridCollisionCount_mean_tendsto_zero pairs hpairs a b hwidth hwidth2)
  simp only [zero_add] at hsum
  convert hsum using 1
  funext N
  let := reciprocalGridLaw_isProbabilityMeasure n N
  have hi := (scaled_integral_gridCollisionCount_le (reciprocalGridStep_pos N)
    pairs hpairs a b hwidth hwidth2).1
  change Integrable (fun θ => (gridCollisionCount (reciprocalGridStep N) pairs a b θ).toReal)
    (reciprocalGridLaw n N) at hi
  dsimp only [gridTerminalCost]
  rw [integral_add (integrable_const _) hi, integral_const,
    probReal_univ, one_smul, mul_add]
theorem exists_grid_with_finite_terminals_and_good_widths
    {n : ℕ} {P S : Type*} [Fintype P] [Countable S]
    (F : Set S) (hF : F.Finite)
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (a b : Fin n → S → ℝ) (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (W : ℕ → ℕ → (Fin n → ℝ) → ℝ) (Q : ℕ → (Fin n → ℝ) → Prop)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hWi : ∀ N k, Integrable (W N k) (reciprocalGridLaw n N))
    (hW0 : ∀ N k, ∀ᵐ θ ∂reciprocalGridLaw n N, 0 ≤ W N k θ)
    (hQ : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, Q N θ)
    (hWmean : ∀ᶠ N in atTop, ∀ k,
      (∫ θ, W N k θ ∂reciprocalGridLaw n N) < η / 4) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < δ ∧ Q N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) pairs a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) pairs a b θ).ncard : ℝ) < η ∧
      ∃ᶠ k in atTop, W N k θ < η := by
  have hfinite N : ∀ᵐ θ ∂reciprocalGridLaw n N,
      gridCollisionCount (reciprocalGridStep N) pairs a b θ ≠ ∞ := by
    have hm : Measurable (gridCollisionCount (reciprocalGridStep N) pairs a b) :=
      measurable_weightedBandIncidence _ _ (fun _ =>
        measurableSet_pairedLatticeIncidence (reciprocalGridStep_pos N) _ _ _ _ _ _)
    exact (ae_lt_top hm (lintegral_gridCollisionCount_lt_top
      (reciprocalGridStep_pos N) pairs hpairs a b hwidth hwidth2).ne).mono
        (fun _ hx => hx.ne)
  obtain ⟨N, θ, hN, hθ, hJ, hW⟩ := exists_reciprocal_grid_with_frequently_small_widths
    W (fun N => gridTerminalCost F (reciprocalGridStep N) pairs a b)
    (fun N θ => Q N θ ∧ gridCollisionCount (reciprocalGridStep N) pairs a b θ ≠ ∞)
    hη hδ hWi
    (fun N => integrable_gridTerminalCost F (reciprocalGridStep_pos N)
      pairs hpairs a b hwidth hwidth2)
    hW0 (fun N => Filter.Eventually.of_forall (gridTerminalCost_nonneg F _ pairs a b))
    (fun N => (hQ N).and (hfinite N)) hWmean
    (scaled_gridTerminalCost_mean_tendsto_zero F pairs hpairs a b hwidth hwidth2)
  obtain ⟨hterm, hcard⟩ := finite_gridTerminalIndices_and_card_le
    F hF _ pairs a b θ hθ.2
  exact ⟨N, θ, hN, hθ.1, hterm,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard)
      (reciprocalGridStep_pos N).le).trans_lt hJ, hW⟩
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ExpectedWedges ===
section
open MeasureTheory Set Finset
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def staircaseCovector (h δ χ θ x : ℝ) (u c : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - χ) + χ * deriv (shiftedStaircase h δ θ) x) • u +
    (shiftedStaircase h δ θ x - x) • c
theorem continuous_staircaseCovector {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (χ x : ℝ) (u c : ℝ × ℝ) :
    Continuous (fun θ => staircaseCovector h δ χ θ x u c) := by
  unfold staircaseCovector
  exact ((continuous_const.add
    (continuous_const.mul (continuous_shiftedStaircase_deriv hh hδ hδh x))).smul
    continuous_const).add
    (((continuous_shiftedStaircase_value hh hδ hδh x).sub continuous_const).smul
      continuous_const)
theorem expected_grid_pair_wedge_le {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v c : ℝ × ℝ) (x y : ℝ) {h δ χ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (∫ θ, |planarWedge
      (staircaseCovector h δ χ (θ i) x u c)
      (staircaseCovector h δ χ (θ j) y v c)|
        ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
      |planarWedge u v| + h * (|planarWedge u c| + |planarWedge c v|) := by
  let : IsProbabilityMeasure (shiftLaw h) := shiftLaw_isProbabilityMeasure hh
  let f : ℝ × ℝ → ℝ := fun z => |planarWedge
    (staircaseCovector h δ χ z.1 x u c) (staircaseCovector h δ χ z.2 y v c)|
  have hf : Continuous f := by
    have hu : Continuous (fun z : ℝ × ℝ => staircaseCovector h δ χ z.1 x u c) :=
      (continuous_staircaseCovector hh hδ hδh χ x u c).comp continuous_fst
    have hv : Continuous (fun z : ℝ × ℝ => staircaseCovector h δ χ z.2 y v c) :=
      (continuous_staircaseCovector hh hδ hδh χ y v c).comp continuous_snd
    exact ((hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)).abs
  change (∫ θ, f (θ i, θ j) ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤ _
  rw [integral_grid_pair (shiftLaw h) hij f hf.aestronglyMeasurable,
    integral_shiftLaw_pair]
  exact average_staircase_wedge_le u v c x y hh hδ hδh hχ0 hχ1
theorem expected_integrated_grid_pair_wedge_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v c : X → ℝ × ℝ) (x y χ : X → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (hjoint : Integrable (fun p : (ℝ × ℝ) × X =>
      |planarWedge
        (staircaseCovector h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2))
        (staircaseCovector h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2))|)
      (((shiftLaw h).prod (shiftLaw h)).prod μ))
    (hbound : Integrable (fun z => |planarWedge (u z) (v z)| +
      h * (|planarWedge (u z) (c z)| + |planarWedge (c z) (v z)|)) μ) :
    (∫ θ, (∫ z, |planarWedge
      (staircaseCovector h δ (χ z) (θ i) (x z) (u z) (c z))
      (staircaseCovector h δ (χ z) (θ j) (y z) (v z) (c z))| ∂μ)
        ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
      ∫ z, |planarWedge (u z) (v z)| +
        h * (|planarWedge (u z) (c z)| + |planarWedge (c z) (v z)|) ∂μ := by
  let : IsProbabilityMeasure (shiftLaw h) := shiftLaw_isProbabilityMeasure hh
  let f : (ℝ × ℝ) → X → ℝ := fun θ z => |planarWedge
    (staircaseCovector h δ (χ z) θ.1 (x z) (u z) (c z))
    (staircaseCovector h δ (χ z) θ.2 (y z) (v z) (c z))|
  change (∫ θ, (∫ z, f (θ i, θ j) z ∂μ)
    ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤ _
  rw [integral_grid_pair (shiftLaw h) hij (fun θ => ∫ z, f θ z ∂μ)
    hjoint.integral_prod_left.aestronglyMeasurable]
  rw [integral_integral_swap hjoint]
  apply integral_mono hjoint.integral_prod_right hbound
  intro z
  change (∫ θ, f θ z ∂(shiftLaw h).prod (shiftLaw h)) ≤
    |planarWedge (u z) (v z)| +
      h * (|planarWedge (u z) (c z)| + |planarWedge (c z) (v z)|)
  rw [integral_shiftLaw_pair]
  exact average_staircase_wedge_le (u z) (v z) (c z) (x z) (y z)
    hh hδ hδh (hχ0 z) (hχ1 z)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WedgeIntegrability ===
section
open Set MeasureTheory
open scoped ENNReal
namespace CircleDomainRigidity.FiniteTransfer
theorem integrable_abs_planarWedge_of_memLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ × ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun z => |planarWedge (u z) (v z)|) μ := by
  have hu1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hu
  have hu2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hu
  have hv1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hv
  have hv2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hv
  exact ((hu1.integrable_mul hv2).sub (hu2.integrable_mul hv1)).abs
theorem integrable_nonnegative_prod_of_inner_bound
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f : A × B → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (h0 : ∀ p, 0 ≤ f p) (hi : ∀ y, Integrable (fun x => f (x, y)) μ)
    {b : B → ℝ} (hb : Integrable b ν)
    (hbound : ∀ y, (∫ x, f (x, y) ∂μ) ≤ b y) : Integrable f (μ.prod ν) := by
  refine ⟨hf, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).mpr ?_⟩
  rw [lintegral_prod_symm _ hf.aemeasurable.ennreal_ofReal]
  have hb0 : ∀ y, 0 ≤ b y := fun y =>
    (integral_nonneg (fun x => h0 (x, y))).trans (hbound y)
  calc
    _ = ∫⁻ y, ENNReal.ofReal (∫ x, f (x, y) ∂μ) ∂ν := by
      apply lintegral_congr
      intro y
      exact (ofReal_integral_eq_lintegral_ofReal (hi y)
        (Filter.Eventually.of_forall (fun x => h0 (x, y)))).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (b y) ∂ν :=
      lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hbound y))
    _ < ∞ := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hb0)).mp hb.2
theorem integrable_shiftLaw_pair_of_continuous {h : ℝ} (hh : 0 < h)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((shiftLaw h).prod (shiftLaw h)) := by
  rw [shiftLaw_eq, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).smul_measure
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hh))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hh)))
theorem measurable_staircaseCovector
    {Ω : Type*} [MeasurableSpace Ω] {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    {χ θ x : Ω → ℝ} {u c : Ω → ℝ × ℝ}
    (hχ : Measurable χ) (hθ : Measurable θ) (hx : Measurable x)
    (hu : Measurable u) (hc : Measurable c) :
    Measurable (fun ω => staircaseCovector h δ (χ ω) (θ ω) (x ω) (u ω) (c ω)) := by
  have hP := contDiff_smoothStaircase hh hδ hδh
  have hd : Measurable (deriv (smoothStaircase h δ)) :=
    (hP.continuous_deriv (by simp)).measurable
  have hv : Measurable (smoothStaircase h δ) := hP.continuous.measurable
  simp only [staircaseCovector, deriv_shiftedStaircase hh hδ hδh, shiftedStaircase]
  fun_prop
theorem integrable_staircase_pair_density
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (u v c : X → ℝ × ℝ) (x y χ : X → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hc : Measurable c)
    (hx : Measurable x) (hy : Measurable y) (hχ : Measurable χ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (hbound : Integrable (fun z => |planarWedge (u z) (v z)| +
      h * (|planarWedge (u z) (c z)| + |planarWedge (c z) (v z)|)) μ) :
    Integrable (fun p : (ℝ × ℝ) × X => |planarWedge
      (staircaseCovector h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2))
      (staircaseCovector h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2))|)
      (((shiftLaw h).prod (shiftLaw h)).prod μ) := by
  let := shiftLaw_isProbabilityMeasure hh
  let f : (ℝ × ℝ) × X → ℝ := fun p => |planarWedge
    (staircaseCovector h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2))
    (staircaseCovector h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2))|
  have hmu : Measurable (fun p : (ℝ × ℝ) × X =>
      staircaseCovector h δ (χ p.2) p.1.1 (x p.2) (u p.2) (c p.2)) :=
    measurable_staircaseCovector hh hδ hδh
    (hχ.comp measurable_snd) (measurable_fst.fst) (hx.comp measurable_snd)
    (hu.comp measurable_snd) (hc.comp measurable_snd)
  have hmv : Measurable (fun p : (ℝ × ℝ) × X =>
      staircaseCovector h δ (χ p.2) p.1.2 (y p.2) (v p.2) (c p.2)) :=
    measurable_staircaseCovector hh hδ hδh
    (hχ.comp measurable_snd) (measurable_fst.snd) (hy.comp measurable_snd)
    (hv.comp measurable_snd) (hc.comp measurable_snd)
  have hmf : Measurable f := ((hmu.fst.mul hmv.snd).sub (hmu.snd.mul hmv.fst)).abs
  refine integrable_nonnegative_prod_of_inner_bound hmf.aestronglyMeasurable
    (fun _ => abs_nonneg _) ?_ hbound ?_
  · intro z
    apply integrable_shiftLaw_pair_of_continuous hh
    exact (((continuous_staircaseCovector hh hδ hδh (χ z) (x z) (u z) (c z)).comp
      continuous_fst).fst.mul
      (((continuous_staircaseCovector hh hδ hδh (χ z) (y z) (v z) (c z)).comp
        continuous_snd).snd)).sub
        ((((continuous_staircaseCovector hh hδ hδh (χ z) (x z) (u z) (c z)).comp
          continuous_fst).snd).mul
          (((continuous_staircaseCovector hh hδ hδh (χ z) (y z) (v z) (c z)).comp
            continuous_snd).fst)) |>.abs
  · intro z
    rw [integral_shiftLaw_pair]
    simpa only [f, staircaseCovector] using
      average_staircase_wedge_le (u z) (v z) (c z) (x z) (y z)
      hh hδ hδh (hχ0 z) (hχ1 z)
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteWedgeCosts ===
section
open Set MeasureTheory Filter
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
public noncomputable def staircaseWidth (h : ℝ) (k : ℕ) : ℝ :=
  h / 8 * reciprocalGridStep k
theorem staircaseWidth_pos {h : ℝ} (hh : 0 < h) (k : ℕ) :
    0 < staircaseWidth h k := mul_pos (by positivity) (reciprocalGridStep_pos k)
theorem staircaseWidth_lt {h : ℝ} (hh : 0 < h) (k : ℕ) :
    staircaseWidth h k < h / 4 := by
  have hle := mul_le_mul_of_nonneg_left (reciprocalGridStep_le_one k)
    (by positivity : 0 ≤ h / 8)
  dsimp only [staircaseWidth]
  nlinarith
theorem staircaseWidth_tendsto_zero (h : ℝ) :
    Tendsto (staircaseWidth h) atTop (𝓝 0) := by
  change Tendsto (fun k => h / 8 * reciprocalGridStep k) atTop (𝓝 0)
  simpa only [mul_zero] using reciprocalGridStep_tendsto_zero.const_mul (h / 8)
public noncomputable def staircasePairCost {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {n : ℕ} (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ) (h δ : ℝ) (i j : Fin n) (θ : Fin n → ℝ) : ℝ :=
  ∫ z, |planarWedge
    (staircaseCovector h δ (χ z) (θ i) (x i z) (u i z) (c z))
    (staircaseCovector h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
public noncomputable def staircaseWedgeCost {X P : Type*} [MeasurableSpace X] [Fintype P]
    (μ : Measure X) {n : ℕ} (pairs : P → Fin n × Fin n)
    (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ) (h δ : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ p, staircasePairCost μ u c x χ h δ (pairs p).1 (pairs p).2 θ
theorem integrable_staircasePairCost
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {n : ℕ}
    (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ) (x : Fin n → X → ℝ) (χ : X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hc : Measurable c)
    (hx : ∀ i, Measurable (x i)) (hχ : Measurable χ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    {i j : Fin n} (hij : i ≠ j)
    (hbound : Integrable (fun z => |planarWedge (u i z) (u j z)| +
      h * (|planarWedge (u i z) (c z)| + |planarWedge (c z) (u j z)|)) μ) :
    Integrable (staircasePairCost μ u c x χ h δ i j)
      (Measure.pi (fun _ : Fin n => shiftLaw h)) := by
  let := shiftLaw_isProbabilityMeasure hh
  have hjoint := integrable_staircase_pair_density (u i) (u j) c (x i) (x j) χ
    (hu i) (hu j) hc (hx i) (hx j) hχ hh hδ hδh hχ0 hχ1 hbound
  exact (measurePreserving_grid_pair (shiftLaw h) hij).integrable_comp_of_integrable
    hjoint.integral_prod_left
theorem staircaseWedgeCost_nonneg
    {X P : Type*} [MeasurableSpace X] [Fintype P] (μ : Measure X) {n : ℕ}
    (pairs : P → Fin n × Fin n) (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ) (h δ : ℝ) (θ : Fin n → ℝ) :
    0 ≤ staircaseWedgeCost μ pairs u c x χ h δ θ :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))
theorem integrable_staircaseWedgeCost_and_mean_le
    {X P : Type*} [MeasurableSpace X] [Fintype P] {μ : Measure X} [SFinite μ] {n : ℕ}
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ) (x : Fin n → X → ℝ) (χ : X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hc : Measurable c)
    (hx : ∀ i, Measurable (x i)) (hχ : Measurable χ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (hbase : ∀ p, Integrable (fun z => |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)|) μ)
    (herr : ∀ p, Integrable (fun z => |planarWedge (u (pairs p).1 z) (c z)| +
      |planarWedge (c z) (u (pairs p).2 z)|) μ) :
    Integrable (staircaseWedgeCost μ pairs u c x χ h δ)
        (Measure.pi (fun _ : Fin n => shiftLaw h)) ∧
      (∫ θ, staircaseWedgeCost μ pairs u c x χ h δ θ
        ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
        (∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ) +
          h * (∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (c z)| +
            |planarWedge (c z) (u (pairs p).2 z)| ∂μ) := by
  have hb p := (hbase p).add ((herr p).const_mul h)
  have hi p := integrable_staircasePairCost u c x χ hu hc hx hχ
    hh hδ hδh hχ0 hχ1 (hpairs p) (hb p)
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  unfold staircaseWedgeCost
  rw [integral_finsetSum _ (fun p _ => hi p)]
  calc
    _ ≤ ∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| +
        h * (|planarWedge (u (pairs p).1 z) (c z)| +
          |planarWedge (c z) (u (pairs p).2 z)|) ∂μ := by
      apply Finset.sum_le_sum
      intro p _
      exact expected_integrated_grid_pair_wedge_le (hpairs p)
        (u (pairs p).1) (u (pairs p).2) c (x (pairs p).1) (x (pairs p).2) χ
        hh hδ hδh hχ0 hχ1
        (integrable_staircase_pair_density _ _ _ _ _ _
          (hu _) (hu _) hc (hx _) (hx _) hχ hh hδ hδh hχ0 hχ1 (hb p)) (hb p)
    _ = _ := by
      simp only [integral_add (hbase _) ((herr _).const_mul h), integral_const_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
theorem exists_grid_for_actual_wedge_cost
    {X P S : Type*} [MeasurableSpace X] [Fintype P] [Countable S]
    {μ : Measure X} [SFinite μ] {n : ℕ}
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ) (x : Fin n → X → ℝ) (χ : X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hc : Measurable c)
    (hx : ∀ i, Measurable (x i)) (hχ : Measurable χ)
    (hu2 : ∀ i, MemLp (u i) 2 μ) (hc2 : MemLp c 2 μ)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (Q : ℕ → (Fin n → ℝ) → Prop)
    (hQ : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, Q N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hsmall : (∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ) < η / 4) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < ρ ∧ Q N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) pairs a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) pairs a b θ).ncard : ℝ) < η ∧
      ∃ᶠ k in atTop, staircaseWedgeCost μ pairs u c x χ (reciprocalGridStep N)
        (staircaseWidth (reciprocalGridStep N) k) θ < η := by
  have hbase p := integrable_abs_planarWedge_of_memLp (hu2 (pairs p).1) (hu2 (pairs p).2)
  have herr p := (integrable_abs_planarWedge_of_memLp (hu2 (pairs p).1) hc2).add
    (integrable_abs_planarWedge_of_memLp hc2 (hu2 (pairs p).2))
  let W : ℕ → ℕ → (Fin n → ℝ) → ℝ := fun N k =>
    staircaseWedgeCost μ pairs u c x χ (reciprocalGridStep N)
      (staircaseWidth (reciprocalGridStep N) k)
  have hestimate N k := integrable_staircaseWedgeCost_and_mean_le pairs hpairs
    u c x χ hu hc hx hχ (reciprocalGridStep_pos N)
    (staircaseWidth_pos (reciprocalGridStep_pos N) k)
    (staircaseWidth_lt (reciprocalGridStep_pos N) k) hχ0 hχ1 hbase herr
  have hlimit := ((reciprocalGridStep_tendsto_zero.mul_const
    (∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (c z)| +
      |planarWedge (c z) (u (pairs p).2 z)| ∂μ)).const_add
        (∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ))
  simp only [zero_mul, add_zero] at hlimit
  have hmean : ∀ᶠ N in atTop, ∀ k, (∫ θ, W N k θ ∂reciprocalGridLaw n N) < η / 4 := by
    filter_upwards [hlimit.eventually_lt_const hsmall] with N hN k
    exact (hestimate N k).2.trans_lt hN
  exact exists_grid_with_finite_terminals_and_good_widths F hF pairs hpairs a b
    hwidth hwidth2 W Q hη hρ (fun N k => (hestimate N k).1)
    (fun N k => Filter.Eventually.of_forall
      (staircaseWedgeCost_nonneg μ pairs u c x χ _ _)) hQ hmean
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FinitePatching ===
section
open Set Filter Function
open scoped Topology ContDiff
namespace CircleDomainRigidity.FiniteTransfer
public noncomputable def patchOpenRegions {X Y I : Type*}
    (D : I → Set X) (g : I → X → Y) (f : X → Y) (x : X) : Y := by
  classical
  exact if h : ∃ i, x ∈ D i then g (Classical.choose h) x else f x
theorem patchOpenRegions_eq_of_mem {X Y I : Type*}
    (D : I → Set X) (g : I → X → Y) (f : X → Y)
    (hd : Pairwise (Disjoint on D)) {i : I} {x : X} (hx : x ∈ D i) :
    patchOpenRegions D g f x = g i x := by
  classical
  have he : ∃ j, x ∈ D j := ⟨i, hx⟩
  have hi : Classical.choose he = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (Classical.choose_spec he) hx
  simp only [patchOpenRegions, dif_pos he, hi]
theorem patchOpenRegions_eq_of_notMem {X Y I : Type*}
    (D : I → Set X) (g : I → X → Y) (f : X → Y)
    {x : X} (hx : ∀ i, x ∉ D i) : patchOpenRegions D g f x = f x := by
  simp only [patchOpenRegions, dif_neg (not_exists.mpr hx)]
theorem patchOpenRegions_eventuallyEq_inside {X Y I : Type*} [TopologicalSpace X]
    (D : I → Set X) (g : I → X → Y) (f : X → Y)
    (hD : ∀ i, IsOpen (D i)) (hd : Pairwise (Disjoint on D))
    {i : I} {x : X} (hx : x ∈ D i) :
    patchOpenRegions D g f =ᶠ[𝓝 x] g i := by
  filter_upwards [(hD i).mem_nhds hx] with y hy
  exact patchOpenRegions_eq_of_mem D g f hd hy
theorem patchOpenRegions_eventuallyEq_outside
    {X Y I : Type*} [TopologicalSpace X] [Fintype I]
    (D : I → Set X) (g : I → X → Y) (f : X → Y)
    (hD : ∀ i, IsOpen (D i)) {x : X} (hx : ∀ i, x ∉ D i)
    (hagree : ∀ i, x ∈ frontier (D i) → g i =ᶠ[𝓝 x] f) :
    patchOpenRegions D g f =ᶠ[𝓝 x] f := by
  have hlocal i : ∀ᶠ y in 𝓝 x, y ∈ D i → g i y = f y := by
    by_cases hc : x ∈ closure (D i)
    · have hb : x ∈ frontier (D i) := by
        rw [(hD i).frontier_eq]
        exact ⟨hc, hx i⟩
      exact (hagree i hb).mono (fun _ hy _ => hy)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy hmem
      exact (hy (subset_closure hmem)).elim
  filter_upwards [eventually_all.mpr hlocal] with y hy
  by_cases hm : ∃ i, y ∈ D i
  · simp only [patchOpenRegions, dif_pos hm]
    exact hy (Classical.choose hm) (Classical.choose_spec hm)
  · exact patchOpenRegions_eq_of_notMem D g f (not_exists.mp hm)
theorem contDiffOn_patchOpenRegions
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (D : I → Set E) (g : I → E → ℝ) (f : E → ℝ)
    (hD : ∀ i, IsOpen (D i)) (hd : Pairwise (Disjoint on D))
    {U : Set E}
    (hf : ∀ x ∈ U, (∀ i, x ∉ D i) → ContDiffAt ℝ ∞ f x)
    (hg : ∀ i, ∀ x ∈ U ∩ D i, ContDiffAt ℝ ∞ (g i) x)
    (hagree : ∀ i, ∀ x ∈ U ∩ frontier (D i), g i =ᶠ[𝓝 x] f) :
    ContDiffOn ℝ ∞ (patchOpenRegions D g f) U := by
  intro x hx
  by_cases hm : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := hm
    exact ((hg i x ⟨hx, hi⟩).congr_of_eventuallyEq
      (patchOpenRegions_eventuallyEq_inside D g f hD hd hi)).contDiffWithinAt
  · have hn := not_exists.mp hm
    exact ((hf x hx hn).congr_of_eventuallyEq
      (patchOpenRegions_eventuallyEq_outside D g f hD hn
        (fun i hi => hagree i x ⟨hx, hi⟩))).contDiffWithinAt
theorem patchOpenRegions_wedges_eq_zero_inside
    {I L : Type*} (D : I → Set (ℝ × ℝ)) (g : I → L → (ℝ × ℝ) → ℝ)
    (f : L → (ℝ × ℝ) → ℝ) (hD : ∀ i, IsOpen (D i))
    (hd : Pairwise (Disjoint on D))
    (hzero : ∀ i j k, j ≠ k → ∀ x ∈ D i,
      planarWedge (planarGradient (g i j) x) (planarGradient (g i k) x) = 0)
    {i : I} {x : ℝ × ℝ} (hx : x ∈ D i) (j k : L) (hjk : j ≠ k) :
    planarWedge
      (planarGradient (patchOpenRegions D (fun i => g i j) (f j)) x)
      (planarGradient (patchOpenRegions D (fun i => g i k) (f k)) x) = 0 := by
  have heq l := (patchOpenRegions_eventuallyEq_inside D (fun i => g i l) (f l) hD hd hx).fderiv_eq
    (𝕜 := ℝ)
  simp only [planarGradient, heq]
  exact hzero i j k hjk x hx
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothContours ===
section
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_smooth_planar_cutoff {A O : Set ℂ}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ z, f z ∈ Icc 0 1) ∧
      ∀ᶠ z in 𝓝ˢ A, f z = 1 := by
  obtain ⟨V, hV, hAV, hVO, hVc⟩ :=
    exists_open_between_and_isCompact_closure hA hO hAO
  have hdisj : Disjoint Vᶜ A :=
    Set.disjoint_left.mpr (fun z hz hzA => hz (hAV hzA))
  obtain ⟨f, hzero, hone, hrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℂ))
      hV.isClosed_compl hA.isClosed hdisj (n := (⊤ : ℕ∞))
  have hsupp : Function.support (f : ℂ → ℝ) ⊆ V := by
    intro z hz
    by_contra hzV
    exact hz (hzero.self_of_nhdsSet z hzV)
  have htsupp : tsupport (f : ℂ → ℝ) ⊆ closure V := closure_mono hsupp
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, htsupp.trans hVO, hrange, hone⟩
  exact hVc.of_isClosed_subset isClosed_closure htsupp
public def IsPlanarRegularValue (f : ℂ → ℝ) (t : ℝ) : Prop :=
  ∀ z, f z = t → fderiv ℝ f z ≠ 0
public def SmoothPlanarSard : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    volume (f '' {z | fderiv ℝ f z = 0}) = 0
theorem exists_regular_value_in_interval (hsard : SmoothPlanarSard)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, IsPlanarRegularValue f t := by
  have hnull := hsard f hf hcompact
  have hpositive : 0 < volume (Ioo a b \ (f '' {z | fderiv ℝ f z = 0})) := by
    rw [measure_sdiff_null hnull, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨t, ht, htnot⟩ := nonempty_of_measure_ne_zero hpositive.ne'
  refine ⟨t, ht, ?_⟩
  intro z hz hcrit
  exact htnot ⟨z, hcrit, hz⟩
theorem closure_superlevel_subset_tsupport {f : ℂ → ℝ} {t : ℝ} (ht : 0 < t) :
    closure {z | t < f z} ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  exact ne_of_gt (ht.trans hz)
theorem isCompact_nonzero_level {f : ℂ → ℝ} (hf : Continuous f)
    (hcompact : HasCompactSupport f) {t : ℝ} (ht : t ≠ 0) :
    IsCompact {z | f z = t} := by
  apply hcompact.of_isClosed_subset (isClosed_eq hf continuous_const)
  intro z hz
  apply subset_tsupport
  change f z ≠ 0
  rwa [hz]
theorem exists_smooth_regular_superlevel_neighborhood
    (hsard : SmoothPlanarSard) {A O : Set ℂ}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ z, f z ∈ Icc 0 1) ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ O ∧
      IsCompact {z | f z = t} ∧ IsPlanarRegularValue f t ∧
      frontier {z | t < f z} ⊆ {z | f z = t} := by
  obtain ⟨f, hf, hcompact, hsupp, hrange, hone⟩ := exists_smooth_planar_cutoff hA hO hAO
  obtain ⟨t, ht, hregular⟩ := exists_regular_value_in_interval hsard hf hcompact zero_lt_one
  have hclosure := closure_superlevel_subset_tsupport (f := f) ht.1
  refine ⟨f, t, hf, hcompact, hsupp, hrange, ht, isOpen_lt continuous_const hf.continuous,
    ?_, hcompact.of_isClosed_subset isClosed_closure hclosure, hclosure.trans hsupp,
    isCompact_nonzero_level hf.continuous hcompact ht.1.ne', hregular, ?_⟩
  · intro z hz
    change t < f z
    rw [hone.self_of_nhdsSet z hz]
    exact ht.2
  · intro z hz
    exact (frontier_lt_subset_eq continuous_const hf.continuous hz).symm
theorem exists_regular_superlevel_isolating_obstacle
    (hsard : SmoothPlanarSard) {A F V : Set ℂ}
    (hA : IsCompact A) (hAF : A ⊆ F) (hFA : IsClosed (F \ A))
    (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ ∞ f ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ V ∧
      closure {z | t < f z} ∩ F = A ∧ IsCompact {z | f z = t} ∧
      IsPlanarRegularValue f t ∧ Disjoint {z | f z = t} F ∧
      Disjoint (frontier {z | t < f z}) F := by
  let O : Set ℂ := V ∩ (F \ A)ᶜ
  have hO : IsOpen O := hV.inter hFA.isOpen_compl
  have hAO : A ⊆ O := fun z hz => ⟨hAV hz, fun hbad => hbad.2 hz⟩
  obtain ⟨f, t, hf, _, hsupp, _, ht, hopen, hAU, hcompact, hclO,
    hlevel, hregular, hfront⟩ := exists_smooth_regular_superlevel_neighborhood hsard hA hO hAO
  have hclF : closure {z | t < f z} ∩ F = A := by
    apply Set.Subset.antisymm
    · intro z hz
      have hnot : z ∉ F \ A := (hclO hz.1).2
      by_contra hzA
      exact hnot ⟨hz.2, hzA⟩
    · intro z hz
      exact ⟨subset_closure (hAU hz), hAF hz⟩
  have hdisj : Disjoint {z | f z = t} F := by
    apply Set.disjoint_left.mpr
    intro z hz hzF
    have hzSupp : z ∈ tsupport f := subset_tsupport f (by
      change f z ≠ 0
      rw [hz]
      exact ht.1.ne')
    have hzA : z ∈ A := by
      by_contra hnot
      exact (hsupp hzSupp).2 ⟨hzF, hnot⟩
    have := hAU hzA
    change t < f z at this
    rw [hz] at this
    exact lt_irrefl _ this
  exact ⟨f, t, hf, ht, hopen, hAU, hcompact, fun z hz => (hclO hz).1,
    hclF, hlevel, hregular, hdisj, hdisj.mono_left hfront⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularContours ===
section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem finrank_ker_planar_functional {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) :
    Module.finrank ℝ L.ker = 1 := by
  have hlin : (L : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    apply hL
    ext z
    exact congrArg (fun T : ℂ →ₗ[ℝ] ℝ => T z) h
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hlin
  rw [Complex.finrank_real_complex] at h
  change Module.finrank ℝ L.ker + 1 = 2 at h
  omega
theorem exists_smooth_planar_level_chart {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), z ∈ e.source ∧
      (∀ w, (e w).1 = f w) ∧ ContDiff ℝ ∞ e ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let L := fderiv ℝ f z
  have hL : L ≠ 0 := hz
  have hlin : (L : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    apply hL
    ext w
    exact congrArg (fun T : ℂ →ₗ[ℝ] ℝ => T w) h
  have hsurj : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hlin
  have hd : HasStrictFDerivAt f L z := hf.contDiffAt.hasStrictFDerivAt (by simp)
  let p := hd.implicitFunctionDataOfComplemented f L hsurj
    L.ker_closedComplemented_of_finiteDimensional_range
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_ker_planar_functional hL, Module.finrank_self])
  let c : (ℝ × L.ker) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) k
  let g : ℂ → ℝ × ℝ := c ∘ p.prodFun
  have hp : ContDiff ℝ ∞ p.prodFun := by
    apply hf.prodMk
    exact (Classical.choose L.ker_closedComplemented_of_finiteDimensional_range).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := c.contDiff.comp hp
  let d : ℂ ≃L[ℝ] (ℝ × L.ker) :=
    p.leftDeriv.equivProdOfSurjectiveOfIsCompl p.rightDeriv
      p.range_leftDeriv p.range_rightDeriv p.isCompl_ker
  have hgd : HasFDerivAt g ((d.trans c : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] (ℝ × ℝ)) z :=
    c.hasFDerivAt.comp z p.hasStrictFDerivAt.hasFDerivAt
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hgd (by simp)
  let S := {w | (fderiv ℝ g w).IsInvertible}
  have hS : IsOpen S := by
    let e0 : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
    have hEq : S = {w | IsUnit (e0.toContinuousLinearMap.comp (fderiv ℝ g w))} := by
      ext w; constructor
      · rintro ⟨e, he⟩
        exact ⟨⟨(e.trans e0).toContinuousLinearMap, (e.trans e0).symm.toContinuousLinearMap,
          by ext v; simp, by ext v; simp⟩, by rw [← he]; rfl⟩
      · rintro ⟨u, hu⟩
        have hcomp : e0.toContinuousLinearMap.comp (fderiv ℝ g w) = u.val := hu.symm
        let eu : ℂ ≃L[ℝ] ℂ :=
          { toLinearEquiv := LinearEquiv.ofLinearMap u.val.toLinearMap u.inv.toLinearMap
              (by ext v; exact congrArg (fun f : ℂ →L[ℝ] ℂ => f v) u.val_inv)
              (by ext v; exact congrArg (fun f : ℂ →L[ℝ] ℂ => f v) u.inv_val)
            continuous_toFun := u.val.continuous
            continuous_invFun := u.inv.continuous }
        exact ⟨eu.trans e0.symm, ContinuousLinearMap.ext fun v => by change e0.symm (u.val v) = fderiv ℝ g w v; rw [← hcomp]; simp⟩
    rw [hEq]
    exact Units.isOpen.preimage
      ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℂ e0.toContinuousLinearMap).continuous.comp
        (hg.continuous_fderiv (by simp)))
  have hzS : z ∈ S := by
    change (fderiv ℝ g z).IsInvertible
    rw [hgd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let e := e₀.restrOpen S hS
  have he : (e : ℂ → ℝ × ℝ) = g := rfl
  refine ⟨e, ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgd (by simp), hzS⟩,
    ?_, he ▸ hg, ?_⟩
  · intro w
    rfl
  · intro y hy
    obtain ⟨d', hd'⟩ := (e.map_target hy).2
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hy (f₀' := d')
    · rw [he, hd']
      exact hg.differentiable (by simp) |>.differentiableAt.hasFDerivAt
    · rw [he]
      exact hg.contDiffAt
private noncomputable def levelChartInverse {f : ℂ → ℝ} {t : ℝ}
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : ∀ w, (e w).1 = f w) (z : {w // f w = t}) (y : ℝ) : {w // f w = t} := by
  classical
  exact if h : (t, y) ∈ e.target then
    ⟨e.symm (t, y), by
      rw [← he, e.right_inv h]⟩
  else z
private theorem levelChartInverse_coe {f : ℂ → ℝ} {t : ℝ}
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : ∀ w, (e w).1 = f w) (z : {w // f w = t})
    {y : ℝ} (hy : (t, y) ∈ e.target) :
    (levelChartInverse e he z y : ℂ) = e.symm (t, y) := by
  simp only [levelChartInverse, dif_pos hy]
public noncomputable def planarLevelChart {f : ℂ → ℝ} {t : ℝ}
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : ∀ w, (e w).1 = f w) (z : {w // f w = t}) :
    OpenPartialHomeomorph {w // f w = t} ℝ where
  toFun w := (e w).2
  invFun := levelChartInverse e he z
  source := Subtype.val ⁻¹' e.source
  target := (fun y : ℝ => (t, y)) ⁻¹' e.target
  map_source' := by
    intro w hw
    change (t, (e w).2) ∈ e.target
    have hp : (t, (e w).2) = e w :=
      Prod.ext ((he w).trans w.property).symm rfl
    rw [hp]
    exact e.map_source hw
  map_target' := by
    intro y hy
    change (levelChartInverse e he z y : ℂ) ∈ e.source
    rw [levelChartInverse_coe e he z hy]
    exact e.map_target hy
  left_inv' := by
    intro w hw
    apply Subtype.ext
    have hw' : (t, (e w).2) ∈ e.target := by
      have hp : (t, (e w).2) = e w :=
        Prod.ext ((he w).trans w.property).symm rfl
      rw [hp]
      exact e.map_source hw
    rw [levelChartInverse_coe e he z hw']
    have hp : (t, (e w).2) = e w :=
      Prod.ext ((he w).trans w.property).symm rfl
    rw [hp, e.left_inv hw]
  right_inv' := by
    intro y hy
    rw [levelChartInverse_coe e he z hy, e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hw => hw)).snd
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hc : ContinuousOn (fun y : ℝ => (levelChartInverse e he z y : ℂ))
        {y | (t, y) ∈ e.target} := by
      apply (e.continuousOn_symm.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)).congr
      intro y hy
      exact levelChartInverse_coe e he z hy
    exact continuousOn_iff_continuous_domRestrict.mp hc
private theorem contDiffOn_planarLevelChart_transition {f : ℂ → ℝ} {t : ℝ}
    (e₁ e₂ : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he₁ : ∀ w, (e₁ w).1 = f w) (he₂ : ∀ w, (e₂ w).1 = f w)
    (h₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) (h₂ : ContDiff ℝ ∞ e₂)
    (z₁ z₂ : {w // f w = t}) :
    ContDiffOn ℝ ∞ ((planarLevelChart e₁ he₁ z₁).symm.trans
      (planarLevelChart e₂ he₂ z₂))
      ((planarLevelChart e₁ he₁ z₁).symm.trans
        (planarLevelChart e₂ he₂ z₂)).source := by
  have hbase : ContDiffOn ℝ ∞ (fun y : ℝ => (e₂ (e₁.symm (t, y))).2)
      (planarLevelChart e₁ he₁ z₁).target := by
    exact (h₂.comp_contDiffOn (h₁.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => hy))).snd
  apply (hbase.mono inter_subset_left).congr
  intro y hy
  change (e₂ (levelChartInverse e₁ he₁ z₁ y)).2 = (e₂ (e₁.symm (t, y))).2
  rw [levelChartInverse_coe e₁ he₁ z₁ hy.1]
private noncomputable def regularLevelAmbient {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) (z : {w // f w = t}) :
    OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
  Classical.choose (exists_smooth_planar_level_chart hf (ht z z.property))
private theorem regularLevelAmbient_spec {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) (z : {w // f w = t}) :
    z.val ∈ (regularLevelAmbient hf ht z).source ∧
      (∀ w, (regularLevelAmbient hf ht z w).1 = f w) ∧
      ContDiff ℝ ∞ (regularLevelAmbient hf ht z) ∧
      ContDiffOn ℝ ∞ (regularLevelAmbient hf ht z).symm
        (regularLevelAmbient hf ht z).target :=
  Classical.choose_spec (exists_smooth_planar_level_chart hf (ht z z.property))
public noncomputable def regularLevelChartedSpace {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    ChartedSpace ℝ {w // f w = t} where
  atlas := Set.range (fun z => planarLevelChart (regularLevelAmbient hf ht z)
    (regularLevelAmbient_spec hf ht z).2.1 z)
  chartAt z := planarLevelChart (regularLevelAmbient hf ht z)
    (regularLevelAmbient_spec hf ht z).2.1 z
  mem_chart_source z := (regularLevelAmbient_spec hf ht z).1
  chart_mem_atlas z := Set.mem_range_self z
theorem regularLevel_isManifold {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    letI := regularLevelChartedSpace hf ht
    IsManifold (𝓘(ℝ)) ∞ {w // f w = t} := by
  let := regularLevelChartedSpace hf ht
  apply isManifold_of_contDiffOn
  rintro e₁ e₂ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
  simpa using contDiffOn_planarLevelChart_transition
    (regularLevelAmbient hf ht z₁) (regularLevelAmbient hf ht z₂)
    (regularLevelAmbient_spec hf ht z₁).2.1
    (regularLevelAmbient_spec hf ht z₂).2.1
    (regularLevelAmbient_spec hf ht z₁).2.2.2
    (regularLevelAmbient_spec hf ht z₂).2.2.1 z₁ z₂
theorem regularLevel_subtype_contMDiff {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    letI := regularLevelChartedSpace hf ht
    ContMDiff (𝓘(ℝ)) (𝓘(ℝ, ℂ)) ∞ (Subtype.val : {w // f w = t} → ℂ) := by
  let := regularLevelChartedSpace hf ht
  intro z
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let e := regularLevelAmbient hf ht z
  have he := (regularLevelAmbient_spec hf ht z).2.1
  let c := planarLevelChart e he z
  have hz : z ∈ c.source := (regularLevelAmbient_spec hf ht z).1
  have hy : (t, c z) ∈ e.target := c.map_source hz
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ => e.symm (t, y)) (c z) :=
    ((regularLevelAmbient_spec hf ht z).2.2.2.contDiffAt (e.open_target.mem_nhds hy)).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have heq : (fun y => (c.symm y : ℂ)) =ᶠ[𝓝 (c z)] (fun y => e.symm (t, y)) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hz)] with y hy
    exact levelChartInverse_coe e he z hy
  have hcinv := hc.congr_of_eventuallyEq heq
  have hchart : chartAt ℝ z = c := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, hchart,
    Function.comp_def] using
    hcinv.contDiffWithinAt (s := (Set.univ : Set ℝ))
theorem regularLevel_locallyConnectedSpace {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    LocallyConnectedSpace {w // f w = t} := by
  let := regularLevelChartedSpace hf ht
  exact ChartedSpace.locallyConnectedSpace ℝ {w // f w = t}
theorem finite_connectedComponents_regularLevel {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hc : IsCompact {w | f w = t}) :
    Finite (ConnectedComponents {w // f w = t}) := by
  let : CompactSpace {w // f w = t} := isCompact_iff_compactSpace.mp hc
  let := regularLevel_locallyConnectedSpace hf ht
  infer_instance
theorem finite_connectedComponents_nonzero_regularLevel {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (ht : IsPlanarRegularValue f t) (ht0 : t ≠ 0) :
    Finite (ConnectedComponents {w // f w = t}) :=
  finite_connectedComponents_regularLevel hf ht
    (isCompact_nonzero_level hf.continuous hcompact ht0)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexCovectorWedge ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem complexCovector_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
 theorem complexCovector_dualVector_norm_le (L : ℂ →L[ℝ] ℝ) :
    ‖(L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I‖ ≤ ‖L‖ := by
  let z : ℂ := (L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I
  have hzre : z.re = L 1 := by simp [z]
  have hzim : z.im = L Complex.I := by simp [z]
  have hnorm : ‖z‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hval : L z = ‖z‖ ^ 2 := by
    rw [complexCovector_apply, hzre, hzim, hnorm]
    ring
  have hle := L.le_opNorm z
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hle
  by_cases hz : ‖z‖ = 0
  · change ‖z‖ ≤ ‖L‖
    rw [hz]
    exact norm_nonneg _
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    change ‖z‖ ≤ ‖L‖
    nlinarith
 theorem complexCovector_wedge_bound (A B : ℂ →L[ℝ] ℝ) :
    |A 1 * B Complex.I - A Complex.I * B 1| ≤ ‖A‖ * ‖B‖ := by
  let z : ℂ := (B 1 : ℂ) + (B Complex.I : ℂ) * Complex.I
  let w : ℂ := -Complex.I * z
  have hwre : w.re = B Complex.I := by simp [w, z]
  have hwim : w.im = -B 1 := by simp [w, z]
  have hval : A w = A 1 * B Complex.I - A Complex.I * B 1 := by
    rw [complexCovector_apply, hwre, hwim]
    ring
  have hwnorm : ‖w‖ = ‖z‖ := by simp only [w, norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ = ‖A w‖ := by rw [hval, Real.norm_eq_abs]
    _ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
    _ = ‖A‖ * ‖z‖ := by rw [hwnorm]
    _ ≤ ‖A‖ * ‖B‖ := mul_le_mul_of_nonneg_left
      (complexCovector_dualVector_norm_le B) (norm_nonneg _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactTransverseField ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
 public def complexScalarGradient (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 : ℂ) + (fderiv ℝ f z Complex.I : ℂ) * Complex.I
lemma complexScalarGradient_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (complexScalarGradient f) := by
  have hd := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).mul contDiff_const)
lemma complexScalarGradient_positive {f : ℂ → ℝ} {z : ℂ}
    (hz : fderiv ℝ f z ≠ 0) : 0 < fderiv ℝ f z (complexScalarGradient f z) := by
  have he : fderiv ℝ f z (complexScalarGradient f z) =
      (fderiv ℝ f z 1)^2 + (fderiv ℝ f z Complex.I)^2 := by
    rw [complexCovector_apply]
    simp only [complexScalarGradient, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [he]
  have hn : fderiv ℝ f z 1 ≠ 0 ∨ fderiv ℝ f z Complex.I ≠ 0 := by
    by_contra! hc
    apply hz
    ext v
    rw [complexCovector_apply, hc.1, hc.2]
    simp
  rcases hn with hn | hn <;> nlinarith [sq_pos_of_ne_zero hn,
    sq_nonneg (fderiv ℝ f z 1), sq_nonneg (fderiv ℝ f z Complex.I)]
lemma exists_compact_transverse_field {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set ℂ} (hK : IsCompact K) (hregular : ∀ z ∈ K, fderiv ℝ f z ≠ 0) :
    ∃ (V : ℂ → ℂ) (L : ℝ≥0), ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      LipschitzWith L V ∧ ∀ z ∈ K, 0 < fderiv ℝ f z (V z) := by
  obtain ⟨χ, hχ, hc, _, _, hone⟩ :=
    exists_smooth_planar_cutoff hK isOpen_univ (subset_univ _)
  let V : ℂ → ℂ := fun z => χ z • complexScalarGradient f z
  have hs : ContDiff ℝ ∞ V := hχ.smul (complexScalarGradient_smooth hf)
  have hVc : HasCompactSupport V := hc.smul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hs (by simp)
  refine ⟨V, L, hs, hVc, hL, ?_⟩
  intro z hz
  have hχz := hone.self_of_nhdsSet z hz
  simpa only [V, hχz, one_smul] using complexScalarGradient_positive (hregular z hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactLevelTangent ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
lemma complexScalarGradient_tangent (f : ℂ → ℝ) (z : ℂ) :
    (fderiv ℝ f z) (Complex.I * complexScalarGradient f z) = 0 := by
  rw [complexCovector_apply]
  simp only [complexScalarGradient,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring
lemma complexScalarGradient_ne_zero {f : ℂ → ℝ} {z : ℂ} (hz : fderiv ℝ f z ≠ 0) :
    complexScalarGradient f z ≠ 0 := by
  intro h
  have hp := complexScalarGradient_positive hz
  rw [h,map_zero] at hp
  exact (lt_irrefl 0) hp
lemma exists_compact_level_tangent {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set ℂ} (hK : IsCompact K) (hregular : ∀ z ∈ K, fderiv ℝ f z ≠ 0) :
    ∃ (V : ℂ → ℂ) (L : ℝ≥0), ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      LipschitzWith L V ∧ (∀ z, (fderiv ℝ f z) (V z) = 0) ∧
      (∀ z ∈ K, V z ≠ 0) := by
  obtain ⟨χ,hχ,hc,_,_,hone⟩ :=
    exists_smooth_planar_cutoff hK isOpen_univ (subset_univ _)
  let V : ℂ → ℂ := fun z => χ z • (Complex.I * complexScalarGradient f z)
  have hs : ContDiff ℝ ∞ V := hχ.smul (contDiff_const.mul (complexScalarGradient_smooth hf))
  have hVc : HasCompactSupport V := hc.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hs (by simp)
  refine ⟨V,L,hs,hVc,hL,?_,?_⟩
  · intro z
    simp only [V,map_smul,complexScalarGradient_tangent,smul_zero]
  · intro z hz
    have hχz := hone.self_of_nhdsSet z hz
    simp only [V,hχz,one_smul]
    exact mul_ne_zero Complex.I_ne_zero (complexScalarGradient_ne_zero (hregular z hz))
lemma integral_curve_preserves_scalar {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {V : ℂ → ℂ} (htangent : ∀ z, (fderiv ℝ f z) (V z) = 0)
    {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (s t : ℝ) :
    f (γ s) = f (γ t) := by
  have hd (t : ℝ) : HasDerivAt (f ∘ γ) 0 t := by
    have h := (hf.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa only [htangent] using h
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactVectorFieldFlow ===
section
open Set Function Filter Metric
open scoped Topology ContDiff Manifold NNReal
noncomputable section
namespace CircleDomainRigidity
lemma compact_vector_field_global_curve {V : ℂ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (x : ℂ) :
    ∃ γ : ℝ → ℂ, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hV (by simp)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hV.continuous
  let M : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  have hM (z : ℂ) : ‖V z‖ ≤ M := (hC z).trans (le_max_left _ _)
  have hlocal (z : ℂ) : ∃ γ : ℝ → ℂ, γ 0 = z ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt γ (V (γ t)) t := by
    let t₀ : Icc (-1 : ℝ) 1 := ⟨0,by norm_num⟩
    have hp : IsPicardLindelof (fun _ : ℝ => V) t₀ z (M+1) 0 M L := by
      refine ⟨fun _ _ => hL.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ w _ => hM w,?_⟩
      simp only [t₀,NNReal.coe_add,NNReal.coe_one,NNReal.coe_zero,sub_zero,zero_sub,
        neg_neg,max_self]
      simp
    obtain ⟨γ,hγ0,hγ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt
      (mem_closedBall_self (show (0 : ℝ) ≤ (0 : ℝ≥0) from le_rfl))
    refine ⟨γ,hγ0,?_⟩
    intro t ht
    exact (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hv : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ)).tangent 1
      (fun z : ℂ => (⟨z,V z⟩ : TangentBundle (𝓘(ℝ,ℂ)) ℂ)) := by
    intro z
    apply (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,ℂ))
      (E := TangentSpace (𝓘(ℝ,ℂ))) (s := fun z : ℂ => V z) z).mpr
    convert ((hV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contMDiff).contMDiffAt using 1
    simp [mfld_simps]
  obtain ⟨γ,hγ0,hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv
    (show (0 : ℝ) < 1 by norm_num) (fun z => by
      obtain ⟨γ,hγ0,hγ⟩ := hlocal z
      refine ⟨γ,hγ0,?_⟩
      intro t ht
      exact (hasMFDerivAt_iff_hasFDerivAt.mpr (hγ t ht).hasFDerivAt).hasMFDerivWithinAt) x
  refine ⟨γ,hγ0,?_⟩
  intro t
  exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp (hγ t))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularLevelFlow ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
lemma smooth_integral_curve {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V)
    {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) : ContDiff ℝ ∞ γ := by
  have hd : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  have he : deriv γ = V ∘ γ := funext fun t => (hγ t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
    refine ⟨hd,by simp,?_⟩
    rw [he]
    exact (hV.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp ih
public structure CompactRegularLevelFlow (f : ℂ → ℝ) (a : ℝ) where
  field : ℂ → ℂ
  lipschitzConstant : ℝ≥0
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
  lipschitz : LipschitzWith lipschitzConstant field
  tangent : ∀ z, (fderiv ℝ f z) (field z) = 0
  trajectory : {z // f z = a} → ℝ → ℂ
  initial : ∀ z, trajectory z 0 = z.val
  equation : ∀ z t, HasDerivAt (trajectory z) (field (trajectory z t)) t
  scalar : ∀ z t, f (trajectory z t) = a
  trajectory_smooth : ∀ z, ContDiff ℝ ∞ (trajectory z)
  regular : ∀ z t, deriv (trajectory z) t ≠ 0
lemma exists_compact_regular_level_flow {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : IsPlanarRegularValue f a) (hc : IsCompact {z | f z = a}) :
    Nonempty (CompactRegularLevelFlow f a) := by
  obtain ⟨V,L,hV,hVc,hVL,ht,hne⟩ := exists_compact_level_tangent hf hc (fun z hz => ha z hz)
  have he (z : {z // f z = a}) : ∃ γ : ℝ → ℂ, γ 0 = z.val ∧ ∀ t, HasDerivAt γ (V (γ t)) t :=
    compact_vector_field_global_curve hV hVc z.val
  choose γ hγ0 hγ using he
  have hscalar (z : {z // f z = a}) (t : ℝ) : f (γ z t) = a := by
    calc
      f (γ z t) = f (γ z 0) := integral_curve_preserves_scalar hf ht (hγ z) t 0
      _ = a := by rw [hγ0]; exact z.property
  refine ⟨⟨V,L,hV,hVc,hVL,ht,γ,hγ0,hγ,hscalar,fun z => smooth_integral_curve hV (hγ z),?_⟩⟩
  intro z t
  rw [(hγ z t).deriv]
  exact hne _ (hscalar z t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularLevelFlowOrbit ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularLevelFlow.trajectory_shift {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (s t : ℝ) :
    F.trajectory ⟨F.trajectory x s,F.scalar x s⟩ t = F.trajectory x (t+s) := by
  have h := ODE_solution_unique_univ (v := fun _ : ℝ => F.field)
    (s := fun _ : ℝ => (univ : Set ℂ)) (t₀ := 0)
    (fun _ => F.lipschitz.lipschitzOnWith)
    (fun u => ⟨F.equation ⟨F.trajectory x s,F.scalar x s⟩ u,mem_univ _⟩)
    (fun u => ⟨(F.equation x (u+s)).comp_add_const u s,mem_univ _⟩)
    (by rw [F.initial,zero_add])
  exact congrFun h t
lemma CompactRegularLevelFlow.trajectory_shift_of_eq {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) {x y : {z // f z = a}} {s : ℝ}
    (hxy : F.trajectory x s = y.val) (t : ℝ) :
    F.trajectory y t = F.trajectory x (t+s) := by
  have hy : (⟨F.trajectory x s,F.scalar x s⟩ : {z // f z = a}) = y := Subtype.ext hxy
  simpa only [hy] using F.trajectory_shift x s t
lemma CompactRegularLevelFlow.range_eq_of_mem {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) {x y : {z // f z = a}}
    (hy : y.val ∈ range (F.trajectory x)) :
    range (F.trajectory y) = range (F.trajectory x) := by
  obtain ⟨s,hs⟩ := hy
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+s,(F.trajectory_shift_of_eq hs t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-s,?_⟩
    rw [F.trajectory_shift_of_eq hs,sub_add_cancel]
lemma CompactRegularLevelFlow.periodic_of_return {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) {p : ℝ}
    (hp : F.trajectory x p = x.val) : Periodic (F.trajectory x) p := by
  intro t
  exact (F.trajectory_shift_of_eq hp t).symm
lemma CompactRegularLevelFlow.orbits_eq_or_disjoint {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x y : {z // f z = a}) :
    range (F.trajectory x) = range (F.trajectory y) ∨
      Disjoint (range (F.trajectory x)) (range (F.trajectory y)) := by
  by_cases h : Disjoint (range (F.trajectory x)) (range (F.trajectory y))
  · exact Or.inr h
  · obtain ⟨z,hzx,hzy⟩ := Set.not_disjoint_iff.mp h
    let w : {z // f z = a} := ⟨z,by obtain ⟨t,rfl⟩ := hzx; exact F.scalar x t⟩
    have h1 : range (F.trajectory w) = range (F.trajectory x) := F.range_eq_of_mem hzx
    have h2 : range (F.trajectory w) = range (F.trajectory y) := F.range_eq_of_mem hzy
    exact Or.inl (h1.symm.trans h2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LevelFlowCoordinate ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma level_flow_coordinate_deriv_ne_zero {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (ht : F.trajectory x t ∈ e.source) (he : ∀ z, (e z).1 = f z)
    (hs : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    deriv (fun s => (e (F.trajectory x s)).2) t ≠ 0 := by
  let γ := F.trajectory x
  have hg : ContDiff ℝ ∞ (fun s => (e (γ s)).2) := (hs.comp (F.trajectory_smooth x)).snd
  have hfirst : (fun s => (e (γ s)).1) = (fun _ => a) := by
    funext s
    exact (he (γ s)).trans (F.scalar x s)
  have h1 : HasDerivAt (fun s => (e (γ s)).1) 0 t := by
    rw [hfirst]
    exact hasDerivAt_const t a
  intro hzero
  have h2 : HasDerivAt (fun s => (e (γ s)).2) 0 t := by
    rw [← hzero]
    exact (hg.differentiable (by simp) t).hasDerivAt
  have heγ : HasDerivAt (fun s => e (γ s)) (0 : ℝ × ℝ) t := h1.prodMk h2
  have hei := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source ht))).differentiableAt (by simp)
  have hd := hei.hasFDerivAt.comp_hasDerivAt t heγ
  have hfun : (e.symm ∘ fun s => e (γ s)) =ᶠ[𝓝 t] γ := by
    filter_upwards [((F.trajectory_smooth x).continuous.continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds ht)] with s hs
    exact e.left_inv hs
  have hz : HasDerivAt γ 0 t := by
    simpa only [map_zero] using hd.congr_of_eventuallyEq hfun.symm
  exact F.regular x t hz.deriv
lemma level_flow_coordinate_open_image {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (ht : F.trajectory x t ∈ e.source) (he : ∀ z, (e z).1 = f z)
    (hs : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    (fun s => (e (F.trajectory x s)).2) '' U ∈ 𝓝 ((e (F.trajectory x t)).2) := by
  have hg : ContDiff ℝ ∞ (fun s => (e (F.trajectory x s)).2) :=
    (hs.comp (F.trajectory_smooth x)).snd
  have hd := (hg.contDiffAt (x := t)).hasStrictDerivAt (by simp)
  rw [← hd.map_nhds_eq (level_flow_coordinate_deriv_ne_zero F x t e ht he hs hi)]
  exact Filter.mem_map_iff_exists_image.mpr ⟨U,hU,subset_refl _⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularLevelOpenOrbit ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def CompactRegularLevelFlow.levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (t : ℝ) : {z // f z = a} :=
  ⟨F.trajectory x t,F.scalar x t⟩
lemma CompactRegularLevelFlow.continuous_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) : Continuous (F.levelTrajectory x) :=
  (F.trajectory_smooth x).continuous.subtype_mk _
lemma CompactRegularLevelFlow.isOpenMap_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) : IsOpenMap (F.levelTrajectory x) := by
  intro B hB
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t,htB,rfl⟩
  obtain ⟨e,ht,he,hs,hi⟩ := exists_smooth_planar_level_chart hf (ha _ (F.scalar x t))
  let U : Set ℝ := (F.trajectory x) ⁻¹' e.source ∩ B
  have hU : U ∈ 𝓝 t := inter_mem
    ((F.trajectory_smooth x).continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht))
    (hB.mem_nhds htB)
  let J := (fun s => (e (F.trajectory x s)).2) '' U
  have hJ : J ∈ 𝓝 ((e (F.trajectory x t)).2) :=
    level_flow_coordinate_open_image F x t e ht he hs hi hU
  have hcont : Continuous (fun y : {z // f z = a} => (e y.val).2) :=
    (hs.continuous.comp continuous_subtype_val).snd
  have hsource : {y : {z // f z = a} | y.val ∈ e.source} ∈ 𝓝 (F.levelTrajectory x t) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht)
  filter_upwards [hsource,hcont.continuousAt.preimage_mem_nhds hJ] with y hyS hyJ
  obtain ⟨s,hsU,hsJ⟩ := hyJ
  have hsS : F.trajectory x s ∈ e.source := hsU.1
  have hp : e (F.trajectory x s) = e y.val := by
    apply Prod.ext
    · rw [he,he,F.scalar,y.property]
    · exact hsJ
  have hy : F.levelTrajectory x s = y := Subtype.ext (e.injOn hsS hyS hp)
  exact ⟨s,hsU.2,hy⟩
lemma CompactRegularLevelFlow.isOpen_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) : IsOpen (range (F.levelTrajectory x)) := by
  simpa only [image_univ] using F.isOpenMap_levelTrajectory hf ha x univ isOpen_univ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularLevelCompactOrbit ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularLevelFlow.mem_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x y : {z // f z = a}) :
    y ∈ range (F.levelTrajectory x) ↔ y.val ∈ range (F.trajectory x) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,Subtype.ext ht⟩
lemma CompactRegularLevelFlow.level_orbits_eq_or_disjoint {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x y : {z // f z = a}) :
    range (F.levelTrajectory x) = range (F.levelTrajectory y) ∨
      Disjoint (range (F.levelTrajectory x)) (range (F.levelTrajectory y)) := by
  rcases F.orbits_eq_or_disjoint x y with he | hd
  · left
    ext z
    rw [F.mem_range_levelTrajectory,F.mem_range_levelTrajectory,he]
  · right
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    exact Set.disjoint_left.mp hd ((F.mem_range_levelTrajectory x z).mp hzx)
      ((F.mem_range_levelTrajectory y z).mp hzy)
lemma CompactRegularLevelFlow.isClopen_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) : IsClopen (range (F.levelTrajectory x)) := by
  refine ⟨isOpen_compl_iff.mp ?_,F.isOpen_range_levelTrajectory hf ha x⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyself : y ∈ range (F.levelTrajectory y) := ⟨0,Subtype.ext (F.initial y)⟩
  have hdis : Disjoint (range (F.levelTrajectory x)) (range (F.levelTrajectory y)) := by
    rcases F.level_orbits_eq_or_disjoint x y with he | hd
    · exact (hy (he ▸ hyself)).elim
    · exact hd
  exact Filter.mem_of_superset ((F.isOpen_range_levelTrajectory hf ha y).mem_nhds hyself)
    (fun z hz hx => Set.disjoint_left.mp hdis hx hz)
lemma CompactRegularLevelFlow.compact_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    IsCompact (range (F.levelTrajectory x)) := by
  let : CompactSpace {z // f z = a} := isCompact_iff_compactSpace.mp hc
  exact (F.isClopen_range_levelTrajectory hf ha x).isClosed.isCompact
lemma CompactRegularLevelFlow.not_injective_trajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ¬ Injective (F.trajectory x) := by
  intro hi
  have hi' : Injective (F.levelTrajectory x) := fun s t h => hi (congrArg Subtype.val h)
  have he := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (F.continuous_levelTrajectory x) hi' (F.isOpenMap_levelTrajectory hf ha x)
  have hk : IsCompact (univ : Set ℝ) := he.isEmbedding.isCompact_iff.mpr (by
    simpa only [image_univ] using F.compact_range_levelTrajectory hf ha hc x)
  exact noncompact_univ ℝ hk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularLevelReturn ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularLevelFlow.return_of_collision {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) {s t : ℝ}
    (hst : F.trajectory x s = F.trajectory x t) :
    F.trajectory x (t-s) = x.val := by
  have h := ODE_solution_unique_univ (v := fun _ : ℝ => F.field)
    (s := fun _ : ℝ => (univ : Set ℂ)) (t₀ := 0)
    (fun _ => F.lipschitz.lipschitzOnWith)
    (fun u => ⟨(F.equation x (u+s)).comp_add_const u s,mem_univ _⟩)
    (fun u => ⟨(F.equation x (u+t)).comp_add_const u t,mem_univ _⟩)
    (by simpa only [zero_add] using hst)
  have he := congrFun h (-s)
  simpa only [neg_add_cancel,neg_add_eq_sub,F.initial] using he.symm
lemma CompactRegularLevelFlow.exists_positive_period {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ p > 0, Periodic (F.trajectory x) p := by
  obtain ⟨s,t,hst,hne⟩ := not_injective_iff.mp (F.not_injective_trajectory hf ha hc x)
  have hp := F.periodic_of_return x (F.return_of_collision x hst)
  have hne' : t-s ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · exact ⟨-(t-s),neg_pos.mpr hneg,hp.neg⟩
  · exact ⟨t-s,hpos,hp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularLevelLeastPeriod ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def CompactRegularLevelFlow.returnSubgroup {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) : AddSubgroup ℝ where
  carrier := {t | F.trajectory x t = x.val}
  zero_mem' := F.initial x
  add_mem' := by
    intro s t hs ht
    exact ((F.periodic_of_return x ht) s).trans hs
  neg_mem' := by
    intro t ht
    change F.trajectory x (-t) = x.val
    simpa only [zero_add] using ((F.periodic_of_return x ht).neg 0).trans (F.initial x)
lemma CompactRegularLevelFlow.returnSubgroup_closed {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) :
    IsClosed (F.returnSubgroup x : Set ℝ) :=
  isClosed_eq (F.trajectory_smooth x).continuous continuous_const
lemma CompactRegularLevelFlow.returnSubgroup_not_dense {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) :
    ¬ Dense (F.returnSubgroup x : Set ℝ) := by
  intro hd
  have he : (F.returnSubgroup x : Set ℝ) = univ :=
    (F.returnSubgroup_closed x).closure_eq.symm.trans hd.closure_eq
  have hc : F.trajectory x = fun _ => x.val := by
    funext t
    have ht : t ∈ (F.returnSubgroup x : Set ℝ) := he.symm ▸ mem_univ t
    exact ht
  exact F.regular x 0 (by rw [hc]; simp)
lemma CompactRegularLevelFlow.exists_least_positive_period {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ p : ℝ, IsLeast {t | F.trajectory x t = x.val ∧ 0 < t} p := by
  have hb : F.returnSubgroup x ≠ ⊥ := by
    obtain ⟨p,hp,hper⟩ := F.exists_positive_period hf ha hc x
    intro he
    have hm : p ∈ F.returnSubgroup x := by
      change F.trajectory x p = x.val
      simpa only [zero_add] using (hper 0).trans (F.initial x)
    have hz : p = 0 := by simpa only [he, AddSubgroup.mem_bot] using hm
    exact hp.ne' hz
  by_contra hn
  exact F.returnSubgroup_not_dense x
    ((F.returnSubgroup x).dense_of_no_min hb hn)
lemma CompactRegularLevelFlow.injOn_fundamental_interval {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) {p : ℝ}
    (hp : IsLeast {t | F.trajectory x t = x.val ∧ 0 < t} p) :
    InjOn (F.trajectory x) (Ico 0 p) := by
  intro s hs t ht hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hret := F.return_of_collision x hst
    have hle := hp.2 ⟨hret,sub_pos.mpr hlt⟩
    linarith [hs.1, ht.2]
  · have hret := F.return_of_collision x hst.symm
    have hle := hp.2 ⟨hret,sub_pos.mpr hlt⟩
    linarith [ht.1, hs.2]
lemma CompactRegularLevelFlow.range_levelTrajectory_eq_component {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) :
    range (F.levelTrajectory x) = connectedComponent x := by
  have hx : x ∈ range (F.levelTrajectory x) := ⟨0,Subtype.ext (F.initial x)⟩
  exact Subset.antisymm
    ((isPreconnected_range (F.continuous_levelTrajectory x)).subset_connectedComponent hx)
    ((F.isClopen_range_levelTrajectory hf ha x).connectedComponent_subset hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedArgumentBasic ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def normalizedArgument (z : ℂ) : UnitAddCircle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z : Real.Angle)
theorem normalizedArgument_eq (z : ℂ) :
    normalizedArgument z = (Complex.arg z / (2 * Real.pi) : ℝ) := by
  change ((Complex.arg z * ((2 * Real.pi)⁻¹ * 1) : ℝ) : UnitAddCircle) = _
  congr 1
  simp only [mul_one, div_eq_mul_inv]
theorem continuousAt_normalizedArgument {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt normalizedArgument z :=
  ((AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).continuous.continuousAt).comp
    (Complex.continuousAt_arg_coe_angle hz)
theorem normalizedArgument_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    normalizedArgument (z * w) = normalizedArgument z + normalizedArgument w := by
  let e : Real.Angle ≃+ UnitAddCircle :=
    AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  change e (Complex.arg (z * w) : Real.Angle) = e (Complex.arg z) + e (Complex.arg w)
  rw [Complex.arg_mul_coe_angle hz hw]
  exact e.map_add _ _
theorem normalizedArgument_neg {z : ℂ} (hz : z ≠ 0) :
    normalizedArgument (-z) = normalizedArgument z + (1 / 2 : ℝ) := by
  let e : Real.Angle ≃+ UnitAddCircle :=
    AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  change e (Complex.arg (-z) : Real.Angle) = e (Complex.arg z) + _
  rw [Complex.arg_neg_coe_angle hz, e.map_add]
  congr 1
  change ((Real.pi * ((2 * Real.pi)⁻¹ * 1) : ℝ) : UnitAddCircle) = _
  congr 1
  field_simp
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalArgumentBranch ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 public def localArgumentBranch (a w : ℂ) : ℝ :=
  (Complex.log (w/a)).im / (2*Real.pi) + Complex.arg a / (2*Real.pi)
lemma localArgumentBranch_projects {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    (localArgumentBranch a w : UnitAddCircle) = normalizedArgument w := by
  unfold localArgumentBranch
  rw [Complex.log_im, AddCircle.coe_add, ← normalizedArgument_eq,
    ← normalizedArgument_eq, ← normalizedArgument_mul (div_ne_zero hw ha) ha]
  rw [div_mul_cancel₀ _ ha]
lemma localArgumentBranch_smooth {a : ℂ} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ (localArgumentBranch a) a := by
  have hsl : a/a ∈ Complex.slitPlane := by simpa only [div_self ha] using Complex.one_mem_slitPlane
  have hv : ContDiffAt ℝ ∞ (fun w : ℂ => w/a) a := contDiffAt_id.div_const a
  have hh : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w/a)) a :=
    ((Complex.contDiffAt_log hsl).restrict_scalars ℝ).comp (f := fun w : ℂ => w/a) a hv
  exact ((Complex.imCLM.contDiff.contDiffAt.comp a hh).div_const _).add contDiffAt_const
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PeriodicCircleDescent ===
section
open Set Function Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma toCircle_normalizedArgument (z : Circle) :
    AddCircle.toCircle (normalizedArgument (z : ℂ)) = z := by
  rw [normalizedArgument_eq, AddCircle.toCircle_apply_mk]
  have he : 2 * Real.pi / (1 : ℝ) * (Complex.arg (z : ℂ) / (2*Real.pi)) =
      Complex.arg (z : ℂ) := by field_simp
  rw [he, Circle.exp_arg]
lemma normalizedArgument_circleExp (t : ℝ) :
    normalizedArgument (Circle.exp (2*Real.pi*t) : ℂ) = (t : UnitAddCircle) := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_normalizedArgument, AddCircle.toCircle_apply_mk, div_one]
lemma normalizedArgument_injective_circle :
    Injective (fun z : Circle => normalizedArgument (z : ℂ)) := by
  intro z w h
  have he := congrArg AddCircle.toCircle h
  simpa only [toCircle_normalizedArgument] using he
public def periodicCircleDescent {γ : ℝ → ℂ} (hγ : Periodic γ 1) (z : Circle) : ℂ :=
  hγ.lift (normalizedArgument (z : ℂ))
lemma periodicCircleDescent_exp {γ : ℝ → ℂ} (hγ : Periodic γ 1) (t : ℝ) :
    periodicCircleDescent hγ (Circle.exp (2*Real.pi*t)) = γ t := by
  rw [periodicCircleDescent, normalizedArgument_circleExp, hγ.lift_coe]
lemma periodicCircleDescent_smooth {γ : ℝ → ℂ} (hγ : Periodic γ 1)
    (hs : ContDiff ℝ ∞ γ) : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (periodicCircleDescent hγ) := by
  let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by norm_num⟩
  have hcoe : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  intro z
  let u : ℂ → ℂ := γ ∘ localArgumentBranch (z : ℂ)
  have hu : ContDiffAt ℝ ∞ u (z : ℂ) :=
    hs.contDiffAt.comp _ (localArgumentBranch_smooth z.coe_ne_zero)
  have he : periodicCircleDescent hγ =ᶠ[𝓝 z] (fun w : Circle => u (w : ℂ)) := by
    filter_upwards [] with w
    dsimp [periodicCircleDescent, u, Function.comp_def]
    rw [← localArgumentBranch_projects z.coe_ne_zero w.coe_ne_zero, hγ.lift_coe]
  exact (hu.contMDiffAt.comp z hcoe.contMDiffAt).congr_of_eventuallyEq he
lemma periodicCircleDescent_injective {γ : ℝ → ℂ} (hγ : Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) : Injective (periodicCircleDescent hγ) := by
  intro z w he
  let r := AddCircle.equivIco 1 0 (normalizedArgument (z : ℂ))
  let s := AddCircle.equivIco 1 0 (normalizedArgument (w : ℂ))
  have hr : (r.val : UnitAddCircle) = normalizedArgument (z : ℂ) := AddCircle.coe_equivIco
  have hs : (s.val : UnitAddCircle) = normalizedArgument (w : ℂ) := AddCircle.coe_equivIco
  have he' : γ r.val = γ s.val := by
    simpa only [periodicCircleDescent, ← hr, ← hs, hγ.lift_coe] using he
  have hrs := hi (by simpa only [zero_add] using r.property)
    (by simpa only [zero_add] using s.property) he'
  exact normalizedArgument_injective_circle
    (hr.symm.trans ((congrArg (fun t : ℝ => (t : UnitAddCircle)) hrs).trans hs))
lemma periodicCircleDescent_range {γ : ℝ → ℂ} (hγ : Periodic γ 1) :
    range (periodicCircleDescent hγ) = range γ := by
  apply Subset.antisymm
  · rintro y ⟨z,rfl⟩
    let r := AddCircle.equivIco 1 0 (normalizedArgument (z : ℂ))
    refine ⟨r.val,?_⟩
    have hr : (r.val : UnitAddCircle) = normalizedArgument (z : ℂ) := AddCircle.coe_equivIco
    rw [periodicCircleDescent, ← hr, hγ.lift_coe]
  · rintro y ⟨t,rfl⟩
    exact ⟨Circle.exp (2*Real.pi*t),periodicCircleDescent_exp hγ t⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularLevelPeriodicParametrization ===
section
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularLevelFlow.exists_regular_period_one {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ σ : ℝ → ℂ, ContDiff ℝ ∞ σ ∧ Periodic σ 1 ∧ InjOn σ (Ico 0 1) ∧
      (∀ t, deriv σ t ≠ 0) ∧ range σ = Subtype.val '' connectedComponent x := by
  obtain ⟨p,hp⟩ := F.exists_least_positive_period hf ha hc x
  have hp0 : 0 < p := hp.1.2
  have hper := F.periodic_of_return x hp.1.1
  let σ : ℝ → ℂ := fun t => F.trajectory x (p*t)
  have hσ : ContDiff ℝ ∞ σ := (F.trajectory_smooth x).comp (contDiff_const.mul contDiff_id)
  refine ⟨σ,hσ,?_,?_,?_,?_⟩
  · intro t
    dsimp [σ]
    convert hper (p*t) using 1
    congr 1
    ring
  · intro s hs t ht hst
    have he := F.injOn_fundamental_interval x hp
      (show p*s ∈ Ico 0 p from ⟨mul_nonneg hp0.le hs.1, mul_lt_of_lt_one_right hp0 hs.2⟩)
      (show p*t ∈ Ico 0 p from ⟨mul_nonneg hp0.le ht.1, mul_lt_of_lt_one_right hp0 ht.2⟩) hst
    exact (mul_left_cancel₀ hp0.ne' he)
  · intro t
    have hm : HasDerivAt (fun u : ℝ => p*u) p t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul p
    have hd : HasDerivAt σ (p • F.field (F.trajectory x (p*t))) t :=
      (F.equation x (p*t)).scomp t hm
    rw [hd.deriv]
    apply smul_ne_zero hp0.ne'
    simpa only [(F.equation x (p*t)).deriv] using F.regular x (p*t)
  · have hr : range σ = range (F.trajectory x) := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨p*t,rfl⟩
      · rintro ⟨t,rfl⟩
        refine ⟨t/p,?_⟩
        dsimp [σ]
        rw [mul_div_cancel₀ _ hp0.ne']
    rw [hr, ← F.range_levelTrajectory_eq_component hf ha x]
    exact (range_comp Subtype.val (F.levelTrajectory x))
lemma exists_smooth_circle_of_compact_regular_level {f : ℂ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ g : Circle → ℂ, ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ g ∧ Topology.IsEmbedding g ∧
      range g = Subtype.val '' connectedComponent x := by
  obtain ⟨F⟩ := exists_compact_regular_level_flow hf ha hc
  obtain ⟨σ,hs,hp,hi,_,hr⟩ := F.exists_regular_period_one hf ha hc x
  refine ⟨periodicCircleDescent hp,periodicCircleDescent_smooth hp hs,?_,?_⟩
  · exact ((periodicCircleDescent_smooth hp hs).continuous.isClosedEmbedding
      (periodicCircleDescent_injective hp hi)).isEmbedding
  · exact (periodicCircleDescent_range hp).trans hr
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactRegularLevelContours ===
section
open Set Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma compact_regular_level_circle_contours {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hc : IsCompact {z | f z = t}) :
    Finite (ConnectedComponents {z // f z = t}) ∧
      ∃ γ : ConnectedComponents {z // f z = t} → Circle → ℂ,
        (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ c) ∧ Topology.IsEmbedding (γ c)) ∧
        Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
        (⋃ c, range (γ c)) = {z | f z = t} := by
  classical
  let M := {z : ℂ // f z = t}
  let x (c : ConnectedComponents M) : M :=
    Classical.choose (ConnectedComponents.surjective_coe c)
  have hx (c : ConnectedComponents M) : ConnectedComponents.mk (x c) = c :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  have hex (c : ConnectedComponents M) := exists_smooth_circle_of_compact_regular_level hf ht hc (x c)
  choose γ hγ using hex
  have hm (c : ConnectedComponents M) {z : ℂ} (hz : z ∈ range (γ c)) :
      ∃ w : M, w.val = z ∧ ConnectedComponents.mk w = c := by
    rw [hγ c |>.2.2] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,rfl,(ConnectedComponents.coe_eq_coe'.mpr hw).trans (hx c)⟩
  refine ⟨finite_connectedComponents_regularLevel hf ht hc,γ,fun c => ⟨(hγ c).1, (hγ c).2.1⟩,?_,?_⟩
  · intro c d hcd
    apply Set.disjoint_left.mpr
    intro z hzc hzd
    obtain ⟨u,hu,huc⟩ := hm c hzc
    obtain ⟨v,hv,hvd⟩ := hm d hzd
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    exact hcd (huc.symm.trans (huv ▸ hvd))
  · ext z
    constructor
    · intro hz
      obtain ⟨c,hzc⟩ := mem_iUnion.mp hz
      obtain ⟨w,rfl,_⟩ := hm c hzc
      exact w.property
    · intro hz
      let w : M := ⟨z,hz⟩
      let c := ConnectedComponents.mk w
      apply mem_iUnion.mpr
      refine ⟨c,?_⟩
      rw [(hγ c).2.2]
      refine ⟨w,?_,rfl⟩
      apply ConnectedComponents.coe_eq_coe'.mp
      exact (hx c).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanContours ===
section
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
public def CompactOneManifoldClassification : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℝ M],
    IsManifold (𝓘(ℝ)) ∞ M → CompactSpace M → ConnectedSpace M →
    Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓘(ℝ)⟯ M)
public def PlanarSchoenflies : Prop :=
  ∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z
private def componentOpen (M : Type) [TopologicalSpace M] [LocallyConnectedSpace M]
    (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa only [connectedComponents_preimage_singleton] using
      (isOpen_connectedComponent (x := x))⟩
private theorem componentOpen_connectedSpace (M : Type) [TopologicalSpace M]
    [LocallyConnectedSpace M] (c : ConnectedComponents M) :
    ConnectedSpace (componentOpen M c) := by
  apply isConnected_iff_connectedSpace.mp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  simpa only [connectedComponents_preimage_singleton] using
    (isConnected_connectedComponent (x := x))
private theorem componentOpen_compactSpace (M : Type) [TopologicalSpace M]
    [LocallyConnectedSpace M] [CompactSpace M] (c : ConnectedComponents M) :
    CompactSpace (componentOpen M c) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsClosed (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  simpa only [connectedComponents_preimage_singleton] using
    (isClosed_connectedComponent (x := x))
theorem finite_smooth_circle_contours_of_regularLevel
    (legacyClassification : CompactOneManifoldClassification) {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hc : IsCompact {z | f z = t}) :
    Finite (ConnectedComponents {z // f z = t}) ∧
      ∃ γ : ConnectedComponents {z // f z = t} → Circle → ℂ,
        (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ c) ∧ Topology.IsEmbedding (γ c)) ∧
        Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
        (⋃ c, range (γ c)) = {z | f z = t} := by
  classical
  let M := {z // f z = t}
  let : ChartedSpace ℝ M := regularLevelChartedSpace hf ht
  let : IsManifold (𝓘(ℝ)) ∞ M := regularLevel_isManifold hf ht
  let : LocallyConnectedSpace M := regularLevel_locallyConnectedSpace hf ht
  let : CompactSpace M := isCompact_iff_compactSpace.mp hc
  let V := componentOpen M
  have hd (c : ConnectedComponents M) : Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓘(ℝ)⟯ V c) := by
    exact legacyClassification (V c) inferInstance (componentOpen_compactSpace M c)
      (componentOpen_connectedSpace M c)
  let d (c : ConnectedComponents M) := Classical.choice (hd c)
  let γ (c : ConnectedComponents M) (z : Circle) : ℂ := ((d c z).val : ℂ)
  refine ⟨finite_connectedComponents_regularLevel hf ht hc, γ, ?_, ?_, ?_⟩
  · intro c
    constructor
    · exact (regularLevel_subtype_contMDiff hf ht).comp
        (contMDiff_subtype_val.comp (d c).contMDiff)
    · exact Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp (d c).toHomeomorph.isEmbedding)
  · intro c₁ c₂ hne
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : (d c₁ x).val = (d c₂ y).val := Subtype.ext (hx.trans hy.symm)
    have heq := congrArg ConnectedComponents.mk hxy
    have hx' : ConnectedComponents.mk (d c₁ x).val = c₁ := (d c₁ x).property
    have hy' : ConnectedComponents.mk (d c₂ y).val = c₂ := (d c₂ y).property
    exact hne (hx'.symm.trans (heq.trans hy'))
  · ext z
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, x, rfl⟩
      exact (d c x).val.property
    · intro hz
      let w : M := ⟨z, hz⟩
      let c := ConnectedComponents.mk w
      have hw : w ∈ V c := rfl
      obtain ⟨x, hx⟩ := (d c).surjective ⟨w, hw⟩
      apply Set.mem_iUnion.mpr
      refine ⟨c, x, ?_⟩
      exact congrArg (fun q : V c => (q.val : ℂ)) hx
theorem exists_filled_disk_of_circle (hschoenflies : PlanarSchoenflies)
    (γ : Circle → ℂ) (hγ : Continuous γ) (hinj : Injective γ) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      frontier U = range γ ∧
      Nonempty ((Metric.closedBall (0 : ℂ) 1) ≃ₜ closure U) := by
  obtain ⟨H, hH⟩ := hschoenflies γ hγ hinj
  let U := H '' Metric.ball (0 : ℂ) 1
  have hcl : closure U = H '' Metric.closedBall (0 : ℂ) 1 := by
    dsimp only [U]
    rw [← H.image_closure, closure_ball _ one_ne_zero]
  have hsphere : H '' Metric.sphere (0 : ℂ) 1 = range γ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hH ⟨z, hz⟩).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, hH z⟩
  refine ⟨U, H.isOpenMap _ Metric.isOpen_ball,
    (Metric.isConnected_ball zero_lt_one).image H H.continuous.continuousOn, ?_, ?_, ?_⟩
  · rw [hcl]
    exact (isCompact_closedBall (0 : ℂ) 1).image H.continuous
  · dsimp only [U]
    rw [← H.image_frontier, frontier_ball _ one_ne_zero, hsphere]
  · exact ⟨(H.image _).trans (Homeomorph.setCongr hcl.symm)⟩
theorem exists_finite_contours_isolating_obstacle
    (hsard : SmoothPlanarSard) {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ),
      Finite (ConnectedComponents {z // f z = t}) ∧
      ContDiff ℝ ∞ f ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ V ∧
      closure {z | t < f z} ∩ F = A ∧
      (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ c) ∧
        Topology.IsEmbedding (γ c) ∧ Disjoint (range (γ c)) F) ∧
      Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
      (⋃ c, range (γ c)) = {z | f z = t} := by
  obtain ⟨f, t, hf, ht, hopen, hAU, hc, hclV, hclF, hlevel, hregular, hdisj, _⟩ :=
    exists_regular_superlevel_isolating_obstacle hsard hA hAF hFA hV hAV
  obtain ⟨hfinite, γ, hγ, hpair, hcover⟩ :=
    compact_regular_level_circle_contours hf hregular hlevel
  refine ⟨f, t, γ, hfinite, hf, ht, hopen, hAU, hc, hclV, hclF, ?_, hpair, hcover⟩
  intro c
  refine ⟨(hγ c).1, (hγ c).2, hdisj.mono_left ?_⟩
  rw [← hcover]
  exact Set.subset_iUnion_of_subset c subset_rfl
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.OuterContours ===
section
open Set Filter Function
open scoped Topology
namespace CircleDomainRigidity
public def jordanInterior (H : ℂ ≃ₜ ℂ) : Set ℂ := H '' Metric.ball (0 : ℂ) 1
theorem jordanInterior_isOpen (H : ℂ ≃ₜ ℂ) : IsOpen (jordanInterior H) :=
  H.isOpenMap _ Metric.isOpen_ball
theorem closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (jordanInterior H) = H '' Metric.closedBall (0 : ℂ) 1 := by
  rw [jordanInterior, ← H.image_closure, closure_ball _ one_ne_zero]
theorem isCompact_closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsCompact (closure (jordanInterior H)) := by
  rw [closure_jordanInterior]
  exact (isCompact_closedBall (0 : ℂ) 1).image H.continuous
theorem interior_closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    interior (closure (jordanInterior H)) = jordanInterior H := by
  rw [closure_jordanInterior, ← H.image_interior, interior_closedBall _ one_ne_zero]
  rfl
theorem frontier_jordanInterior (H : ℂ ≃ₜ ℂ) :
    frontier (jordanInterior H) = H '' Metric.sphere (0 : ℂ) 1 := by
  rw [jordanInterior, ← H.image_frontier, frontier_ball _ one_ne_zero]
theorem isConnected_jordanInterior (H : ℂ ≃ₜ ℂ) : IsConnected (jordanInterior H) :=
  (Metric.isConnected_ball zero_lt_one).image H H.continuous.continuousOn
private theorem planar_unit_sphere_connected : IsConnected (Metric.sphere (0 : ℂ) 1) :=
  isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
theorem isConnected_frontier_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected (frontier (jordanInterior H)) := by
  rw [frontier_jordanInterior]
  exact planar_unit_sphere_connected.image H H.continuous.continuousOn
private theorem planar_unit_exterior_connected :
    IsConnected (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have heq : g '' (Metric.sphere (0 : ℂ) 1 ×ˢ Ioi (1 : ℝ)) =
      (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hr0 : 0 < r := zero_lt_one.trans hr
      simpa [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hw'] using hr
    · intro hz
      have hz' : 1 < ‖z‖ := by simpa using hz
      have hn : ‖z‖ ≠ 0 := (zero_lt_one.trans hz').ne'
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz'⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [hn]
      · simp [g, hn]
  rw [← heq]
  exact (planar_unit_sphere_connected.prod isConnected_Ioi).image g hg.continuousOn
theorem isConnected_exterior_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected (closure (jordanInterior H))ᶜ := by
  rw [closure_jordanInterior, ← H.image_compl]
  exact planar_unit_exterior_connected.image H H.continuous.continuousOn
private theorem subset_inside_or_exterior {S U : Set ℂ} (hU : IsOpen U)
    (hS : IsPreconnected S) (hdisj : Disjoint S (frontier U)) :
    S ⊆ U ∨ S ⊆ (closure U)ᶜ := by
  apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
  · intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hzcl
      apply Set.disjoint_left.mp hdisj hz
      rw [frontier, hU.interior_eq]
      exact ⟨hzcl, hzU⟩
private theorem exterior_not_bounded {U : Set ℂ} (hU : Bornology.IsBounded U) :
    ¬ Bornology.IsBounded Uᶜ := by
  intro hUc
  apply NormedSpace.unbounded_univ ℝ ℂ
  simpa only [union_compl_self] using hU.union hUc
private theorem closed_fill_subset_of_frontier_subset {U V : Set ℂ}
    (hU : IsOpen U) (_hV : IsOpen V)
    (hVregular : interior (closure V) = V)
    (hUcompact : IsCompact (closure U)) (hVcompact : IsCompact (closure V))
    (hVexterior : IsPreconnected (closure V)ᶜ)
    (hfront : frontier U ⊆ V) : closure U ⊆ V := by
  have hdisj : Disjoint (closure V)ᶜ (frontier U) :=
    Set.disjoint_left.mpr (fun z hz hz' => hz (subset_closure (hfront hz')))
  have hext : (closure V)ᶜ ⊆ (closure U)ᶜ := by
    rcases subset_inside_or_exterior hU hVexterior hdisj with h | h
    · exact False.elim (exterior_not_bounded hVcompact.isBounded
        ((hUcompact.isBounded.subset subset_closure).subset h))
    · exact h
  have hcl : closure U ⊆ closure V := compl_subset_compl.mp hext
  have hUV : U ⊆ V := by
    calc
      U = interior U := hU.interior_eq.symm
      _ ⊆ interior (closure V) := interior_mono (subset_closure.trans hcl)
      _ = V := hVregular
  rw [closure_eq_self_union_frontier]
  exact union_subset hUV hfront
theorem closed_jordanInterior_subset_of_frontier_subset (H K : ℂ ≃ₜ ℂ)
    (hfront : frontier (jordanInterior H) ⊆ jordanInterior K) :
    closure (jordanInterior H) ⊆ jordanInterior K :=
  closed_fill_subset_of_frontier_subset (jordanInterior_isOpen H) (jordanInterior_isOpen K)
    (interior_closure_jordanInterior K) (isCompact_closure_jordanInterior H)
    (isCompact_closure_jordanInterior K)
    (isConnected_exterior_jordanInterior K).isPreconnected hfront
private theorem disjoint_or_nested_closed_fills {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hVregular : interior (closure V) = V)
    (hUcompact : IsCompact (closure U)) (hVcompact : IsCompact (closure V))
    (hUfront : IsPreconnected (frontier U)) (hVconn : IsPreconnected V)
    (hVext : IsPreconnected (closure V)ᶜ)
    (hdisj : Disjoint (frontier U) (frontier V)) :
    Disjoint (closure U) (closure V) ∨ closure U ⊆ V ∨ closure V ⊆ U := by
  rcases subset_inside_or_exterior hV hUfront hdisj with hfront | hfront
  · exact Or.inr (Or.inl (closed_fill_subset_of_frontier_subset hU hV hVregular
      hUcompact hVcompact hVext hfront))
  · have hd : Disjoint V (frontier U) := Set.disjoint_left.mpr (fun z hz hz' =>
      hfront hz' (subset_closure hz))
    rcases subset_inside_or_exterior hU hVconn hd with hVU | hVout
    · right; right
      intro z hz
      have hzclU := closure_mono hVU hz
      by_contra hzU
      have hzfront : z ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hzclU, hzU⟩
      exact hfront hzfront hz
    · left
      have hVclout : closure V ⊆ Uᶜ := by
        apply closure_minimal _ hU.isClosed_compl
        intro z hz hzU
        exact hVout hz (subset_closure hzU)
      apply Set.disjoint_left.mpr
      intro z hzU hzV
      have hnotU := hVclout hzV
      have hzfront : z ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hzU, hnotU⟩
      exact hfront hzfront hzV
theorem disjoint_or_nested_jordanInteriors (H K : ℂ ≃ₜ ℂ)
    (hdisj : Disjoint (frontier (jordanInterior H)) (frontier (jordanInterior K))) :
    Disjoint (closure (jordanInterior H)) (closure (jordanInterior K)) ∨
      closure (jordanInterior H) ⊆ jordanInterior K ∨
      closure (jordanInterior K) ⊆ jordanInterior H :=
  disjoint_or_nested_closed_fills (jordanInterior_isOpen H) (jordanInterior_isOpen K)
    (interior_closure_jordanInterior K) (isCompact_closure_jordanInterior H)
    (isCompact_closure_jordanInterior K) (isConnected_frontier_jordanInterior H).isPreconnected
    (isConnected_jordanInterior K).isPreconnected
    (isConnected_exterior_jordanInterior K).isPreconnected hdisj
theorem exists_outer_jordanInteriors {ι : Type*} [Finite ι]
    (H : ι → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j))))) :
    ∃ s : Set ι, s.Finite ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i, ∃ j ∈ s, closure (jordanInterior (H i)) ⊆ closure (jordanInterior (H j))) ∧
      (⋃ i ∈ s, closure (jordanInterior (H i))) = ⋃ i, closure (jordanInterior (H i)) := by
  classical
  let C : ι → Set ℂ := fun i => closure (jordanInterior (H i))
  let s : Set ι := {i | ∀ j, C i ⊆ C j → C j ⊆ C i}
  have hdom (i : ι) : ∃ j ∈ s, C i ⊆ C j := by
    obtain ⟨D, hiD, hD⟩ := (Set.finite_range C).exists_le_maximal (Set.mem_range_self i)
    obtain ⟨j, rfl⟩ := hD.1
    exact ⟨j, fun k hk => hD.2 (Set.mem_range_self k) hk, hiD⟩
  refine ⟨s, s.toFinite, ?_, hdom, ?_⟩
  · intro i hi j hj hij
    rcases disjoint_or_nested_jordanInteriors (H i) (H j) (hdisj hij) with h | h | h
    · exact h
    · have hji : C j ⊆ C i := hi j (h.trans subset_closure)
      have hbad : C j ⊆ jordanInterior (H j) := hji.trans h
      obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H j)).nonempty
      have hz' := hbad (frontier_subset_closure hz)
      have hn : z ∉ jordanInterior (H j) := by
        simpa [frontier, (jordanInterior_isOpen (H j)).interior_eq] using hz.2
      exact (hn hz').elim
    · have hij' : C i ⊆ C j := hj i (h.trans subset_closure)
      have hbad : C i ⊆ jordanInterior (H i) := hij'.trans h
      obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H i)).nonempty
      have hz' := hbad (frontier_subset_closure hz)
      have hn : z ∉ jordanInterior (H i) := by
        simpa [frontier, (jordanInterior_isOpen (H i)).interior_eq] using hz.2
      exact (hn hz').elim
  · apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun i _ => Set.subset_iUnion_of_subset i subset_rfl
    · intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      obtain ⟨j, hj, hij⟩ := hdom i
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hij hi⟩⟩
theorem exists_outer_jordanInteriors_in_container {ι : Type*} [Finite ι]
    (H : ι → ℂ ≃ₜ ℂ) (K : ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))))
    (hinside : ∀ i, frontier (jordanInterior (H i)) ⊆ jordanInterior K) :
    ∃ s : Set ι, s.Finite ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i, ∃ j ∈ s, closure (jordanInterior (H i)) ⊆ closure (jordanInterior (H j))) ∧
      ∀ i ∈ s, closure (jordanInterior (H i)) ⊆ jordanInterior K := by
  obtain ⟨s, hs, hpair, hdom, _⟩ := exists_outer_jordanInteriors H hdisj
  exact ⟨s, hs, hpair, hdom, fun i _ =>
    closed_jordanInterior_subset_of_frontier_subset (H i) K (hinside i)⟩
theorem frontier_jordanInterior_eq_circle_range (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ)
    (hH : ∀ z : Circle, H (z : ℂ) = γ z) :
    frontier (jordanInterior H) = range γ := by
  rw [frontier_jordanInterior]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hH ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.property, hH z⟩
theorem exists_outer_circle_fills_in_container {ι : Type*} [Finite ι]
    (hschoenflies : PlanarSchoenflies) (γ : ι → Circle → ℂ)
    (hγ : ∀ i, Continuous (γ i)) (hinj : ∀ i, Injective (γ i))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (K : ℂ ≃ₜ ℂ) (hinside : ∀ i, range (γ i) ⊆ jordanInterior K) :
    ∃ (H : ι → ℂ ≃ₜ ℂ) (s : Set ι), s.Finite ∧
      (∀ i, frontier (jordanInterior (H i)) = range (γ i)) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i, ∃ j ∈ s, closure (jordanInterior (H i)) ⊆ closure (jordanInterior (H j))) ∧
      ∀ i ∈ s, closure (jordanInterior (H i)) ⊆ jordanInterior K := by
  classical
  choose H hH using fun i => hschoenflies (γ i) (hγ i) (hinj i)
  have hfront i := frontier_jordanInterior_eq_circle_range (H i) (γ i) (hH i)
  have hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    simpa only [hfront] using hdisj hij
  have hc i : frontier (jordanInterior (H i)) ⊆ jordanInterior K := by
    rw [hfront]
    exact hinside i
  obtain ⟨s, hs, hp, hd, hc⟩ := exists_outer_jordanInteriors_in_container H K hpair hc
  exact ⟨H, s, hs, hfront, hp, hd, hc⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.InactiveCollars ===
section
open Set Filter Metric
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
public def shiftedLattice (h θ : ℝ) : Set ℝ := Set.range (fun k : ℤ => θ + h * k)
theorem isClosed_shiftedLattice {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    IsClosed (shiftedLattice h θ) := by
  let : Fact (0 < h) := ⟨hh⟩
  have heq : shiftedLattice h θ =
      ((↑) : ℝ → AddCircle h) ⁻¹' {(θ : AddCircle h)} := by
    ext x
    simp only [shiftedLattice, mem_range, mem_preimage, mem_singleton_iff,
      addCircle_eq_iff_exists_int]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩
  rw [heq]
  exact isClosed_singleton.preimage (AddCircle.continuous_mk' h)
theorem exists_uniform_lattice_distance {h θ : ℝ} (hh : 0 < h)
    {E : Set ℝ} (hE : IsCompact E) (havoid : Disjoint E (shiftedLattice h θ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ E, ∀ k : ℤ, ρ ≤ |x - (θ + h * k)| := by
  have hne : (shiftedLattice h θ).Nonempty := ⟨θ + h * (0 : ℤ), ⟨0, rfl⟩⟩
  obtain ⟨ρ, hρ, hdist⟩ := hE.exists_forall_le'
    (continuous_infDist_pt (shiftedLattice h θ)).continuousOn
    (fun x hx => ((isClosed_shiftedLattice hh θ).notMem_iff_infDist_pos hne).mp
      (fun hxL => Set.disjoint_left.mp havoid hx hxL))
  refine ⟨ρ, hρ, fun x hx k => (hdist x hx).trans ?_⟩
  simpa only [Real.dist_eq] using
    infDist_le_dist_of_mem (x := x) (show θ + h * k ∈ shiftedLattice h θ from ⟨k, rfl⟩)
theorem eventually_constant_staircase_on_collar
    {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsCompact C)
    (hconn : IsPreconnected C) (u : X → ℝ) (hu : ContinuousOn u C)
    {h θ : ℝ} (hh : 0 < h) (havoid : Disjoint (u '' C) (shiftedLattice h θ)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∀ x ∈ C, deriv (shiftedStaircase h δ θ) (u x) = 0) ∧
      ∀ x ∈ C, ∀ y ∈ C, shiftedStaircase h δ θ (u x) = shiftedStaircase h δ θ (u y) := by
  obtain ⟨ρ, hρ, hdist⟩ := exists_uniform_lattice_distance hh
    (hC.image_of_continuousOn hu) havoid
  have hδbound : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < min ρ (h / 4) := by
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact hp.and
      ((eventually_lt_nhds (lt_min hρ (by positivity))).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hδbound] with δ hδ
  have hδh : δ < h / 4 := hδ.2.trans_le (min_le_right _ _)
  have hzero : ∀ z ∈ u '' C, deriv (shiftedStaircase h δ θ) z = 0 := by
    intro z hz
    apply deriv_shiftedStaircase_eq_zero hh hδ.1 hδh
    intro k
    exact (hδ.2.trans_le (min_le_left _ _)).le.trans (hdist z hz k)
  refine ⟨fun x hx => hzero (u x) ⟨x, hx, rfl⟩, ?_⟩
  intro x hx y hy
  have hdiff := (contDiff_shiftedStaircase hh hδ.1 hδh θ).differentiable (by simp)
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun z (_ : z ∈ u '' C) => hdiff z)
    (fun z hz => by simp only [hzero z hz, norm_zero, le_refl])
    (hconn.image u hu).ordConnected.convex ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have heq : shiftedStaircase h δ θ (u y) - shiftedStaircase h δ θ (u x) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [zero_mul] using hbound) (norm_nonneg _)
  exact (sub_eq_zero.mp heq).symm
theorem eventually_constant_staircases_on_finite_collars
    {X I : Type*} [TopologicalSpace X] [Fintype I]
    (C : I → Set X) (hC : ∀ i, IsCompact (C i))
    (hconn : ∀ i, IsPreconnected (C i)) (u : I → X → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (C i)) {h : ℝ} (hh : 0 < h) (θ : I → ℝ)
    (havoid : ∀ i, Disjoint (u i '' C i) (shiftedLattice h (θ i))) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ x ∈ C i, ∀ y ∈ C i,
      shiftedStaircase h δ (θ i) (u i x) = shiftedStaircase h δ (θ i) (u i y) := by
  apply eventually_all.mpr
  intro i
  exact (eventually_constant_staircase_on_collar (hC i) (hconn i)
    (u i) (hu i) hh (havoid i)).mono (fun _ hδ => hδ.2)
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedCollars ===
section
open Set Filter Metric
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
theorem isConnected_cthickening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hc : IsCompact C) (hconn : IsConnected C) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsConnected (cthickening δ C) := by
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hp : IsPreconnected (⋃ z : C, C ∪ closedBall (z : E) δ) := by
    apply isPreconnected_iUnion
    · exact ⟨x, mem_iInter.mpr (fun _ => Or.inl hx)⟩
    · intro z
      exact hconn.isPreconnected.union (z : E) z.property (mem_closedBall_self hδ)
        isPreconnected_closedBall
  have heq : (⋃ z : C, C ∪ closedBall (z : E) δ) = cthickening δ C := by
    rw [hc.cthickening_eq_biUnion_closedBall hδ]
    ext y
    constructor
    · intro hy
      obtain ⟨z, hy⟩ := mem_iUnion.mp hy
      rcases hy with hy | hy
      · exact mem_iUnion₂.mpr ⟨y, hy, mem_closedBall_self hδ⟩
      · exact mem_iUnion₂.mpr ⟨z, z.property, hy⟩
    · intro hy
      obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, Or.inr hy⟩
  exact ⟨⟨x, self_subset_cthickening C hx⟩, heq ▸ hp⟩
theorem exists_compact_connected_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {C U : Set E} (hc : IsCompact C) (hconn : IsConnected C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ K : Set E, IsCompact K ∧ IsConnected K ∧ K ∈ 𝓝ˢ C ∧ K ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hU hCU
  exact ⟨cthickening δ C, hc.cthickening, isConnected_cthickening hc hconn hδ.le,
    cthickening_mem_nhdsSet C hδ, hsub⟩
theorem exists_compact_connected_jordan_collar
    (H : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hboundary : frontier (jordanInterior H) ⊆ U) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
      K ∈ 𝓝ˢ (frontier (jordanInterior H)) ∧ K ⊆ U := by
  apply exists_compact_connected_neighborhood
    ((isCompact_closure_jordanInterior H).of_isClosed_subset isClosed_frontier frontier_subset_closure)
    (isConnected_frontier_jordanInterior H) hU hboundary
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FilledCoordinates ===
section
open Set Filter Function
open scoped Topology ContDiff
namespace CircleDomainRigidity.FiniteTransfer
public def IsFilledCoordinateFamily {I L : Type*}
    (D : I → Set (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (v F : L → (ℝ × ℝ) → ℝ) : Prop :=
  (∀ l, ContDiffOn ℝ ∞ (F l) Ω) ∧
  (∀ l x, (∀ i, x ∉ D i) → F l x = v l x) ∧
  (∀ i, ∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l, F l x = v l x) ∧
  ∀ i l m, l ≠ m → ∀ x ∈ D i,
    planarWedge (planarGradient (F l) x) (planarGradient (F m) x) = 0
theorem IsFilledCoordinateFamily.eventuallyEq_outside
    {I L : Type*} [Fintype I] {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : L → (ℝ × ℝ) → ℝ} (hF : IsFilledCoordinateFamily D Ω v F)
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
theorem IsFilledCoordinateFamily.abs_wedge_le
    {I L : Type*} [Fintype I] {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : L → (ℝ × ℝ) → ℝ} (hF : IsFilledCoordinateFamily D Ω v F)
    (hD : ∀ i, IsOpen (D i)) (l m : L) (hlm : l ≠ m) (x : ℝ × ℝ) :
    |planarWedge (planarGradient (F l) x) (planarGradient (F m) x)| ≤
      |planarWedge (planarGradient (v l) x) (planarGradient (v m) x)| := by
  by_cases hi : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := hi
    rw [hF.2.2.2 i l m hlm x hi, abs_zero]
    exact abs_nonneg _
  · have heq (j : L) := (hF.eventuallyEq_outside hD (not_exists.mp hi) j).fderiv_eq (𝕜 := ℝ)
    simp only [planarGradient, heq, le_refl]
theorem exists_inactive_connected_collar
    {L : Type*} [Fintype L] {A O : Set (ℝ × ℝ)}
    (hAc : IsCompact A) (hAconn : IsConnected A) (hO : IsOpen O) (hAO : A ⊆ O)
    (u : L → (ℝ × ℝ) → ℝ) (hu : ∀ l, ContDiffOn ℝ ∞ (u l) O)
    (active : L) {h : ℝ} (hh : 0 < h) (θ : L → ℝ)
    (havoid : ∀ l, l ≠ active → Disjoint (u l '' A) (shiftedLattice h (θ l))) :
    ∃ C : Set (ℝ × ℝ), IsCompact C ∧ IsConnected C ∧ C ∈ 𝓝ˢ A ∧ C ⊆ O ∧
      ∀ l, l ≠ active → Disjoint (u l '' C) (shiftedLattice h (θ l)) := by
  classical
  let V : Set (ℝ × ℝ) := O ∩ ⋂ l : L,
    if l = active then O else O ∩ (u l) ⁻¹' (shiftedLattice h (θ l))ᶜ
  have hVo : IsOpen V := hO.inter (isOpen_iInter_of_finite fun l => by
    by_cases hl : l = active
    · simpa only [if_pos hl] using hO
    · simpa only [if_neg hl] using (hu l).continuousOn.isOpen_inter_preimage hO
        (isClosed_shiftedLattice hh (θ l)).isOpen_compl)
  have hAV : A ⊆ V := by
    intro x hx
    refine ⟨hAO hx, mem_iInter.mpr fun l => ?_⟩
    by_cases hl : l = active
    · simpa only [if_pos hl] using hAO hx
    · simp only [if_neg hl, mem_inter_iff, mem_preimage, mem_compl_iff]
      exact ⟨hAO hx, fun h => Set.disjoint_left.mp (havoid l hl) ⟨x, hx, rfl⟩ h⟩
  obtain ⟨C, hCc, hCconn, hCA, hCV⟩ :=
    exists_compact_connected_neighborhood hAc hAconn hVo hAV
  refine ⟨C, hCc, hCconn, hCA, (fun x hx => (hCV hx).1), ?_⟩
  intro l hl
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hy
  have hv := mem_iInter.mp (hCV hx).2 l
  simp only [if_neg hl, mem_inter_iff, mem_preimage, mem_compl_iff] at hv
  exact hv.2 hy
theorem eventually_exists_filled_coordinates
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
    (v : ℝ → L → (ℝ × ℝ) → ℝ) (Ω : Set (ℝ × ℝ))
    (hv : ∀ δ, 0 < δ → δ < h / 4 → ∀ l x, x ∈ Ω →
      (∀ i, x ∉ D i) → ContDiffAt ℝ ∞ (v δ l) x)
    (hbranch : ∀ δ i l, EqOn (v δ l)
      (fun x => shiftedStaircase h δ (θ l) (u i l x)) (O i)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : L → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily D Ω (v δ) F := by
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
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact hp.and ((eventually_lt_nhds (by positivity : (0 : ℝ) < h / 4)).filter_mono
      nhdsWithin_le_nhds)
  filter_upwards [hconst, hsmall] with δ hδ hδsmall
  let w : I → L → (ℝ × ℝ) → ℝ := fun i l x =>
    shiftedStaircase h δ (θ l) (u i l x)
  let c : I → L → ℝ := fun i l => w i l (z i)
  have hlocal (i : I) : ∃ g : L → (ℝ × ℝ) → ℝ,
      (∀ l, ContDiff ℝ ∞ (g l)) ∧
      (∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l, g l x = v δ l x) ∧
      ∀ l m, l ≠ m → ∀ x,
        planarWedge (planarGradient (g l) x) (planarGradient (g m) x) = 0 := by
    have hfrontInt : frontier (D i) ⊆ interior (C i) :=
      subset_interior_iff_mem_nhdsSet.mpr (hCfront i)
    have hw : ContDiffOn ℝ ∞ (w i (active i)) (interior (C i)) :=
      (contDiff_shiftedStaircase hh hδsmall.1 hδsmall.2 (θ (active i))).comp_contDiffOn
        ((hu i (active i)).mono (interior_subset.trans (hCO i)))
    obtain ⟨g, hg, hgw, _, hzero⟩ := exists_rank_one_collar_extension (active i)
      isOpen_interior isClosed_frontier hfrontInt (w i) (c i) hw
      (fun l hl x hx => hδ i l hl x (interior_subset hx))
    refine ⟨g, hg, ?_, hzero⟩
    filter_upwards [hgw, hCfront i] with x hx hxC l
    exact (hx l).trans ((hbranch δ i l ((hCO i) hxC)).symm)
  choose g hg hagree hzero using hlocal
  have hpair : Pairwise (Disjoint on D) := fun i j hij =>
    (hdisj hij).mono subset_closure subset_closure
  let F : L → (ℝ × ℝ) → ℝ := fun l => patchOpenRegions D (fun i => g i l) (v δ l)
  have hagreeAt (i : I) (x : ℝ × ℝ) (hx : x ∈ frontier (D i)) (l : L) :
      g i l =ᶠ[𝓝 x] v δ l :=
    ((hagree i).filter_mono (nhds_le_nhdsSet hx)).mono (fun _ h => h l)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro l
    exact contDiffOn_patchOpenRegions D (fun i => g i l) (v δ l) hD hpair
      (hv δ hδsmall.1 hδsmall.2 l)
      (fun i _ _ => (hg i l).contDiffAt)
      (fun i x hx => hagreeAt i x hx.2 l)
  · intro l x hx
    exact patchOpenRegions_eq_of_notMem D (fun i => g i l) (v δ l) hx
  · intro i
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have houtside : ∀ j, x ∉ D j := by
      intro j hxj
      by_cases hji : j = i
      · subst j
        have hxnot := hx
        rw [(hD i).frontier_eq] at hxnot
        exact hxnot.2 hxj
      · exact Set.disjoint_left.mp (hdisj hji) (subset_closure hxj)
          (frontier_subset_closure hx)
    apply eventually_all.mpr
    intro l
    exact patchOpenRegions_eventuallyEq_outside D (fun j => g j l) (v δ l) hD houtside
      (fun j hj => hagreeAt j x hj l)
  · intro i l m hlm x hx
    exact patchOpenRegions_wedges_eq_zero_inside D g (v δ) hD hpair
      (fun i l m hlm x _ => hzero i l m hlm x) hx l m hlm
public def realJordanInterior (H : ℂ ≃ₜ ℂ) : Set (ℝ × ℝ) :=
  Complex.equivRealProdCLM '' jordanInterior H
theorem realJordanInterior_geometry (H : ℂ ≃ₜ ℂ) :
    IsOpen (realJordanInterior H) ∧
      IsCompact (frontier (realJordanInterior H)) ∧
      IsConnected (frontier (realJordanInterior H)) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hfront : frontier (realJordanInterior H) = e '' frontier (jordanInterior H) :=
    (e.image_frontier _).symm
  refine ⟨e.isOpenMap _ (jordanInterior_isOpen H), ?_, ?_⟩
  · rw [hfront]
    exact ((isCompact_closure_jordanInterior H).of_isClosed_subset
      isClosed_frontier frontier_subset_closure).image e.continuous
  · rw [hfront]
    exact (isConnected_frontier_jordanInterior H).image e e.continuous.continuousOn
theorem pairwise_disjoint_realJordan_closures
    {I : Type*} (H : I → ℂ ≃ₜ ℂ)
    (hH : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    Pairwise (Disjoint on fun i => closure (realJordanInterior (H i))) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  intro i j hij
  change Disjoint (closure (e '' jordanInterior (H i)))
    (closure (e '' jordanInterior (H j)))
  rw [← e.image_closure, ← e.image_closure]
  exact Set.disjoint_image_of_injective e.injective (hH hij)
theorem eventually_exists_filled_jordan_coordinates
    {I L : Type*} [Fintype I] [Fintype L]
    (H : I → ℂ ≃ₜ ℂ)
    (hH : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hHO : ∀ i, frontier (realJordanInterior (H i)) ⊆ O i)
    (u : I → L → (ℝ × ℝ) → ℝ)
    (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (active : I → L) {h : ℝ} (hh : 0 < h) (θ : L → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (realJordanInterior (H i))) (shiftedLattice h (θ l)))
    (v : ℝ → L → (ℝ × ℝ) → ℝ) (Ω : Set (ℝ × ℝ))
    (hv : ∀ δ, 0 < δ → δ < h / 4 → ∀ l x, x ∈ Ω →
      (∀ i, x ∉ realJordanInterior (H i)) → ContDiffAt ℝ ∞ (v δ l) x)
    (hbranch : ∀ δ i l, EqOn (v δ l)
      (fun x => shiftedStaircase h δ (θ l) (u i l x)) (O i)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : L → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily (fun i => realJordanInterior (H i)) Ω (v δ) F :=
  eventually_exists_filled_coordinates (fun i => realJordanInterior (H i))
    (fun i => (realJordanInterior_geometry (H i)).1)
    (pairwise_disjoint_realJordan_closures H hH)
    (fun i => (realJordanInterior_geometry (H i)).2.1)
    (fun i => (realJordanInterior_geometry (H i)).2.2)
    O hO hHO u hu active hh θ havoid v Ω hv hbranch
theorem exists_good_width_filled_coordinates
    {I L : Type*} (D : I → Set (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (v : ℝ → L → (ℝ × ℝ) → ℝ) {h : ℝ} (hh : 0 < h)
    (hfill : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : L → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily D Ω (v δ) F)
    (cost : ℕ → ℝ) {η : ℝ} (hcost : ∃ᶠ k in atTop, cost k < η)
    (K : ℕ) :
    ∃ (k : ℕ) (F : L → (ℝ × ℝ) → ℝ),
      K ≤ k ∧ cost k < η ∧ IsFilledCoordinateFamily D Ω (v (staircaseWidth h k)) F := by
  have hwidth : Tendsto (staircaseWidth h) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨staircaseWidth_tendsto_zero h,
      Filter.Eventually.of_forall (staircaseWidth_pos hh)⟩
  obtain ⟨k, hgood, hlate, F, hF⟩ :=
    (hcost.and_eventually ((eventually_ge_atTop K).and (hwidth.eventually hfill))).exists
  exact ⟨k, F, hlate, hgood, hF⟩
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FilledMetric ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def natCoordinateFamily {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) : ℕ → X → ℝ :=
  fun i => if hi : i < n then f ⟨i, hi⟩ else fun _ => 0
theorem contDiffOn_natCoordinateFamily
    {n : ℕ} {Ω : Set (ℝ × ℝ)} {f : Fin n → (ℝ × ℝ) → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (i : ℕ) :
    ContDiffOn ℝ ∞ (natCoordinateFamily f i) Ω := by
  by_cases hi : i < n
  · simpa only [natCoordinateFamily, dif_pos hi] using hf ⟨i, hi⟩
  · simp only [natCoordinateFamily, dif_neg hi]
    exact contDiffOn_const
theorem continuousOn_coordinateWedges
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (f : ℕ → (ℝ × ℝ) → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (n : ℕ) :
    ContinuousOn (coordinateWedges f n) Ω := by
  have hx (i : ℕ) : ContinuousOn (fun z => (planarGradient (f i) z).1) Ω :=
    ((hf i).fderiv_of_isOpen (m := ∞) hΩ (by simp)).continuousOn.clm_apply continuousOn_const
  have hy (i : ℕ) : ContinuousOn (fun z => (planarGradient (f i) z).2) Ω :=
    ((hf i).fderiv_of_isOpen (m := ∞) hΩ (by simp)).continuousOn.clm_apply continuousOn_const
  unfold coordinateWedges covectorWedges
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro i _
  exact ((hx i).mul (hy j) |>.sub ((hx j).mul (hy i))).abs
theorem IsFilledCoordinateFamily.coordinateWedges_le
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → ℝ} (hF : IsFilledCoordinateFamily D Ω v F)
    (hD : ∀ i, IsOpen (D i)) (z : ℝ × ℝ) :
    coordinateWedges (natCoordinateFamily F) n z ≤
      coordinateWedges (natCoordinateFamily v) n z := by
  unfold coordinateWedges covectorWedges
  apply sum_le_sum
  intro j hj
  have hjn := mem_range.mp hj
  apply sum_le_sum
  intro i hi
  have hij := mem_range.mp hi
  have hin := hij.trans hjn
  have hne : (⟨i,hin⟩ : Fin n) ≠ ⟨j,hjn⟩ :=
    fun heq => (Nat.ne_of_lt hij) (congrArg Fin.val heq)
  simpa only [natCoordinateFamily, dif_pos hin, dif_pos hjn, planarWedge, mul_comm]
    using hF.abs_wedge_le hD ⟨i,hin⟩ ⟨j,hjn⟩ hne z
theorem IsFilledCoordinateFamily.exists_small_energy_metric
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K U : Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily D Ω v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hv : IntegrableOn (fun z => 2 * coordinateWedges (natCoordinateFamily v) n z) (Q \ K))
    {ε : ℝ} (hε : (∫ z in Q \ K, 2 * coordinateWedges (natCoordinateFamily v) n z) < ε) :
    ∃ (τ : ℝ) (N : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → PlanarMetric),
      0 < τ ∧ IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧ (∀ᶠ z in 𝓝ˢ K, g z = 1) ∧
      (∀ z ∈ Q \ N, g z = coordinateGram (natCoordinateFamily F) n z + τ • 1) ∧
      (∫ z in Q \ K, matrixEnergy (coordinateGram (natCoordinateFamily F) n z) (g z)) < ε := by
  have hFs := contDiffOn_natCoordinateFamily hF.1
  have hFi : IntegrableOn (fun z => 2 * coordinateWedges (natCoordinateFamily F) n z) (Q \ K) :=
    (((continuousOn_coordinateWedges hΩ _ hFs n).const_mul 2).mono hQΩ
      |>.integrableOn_compact hQ).mono_set sdiff_subset
  have hbudget : (∫ z in Q \ K, 2 * coordinateWedges (natCoordinateFamily F) n z) < ε :=
    lt_of_le_of_lt
      (setIntegral_mono_on hFi hv (hQ.isClosed.measurableSet.diff hK.isClosed.measurableSet)
        (fun z _ => mul_le_mul_of_nonneg_left (hF.coordinateWedges_le hD z) (by norm_num))) hε
  exact exists_metric_for_local_coordinates _ n hΩ hQ hQΩ hFs hK hU hKU hbudget
end CircleDomainRigidity.FiniteTransfer
end
end
-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SupportedMetric ===
section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
@[simp] theorem blendMetric_identity (t : ℝ) : blendMetric 1 t = 1 := by
  rw [blendMetric, ← add_smul]
  simp
theorem exists_supported_metric_for_local_coordinates
    (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) {Ω Q K : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (hK : IsClosed K) {ε : ℝ}
    (hε : (∫ z in Q \ K, 2 * coordinateWedges f n z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧ (∀ᶠ z in 𝓝ˢ K, g z = 1) ∧
      (∀ z ∉ closedBall 0 R, g z = 1) ∧
      (∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z)) < ε := by
  obtain ⟨R, hR, hQR⟩ := hQ.isBounded.exists_pos_norm_lt
  have hQB : Q ⊆ ball 0 R := fun z hz => by
    simpa only [mem_ball, dist_zero_right] using hQR z hz
  let L := K ∩ closedBall 0 R
  have hL : IsCompact L := (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset
    (hK.inter isClosed_closedBall) inter_subset_right
  have hdiff : Q \ L = Q \ K := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, fun hzK => hz.2 ⟨hzK, ball_subset_closedBall (hQB hz.1)⟩⟩
    · exact fun hz => ⟨hz.1, fun hzL => hz.2 hzL.1⟩
  obtain ⟨τ, N, g₀, _, _, _, _, hg₀, hPD₀, hcore, _, henergy⟩ :=
    exists_metric_for_local_coordinates f n hΩ hQ hQΩ hf hL isOpen_univ (subset_univ _)
      (hdiff.symm ▸ hε)
  obtain ⟨ψ, hzero, hone, hψrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ × ℝ)) isOpen_ball.isClosed_compl hQ.isClosed
      (disjoint_compl_left_iff_subset.mpr hQB) (n := (⊤ : ℕ∞))
  have hψ : ContDiff ℝ ∞ (ψ : (ℝ × ℝ) → ℝ) := contMDiff_iff_contDiff.mp ψ.contMDiff
  let g : (ℝ × ℝ) → PlanarMetric := fun z => blendMetric (g₀ z) (ψ z)
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub hψ).smul contDiff_const).add (hψ.smul hg₀)
  have heqQ {z : ℝ × ℝ} (hz : z ∈ Q) : g z = g₀ z := by
    dsimp only [g]
    rw [hone.self_of_nhdsSet z hz, blendMetric_one]
  refine ⟨R, g, hR, hg, fun z => blendMetric_posDef (hPD₀ z) (hψrange z), ?_, ?_, ?_⟩
  · apply eventually_nhdsSet_iff_forall.mpr
    intro z hz
    by_cases hzB : z ∈ closedBall 0 R
    · filter_upwards [hcore.filter_mono (nhds_le_nhdsSet (show z ∈ L from ⟨hz, hzB⟩))]
        with w hw
      simp only [g, hw, blendMetric_identity]
    · have hzout : z ∈ (ball 0 R)ᶜ := fun hb => hzB (ball_subset_closedBall hb)
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hzout)] with w hw
      simp only [g, hw, blendMetric_zero]
  · intro z hz
    have hzout : z ∈ (ball 0 R)ᶜ := fun hb => hz (ball_subset_closedBall hb)
    simp only [g, hzero.self_of_nhdsSet z hzout, blendMetric_zero]
  · rw [hdiff] at henergy
    have heq : (∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z)) =
        ∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g₀ z) :=
      setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.measurableSet)
        (fun z hz => congrArg (matrixEnergy (coordinateGram f n z)) (heqQ hz.1))
    exact heq.trans_lt henergy
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalMetric ===
section
open Matrix Set Filter MeasureTheory Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem matrixEnergy_pos_smul (A : PlanarMetric) {g : PlanarMetric}
    (hg : g.PosDef) {c : ℝ} (hc : 0 < c) :
    matrixEnergy A (c • g) = matrixEnergy A g := by
  let : Invertible c := invertibleOfNonzero hc.ne'
  have hinv : (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
    simpa only [invOf_eq_inv] using Matrix.inv_smul (A := g) c
      (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  unfold matrixEnergy
  rw [hinv, smul_mul_assoc, Matrix.trace_smul, Matrix.det_smul]
  simp only [Fintype.card_fin, smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  field_simp
public def sphericalMetricFactor (z : ℝ × ℝ) : ℝ :=
  4 / (1 + z.1 ^ 2 + z.2 ^ 2) ^ 2
theorem sphericalMetricFactor_pos (z : ℝ × ℝ) : 0 < sphericalMetricFactor z := by
  unfold sphericalMetricFactor
  positivity
theorem contDiff_sphericalMetricFactor : ContDiff ℝ ∞ sphericalMetricFactor := by
  unfold sphericalMetricFactor
  apply ContDiff.div contDiff_const
  · fun_prop
  · intro z
    positivity
theorem exists_supported_spherical_metric_for_coordinates
    (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) {Ω Q K : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (hK : IsClosed K) {ε : ℝ}
    (hε : (∫ z in Q \ K, 2 * coordinateWedges f n z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z)) < ε := by
  obtain ⟨R, g, hR, hg, hPD, hcore, hfar, henergy⟩ :=
    exists_supported_metric_for_local_coordinates f n hΩ hQ hQΩ hf hK hε
  refine ⟨R, fun z => sphericalMetricFactor z • g z, hR,
    contDiff_sphericalMetricFactor.smul hg,
    fun z => (hPD z).smul (sphericalMetricFactor_pos z), ?_, ?_, ?_⟩
  · filter_upwards [hcore] with z hz
    rw [hz]
  · intro z hz
    change sphericalMetricFactor z • g z = _
    rw [hfar z hz]
  · simpa only [matrixEnergy_pos_smul _ (hPD _) (sphericalMetricFactor_pos _)] using henergy
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.OriginalDomainMetric ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem coordinateWedges_nonneg (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) (z : ℝ × ℝ) :
    0 ≤ coordinateWedges f n z := by
  unfold coordinateWedges covectorWedges
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
theorem IsFilledCoordinateFamily.coordinateWedges_eq_zero
    {I : Type*} {n : ℕ} {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → ℝ} (hF : IsFilledCoordinateFamily D Ω v F)
    {i : I} {z : ℝ × ℝ} (hz : z ∈ D i) :
    coordinateWedges (natCoordinateFamily F) n z = 0 := by
  unfold coordinateWedges covectorWedges
  apply sum_eq_zero
  intro j hj
  have hjn := mem_range.mp hj
  apply sum_eq_zero
  intro k hk
  have hkj := mem_range.mp hk
  have hkn := hkj.trans hjn
  have hne : (⟨k, hkn⟩ : Fin n) ≠ ⟨j, hjn⟩ :=
    fun heq => (Nat.ne_of_lt hkj) (congrArg Fin.val heq)
  have hw := hF.2.2.2 i ⟨k, hkn⟩ ⟨j, hjn⟩ hne z hz
  simpa only [natCoordinateFamily, dif_pos hkn, dif_pos hjn,
    planarWedge, mul_comm, abs_eq_zero] using hw
theorem IsFilledCoordinateFamily.integral_wedges_le_original
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K G : Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily D Ω v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (hG : MeasurableSet G) (hcover : Q ⊆ G ∪ ⋃ i, D i)
    (hv : IntegrableOn (fun z => 2 * coordinateWedges (natCoordinateFamily v) n z) (G \ K)) :
    (∫ z in Q \ K, 2 * coordinateWedges (natCoordinateFamily F) n z) ≤
      ∫ z in G \ K, 2 * coordinateWedges (natCoordinateFamily v) n z := by
  let S := (Q \ K) ∩ G
  have hSt : S ⊆ Q \ K := inter_subset_left
  have hSG : S ⊆ G \ K := fun z hz => ⟨hz.2, hz.1.2⟩
  have hS : MeasurableSet S := (hQ.isClosed.measurableSet.diff hK.measurableSet).inter hG
  have hFi : IntegrableOn (fun z => 2 * coordinateWedges (natCoordinateFamily F) n z) (Q \ K) :=
    (((continuousOn_coordinateWedges hΩ _ (contDiffOn_natCoordinateFamily hF.1) n).const_mul 2).mono hQΩ
      |>.integrableOn_compact hQ).mono_set sdiff_subset
  have heq : (∫ z in Q \ K, 2 * coordinateWedges (natCoordinateFamily F) n z) =
      ∫ z in S, 2 * coordinateWedges (natCoordinateFamily F) n z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hQ.isClosed.measurableSet.diff hK.measurableSet) hSt
    intro z hz
    have hzG : z ∉ G := fun hzG => hz.2 ⟨hz.1, hzG⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((hcover hz.1.1).resolve_left hzG)
    rw [hF.coordinateWedges_eq_zero hi, mul_zero]
  calc
    _ = ∫ z in S, 2 * coordinateWedges (natCoordinateFamily F) n z := heq
    _ ≤ ∫ z in S, 2 * coordinateWedges (natCoordinateFamily v) n z :=
      setIntegral_mono_on (hFi.mono_set hSt) (hv.mono_set hSG) hS
        (fun z _ => mul_le_mul_of_nonneg_left (hF.coordinateWedges_le hD z) (by norm_num))
    _ ≤ _ := setIntegral_mono_set hv
      (Eventually.of_forall fun z => mul_nonneg (by norm_num) (coordinateWedges_nonneg _ _ z))
      (Eventually.of_forall hSG)
theorem IsFilledCoordinateFamily.exists_spherical_metric_of_original_cost
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K G : Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily D Ω v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (hG : MeasurableSet G) (hcover : Q ⊆ G ∪ ⋃ i, D i)
    (hv : IntegrableOn (fun z => 2 * coordinateWedges (natCoordinateFamily v) n z) (G \ K))
    {ε : ℝ} (hε : (∫ z in G \ K, 2 * coordinateWedges (natCoordinateFamily v) n z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∫ z in Q \ K, matrixEnergy (coordinateGram (natCoordinateFamily F) n z) (g z)) < ε := by
  exact exists_supported_spherical_metric_for_coordinates _ n hΩ hQ hQΩ
    (contDiffOn_natCoordinateFamily hF.1) hK
    ((hF.integral_wedges_le_original hD hΩ hQ hQΩ hK hG hcover hv).trans_lt hε)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.StaircaseGradient ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem planarGradient_cutoffStaircase
    {u χ : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u z) (hχ : DifferentiableAt ℝ χ z)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (θ : ℝ) :
    planarGradient (cutoffStaircase u χ (shiftedStaircase h δ θ)) z =
      staircaseCovector h δ (χ z) θ (u z) (planarGradient u z) (planarGradient χ z) := by
  have hP := ((contDiff_shiftedStaircase hh hδ hδh θ).differentiable (by simp) (u z)).hasDerivAt
  have hd := (hasFDerivAt_cutoffStaircase hu.hasFDerivAt hχ.hasFDerivAt hP).fderiv
  ext <;> simp [planarGradient, hd, staircaseCovector, smul_eq_mul]
theorem contDiffOn_cutoff_shiftedStaircase
    {Ω : Set (ℝ × ℝ)} {u χ : (ℝ × ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (θ : ℝ) :
    ContDiffOn ℝ ∞ (cutoffStaircase u χ (shiftedStaircase h δ θ)) Ω := by
  exact hu.add (hχ.mul (((contDiff_shiftedStaircase hh hδ hδh θ).comp_contDiffOn hu).sub hu))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothFiniteTransfer ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem IsFilledCoordinateFamily.eventuallyEq_near_set
    {I L : Type*} [Fintype I] [Fintype L]
    {D : I → Set (ℝ × ℝ)} {Ω K : Set (ℝ × ℝ)}
    {v F : L → (ℝ × ℝ) → ℝ} (hF : IsFilledCoordinateFamily D Ω v F)
    (hD : ∀ i, IsOpen (D i)) (hK : ∀ x ∈ K, ∀ i, x ∉ D i) :
    ∀ᶠ x in 𝓝ˢ K, ∀ l, F l x = v l x := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  exact eventually_all.mpr (fun l => hF.eventuallyEq_outside hD (hK x hx) l)
theorem cutoffStaircase_eventuallyEq_original
    {X L : Type*} [TopologicalSpace X] {K : Set X}
    (u : L → X → ℝ) (P : L → ℝ → ℝ) (χ : X → ℝ)
    (hχ : ∀ᶠ x in 𝓝ˢ K, χ x = 0) :
    ∀ᶠ x in 𝓝ˢ K, ∀ l, cutoffStaircase (u l) χ (P l) x = u l x := by
  filter_upwards [hχ] with x hx l
  exact cutoffStaircase_of_zero hx
theorem exists_filled_family_and_metric_at_good_width
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    {Ω Q K U : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (v : ℝ → Fin n → (ℝ × ℝ) → ℝ) (u : Fin n → (ℝ × ℝ) → ℝ)
    (hretain : ∀ δ, ∀ᶠ x in 𝓝ˢ K, ∀ i, v δ i x = u i x)
    {h : ℝ} (hh : 0 < h)
    (hfill : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily D Ω (v δ) F)
    (hvi : ∀ k, IntegrableOn
      (fun z => 2 * coordinateWedges (natCoordinateFamily (v (staircaseWidth h k))) n z) (Q \ K))
    {ε : ℝ}
    (hgood : ∃ᶠ k in atTop,
      (∫ z in Q \ K, 2 * coordinateWedges (natCoordinateFamily (v (staircaseWidth h k))) n z) < ε)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → ℝ) (g : (ℝ × ℝ) → PlanarMetric),
      k₀ ≤ k ∧ IsFilledCoordinateFamily D Ω (v (staircaseWidth h k)) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = u i z) ∧
      ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = 1) ∧
      (∫ z in Q \ K, matrixEnergy (coordinateGram (natCoordinateFamily F) n z) (g z)) < ε := by
  obtain ⟨k, F, hk, hcost, hF⟩ :=
    exists_good_width_filled_coordinates D Ω v hh hfill _ hgood k₀
  obtain ⟨τ, N, g, _, _, _, _, hg, hPD, hcore, _, henergy⟩ :=
    hF.exists_small_energy_metric hD hΩ hQ hQΩ hK hU hKU (hvi k) hcost
  refine ⟨k, F, g, hk, hF, ?_, hg, hPD, hcore, henergy⟩
  filter_upwards [hF.eventuallyEq_near_set hD hKD, hretain (staircaseWidth h k)] with z hz hvz i
  exact (hz i).trans (hvz i)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoordinateEstimates ===
section
open Set Filter MeasureTheory Finset Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def gradientEnergy (f : (ℝ × ℝ) → ℝ) (g : (ℝ × ℝ) → PlanarMetric) (z : ℝ × ℝ) : ℝ :=
  covectorEnergy ![(planarGradient f z).1, (planarGradient f z).2] (g z)
theorem gradientEnergy_nonneg (f : (ℝ × ℝ) → ℝ) {g : (ℝ × ℝ) → PlanarMetric}
    (hg : ∀ z, (g z).PosDef) (z : ℝ × ℝ) : 0 ≤ gradientEnergy f g z :=
  covectorEnergy_nonneg _ (hg z)
theorem gradientEnergy_spherical (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    gradientEnergy f (fun z => sphericalMetricFactor z • 1) z =
      (planarGradient f z).1 ^ 2 + (planarGradient f z).2 ^ 2 := by
  unfold gradientEnergy
  rw [covectorEnergy_eq_matrixEnergy,
    matrixEnergy_pos_smul _ Matrix.PosDef.one (sphericalMetricFactor_pos z),
    ← covectorEnergy_eq_matrixEnergy, covectorEnergy_identity]
theorem coordinateGram_energy_eq_sum
    (f : ℕ → (ℝ × ℝ) → ℝ) (n : ℕ) (g : (ℝ × ℝ) → PlanarMetric) (z : ℝ × ℝ) :
    matrixEnergy (coordinateGram f n z) (g z) =
      ∑ i ∈ range n, gradientEnergy (f i) g z :=
  gramEnergy_eq_sum_covectorEnergy _ _ n (g z)
theorem gradientEnergy_le_coordinateGram
    (f : ℕ → (ℝ × ℝ) → ℝ) {i n : ℕ} (hi : i < n)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : ∀ z, (g z).PosDef) (z : ℝ × ℝ) :
    gradientEnergy (f i) g z ≤ matrixEnergy (coordinateGram f n z) (g z) :=
  covectorEnergy_le_gramEnergy
    (fun j => (planarGradient (f j) z).1) (fun j => (planarGradient (f j) z).2) hi (hg z)
theorem continuousOn_matrixEnergy_local
    {X : Type*} [TopologicalSpace X] {D : Set X}
    {A g : X → PlanarMetric} (hA : ContinuousOn A D) (hg : ContinuousOn g D)
    (hPD : ∀ x ∈ D, (g x).PosDef) :
    ContinuousOn (fun x => matrixEnergy (A x) (g x)) D := by
  have hi : ContinuousOn (fun x => (g x).det⁻¹) D :=
    (continuous_id.matrix_det.comp_continuousOn hg).inv₀
      (fun x hx => (hPD x hx).det_pos.ne')
  have hiMat : ContinuousOn (fun x => (g x).det⁻¹ • (g x).adjugate) D :=
    hi.smul (continuous_id.matrix_adjugate.comp_continuousOn hg)
  have hm : ContinuousOn (fun x => ((g x).det⁻¹ • (g x).adjugate) * A x) D :=
    hiMat.mul hA
  have ht : ContinuousOn (fun x => Matrix.trace (((g x).det⁻¹ • (g x).adjugate) * A x)) D :=
    (continuous_id.matrix_trace : Continuous (Matrix.trace : PlanarMetric → ℝ)).comp_continuousOn hm
  simpa only [matrixEnergy, Matrix.inv_def, Ring.inverse_eq_inv, Pi.mul_def, Function.comp_apply, id_eq] using
    ht.mul (continuous_id.matrix_det.comp_continuousOn hg).sqrt
theorem continuousOn_gradientEnergy
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    ContinuousOn (gradientEnergy f g) Ω := by
  have hx : ContinuousOn (fun z => (planarGradient f z).1) Ω :=
    (hf.fderiv_of_isOpen (m := ∞) hΩ (by simp)).continuousOn.clm_apply continuousOn_const
  have hy : ContinuousOn (fun z => (planarGradient f z).2) Ω :=
    (hf.fderiv_of_isOpen (m := ∞) hΩ (by simp)).continuousOn.clm_apply continuousOn_const
  have hv : ContinuousOn (fun z => ![(planarGradient f z).1, (planarGradient f z).2]) Ω := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hA : ContinuousOn (fun z => Matrix.vecMulVec
      ![(planarGradient f z).1, (planarGradient f z).2]
      ![(planarGradient f z).1, (planarGradient f z).2]) Ω := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (continuousOn_pi.mp hv i).mul (continuousOn_pi.mp hv j)
  change ContinuousOn (fun z => covectorEnergy
    ![(planarGradient f z).1, (planarGradient f z).2] (g z)) Ω
  simpa only [covectorEnergy_eq_matrixEnergy] using
    continuousOn_matrixEnergy_local hA hg.continuousOn (fun z _ => hPD z)
theorem integrableOn_gradientEnergy
    {Ω Q : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    IntegrableOn (gradientEnergy f g) Q :=
  ((continuousOn_gradientEnergy hΩ hf hg hPD).mono hQΩ).integrableOn_compact hQ
theorem integrable_gradientEnergy_spherical_of_memLp
    {μ : Measure (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hf : MemLp (planarGradient f) 2 μ) :
    Integrable (gradientEnergy f (fun z => sphericalMetricFactor z • 1)) μ := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hf
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hf
  have hxx : MemLp (fun z => (planarGradient f z).1 * (planarGradient f z).1) 1 μ := hx.mul hx
  have hyy : MemLp (fun z => (planarGradient f z).2 * (planarGradient f z).2) 1 μ := hy.mul hy
  have hi := (memLp_one_iff_integrable.mp hxx).add (memLp_one_iff_integrable.mp hyy)
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simpa only [pow_two, Pi.add_apply] using (gradientEnergy_spherical f z).symm
theorem integral_coordinateGram_eq_sum
    {Ω Q K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (f : ℕ → (ℝ × ℝ) → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (n : ℕ)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    (∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z)) =
      ∑ i ∈ range n, ∫ z in Q \ K, gradientEnergy (f i) g z := by
  simp_rw [coordinateGram_energy_eq_sum]
  exact integral_finsetSum _ (fun i _ =>
    (integrableOn_gradientEnergy hΩ hQ hQΩ (hf i) hg hPD).mono_set sdiff_subset)
theorem localized_energy_lt_source
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q G K E : Set X} (hQ : MeasurableSet Q) (hG : MeasurableSet G)
    (hK : MeasurableSet K) (hE : MeasurableSet E) (hEK : E ⊆ K)
    (hQKG : Q ∩ K ⊆ G) {f u T : X → ℝ}
    (hf : IntegrableOn f Q μ) (hu : IntegrableOn u G μ)
    (hT : IntegrableOn T (Q \ K) μ) (hu0 : ∀ x ∈ G, 0 ≤ u x)
    (hcore : ∀ x ∈ Q ∩ K, f x = u x) (htail : ∀ x ∈ Q \ K, f x ≤ T x)
    {ε : ℝ} (hε : (∫ x in Q \ K, T x ∂μ) < ε) :
    (∫ x in Q \ E, f x ∂μ) < (∫ x in G \ E, u x ∂μ) + ε := by
  have hdiff : (Q \ E) \ K = Q \ K := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · exact fun hx => ⟨⟨hx.1, fun he => hx.2 (hEK he)⟩, hx.2⟩
  have heq : (∫ x in (Q \ E) ∩ K, f x ∂μ) = ∫ x in (Q \ E) ∩ K, u x ∂μ :=
    setIntegral_congr_fun ((hQ.diff hE).inter hK)
      (fun x hx => hcore x ⟨hx.1.1, hx.2⟩)
  have hsplit := integral_inter_add_sdiff hK (hf.mono_set (s := Q \ E) sdiff_subset)
  rw [hdiff, heq] at hsplit
  have ht : (∫ x in Q \ K, f x ∂μ) < ε :=
    (setIntegral_mono_on (hf.mono_set sdiff_subset) hT (hQ.diff hK) htail).trans_lt hε
  have hc : (∫ x in (Q \ E) ∩ K, u x ∂μ) ≤ ∫ x in G \ E, u x ∂μ :=
    setIntegral_mono_set (hu.mono_set sdiff_subset)
      ((ae_restrict_mem (hG.diff hE)).mono (fun x hx => hu0 x hx.1))
      (Eventually.of_forall (fun x hx => ⟨hQKG ⟨hx.1.1, hx.2⟩, hx.1.2⟩))
  linarith
theorem integrableOn_coordinateGram_energy
    {Ω Q : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (f : ℕ → (ℝ × ℝ) → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω) (n : ℕ)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    IntegrableOn (fun z => matrixEnergy (coordinateGram f n z) (g z)) Q := by
  have hi := integrable_finsetSum (range n) (fun i _ =>
    integrableOn_gradientEnergy hΩ hQ hQΩ (hf i) hg hPD)
  exact hi.congr (Eventually.of_forall fun z => (coordinateGram_energy_eq_sum f n g z).symm)
theorem localized_coordinate_energy_lt
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hG : MeasurableSet G) (hK : IsClosed K) (hQKG : Q ∩ K ⊆ G)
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
  apply localized_energy_lt_source hQ.isClosed.measurableSet hG hK.measurableSet hE hEK hQKG
    (integrableOn_gradientEnergy hΩ hQ hQΩ (hf i) hg hPD) (hu i hi)
    ((integrableOn_coordinateGram_energy hΩ hQ hQΩ f hf n hg hPD).mono_set sdiff_subset)
    (fun z _ => gradientEnergy_nonneg _ (fun w => Matrix.PosDef.one.smul
      (sphericalMetricFactor_pos w)) z) ?_ (fun z _ => gradientEnergy_le_coordinateGram f hi hPD z)
    henergy
  intro z hz
  have heq : f i =ᶠ[𝓝 z] u i :=
    (hretain.filter_mono (nhds_le_nhdsSet hz.2)).mono (fun _ hx => hx i hi)
  have hgrad : planarGradient (f i) z = planarGradient (u i) z := by
    simp only [planarGradient, heq.fderiv_eq (𝕜 := ℝ)]
  simp only [gradientEnergy, hgrad, hmetric.self_of_nhdsSet z hz.2]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphericalGradientEnergyNorm ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem integral_sq_eq_eLpNorm_toReal_sq
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ} (hf : MemLp f 2 μ) :
    (∫x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  calc
    _ = ∫x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (L2.inner_def _ _).symm
    _ = ‖hf.toLp f‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = _ := by rw [Lp.norm_toLp]
theorem spherical_gradient_energy_eq_norms
    {μ : Measure (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hf : MemLp (FiniteTransfer.planarGradient f) 2 μ) :
    (∫x, FiniteTransfer.gradientEnergy f (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x ∂μ) =
      (eLpNorm (fun x => (fderiv ℝ f x) (1, 0)) 2 μ).toReal ^ 2 +
        (eLpNorm (fun x => (fderiv ℝ f x) (0, 1)) 2 μ).toReal ^ 2 := by
  have hx := hf.fst
  have hy := hf.snd
  calc
    _ = ∫x, (FiniteTransfer.planarGradient f x).1 ^ 2 +
        (FiniteTransfer.planarGradient f x).2 ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (FiniteTransfer.gradientEnergy_spherical f)
    _ = (∫x, (FiniteTransfer.planarGradient f x).1 ^ 2 ∂μ) +
        (∫x, (FiniteTransfer.planarGradient f x).2 ^ 2 ∂μ) :=
      integral_add hx.integrable_sq hy.integrable_sq
    _ = _ := by rw [integral_sq_eq_eLpNorm_toReal_sq hx, integral_sq_eq_eLpNorm_toReal_sq hy]; rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PeriodizedLevels ===
section
open Set MeasureTheory Metric Function
open scoped ENNReal
namespace CircleDomainRigidity
theorem unitAddCircle_eq_iff_exists_int {a b : ℝ} :
    (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ k : ℤ, a = b + (k : ℝ) := by
  rw [← AddCommGroup.modEq_iff_eq_mod_zmultiples, AddCommGroup.modEq_comm,
    AddCommGroup.modEq_iff_eq_add_zsmul]
  simp only [zsmul_eq_mul, mul_one]
theorem unitAddCircle_level_eq_iUnion_integer_levels {Z : Type*} (f : Z → ℝ) (t : ℝ) :
    {x | (f x : UnitAddCircle) = (t : UnitAddCircle)} =
      ⋃ k : ℤ, {x | f x = t + (k : ℝ)} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, unitAddCircle_eq_iff_exists_int]
theorem unitAddCircle_level_inter_eq_iUnion_integer_levels
    {Z : Type*} (f : Z → ℝ) (D : Set Z) (t : ℝ) :
    D ∩ {x | (f x : UnitAddCircle) = (t : UnitAddCircle)} =
      ⋃ k : ℤ, D ∩ {x | f x = t + (k : ℝ)} := by
  rw [unitAddCircle_level_eq_iUnion_integer_levels, inter_iUnion]
public noncomputable def periodizedLevelLength (L : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, L (t + (k : ℝ))
private theorem iUnion_integer_Ico : (⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ) + 1)) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
private theorem pairwise_disjoint_integer_Ico :
    Pairwise (Disjoint on fun k : ℤ => Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨hxi, hxi'⟩ ⟨hxj, hxj'⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : i + 1 ≤ j := by omega
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hstep
    linarith
  · have hstep : j + 1 ≤ i := by omega
    have hcast : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hstep
    linarith
theorem measurable_periodizedLevelLength (L : ℝ → ℝ≥0∞) (hL : Measurable L) :
    Measurable (periodizedLevelLength L) :=
  Measurable.tsum (fun k : ℤ => hL.comp (measurable_id.add_const (k : ℝ)))
theorem lintegral_periodizedLevelLength (L : ℝ → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ t in Ico (0 : ℝ) 1, periodizedLevelLength L t = ∫⁻ t, L t := by
  unfold periodizedLevelLength
  have hm (k : ℤ) : AEMeasurable (fun t : ℝ => L (t + (k : ℝ)))
      (volume.restrict (Ico (0 : ℝ) 1)) :=
    (hL.comp (measurable_id.add_const (k : ℝ))).aemeasurable
  rw [lintegral_tsum hm]
  have hshift (k : ℤ) :
      ∫⁻ t in Ico (0 : ℝ) 1, L (t + (k : ℝ)) =
        ∫⁻ t in Ico (k : ℝ) ((k : ℝ) + 1), L t := by
    have h := (measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_emb
      (Homeomorph.addRight (k : ℝ)).isClosedEmbedding.measurableEmbedding L (Ico 0 1)
    simpa only [image_add_const_Ico, zero_add, add_comm (1 : ℝ) (k : ℝ)] using h
  simp_rw [hshift]
  rw [← lintegral_iUnion (fun _ : ℤ => measurableSet_Ico) pairwise_disjoint_integer_Ico,
    iUnion_integer_Ico, Measure.restrict_univ]
theorem ae_finite_periodizedLevelLength (L : ℝ → ℝ≥0∞) (hL : Measurable L)
    (hfinite : ∫⁻ t, L t < ∞) :
    ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1), periodizedLevelLength L t < ∞ := by
  apply ae_lt_top (measurable_periodizedLevelLength L hL)
  rw [lintegral_periodizedLevelLength L hL]
  exact hfinite.ne
theorem ae_finite_hausdorffMeasure_mod_one_levels
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (L : ℝ → ℝ≥0∞) (hL : Measurable L) (hfinite : ∫⁻ t, L t < ∞)
    (A H : ℝ → Set Z)
    (hcover : ∀ t, H t ⊆ ⋃ k : ℤ, A (t + (k : ℝ)))
    (hlength : ∀ r, (μH[1] : Measure Z) (A r) ≤ L r) :
    ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1), (μH[1] : Measure Z) (H t) < ∞ := by
  filter_upwards [ae_finite_periodizedLevelLength L hL hfinite] with t ht
  apply lt_of_le_of_lt _ ht
  calc
    (μH[1] : Measure Z) (H t) ≤ (μH[1] : Measure Z) (⋃ k : ℤ, A (t + (k : ℝ))) :=
      measure_mono (hcover t)
    _ ≤ ∑' k : ℤ, (μH[1] : Measure Z) (A (t + (k : ℝ))) := measure_iUnion_le _
    _ ≤ periodizedLevelLength L t := ENNReal.tsum_le_tsum (fun k => hlength (t + (k : ℝ)))
theorem ae_finite_hausdorffMeasure_scalar_mod_one_levels
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : Z → ℝ) (D : Set Z) (L : ℝ → ℝ≥0∞) (hL : Measurable L)
    (hfinite : ∫⁻ t, L t < ∞)
    (hlength : ∀ r, (μH[1] : Measure Z) (D ∩ {x | f x = r}) ≤ L r) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ico (0 : ℝ) 1),
      (μH[1] : Measure Z) (D ∩ {x | (f x : UnitAddCircle) = (t : UnitAddCircle)}) < ∞ := by
  apply ae_finite_hausdorffMeasure_mod_one_levels L hL hfinite
    (fun r => D ∩ {x | f x = r})
    (fun t => D ∩ {x | (f x : UnitAddCircle) = (t : UnitAddCircle)})
  · intro t
    rw [unitAddCircle_level_inter_eq_iUnion_integer_levels]
  · exact hlength
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoareaInput ===
section
open Set MeasureTheory Metric
open scoped ENNReal
namespace CircleDomainRigidity
public noncomputable def scalarLevelLength (D : Set ℂ) (f : ℂ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (μH[1] : Measure ℂ) (D ∩ {z | f z = t})
public def ScalarCoareaIdentity (D : Set ℂ) (f : ℂ → ℝ) : Prop :=
  AEMeasurable (scalarLevelLength D f) volume ∧
    (∫⁻ t, scalarLevelLength D f t) =
      ∫⁻ z in D, ENNReal.ofReal ‖fderiv ℝ f z‖
public def PlanarScalarCoarea : Prop :=
  ∀ (D : Set ℂ), IsOpen D → ∀ (f : ℂ → ℝ), ContDiffOn ℝ 1 f D →
    ScalarCoareaIdentity D f
public noncomputable def weightedScalarLevelLength (D : Set ℂ) (f : ℂ → ℝ)
    (q : ℂ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in D ∩ {z | f z = t}, q z ∂(μH[1] : Measure ℂ)
public noncomputable def weightedCircleLevelLength (D : Set ℂ) (f : ℂ → ℝ)
    (q : ℂ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in D ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)},
    q z ∂(μH[1] : Measure ℂ)
public def WeightedScalarCoareaIdentity (D : Set ℂ) (f : ℂ → ℝ)
    (q : ℂ → ℝ≥0∞) : Prop :=
  AEMeasurable (weightedScalarLevelLength D f q) volume ∧
    (∫⁻ t, weightedScalarLevelLength D f q t) =
      ∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖
public def WeightedPlanarScalarCoarea : Prop :=
  ∀ (D : Set ℂ), IsOpen D → ∀ (f : ℂ → ℝ), ContDiffOn ℝ 1 f D →
    ∀ (q : ℂ → ℝ≥0∞), Measurable q → WeightedScalarCoareaIdentity D f q
theorem WeightedPlanarScalarCoarea.unweighted
    (hcoarea : WeightedPlanarScalarCoarea) : PlanarScalarCoarea := by
  intro D hD f hf
  have h := hcoarea D hD f hf (fun _ => 1) measurable_const
  have hfun : weightedScalarLevelLength D f (fun _ => 1) = scalarLevelLength D f := by
    funext t
    simp only [weightedScalarLevelLength, scalarLevelLength, lintegral_one,
      Measure.restrict_apply_univ]
  refine ⟨?_, ?_⟩
  · simpa only [hfun] using h.1
  · simpa only [hfun, one_mul] using h.2
theorem measurableSet_scalar_level {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (t : ℝ) :
    MeasurableSet (D ∩ {z | f z = t}) := by
  classical
  have hm : Measurable (D.piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const hD.measurableSet
  have heq : D ∩ {z | f z = t} =
      D ∩ (D.piecewise f (fun _ => 0)) ⁻¹' {t} := by
    ext z
    by_cases hz : z ∈ D <;> simp [hz]
  rw [heq]
  exact hD.measurableSet.inter (hm (measurableSet_singleton t))
theorem weightedCircleLevelLength_eq_periodized {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (q : ℂ → ℝ≥0∞) (t : ℝ) :
    weightedCircleLevelLength D f q t =
      periodizedLevelLength (weightedScalarLevelLength D f q) t := by
  unfold weightedCircleLevelLength periodizedLevelLength weightedScalarLevelLength
  rw [unitAddCircle_level_inter_eq_iUnion_integer_levels]
  apply lintegral_iUnion (fun k : ℤ => measurableSet_scalar_level hD hf (t + (k : ℝ)))
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨_, hzi⟩ ⟨_, hzj⟩
  change f z = t + (i : ℝ) at hzi
  change f z = t + (j : ℝ) at hzj
  apply hij
  exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)
theorem lintegral_periodizedLevelLength_of_aemeasurable
    (L : ℝ → ℝ≥0∞) (hL : AEMeasurable L volume) :
    (∫⁻ t in Ico (0 : ℝ) 1, periodizedLevelLength L t) = ∫⁻ t, L t := by
  have htranslate (k : ℤ) :
      ∀ᵐ t ∂volume, L (t + (k : ℝ)) = hL.mk L (t + (k : ℝ)) :=
    (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae hL.ae_eq_mk
  have heq : periodizedLevelLength L =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      periodizedLevelLength (hL.mk L) := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr htranslate)] with t ht
    exact tsum_congr ht
  rw [lintegral_congr_ae heq, lintegral_periodizedLevelLength _ hL.measurable_mk,
    ← lintegral_congr_ae hL.ae_eq_mk]
theorem weighted_circle_coarea {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (q : ℂ → ℝ≥0∞)
    (hcoarea : WeightedScalarCoareaIdentity D f q) :
    AEMeasurable (weightedCircleLevelLength D f q)
        (volume.restrict (Ico (0 : ℝ) 1)) ∧
      (∫⁻ t in Ico (0 : ℝ) 1, weightedCircleLevelLength D f q t) =
        ∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ := by
  have heq : weightedCircleLevelLength D f q =
      periodizedLevelLength (weightedScalarLevelLength D f q) :=
    funext (weightedCircleLevelLength_eq_periodized hD hf q)
  rw [heq]
  constructor
  · apply AEMeasurable.restrict
    exact AEMeasurable.tsum (fun k : ℤ => hcoarea.1.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving)
  · rw [lintegral_periodizedLevelLength_of_aemeasurable _ hcoarea.1, hcoarea.2]
theorem lintegral_differentialNorm_le_area_add_energy (D : Set ℂ) (f : ℂ → ℝ) :
    (∫⁻ z in D, ENNReal.ofReal ‖fderiv ℝ f z‖) ≤
      volume D + ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  calc
    (∫⁻ z in D, ENNReal.ofReal ‖fderiv ℝ f z‖) ≤
        ∫⁻ z in D, (1 + ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) := by
      apply lintegral_mono
      intro z
      calc
        ENNReal.ofReal ‖fderiv ℝ f z‖ ≤
            ENNReal.ofReal (1 + ‖fderiv ℝ f z‖ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - 1)]
        _ = 1 + ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by norm_num) (sq_nonneg _), ENNReal.ofReal_one]
    _ = volume D + ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
      rw [lintegral_add_left measurable_const, lintegral_one, Measure.restrict_apply_univ]
theorem scalar_coarea_integral_lt_top {D : Set ℂ} {f : ℂ → ℝ}
    (hcoarea : ScalarCoareaIdentity D f) (harea : volume D < ∞)
    (henergy : (∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞) :
    (∫⁻ t, scalarLevelLength D f t) < ∞ := by
  rw [hcoarea.2]
  exact (lintegral_differentialNorm_le_area_add_energy D f).trans_lt
    (ENNReal.add_lt_top.mpr ⟨harea, henergy⟩)
theorem lintegral_weight_mul_differentialNorm_le_energies
    (D : Set ℂ) (f q : ℂ → ℝ) (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z) :
    (∫⁻ z in D, ENNReal.ofReal (q z) * ENNReal.ofReal ‖fderiv ℝ f z‖) ≤
      (∫⁻ z in D, ENNReal.ofReal (q z ^ 2)) +
        ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  calc
    (∫⁻ z in D, ENNReal.ofReal (q z) * ENNReal.ofReal ‖fderiv ℝ f z‖) ≤
        ∫⁻ z in D,
          (ENNReal.ofReal (q z ^ 2) + ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (hq0 z), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (q z - ‖fderiv ℝ f z‖), sq_nonneg (q z),
        sq_nonneg ‖fderiv ℝ f z‖]
    _ = _ := lintegral_add_left (hq.pow_const 2).ennreal_ofReal _
theorem weighted_circle_coarea_of_finite_energy
    (hcoarea : WeightedPlanarScalarCoarea) {D : Set ℂ} (hD : IsOpen D)
    {f q : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z)
    (hq2 : (∫⁻ z in D, ENNReal.ofReal (q z ^ 2)) < ∞)
    (hf2 : (∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞) :
    AEMeasurable (weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)))
        (volume.restrict (Ico (0 : ℝ) 1)) ∧
      (∫⁻ t in Ico (0 : ℝ) 1,
        weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t) =
        (∫⁻ z in D, ENNReal.ofReal (q z) * ENNReal.ofReal ‖fderiv ℝ f z‖) ∧
      (∫⁻ t in Ico (0 : ℝ) 1,
        weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t) < ∞ ∧
      ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
        weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t < ∞ := by
  obtain ⟨hmeas, heq⟩ := weighted_circle_coarea hD hf.continuousOn
    (fun z => ENNReal.ofReal (q z)) (hcoarea D hD f hf _ hq.ennreal_ofReal)
  have hfinite : (∫⁻ t in Ico (0 : ℝ) 1,
      weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t) < ∞ := by
    rw [heq]
    exact (lintegral_weight_mul_differentialNorm_le_energies D f q hq hq0).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hq2, hf2⟩)
  exact ⟨hmeas, heq, hfinite, ae_lt_top' hmeas hfinite.ne⟩
theorem ae_finite_hausdorffMeasure_scalar_mod_one_levels_of_aemeasurable
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : Z → ℝ) (D : Set Z) (L : ℝ → ℝ≥0∞) (hL : AEMeasurable L volume)
    (hfinite : (∫⁻ t, L t) < ∞)
    (hlength : ∀ t, (μH[1] : Measure Z) (D ∩ {z | f z = t}) ≤ L t) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ico (0 : ℝ) 1),
      (μH[1] : Measure Z) (D ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) < ∞ := by
  have hmkfinite : (∫⁻ t, hL.mk L t) < ∞ := by
    rwa [← lintegral_congr_ae hL.ae_eq_mk]
  have htranslate (k : ℤ) :
      ∀ᵐ t ∂volume, L (t + (k : ℝ)) = hL.mk L (t + (k : ℝ)) :=
    (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae hL.ae_eq_mk
  have hall : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
      ∀ k : ℤ, L (t + (k : ℝ)) = hL.mk L (t + (k : ℝ)) :=
    ae_restrict_of_ae (ae_all_iff.mpr htranslate)
  filter_upwards [ae_finite_periodizedLevelLength (hL.mk L) hL.measurable_mk hmkfinite,
    hall] with t ht heq
  apply lt_of_le_of_lt _ ht
  rw [unitAddCircle_level_inter_eq_iUnion_integer_levels]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => ?_)
  exact (hlength (t + (k : ℝ))).trans_eq (heq k)
theorem ae_finite_planar_mod_one_levels {D : Set ℂ} {f : ℂ → ℝ}
    (hcoarea : ScalarCoareaIdentity D f) (harea : volume D < ∞)
    (henergy : (∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ico (0 : ℝ) 1),
      (μH[1] : Measure ℂ) (D ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) < ∞ :=
  ae_finite_hausdorffMeasure_scalar_mod_one_levels_of_aemeasurable f D
    (scalarLevelLength D f) hcoarea.1
    (scalar_coarea_integral_lt_top hcoarea harea henergy) (fun _ => le_rfl)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCollarLevels ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem ennreal_mul_le_add_squares (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc
      a * b ≤ b * b := mul_le_mul' h le_rfl
      _ ≤ a ^ 2 + b ^ 2 := by rw [← pow_two]; exact le_add_self
  · calc
      a * b ≤ a * a := mul_le_mul' le_rfl h
      _ ≤ a ^ 2 + b ^ 2 := by rw [← pow_two]; exact le_self_add
theorem weighted_scalar_coarea_integral_lt_top
    {D : Set ℂ} {f : ℂ → ℝ} {q : ℂ → ℝ≥0∞}
    (hcoarea : WeightedScalarCoareaIdentity D f q) (hq : Measurable q)
    (hq2 : (∫⁻ z in D, q z ^ 2) < ∞)
    (hf2 : (∫⁻ z in D, (ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) < ∞) :
    (∫⁻ t, weightedScalarLevelLength D f q t) < ∞ := by
  rw [hcoarea.2]
  have hb : (∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖) ≤
      (∫⁻ z in D, q z ^ 2) + ∫⁻ z in D, (ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2 := by
    calc
      _ ≤ ∫⁻ z in D, (q z ^ 2 + (ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) :=
        lintegral_mono fun z => ennreal_mul_le_add_squares _ _
      _ = _ := lintegral_add_left (hq.pow_const 2) _
  exact hb.trans_lt (ENNReal.add_lt_top.mpr ⟨hq2, hf2⟩)
theorem exists_weighted_regular_level
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hcompact : HasCompactSupport f) (q : ℂ → ℝ≥0∞) (hq : Measurable q)
    (hq2 : (∫⁻ z in D, q z ^ 2) < ∞)
    (hf2 : (∫⁻ z in D, (ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) < ∞)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, IsPlanarRegularValue f t ∧ weightedScalarLevelLength D f q t < ∞ := by
  have hc := hcoarea D hD f (hf.of_le (by simp)).contDiffOn q hq
  have hfin := weighted_scalar_coarea_integral_lt_top hc hq hq2 hf2
  have hbad : volume {t | weightedScalarLevelLength D f q t = ∞} = 0 := by
    have ha := ae_lt_top' hc.1 hfin.ne
    rw [ae_iff] at ha
    simpa only [not_lt, top_le_iff] using ha
  have hcrit := hsard f hf hcompact
  have hnull : volume ((f '' {z | fderiv ℝ f z = 0}) ∪
      {t | weightedScalarLevelLength D f q t = ∞}) = 0 := measure_union_null hcrit hbad
  have hpositive : 0 < volume (Ioo a b \ ((f '' {z | fderiv ℝ f z = 0}) ∪
      {t | weightedScalarLevelLength D f q t = ∞})) := by
    rw [measure_sdiff_null hnull, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨t, ht, hgood⟩ := nonempty_of_measure_ne_zero hpositive.ne'
  refine ⟨t, ht, ?_, ?_⟩
  · intro z hz hzero
    exact hgood (Or.inl ⟨z, hzero, hz⟩)
  · exact lt_top_iff_ne_top.mpr (fun ht => hgood (Or.inr ht))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteWeightedCutoffs ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem smooth_compact_differential_energy {f : ℂ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcompact : HasCompactSupport f) :
    (∫⁻ z, (ENNReal.ofReal ‖fderiv ℝ f z‖) ^ 2) < ∞ := by
  have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).continuous
  have hcont : Continuous (fun z => ‖fderiv ℝ f z‖ ^ 2) := hd.norm.pow 2
  have hsupp : HasCompactSupport (fun z => ‖fderiv ℝ f z‖ ^ 2) := by
    apply hcompact.mono'
    intro z hz
    by_contra hzf
    have hd := fderiv_of_notMem_tsupport ℝ hzf
    apply hz
    change ‖fderiv ℝ f z‖ ^ 2 = 0
    rw [hd]
    simp
  have hint : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hfin := (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (fun z => sq_nonneg ‖fderiv ℝ f z‖))).mp hint.hasFiniteIntegral
  simpa only [ENNReal.ofReal_pow (norm_nonneg _)] using hfin
theorem exists_finite_weighted_regular_superlevel
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    {A O : Set ℂ} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O)
    (q : ℂ → ℝ≥0∞) (hq : Measurable q) (hq2 : (∫⁻ z, q z ^ 2) < ∞) :
    ∃ (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ z, f z ∈ Icc 0 1) ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ O ∧
      IsCompact {z | f z = t} ∧ IsPlanarRegularValue f t ∧
      frontier {z | t < f z} ⊆ {z | f z = t} ∧
      weightedScalarLevelLength univ f q t < ∞ := by
  obtain ⟨f, hf, hcompact, hsupp, hrange, hone⟩ := exists_smooth_planar_cutoff hA hO hAO
  obtain ⟨t, ht, hregular, hfinite⟩ := exists_weighted_regular_level hcoarea hsard isOpen_univ
    hf hcompact q hq (by simpa only [Measure.restrict_univ] using hq2)
    (by simpa only [Measure.restrict_univ] using smooth_compact_differential_energy hf hcompact)
    zero_lt_one
  have hclosure := closure_superlevel_subset_tsupport (f := f) ht.1
  refine ⟨f, t, hf, hcompact, hsupp, hrange, ht, isOpen_lt continuous_const hf.continuous,
    ?_, hcompact.of_isClosed_subset isClosed_closure hclosure, hclosure.trans hsupp,
    isCompact_nonzero_level hf.continuous hcompact ht.1.ne', hregular, ?_, hfinite⟩
  · intro z hz
    change t < f z
    rw [hone.self_of_nhdsSet z hz]
    exact ht.2
  · intro z hz
    exact (frontier_lt_subset_eq continuous_const hf.continuous hz).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScaledCutoffEnergy ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 public def dilatedCutoff (f : ℂ → ℝ) (r : ℝ) : ℂ → ℝ := fun z => f (r⁻¹ • z)
 theorem dilatedCutoff_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (dilatedCutoff f r) := hf.comp (contDiff_id.const_smul _)
 theorem dilatedCutoff_compact {f : ℂ → ℝ} (hs : HasCompactSupport f)
    {r : ℝ} (hr : r ≠ 0) : HasCompactSupport (dilatedCutoff f r) := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr)).unit
  exact hs.comp_homeomorph e
 theorem dilatedCutoff_fderiv {f : ℂ → ℝ} (hf : Differentiable ℝ f) (r : ℝ) (z : ℂ) :
    fderiv ℝ (dilatedCutoff f r) z = r⁻¹ • fderiv ℝ f (r⁻¹ • z) := by
  have hd := (hf (r⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul r⁻¹)
  change fderiv ℝ (f ∘ fun w : ℂ => r⁻¹ • w) z = _
  rw [hd.fderiv]
  ext w
  simp
 theorem smooth_cutoff_energy_integrable {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (fun z => ‖fderiv ℝ f z‖^2) := by
  have hd : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).continuous
  apply (hd.norm.pow 2).integrable_of_hasCompactSupport
  apply (hs.fderiv (𝕜 := ℝ)).mono'
  intro z hz
  by_contra hzero
  apply hz
  change ‖fderiv ℝ f z‖^2 = 0
  simp only [image_eq_zero_of_notMem_tsupport hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
 theorem dilatedCutoff_energy {f : ℂ → ℝ} (hf : Differentiable ℝ f)
    {r : ℝ} (hr : 0 < r) :
    (∫ z, ‖fderiv ℝ (dilatedCutoff f r) z‖^2) = ∫ z, ‖fderiv ℝ f z‖^2 := by
  simp_rw [dilatedCutoff_fderiv hf, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun z : ℂ => ‖fderiv ℝ f z‖^2) hr.le]
  simp only [Complex.finrank_real_complex, smul_eq_mul]
  field_simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AnnularCutoffs ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 public def unitAnnularCutoff : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
 theorem dilated_unitCutoff_one {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    dilatedCutoff unitAnnularCutoff r z = 1 := by
  apply unitAnnularCutoff.one_of_mem_closedBall
  simp only [unitAnnularCutoff, mem_closedBall, dist_zero_right]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using hz)
 theorem dilated_unitCutoff_support {r : ℝ} (hr : 0 < r) :
    support (dilatedCutoff unitAnnularCutoff r) ⊆ ball (0 : ℂ) (2*r) := by
  intro z hz
  have hh : r⁻¹ • z ∈ support (unitAnnularCutoff : ℂ → ℝ) := hz
  rw [unitAnnularCutoff.support_eq] at hh
  simp only [unitAnnularCutoff, mem_ball, dist_zero_right] at hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hh
  have hn := (inv_mul_lt_iff₀ hr).mp hh
  simpa only [mem_ball, dist_zero_right, mul_comm] using hn
 theorem dilated_unitCutoff_derivative_annulus {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : fderiv ℝ (dilatedCutoff unitAnnularCutoff r) z ≠ 0) :
    r ≤ ‖z‖ ∧ ‖z‖ ≤ 2*r := by
  have hd : fderiv ℝ (unitAnnularCutoff : ℂ → ℝ) (r⁻¹ • z) ≠ 0 := by
    intro hh
    apply hz
    rw [dilatedCutoff_fderiv ((unitAnnularCutoff.contDiff : ContDiff ℝ ∞ (unitAnnularCutoff : ℂ → ℝ)).differentiable (by simp)), hh, smul_zero]
  constructor
  · by_contra hn
    have hsmall : r⁻¹ • z ∈ ball (0 : ℂ) unitAnnularCutoff.rIn := by
      simp only [unitAnnularCutoff, mem_ball, dist_zero_right]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_lt_iff₀ hr).mpr (by simpa using (lt_of_not_ge hn))
    have he := unitAnnularCutoff.eventuallyEq_one_of_mem_ball hsmall
    exact hd (by simpa using he.fderiv_eq)
  · have hm := support_fderiv_subset ℝ hd
    rw [unitAnnularCutoff.tsupport_eq] at hm
    simp only [unitAnnularCutoff, mem_closedBall, dist_zero_right] at hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hm
    simpa only [mul_comm] using (inv_mul_le_iff₀ hr).mp hm
 theorem separated_dilatedCutoff_derivatives
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : 2*r < s) (z : ℂ) :
    fderiv ℝ (dilatedCutoff unitAnnularCutoff r) z = 0 ∨
      fderiv ℝ (dilatedCutoff unitAnnularCutoff s) z = 0 := by
  by_cases hz : fderiv ℝ (dilatedCutoff unitAnnularCutoff r) z = 0
  · exact Or.inl hz
  · right
    by_contra hw
    have ha := dilated_unitCutoff_derivative_annulus hr hz
    have hb := dilated_unitCutoff_derivative_annulus hs hw
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AnnularRadii ===
section
open Set Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 public def annularRadius (R : ℝ) (n : ℕ) : ℝ := R / 4^(n+1)
 theorem annularRadius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < annularRadius R n := by
  exact div_pos hR (pow_pos (by norm_num) _)
 theorem annularRadius_antitone {R : ℝ} (hR : 0 ≤ R) : Antitone (annularRadius R) := by
  intro i j hij
  exact div_le_div_of_nonneg_left hR (pow_pos (by norm_num) _)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 1))
 theorem annularRadius_separated {R : ℝ} (hR : 0 < R) {i j : ℕ} (hij : i < j) :
    2*annularRadius R j < annularRadius R i := by
  have hi : 0 < (4 : ℝ)^(i+1) := pow_pos (by norm_num) _
  have hj : 0 < (4 : ℝ)^(j+1) := pow_pos (by norm_num) _
  have hpow : (4 : ℝ)^(i+1)*4 ≤ 4^(j+1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  change 2*(R / 4^(j+1)) < R / 4^(i+1)
  rw [← mul_div_assoc, div_lt_div_iff₀ hj hi]
  nlinarith [mul_pos hR hi, mul_le_mul_of_nonneg_left hpow hR.le]
 theorem annularRadius_outer {R : ℝ} (hR : 0 < R) (n : ℕ) :
    2*annularRadius R n < R := by
  have hb := annularRadius_antitone hR.le (Nat.zero_le n)
  have hzero : annularRadius R 0 = R/4 := by simp [annularRadius]
  rw [hzero] at hb
  linarith
 theorem annular_cutoff_derivatives_disjoint {R : ℝ} (hR : 0 < R) (z : ℂ) (i j : ℕ)
    (hij : i ≠ j) :
    fderiv ℝ (dilatedCutoff unitAnnularCutoff (annularRadius R i)) z = 0 ∨
      fderiv ℝ (dilatedCutoff unitAnnularCutoff (annularRadius R j)) z = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (separated_dilatedCutoff_derivatives (annularRadius_pos hR j) (annularRadius_pos hR i)
      (annularRadius_separated hR h) z).symm
  · exact separated_dilatedCutoff_derivatives (annularRadius_pos hR i) (annularRadius_pos hR j)
      (annularRadius_separated hR h) z
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DisjointCutoffAverages ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 theorem norm_sq_sum_disjoint {I E : Type*} [NormedAddCommGroup E]
    (s : Finset I) (v : I → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i = 0 ∨ v j = 0) :
    ‖∑ i ∈ s, v i‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  classical
  by_cases hn : ∃ i ∈ s, v i ≠ 0
  · obtain ⟨i, hi, hvi⟩ := hn
    have hz (j) (hj : j ∈ s) (hji : j ≠ i) : v j = 0 := (h j hj i hi hji).resolve_right hvi
    rw [Finset.sum_eq_single i (fun j hj hji => hz j hj hji) (by simp [hi]),
      Finset.sum_eq_single i (fun j hj hji => by simp [hz j hj hji]) (by simp [hi])]
  · have hz (i) (hi : i ∈ s) : v i = 0 := by
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    rw [Finset.sum_eq_zero (fun i hi => hz i hi),
      Finset.sum_eq_zero (fun i hi => by simp [hz i hi])]
    simp
 public def cutoffAverage (f : ℕ → ℂ → ℝ) (N : ℕ) : ℂ → ℝ :=
    fun z => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i z
 theorem cutoffAverage_smooth (f : ℕ → ℂ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (N : ℕ) :
    ContDiff ℝ ∞ (cutoffAverage f N) :=
  contDiff_const.mul (ContDiff.sum (fun i _ => hf i))
 theorem cutoffAverage_fderiv (f : ℕ → ℂ → ℝ) (hf : ∀ i, Differentiable ℝ (f i)) (N : ℕ) (z : ℂ) :
    fderiv ℝ (cutoffAverage f N) z =
      (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, fderiv ℝ (f i) z := by
  exact ((HasFDerivAt.fun_sum (fun i _ => (hf i z).hasFDerivAt)).const_mul (N : ℝ)⁻¹).fderiv
 theorem cutoffAverage_compact (f : ℕ → ℂ → ℝ) (hs : ∀ i, HasCompactSupport (f i)) (N : ℕ) :
    HasCompactSupport (cutoffAverage f N) := by
  have hh : HasCompactSupport (fun z : ℂ => ∑ i ∈ Finset.range N, f i z) := by
    simpa only [Finset.sum_fn] using
      (HasCompactSupport.finset_sum (s := Finset.range N) (f := f) (fun i _ => hs i))
  change HasCompactSupport ((fun _ : ℂ => (N : ℝ)⁻¹) *
    (fun z : ℂ => ∑ i ∈ Finset.range N, f i z))
  exact hh.mul_left
 theorem cutoffAverage_mem_unit (f : ℕ → ℂ → ℝ)
    (hf : ∀ i z, f i z ∈ Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) (z : ℂ) :
    cutoffAverage f N z ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range N, f i z := Finset.sum_nonneg (fun i _ => (hf i z).1)
  have hsum1 : ∑ i ∈ Finset.range N, f i z ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hf i z).2)
      _ = _ := by simp
  change 0 ≤ (N : ℝ)⁻¹ * _ ∧ (N : ℝ)⁻¹ * _ ≤ 1
  exact ⟨mul_nonneg (inv_pos.mpr hn).le hsum0, (inv_mul_le_iff₀ hn).mpr (by simpa using hsum1)⟩
 theorem cutoffAverage_one (f : ℕ → ℂ → ℝ) {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hf : ∀ i ∈ Finset.range N, f i z = 1) : cutoffAverage f N z = 1 := by
  simp only [cutoffAverage, Finset.sum_congr rfl hf, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
 theorem cutoffAverage_energy (f : ℕ → ℂ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, HasCompactSupport (f i))
    (hdisj : ∀ z i j, i ≠ j → fderiv ℝ (f i) z = 0 ∨ fderiv ℝ (f j) z = 0)
    {C : ℝ} (hC : ∀ i, (∫ z, ‖fderiv ℝ (f i) z‖^2) = C)
    {N : ℕ} (hN : 0 < N) :
    (∫ z, ‖fderiv ℝ (cutoffAverage f N) z‖^2) = (N : ℝ)⁻¹*C := by
  have hdiff (i) : Differentiable ℝ (f i) := (hf i).differentiable (by simp)
  have he (z : ℂ) : ‖fderiv ℝ (cutoffAverage f N) z‖^2 =
      (N : ℝ)⁻¹^2 * ∑ i ∈ Finset.range N, ‖fderiv ℝ (f i) z‖^2 := by
    rw [cutoffAverage_fderiv f hdiff N, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), mul_pow]
    rw [norm_sq_sum_disjoint (Finset.range N) _ (fun i _ j _ hij => hdisj z i j hij)]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => smooth_cutoff_energy_integrable (hf i) (hs i))]
  simp only [hC, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmallEnergyCutoff ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 public def annularAverage (R : ℝ) (N : ℕ) : ℂ → ℝ :=
    cutoffAverage (fun i => dilatedCutoff unitAnnularCutoff (annularRadius R i)) N
 theorem annularAverage_smooth (R : ℝ) (N : ℕ) : ContDiff ℝ ∞ (annularAverage R N) :=
  cutoffAverage_smooth _ (fun _ => dilatedCutoff_smooth unitAnnularCutoff.contDiff _) N
 theorem annularAverage_compact {R : ℝ} (hR : 0 < R) (N : ℕ) :
    HasCompactSupport (annularAverage R N) :=
  cutoffAverage_compact _ (fun i => dilatedCutoff_compact unitAnnularCutoff.hasCompactSupport
    (annularRadius_pos hR i).ne') N
 theorem annularAverage_mem_unit (R : ℝ) {N : ℕ} (hN : 0 < N) (z : ℂ) :
    annularAverage R N z ∈ Icc (0 : ℝ) 1 :=
  cutoffAverage_mem_unit _ (fun _ _ => ⟨unitAnnularCutoff.nonneg, unitAnnularCutoff.le_one⟩) hN z
 theorem annularAverage_one {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hz : ‖z‖ ≤ annularRadius R N) : annularAverage R N z = 1 := by
  apply cutoffAverage_one _ hN
  intro i hi
  exact dilated_unitCutoff_one (annularRadius_pos hR i)
    (hz.trans (annularRadius_antitone hR.le (Finset.mem_range.mp hi).le))
 theorem annularAverage_tsupport {R : ℝ} (hR : 0 < R) (N : ℕ) :
    tsupport (annularAverage R N) ⊆ ball (0 : ℂ) R := by
  have hsub : support (annularAverage R N) ⊆ closedBall (0 : ℂ) (R/2) := by
    intro z hz
    by_contra hzout
    apply hz
    change (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, dilatedCutoff unitAnnularCutoff (annularRadius R i) z) = 0
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    by_contra hne
    have hzin := dilated_unitCutoff_support (annularRadius_pos hR i) hne
    have hb := annularRadius_antitone hR.le (Nat.zero_le i)
    have hzero : annularRadius R 0 = R/4 := by simp [annularRadius]
    rw [hzero] at hb
    apply hzout
    rw [mem_closedBall, dist_zero_right]
    have hzlt : ‖z‖ < 2*annularRadius R i := by simpa only [mem_ball, dist_zero_right] using hzin
    linarith
  have hcl : tsupport (annularAverage R N) ⊆ closedBall (0 : ℂ) (R/2) :=
    closure_minimal hsub isClosed_closedBall
  intro z hz
  have hh := hcl hz
  rw [mem_closedBall, dist_zero_right] at hh
  rw [mem_ball, dist_zero_right]
  linarith
 theorem annularAverage_energy {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) :
    (∫ z, ‖fderiv ℝ (annularAverage R N) z‖^2) =
      (N : ℝ)⁻¹ * ∫ z, ‖fderiv ℝ (unitAnnularCutoff : ℂ → ℝ) z‖^2 := by
  apply cutoffAverage_energy _
    (fun _ => dilatedCutoff_smooth unitAnnularCutoff.contDiff _)
    (fun i => dilatedCutoff_compact unitAnnularCutoff.hasCompactSupport (annularRadius_pos hR i).ne')
    (annular_cutoff_derivatives_disjoint hR)
    (fun i => dilatedCutoff_energy
      ((unitAnnularCutoff.contDiff : ContDiff ℝ ∞ (unitAnnularCutoff : ℂ → ℝ)).differentiable (by simp))
      (annularRadius_pos hR i)) hN
 theorem exists_small_energy_cutoff_zero {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ ball 0 R ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), f z = 1) ∧ (∫ z, ‖fderiv ℝ f z‖^2) < ε := by
  let C := ∫ z, ‖fderiv ℝ (unitAnnularCutoff : ℂ → ℝ) z‖^2
  have ht : Tendsto (fun N : ℕ => (N : ℝ)⁻¹*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
  obtain ⟨N, henergy, hN⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨annularAverage R N, annularAverage_smooth R N, annularAverage_compact hR N,
    annularAverage_tsupport hR N, annularAverage_mem_unit R hN, ?_, ?_⟩
  · filter_upwards [ball_mem_nhds (0 : ℂ) (annularRadius_pos hR N)] with z hz
    exact annularAverage_one hR hN (by simpa only [mem_ball, dist_zero_right] using (Metric.mem_ball.mp hz).le)
  · rw [annularAverage_energy hR hN]
    exact henergy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CenteredSmallCutoffs ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 public def translatedCutoff (f : ℂ → ℝ) (c : ℂ) : ℂ → ℝ := fun z => f (z-c)
 theorem translatedCutoff_fderiv {f : ℂ → ℝ} (hf : Differentiable ℝ f) (c z : ℂ) :
    fderiv ℝ (translatedCutoff f c) z = fderiv ℝ f (z-c) := by
  have hd := (hf (z-c)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  change fderiv ℝ (fun w : ℂ => f (w-c)) z = _
  simpa only [id_eq, Function.comp_def, ContinuousLinearMap.comp_id] using hd.fderiv
 theorem translatedCutoff_energy {f : ℂ → ℝ} (hf : Differentiable ℝ f) (c : ℂ) :
    (∫ z, ‖fderiv ℝ (translatedCutoff f c) z‖^2) = ∫ z, ‖fderiv ℝ f z‖^2 := by
  simp_rw [translatedCutoff_fderiv hf]
  exact integral_sub_right_eq_self (fun z : ℂ => ‖fderiv ℝ f z‖^2) c
 theorem exists_small_energy_cutoff (c : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ ball c R ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝 c, f z = 1) ∧ (∫ z, ‖fderiv ℝ f z‖^2) < ε := by
  obtain ⟨f, hf, hs, hsupport, hunit, hone, henergy⟩ := exists_small_energy_cutoff_zero hR hε
  let g := translatedCutoff f c
  have he : g = f ∘ (Homeomorph.addRight (-c)) := by
    funext z
    change f (z-c) = f (z + -c)
    rw [sub_eq_add_neg]
  refine ⟨g, hf.comp (contDiff_id.sub contDiff_const), ?_, ?_, (fun z => hunit (z-c)), ?_, ?_⟩
  · rw [he]
    exact hs.comp_homeomorph (Homeomorph.addRight (-c))
  · rw [he, tsupport_comp_eq_preimage]
    intro z hz
    change z + -c ∈ tsupport f at hz
    have hh := hsupport hz
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero] using hh
  · have ht : Tendsto (fun z : ℂ => z-c) (𝓝 c) (𝓝 0) := by
      simpa only [id_eq, sub_self] using
        (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 c) (𝓝 c)).sub_const c
    exact ht.eventually hone
  · rw [translatedCutoff_energy (hf.differentiable (by simp))]
    exact henergy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SummableEnergyCutoffs ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_cutoff_gradient_memLp {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    MemLp (fderiv ℝ f) 2 volume :=
  (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ))
 theorem smooth_cutoff_energy_eq_norm_sq {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ z, ‖fderiv ℝ f z‖^2) = (eLpNorm (fderiv ℝ f) 2 volume).toReal^2 := by
  have hm := smooth_cutoff_gradient_memLp hf hs
  simpa only [eLpNorm_norm] using integral_sq_eq_eLpNorm_toReal_sq hm.norm
 theorem exists_summable_energy_cutoffs
    (c : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hsum : Summable ε) :
    ∃ χ : ℕ → ℂ → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ ball (c n) (r n) ∧ (∀ z, χ n z ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ z in 𝓝 (c n), χ n z = 1) ∧ MemLp (fderiv ℝ (χ n)) 2 volume ∧
        (eLpNorm (fderiv ℝ (χ n)) 2 volume).toReal < ε n) ∧
      Summable (fun n => (eLpNorm (fderiv ℝ (χ n)) 2 volume).toReal) ∧
      (∑' n, (eLpNorm (fderiv ℝ (χ n)) 2 volume).toReal) ≤ ∑' n, ε n ∧
      (∀ᵐ z ∂volume, Summable (fun n => ‖fderiv ℝ (χ n) z‖)) := by
  choose χ hχ using fun n => exists_small_energy_cutoff (c n) (hr n) (sq_pos_of_pos (hε n))
  have hdata (n : ℕ) : ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      tsupport (χ n) ⊆ ball (c n) (r n) ∧ (∀ z, χ n z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝 (c n), χ n z = 1) ∧ MemLp (fderiv ℝ (χ n)) 2 volume ∧
      (eLpNorm (fderiv ℝ (χ n)) 2 volume).toReal < ε n := by
    obtain ⟨hf, hs, hsup, hu, ho, he⟩ := hχ n
    refine ⟨hf, hs, hsup, hu, ho, smooth_cutoff_gradient_memLp hf hs, ?_⟩
    rw [smooth_cutoff_energy_eq_norm_sq hf hs] at he
    nlinarith [hε n, ENNReal.toReal_nonneg (a := eLpNorm (fderiv ℝ (χ n)) 2 volume)]
  have hbound (n : ℕ) : (eLpNorm (fderiv ℝ (χ n)) 2 volume).toReal ≤ ε n := (hdata n).2.2.2.2.2.2.le
  have hsm : Summable (fun n => (eLpNorm (fderiv ℝ (χ n)) 2 volume).toReal) :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hbound hsum
  refine ⟨χ, hdata, hsm, hsm.tsum_le_tsum hbound hsum, ?_⟩
  have hfin : (∑' n, eLpNorm (fderiv ℝ (χ n)) 2 volume) < (⊤ : ℝ≥0∞) := by
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => ?_)) hsum.tsum_ofReal_lt_top
    rw [← ENNReal.ofReal_toReal (hdata n).2.2.2.2.2.1.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  exact summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (μ := volume)
    (f := fun n => fderiv ℝ (χ n)) (by norm_num) (fun n => (hdata n).2.2.2.2.2.1.aestronglyMeasurable) hfin.ne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2Series ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem l2_series_of_summable_norms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : ℕ → X → ℝ)
    (hg : ∀ n, MemLp (g n) 2 μ)
    (hs : Summable (fun n => (eLpNorm (g n) 2 μ).toReal)) :
    MemLp (fun z => ∑' n, g n z) 2 μ ∧
      (eLpNorm (fun z => ∑' n, g n z) 2 μ).toReal ≤
        ∑' n, (eLpNorm (g n) 2 μ).toReal := by
  let F : ℕ → Lp ℝ 2 μ := fun n => (hg n).toLp (g n)
  have hnorm : Summable (fun n => ‖F n‖) := by
    simpa only [F, Lp.norm_toLp] using hs
  have hfinite : (∑' n, ‖F n‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    have hh := hs.tsum_ofReal_lt_top
    have he (n : ℕ) : ENNReal.ofReal (eLpNorm (g n) 2 μ).toReal = eLpNorm (g n) 2 μ :=
      ENNReal.ofReal_toReal (hg n).eLpNorm_lt_top.ne
    simp_rw [he] at hh
    simpa only [F, Lp.enorm_toLp] using hh.ne
  have hvalues : ∀ᵐ z ∂μ, ∀ n, F n z = g n z :=
    ae_all_iff.mpr (fun n => (hg n).coeFn_toLp)
  have hae : (⇑(∑' n, F n) : X → ℝ) =ᵐ[μ] (fun z => ∑' n, g n z) := by
    filter_upwards [Lp.coeFn_tsum hfinite, hvalues] with z hz hv
    rw [hz]
    exact tsum_congr hv
  refine ⟨(Lp.memLp (∑' n, F n)).ae_eq hae, ?_⟩
  rw [← eLpNorm_congr_ae hae, ← Lp.norm_def]
  simpa only [F, Lp.norm_toLp] using norm_tsum_le_tsum_norm hnorm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2DominatingSubsequence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_L2_dominating_subsequence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x-g x) 2 μ) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (P : X → ℝ), Tendsto σ atTop atTop ∧ Measurable P ∧
      (∀ x, 0 ≤ P x) ∧ MemLp P 2 μ ∧ (∀ᵐ x ∂μ, ∀ n, |f (σ n) x| ≤ P x) := by
  let δ := fun n : ℕ => (1/2:ℝ)^n
  have hδ (n : ℕ) : 0 < δ n := pow_pos (by norm_num) n
  have hδs : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => (eLpNorm (fun x => f n x-g x) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp hlim
  have hchoose (n : ℕ) : ∃ k, n ≤ k ∧ (eLpNorm (fun x => f k x-g x) 2 μ).toReal ≤ δ n := by
    obtain ⟨k,hk,hke⟩ := ((eventually_ge_atTop n).and (ht.eventually (gt_mem_nhds (hδ n)))).exists
    exact ⟨k,hk,hke.le⟩
  choose σ hσ hb using hchoose
  have hσt : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  let e := fun n x => f (σ n) x-g x
  have he (n : ℕ) : MemLp (e n) 2 μ := (hf _).sub hg
  have hes : Summable (fun n => (eLpNorm (e n) 2 μ).toReal) :=
    hδs.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hb
  have hef : (∑' n, eLpNorm (e n) 2 μ) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => ?_)) hδs.tsum_ofReal_lt_top
    rw [← ENNReal.ofReal_toReal (he n).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hser := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2) (fun n => (he n).aestronglyMeasurable) hef
  have hn : Summable (fun n => (eLpNorm (fun x => ‖e n x‖) 2 μ).toReal) := by
    simpa only [eLpNorm_norm] using hes
  have hsum := (l2_series_of_summable_norms (fun n x => ‖e n x‖) (fun n => (he n).norm) hn).1
  let Q := fun x => ‖g x‖+∑' n, ‖e n x‖
  have hQ : MemLp Q 2 μ := hg.norm.add hsum
  have hQ0 (x : X) : 0 ≤ Q x := add_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))
  let P := fun x => max (hQ.aestronglyMeasurable.mk Q x) 0
  have hPQ : P =ᵐ[μ] Q := by
    filter_upwards [hQ.aestronglyMeasurable.ae_eq_mk] with x hx
    change max (hQ.aestronglyMeasurable.mk Q x) 0 = Q x
    rw [← hx,max_eq_left (hQ0 x)]
  refine ⟨σ,P,hσt,hQ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const,
    (fun _ => le_max_right _ _),hQ.ae_eq hPQ.symm,?_⟩
  filter_upwards [hPQ,hser] with x hx hxs
  intro n
  rw [hx]
  have heq : f (σ n) x = g x+e n x := by dsimp only [e]; ring
  calc
    _ = ‖f (σ n) x‖ := Real.norm_eq_abs _ |>.symm
    _ ≤ ‖g x‖+‖e n x‖ := by rw [heq]; exact norm_add_le _ _
    _ ≤ Q x := by
      dsimp only [Q]
      exact add_le_add_right (hxs.le_tsum n (fun _ _ => norm_nonneg _)) _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2DominatedAeSubsequence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_L2_dominated_ae_subsequence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x-g x) 2 μ) atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℕ) (P : X → ℝ), Tendsto ρ atTop atTop ∧ Measurable P ∧
      (∀ x, 0 ≤ P x) ∧ MemLp P 2 μ ∧
      (∀ᵐ x ∂μ, (∀ n, |f (ρ n) x| ≤ P x) ∧
        Tendsto (fun n => f (ρ n) x) atTop (𝓝 (g x))) := by
  obtain ⟨σ, P, hσ, hP, hP0, hPL, hdom⟩ := exists_L2_dominating_subsequence hf hg hlim
  have hmeasure : TendstoInMeasure μ (fun n => f (σ n)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun n => (hf (σ n)).aestronglyMeasurable) hg.aestronglyMeasurable (hlim.comp hσ)
  obtain ⟨τ, hτ, hconv⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨σ ∘ τ, P, hσ.comp hτ.tendsto_atTop, hP, hP0, hPL, ?_⟩
  filter_upwards [hdom, hconv] with x hxd hxc
  exact ⟨fun n => hxd (τ n), hxc⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyDominatedLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureFamilyModulus_zero_of_cover_two
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S T : Set A) (hcover : ∀ a, a ∈ S ∨ a ∈ T)
    (hS : measureFamilyModulus S Z σ (fun a => K a.val) = 0)
    (hT : measureFamilyModulus T Z σ (fun a => K a.val) = 0) :
    measureFamilyModulus A Z σ K = 0 := by
  apply measureFamilyModulus_zero_of_countable_cover σ K
    (fun b : Bool => if b then T else S)
  · intro a
    rcases hcover a with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · intro b
    cases b
    · exact hS
    · exact hT
lemma measureFamilyModulus_le_of_dominated_limit
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (f : ℕ → Z → ℝ) (g P : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n z, 0 ≤ f n z)
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hP : Measurable P) (hP0 : ∀ z, 0 ≤ P z) (hPL : MemLp P 2 σ)
    (hlim : ∀ᵐ z ∂σ, (∀ n, |f n z| ≤ P z) ∧
      Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤ ∫⁻ z, ENNReal.ofReal (g z)^2 ∂σ := by
  classical
  obtain ⟨N,hbad,hNm,hN0⟩ := exists_measurable_superset_of_null
    (show σ {z | ¬ ((∀ n, |f n z| ≤ P z) ∧
      Tendsto (fun n => f n z) atTop (𝓝 (g z)))} = 0 from hlim)
  let S : Set A := {a | (K a : Measure Z) N ≠ 0 ∨
    (∫⁻ z, ENNReal.ofReal (P z) ∂(K a : Measure Z)) = ∞}
  have hS : measureFamilyModulus S Z σ (fun a => K a.val) = 0 := by
    apply measureFamilyModulus_zero_of_cover_two σ (fun a : S => K a.val)
      {a | (K a.val : Measure Z) N ≠ 0}
      {a | (∫⁻ z, ENNReal.ofReal (P z) ∂(K a.val : Measure Z)) = ∞}
    · intro a
      exact a.property
    · exact measureFamilyModulus_zero_of_charges_null_set σ _ hNm hN0
        (fun a => a.property)
    · apply measureFamilyModulus_zero_of_infinite_integral σ _ hP.ennreal_ofReal
      · have he : (∫⁻ z, ENNReal.ofReal (P z)^2 ∂σ) =
            ENNReal.ofReal (∫ z, P z^2 ∂σ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hPL.integrable_sq
            (Eventually.of_forall (fun z => sq_nonneg (P z)))]
          apply lintegral_congr
          intro z
          exact (ENNReal.ofReal_pow (hP0 z) 2).symm
        rw [he]
        exact ENNReal.ofReal_ne_top
      · exact fun a => a.property
  apply measureFamilyModulus_le_admissible_off_null_family σ K S hS hg.ennreal_ofReal
  intro a has
  have hgood : (K a : Measure Z) N = 0 ∧
      (∫⁻ z, ENNReal.ofReal (P z) ∂(K a : Measure Z)) ≠ ∞ := by
    simpa only [S,mem_ofPred_eq,not_or,not_not] using has
  have hνgood : ∀ᵐ z ∂(K a : Measure Z), (∀ n, |f n z| ≤ P z) ∧
      Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    have hN : ∀ᵐ z ∂(K a : Measure Z), z ∉ N :=
      (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hgood.1)
    filter_upwards [hN] with z hz
    exact of_not_not (fun hn => hz (hbad hn))
  have hPi : Integrable P (K a : Measure Z) :=
    (lintegral_ofReal_ne_top_iff_integrable hP.aestronglyMeasurable
      (Eventually.of_forall hP0)).mp hgood.2
  have hfi (n : ℕ) : Integrable (f n) (K a : Measure Z) := by
    apply hPi.mono' (hf n).aestronglyMeasurable
    filter_upwards [hνgood] with z hz
    simpa only [Real.norm_eq_abs] using hz.1 n
  have hconv : Tendsto (fun n => ∫ z, f n z ∂(K a : Measure Z)) atTop
      (𝓝 (∫ z, g z ∂(K a : Measure Z))) := by
    apply tendsto_integral_of_dominated_convergence P (fun n => (hf n).aestronglyMeasurable)
      hPi
    · intro n
      filter_upwards [hνgood] with z hz
      simpa only [Real.norm_eq_abs] using hz.1 n
    · exact hνgood.mono (fun z hz => hz.2)
  have hgi : Integrable g (K a : Measure Z) := by
    apply hPi.mono' hg.aestronglyMeasurable
    filter_upwards [hνgood] with z hz
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hz.2)
      (Eventually.of_forall (fun n => hz.1 n))
  have hlower : (1 : ℝ) ≤ ∫ z, g z ∂(K a : Measure Z) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hconv
    filter_upwards [ha a] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n)
      (Eventually.of_forall (hf0 n))] at hn
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    simpa only [ENNReal.toReal_one,ENNReal.toReal_ofReal (integral_nonneg (hf0 n))] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlower
lemma measureFamilyModulus_le_of_L2_limit
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (f : ℕ → Z → ℝ) (g : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n z, 0 ≤ f n z)
    (hfL : ∀ n, MemLp (f n) 2 σ)
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgL : MemLp g 2 σ)
    (hlim : Tendsto (fun n => eLpNorm (fun z => f n z-g z) 2 σ) atTop (𝓝 0))
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤ ∫⁻ z, ENNReal.ofReal (g z)^2 ∂σ := by
  obtain ⟨ρ,P,hρ,hP,hP0,hPL,hpoint⟩ := exists_L2_dominated_ae_subsequence hfL hgL hlim
  exact measureFamilyModulus_le_of_dominated_limit σ K (fun n => f (ρ n)) g P
    (fun n => hf (ρ n)) (fun n => hf0 (ρ n)) hg hg0 hP hP0 hPL hpoint
    (fun a => hρ.eventually (ha a))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilySignedLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma measureFamilyModulus_le_of_signed_L2_limit
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (f : ℕ → Z → ℝ) (g : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n z, 0 ≤ f n z)
    (hfL : ∀ n, MemLp (f n) 2 σ) (hg : Measurable g) (hgL : MemLp g 2 σ)
    (hlim : Tendsto (fun n => eLpNorm (fun z => f n z-g z) 2 σ) atTop (𝓝 0))
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤ ENNReal.ofReal (‖hgL.toLp g‖^2) := by
  obtain ⟨ρ,P,hρ,hP,hP0,hPL,hpoint⟩ := exists_L2_dominated_ae_subsequence hfL hgL hlim
  have hp : ∀ᵐ z ∂σ, (∀ n, |f (ρ n) z| ≤ P z) ∧
      Tendsto (fun n => f (ρ n) z) atTop (𝓝 (max (g z) 0)) := by
    filter_upwards [hpoint] with z hz
    refine ⟨hz.1,?_⟩
    have h := hz.2.max (tendsto_const_nhds (x := (0 : ℝ)))
    convert h using 1
    funext n
    exact (max_eq_left (hf0 (ρ n) z)).symm
  have hmod := measureFamilyModulus_le_of_dominated_limit σ K
    (fun n => f (ρ n)) (fun z => max (g z) 0) P
    (fun n => hf (ρ n)) (fun n => hf0 (ρ n)) (hg.max measurable_const)
    (fun z => le_max_right _ _) hP hP0 hPL hp (fun a => hρ.eventually (ha a))
  refine hmod.trans ?_
  have heq : (∫⁻ z, ENNReal.ofReal (g z^2) ∂σ) = ENNReal.ofReal (‖hgL.toLp g‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgL.integrable_sq
      (Eventually.of_forall (fun z => sq_nonneg (g z)))]
    congr 1
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgL.coeFn_toLp] with z hz
    simp only [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [← heq]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (max (g z) 0)^2 ≤ ENNReal.ofReal (g z^2)
  by_cases hz : 0 ≤ g z
  · rw [max_eq_left hz,ENNReal.ofReal_pow hz]
  · rw [max_eq_right (le_of_not_ge hz)]
    simp only [ENNReal.ofReal_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    exact bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AdmissibleL2Convex ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
public def admissibleL2Classes {A Z : Type*} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) : Set (Lp ℝ 2 σ) :=
  {v | ∃ f : Z → ℝ, ∃ hf : MemLp f 2 σ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
    (∀ a, 1 ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(K a : Measure Z)) ∧ hf.toLp f = v}
lemma admissibleL2Classes_convex {A Z : Type*} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) : Convex ℝ (admissibleL2Classes σ K) := by
  intro v hv w hw a b ha hb hab
  obtain ⟨f,hf,hfm,hf0,hfa,rfl⟩ := hv
  obtain ⟨g,hg,hgm,hg0,hga,rfl⟩ := hw
  let h : Z → ℝ := fun z => a*f z+b*g z
  have hL : MemLp h 2 σ := (hf.const_mul a).add (hg.const_mul b)
  refine ⟨h,hL,measurable_const.mul hfm |>.add (measurable_const.mul hgm),
    fun z => add_nonneg (mul_nonneg ha (hf0 z)) (mul_nonneg hb (hg0 z)),?_,?_⟩
  · intro i
    have he : (fun z => ENNReal.ofReal (h z)) = fun z =>
        ENNReal.ofReal a * ENNReal.ofReal (f z) +
          ENNReal.ofReal b * ENNReal.ofReal (g z) := by
      funext z
      dsimp only [h]
      rw [ENNReal.ofReal_add (mul_nonneg ha (hf0 z)) (mul_nonneg hb (hg0 z)),
        ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
    rw [he]
    have hadd := lintegral_add_left (μ := (K i : Measure Z))
      (f := fun z => ENNReal.ofReal a * ENNReal.ofReal (f z))
      (g := fun z => ENNReal.ofReal b * ENNReal.ofReal (g z))
      (measurable_const.mul hfm.ennreal_ofReal)
    rw [hadd,lintegral_const_mul _ hfm.ennreal_ofReal,
      lintegral_const_mul _ hgm.ennreal_ofReal]
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal a + ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal a * ∫⁻ z, ENNReal.ofReal (f z) ∂(K i : Measure Z) +
          ENNReal.ofReal b * ∫⁻ z, ENNReal.ofReal (g z) ∂(K i : Measure Z) := by
        simpa only [mul_one] using add_le_add
          (mul_le_mul_right (hfa i) (ENNReal.ofReal a))
          (mul_le_mul_right (hga i) (ENNReal.ofReal b))
  · apply Lp.ext
    filter_upwards [hL.coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,
      Lp.coeFn_add (a • hf.toLp f) (b • hg.toLp g),
      Lp.coeFn_smul a (hf.toLp f),Lp.coeFn_smul b (hg.toLp g)] with z hz hfz hgz habz haz hbz
    rw [hz,habz]
    simp only [Pi.add_apply]
    rw [haz,hbz]
    simp only [Pi.smul_apply,smul_eq_mul,hfz,hgz]
    rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HilbertWeakConvexApproximation ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma mem_closure_convex_of_weak_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} {v : E} {S : Set E} (hS : Convex ℝ S)
    (hu : ∀ᶠ n in atTop, u n ∈ S)
    (hw : ∀ w : E, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ v w))) :
    v ∈ closure S := by
  by_contra hv
  obtain ⟨L,c,hL,hLv⟩ := geometric_hahn_banach_closed_point hS.closure isClosed_closure hv
  let w : E := (InnerProductSpace.toDual ℝ E).symm L
  have he (x : E) : inner ℝ x w = L x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hl : Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
    simpa only [he] using hw w
  have hvle : L v ≤ c := le_of_tendsto hl (hu.mono (fun n hn => (hL _ (subset_closure hn)).le))
  exact (not_lt_of_ge hvle) hLv
lemma exists_strong_approximation_of_convex_eventual_constraints
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} {v : E} (S : ℕ → Set E) (hS : ∀ n, Convex ℝ (S n))
    (hu : ∀ n, ∀ᶠ k in atTop, u k ∈ S n)
    (hw : ∀ w : E, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ v w))) :
    ∃ a : ℕ → E, (∀ n, a n ∈ S n) ∧ Tendsto a atTop (𝓝 v) := by
  have hex (n : ℕ) : ∃ x ∈ S n, dist x v < 1 / ((n : ℝ)+1) := by
    have hc := mem_closure_convex_of_weak_limit (hS n) (hu n) hw
    simpa only [dist_comm] using Metric.mem_closure_iff.mp hc
      (1 / ((n : ℝ)+1)) (by positivity)
  choose a ha hd using hex
  refine ⟨a,ha,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AdmissibleWeakLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma measureFamilyModulus_le_weak_limit
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S : ℕ → Set A) (hcover : ∀ a, ∀ᶠ n in atTop, a ∈ S n)
    (u : ℕ → Lp ℝ 2 σ) (v : Lp ℝ 2 σ)
    (hu : ∀ n, ∀ᶠ k in atTop, u k ∈ admissibleL2Classes σ (fun a : S n => K a.val))
    (hw : ∀ w : Lp ℝ 2 σ, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ v w))) :
    measureFamilyModulus A Z σ K ≤ ENNReal.ofReal (‖v‖^2) := by
  obtain ⟨a,ha,hav⟩ := exists_strong_approximation_of_convex_eventual_constraints
    (fun n => admissibleL2Classes σ (fun b : S n => K b.val))
    (fun n => admissibleL2Classes_convex σ _) hu hw
  choose f hf hfm hf0 hfa heq using ha
  have heLp : Tendsto (fun n => eLpNorm (fun z => f n z-v z) 2 σ) atTop (𝓝 0) := by
    have hh := hav.edist (tendsto_const_nhds (x := v))
    simp only [edist_self] at hh
    convert hh using 1
    funext n
    calc
      eLpNorm (fun z => f n z-v z) 2 σ =
          edist ((hf n).toLp (f n)) ((Lp.memLp v).toLp v) :=
        (Lp.edist_toLp_toLp (f n) v (hf n) (Lp.memLp v)).symm
      _ = edist (a n) v := by rw [heq n,Lp.toLp_coeFn]
  have hb := measureFamilyModulus_le_of_signed_L2_limit σ K f v hfm hf0 hf
    (Lp.stronglyMeasurable v).measurable (Lp.memLp v) heLp (fun b =>
      (hcover b).mono (fun n hn => hfa n ⟨b,hn⟩))
  simpa only [Lp.toLp_coeFn] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HilbertWeakSubsequence ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_hilbert_weak_subsequence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : E, ‖v‖ ≤ C ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ w : E, Tendsto (fun n => inner ℝ (u (σ n)) w) atTop (𝓝 (inner ℝ v w)) := by
  let a : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have ha (n : ℕ) : a n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) C := by
    simpa only [mem_preimage, mem_closedBall, dist_zero_right, a,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hu n
  obtain ⟨l, hl, σ, hσ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := E) 0 C).subseq_of_frequently_in
      (Frequently.of_forall ha)
  let v : E := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual l)
  refine ⟨v, ?_, σ, hσ, ?_⟩
  · have hn : ‖WeakDual.toStrongDual l‖ ≤ C := by
      simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hl
    exact ((InnerProductSpace.toDual ℝ E).symm.norm_map _).trans_le hn
  · intro w
    have he := (WeakDual.eval_continuous w).continuousAt.tendsto.comp hlim
    have hv : inner ℝ v w = l w := InnerProductSpace.toDual_symm_apply
    simpa only [a, comp_def, StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply,
      ← hv] using he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyBoundedSequence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma measureFamilyModulus_le_of_bounded_L2_sequence
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ]
    (K : A → FiniteMeasure Z) (f : ℕ → Z → ℝ)
    (hf : ∀ n, MemLp (f n) 2 σ) (hfm : ∀ n, Measurable (f n))
    (hf0 : ∀ n z, 0 ≤ f n z) {C : ℝ}
    (hnorm : ∀ n, ‖(hf n).toLp (f n)‖ ≤ C)
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    measureFamilyModulus A Z σ K ≤ ENNReal.ofReal (C^2) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (Lp ℝ 2 σ) := inferInstance
  obtain ⟨v,hv,ρ,hρ,hw⟩ := exists_hilbert_weak_subsequence
    (fun n => (hf n).toLp (f n)) C hnorm
  let S : ℕ → Set A := fun n => {a | ∀ k, n ≤ k →
    1 ≤ ∫⁻ z, ENNReal.ofReal (f k z) ∂(K a : Measure Z)}
  have hcover (a : A) : ∀ᶠ n in atTop, a ∈ S n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ha a)
    exact eventually_atTop.mpr ⟨N,fun n hn k hk => hN k (hn.trans hk)⟩
  have hu (n : ℕ) : ∀ᶠ k in atTop,
      (hf (ρ k)).toLp (f (ρ k)) ∈ admissibleL2Classes σ (fun a : S n => K a.val) := by
    filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    exact ⟨f (ρ k),hf (ρ k),hfm (ρ k),hf0 (ρ k),
      fun a => a.property (ρ k) hk,rfl⟩
  exact (measureFamilyModulus_le_weak_limit σ K S hcover
    (fun k => (hf (ρ k)).toLp (f (ρ k))) v hu hw).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg v) hv 2))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExtendedDensityL2 ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma lintegral_ofReal_toReal_eq_away_infinity
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (h : Z → ℝ≥0∞)
    (hnull : μ {z | h z = ∞} = 0) :
    (∫⁻ z, ENNReal.ofReal ((h z).toReal) ∂μ) = ∫⁻ z, h z ∂μ := by
  apply lintegral_congr_ae
  have he : ∀ᵐ z ∂μ, h z ≠ ∞ := by
    simpa only [ae_iff,not_not] using hnull
  exact he.mono (fun z hz => ENNReal.ofReal_toReal hz)
lemma extended_density_L2
    {Z : Type*} [MeasurableSpace Z] (σ : Measure Z)
    (h : Z → ℝ≥0∞) (hh : Measurable h) {D : ℝ} (hD : 0 ≤ D)
    (henergy : (∫⁻ z, h z^2 ∂σ) ≤ ENNReal.ofReal D) :
    Measurable (fun z => (h z).toReal) ∧
      ∃ hu : MemLp (fun z => (h z).toReal) 2 σ,
        ‖hu.toLp (fun z => (h z).toReal)‖^2 ≤ D ∧
        MeasurableSet {z | h z = ∞} ∧ σ {z | h z = ∞} = 0 := by
  have hm := hh.ennreal_toReal
  have hfinite : ∀ᵐ z ∂σ, h z ≠ ∞ := by
    have hs := ae_lt_top (hh.pow_const 2) (henergy.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hs] with z hz
    intro ht
    simp only [ht,ENNReal.top_pow (by norm_num : (2:ℕ) ≠ 0),lt_self_iff_false] at hz
  have hE : (∫⁻ z, ENNReal.ofReal ((h z).toReal^2) ∂σ) ≤ ENNReal.ofReal D := by
    refine (lintegral_mono (fun z => ?_)).trans henergy
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
  have hi : Integrable (fun z => (h z).toReal^2) σ :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => sq_nonneg ((h z).toReal)))).mpr
        (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  let hu : MemLp (fun z => (h z).toReal) 2 σ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  refine ⟨hm,hu,?_,hh (measurableSet_singleton ∞),?_⟩
  · have heq : (∫ z, (h z).toReal^2 ∂σ) = ‖hu.toLp (fun z => (h z).toReal)‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with z hz
      simp only [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun z => sq_nonneg ((h z).toReal))),heq] at hE
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp hE
  · simpa only [ae_iff,not_not] using hfinite
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyIncreasing ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma measureFamilyModulus_le_of_increasing_strict_bound
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ]
    (K : A → FiniteMeasure Z) (S : ℕ → Set A) (hmono : Monotone S)
    (hcover : ∀ a, ∃ n, a ∈ S n) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ n, measureFamilyModulus (S n) Z σ (fun a => K a.val) < ENNReal.ofReal D) :
    measureFamilyModulus A Z σ K ≤ ENNReal.ofReal D := by
  choose h hh ha he using (fun n => exists_admissible_of_modulus_lt σ
    (fun a : S n => K a.val) (hbound n))
  have hr (n : ℕ) := extended_density_L2 σ (h n) (hh n) hD (he n).le
  choose hm hu hnorm hNm hN0 using hr
  let N : Set Z := ⋃ n : ℕ, {z | h n z = ∞}
  have hN : MeasurableSet N := MeasurableSet.iUnion hNm
  have hσN : σ N = 0 := measure_iUnion_null hN0
  let B : Set A := {a | (K a : Measure Z) N ≠ 0}
  have hB : measureFamilyModulus B Z σ (fun a => K a.val) = 0 :=
    measureFamilyModulus_zero_of_charges_null_set σ _ hN hσN (fun a => a.property)
  rw [measureFamilyModulus_remove_null_family σ K B hB]
  have hn (n : ℕ) : ‖(hu n).toLp (fun z => (h n z).toReal)‖ ≤ Real.sqrt D := by
    nlinarith [hnorm n, norm_nonneg ((hu n).toLp (fun z => (h n z).toReal)),
      Real.sqrt_nonneg D,Real.sq_sqrt hD]
  have hb := measureFamilyModulus_le_of_bounded_L2_sequence σ
    (fun a : (Bᶜ : Set A) => K a.val) (fun n z => (h n z).toReal)
    hu hm (fun _ _ => ENNReal.toReal_nonneg) hn ?_
  · simpa only [Real.sq_sqrt hD] using hb
  · intro a
    obtain ⟨n,han⟩ := hcover a.val
    filter_upwards [eventually_ge_atTop n] with k hk
    have hνN : (K a.val : Measure Z) N = 0 := by
      simpa only [B,mem_compl_iff,mem_ofPred_eq,not_not] using a.property
    have hνk : (K a.val : Measure Z) {z | h k z = ∞} = 0 :=
      measure_mono_null (subset_iUnion (fun n => {z | h n z = ∞}) k) hνN
    rw [lintegral_ofReal_toReal_eq_away_infinity _ _ hνk]
    exact ha k ⟨a.val,hmono hk han⟩
lemma measureFamilyModulus_iUnion
    {A Z : Type*} [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ]
    (K : A → FiniteMeasure Z) (S : ℕ → Set A) (hmono : Monotone S)
    (hcover : ∀ a, ∃ n, a ∈ S n) :
    measureFamilyModulus A Z σ K =
      ⨆ n, measureFamilyModulus (S n) Z σ (fun a => K a.val) := by
  apply le_antisymm
  · by_contra hnot
    have hlt : (⨆ n, measureFamilyModulus (S n) Z σ (fun a => K a.val)) <
        measureFamilyModulus A Z σ K := lt_of_not_ge hnot
    obtain ⟨d,hd,hdm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hbound (n : ℕ) : measureFamilyModulus (S n) Z σ (fun a => K a.val) <
        ENNReal.ofReal (d : ℝ) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using (le_iSup
        (fun n => measureFamilyModulus (S n) Z σ (fun a => K a.val)) n).trans_lt hd
    have hb := measureFamilyModulus_le_of_increasing_strict_bound σ K S hmono hcover
      d.coe_nonneg hbound
    exact (not_lt_of_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)) hdm
  · apply iSup_le
    intro n
    apply measureFamilyModulus_mono_range
    rintro _ ⟨a,rfl⟩
    exact mem_range_self a.val
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ModulusFiniteBallCut ===
section
open Set Function Filter MeasureTheory TopologicalSpace Metric
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_modulus_finite_closedBall_cut
    {X Z : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ] (K : X → FiniteMeasure Z)
    {C : Set X} {c : ℝ≥0∞} (hc : c < measureFamilyModulus C Z σ (fun x => K x.val))
    {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, c < measureFamilyModulus
      ((C ∩ ⋃ j ∈ (↑(Finset.range (N+1)) : Set ℕ), closedBall (denseSeq X j) r) : Set X)
      Z σ (fun x => K x.val) := by
  let S : ℕ → Set C := fun N => {x | ∃ j ≤ N, dist x.val (denseSeq X j) ≤ r}
  have hm : Monotone S := by
    intro n m hnm x hx
    obtain ⟨j,hj,hxj⟩ := hx
    exact ⟨j,hj.trans hnm,hxj⟩
  have hu : ∀ x : C, ∃ n, x ∈ S n := by
    intro x
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) x.val r hr
    exact ⟨j,j,le_rfl,hj.le⟩
  rw [measureFamilyModulus_iUnion σ (fun x : C => K x.val) S hm hu] at hc
  obtain ⟨N,hN⟩ := lt_iSup_iff.mp hc
  refine ⟨N,?_⟩
  have hrange : range (fun x : S N => K x.val.val) =
      range (fun x : ((C ∩ ⋃ j ∈ (↑(Finset.range (N+1)) : Set ℕ),
        closedBall (denseSeq X j) r) : Set X) => K x.val) := by
    ext v
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨j,hj,hxj⟩ := x.property
      exact ⟨⟨x.val.val,x.val.property,mem_iUnion₂.mpr
        ⟨j,by simpa only [Finset.mem_coe,Finset.mem_range] using Nat.lt_succ_of_le hj,hxj⟩⟩,hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp x.property.2
      have hjN : j ≤ N := Nat.le_of_lt_succ (by simpa only [Finset.mem_coe,Finset.mem_range] using hj)
      exact ⟨⟨⟨x.val,x.property.1⟩,j,hjN,hxj⟩,hx⟩
  exact hN.trans_eq (measureFamilyModulus_eq_of_range_eq σ _ _ hrange)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteMeshCompactIntersection ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
lemma totallyBounded_diagonal_of_finite_mesh
    (C : ℕ → Set X) (hanti : Antitone C) (F : ℕ → Finset X)
    (hmesh : ∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1)))
    (x : ℕ → X) (hx : ∀ n, x n ∈ C n) : TotallyBounded (range x) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)).exists
  let E : Set X := (↑(F N) : Set X) ∪ (x '' (↑(Finset.range (N+1)) : Set ℕ))
  refine ⟨E,(F N).finite_toSet.union ((Finset.range (N+1)).finite_toSet.image x),?_⟩
  rintro y ⟨k,rfl⟩
  by_cases hk : N+1 ≤ k
  · have hm := hmesh N (hanti hk (hx k))
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hm
    apply mem_iUnion₂.mpr
    refine ⟨z,Or.inl hz,?_⟩
    exact (mem_closedBall.mp hxz).trans_lt hN
  · apply mem_iUnion₂.mpr
    refine ⟨x k,Or.inr ⟨k,by simpa only [Finset.mem_coe,Finset.mem_range] using lt_of_not_ge hk,rfl⟩,?_⟩
    simpa only [mem_ball,dist_self] using hε
lemma compact_iInter_of_finite_mesh [CompleteSpace X]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (F : ℕ → Finset X)
    (hmesh : ∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1))) :
    IsCompact (⋂ n, C n) := by
  have ht : TotallyBounded (⋂ n, C n) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)).exists
    refine ⟨F N,(F N).finite_toSet,?_⟩
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hmesh N (mem_iInter.mp hx (N+1)))
    exact mem_iUnion₂.mpr ⟨z,hz,(mem_closedBall.mp hxz).trans_lt hN⟩
  exact ht.isCompact_of_isClosed (isClosed_iInter hC)
lemma image_iInter_eq_iInter_closure_of_finite_mesh [CompleteSpace X]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (hanti : Antitone C)
    (F : ℕ → Finset X)
    (hmesh : ∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1)))
    (f : X → Y) (hf : Continuous f) :
    f '' (⋂ n, C n) = ⋂ n, closure (f '' C n) := by
  classical
  apply Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact mem_iInter.mpr (fun n => subset_closure (mem_image_of_mem f (mem_iInter.mp hx n)))
  · intro y hy
    have hex (n : ℕ) : ∃ x ∈ C n, dist (f x) y < 1/((n:ℝ)+1) := by
      obtain ⟨w,⟨x,hx,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hy n)
        (1/((n:ℝ)+1)) (by positivity)
      exact ⟨x,hx,by simpa only [dist_comm] using hw⟩
    choose x hx hd using hex
    have ht := totallyBounded_diagonal_of_finite_mesh C hanti F hmesh x hx
    have hk : IsCompact (closure (range x)) := ht.closure.isCompact_of_isClosed isClosed_closure
    obtain ⟨z,_,ρ,hρ,hlim⟩ := hk.isSeqCompact (fun n => subset_closure (mem_range_self n))
    have hz (n : ℕ) : z ∈ C n := by
      apply (hC n).mem_of_tendsto hlim
      filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
      exact hanti hk (hx (ρ k))
    have hfy : Tendsto (fun n => f (x (ρ n))) atTop (𝓝 y) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd (ρ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hρ.tendsto_atTop)
    have heq : f z = y := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hlim) hfy
    exact ⟨z,mem_iInter.mpr hz,heq⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ModulusFiniteMesh ===
section
open Set Function Filter MeasureTheory TopologicalSpace Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_modulus_finite_mesh
    {X Z : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ] (K : X → FiniteMeasure Z)
    {A : Set X} (hA : IsClosed A) {c : ℝ≥0∞}
    (hc : c < measureFamilyModulus A Z σ (fun x => K x.val)) :
    ∃ (C : ℕ → Set X) (F : ℕ → Finset X), C 0 = A ∧ (∀ n, IsClosed (C n)) ∧
      Antitone C ∧
      (∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1))) ∧
      ∀ n, c < measureFamilyModulus (C n) Z σ (fun x => K x.val) := by
  classical
  let Q := {C : Set X // IsClosed C ∧ c < measureFamilyModulus C Z σ (fun x => K x.val)}
  let cut (n : ℕ) (C : Q) : ℕ := Classical.choose
    (exists_modulus_finite_closedBall_cut σ K C.property.2 (r := 1/((n:ℝ)+1)) (by positivity))
  let U (n k : ℕ) : Set X :=
    ⋃ j ∈ (↑(Finset.range (k+1)) : Set ℕ), closedBall (denseSeq X j) (1/((n:ℝ)+1))
  have hU (n k : ℕ) : IsClosed (U n k) :=
    (Finset.range (k+1)).finite_toSet.isClosed_biUnion (fun j _ => isClosed_closedBall)
  let step (n : ℕ) (C : Q) : Q := ⟨C.val ∩ U n (cut n C),C.property.1.inter (hU n _),
    Classical.choose_spec
      (exists_modulus_finite_closedBall_cut σ K C.property.2 (r := 1/((n:ℝ)+1)) (by positivity))⟩
  let p : ℕ → Q := Nat.rec ⟨A,hA,hc⟩ step
  let C (n : ℕ) : Set X := (p n).val
  let F (n : ℕ) : Finset X := (Finset.range (cut n (p n)+1)).image (denseSeq X)
  have hs (n : ℕ) : C (n+1) = C n ∩ U n (cut n (p n)) := rfl
  refine ⟨C,F,rfl,fun n => (p n).property.1,?_,?_,fun n => (p n).property.2⟩
  · exact antitone_nat_of_succ_le (fun n => hs n ▸ inter_subset_left)
  · intro n x hx
    rw [hs n] at hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx.2
    apply mem_iUnion₂.mpr
    refine ⟨denseSeq X j,?_,hxj⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m7 : Prop := ∀ (T D : ℝ),
  OAI.CircleDomainRigidity.FiniteTransfer.upperRoot T D + OAI.CircleDomainRigidity.FiniteTransfer.lowerRoot T D = T
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m7
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 => h a0 a1 a2 a3 a4 a5 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
