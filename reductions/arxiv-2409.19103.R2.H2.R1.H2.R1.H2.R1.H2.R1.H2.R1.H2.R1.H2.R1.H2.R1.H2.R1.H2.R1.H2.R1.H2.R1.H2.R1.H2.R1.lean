import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Selection.GeometricIndexPeriod ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem translatedHalfPlaneRay_curve_add (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k n : ℤ) (t : DiskRayTime) :
    (translatedHalfPlaneRay γ hγ (k + n)).curve t =
      (translatedHalfPlaneRay γ hγ k).curve t + (n : ℂ) := by
  change diskRayComplex γ hγ.1 hγ.2.2.1 t + ((k + n : ℤ) : ℂ) =
    (diskRayComplex γ hγ.1 hγ.2.2.1 t + (k : ℂ)) + (n : ℂ)
  rw [Int.cast_add, add_assoc]
 theorem rayRightIndices_translate_iff (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (z : ℂ) (hz : 0 ≤ z.im) (k n : ℤ) :
    k + n ∈ rayRightIndices hsch γ hγ (z + (n : ℂ)) ↔ k ∈ rayRightIndices hsch γ hγ z := by
  constructor
  · intro hm
    have hza : 0 ≤ (z + (n : ℂ)).im := by simpa only [Complex.add_im, Complex.intCast_im, add_zero] using hz
    have hh := HalfPlaneRay.translated_right hsep
      (translatedHalfPlaneRay γ hγ (k + n)) (translatedHalfPlaneRay γ hγ k)
      (rayJordan_spec hsch γ hγ (k + n)) (rayJordan_spec hsch γ hγ k)
      (-(n : ℝ)) (fun t => by
        rw [translatedHalfPlaneRay_curve_add]
        push_cast
        simp only [add_neg_cancel_right]) hza hm
    simpa only [rayRightIndices, mem_ofPred_eq, Complex.ofReal_neg, Complex.ofReal_intCast,
      add_neg_cancel_right] using hh
  · intro hm
    have hh := HalfPlaneRay.translated_right hsep
      (translatedHalfPlaneRay γ hγ k) (translatedHalfPlaneRay γ hγ (k + n))
      (rayJordan_spec hsch γ hγ k) (rayJordan_spec hsch γ hγ (k + n))
      (n : ℝ) (fun t => by simpa only [Complex.ofReal_intCast] using
        translatedHalfPlaneRay_curve_add γ hγ k n t) hz hm
    simpa only [rayRightIndices, mem_ofPred_eq, Complex.ofReal_intCast] using hh
 theorem geometricRayIndex_translate (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet)
    (z : ℂ) (hz : 0 ≤ z.im) (n : ℤ) :
    geometricRayIndex hsch γ hγ (z + (n : ℂ)) = geometricRayIndex hsch γ hγ z + n := by
  have hza : 0 ≤ (z + (n : ℂ)).im := by simpa only [Complex.add_im, Complex.intCast_im, add_zero] using hz
  have h0 := geometricRayIndex_isGreatest hsch γ hγ z hz
  have h1 := geometricRayIndex_isGreatest hsch γ hγ (z + (n : ℂ)) hza
  apply le_antisymm
  · have hm : geometricRayIndex hsch γ hγ (z + (n : ℂ)) - n ∈ rayRightIndices hsch γ hγ z := by
      apply (rayRightIndices_translate_iff hsch hsep γ hγ z hz _ n).mp
      simpa only [sub_add_cancel] using h1.1
    have hb := h0.2 hm
    omega
  · exact h1.2 ((rayRightIndices_translate_iff hsch hsep γ hγ z hz _ n).mpr h0.1)
 public def ClosedUpperHalfPlane.translate (z : ClosedUpperHalfPlane) (n : ℤ) : ClosedUpperHalfPlane :=
  ⟨z.val + (n : ℂ), by simpa only [Complex.add_im, Complex.intCast_im, add_zero] using z.property⟩
 theorem meanGeometricIndex_translate (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K) (z : ClosedUpperHalfPlane) (n : ℤ) :
    meanGeometricIndex hsch K hKS η (z.translate n) = meanGeometricIndex hsch K hKS η z + (n : ℝ) := by
  have hi := integrable_geometricRayIndex hsch hsep K hK hKS η z
  simp only [meanGeometricIndex, ClosedUpperHalfPlane.translate,
    geometricRayIndex_translate hsch hsep _ _ _ z.property, Int.cast_add,
    integral_add hi (integrable_const (n : ℝ)), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanIndexCircle ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem diskRayProjection_eq_implies_translate
    (z w : ClosedUpperHalfPlane) (h : diskRayProjection z.val = diskRayProjection w.val) :
    ∃ n : ℤ, z = w.translate n := by
  have hi : z.val.im = w.val.im := by
    have hn := congrArg norm h
    rw [diskRayProjection_norm, diskRayProjection_norm] at hn
    have he := Real.exp_injective hn
    linarith
  have hr : (z.val.re : UnitAddCircle) = (w.val.re : UnitAddCircle) := by
    simpa only [diskRayProjection_argument] using congrArg normalizedArgument h
  obtain ⟨n, hn⟩ := (addCircle_eq_iff_exists_int 1 z.val.re w.val.re).mp hr
  refine ⟨n, Subtype.ext ?_⟩
  apply Complex.ext
  · simpa only [ClosedUpperHalfPlane.translate, Complex.add_re, Complex.intCast_re, mul_one] using hn
  · simpa only [ClosedUpperHalfPlane.translate, Complex.add_im, Complex.intCast_im, add_zero] using hi
 theorem meanGeometricIndex_mod_eq_of_projection_eq
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (z w : ClosedUpperHalfPlane)
    (h : diskRayProjection z.val = diskRayProjection w.val) :
    (meanGeometricIndex hsch K hKS η z : UnitAddCircle) =
      (meanGeometricIndex hsch K hKS η w : UnitAddCircle) := by
  obtain ⟨n, rfl⟩ := diskRayProjection_eq_implies_translate z w h
  apply (addCircle_eq_iff_exists_int 1 _ _).mpr
  exact ⟨n, by simpa only [mul_one] using meanGeometricIndex_translate hsch hsep K hK hKS η w n⟩
 public def diskMeanCircle (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (w : ℂ) : UnitAddCircle :=
  if h : ∃ z : ClosedUpperHalfPlane, diskRayProjection z.val = w then
    (meanGeometricIndex hsch K hKS η (Classical.choose h) : UnitAddCircle) else 0
 theorem diskMeanCircle_projection
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (z : ClosedUpperHalfPlane) :
    diskMeanCircle hsch K hKS η (diskRayProjection z.val) =
      (meanGeometricIndex hsch K hKS η z : UnitAddCircle) := by
  have hex : ∃ w : ClosedUpperHalfPlane, diskRayProjection w.val = diskRayProjection z.val := ⟨z, rfl⟩
  rw [diskMeanCircle, dif_pos hex]
  exact meanGeometricIndex_mod_eq_of_projection_eq hsch hsep K hK hKS η
    (Classical.choose hex) z (Classical.choose_spec hex)
 theorem diskMeanCircle_eq_local_mean
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (Q Ψ : ℂ → ℂ) (z : ℂ)
    (hz : 0 ≤ (Ψ z).im) (hproj : diskRayProjection (Ψ z) = Q z) :
    diskMeanCircle hsch K hKS η (Q z) =
      (liftedMeanGeometricIndex hsch K hKS η Ψ z : UnitAddCircle) := by
  rw [liftedMeanGeometricIndex_eq hsch K hKS η Ψ z hz, ← hproj]
  exact diskMeanCircle_projection hsch hsep K hK hKS η ⟨Ψ z, hz⟩
 theorem continuousOn_diskMeanCircle_comp
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) {S : Set ℂ} (Q Ψ : ℂ → ℂ)
    (hΨ : ContinuousOn Ψ S) (hpos : ∀ z ∈ S, 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ S, diskRayProjection (Ψ z) = Q z)
    (hmiss : ∀ z ∈ S, ∀ᵐ γ : K ∂(η : Measure K), Q z ∉ range γ.val) :
    ContinuousOn (diskMeanCircle hsch K hKS η ∘ Q) S := by
  have hm := continuousOn_liftedMeanGeometricIndex hsch hsep K hK hKS η Ψ hΨ hpos
    (fun z hz => by simpa only [hproj z hz] using hmiss z hz)
  have hc := (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn hm
  apply hc.congr
  intro z hz
  exact diskMeanCircle_eq_local_mean hsch hsep K hK hKS η Q Ψ z (hpos z hz) (hproj z hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanBranchAtlas ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_bounded_mean_branch_atlas
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    (S U : Set Sphere) (hS : IsOpen S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hmiss : ∀ x ∈ U ∩ S, ∀ᵐ γ : K ∂(η : Measure K), F x ∉ range γ.val) :
    ∃ (I : Type) (_ : Countable I) (V : I → Set Sphere) (a M : I → ℝ)
      (u : I → Sphere → ℝ),
      S ⊆ ⋃ i, V i ∧
      (∀ i, IsOpen (V i) ∧ closure (V i) ⊆ S) ∧
      (∀ i, ContinuousOn (fun x => logarithmicCutChart (a i) (F x)) (closure (V i))) ∧
      (∀ i x, |u i x| ≤ M i) ∧
      (∀ i, ContinuousOn (u i) (U ∩ V i)) ∧
      (∀ i x, x ∈ V i →
        u i x = meanGeometricIndex hsch K hKS η
          (upperHalfPlaneClamp (logarithmicCutChart (a i) (F x)))) ∧
      (∀ i x, x ∈ V i → (u i x : UnitAddCircle) = diskMeanCircle hsch K hKS η (F x)) := by
  obtain ⟨T, V, a, R, _, hTc, hcover, hlocal⟩ :=
    exists_countable_bounded_logarithmic_cover F S hS h0 h1
  let : Countable T := hTc
  let L : T → Sphere → ClosedUpperHalfPlane := fun i x =>
    upperHalfPlaneClamp (logarithmicCutChart (a i.val) (F x))
  let v : T → Sphere → ℝ := fun i x => meanGeometricIndex hsch K hKS η (L i x)
  have hbound (i : T) : ∃ M : ℝ, ∀ x ∈ V i.val, |v i x| ≤ M := by
    apply bounded_meanGeometricIndex_on_chart hsch K hK hKS η (V i.val) (L i) (R i.val)
    intro x hx
    dsimp only [L]
    rw [upperHalfPlaneClamp_val ((hlocal i.val i.property).2.2.2.2.2.1 x (subset_closure hx))]
    exact (hlocal i.val i.property).2.2.2.2.1 x (subset_closure hx)
  choose M hM using hbound
  let u : T → Sphere → ℝ := fun i => localBranchRepresentative (V i.val) (v i)
  have hMn (i : T) : 0 ≤ M i :=
    (abs_nonneg (v i i.val)).trans (hM i i.val (hlocal i.val i.property).2.1)
  have hcont (i : T) : ContinuousOn (v i) (U ∩ V i.val) := by
    have hL : ContinuousOn (L i) (closure (V i.val)) :=
      continuous_upperHalfPlaneClamp.comp_continuousOn (hlocal i.val i.property).2.2.2.1
    intro x hx
    have hxcl := subset_closure hx.2
    have hxS := (hlocal i.val i.property).2.2.1 hxcl
    have hp : diskRayProjection (L i x).val = F x := by
      dsimp only [L]
      rw [upperHalfPlaneClamp_val ((hlocal i.val i.property).2.2.2.2.2.1 x hxcl)]
      exact (hlocal i.val i.property).2.2.2.2.2.2 x hxcl
    have hm := continuousAt_meanGeometricIndex hsch hsep K hK hKS η (L i x)
      (by simpa only [hp] using hmiss x ⟨hx.1, hxS⟩)
    exact hm.comp_continuousWithinAt ((hL x hxcl).mono (inter_subset_right.trans subset_closure))
  refine ⟨T, inferInstance, (fun i => V i.val), (fun i => a i.val), M, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨i, hiT⟩, hxi⟩
  · intro i
    exact ⟨(hlocal i.val i.property).1, (hlocal i.val i.property).2.2.1⟩
  · intro i
    exact (hlocal i.val i.property).2.2.2.1
  · intro i x
    exact localBranchRepresentative_bound (D := univ) (hMn i)
      (fun x hx => hM i x hx.2) x (mem_univ x)
  · intro i
    exact localBranchRepresentative_continuousOn (hcont i)
  · intro i x hx
    exact indicator_of_mem hx (v i)
  · intro i x hx
    have hp : diskRayProjection (L i x).val = F x := by
      dsimp only [L]
      rw [upperHalfPlaneClamp_val ((hlocal i.val i.property).2.2.2.2.2.1 x (subset_closure hx))]
      exact (hlocal i.val i.property).2.2.2.2.2.2 x (subset_closure hx)
    change (((V i.val).indicator (v i) x : ℝ) : UnitAddCircle) = _
    rw [indicator_of_mem hx]
    exact hp ▸ (diskMeanCircle_projection hsch hsep K hK hKS η (L i x)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalBandTransitions ===
section
open Set Function Filter
open scoped Topology
namespace CircleDomainRigidity
theorem clusterGraph_add_const_of_eventuallyEq
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {D : Set X} {f g : X → ℝ} {x : X} {c : ℝ}
    (heq : g =ᶠ[𝓝[D] x] fun y => f y + c) (t : ℝ) :
    (x, t + c) ∈ clusterGraph D g ↔ (x, t) ∈ clusterGraph D f := by
  simp only [mem_clusterGraph_iff_mapClusterPt]
  constructor
  · intro ht
    have h := (ht.congrFun heq).continuousAt_comp
      (continuousAt_id.sub_const c)
    simpa only [Function.comp_def, id_eq, add_sub_cancel_right] using h
  · intro ht
    have h := ht.continuousAt_comp (continuousAt_id.add_const c)
    exact h.congrFun heq.symm
theorem intervalBand_add_const_of_eventuallyEq
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {D : Set X} {f g : X → ℝ} {x : X} {c : ℝ}
    (heq : g =ᶠ[𝓝[D] x] fun y => f y + c) (t : ℝ) :
    (x, t + c) ∈ intervalFiberHull (clusterGraph D g) ↔
      (x, t) ∈ intervalFiberHull (clusterGraph D f) := by
  constructor
  · intro ht
    obtain ⟨a, b, s, ha, hb, hs, ht⟩ := mem_intervalFiberHull_iff.mp ht
    have ha' : (x, (a - c) + c) ∈ clusterGraph D g := by simpa using ha
    have hb' : (x, (b - c) + c) ∈ clusterGraph D g := by simpa using hb
    exact mem_intervalFiberHull_iff.mpr ⟨a - c, b - c, s,
      (clusterGraph_add_const_of_eventuallyEq heq _).mp ha',
      (clusterGraph_add_const_of_eventuallyEq heq _).mp hb', hs, by nlinarith [ht]⟩
  · intro ht
    obtain ⟨a, b, s, ha, hb, hs, ht⟩ := mem_intervalFiberHull_iff.mp ht
    exact mem_intervalFiberHull_iff.mpr ⟨a + c, b + c, s,
      (clusterGraph_add_const_of_eventuallyEq heq _).mpr ha,
      (clusterGraph_add_const_of_eventuallyEq heq _).mpr hb, hs, by nlinarith [ht]⟩
theorem circleBand_fiber_eq_of_eventually_add_int
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {D : Set X} {f g : X → ℝ} {x : X} {k : ℤ}
    (heq : g =ᶠ[𝓝[D] x] fun y => f y + (k : ℝ)) :
    {θ : UnitAddCircle | (x, θ) ∈ circleBandGraph D g} =
      {θ | (x, θ) ∈ circleBandGraph D f} := by
  have hadd (a : ℝ) : ((a + (k : ℝ) : ℝ) : UnitAddCircle) = (a : UnitAddCircle) :=
    unitAddCircle_eq_iff_exists_int.mpr ⟨k, rfl⟩
  ext θ
  constructor
  · rintro ⟨⟨y, a⟩, ha, he⟩
    have hy : y = x := congrArg Prod.fst he
    subst y
    have ha' : (x, (a - (k : ℝ)) + (k : ℝ)) ∈ intervalFiberHull (clusterGraph D g) := by
      simpa using ha
    refine ⟨(x, a - (k : ℝ)), (intervalBand_add_const_of_eventuallyEq heq _).mp ha', ?_⟩
    change (x, ((a - (k : ℝ) : ℝ) : UnitAddCircle)) = (x, θ)
    have hc := hadd (a - (k : ℝ))
    have hs : ((a - (k : ℝ) : ℝ) : UnitAddCircle) = θ := by
      have hc' : (a : UnitAddCircle) = ((a - (k : ℝ) : ℝ) : UnitAddCircle) := by
        simpa only [sub_add_cancel] using hc
      exact hc'.symm.trans (congrArg Prod.snd he)
    exact congrArg (fun θ => (x, θ)) hs
  · rintro ⟨⟨y, a⟩, ha, he⟩
    have hy : y = x := congrArg Prod.fst he
    subst y
    refine ⟨(x, a + (k : ℝ)), (intervalBand_add_const_of_eventuallyEq heq _).mpr ha, ?_⟩
    change (x, ((a + (k : ℝ) : ℝ) : UnitAddCircle)) = (x, θ)
    exact Prod.ext rfl ((hadd a).trans (congrArg Prod.snd he))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanBranchTransitions ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem mean_logarithmic_branches_eventually_add_int
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) {X : Type*} [TopologicalSpace X]
    (Q : X → ℂ) (a b : ℝ) (x : X)
    (ha : ContinuousAt (fun y => logarithmicCutChart a (Q y)) x)
    (hb : ContinuousAt (fun y => logarithmicCutChart b (Q y)) x) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 x,
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart b (Q y))) =
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart a (Q y))) + k := by
  have hquot (c : ℝ) (y : X) :
      ((logarithmicCutChart c (Q y)).re : UnitAddCircle) = normalizedArgument (Q y) := by
    simp only [logarithmicCutChart, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, AddCircle.coe_equivIco]
  obtain ⟨k, hk⟩ := FiniteTransfer.eventually_lifts_differ_by_integer
    (Complex.continuous_re.continuousAt.comp hb) (Complex.continuous_re.continuousAt.comp ha)
    (Eventually.of_forall (fun y => (hquot b y).trans (hquot a y).symm))
  refine ⟨k, hk.mono fun y hy => ?_⟩
  have he : upperHalfPlaneClamp (logarithmicCutChart b (Q y)) =
      (upperHalfPlaneClamp (logarithmicCutChart a (Q y))).translate k := by
    apply Subtype.ext
    apply Complex.ext
    · simpa only [upperHalfPlaneClamp, ClosedUpperHalfPlane.translate,
        Complex.add_re, Complex.intCast_re, Function.comp_apply] using hy
    · simp [upperHalfPlaneClamp, ClosedUpperHalfPlane.translate, logarithmicCutChart]
  rw [he, meanGeometricIndex_translate hsch hsep K hK hKS η]
 theorem perturbed_mean_branches_eventually_add_int
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) {X : Type*} [TopologicalSpace X]
    (Q : X → ℂ) (a b : ℝ) (x : X)
    (ha : ContinuousAt (fun y => logarithmicCutChart a (Q y)) x)
    (hb : ContinuousAt (fun y => logarithmicCutChart b (Q y)) x)
    (r u v : X → ℝ)
    (hu : u =ᶠ[𝓝 x] fun y =>
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart a (Q y))) + r y)
    (hv : v =ᶠ[𝓝 x] fun y =>
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart b (Q y))) + r y) :
    ∃ k : ℤ, v =ᶠ[𝓝 x] fun y => u y + k := by
  obtain ⟨k, hk⟩ := mean_logarithmic_branches_eventually_add_int hsch hsep K hK hKS η Q a b x ha hb
  refine ⟨k, ?_⟩
  filter_upwards [hk, hu, hv] with y hy huy hvy
  rw [huy, hvy, hy]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PeriodBandGraph ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
public def periodBandGraph {ι : Type*} (D M : Set Sphere) (b : Sphere)
    (V : ι → Set Sphere) (f : ι → Sphere → ℝ) : Set (Sphere × UnitAddCircle) :=
  {p | p.1 ∈ M ∧ (p.1 = b ∨ ∃ i, p.1 ∈ V i ∧ p ∈ circleBandGraph D (f i))}
theorem periodBandGraph_on_patch {ι : Type*}
    (D M : Set Sphere) (b : Sphere) (V : ι → Set Sphere) (f : ι → Sphere → ℝ)
    (hmiss : ∀ i, b ∉ V i)
    (hcompat : ∀ i j x, x ∈ V i → x ∈ V j → ∀ θ,
      (x, θ) ∈ circleBandGraph D (f i) ↔ (x, θ) ∈ circleBandGraph D (f j))
    {i : ι} {x : Sphere} (hx : x ∈ V i) (θ : UnitAddCircle) :
    (x, θ) ∈ periodBandGraph D M b V f ↔ x ∈ M ∧ (x, θ) ∈ circleBandGraph D (f i) := by
  constructor
  · rintro ⟨hxM, rfl | ⟨j, hxj, hj⟩⟩
    · exact (hmiss i hx).elim
    · exact ⟨hxM, (hcompat j i x hxj hx θ).mp hj⟩
  · rintro ⟨hxM, hi⟩
    exact ⟨hxM, Or.inr ⟨i, hx, hi⟩⟩
theorem isClosed_periodBandGraph {ι : Type*}
    (D M : Set Sphere) (hM : IsClosed M) (b : Sphere)
    (V : ι → Set Sphere) (hV : ∀ i, IsOpen (V i)) (hmiss : ∀ i, b ∉ V i)
    (hcover : M \ {b} ⊆ ⋃ i, V i)
    (f : ι → Sphere → ℝ) (bound : ι → ℝ)
    (hbound : ∀ i x, x ∈ D → |f i x| ≤ bound i)
    (hcompat : ∀ i j x, x ∈ V i → x ∈ V j → ∀ θ,
      (x, θ) ∈ circleBandGraph D (f i) ↔ (x, θ) ∈ circleBandGraph D (f j)) :
    IsClosed (periodBandGraph D M b V f) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  by_cases hxM : p.1 ∈ M
  · have hxb : p.1 ≠ b := fun heq => hp ⟨hxM, Or.inl heq⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hxM, hxb⟩)
    have hc : IsClosed (Prod.fst ⁻¹' M ∩ circleBandGraph D (f i)) :=
      (hM.preimage continuous_fst).inter (isCompact_circleBandGraph (hbound i)).isClosed
    have hp' : p ∈ (Prod.fst ⁻¹' M ∩ circleBandGraph D (f i))ᶜ := by
      intro h
      exact hp ((periodBandGraph_on_patch D M b V f hmiss hcompat hi p.2).mpr h)
    apply mem_of_superset (((hV i).preimage continuous_fst).inter hc.isOpen_compl |>.mem_nhds ⟨hi, hp'⟩)
    intro q hq hqgraph
    exact hq.2 ((periodBandGraph_on_patch D M b V f hmiss hcompat hq.1 q.2).mp hqgraph)
  · apply mem_of_superset ((hM.isOpen_compl.preimage continuous_fst).mem_nhds hxM)
    intro q hq hqgraph
    exact hq hqgraph.1
theorem periodBandGraph_singular {ι : Type*}
    (D M : Set Sphere) (b : Sphere) (V : ι → Set Sphere) (f : ι → Sphere → ℝ)
    (hb : b ∈ M) (θ : UnitAddCircle) : (b, θ) ∈ periodBandGraph D M b V f :=
  ⟨hb, Or.inl rfl⟩
theorem periodBandGraph_subset_mask {ι : Type*}
    (D M : Set Sphere) (b : Sphere) (V : ι → Set Sphere) (f : ι → Sphere → ℝ)
    {x : Sphere} {θ : UnitAddCircle} (h : (x, θ) ∈ periodBandGraph D M b V f) :
    x ∈ M := h.1
theorem periodBandGraph_fiber_on_patch {ι : Type*}
    (D M : Set Sphere) (b : Sphere) (V : ι → Set Sphere) (f : ι → Sphere → ℝ)
    (hmiss : ∀ i, b ∉ V i)
    (hcompat : ∀ i j x, x ∈ V i → x ∈ V j → ∀ θ,
      (x, θ) ∈ circleBandGraph D (f i) ↔ (x, θ) ∈ circleBandGraph D (f j))
    {i : ι} {x : Sphere} (hxM : x ∈ M) (hx : x ∈ V i) :
    {θ | (x, θ) ∈ periodBandGraph D M b V f} =
      {θ | (x, θ) ∈ circleBandGraph D (f i)} := by
  ext θ
  change (x, θ) ∈ periodBandGraph D M b V f ↔ (x, θ) ∈ circleBandGraph D (f i)
  rw [periodBandGraph_on_patch D M b V f hmiss hcompat hx]
  exact and_iff_right hxM
theorem isClosed_periodBandGraph_of_integer_transitions {ι : Type*}
    [FirstCountableTopology Sphere]
    (D M : Set Sphere) (hM : IsClosed M) (b : Sphere)
    (V : ι → Set Sphere) (hV : ∀ i, IsOpen (V i)) (hmiss : ∀ i, b ∉ V i)
    (hcover : M \ {b} ⊆ ⋃ i, V i)
    (f : ι → Sphere → ℝ) (bound : ι → ℝ)
    (hbound : ∀ i x, x ∈ D → |f i x| ≤ bound i)
    (htrans : ∀ i j x, x ∈ V i → x ∈ V j →
      ∃ k : ℤ, f j =ᶠ[𝓝[D] x] fun y => f i y + (k : ℝ)) :
    IsClosed (periodBandGraph D M b V f) := by
  apply isClosed_periodBandGraph D M hM b V hV hmiss hcover f bound hbound
  intro i j x hxi hxj θ
  obtain ⟨k, hk⟩ := htrans i j x hxi hxj
  exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hk) θ).symm
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PeriodDomainValues ===
section
open Set Function
open scoped Topology
namespace CircleDomainRigidity
theorem circleBandGraph_of_continuousAt
    {X : Type*} [TopologicalSpace X] {D : Set X} {f : X → ℝ}
    {x : X} (hf : ContinuousAt f x) (hx : x ∈ D) (θ : UnitAddCircle) :
    (x, θ) ∈ circleBandGraph D f ↔ (f x : UnitAddCircle) = θ := by
  have hband (t : ℝ) : (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = f x := by
    constructor
    · intro ht
      obtain ⟨a, b, s, ha, hb, _, heq⟩ := mem_intervalFiberHull_iff.mp ht
      rw [clusterGraph_fiber_eq_of_continuousAt hf ha,
        clusterGraph_fiber_eq_of_continuousAt hf hb] at heq
      nlinarith [heq]
    · rintro rfl
      exact subset_intervalFiberHull _ (subset_closure ⟨x, hx, rfl⟩)
  constructor
  · rintro ⟨⟨y, t⟩, ht, he⟩
    have hy : y = x := congrArg Prod.fst he
    subst y
    simpa only [(hband t).mp ht] using congrArg Prod.snd he
  · intro he
    exact ⟨(x, f x), (hband (f x)).mpr rfl, Prod.ext rfl he⟩
theorem periodBandGraph_on_domain {ι : Type*}
    {D : Set Sphere} (hD : IsOpen D) (M : Set Sphere) (b : Sphere) (hb : b ∉ D)
    (V : ι → Set Sphere) (hV : ∀ i, IsOpen (V i)) (hcover : M \ {b} ⊆ ⋃ i, V i)
    (f : ι → Sphere → ℝ) (hf : ∀ i, ContinuousOn (f i) (D ∩ V i))
    (w : Sphere → UnitAddCircle)
    (hw : ∀ i x, x ∈ D ∩ V i → (f i x : UnitAddCircle) = w x)
    {x : Sphere} (hx : x ∈ D) (θ : UnitAddCircle) :
    (x, θ) ∈ periodBandGraph D M b V f ↔ x ∈ M ∧ w x = θ := by
  have hxb : x ≠ b := fun he => hb (he ▸ hx)
  have hlocal (i : ι) (hi : x ∈ V i) :
      (x, θ) ∈ circleBandGraph D (f i) ↔ w x = θ := by
    rw [circleBandGraph_of_continuousAt
      ((hf i).continuousAt ((hD.inter (hV i)).mem_nhds ⟨hx, hi⟩)) hx,
      hw i x ⟨hx, hi⟩]
  constructor
  · rintro ⟨hxM, heq | ⟨i, hi, hband⟩⟩
    · exact (hxb heq).elim
    · exact ⟨hxM, (hlocal i hi).mp hband⟩
  · rintro ⟨hxM, hθ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hxM, hxb⟩)
    exact ⟨hxM, Or.inr ⟨i, hi, (hlocal i hi).mpr hθ⟩⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PerturbedMeanPeriodGraph ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_perturbed_mean_period_graph
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    (S U M : Set Sphere) (hS : IsOpen S) (hU : IsOpen U) (hM : IsClosed M)
    (b : Sphere) (hbS : b ∉ S) (hbU : b ∉ U) (hMS : M \ {b} ⊆ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hmiss : ∀ x ∈ U ∩ S, ∀ᵐ γ : K ∂(η : Measure K), F x ∉ range γ.val)
    (R : Sphere → ℝ) (hR : ContinuousOn R (U ∩ S)) (hRbound : ∀ x, |R x| ≤ 1) :
    ∃ (I : Type) (_ : Countable I) (V : I → Set Sphere) (a B : I → ℝ)
      (f : I → Sphere → ℝ),
      S ⊆ ⋃ i, V i ∧ (∀ i, IsOpen (V i) ∧ closure (V i) ⊆ S) ∧
      (∀ i, ContinuousOn (fun x => logarithmicCutChart (a i) (F x)) (closure (V i))) ∧
      (∀ i x, |f i x| ≤ B i) ∧ (∀ i, ContinuousOn (f i) (U ∩ V i)) ∧
      (∀ i x, x ∈ V i → f i x =
        meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart (a i) (F x))) + R x) ∧
      (∀ i j x, x ∈ V i → x ∈ V j →
        ∃ k : ℤ, f j =ᶠ[𝓝[U] x] fun y => f i y + k) ∧
      IsClosed (periodBandGraph U M b V f) ∧
      ∀ x ∈ U, ∀ θ : UnitAddCircle,
        (x, θ) ∈ periodBandGraph U M b V f ↔
          x ∈ M ∧ diskMeanCircle hsch K hKS η (F x) + (R x : UnitAddCircle) = θ := by
  obtain ⟨I, hI, V, a, B, u, hcover, hV, hlog, hbound, hcont, hu, hcircle⟩ :=
    exists_bounded_mean_branch_atlas hsch hsep K hK hKS η F S U hS h0 h1 hmiss
  let : Countable I := hI
  let f : I → Sphere → ℝ := fun i => localBranchRepresentative (V i) (fun x => u i x + R x)
  have hf (i : I) (x : Sphere) (hx : x ∈ V i) : f i x =
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart (a i) (F x))) + R x := by
    change (V i).indicator (fun y => u i y + R y) x = _
    rw [indicator_of_mem hx, hu i x hx]
  have hfb (i : I) (x : Sphere) : |f i x| ≤ B i + 1 := by
    have hB : 0 ≤ B i := (abs_nonneg (u i b)).trans (hbound i b)
    apply localBranchRepresentative_bound (D := univ) (by linarith : 0 ≤ B i + 1)
      (fun y _ => (abs_add_le (u i y) (R y)).trans (add_le_add (hbound i y) (hRbound y))) x (mem_univ x)
  have hfc (i : I) : ContinuousOn (f i) (U ∩ V i) := by
    apply localBranchRepresentative_continuousOn
    exact (hcont i).add (hR.mono (fun x hx => ⟨hx.1, (hV i).2 (subset_closure hx.2)⟩))
  have htrans (i j : I) (x : Sphere) (hi : x ∈ V i) (hj : x ∈ V j) :
      ∃ k : ℤ, f j =ᶠ[𝓝[U] x] fun y => f i y + k := by
    have hiC : ContinuousAt (fun y => logarithmicCutChart (a i) (F y)) x :=
      (hlog i).continuousAt (mem_of_superset ((hV i).1.mem_nhds hi) subset_closure)
    have hjC : ContinuousAt (fun y => logarithmicCutChart (a j) (F y)) x :=
      (hlog j).continuousAt (mem_of_superset ((hV j).1.mem_nhds hj) subset_closure)
    obtain ⟨k, hk⟩ := mean_logarithmic_branches_eventually_add_int hsch hsep K hK hKS η
      F (a i) (a j) x hiC hjC
    have heq : f j =ᶠ[𝓝 x] fun y => f i y + k := by
      filter_upwards [hk, (hV i).1.mem_nhds hi, (hV j).1.mem_nhds hj] with y hy hiy hjy
      rw [hf j y hjy, hf i y hiy, hy]
      ring
    exact ⟨k, heq.filter_mono nhdsWithin_le_nhds⟩
  have hbV (i : I) : b ∉ V i := fun hi => hbS ((hV i).2 (subset_closure hi))
  have hcoverM : M \ {b} ⊆ ⋃ i, V i := hMS.trans hcover
  refine ⟨I, hI, V, a, (fun i => B i + 1), f, hcover, hV, hlog, hfb, hfc, hf, htrans, ?_, ?_⟩
  · exact isClosed_periodBandGraph_of_integer_transitions U M hM b V
      (fun i => (hV i).1) hbV hcoverM f (fun i => B i + 1) (fun i x _ => hfb i x) htrans
  · intro x hx θ
    apply periodBandGraph_on_domain hU M b hbU V (fun i => (hV i).1) hcoverM f hfc
      (fun y => diskMeanCircle hsch K hKS η (F y) + (R y : UnitAddCircle)) _ hx θ
    intro i y hy
    change (((V i).indicator (fun z => u i z + R z) y : ℝ) : UnitAddCircle) = _
    rw [indicator_of_mem hy.2, AddCircle.coe_add, hcircle i y hy.2]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PlaneCovectorEnergy ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem planeCovector_norm_le (L : EuclideanPlane →L[ℝ] ℝ) :
    ‖L‖ ≤ ‖L (EuclideanSpace.single 0 1)‖ + ‖L (EuclideanSpace.single 1 1)‖ := by
  apply L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  have hx : x = (x 0) • EuclideanSpace.single 0 1 + (x 1) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  calc
    ‖L x‖ = ‖(x 0) • L (EuclideanSpace.single 0 1) +
        (x 1) • L (EuclideanSpace.single 1 1)‖ := by
      conv_lhs => rw [hx, map_add, map_smul, map_smul]
    _ ≤ ‖x 0‖ * ‖L (EuclideanSpace.single 0 1)‖ +
        ‖x 1‖ * ‖L (EuclideanSpace.single 1 1)‖ := by
      simpa only [norm_smul] using norm_add_le
        ((x 0) • L (EuclideanSpace.single 0 1)) ((x 1) • L (EuclideanSpace.single 1 1))
    _ ≤ ‖x‖ * ‖L (EuclideanSpace.single 0 1)‖ +
        ‖x‖ * ‖L (EuclideanSpace.single 1 1)‖ := by
      gcongr
      · exact PiLp.norm_apply_le x 0
      · exact PiLp.norm_apply_le x 1
    _ = _ := by ring
theorem lintegral_planeCovector_sq_lt_top
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : X → EuclideanPlane →L[ℝ] ℝ)
    (h : ∀ i : Fin 2, MemLp (fun x => L x (EuclideanSpace.single i 1)) 2 μ) :
    (∫⁻ x, ENNReal.ofReal ‖L x‖ ^ 2 ∂μ) < ∞ := by
  let s : X → ℝ := fun x => ‖L x (EuclideanSpace.single 0 1)‖ +
    ‖L x (EuclideanSpace.single 1 1)‖
  have hs : MemLp s 2 μ := (h 0).norm.add (h 1).norm
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hs.eLpNorm_lt_top
  have heq : (fun x => ‖s x‖ₑ ^ (2 : ℝ≥0∞).toReal) =
      (fun x => ENNReal.ofReal (s x) ^ 2) := by
    funext x
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ENNReal.rpow_two,
      ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [heq] at hfin
  apply lt_of_le_of_lt _ hfin
  apply lintegral_mono
  intro x
  change ENNReal.ofReal ‖L x‖ ^ 2 ≤ ENNReal.ofReal (s x) ^ 2
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (planeCovector_norm_le (L x))) 2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleComplexEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem complexPlaneCoordinates_symm_measurePreserving :
    MeasurePreserving complexPlaneCoordinates.symm volume volume := by
  exact euclideanPlaneCoordinates_symm_measurePreserving.comp
    Complex.volume_preserving_equiv_real_prod
theorem smooth_circle_complex_energy_finite
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) (w : EuclideanPlane → UnitAddCircle)
    (hw : SmoothCircleOn w Ω)
    (hpartial : ∀ i : Fin 2, MemLp
      (fun x => circleFDeriv w x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω)) :
    SmoothCircleOn (w ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates.symm ⁻¹' Ω) ∧
    (∫⁻ z in complexPlaneCoordinates.symm ⁻¹' Ω,
      ENNReal.ofReal ‖circleFDeriv (w ∘ complexPlaneCoordinates.symm) z‖ ^ 2) < ∞ := by
  let q := complexPlaneCoordinates.symm
  have hq : MeasurePreserving q volume volume := complexPlaneCoordinates_symm_measurePreserving
  have hmp := hq.restrict_preimage hΩ.measurableSet
  have henergy := lintegral_planeCovector_sq_lt_top (volume.restrict Ω) (circleFDeriv w) hpartial
  have hpull : (∫⁻ z, ENNReal.ofReal ‖circleFDeriv w (q z)‖ ^ 2
      ∂(volume.restrict (q ⁻¹' Ω))) =
      ∫⁻ x, ENNReal.ofReal ‖circleFDeriv w x‖ ^ 2 ∂(volume.restrict Ω) :=
    hmp.lintegral_comp_emb q.toHomeomorph.measurableEmbedding
      (fun x => ENNReal.ofReal ‖circleFDeriv w x‖ ^ 2)
  refine ⟨?_, ?_⟩
  · intro z hz a ha
    exact (hw (q z) hz a ha).comp z q.contDiff.contDiffAt
  · have hmajor : (∫⁻ z, ENNReal.ofReal ‖q.toContinuousLinearMap‖ ^ 2 *
        ENNReal.ofReal ‖circleFDeriv w (q z)‖ ^ 2 ∂(volume.restrict (q ⁻¹' Ω))) < ∞ := by
      rw [lintegral_const_mul' _ _ (by finiteness), hpull]
      exact ENNReal.mul_lt_top (by finiteness) henergy
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hmajor
    filter_upwards [ae_restrict_mem (hΩ.preimage q.continuous).measurableSet] with z hz
    rw [circleFDeriv_comp hΩ hw q.differentiableAt hz, q.fderiv]
    calc
      ENNReal.ofReal ‖(circleFDeriv w (q z)).comp q.toContinuousLinearMap‖ ^ 2 ≤
          (ENNReal.ofReal ‖circleFDeriv w (q z)‖ * ENNReal.ofReal ‖q.toContinuousLinearMap‖) ^ 2 := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)) 2
      _ = _ := by rw [mul_pow, mul_comm]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothRealLift ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiffOn_real_lift {U : Set E} (hU : IsOpen U)
    {f : E → UnitAddCircle} (hf : SmoothCircleOn f U)
    {u : E → ℝ} (hu : ContinuousOn u U)
    (hproj : ∀ x ∈ U, (u x : UnitAddCircle) = f x) :
    ContDiffOn ℝ ∞ u U := by
  intro x hx
  have hux : ContinuousAt u x := (hu x hx).continuousAt (hU.mem_nhds hx)
  have hb := hf x hx (circleCut f x) (circleCut_ne f x)
  have heq : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x]
      fun y => (circleBranch f (circleCut f x) y : UnitAddCircle) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hproj y hy, coe_circleBranch]
  obtain ⟨m, hm⟩ := eventually_lifts_differ_by_integer hux hb.continuousAt heq
  exact ((hb.add contDiffAt_const).congr_of_eventuallyEq hm).contDiffWithinAt
theorem fderiv_real_lift {U : Set E} (hU : IsOpen U)
    {f : E → UnitAddCircle} (hf : SmoothCircleOn f U)
    {u : E → ℝ} (hu : ContinuousOn u U)
    (hproj : ∀ x ∈ U, (u x : UnitAddCircle) = f x) {x : E} (hx : x ∈ U) :
    fderiv ℝ u x = circleFDeriv f x := by
  symm
  apply circleFDeriv_eq_lift
    ((hf.continuousOn x hx).continuousAt (hU.mem_nhds hx))
    ((hu x hx).continuousAt (hU.mem_nhds hx))
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hproj y hy
theorem real_lift_energy_le [MeasurableSpace E] {U A : Set E}
    (hA : IsOpen A) (hAU : A ⊆ U)
    {f : E → UnitAddCircle} (hf : SmoothCircleOn f U)
    {u : E → ℝ} (hu : ContinuousOn u A)
    (hproj : ∀ x ∈ A, (u x : UnitAddCircle) = f x) (μ : Measure E)
    (hAm : MeasurableSet A) :
    (∫⁻ x in A, ENNReal.ofReal ‖fderiv ℝ u x‖ ^ 2 ∂μ) ≤
      ∫⁻ x in U, ENNReal.ofReal ‖circleFDeriv f x‖ ^ 2 ∂μ := by
  calc
    _ = ∫⁻ x in A, ENNReal.ofReal ‖circleFDeriv f x‖ ^ 2 ∂μ := by
      apply setLIntegral_congr_fun hAm
      intro x hx
      dsimp only
      rw [fderiv_real_lift hA (fun x hx => hf x (hAU hx)) hu hproj hx]
    _ ≤ _ := lintegral_mono_set hAU
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PeriodBranchPhysicalEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem period_branch_physical_energy
    {G U S V : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hV : IsOpen V) (hVS : V ⊆ S)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (u : Sphere → ℝ) (hu : ContinuousOn u (U ∩ V))
    (w : ℂ → UnitAddCircle)
    (hw : FiniteTransfer.SmoothCircleOn w
      (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S))
    (hproj : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ V →
      (u (π (z : Sphere)) : UnitAddCircle) = w z)
    (henergy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' S,
      ENNReal.ofReal ‖FiniteTransfer.circleFDeriv w z‖ ^ 2) < ∞) :
    ContDiffOn ℝ 1 (fun z : ℂ => u (π (z : Sphere)))
        (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
    (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V,
      ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => u (π (z : Sphere))) z‖ ^ 2) < ∞ := by
  let A := ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V
  have hA : IsOpen A := (hG.preimage OnePoint.continuous_coe).inter
    (hV.preimage (hπ.comp OnePoint.continuous_coe))
  have hsub : A ⊆ ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S :=
    fun z hz => ⟨hz.1, hVS hz.2⟩
  have hcont : ContinuousOn (fun z : ℂ => u (π (z : Sphere))) A := by
    apply hu.comp (hπ.comp OnePoint.continuous_coe).continuousOn
    intro z hz
    refine ⟨?_, hz.2⟩
    change π (z : Sphere) ∈ U
    rw [← he ⟨(z : Sphere), hz.1⟩]
    exact (e ⟨(z : Sphere), hz.1⟩).property
  have hp : ∀ z ∈ A, (u (π (z : Sphere)) : UnitAddCircle) = w z :=
    fun z hz => hproj z hz.1 hz.2
  exact ⟨(FiniteTransfer.contDiffOn_real_lift hA
      (fun z hz => hw z (hsub hz)) hcont hp).of_le (by simp),
    (FiniteTransfer.real_lift_energy_le hA hsub hw hcont hp volume hA.measurableSet).trans_lt henergy⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CurveCoareaInput ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
namespace CircleDomainRigidity
 public def PlanarLipschitzFiberCoarea : Prop :=
  ∀ (A : Set ℂ), MeasurableSet A → (μH[1] : Measure ℂ) A < ∞ →
    ∀ (L : ℝ≥0) (f : ℂ → ℝ), LipschitzWith L f →
      AEMeasurable (fun y => (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {y})) volume ∧
      (∫⁻ y, (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {y})) ≤
        (L : ℝ≥0∞) * (μH[1] : Measure ℂ) A
 theorem cardinalitySum_le_hausdorffZero (A : Set ℂ) :
    (∑' z : ℂ, if z ∈ A then (1 : ℝ≥0∞) else 0) ≤ (μH[0] : Measure ℂ) A := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let E := F.filter (fun z => z ∈ A)
  calc
    (∑ z ∈ F, if z ∈ A then (1 : ℝ≥0∞) else 0) =
        ∑ z ∈ E, (μH[0] : Measure ℂ) {z} := by
      simp only [E, Finset.sum_filter, Measure.hausdorffMeasure_zero_singleton]
    _ = (μH[0] : Measure ℂ) E := sum_measure_singleton
    _ ≤ (μH[0] : Measure ℂ) A := measure_mono (fun z hz => (Finset.mem_filter.mp hz).2)
 theorem pathImageCount_le_hausdorffZero (A : Set ℂ) (γ : C(PathTime, ℂ)) :
    pathImageCount A γ ≤ (μH[0] : Measure ℂ) (range γ ∩ A) :=
by
  simpa [pathImageCount, Set.mem_inter_iff] using cardinalitySum_le_hausdorffZero (range γ ∩ A)
 theorem integrated_pathImageCount_le_length (hcoarea : PlanarLipschitzFiberCoarea)
    (γ : C(PathTime, ℂ)) (A : Set ℂ) (hA : MeasurableSet A)
    (hfin : (μH[1] : Measure ℂ) (range γ ∩ A) < ∞)
    (L : ℝ≥0) (f : ℂ → ℝ) (hf : LipschitzWith L f) :
    (∫⁻ y, pathImageCount (A ∩ f ⁻¹' {y}) γ) ≤
      (L : ℝ≥0∞) * (μH[1] : Measure ℂ) (range γ ∩ A) := by
  apply le_trans (lintegral_mono (fun y => ?_))
    (hcoarea (range γ ∩ A) ((isCompact_range γ.continuous).isClosed.measurableSet.inter hA)
      hfin L f hf).2
  simpa only [inter_assoc] using pathImageCount_le_hausdorffZero (A ∩ f ⁻¹' {y}) γ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SubarcIntersectionCount ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem pathImageCount_mono_range (H : Set X) {α γ : C(PathTime, X)}
    (h : range α ⊆ range γ) : pathImageCount H α ≤ pathImageCount H γ := by
  unfold pathImageCount
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ range α ∩ H
  · have hy : x ∈ range γ ∩ H := ⟨h hx.1, hx.2⟩
    simp only [hx, hy, ite_true, le_refl]
  · simp only [hx, ite_false, zero_le]
theorem pathImageCount_le_timeCount (H : Set X) (γ : C(PathTime, X)) :
    pathImageCount H γ ≤ timeCount {p : C(PathTime, X) × PathTime | p.1 p.2 ∈ H} γ := by
  rw [pathImageCount_eq_iSup]
  apply iSup_le
  intro n
  split
  · rename_i hn
    obtain ⟨t, ht, hH⟩ := hn
    have hti : Injective t := fun i j hij => ht (congrArg γ hij)
    rw [timeCount_eq_iSup]
    exact (if_pos (show γ ∈ timeWitnessSet
      {p : C(PathTime, X) × PathTime | p.1 p.2 ∈ H} n from ⟨t, hti, hH⟩)).symm.le.trans
        (le_iSup (fun k : ℕ => if γ ∈ timeWitnessSet
          {p : C(PathTime, X) × PathTime | p.1 p.2 ∈ H} k then (k : ℝ≥0∞) else 0) n)
  · exact bot_le
theorem pathImageCount_eq_timeCount_of_injective (H : Set X)
    (γ : C(PathTime, X)) (hγ : Injective γ) :
    pathImageCount H γ = timeCount {p : C(PathTime, X) × PathTime | p.1 p.2 ∈ H} γ := by
  apply le_antisymm (pathImageCount_le_timeCount H γ)
  rw [timeCount_eq_iSup]
  apply iSup_le
  intro n
  split
  · rename_i hn
    obtain ⟨t, ht, hH⟩ := hn
    rw [pathImageCount_eq_iSup]
    exact (if_pos (show γ ∈ imageHitAtLeast H n from ⟨t, hγ.comp ht, hH⟩)).symm.le.trans
      (le_iSup (fun k : ℕ => if γ ∈ imageHitAtLeast H k then (k : ℝ≥0∞) else 0) n)
  · exact bot_le
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def IsSubarcLawReduction
    (μ η : ProbabilityMeasure C(PathTime, X)) : Prop :=
  ∃ (f : C(PathTime, X) → C(PathTime, X)) (hf : AEMeasurable f (μ : Measure C(PathTime, X))),
    (∀ᵐ γ ∂(μ : Measure C(PathTime, X)), range (f γ) ⊆ range γ) ∧
    (η : Measure C(PathTime, X)) ≤ (2 : ℝ≥0∞) • (μ.map hf : Measure C(PathTime, X))
theorem mean_subarc_intersections_le
    (μ η : ProbabilityMeasure C(PathTime, X)) (f : C(PathTime, X) → C(PathTime, X))
    (hf : AEMeasurable f (μ : Measure C(PathTime, X)))
    (hs : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), range (f γ) ⊆ range γ)
    (hη : (η : Measure C(PathTime, X)) ≤ (2 : ℝ≥0∞) • (μ.map hf : Measure C(PathTime, X)))
    {H : Set X} (hH : IsClosed H) :
    (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, X))) ≤
      2 * ∫⁻ γ, pathImageCount H γ ∂(μ : Measure C(PathTime, X)) := by
  calc
    _ ≤ ∫⁻ α, pathImageCount H α ∂((2 : ℝ≥0∞) • (μ.map hf : Measure C(PathTime, X))) :=
      lintegral_mono' hη le_rfl
    _ = 2 * ∫⁻ γ, pathImageCount H (f γ) ∂(μ : Measure C(PathTime, X)) := by
      rw [lintegral_smul_measure, ProbabilityMeasure.toMeasure_map,
        lintegral_map' (measurable_pathImageCount hH).aemeasurable hf]
      rfl
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_ae (hs.mono fun _ h => pathImageCount_mono_range H h))
theorem finite_mean_subarc_intersections
    (μ η : ProbabilityMeasure C(PathTime, X)) (f : C(PathTime, X) → C(PathTime, X))
    (hf : AEMeasurable f (μ : Measure C(PathTime, X)))
    (hs : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), range (f γ) ⊆ range γ)
    (hη : (η : Measure C(PathTime, X)) ≤ (2 : ℝ≥0∞) • (μ.map hf : Measure C(PathTime, X)))
    {H : Set X} (hH : IsClosed H)
    (hfin : (∫⁻ γ, pathImageCount H γ ∂(μ : Measure C(PathTime, X))) < ∞) :
    (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, X))) < ∞ :=
  (mean_subarc_intersections_le μ η f hf hs hη hH).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hfin)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactPhysicalFiberCoarea ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
 theorem pathImageCount_image_le_hausdorffZero (π : ℂ → X) (A : Set ℂ)
    (γ : C(PathTime, X)) :
    pathImageCount (π '' A) γ ≤ (μH[0] : Measure ℂ) (A ∩ π ⁻¹' range γ) := by
  rw [pathImageCount_eq_iSup]
  apply iSup_le
  intro n
  split
  · rename_i hn
    obtain ⟨t, ht, hA⟩ := hn
    choose z hz he using hA
    have hzinj : Injective z := by
      intro i j hij
      apply ht
      change γ (t i) = γ (t j)
      rw [← he i, ← he j, hij]
    have hmem (i : Fin n) : z i ∈ A ∩ π ⁻¹' range γ :=
      ⟨hz i, ⟨t i, (he i).symm⟩⟩
    calc
      (n : ℝ≥0∞) = ∑' i : Fin n,
          if z i ∈ A ∩ π ⁻¹' range γ then (1 : ℝ≥0∞) else 0 := by simp [hmem]
      _ ≤ ∑' w : ℂ, if w ∈ A ∩ π ⁻¹' range γ then (1 : ℝ≥0∞) else 0 :=
        by
          simpa [mem_inter_iff] using ENNReal.tsum_comp_le_tsum_of_injective hzinj
            (fun w : ℂ => if w ∈ A ∩ π ⁻¹' range γ then (1 : ℝ≥0∞) else 0)
      _ ≤ _ := by
        simpa [mem_inter_iff] using
          cardinalitySum_le_hausdorffZero (A ∩ π ⁻¹' range γ)
  · exact bot_le
 theorem measurable_compactPhysicalFiberCount
    (π : ℂ → X) (hπ : Continuous π) {A : Set ℂ} (hA : IsCompact A)
    (f : ℂ → ℝ) (hf : Continuous f) (K : Set C(PathTime, X))
    (hK : ∀ γ ∈ K, Injective γ) :
    Measurable (fun p : K × ℝ => pathImageCount (π '' (A ∩ f ⁻¹' {p.2})) p.1.val) := by
  let H : Set (X × ℝ) := (fun z => (π z, f z)) '' A
  have hH : IsClosed H := (hA.image (hπ.prodMk hf)).isClosed
  let R : Set ((K × ℝ) × PathTime) :=
    {p | (p.1.1.val p.2, p.1.2) ∈ H}
  have hR : IsClosed R := hH.preimage
    ((continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))
  convert measurable_timeCount hR using 1
  funext p
  rw [pathImageCount_eq_timeCount_of_injective _ p.1.val (hK _ p.1.property)]
  apply tsum_congr
  intro t
  have heq : p.1.val t ∈ π '' (A ∩ f ⁻¹' {p.2}) ↔ ((p, t) ∈ R) := by
    change (∃ z, (z ∈ A ∧ f z ∈ ({p.2} : Set ℝ)) ∧ π z = p.1.val t) ↔
      ∃ z ∈ A, (π z, f z) = (p.1.val t, p.2)
    simp only [mem_singleton_iff, Prod.mk.injEq]
    aesop
  exact if_congr heq rfl rfl
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
 theorem compactPhysicalFiberCount_integral_le
    (hcoarea : PlanarLipschitzFiberCoarea)
    (π : ℂ → X) (hπ : Continuous π) {A : Set ℂ} (hA : IsCompact A)
    (γ : C(PathTime, X)) (L : ℝ≥0) (f : ℂ → ℝ) (hf : LipschitzWith L f)
    (hfin : (μH[1] : Measure ℂ) (A ∩ π ⁻¹' range γ) < ∞) :
    (∫⁻ y, pathImageCount (π '' (A ∩ f ⁻¹' {y})) γ) ≤
      (L : ℝ≥0∞) * (μH[1] : Measure ℂ) (A ∩ π ⁻¹' range γ) := by
  let E := A ∩ π ⁻¹' range γ
  have hE : IsCompact E := hA.inter_right ((isCompact_range γ.continuous).isClosed.preimage hπ)
  apply (lintegral_mono (fun y =>
    pathImageCount_image_le_hausdorffZero π (A ∩ f ⁻¹' {y}) γ)).trans
  have heq : ∀ y, A ∩ f ⁻¹' {y} ∩ π ⁻¹' range γ = E ∩ f ⁻¹' {y} := fun y => by
    ext z; simp only [E, mem_inter_iff, mem_preimage]; tauto
  simp_rw [heq]; exact (hcoarea E hE.measurableSet hfin L f hf).2
 theorem mean_compactPhysicalFiberCount_integral_le
    (hcoarea : PlanarLipschitzFiberCoarea)
    (π : ℂ → X) (hπ : Continuous π) {A : Set ℂ} (hA : IsCompact A)
    (K : Set C(PathTime, X)) (hK : ∀ γ ∈ K, Injective γ)
    (η : Measure K) [SFinite η]
    (L : ℝ≥0) (f : ℂ → ℝ) (hf : LipschitzWith L f)
    (hfin : ∀ᵐ γ : K ∂η, (μH[1] : Measure ℂ) (A ∩ π ⁻¹' range γ.val) < ∞) :
    (∫⁻ y, ∫⁻ γ : K, pathImageCount (π '' (A ∩ f ⁻¹' {y})) γ.val ∂η) ≤
      (L : ℝ≥0∞) * ∫⁻ γ : K, (μH[1] : Measure ℂ) (A ∩ π ⁻¹' range γ.val) ∂η := by
  calc
    _ = ∫⁻ γ : K, ∫⁻ y, pathImageCount (π '' (A ∩ f ⁻¹' {y})) γ.val ∂volume ∂η := by
      apply lintegral_lintegral_swap
      exact ((measurable_compactPhysicalFiberCount π hπ hA f hf.continuous K hK).comp
        measurable_swap).aemeasurable
    _ ≤ ∫⁻ γ : K, (L : ℝ≥0∞) * (μH[1] : Measure ℂ) (A ∩ π ⁻¹' range γ.val) ∂η :=
      lintegral_mono_ae (hfin.mono fun γ hγ =>
        compactPhysicalFiberCount_integral_le hcoarea π hπ hA γ.val L f hf hγ)
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PlanarSliceIntegrals ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
 public def planarSliceBox (I J : Set ℝ) : Set ℂ :=
  {z | z.re ∈ I ∧ z.im ∈ J}
 theorem planarSliceBox_eq_image (I J : Set ℝ) :
    planarSliceBox I J = Complex.measurableEquivRealProd.symm '' (I ×ˢ J) := by
  ext z
  constructor
  · intro hz
    exact ⟨(z.re, z.im), hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp
 theorem isCompact_planarSliceBox {I J : Set ℝ} (hI : IsCompact I) (hJ : IsCompact J) :
    IsCompact (planarSliceBox I J) := by
  rw [planarSliceBox_eq_image]
  exact (hI.prod hJ).image Complex.equivRealProdCLM.symm.continuous
 theorem planarSliceBox_mono {I I' J J' : Set ℝ} (hI : I ⊆ I') (hJ : J ⊆ J') :
    planarSliceBox I J ⊆ planarSliceBox I' J' := fun _ hz => ⟨hI hz.1, hJ hz.2⟩
 theorem lintegral_planarSliceBox {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in planarSliceBox I J, g z) =
      ∫⁻ y in J, ∫⁻ x in I, g ⟨x, y⟩ := by
  let e := Complex.measurableEquivRealProd.symm
  have hm : MeasurableSet (planarSliceBox I J) :=
    (hI.preimage Complex.continuous_re.measurable).inter
      (hJ.preimage Complex.continuous_im.measurable)
  rw [← lintegral_indicator hm,
    ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫⁻ p : ℝ × ℝ, (planarSliceBox I J).indicator g (e p)) = _
  have heq : (fun p : ℝ × ℝ => (planarSliceBox I J).indicator g (e p)) =
      (I ×ˢ J).indicator (fun p : ℝ × ℝ => g ⟨p.1, p.2⟩) := by
    funext p
    simp only [e, Complex.measurableEquivRealProd_symm_apply, Set.indicator_apply,
      planarSliceBox, mem_ofPred_eq, mem_prod]
  rw [heq, Measure.volume_eq_prod, lintegral_indicator (hI.prod hJ)]
  apply setLIntegral_prod_symm
  exact (hg.comp (show Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) from
    Complex.equivRealProdCLM.symm.continuous).measurable).aemeasurable
 theorem planarSliceBox_fiber_restrict (I J B : Set ℝ) (y : ℝ) :
    planarSliceBox I (J ∩ B) ∩ Complex.im ⁻¹' {y} =
      if y ∈ B then planarSliceBox I J ∩ Complex.im ⁻¹' {y} else ∅ := by
  ext z
  by_cases hy : y ∈ B <;> simp only [hy, ite_true, ite_false]
  · simp only [planarSliceBox, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    aesop
  · simp only [planarSliceBox, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      mem_empty_iff_false]
    aesop
variable {X : Type*} [MetricSpace X]
 theorem pathImageCount_planarSliceBox_restrict (π : ℂ → X) (γ : C(PathTime, X))
    (I J B : Set ℝ) (y : ℝ) :
    pathImageCount (π '' (planarSliceBox I (J ∩ B) ∩ Complex.im ⁻¹' {y})) γ =
      B.indicator (fun y => pathImageCount (π '' (planarSliceBox I J ∩ Complex.im ⁻¹' {y})) γ) y := by
  rw [planarSliceBox_fiber_restrict]
  by_cases hy : y ∈ B <;> simp [hy, pathImageCount]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LogarithmicRectangleCover ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_logarithmic_rectangle_data
    {D : Set ℂ} (hD : IsOpen D) (w : ℂ → ℂ) (hw : ContinuousOn w D)
    (hw0 : ∀ z ∈ D, w z ≠ 0) (hw1 : ∀ z ∈ D, ‖w z‖ ≤ 1)
    {x : ℂ} (hx : x ∈ D) :
    ∃ a₀ a b b₀ c₀ c d d₀ : ℝ, ∃ Ψ : ℂ → ℂ,
      a₀ < a ∧ a < b ∧ b < b₀ ∧ c₀ < c ∧ c < d ∧ d < d₀ ∧
      x ∈ planarSliceBox (Ioo a b) (Ioo c d) ∧
      planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀) ⊆ D ∧
      ContinuousOn Ψ (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)) ∧
      (∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀), 0 ≤ (Ψ z).im) ∧
      ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀), diskRayProjection (Ψ z) = w z := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD x hx
  obtain ⟨Ψ, hΨ, hpos, hproj⟩ := exists_logarithmic_disk_lift_ball w hr
    (hw.mono hrD) (fun z hz => hw0 z (hrD hz)) (fun z hz => hw1 z (hrD hz))
  have hO : IsOpen (Complex.equivRealProdCLM '' ball x r) :=
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_ball
  obtain ⟨a₀, b₀, c₀, d₀, hab, hcd, hp, hrect⟩ :=
    exists_closed_rectangle_inside_open hO (mem_image_of_mem _ (mem_ball_self hr))
  change x.re ∈ Ioo a₀ b₀ ∧ x.im ∈ Ioo c₀ d₀ at hp
  have hrect' : planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀) ⊆ ball x r := by
    intro z hz
    have hz' : Complex.equivRealProdCLM z ∈ Icc a₀ b₀ ×ˢ Icc c₀ d₀ := hz
    obtain ⟨y, hy, hyz⟩ := hrect hz'
    exact Complex.equivRealProdCLM.injective hyz ▸ hy
  refine ⟨a₀, (a₀ + x.re) / 2, (x.re + b₀) / 2, b₀,
    c₀, (c₀ + x.im) / 2, (x.im + d₀) / 2, d₀, Ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrect'.trans hrD, hΨ.mono hrect', ?_, ?_⟩
  · linarith [hp.1.1]
  · linarith
  · linarith [hp.1.2]
  · linarith [hp.2.1]
  · linarith
  · linarith [hp.2.2]
  · exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  · exact fun z hz => hpos z (hrect' hz)
  · exact fun z hz => hproj z (hrect' hz)
 theorem exists_logarithmic_rectangle_partition
    (D : TopologicalSpace.Opens ℂ) (w : ℂ → ℂ) (hw : ContinuousOn w D)
    (hw0 : ∀ z ∈ D, w z ≠ 0) (hw1 : ∀ z ∈ D, ‖w z‖ ≤ 1) :
    let Ω : TopologicalSpace.Opens EuclideanPlane :=
      ⟨complexPlaneCoordinates ⁻¹' D, D.isOpen.preimage complexPlaneCoordinates.continuous⟩
    ∃ (ι : Type) (_ : Countable ι) (ρ : OpenPlanePartition Ω ι)
      (a₀ a b b₀ c₀ c d d₀ : ι → ℝ) (Ψ : ι → ℂ → ℂ),
      (∀ j, a₀ j < a j ∧ a j < b j ∧ b j < b₀ j ∧
        c₀ j < c j ∧ c j < d j ∧ d j < d₀ j) ∧
      (∀ j, planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)) ⊆ D) ∧
      (∀ j, ContinuousOn (Ψ j) (planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)))) ∧
      (∀ j z, z ∈ planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)) → 0 ≤ (Ψ j z).im) ∧
      (∀ j z, z ∈ planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)) →
        diskRayProjection (Ψ j z) = w z) ∧
      ∀ j, tsupport (ρ.weight j) ⊆
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j)) := by
  let Ω : TopologicalSpace.Opens EuclideanPlane :=
    ⟨complexPlaneCoordinates ⁻¹' D, D.isOpen.preimage complexPlaneCoordinates.continuous⟩
  choose a₀ a b b₀ c₀ c d d₀ Ψ ha hab hb hc hcd hd hp hrect hΨ hpos hproj using
    fun x : Ω => exists_logarithmic_rectangle_data D.isOpen w hw hw0 hw1 x.property
  let V : Ω → Set Ω := fun x => (fun y : Ω => euclideanPlaneCoordinates y) ⁻¹'
    (Ioo (a x) (b x) ×ˢ Ioo (c x) (d x))
  have hV (x : Ω) : V x ∈ 𝓝 x := by
    apply IsOpen.mem_nhds
    · exact (isOpen_Ioo.prod isOpen_Ioo).preimage
        (euclideanPlaneCoordinates.continuous.comp continuous_subtype_val)
    · exact hp x
  obtain ⟨ι, hι, ρ, center, hsub⟩ := exists_openPlanePartition Ω V hV
  refine ⟨ι, hι, ρ, a₀ ∘ center, a ∘ center, b ∘ center, b₀ ∘ center,
    c₀ ∘ center, c ∘ center, d ∘ center, d₀ ∘ center, Ψ ∘ center,
    (fun j => ⟨ha (center j), hab (center j), hb (center j),
      hc (center j), hcd (center j), hd (center j)⟩),
    (fun j => hrect (center j)), (fun j => hΨ (center j)),
    (fun j => hpos (center j)), (fun j => hproj (center j)), ?_⟩
  intro j x hx
  obtain ⟨y, hy, rfl⟩ := hsub j hx
  exact hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanIndexIntersections ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem meanGeometricIndex_difference_le_intersections (hsch : PlanarSchoenflies)
    (hsep : UnitDiskCrosscutSeparation) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K)
    (δ : C(PathTime, ℂ)) (hδ : ∀ t, 0 ≤ (δ t).im)
    (hinj : Injective (diskRayProjection ∘ δ)) :
    ENNReal.ofReal |meanGeometricIndex hsch K hKS η ⟨δ 1, hδ 1⟩ -
      meanGeometricIndex hsch K hKS η ⟨δ 0, hδ 0⟩| ≤
      ∫⁻ γ : K, pathImageCount (diskRayProjection '' range δ) γ.val ∂(η : Measure K) := by
  have h0 := integrable_geometricRayIndex hsch hsep K hK hKS η ⟨δ 0, hδ 0⟩
  have h1 := integrable_geometricRayIndex hsch hsep K hK hKS η ⟨δ 1, hδ 1⟩
  unfold meanGeometricIndex
  rw [← integral_sub h1 h0]
  calc
    _ ≤ ∫⁻ γ : K, ‖(geometricRayIndex hsch γ.val (hKS γ.property) (δ 1) : ℝ) -
        (geometricRayIndex hsch γ.val (hKS γ.property) (δ 0) : ℝ)‖ₑ ∂(η : Measure K) := by
      simpa only [Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm
        (μ := (η : Measure K)) (fun γ : K =>
          (geometricRayIndex hsch γ.val (hKS γ.property) (δ 1) : ℝ) -
            (geometricRayIndex hsch γ.val (hKS γ.property) (δ 0) : ℝ))
    _ ≤ _ := lintegral_mono (fun γ => by
      simpa only [Real.enorm_eq_ofReal_abs] using
        geometric_index_difference_le_intersections hsch hsep γ.val (hKS γ.property) δ hδ hinj)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathImageCountMap ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
 theorem pathImageCount_map_le (F : C(X, Y)) (γ : C(PathTime, X)) (H : Set X)
    (hF : InjOn F (range γ ∪ H)) :
    pathImageCount (F '' H) (F.comp γ) ≤ pathImageCount H γ := by
  rw [pathImageCount_eq_iSup]
  apply iSup_le
  intro n
  split
  · rename_i hn
    obtain ⟨t, ht, hH⟩ := hn
    have hti : Injective (γ ∘ t) := by
      intro i j hij
      exact ht (congrArg F hij)
    have hm (i : Fin n) : γ (t i) ∈ H := by
      obtain ⟨x, hx, heq⟩ := hH i
      have he : x = γ (t i) := hF (Or.inr hx) (Or.inl (mem_range_self _)) heq
      exact he ▸ hx
    rw [pathImageCount_eq_iSup]
    exact (if_pos (show γ ∈ imageHitAtLeast H n from ⟨t, hti, hm⟩)).symm.le.trans
      (le_iSup (fun k => if γ ∈ imageHitAtLeast H k then (k : ℝ≥0∞) else 0) n)
  · exact bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.TransportedMeanIndex ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
 theorem meanGeometricIndex_mapped_difference_le_intersections
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (α : C(PathTime, X)) (δ : C(PathTime, ℂ)) (hδ : ∀ t, 0 ≤ (δ t).im)
    (hproj : ∀ t, diskRayProjection (δ t) = F (α t))
    (hinj : Injective (diskRayProjection ∘ δ))
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ range α)) :
    ENNReal.ofReal |meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) ⟨δ 1, hδ 1⟩ -
      meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) ⟨δ 0, hδ 0⟩| ≤
      ∫⁻ γ : A, pathImageCount (range α) γ.val ∂(η : Measure A) := by
  have hclosed : IsClosed (diskRayProjection '' range δ) :=
    ((isCompact_range δ.continuous).image continuous_diskRayProjection).isClosed
  have he : diskRayProjection '' range δ = F '' range α := by
    rw [← range_comp, ← range_comp]
    congr 1
    funext t
    exact hproj t
  apply (meanGeometricIndex_difference_le_intersections hsch hsep K hK hKS (η.map hf.aemeasurable)
    δ hδ hinj).trans
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map]
  · apply lintegral_mono
    intro γ
    change pathImageCount (diskRayProjection '' range δ) (f γ).val ≤
      pathImageCount (range α) γ.val
    rw [hmap γ, he]
    exact pathImageCount_map_le F γ.val (range α) (hF γ)
  · exact (measurable_pathImageCount hclosed).comp measurable_subtype_coe
  · exact hf
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.HorizontalMeanIndexBound ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
 theorem pathImageCount_mono_set {S T : Set X} (h : S ⊆ T) (γ : C(PathTime, X)) :
    pathImageCount S γ ≤ pathImageCount T γ := by
  unfold pathImageCount
  apply ENNReal.tsum_le_tsum
  intro z
  by_cases hz : z ∈ range γ ∩ S
  · simp only [hz, show z ∈ range γ ∩ T from ⟨hz.1, h hz.2⟩, ite_true, le_refl]
  · simp only [hz, ite_false, zero_le]
omit [BorelSpace C(PathTime, X)] in
 theorem meanIndex_horizontal_segment_bound
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (Q : C(ℂ, X)) (I J : Set ℝ)
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox I J))
    (hpos : ∀ z ∈ planarSliceBox I J, 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox I J, diskRayProjection (Ψ z) = F (Q z))
    (v : ℂ → ℝ) (hv : ∀ z (hz : z ∈ planarSliceBox I J),
      v z = meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) ⟨Ψ z, hpos z hz⟩)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ Q '' planarSliceBox I J))
    (hinj : InjOn (F ∘ Q) (planarSliceBox I J))
    {x y s : ℝ} (hxy : x < y) (hI : Icc x y ⊆ I) (hs : s ∈ J) :
    ENNReal.ofReal |v ⟨y, s⟩ - v ⟨x, s⟩| ≤
      ∫⁻ γ : A, pathImageCount
        (Q '' (planarSliceBox (Icc x y) J ∩ Complex.im ⁻¹' {s})) γ.val ∂(η : Measure A) := by
  let β : C(PathTime, ℂ) := ⟨fun t => ⟨realIntervalPath x y t, s⟩,
    Complex.equivRealProdCLM.symm.continuous.comp
      ((realIntervalPath x y).continuous.prodMk continuous_const)⟩
  have hβ (t : PathTime) : β t ∈ planarSliceBox I J :=
    ⟨hI (realIntervalPath_mem hxy.le t), hs⟩
  let α := Q.comp β
  let δ : C(PathTime, ℂ) := ⟨Ψ ∘ β, hΨ.comp_continuous β.continuous hβ⟩
  have hδ (t : PathTime) : 0 ≤ (δ t).im := hpos (β t) (hβ t)
  have hδproj (t : PathTime) : diskRayProjection (δ t) = F (α t) :=
    hproj (β t) (hβ t)
  have hβinj : Injective β := by
    intro t u he
    exact (realIntervalPath_antilipschitz hxy.ne).injective (congrArg Complex.re he)
  have hδinj : Injective (diskRayProjection ∘ δ) := by
    intro t u he
    apply hβinj
    apply hinj (hβ t) (hβ u)
    exact (hδproj t).symm.trans (he.trans (hδproj u))
  have hα : range α ⊆ Q '' planarSliceBox I J := by
    rintro _ ⟨t, rfl⟩
    exact ⟨β t, hβ t, rfl⟩
  have hb := meanGeometricIndex_mapped_difference_le_intersections hsch hsep A K hK hKS η F f hf
    hmap α δ hδ hδproj hδinj (fun γ => (hF γ).mono (union_subset_union Subset.rfl hα))
  have hx : (⟨x, s⟩ : ℂ) ∈ planarSliceBox I J := ⟨hI ⟨le_rfl, hxy.le⟩, hs⟩
  have hy : (⟨y, s⟩ : ℂ) ∈ planarSliceBox I J := ⟨hI ⟨hxy.le, le_rfl⟩, hs⟩
  have h0 : δ 0 = Ψ ⟨x, s⟩ := by
    change Ψ ⟨realIntervalPath x y ⊥, s⟩ = _
    rw [realIntervalPath_zero]
  have h1 : δ 1 = Ψ ⟨y, s⟩ := by
    change Ψ ⟨realIntervalPath x y ⊤, s⟩ = _
    rw [realIntervalPath_one]
  have he0 : (⟨δ 0, hδ 0⟩ : ClosedUpperHalfPlane) = ⟨Ψ ⟨x, s⟩, hpos _ hx⟩ := Subtype.ext h0
  have he1 : (⟨δ 1, hδ 1⟩ : ClosedUpperHalfPlane) = ⟨Ψ ⟨y, s⟩, hpos _ hy⟩ := Subtype.ext h1
  rw [he0, he1, ← hv _ hx, ← hv _ hy] at hb
  apply hb.trans
  apply lintegral_mono
  intro γ
  apply pathImageCount_mono_set
  rintro _ ⟨t, rfl⟩
  exact ⟨β t, ⟨⟨realIntervalPath_mem hxy.le t, hs⟩, rfl⟩, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RationalIntervalControl ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
 theorem le_measure_Icc_of_rational_enclosures (μ : Measure ℝ)
    {a b x y : ℝ} (hax : a < x) (hyb : y < b)
    (hfin : μ (Icc a b) < ∞) (c : ℝ≥0∞)
    (h : ∀ p q : ℚ, a < (p : ℝ) → (p : ℝ) < x →
      y < (q : ℝ) → (q : ℝ) < b → c ≤ μ (Icc (p : ℝ) q)) :
    c ≤ μ (Icc x y) := by
  obtain ⟨p, hp, hpmem, hplim⟩ :=
    Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt Rat.cast_mono hax
  obtain ⟨q, hq, hqmem, hqlim⟩ :=
    Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt Rat.cast_mono hyb
  let V : ℕ → Set ℝ := fun n => Icc (p n : ℝ) (q n : ℝ)
  have hanti : Antitone V := fun i j hij =>
    Icc_subset_Icc (Rat.cast_mono (hp.monotone hij)) (Rat.cast_mono (hq.antitone hij))
  have hinter : (⋂ n, V n) = Icc x y := by
    ext z
    constructor
    · intro hz
      exact ⟨le_of_tendsto hplim (Eventually.of_forall fun n => (mem_iInter.mp hz n).1),
        ge_of_tendsto hqlim (Eventually.of_forall fun n => (mem_iInter.mp hz n).2)⟩
    · intro hz
      exact mem_iInter.mpr fun n =>
        ⟨(hpmem n).2.le.trans hz.1, hz.2.trans (hqmem n).1.le⟩
  have hVfin : μ (V 0) ≠ ∞ :=
    ((measure_mono (Icc_subset_Icc (hpmem 0).1.le (hqmem 0).2.le)).trans_lt hfin).ne
  rw [← hinter, hanti.measure_iInter (fun _ => measurableSet_Icc.nullMeasurableSet) ⟨0, hVfin⟩]
  exact le_iInf fun n => h (p n) (q n) (hpmem n).1 (hpmem n).2 (hqmem n).1 (hqmem n).2
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RationalAbsoluteContinuity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
 theorem lintegral_bound_of_rational_enclosures {g : ℝ → ℝ≥0∞}
    {a b x y : ℝ} (hax : a < x) (hyb : y < b)
    (hfin : (∫⁻ t in Icc a b, g t) < ∞) (c : ℝ≥0∞)
    (h : ∀ p q : ℚ, a < (p : ℝ) → (p : ℝ) < x →
      y < (q : ℝ) → (q : ℝ) < b → c ≤ ∫⁻ t in Icc (p : ℝ) q, g t) :
    c ≤ ∫⁻ t in Icc x y, g t := by
  have hμfin : (volume.withDensity g) (Icc a b) < ∞ := by
    rwa [withDensity_apply _ measurableSet_Icc]
  have hh := le_measure_Icc_of_rational_enclosures (volume.withDensity g) hax hyb hμfin c
    (fun p q hp hpx hyq hq => by
      rw [withDensity_apply _ measurableSet_Icc]
      exact h p q hp hpx hyq hq)
  rwa [withDensity_apply _ measurableSet_Icc] at hh
 theorem locally_absolutelyContinuous_of_rational_bounds
    {X : Type*} [PseudoMetricSpace X] (f : ℝ → X) (g : ℝ → ℝ≥0∞)
    {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hfin : (∫⁻ t in Icc a b, g t) < ∞)
    (hbound : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y →
      ∀ p q : ℚ, a < (p : ℝ) → (p : ℝ) < x →
        y < (q : ℝ) → (q : ℝ) < b →
          ENNReal.ofReal (dist (f x) (f y)) ≤ ∫⁻ t in Icc (p : ℝ) q, g t) :
    AbsolutelyContinuousOnInterval f c d := by
  have hsub : Icc c d ⊆ Ioo a b := fun _ hx => ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  have hcdab : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hfin' : (∫⁻ t in uIoc c d, g t) < ∞ := by
    apply (lintegral_mono_set ?_).trans_lt hfin
    rw [uIoc_of_le hcd]
    exact Ioc_subset_Icc_self.trans hcdab
  apply absolutelyContinuousOnInterval_of_lintegral_bound hfin'
  intro x hx y hy
  rw [uIcc_of_le hcd] at hx hy
  have hseg (u v : ℝ) (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u < v) :
      ENNReal.ofReal (dist (f u) (f v)) ≤ ∫⁻ t in uIoc u v, g t := by
    rw [uIoc_of_le huv.le]
    have he : (∫⁻ t in Ioc u v, g t) = ∫⁻ t in Icc u v, g t :=
      setLIntegral_congr Ioc_ae_eq_Icc
    rw [he]
    exact lintegral_bound_of_rational_enclosures (hsub hu).1 (hsub hv).2 hfin _
      (hbound u (hsub hu) v (hsub hv) huv)
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact hseg x y hx hy hxy
  · subst y
    simp only [dist_self, ENNReal.ofReal_zero, zero_le]
  · simpa only [dist_comm, uIoc_comm y x] using hseg y x hy hx hyx
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RationalLineDerivative ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
 theorem locally_ae_abs_deriv_le_of_rational_bounds
    (f : ℝ → ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hfin : (∫⁻ t in Icc a b, g t) < ∞)
    (hbound : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y →
      ∀ p q : ℚ, a < (p : ℝ) → (p : ℝ) < x →
        y < (q : ℝ) → (q : ℝ) < b →
          ENNReal.ofReal (dist (f x) (f y)) ≤ ∫⁻ t in Icc (p : ℝ) q, g t) :
    ∀ᵐ x ∂volume.restrict (Icc c d), |deriv f x| ≤ (g x).toReal := by
  have hsub : Icc c d ⊆ Ioo a b := fun _ hx => ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  have hcdab : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  apply ae_abs_deriv_le_of_lintegral_bound hcd hg ((lintegral_mono_set hcdab).trans_lt hfin)
  intro x hx y hy
  have hseg (u v : ℝ) (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (huv : u < v) :
      ENNReal.ofReal (dist (f u) (f v)) ≤ ∫⁻ t in uIoc u v, g t := by
    rw [uIoc_of_le huv.le]
    have he : (∫⁻ t in Ioc u v, g t) = ∫⁻ t in Icc u v, g t :=
      setLIntegral_congr Ioc_ae_eq_Icc
    rw [he]
    exact lintegral_bound_of_rational_enclosures (hsub hu).1 (hsub hv).2 hfin _
      (hbound u (hsub hu) v (hsub hv) huv)
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · simpa only [Real.dist_eq] using hseg x y hx hy hxy
  · subst y
    simp only [sub_self, abs_zero, ENNReal.ofReal_zero, zero_le]
  · simpa only [Real.dist_eq, abs_sub_comm, uIoc_comm y x] using hseg y x hy hx hyx
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanIndexHorizontalACL ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
 theorem meanIndex_horizontal_ACL_derivative
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (Q : C(ℂ, X)) {a b c d : ℝ} (J : Set ℝ) (hJ : MeasurableSet J)
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox (Icc a b) J))
    (hpos : ∀ z ∈ planarSliceBox (Icc a b) J, 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox (Icc a b) J, diskRayProjection (Ψ z) = F (Q z))
    (v : ℂ → ℝ) (hv : ∀ z (hz : z ∈ planarSliceBox (Icc a b) J),
      v z = meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) ⟨Ψ z, hpos z hz⟩)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ Q '' planarSliceBox (Icc a b) J))
    (hinj : InjOn (F ∘ Q) (planarSliceBox (Icc a b) J))
    (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ)
    (hfin : (∫⁻ z in planarSliceBox (Icc a b) J, ρ z) < ∞)
    (hcounts : ∀ᵐ y ∂volume, ∀ p q : ℚ, Icc (p : ℝ) q ⊆ Icc a b →
      (∫⁻ γ : A, pathImageCount
        (Q '' (planarSliceBox (Icc (p : ℝ) q) J ∩ Complex.im ⁻¹' {y})) γ.val ∂(η : Measure A)) ≤
        ∫⁻ x in Icc (p : ℝ) q, ρ ⟨x, y⟩) :
    ∀ᵐ y ∂volume.restrict J,
      AbsolutelyContinuousOnInterval (fun x => v ⟨x, y⟩) c d ∧
        (∀ᵐ x ∂volume.restrict (Icc c d),
          |deriv (fun t => v ⟨t, y⟩) x| ≤ (ρ ⟨x, y⟩).toReal) := by
  have hG : Measurable (fun y : ℝ => ∫⁻ x in Icc a b, ρ ⟨x, y⟩) :=
    (hρ.comp (Complex.equivRealProdCLM.symm.continuous.comp continuous_swap).measurable).lintegral_prod_right'
  have hfinite : ∀ᵐ y ∂volume.restrict J, (∫⁻ x in Icc a b, ρ ⟨x, y⟩) < ∞ := by
    apply ae_lt_top hG
    rw [← lintegral_planarSliceBox measurableSet_Icc hJ ρ hρ]
    exact hfin.ne
  filter_upwards [ae_restrict_mem hJ, hfinite, ae_mono Measure.restrict_le_self hcounts]
    with s hs hsfin hscount
  have hlocal : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y →
      ∀ p q : ℚ, a < (p : ℝ) → (p : ℝ) < x → y < (q : ℝ) → (q : ℝ) < b →
        ENNReal.ofReal (dist (v ⟨x, s⟩) (v ⟨y, s⟩)) ≤ ∫⁻ t in Icc (p : ℝ) q, ρ ⟨t, s⟩ := by
    intro x hx y hy hxy p q hp hpx hyq hq
    have hIxy : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1.le hy.2.le
    have hIpq : Icc (p : ℝ) q ⊆ Icc a b := Icc_subset_Icc hp.le hq.le
    have hxy_pq : Icc x y ⊆ Icc (p : ℝ) q := Icc_subset_Icc hpx.le hyq.le
    have hb := meanIndex_horizontal_segment_bound hsch hsep A K hK hKS η F f hf hmap
      Q (Icc a b) J Ψ hΨ hpos hproj v hv hF hinj hxy hIxy hs
    have hwide : ENNReal.ofReal |v ⟨y, s⟩ - v ⟨x, s⟩| ≤
        ∫⁻ γ : A, pathImageCount
          (Q '' (planarSliceBox (Icc (p : ℝ) q) J ∩ Complex.im ⁻¹' {s})) γ.val ∂(η : Measure A) :=
      hb.trans (lintegral_mono fun γ => pathImageCount_mono_set
        (image_mono (inter_subset_inter_left _ (planarSliceBox_mono hxy_pq Subset.rfl))) γ.val)
    simpa only [Real.dist_eq, abs_sub_comm] using hwide.trans (hscount p q hIpq)
  exact ⟨locally_absolutelyContinuous_of_rational_bounds (fun x => v ⟨x, s⟩)
      (fun x => ρ ⟨x, s⟩) hac hcd hdb hsfin hlocal,
    locally_ae_abs_deriv_le_of_rational_bounds (fun x => v ⟨x, s⟩)
      (fun x => ρ ⟨x, s⟩)
      (hρ.comp (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).measurable) hac hcd hdb hsfin hlocal⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathImageOccupation ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma eventually_dyadic_cells_inside_compact {K V : Set PathTime}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (2 ^ n),
      (Icc (dyadicLeft n i) (dyadicRight n i) ∩ K).Nonempty →
      Icc (dyadicLeft n i) (dyadicRight n i) ⊆ V := by
  obtain ⟨δ, hδ, hd⟩ := hK.exists_thickening_subset_open hV hKV
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  filter_upwards [(tendsto_order.mp hz).2 δ hδ] with n hn i hi t ht
  obtain ⟨s, hs, hsK⟩ := hi
  exact hd (mem_thickening_iff.mpr ⟨s, hsK, (dyadicCell_dist_le n i ht hs).trans_lt hn⟩)
lemma exists_small_dyadic_images_ge {X : Type*} [MetricSpace X]
    (γ : C(PathTime, X)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ i : Fin (2 ^ n),
      ediam (γ '' Icc (dyadicLeft n i) (dyadicRight n i)) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  obtain ⟨n, hn, hN⟩ := (((tendsto_order.mp hz).2 δ hδ).and (eventually_ge_atTop N)).exists
  refine ⟨n, hN, fun i => ediam_le ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hd ((dyadicCell_dist_le n i hs ht).trans_lt hn)).le
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
lemma path_hausdorff_image_compact_le_open (γ : RectifiablePath X)
    {K V : Set PathTime} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    (μH[1] : Measure X) (γ.val '' K) ≤ pathLengthMeasure γ V := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  choose k hkn hk using fun n => exists_small_dyadic_images_ge γ.val (hr n) n
  let A : ∀ n : ℕ, Fin (2 ^ k n) → Set X :=
    fun n i => γ.val '' (Icc (dyadicLeft (k n) i) (dyadicRight (k n) i) ∩ K)
  have hcover (n : ℕ) : γ.val '' K ⊆ ⋃ i, A n i := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := exists_dyadicCell_mem (k n) t
    exact mem_iUnion.mpr ⟨i, t, ⟨hi, ht⟩, rfl⟩
  have hrad : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa only [r, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hfine : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (2 ^ k n),
      (Icc (dyadicLeft (k n) i) (dyadicRight (k n) i) ∩ K).Nonempty →
      Icc (dyadicLeft (k n) i) (dyadicRight (k n) i) ⊆ V :=
    (tendsto_atTop_mono hkn tendsto_id).eventually
      (eventually_dyadic_cells_inside_compact hK hV hKV)
  apply (Measure.hausdorffMeasure_le_liminf_sum 1 (γ.val '' K)
    (fun n => ENNReal.ofReal (r n)) hrad A
    (Eventually.of_forall fun n i => (ediam_mono (image_mono inter_subset_left)).trans (hk n i))
    (Eventually.of_forall hcover)).trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards [hfine] with n hn
  simp only [ENNReal.rpow_one]
  calc
    ∑ i, ediam (A n i) ≤ ∑ i : Fin (2 ^ k n),
        (pathLengthMeasure γ).restrict (Icc (dyadicLeft (k n) i) (dyadicRight (k n) i)) V := by
      apply Finset.sum_le_sum
      intro i _
      rw [Measure.restrict_apply hV.measurableSet]
      by_cases hi : (Icc (dyadicLeft (k n) i) (dyadicRight (k n) i) ∩ K).Nonempty
      · rw [inter_eq_self_of_subset_right (hn i hi), pathLengthMeasure_Icc γ (dyadicLeft_le_right _ _)]
        apply ediam_le
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        exact eVariationOn.edist_le γ.val hs.1 ht.1
      · have he : A n i = ∅ := by simp only [A, not_nonempty_iff_eq_empty.mp hi, image_empty]
        rw [he, ediam_empty]
        exact bot_le
    _ = pathLengthMeasure γ V := by
      rw [← Measure.finsetSum_apply, sum_dyadic_restrict]
lemma path_hausdorff_image_compact_le_length (γ : RectifiablePath X)
    {K : Set PathTime} (hK : IsCompact K) :
    (μH[1] : Measure X) (γ.val '' K) ≤ pathLengthMeasure γ K := by
  rw [K.measure_eq_iInf_isOpen (pathLengthMeasure γ)]
  exact le_iInf fun V => le_iInf fun hKV => le_iInf fun hV =>
    path_hausdorff_image_compact_le_open γ hK hV hKV
theorem path_image_hausdorff_le_occupation (γ : RectifiablePath X) :
    (μH[1] : Measure X).restrict (range γ.val) ≤ pathOccupation γ := by
  let ν := (μH[1] : Measure X).restrict (range γ.val)
  have hfin : ν univ < ∞ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (path_hausdorff_length_le_variation γ.val).trans_lt (lt_top_iff_ne_top.mpr γ.property)
  let : IsFiniteMeasure ν := ⟨hfin⟩
  apply Measure.le_iff.mpr
  intro S hS
  change ν S ≤ pathOccupation γ S
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν S)]
  apply iSup_le
  intro F
  apply iSup_le
  intro hFS
  apply iSup_le
  intro hF
  apply le_trans ?_ (measure_mono hFS)
  change (μH[1] : Measure X).restrict (range γ.val) F ≤ pathOccupation γ F
  rw [Measure.restrict_apply hF.measurableSet, pathOccupation_apply γ hF.measurableSet]
  have he : F ∩ range γ.val = γ.val '' (γ.val ⁻¹' F) := by
    ext x
    simp only [mem_inter_iff, mem_range, mem_image, mem_preimage]
    aesop
  rw [he]
  exact path_hausdorff_image_compact_le_length γ (hF.preimage γ.val.continuous).isCompact
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalImageOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
public def physicalStageImage (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) (n : ℕ) : Set Y :=
  ⋃ i : Fin (2 ^ n), if γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
    then (physicalValue e y₀ ∘ γ) '' Icc (dyadicLeft n i) (dyadicRight n i) else ∅
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma physicalSubpath_range (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X))
    {a b : PathTime} (hab : a ≤ b) (hγ : γ ∈ pathsInsideOn U a b) :
    range (physicalSubpath e hab ⟨γ, hγ⟩) =
      (physicalValue e y₀ ∘ γ) '' Icc a b := by
  have he : (physicalSubpath e hab ⟨γ, hγ⟩ : PathTime → Y) =
      (physicalValue e y₀ ∘ γ) ∘ timeClip a b := by
    funext t
    have ht : timeClip a b t ∈ Icc a b := by
      rw [← range_timeClip hab]
      exact mem_range_self t
    exact ((congrArg (fun f : C(PathTime, Y) => f t)
      (physicalSubpath_comp_clip e hab ⟨γ, hγ⟩)).symm).trans
        (physicalValue_subpath e y₀ hab ⟨γ, hγ⟩ ht).symm
  rw [he, range_comp, range_timeClip hab]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma physicalStageImage_subset (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) (n : ℕ) :
    physicalStageImage e y₀ γ n ⊆ (physicalValue e y₀ ∘ γ) '' (γ ⁻¹' U) := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  split_ifs at hi with hgood
  · exact image_mono hgood hi
  · exact False.elim hi
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma monotone_physicalStageImage (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) :
    Monotone (physicalStageImage e y₀ γ) := by
  apply monotone_nat_of_le_succ
  intro n y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  split_ifs at hi with hgood
  · obtain ⟨t, ht, rfl⟩ := hi
    rw [dyadicCell_split] at ht
    rcases ht with ht | ht
    · apply mem_iUnion.mpr
      refine ⟨dyadicEven n i, ?_⟩
      have hc : γ ∈ pathsInsideOn U (dyadicLeft (n+1) (dyadicEven n i))
          (dyadicRight (n+1) (dyadicEven n i)) := by
        apply hgood.mono_left
        rw [dyadicCell_split n i]
        exact subset_union_left
      simp only [if_pos hc]
      exact ⟨t, ht, rfl⟩
    · apply mem_iUnion.mpr
      refine ⟨dyadicOdd n i, ?_⟩
      have hc : γ ∈ pathsInsideOn U (dyadicLeft (n+1) (dyadicOdd n i))
          (dyadicRight (n+1) (dyadicOdd n i)) := by
        apply hgood.mono_left
        rw [dyadicCell_split n i]
        exact subset_union_right
      simp only [if_pos hc]
      exact ⟨t, ht, rfl⟩
  · exact False.elim hi
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma iUnion_physicalStageImage (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : C(PathTime, X)) :
    (⋃ n, physicalStageImage e y₀ γ n) = (physicalValue e y₀ ∘ γ) '' (γ ⁻¹' U) := by
  apply Subset.antisymm (iUnion_subset (physicalStageImage_subset e y₀ γ))
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp ((iUnion_insideDyadicCell (hU.preimage γ.continuous)).symm ▸ ht)
  apply mem_iUnion.mpr
  refine ⟨p.val.1, mem_iUnion.mpr ⟨p.val.2, ?_⟩⟩
  have hg : γ ∈ pathsInsideOn U (dyadicLeft p.val.1 p.val.2) (dyadicRight p.val.1 p.val.2) := p.property
  rw [if_pos hg]
  exact ⟨t, hp, rfl⟩
lemma physicalStageImage_hausdorff_le (e : G ≃ₜ U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (n : ℕ) :
    (μH[1] : Measure Y).restrict (physicalStageImage e y₀ γ.val n) ≤
      physicalStageOccupation e y₀ n γ.val := by
  unfold physicalStageImage physicalStageOccupation
  apply le_trans Measure.restrict_iUnion_le
  rw [Measure.sum_fintype]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · rw [if_pos hi]
    have hr := physicalDyadicPath_rectifiable e y₀ γ.property n i
    rw [physicalDyadicPath_of_mem e y₀ n i γ.val hi] at hr ⊢
    rw [← physicalSubpath_range e y₀ γ.val (dyadicLeft_le_right n i) hi,
      rectifiableOccupationCode_eq hr]
    exact path_image_hausdorff_le_occupation ⟨_, hr⟩
  · rw [if_neg hi, Measure.restrict_empty]
    exact bot_le
theorem physical_image_hausdorff_le_occupation (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    (μH[1] : Measure Y).restrict ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U)) ≤
      dyadicPhysicalOccupation e y₀ γ := by
  rw [← iUnion_physicalStageImage e hU y₀ γ.val]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_iUnion_apply_eq_iSup (monotone_physicalStageImage e y₀ γ.val).directed_le hS,
    dyadicPhysicalOccupation_apply e y₀ γ hS]
  exact iSup_mono fun n => physicalStageImage_hausdorff_le e y₀ γ n S
theorem simple_subarc_physical_length_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) (α : C(PathTime, X))
    (hinj : Injective α) (hsub : range α ⊆ range γ.val) :
    physicalDomainLength e y₀ α ≤ physicalDomainLength e y₀ γ.val := by
  apply (simple_quotient_arc_physical_length_le e y₀ α hinj).trans
  have hs : (physicalValue e y₀ ∘ α) '' (α ⁻¹' U) ⊆
      (physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := hsub (mem_range_self t)
    exact ⟨s, by simpa only [mem_preimage, hs] using ht, by simp only [comp_apply, hs]⟩
  calc
    (μH[1] : Measure Y) ((physicalValue e y₀ ∘ α) '' (α ⁻¹' U)) ≤
      (μH[1] : Measure Y) ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U)) := measure_mono hs
    _ = ((μH[1] : Measure Y).restrict
      ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U))) univ := (Measure.restrict_apply_univ _).symm
    _ ≤ dyadicPhysicalOccupation e y₀ γ univ := physical_image_hausdorff_le_occupation e hU y₀ γ univ
    _ = _ := dyadicPhysicalOccupation_univ e y₀ γ
theorem simple_subarc_physical_occupation_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ α : FinitePhysicalPath e y₀)
    (hinj : Injective α.val) (hsub : range α.val ⊆ range γ.val) :
    dyadicPhysicalOccupation e y₀ α ≤ dyadicPhysicalOccupation e y₀ γ := by
  apply (simple_arc_physical_occupation_le e hU y₀ α hinj).trans
  apply le_trans (Measure.restrict_mono_set _ ?_) (physical_image_hausdorff_le_occupation e hU y₀ γ)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs⟩ := hsub (mem_range_self t)
  exact ⟨s, by simpa only [mem_preimage, hs] using ht, by simp only [comp_apply, hs]⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalOccupationCode ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
public def physicalOccupationCode (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) : Measure Y :=
  if h : physicalDomainLength e y₀ γ < ∞ then dyadicPhysicalOccupation e y₀ ⟨γ, h⟩ else 0
lemma physicalOccupationCode_eq (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    physicalOccupationCode e y₀ γ.val = dyadicPhysicalOccupation e y₀ γ := by
  simp only [physicalOccupationCode, dif_pos γ.property]
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
lemma measurable_physicalOccupationCode (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) :
    Measurable (physicalOccupationCode e y₀) := by
  have hm := (measurable_dyadicPhysicalOccupation e hU y₀).dite
    (show Measurable (fun _ => (0 : Measure Y)) from measurable_const)
    (measurableSet_finitePhysicalDomainLength e hU y₀)
  convert hm using 1
  funext γ
  unfold physicalOccupationCode
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ h₁).elim
  · exact (h₁ h₂).elim
  · rfl
public def meanPhysicalOccupation (e : G ≃ₜ U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) : Measure Y :=
  (μ : Measure C(PathTime, X)).bind (physicalOccupationCode e y₀)
lemma meanPhysicalOccupation_apply (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) {S : Set Y} (hS : MeasurableSet S) :
    meanPhysicalOccupation e y₀ μ S =
      ∫⁻ γ, physicalOccupationCode e y₀ γ S ∂(μ : Measure C(PathTime, X)) :=
  Measure.bind_apply hS (measurable_physicalOccupationCode e hU y₀).aemeasurable
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
lemma physicalOccupationCode_simple_subarc_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ α : C(PathTime, X)) (hγ : physicalDomainLength e y₀ γ < ∞)
    (hi : Injective α) (hs : range α ⊆ range γ) :
    physicalOccupationCode e y₀ α ≤ physicalOccupationCode e y₀ γ := by
  have hα : physicalDomainLength e y₀ α < ∞ :=
    (simple_subarc_physical_length_le e hU y₀ ⟨γ, hγ⟩ α hi hs).trans_lt hγ
  rw [physicalOccupationCode_eq e y₀ ⟨α, hα⟩, physicalOccupationCode_eq e y₀ ⟨γ, hγ⟩]
  exact simple_subarc_physical_occupation_le e hU y₀ ⟨γ, hγ⟩ ⟨α, hα⟩ hi hs
lemma meanPhysicalOccupation_map_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) (f : C(PathTime, X) → C(PathTime, X))
    (hfm : AEMeasurable f (μ : Measure C(PathTime, X)))
    (hγ : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), physicalDomainLength e y₀ γ < ∞)
    (hi : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), Injective (f γ))
    (hs : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), range (f γ) ⊆ range γ) :
    meanPhysicalOccupation e y₀ (μ.map hfm) ≤ meanPhysicalOccupation e y₀ μ := by
  apply Measure.le_iff.mpr
  intro S hS
  have hm : Measurable (fun γ => physicalOccupationCode e y₀ γ S) :=
    (Measure.measurable_coe hS).comp (measurable_physicalOccupationCode e hU y₀)
  rw [meanPhysicalOccupation_apply e hU y₀ _ hS, meanPhysicalOccupation_apply e hU y₀ _ hS,
    ProbabilityMeasure.toMeasure_map, lintegral_map' hm.aemeasurable hfm]
  apply lintegral_mono_ae
  filter_upwards [hγ, hi, hs] with γ hγ hi hs
  exact physicalOccupationCode_simple_subarc_le e hU y₀ γ (f γ) hγ hi hs S
lemma meanPhysicalOccupation_mono (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (μ ν : ProbabilityMeasure C(PathTime, X)) (c : ℝ≥0∞)
    (h : (μ : Measure C(PathTime, X)) ≤ c • (ν : Measure C(PathTime, X))) :
    meanPhysicalOccupation e y₀ μ ≤ c • meanPhysicalOccupation e y₀ ν := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [meanPhysicalOccupation_apply e hU y₀ μ hS, Measure.smul_apply,
    meanPhysicalOccupation_apply e hU y₀ ν hS, smul_eq_mul]
  simpa only [lintegral_smul_measure, smul_eq_mul] using
    (lintegral_mono' h (le_refl (fun γ => physicalOccupationCode e y₀ γ S)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalSliceOccupation ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
omit [MeasurableSpace Y] [BorelSpace Y] in
 theorem physical_chart_image_subset (e : G ≃ₜ U) (y₀ : Y)
    (π : Y → X) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) {A : Set ℂ} (hA : MapsTo φ A G) (γ : C(PathTime, X)) :
    φ '' (A ∩ (π ∘ φ) ⁻¹' range γ) ⊆
      (physicalValue e y₀ ∘ γ) '' (γ ⁻¹' U) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, ht⟩ := hz.2
  have hez := he ⟨φ z, hA hz.1⟩
  have htu : γ t ∈ U := by
    rw [ht]
    change π (φ z) ∈ U
    rw [← hez]
    exact (e ⟨φ z, hA hz.1⟩).property
  refine ⟨t, htu, ?_⟩
  change physicalValue e y₀ (γ t) = φ z
  rw [physicalValue, dif_pos htu]
  have heq : (⟨γ t, htu⟩ : U) = e ⟨φ z, hA hz.1⟩ :=
    Subtype.ext (ht.trans hez.symm)
  rw [heq, e.symm_apply_apply]
 theorem compact_chart_length_le_occupation (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) {A : Set ℂ} (hA : MapsTo φ A G)
    (j : Y → ℂ) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (hφA : MeasurableSet (φ '' A)) (γ : FinitePhysicalPath e y₀) :
    (μH[1] : Measure ℂ) (A ∩ (π ∘ φ) ⁻¹' range γ.val) ≤
      (B : ℝ≥0∞) * physicalOccupationCode e y₀ γ.val (φ '' A) := by
  let E := A ∩ (π ∘ φ) ⁻¹' range γ.val
  have hEA : E ⊆ A := inter_subset_left
  have hid : j '' (φ '' E) = E := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hj z (hEA hz)]
    · intro hw
      exact ⟨φ w, ⟨w, hw, rfl⟩, hj w (hEA hw)⟩
  calc
    (μH[1] : Measure ℂ) E = (μH[1] : Measure ℂ) (j '' (φ '' E)) := congrArg _ hid.symm
    _ ≤ (B : ℝ≥0∞) * (μH[1] : Measure Y) (φ '' E) := by
      simpa only [ENNReal.rpow_one] using
        (hB.mono (image_mono hEA)).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ (B : ℝ≥0∞) * physicalOccupationCode e y₀ γ.val (φ '' A) := by
      apply mul_le_mul' le_rfl
      rw [physicalOccupationCode_eq e y₀ γ]
      have hsub := physical_chart_image_subset e y₀ π he φ hA γ.val
      calc
        (μH[1] : Measure Y) (φ '' E) ≤ (μH[1] : Measure Y)
            ((φ '' A) ∩ ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U))) :=
          measure_mono (subset_inter (image_mono hEA) hsub)
        _ = ((μH[1] : Measure Y).restrict
            ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U))) (φ '' A) :=
          (Measure.restrict_apply hφA).symm
        _ ≤ _ := physical_image_hausdorff_le_occupation e hU y₀ γ _
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
 theorem mean_compactChartFiberCount_le_occupation
    (hcoarea : PlanarLipschitzFiberCoarea)
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A : Set ℂ} (hA : IsCompact A) (hAG : MapsTo φ A G)
    (j : Y → ℂ) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (K : Set C(PathTime, X)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K)
    (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    (L : ℝ≥0) (f : ℂ → ℝ) (hf : LipschitzWith L f) :
    (∫⁻ y, ∫⁻ γ : K, pathImageCount ((π ∘ φ) '' (A ∩ f ⁻¹' {y})) γ.val
      ∂(η : Measure K)) ≤
      (L : ℝ≥0∞) * B * meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) (φ '' A) := by
  have hφA : MeasurableSet (φ '' A) := (hA.image hφ).measurableSet
  have hlen (γ : K) := compact_chart_length_le_occupation e hU y₀ π he φ hAG j hj B hB hφA
    ⟨γ.val, hfinite γ.val γ.property⟩
  have hfin (γ : K) : (μH[1] : Measure ℂ) (A ∩ (π ∘ φ) ⁻¹' range γ.val) < ∞ := by
    apply (hlen γ).trans_lt
    apply ENNReal.mul_lt_top ENNReal.coe_lt_top
    rw [physicalOccupationCode_eq e y₀ ⟨γ.val, hfinite γ.val γ.property⟩]
    exact lt_of_le_of_lt (measure_mono (subset_univ _))
      (by rw [dyadicPhysicalOccupation_univ]; exact hfinite γ.val γ.property)
  calc
    _ ≤ (L : ℝ≥0∞) * ∫⁻ γ : K, (μH[1] : Measure ℂ)
        (A ∩ (π ∘ φ) ⁻¹' range γ.val) ∂(η : Measure K) :=
      mean_compactPhysicalFiberCount_integral_le hcoarea (π ∘ φ) (hπ.comp hφ) hA K hK
        (η : Measure K) L f hf (Eventually.of_forall hfin)
    _ ≤ (L : ℝ≥0∞) * ∫⁻ γ : K,
        (B : ℝ≥0∞) * physicalOccupationCode e y₀ γ.val (φ '' A) ∂(η : Measure K) :=
      mul_le_mul' le_rfl (lintegral_mono hlen)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, mul_assoc,
        meanPhysicalOccupation_apply e hU y₀ _ hφA, ProbabilityMeasure.toMeasure_map,
        lintegral_map]
      · exact (Measure.measurable_coe hφA).comp (measurable_physicalOccupationCode e hU y₀)
      · exact measurable_subtype_coe
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereSliceChart ===
section
open Set Function Filter Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem exists_sphereSliceChart (z : ℂ) :
    ∃ (B : ℝ≥0) (V : Set ℂ), IsOpen V ∧ z ∈ V ∧
      LipschitzOnWith B finiteCoord (((↑) : ℂ → Sphere) '' V) := by
  obtain ⟨B, W, hW, hB⟩ := finite_sphere_chart_inverse_pairs z
  have hc : Continuous (fun w : ℂ => (roundSphereEquiv (w : Sphere) : RoundAmbient)) :=
    continuous_subtype_val.comp (roundSphereEquiv.continuous.comp OnePoint.continuous_coe)
  obtain ⟨V, hVW, hV, hzV⟩ := _root_.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hW)
  refine ⟨B, V, hV, hzV, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨w, hw, rfl⟩ _ ⟨u, hu, rfl⟩
  change dist w u ≤ (B : ℝ) *
    dist (roundSphereEquiv (w : Sphere) : RoundAmbient) (roundSphereEquiv (u : Sphere) : RoundAmbient)
  exact hB w u (hVW hw) (hVW hu)
 theorem finiteCoord_lipschitz_on_compact_chart {A : Set ℂ} (hA : IsCompact A) :
    ∃ B : ℝ≥0, LipschitzOnWith B finiteCoord (((↑) : ℂ → Sphere) '' A) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hA.image OnePoint.continuous_coe)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨B, V, hV, hzV, hBV⟩ := exists_sphereSliceChart z
  refine ⟨B, ((↑) : ℂ → Sphere) '' V, mem_nhdsWithin_of_mem_nhds ?_, hBV⟩
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap V hV).mem_nhds ⟨z, hzV, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SphericalSliceDensity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem sphericalArea_setLIntegral_coe {A : Set ℂ} (hA : MeasurableSet A)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p in ((↑) : ℂ → Sphere) '' A, g p ∂sphericalArea) =
      ∫⁻ z in A, ENNReal.ofReal (sphericalAreaDensity z) * g (z : Sphere) := by
  have hm : MeasurableSet (((↑) : ℂ → Sphere) '' A) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA
  rw [← lintegral_indicator hm, lintegral_sphericalArea _ (hg.indicator hm),
    ← lintegral_indicator hA]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A <;> simp [hz]
 public def sliceChartDensity (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  (B : ℝ≥0∞) * ENNReal.ofReal (sphericalAreaDensity z) * g (z : Sphere)
 theorem measurable_sliceChartDensity (B : ℝ≥0) {g : Sphere → ℝ≥0∞} (hg : Measurable g) :
    Measurable (sliceChartDensity B g) :=
  (measurable_const.mul continuous_sphericalAreaDensity.measurable.ennreal_ofReal).mul
    (hg.comp OnePoint.continuous_coe.measurable)
 theorem sliceChartDensity_sq_integral_le (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, sliceChartDensity B g z ^ 2) ≤
      (4 * (B : ℝ≥0∞) ^ 2) * ∫⁻ p, g p ^ 2 ∂sphericalArea := by
  rw [lintegral_sphericalArea _ (hg.pow_const 2)]
  calc
    _ ≤ ∫⁻ z : ℂ, (4 * (B : ℝ≥0∞) ^ 2) *
        (ENNReal.ofReal (sphericalAreaDensity z) * g (z : Sphere) ^ 2) := by
      apply lintegral_mono
      intro z
      have ha : ENNReal.ofReal (sphericalAreaDensity z) ≤ 4 :=
        (ENNReal.ofReal_le_ofReal (sphericalAreaDensity_le_four z)).trans_eq (by norm_num)
      calc
        sliceChartDensity B g z ^ 2 = (B : ℝ≥0∞) ^ 2 *
            ((ENNReal.ofReal (sphericalAreaDensity z)) ^ 2 * g (z : Sphere) ^ 2) := by
          simp only [sliceChartDensity, mul_pow, mul_assoc]
        _ ≤ (B : ℝ≥0∞) ^ 2 * ((4 * ENNReal.ofReal (sphericalAreaDensity z)) *
            g (z : Sphere) ^ 2) := by
          have ha2 : ENNReal.ofReal (sphericalAreaDensity z) ^ 2 ≤
              4 * ENNReal.ofReal (sphericalAreaDensity z) := by
            simpa only [pow_two] using
              mul_le_mul' ha (le_refl (ENNReal.ofReal (sphericalAreaDensity z)))
          exact mul_le_mul' le_rfl (mul_le_mul' ha2 le_rfl)
        _ = _ := by ring
    _ = _ := lintegral_const_mul' _ _ (by finiteness)
 theorem sliceChartDensity_sq_integral_finite (B : ℝ≥0) (g : Sphere → ℝ≥0∞)
    (hg : Measurable g) (hfin : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻ z, sliceChartDensity B g z ^ 2) < ∞ :=
  (sliceChartDensity_sq_integral_le B g hg).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hfin)
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem mean_sphericalSliceCount_le_density
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {A : Set ℂ} (hA : IsCompact A) (hAG : MapsTo ((↑) : ℂ → Sphere) A G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord (((↑) : ℂ → Sphere) '' A))
    (K : Set C(PathTime, Sphere)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K) (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (L : ℝ≥0) (f : ℂ → ℝ) (hf : LipschitzWith L f) :
    (∫⁻ y, ∫⁻ γ : K, pathImageCount
      ((fun z : ℂ => π (z : Sphere)) '' (A ∩ f ⁻¹' {y})) γ.val ∂(η : Measure K)) ≤
      (L : ℝ≥0∞) * ∫⁻ z in A, sliceChartDensity B g z := by
  have hm := (hA.image OnePoint.continuous_coe).measurableSet
  have hb := mean_compactChartFiberCount_le_occupation hcoarea e hU y₀ π hπ he
    ((↑) : ℂ → Sphere) OnePoint.continuous_coe hA hAG finiteCoord
    (fun z _ => finiteCoord_coe z) B hB K hK η hfinite L f hf
  rw [hocc, withDensity_apply _ hm, sphericalArea_setLIntegral_coe hA.measurableSet g hg] at hb
  simpa only [Function.comp_def, sliceChartDensity, mul_assoc,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactIntegralComparison ===
section
open Set Filter MeasureTheory
open scoped ENNReal
namespace CircleDomainRigidity
 theorem ae_le_of_compact_setLIntegral_le {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hfin : (∫⁻ x, f x) < ∞)
    (h : ∀ K : Set ℝ, IsCompact K → (∫⁻ x in K, f x) ≤ ∫⁻ x in K, g x) :
    f ≤ᵐ[volume] g := by
  let ν : Measure ℝ := volume.withDensity f
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity hfin.ne
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
  intro S hS _
  rw [← withDensity_apply f hS]
  change ν S ≤ _
  rw [hS.measure_eq_iSup_isCompact ν]
  apply iSup_le
  intro K
  apply iSup_le
  intro hKS
  apply iSup_le
  intro hK
  change (volume.withDensity f) K ≤ _
  rw [withDensity_apply f hK.measurableSet]
  exact (h K hK).trans (lintegral_mono_set hKS)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanSlicePointwise ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
 theorem meanSliceCount_restrict (π : ℂ → X) (K : Set C(PathTime, X))
    (η : Measure K) (I J B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ y, ∫⁻ γ : K, pathImageCount
      (π '' (planarSliceBox I (J ∩ B) ∩ Complex.im ⁻¹' {y})) γ.val ∂η) =
      ∫⁻ y in B, ∫⁻ γ : K, pathImageCount
        (π '' (planarSliceBox I J ∩ Complex.im ⁻¹' {y})) γ.val ∂η := by
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ B
  · simp only [indicator_of_mem hy]
    apply lintegral_congr
    intro γ
    rw [pathImageCount_planarSliceBox_restrict, indicator_of_mem hy]
  · simp only [indicator_of_notMem hy]
    have he : (fun γ : K => pathImageCount
        (π '' (planarSliceBox I (J ∩ B) ∩ Complex.im ⁻¹' {y})) γ.val) = 0 := by
      funext γ
      rw [pathImageCount_planarSliceBox_restrict, indicator_of_notMem hy]
      rfl
    rw [he]
    change (∫⁻ _ : K, (0 : ℝ≥0∞) ∂η) = 0
    exact lintegral_zero
 theorem ae_meanSliceCount_le
    (π : ℂ → X) (hπ : Continuous π) (K : Set C(PathTime, X))
    (hK : ∀ γ ∈ K, Injective γ) (η : Measure K) [SFinite η]
    {I J : Set ℝ} (hI : IsCompact I) (hJ : IsCompact J)
    (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ)
    (hfin : (∫⁻ z in planarSliceBox I J, ρ z) < ∞)
    (hcoarea : ∀ B : Set ℝ, IsCompact B → B ⊆ J →
      (∫⁻ y, ∫⁻ γ : K, pathImageCount
        (π '' (planarSliceBox I B ∩ Complex.im ⁻¹' {y})) γ.val ∂η) ≤
          ∫⁻ z in planarSliceBox I B, ρ z) :
    ∀ᵐ y ∂volume, (∫⁻ γ : K, pathImageCount
      (π '' (planarSliceBox I J ∩ Complex.im ⁻¹' {y})) γ.val ∂η) ≤
        ∫⁻ x in I, ρ ⟨x, y⟩ := by
  have hN := (measurable_compactPhysicalFiberCount π hπ (isCompact_planarSliceBox hI hJ)
    Complex.im Complex.continuous_im K hK).comp measurable_swap
  apply ae_le_of_compact_setLIntegral_le hN.lintegral_prod_right'
    ((hcoarea J hJ Subset.rfl).trans_lt hfin)
  intro B hB
  change (∫⁻ y in B, ∫⁻ γ : K, pathImageCount
    (π '' (planarSliceBox I J ∩ Complex.im ⁻¹' {y})) γ.val ∂η) ≤ _
  rw [← meanSliceCount_restrict π K η I J B hB.measurableSet]
  apply (hcoarea (J ∩ B) (hJ.inter hB) inter_subset_left).trans
  rw [lintegral_planarSliceBox hI.measurableSet (hJ.inter hB).measurableSet ρ hρ]
  exact lintegral_mono_set inter_subset_right
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphericalSlicePointwise ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem ae_sphericalHorizontalCount_le_density
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {I J : Set ℝ} (hI : IsCompact I) (hJ : IsCompact J)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox I J) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox I J))
    (K : Set C(PathTime, Sphere)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K) (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ y ∂volume, (∫⁻ γ : K, pathImageCount
      ((fun z : ℂ => π (z : Sphere)) ''
        (planarSliceBox I J ∩ Complex.im ⁻¹' {y})) γ.val ∂(η : Measure K)) ≤
      ∫⁻ x in I, sliceChartDensity B g ⟨x, y⟩ := by
  have hA := isCompact_planarSliceBox hI hJ
  have hρ := measurable_sliceChartDensity B hg
  have hfin : (∫⁻ z in planarSliceBox I J, sliceChartDensity B g z) < ∞ := by
    let : IsFiniteMeasure (volume.restrict (planarSliceBox I J)) :=
      isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
    apply lintegral_lt_top_of_sq
    exact (lintegral_mono_set (subset_univ _)).trans_lt
      (by simpa only [Measure.restrict_univ] using sliceChartDensity_sq_integral_finite B g hg henergy)
  apply ae_meanSliceCount_le (fun z : ℂ => π (z : Sphere))
    (hπ.comp OnePoint.continuous_coe) K hK (η : Measure K) hI hJ _ hρ hfin
  intro C hC hCJ
  have hsub : planarSliceBox I C ⊆ planarSliceBox I J := planarSliceBox_mono Subset.rfl hCJ
  have hb := mean_sphericalSliceCount_le_density hcoarea e hU y₀ π hπ he
    (isCompact_planarSliceBox hI hC) (hAG.mono_left hsub) B (hB.mono (image_mono hsub))
    K hK η hfinite g hg hocc 1 Complex.im RCLike.lipschitzWith_im
  simpa only [ENNReal.coe_one, one_mul] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RationalSliceCounts ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem ae_sphericalHorizontal_rational_counts
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {I J : Set ℝ} (hJ : IsCompact J)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox I J) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox I J))
    (K : Set C(PathTime, Sphere)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K) (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ y ∂volume, ∀ p q : ℚ, Icc (p : ℝ) q ⊆ I →
      (∫⁻ γ : K, pathImageCount
        ((fun z : ℂ => π (z : Sphere)) ''
          (planarSliceBox (Icc (p : ℝ) q) J ∩ Complex.im ⁻¹' {y})) γ.val ∂(η : Measure K)) ≤
        ∫⁻ x in Icc (p : ℝ) q, sliceChartDensity B g ⟨x, y⟩ := by
  refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
  by_cases hpq : Icc (p : ℝ) q ⊆ I
  · have hsub := planarSliceBox_mono hpq (Subset.rfl : J ⊆ J)
    exact (ae_sphericalHorizontalCount_le_density hcoarea e hU y₀ π hπ he
      isCompact_Icc hJ (hAG.mono_left hsub) B (hB.mono (image_mono hsub))
      K hK η hfinite g hg hocc henergy).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hpq h).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalMeanIndexHorizontal ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem physicalMeanIndex_horizontal_ACL_derivative
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {a b c d : ℝ} (J : Set ℝ) (hJ : IsCompact J)
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox (Icc a b) J) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox (Icc a b) J))
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox (Icc a b) J))
    (hpos : ∀ z ∈ planarSliceBox (Icc a b) J, 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox (Icc a b) J, diskRayProjection (Ψ z) = F (π (z : Sphere)))
    (v : ℂ → ℝ) (hv : ∀ z (hz : z ∈ planarSliceBox (Icc a b) J),
      v z = meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) ⟨Ψ z, hpos z hz⟩)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox (Icc a b) J))
    (hinj : InjOn (fun z : ℂ => F (π (z : Sphere))) (planarSliceBox (Icc a b) J)) :
    ∀ᵐ y ∂volume.restrict J,
      AbsolutelyContinuousOnInterval (fun x => v ⟨x, y⟩) c d ∧
        (∀ᵐ x ∂volume.restrict (Icc c d), |deriv (fun t => v ⟨t, y⟩) x| ≤
          (sliceChartDensity B g ⟨x, y⟩).toReal) := by
  let Q : C(ℂ, Sphere) := ⟨fun z => π (z : Sphere), hπ.comp OnePoint.continuous_coe⟩
  have hρ := measurable_sliceChartDensity B hg
  have hrect := isCompact_planarSliceBox (I := Icc a b) isCompact_Icc hJ
  have hfin : (∫⁻ z in planarSliceBox (Icc a b) J, sliceChartDensity B g z) < ∞ := by
    let : IsFiniteMeasure (volume.restrict (planarSliceBox (Icc a b) J)) :=
      isFiniteMeasure_restrict.mpr hrect.measure_lt_top.ne
    apply lintegral_lt_top_of_sq
    exact (lintegral_mono_set (subset_univ _)).trans_lt
      (by simpa only [Measure.restrict_univ] using sliceChartDensity_sq_integral_finite B g hg henergy)
  exact meanIndex_horizontal_ACL_derivative hsch hsep A K hK hKS η F f hf hmap
    Q J hJ.measurableSet hac hcd hdb Ψ hΨ hpos hproj v hv hF hinj
    (sliceChartDensity B g) hρ hfin
    (ae_sphericalHorizontal_rational_counts hcoarea e hU y₀ π hπ he hJ hAG B hB
      A hA η hfinite g hg hocc henergy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarAxisSwap ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def planarAxisSwap (z : ℂ) : ℂ := ⟨z.im, z.re⟩
 theorem continuous_planarAxisSwap : Continuous planarAxisSwap :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_swap.comp Complex.equivRealProdCLM.continuous)
 @[simp] theorem planarAxisSwap_involutive (z : ℂ) : planarAxisSwap (planarAxisSwap z) = z := rfl
 theorem planarAxisSwap_bijective : Bijective planarAxisSwap :=
  (show Involutive planarAxisSwap from planarAxisSwap_involutive).bijective
 theorem planarAxisSwap_measurePreserving : MeasurePreserving planarAxisSwap := by
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    simpa only [Measure.volume_eq_prod] using
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  exact Complex.volume_preserving_equiv_real_prod.symm.comp
    (hs.comp Complex.volume_preserving_equiv_real_prod)
 theorem planarAxisSwap_preimage_box (I J : Set ℝ) :
    planarAxisSwap ⁻¹' planarSliceBox I J = planarSliceBox J I := by
  ext z
  change (z.im ∈ I ∧ z.re ∈ J) ↔ (z.re ∈ J ∧ z.im ∈ I)
  exact and_comm
 theorem planarAxisSwap_image_box (I J : Set ℝ) :
    planarAxisSwap '' planarSliceBox I J = planarSliceBox J I := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.2, hw.1⟩
  · intro hz
    exact ⟨planarAxisSwap z, ⟨hz.2, hz.1⟩, planarAxisSwap_involutive z⟩
 theorem planarAxisSwap_image_horizontal_fiber (I J : Set ℝ) (x : ℝ) :
    planarAxisSwap '' (planarSliceBox I J ∩ Complex.im ⁻¹' {x}) =
      planarSliceBox J I ∩ Complex.re ⁻¹' {x} := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hx⟩, rfl⟩
    exact ⟨⟨hw.2, hw.1⟩, hx⟩
  · rintro ⟨hz, hx⟩
    exact ⟨planarAxisSwap z, ⟨⟨hz.2, hz.1⟩, hx⟩, planarAxisSwap_involutive z⟩
 theorem lintegral_planarAxisSwap_box (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (ρ : ℂ → ℝ≥0∞) (hρ : Measurable ρ) :
    (∫⁻ z in planarSliceBox I J, ρ (planarAxisSwap z)) =
      ∫⁻ z in planarSliceBox J I, ρ z := by
  have hm : MeasurableSet (planarSliceBox J I) :=
    (hJ.preimage Complex.continuous_re.measurable).inter
      (hI.preimage Complex.continuous_im.measurable)
  rw [← planarAxisSwap_preimage_box J I]
  exact planarAxisSwap_measurePreserving.setLIntegral_comp_preimage hm hρ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VerticalSliceCounts ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem ae_sphericalVerticalCount_le_density
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {I J : Set ℝ} (hI : IsCompact I) (hJ : IsCompact J)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox I J) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox I J))
    (K : Set C(PathTime, Sphere)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K) (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ x ∂volume, (∫⁻ γ : K, pathImageCount
      ((fun z : ℂ => π (z : Sphere)) ''
        (planarSliceBox I J ∩ Complex.re ⁻¹' {x})) γ.val ∂(η : Measure K)) ≤
      ∫⁻ y in J, sliceChartDensity B g ⟨x, y⟩ := by
  let Q : ℂ → Sphere := fun z => π (z : Sphere)
  let ρ : ℂ → ℝ≥0∞ := sliceChartDensity B g
  have hρ : Measurable ρ := measurable_sliceChartDensity B hg
  have hfin : (∫⁻ z in planarSliceBox I J, ρ z) < ∞ := by
    let : IsFiniteMeasure (volume.restrict (planarSliceBox I J)) :=
      isFiniteMeasure_restrict.mpr (isCompact_planarSliceBox hI hJ).measure_lt_top.ne
    apply lintegral_lt_top_of_sq
    exact (lintegral_mono_set (subset_univ _)).trans_lt
      (by simpa only [Measure.restrict_univ] using sliceChartDensity_sq_integral_finite B g hg henergy)
  have hswapfin : (∫⁻ z in planarSliceBox J I, (ρ ∘ planarAxisSwap) z) < ∞ := by
    simpa only [Function.comp_apply, lintegral_planarAxisSwap_box J I hJ.measurableSet hI.measurableSet ρ hρ] using hfin
  have hswap := ae_meanSliceCount_le (Q ∘ planarAxisSwap)
    ((hπ.comp OnePoint.continuous_coe).comp continuous_planarAxisSwap)
    K hK (η : Measure K) hJ hI (ρ ∘ planarAxisSwap)
    (hρ.comp continuous_planarAxisSwap.measurable)
    hswapfin ?_
  · filter_upwards [hswap] with x hx
    simpa only [image_comp, planarAxisSwap_image_horizontal_fiber,
      Function.comp_apply, planarAxisSwap, Q, ρ] using hx
  · intro C hC hCI
    have hsub : planarSliceBox C J ⊆ planarSliceBox I J :=
      planarSliceBox_mono hCI Subset.rfl
    have hb := mean_sphericalSliceCount_le_density hcoarea e hU y₀ π hπ he
      (isCompact_planarSliceBox hC hJ) (hAG.mono_left hsub) B
      (hB.mono (image_mono hsub)) K hK η hfinite g hg hocc
      1 Complex.re RCLike.lipschitzWith_re
    change (∫⁻ y, ∫⁻ γ : K, pathImageCount
      (((fun z : ℂ => π (z : Sphere)) ∘ planarAxisSwap) ''
        (planarSliceBox J C ∩ Complex.im ⁻¹' {y})) γ.val ∂(η : Measure K)) ≤ _
    simp only [image_comp, planarAxisSwap_image_horizontal_fiber]
    simpa only [Function.comp_apply, lintegral_planarAxisSwap_box J C hJ.measurableSet
        hC.measurableSet ρ hρ, ENNReal.coe_one, one_mul, ρ] using hb
 theorem ae_sphericalVertical_rational_counts
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    {I J : Set ℝ} (hI : IsCompact I)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox I J) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox I J))
    (K : Set C(PathTime, Sphere)) (hK : ∀ γ ∈ K, Injective γ)
    (η : ProbabilityMeasure K) (hfinite : ∀ γ ∈ K, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ x ∂volume, ∀ p q : ℚ, Icc (p : ℝ) q ⊆ J →
      (∫⁻ γ : K, pathImageCount
        ((fun z : ℂ => π (z : Sphere)) ''
          (planarSliceBox I (Icc (p : ℝ) q) ∩ Complex.re ⁻¹' {x})) γ.val ∂(η : Measure K)) ≤
        ∫⁻ y in Icc (p : ℝ) q, sliceChartDensity B g ⟨x, y⟩ := by
  refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
  by_cases hpq : Icc (p : ℝ) q ⊆ J
  · have hsub := planarSliceBox_mono (Subset.rfl : I ⊆ I) hpq
    exact (ae_sphericalVerticalCount_le_density hcoarea e hU y₀ π hπ he
      hI isCompact_Icc (hAG.mono_left hsub) B (hB.mono (image_mono hsub))
      K hK η hfinite g hg hocc henergy).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hpq h).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalMeanIndexVertical ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem physicalMeanIndex_vertical_ACL_derivative
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {a b c d : ℝ} (I : Set ℝ) (hI : IsCompact I)
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox I (Icc a b)) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox I (Icc a b)))
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox I (Icc a b)))
    (hpos : ∀ z ∈ planarSliceBox I (Icc a b), 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox I (Icc a b), diskRayProjection (Ψ z) = F (π (z : Sphere)))
    (v : ℂ → ℝ) (hv : ∀ z (hz : z ∈ planarSliceBox I (Icc a b)),
      v z = meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) ⟨Ψ z, hpos z hz⟩)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox I (Icc a b)))
    (hinj : InjOn (fun z : ℂ => F (π (z : Sphere))) (planarSliceBox I (Icc a b))) :
    ∀ᵐ x ∂volume.restrict I,
      AbsolutelyContinuousOnInterval (fun y => v ⟨x, y⟩) c d ∧
        (∀ᵐ y ∂volume.restrict (Icc c d), |deriv (fun t => v ⟨x, t⟩) y| ≤
          (sliceChartDensity B g ⟨x, y⟩).toReal) := by
  let Q : C(ℂ, Sphere) := ⟨fun z => π ((planarAxisSwap z : ℂ) : Sphere),
    (hπ.comp OnePoint.continuous_coe).comp continuous_planarAxisSwap⟩
  let ρ : ℂ → ℝ≥0∞ := sliceChartDensity B g
  have hρ : Measurable ρ := measurable_sliceChartDensity B hg
  have hswap : MapsTo planarAxisSwap (planarSliceBox (Icc a b) I)
      (planarSliceBox I (Icc a b)) := fun _ hz => ⟨hz.2, hz.1⟩
  have hQimage : Q '' planarSliceBox (Icc a b) I =
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox I (Icc a b) := by
    change ((fun z : ℂ => π (z : Sphere)) ∘ planarAxisSwap) '' _ = _
    rw [image_comp, planarAxisSwap_image_box]
  have hfin : (∫⁻ z in planarSliceBox I (Icc a b), ρ z) < ∞ := by
    let : IsFiniteMeasure (volume.restrict (planarSliceBox I (Icc a b))) :=
      isFiniteMeasure_restrict.mpr (isCompact_planarSliceBox hI isCompact_Icc).measure_lt_top.ne
    apply lintegral_lt_top_of_sq
    exact (lintegral_mono_set (subset_univ _)).trans_lt
      (by simpa only [Measure.restrict_univ] using sliceChartDensity_sq_integral_finite B g hg henergy)
  have hc := ae_sphericalVertical_rational_counts hcoarea e hU y₀ π hπ he hI
    hAG B hB A hA η hfinite g hg hocc henergy
  have hswapfin : (∫⁻ z in planarSliceBox (Icc a b) I, (ρ ∘ planarAxisSwap) z) < ∞ := by
    simpa only [Function.comp_apply, lintegral_planarAxisSwap_box (Icc a b) I measurableSet_Icc hI.measurableSet ρ hρ] using hfin
  have hr := meanIndex_horizontal_ACL_derivative hsch hsep A K hK hKS η F f hf hmap
    Q I hI.measurableSet hac hcd hdb (Ψ ∘ planarAxisSwap)
    (hΨ.comp continuous_planarAxisSwap.continuousOn hswap)
    (fun z hz => hpos _ (hswap hz)) (fun z hz => hproj _ (hswap hz))
    (v ∘ planarAxisSwap) (fun z hz => hv _ (hswap hz))
    (fun γ => by simpa only [hQimage] using hF γ) ?_
    (ρ ∘ planarAxisSwap) (hρ.comp continuous_planarAxisSwap.measurable)
    hswapfin ?_
  · simpa only [Function.comp_apply, planarAxisSwap, ρ] using hr
  · intro z hz w hw hzw
    apply planarAxisSwap_bijective.injective
    exact hinj (hswap hz) (hswap hw) hzw
  · filter_upwards [hc] with x hx
    intro p q hpq
    have hi := hx p q hpq
    change (∫⁻ γ : A, pathImageCount
      (((fun z : ℂ => π (z : Sphere)) ∘ planarAxisSwap) ''
        (planarSliceBox (Icc (p : ℝ) q) I ∩ Complex.im ⁻¹' {x})) γ.val ∂(η : Measure A)) ≤ _
    simpa only [image_comp, planarAxisSwap_image_horizontal_fiber,
      Function.comp_apply, planarAxisSwap, ρ] using hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalMeanIndexSobolev ===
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
 theorem sliceChartDensity_memLp_rectangle
    (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) (a b c d : ℝ) :
    MemLp (fun p : ℝ × ℝ => (sliceChartDensity B g ⟨p.1, p.2⟩).toReal) 2
      (volume.restrict (Icc a b ×ˢ Icc c d)) := by
  have hL := memLp_two_toReal_of_lintegral_sq_ne_top volume
    (measurable_sliceChartDensity B hg) (sliceChartDensity_sq_integral_finite B g hg henergy).ne
  have hP := hL.comp_measurePreserving
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
  exact hP.restrict (Icc a b ×ˢ Icc c d)
 theorem physicalMeanIndex_rectangle_weak_gradient
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {a₀ a b b₀ c₀ c d d₀ : ℝ}
    (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hc : c₀ < c) (hcd : c < d) (hd : d < d₀)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hpos : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀), 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀),
      diskRayProjection (Ψ z) = F (π (z : Sphere)))
    (hF : ∀ γ : A, InjOn F (range γ.val ∪
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hinj : InjOn (fun z : ℂ => F (π (z : Sphere)))
      (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀))) :
    let v := liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) Ψ
    let v₂ : ℝ × ℝ → ℝ := fun p => v ⟨p.1, p.2⟩
    MemLp v₂ 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
    ∃ Gx Gy : ℝ × ℝ → ℝ, Measurable Gx ∧ Measurable Gy ∧
      MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
      MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
      (∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d),
        |Gx p| ≤ (sliceChartDensity B g ⟨p.1, p.2⟩).toReal ∧
        |Gy p| ≤ (sliceChartDensity B g ⟨p.1, p.2⟩).toReal) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ioo c d →
        (∫p in Icc a b ×ˢ Icc c d, v₂ p * (fderiv ℝ φ p) (1, 0)) =
          -(∫p in Icc a b ×ˢ Icc c d, Gx p * φ p) ∧
        (∫p in Icc a b ×ˢ Icc c d, v₂ p * (fderiv ℝ φ p) (0, 1)) =
          -(∫p in Icc a b ×ˢ Icc c d, Gy p * φ p) := by
  let v := liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) Ψ
  let v₂ : ℝ × ℝ → ℝ := fun p => v ⟨p.1, p.2⟩
  let ρ : ℝ × ℝ → ℝ := fun p => (sliceChartDensity B g ⟨p.1, p.2⟩).toReal
  have hsx : planarSliceBox (Icc a₀ b₀) (Icc c d) ⊆
      planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀) :=
    planarSliceBox_mono Subset.rfl (Icc_subset_Icc hc.le hd.le)
  have hsy : planarSliceBox (Icc a b) (Icc c₀ d₀) ⊆
      planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀) :=
    planarSliceBox_mono (Icc_subset_Icc ha.le hb.le) Subset.rfl
  have hs : planarSliceBox (Icc a b) (Icc c d) ⊆
      planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀) :=
    planarSliceBox_mono (Icc_subset_Icc ha.le hb.le) (Icc_subset_Icc hc.le hd.le)
  have hx := physicalMeanIndex_horizontal_ACL_derivative hsch hsep hcoarea e hU y₀ π hπ he
    A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap (Icc c d) isCompact_Icc
    ha hab.le hb (hAG.mono_left hsx) B (hB.mono (image_mono hsx)) Ψ (hΨ.mono hsx)
    (fun z hz => hpos z (hsx hz)) (fun z hz => hproj z (hsx hz)) v
    (fun z hz => liftedMeanGeometricIndex_eq hsch K hKS (η.map hf.aemeasurable) Ψ z (hpos z (hsx hz)))
    (fun γ => (hF γ).mono (union_subset_union Subset.rfl (image_mono hsx))) (hinj.mono hsx)
  have hy := physicalMeanIndex_vertical_ACL_derivative hsch hsep hcoarea e hU y₀ π hπ he
    A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap (Icc a b) isCompact_Icc
    hc hcd.le hd (hAG.mono_left hsy) B (hB.mono (image_mono hsy)) Ψ (hΨ.mono hsy)
    (fun z hz => hpos z (hsy hz)) (fun z hz => hproj z (hsy hz)) v
    (fun z hz => liftedMeanGeometricIndex_eq hsch K hKS (η.map hf.aemeasurable) Ψ z (hpos z (hsy hz)))
    (fun γ => (hF γ).mono (union_subset_union Subset.rfl (image_mono hsy))) (hinj.mono hsy)
  have hacx := hx.mono fun _ h => h.1
  have hacy := hy.mono fun _ h => h.1
  have hbx := hx.mono fun _ h => h.2
  have hby := hy.mono fun _ h => h.2
  have hvmeas : AEStronglyMeasurable v₂ (volume.restrict (Icc a b ×ˢ Icc c d)) := by
    rw [← rectangle_restrict_Ioo_eq_Icc]
    exact aestronglyMeasurable_on_rectangle_of_ACL v₂ hab hcd hacx hacy
  obtain ⟨M, hM⟩ := bounded_liftedMeanGeometricIndex_on_compact hsch K hK hKS (η.map hf.aemeasurable)
    (isCompact_planarSliceBox isCompact_Icc isCompact_Icc) Ψ hΨ hpos
  let : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c d)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hv₂ : MemLp v₂ 2 (volume.restrict (Icc a b ×ˢ Icc c d)) := by
    apply MemLp.of_bound hvmeas M
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact hM ⟨p.1, p.2⟩ (hs ⟨hp.1, hp.2⟩)
  have hρ : Measurable ρ := (measurable_sliceChartDensity B hg).ennreal_toReal.comp
    Complex.measurableEquivRealProd.symm.measurable
  exact ⟨hv₂, exists_rectangle_weak_gradient hab.le hcd.le hv₂ hρ
    (sliceChartDensity_memLp_rectangle B g hg henergy a b c d) hacx hacy hbx hby⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalMeanIndexWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem physicalMeanIndex_rectangle_sobolev_witness
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {a₀ a b b₀ c₀ c d d₀ : ℝ}
    (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hc : c₀ < c) (hcd : c < d) (hd : d < d₀)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hpos : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀), 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀),
      diskRayProjection (Ψ z) = F (π (z : Sphere)))
    (hF : ∀ γ : A, InjOn F (range γ.val ∪
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hinj : InjOn (fun z : ℂ => F (π (z : Sphere)))
      (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀))) :
    let v := liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) Ψ
    let v₂ : EuclideanPlane → ℝ := fun p => v ⟨p 0, p 1⟩
    ∃ H : DeGiorgi.MemW1pWitness 2 v₂
      (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)),
      ∀ i : Fin 2, ∀ᵐ p ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)),
        |H.weakGrad p i| ≤ (sliceChartDensity B g ⟨p 0, p 1⟩).toReal := by
  obtain ⟨hm, Gx, Gy, _, _, hx, hy, hbound, hweak⟩ :=
    physicalMeanIndex_rectangle_weak_gradient hsch hsep hcoarea e hU y₀ π hπ he
      A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap
      ha hab hb hc hcd hd hAG B hB Ψ hΨ hpos hproj hF hinj
  exact exists_bounded_rectangle_sobolev_witness hm hx hy hbound hweak
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ContinuousMeanIndexWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem continuous_meanIndex_rectangle_witness
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {a₀ a b b₀ c₀ c d d₀ : ℝ}
    (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hc : c₀ < c) (hcd : c < d) (hd : d < d₀)
    (hAG : MapsTo ((↑) : ℂ → Sphere) (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)) G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (Ψ : ℂ → ℂ) (hΨ : ContinuousOn Ψ (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hpos : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀), 0 ≤ (Ψ z).im)
    (hproj : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀),
      diskRayProjection (Ψ z) = F (π (z : Sphere)))
    (hF : ∀ γ : A, InjOn F (range γ.val ∪
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hinj : InjOn (fun z : ℂ => F (π (z : Sphere)))
      (planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)))
    (hmiss : ∀ z ∈ planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀),
      ∀ᵐ γ : A ∂(η : Measure A), π (z : Sphere) ∉ range γ.val) :
    let W := euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)
    let v : EuclideanPlane → ℝ := fun p =>
      liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) Ψ ⟨p 0, p 1⟩
    ContinuousOn v W ∧
      (∀ p ∈ W, (v p : UnitAddCircle) =
        diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F (π ((⟨p 0, p 1⟩ : ℂ) : Sphere)))) ∧
      ∃ H : DeGiorgi.MemW1pWitness 2 v W,
        ∀ i : Fin 2, ∀ᵐ p ∂volume.restrict W,
          |H.weakGrad p i| ≤ (sliceChartDensity B g ⟨p 0, p 1⟩).toReal := by
  let S := planarSliceBox (Icc a₀ b₀) (Icc c₀ d₀)
  let W := euclideanPlaneCoordinates ⁻¹' (Ioo a b ×ˢ Ioo c d)
  let Z : EuclideanPlane → ℂ := fun p => ⟨p 0, p 1⟩
  have hZ : Continuous Z :=
    Complex.equivRealProdCLM.symm.continuous.comp euclideanPlaneCoordinates.continuous
  have hZS : MapsTo Z W S := by
    intro p hp
    exact ⟨⟨ha.le.trans hp.1.1.le, hp.1.2.le.trans hb.le⟩,
      ⟨hc.le.trans hp.2.1.le, hp.2.2.le.trans hd.le⟩⟩
  have hm (z : ℂ) (hz : z ∈ S) :
      ∀ᵐ γ : K ∂((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K),
        diskRayProjection (Ψ z) ∉ range γ.val := by
    rw [hproj z hz]
    apply ae_mapped_arc_avoids A K η F f hf hmap _ (hmiss z hz)
    intro γ
    apply (hF γ).mono
    exact union_subset_union Subset.rfl (singleton_subset_iff.mpr ⟨z, hz, rfl⟩)
  have hv := continuousOn_liftedMeanGeometricIndex hsch hsep K hK hKS (η.map hf.aemeasurable)
    Ψ hΨ hpos hm
  refine ⟨hv.comp hZ.continuousOn hZS, ?_, ?_⟩
  · intro p hp
    exact (diskMeanCircle_eq_local_mean hsch hsep K hK hKS (η.map hf.aemeasurable)
      (fun z => F (π (z : Sphere))) Ψ (Z p) (hpos _ (hZS hp)) (hproj _ (hZS hp))).symm
  · exact physicalMeanIndex_rectangle_sobolev_witness hsch hsep hcoarea e hU y₀ π hπ he
      A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap
      ha hab hb hc hcd hd hAG B hB Ψ hΨ hpos hproj hF hinj
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleLiftTransitions ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem circle_lift_difference_eventually_constant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {u v : E → ℝ}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (he : ∀ x ∈ U, (u x : UnitAddCircle) = (v x : UnitAddCircle))
    {x : E} (hx : x ∈ U) :
    (fun y => u y - v y) =ᶠ[𝓝 x] (fun _ => u x - v x) := by
  let a := u x - v x - 1 / 2
  have hmem : u x - v x ∈ Ioo a (a + 1) := by dsimp [a]; constructor <;> linarith
  have hnear := ((hu.sub hv).continuousAt (hU.mem_nhds hx)).eventually
    (isOpen_Ioo.mem_nhds hmem)
  filter_upwards [hU.mem_nhds hx, hnear] with y hy hyI
  have hmod : ((u y - v y : ℝ) : UnitAddCircle) = ((u x - v x : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, he y hy, sub_self, AddCircle.coe_sub, he x hx, sub_self]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hyI)
    (Ioo_subset_Ico_self hmem)).mp hmod
 theorem circle_lift_difference_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {u v : E → ℝ}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (he : ∀ x ∈ U, (u x : UnitAddCircle) = (v x : UnitAddCircle))
    {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => u y - v y) x :=
  contDiffAt_const.congr_of_eventuallyEq
    (circle_lift_difference_eventually_constant hU hu hv he hx)
 theorem circle_lift_difference_eq_on_preconnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U) {u v : E → ℝ}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (he : ∀ x ∈ U, (u x : UnitAddCircle) = (v x : UnitAddCircle))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : u x - v x = u y - v y := by
  let : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  have hd : IsLocallyConstant (fun z : U => u z.val - v z.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    exact continuous_subtype_val.continuousAt.eventually
      (circle_lift_difference_eventually_constant hU hu hv he z.property)
  exact hd.apply_eq_of_preconnectedSpace (⟨x, hx⟩ : U) ⟨y, hy⟩
 theorem contDiffAt_circle_quotient_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (a : ℝ) (ha : (u x : UnitAddCircle) ≠ (a : UnitAddCircle)) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => (AddCircle.equivIco (1 : ℝ) a (u y : UnitAddCircle) : ℝ)) x := by
  have hmod : ¬ u x ≡ a [PMOD (1 : ℝ)] := AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha
  have hconst := (eventuallyEq_toIcoDiv_nhds (by norm_num : (0 : ℝ) < 1) a hmod).comp_tendsto
    hu.continuousAt
  have heq : (fun y => (AddCircle.equivIco (1 : ℝ) a (u y : UnitAddCircle) : ℝ))
      =ᶠ[𝓝 x] (fun y => u y - (toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) : ℝ)) := by
    filter_upwards [hconst] with y hy
    change toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u y) =
      toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) at hy
    change toIcoMod (by norm_num : (0 : ℝ) < 1) a (u y) = _
    simp only [toIcoMod, hy, zsmul_eq_mul, mul_one]
  exact (hu.sub contDiffAt_const).congr_of_eventuallyEq heq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CirclePartitionSmoothing ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
 theorem mix_add_scalar (v : ι → EuclideanPlane → ℝ) (c : EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ Ω) :
    ρ.mix (fun i y => v i y + c y) x = ρ.mix v x + c x := by
  classical
  let s := (ρ.point_finite x).toFinset
  have hz (i : ι) (hi : i ∉ s) : ρ.weight i x = 0 := by
    by_contra h
    exact hi ((ρ.point_finite x).mem_toFinset.mpr h)
  have hs (f : ι → ℝ) : (∑ᶠ i, ρ.weight i x * f i) = ∑ i ∈ s, ρ.weight i x * f i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra his
    apply hi
    change ρ.weight i x * f i = 0
    rw [hz i his, zero_mul]
  have hone : (∑ i ∈ s, ρ.weight i x) = 1 := by
    have hh := hs (fun _ => 1)
    simp only [mul_one] at hh
    exact hh.symm.trans (ρ.sum_one ⟨x, hx⟩)
  change (∑ᶠ i, ρ.weight i x * (v i x + c x)) = (∑ᶠ i, ρ.weight i x * v i x) + c x
  rw [hs (fun i => v i x + c x), hs (fun i => v i x)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hone, one_mul]
 public def circleMix (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (x : EuclideanPlane) : UnitAddCircle :=
  f x + (ρ.mix (fun i y => v i y - u i y) x : UnitAddCircle)
 theorem circleMix_smooth
    (W : ι → Set EuclideanPlane) (hW : ∀ i, IsOpen (W i))
    (hsub : ∀ i, tsupport (ρ.weight i) ⊆ W i)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (W i))
    (hlift : ∀ i x, x ∈ W i → (u i x : UnitAddCircle) = f x)
    (hv : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (v i)) :
    SmoothCircleOn (ρ.circleMix f u v) Ω := by
  classical
  intro x hx a ha
  have hj : ∃ j, ρ.weight j x ≠ 0 := by
    by_contra hn
    have hz : ∀ j, ρ.weight j x = 0 := fun j => not_not.mp (fun h => hn ⟨j, h⟩)
    have hh := ρ.sum_one ⟨x, hx⟩
    simp only [hz, finsum_zero] at hh
    norm_num at hh
  obtain ⟨j, hj⟩ := hj
  have hxj : x ∈ W j := hsub j (subset_tsupport (ρ.weight j) hj)
  let r : ι → EuclideanPlane → ℝ := fun i y => v i y + (u j y - u i y)
  have hterm (i : ι) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ρ.weight i y * r i y) x := by
    by_cases hi : x ∈ tsupport (ρ.weight i)
    · have hxi := hsub i hi
      have ht := circle_lift_difference_contDiffAt ((hW j).inter (hW i))
        ((hu j).mono inter_subset_left) ((hu i).mono inter_subset_right)
        (fun y hy => (hlift j y hy.1).trans (hlift i y hy.2).symm) ⟨hxj, hxi⟩
      exact (ρ.smooth i).contDiffAt.mul ((hv i).contDiffAt.add ht)
    · have hz : (fun y => ρ.weight i y * r i y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport (ρ.weight i)).isOpen_compl.mem_nhds hi] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  obtain ⟨s, hs⟩ := ρ.mix_eventually_eq_sum r hx
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (ρ.mix r) x :=
    (ContDiffAt.sum (fun i _ => hterm i)).congr_of_eventuallyEq hs
  have he : ρ.circleMix f u v =ᶠ[𝓝 x] (fun y => (ρ.mix r y : UnitAddCircle)) := by
    filter_upwards [Ω.isOpen.mem_nhds hx, (hW j).mem_nhds hxj] with y hyΩ hyj
    rw [circleMix, ← hlift j y hyj, ← AddCircle.coe_add]
    congr 1
    have hm := ρ.mix_add_scalar (fun i y => v i y - u i y) (u j) hyΩ
    have hre : r = fun i y => (v i y - u i y) + u j y := by
      funext i y
      dsimp [r]
      ring
    rw [hre, hm, add_comm]
  have hne : (ρ.mix r x : UnitAddCircle) ≠ (a : UnitAddCircle) := he.eq_of_nhds ▸ ha
  have hchart := contDiffAt_circle_quotient_chart hr a hne
  exact hchart.congr_of_eventuallyEq (he.mono fun y hy => congrArg
    (fun z => (AddCircle.equivIco (1 : ℝ) a z : ℝ)) hy)
 theorem mix_sub_continuousOn
    (W : ι → Set EuclideanPlane) (hW : ∀ i, IsOpen (W i))
    (hsub : ∀ i, tsupport (ρ.weight i) ⊆ W i)
    (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (W i)) (hv : ∀ i, Continuous (v i)) :
    ContinuousOn (ρ.mix (fun i y => v i y - u i y)) Ω := by
  intro x hx
  have hterm (i : ι) : ContinuousAt (fun y => ρ.weight i y * (v i y - u i y)) x := by
    by_cases hi : x ∈ tsupport (ρ.weight i)
    · exact (ρ.smooth i).continuous.continuousAt.mul
        ((hv i).continuousAt.sub ((hu i).continuousAt ((hW i).mem_nhds (hsub i hi))))
    · have hz : (fun y => ρ.weight i y * (v i y - u i y)) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport (ρ.weight i)).isOpen_compl.mem_nhds hi] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact continuousAt_const.congr_of_eventuallyEq hz
  obtain ⟨s, hs⟩ := ρ.mix_eventually_eq_sum (fun i y => v i y - u i y) hx
  have hsum : ContinuousAt (fun y => ∑ i ∈ s, ρ.weight i y * (v i y - u i y)) x := by
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : EuclideanPlane => (0 : ℝ)) x)
    | @insert i s hi ih =>
        have hh : ContinuousAt (fun y => ρ.weight i y * (v i y - u i y) +
            ∑ k ∈ s, ρ.weight k y * (v k y - u k y)) x := (hterm i).add ih
        simpa only [Finset.sum_insert hi] using hh
  exact (hsum.congr_of_eventuallyEq hs).continuousWithinAt
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CirclePartitionBands ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
 public def adjustedCircleMix (u v : ι → EuclideanPlane → ℝ) (w : EuclideanPlane → ℝ)
    (x : EuclideanPlane) : ℝ := ρ.mix (fun i y => v i y + (w y - u i y)) x
 theorem circleMix_eq_adjusted
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (w : EuclideanPlane → ℝ) {x : EuclideanPlane} (hx : x ∈ Ω)
    (hw : (w x : UnitAddCircle) = f x) :
    ρ.circleMix f u v x = (ρ.adjustedCircleMix u v w x : UnitAddCircle) := by
  rw [circleMix, ← hw, ← AddCircle.coe_add]
  congr 1
  have hm := ρ.mix_add_scalar (fun i y => v i y - u i y) w hx
  have he : (fun i y => v i y + (w y - u i y)) = fun i y => (v i y - u i y) + w y := by
    funext i y
    ring
  rw [adjustedCircleMix, he, hm, add_comm]
 theorem adjustedCircleMix_mem_interval
    (W : ι → Set EuclideanPlane) (hW : ∀ i, IsOpen (W i))
    (hconn : ∀ i, IsPreconnected (W i))
    (hsub : ∀ i, tsupport (ρ.weight i) ⊆ W i)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (W i))
    (hlift : ∀ i y, y ∈ W i → (u i y : UnitAddCircle) = f y)
    (hav : ∀ i, ∀ a b : ℝ, (∀ y ∈ W i, u i y ∈ Icc a b) →
      ∀ y ∈ tsupport (ρ.weight i), v i y ∈ Icc a b)
    {V : Set EuclideanPlane} (w : EuclideanPlane → ℝ) (hw : ContinuousOn w V)
    (hwlift : ∀ y ∈ V, (w y : UnitAddCircle) = f y)
    {x : EuclideanPlane} (hx : x ∈ Ω) {a b : ℝ}
    (hpatch : ∀ i, ρ.weight i x ≠ 0 → W i ⊆ V)
    (hbound : ∀ i, ρ.weight i x ≠ 0 → ∀ y ∈ W i, w y ∈ Icc a b) :
    ρ.adjustedCircleMix u v w x ∈ Icc a b := by
  apply ρ.mix_mem_Icc _ hx
  intro i hi
  have hxi := hsub i (subset_tsupport (ρ.weight i) hi)
  let c := w x - u i x
  have hc (y : EuclideanPlane) (hy : y ∈ W i) : w y - u i y = c :=
    circle_lift_difference_eq_on_preconnected (hW i) (hconn i)
      (hw.mono (hpatch i hi)) (hu i)
      (fun z hz => (hwlift z (hpatch i hi hz)).trans (hlift i z hz).symm) hy hxi
  have huB : ∀ y ∈ W i, u i y ∈ Icc (a - c) (b - c) := by
    intro y hy
    have hb := hbound i hi y hy
    have he := hc y hy
    constructor <;> linarith [hb.1, hb.2]
  have hvB := hav i (a - c) (b - c) huB x (subset_tsupport (ρ.weight i) hi)
  change v i x + (w x - u i x) ∈ Icc a b
  change v i x + c ∈ Icc a b
  constructor <;> linarith [hvB.1, hvB.2]
 theorem adjustedCircleMix_eventual_interval
    (W : ι → Set EuclideanPlane) (hW : ∀ i, IsOpen (W i))
    (hconn : ∀ i, IsPreconnected (W i))
    (hsub : ∀ i, tsupport (ρ.weight i) ⊆ W i)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (W i))
    (hlift : ∀ i y, y ∈ W i → (u i y : UnitAddCircle) = f y)
    (hav : ∀ i, ∀ a b : ℝ, (∀ y ∈ W i, u i y ∈ Icc a b) →
      ∀ y ∈ tsupport (ρ.weight i), v i y ∈ Icc a b)
    {V : Set EuclideanPlane} (w : EuclideanPlane → ℝ) (hw : ContinuousOn w V)
    (hwlift : ∀ y ∈ V, (w y : UnitAddCircle) = f y)
    {s : EuclideanPlane} (hV : V ∈ 𝓝 s)
    (hpatch : LocalPatchSupport (Ω : Set EuclideanPlane) ρ.weight W s)
    {a b : ℝ} (hbound : ∀ᶠ y in 𝓝[(Ω : Set EuclideanPlane)] s, w y ∈ Icc a b) :
    ∀ᶠ x in 𝓝[(Ω : Set EuclideanPlane)] s, ρ.adjustedCircleMix u v w x ∈ Icc a b := by
  obtain ⟨T, hT, hTB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hbound
  filter_upwards [self_mem_nhdsWithin, hpatch (T ∩ V) (inter_mem hT hV)] with x hx hp
  apply ρ.adjustedCircleMix_mem_interval W hW hconn hsub f u v hu hlift hav w hw hwlift hx
  · intro i hi y hy
    exact (hp i hi hy).2.2
  · intro i hi y hy
    have hh := hp i hi hy
    exact hTB ⟨hh.2.1, hh.1⟩
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalLiftBands ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem local_band_inclusion_of_interval_preservation
    {X : Type*} (l : Filter X) [NeBot l] (u v : X → ℝ)
    (hul : IsBoundedUnder (· ≥ ·) l u) (huu : IsBoundedUnder (· ≤ ·) l u)
    (htransfer : ∀ a b : ℝ, (∀ᶠ y in l, u y ∈ Icc a b) →
      ∀ᶠ x in l, v x ∈ Icc a b) :
    liminf u l ≤ liminf v l ∧ limsup v l ≤ limsup u l := by
  obtain ⟨a, ha⟩ := hul.eventually_ge
  obtain ⟨b, hb⟩ := huu.eventually_le
  have huab : ∀ᶠ y in l, u y ∈ Icc a b := by
    filter_upwards [ha, hb] with y hya hyb
    exact ⟨hya, hyb⟩
  have hv := htransfer a b huab
  have hvl := isBoundedUnder_of_eventually_ge (hv.mono fun _ h => h.1)
  have hvu := isBoundedUnder_of_eventually_le (hv.mono fun _ h => h.2)
  constructor
  · apply (le_liminf_iff' hvu.isCoboundedUnder_ge hvl).2
    intro r hr
    have he : ∀ᶠ y in l, u y ∈ Icc r b := by
      filter_upwards [eventually_lt_of_lt_liminf hr hul, hb] with y hyr hyb
      exact ⟨hyr.le, hyb⟩
    exact (htransfer r b he).mono fun _ h => h.1
  · apply (limsup_le_iff' hvl.isCoboundedUnder_le hvu).2
    intro s hs
    have he : ∀ᶠ y in l, u y ∈ Icc a s := by
      filter_upwards [ha, eventually_lt_of_limsup_lt hs huu] with y hya hys
      exact ⟨hya, hys.le⟩
    exact (htransfer a s he).mono fun _ h => h.2
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
 theorem adjustedCircleMix_band_inclusion
    (W : ι → Set EuclideanPlane) (hW : ∀ i, IsOpen (W i))
    (hconn : ∀ i, IsPreconnected (W i))
    (hsub : ∀ i, tsupport (ρ.weight i) ⊆ W i)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (W i))
    (hlift : ∀ i y, y ∈ W i → (u i y : UnitAddCircle) = f y)
    (hav : ∀ i, ∀ a b : ℝ, (∀ y ∈ W i, u i y ∈ Icc a b) →
      ∀ y ∈ tsupport (ρ.weight i), v i y ∈ Icc a b)
    {V : Set EuclideanPlane} (w : EuclideanPlane → ℝ) (hw : ContinuousOn w V)
    (hwlift : ∀ y ∈ V, (w y : UnitAddCircle) = f y)
    {s : EuclideanPlane} (hV : V ∈ 𝓝 s) (hs : s ∈ closure (Ω : Set EuclideanPlane))
    (hpatch : LocalPatchSupport (Ω : Set EuclideanPlane) ρ.weight W s)
    (hul : IsBoundedUnder (· ≥ ·) (𝓝[(Ω : Set EuclideanPlane)] s) w)
    (huu : IsBoundedUnder (· ≤ ·) (𝓝[(Ω : Set EuclideanPlane)] s) w) :
    liminf w (𝓝[(Ω : Set EuclideanPlane)] s) ≤
        liminf (ρ.adjustedCircleMix u v w) (𝓝[(Ω : Set EuclideanPlane)] s) ∧
      limsup (ρ.adjustedCircleMix u v w) (𝓝[(Ω : Set EuclideanPlane)] s) ≤
        limsup w (𝓝[(Ω : Set EuclideanPlane)] s) := by
  let : NeBot (𝓝[(Ω : Set EuclideanPlane)] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
  apply local_band_inclusion_of_interval_preservation _ w _ hul huu
  intro a b hab
  exact ρ.adjustedCircleMix_eventual_interval W hW hconn hsub f u v hu hlift hav
    w hw hwlift hV hpatch hab
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionLocalDerivatives ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
 theorem mix_fderiv_of_products (v : ι → EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ Ω)
    (hv : ∀ i, DifferentiableAt ℝ (fun y => ρ.weight i y * v i y) x) :
    fderiv ℝ (ρ.mix v) x = ∑ᶠ i, fderiv ℝ (fun y => ρ.weight i y * v i y) x := by
  classical
  obtain ⟨s, hs⟩ := ρ.eventually_finite_weights hx
  have he : ρ.mix v =ᶠ[𝓝 x] fun y => ∑ i ∈ s, ρ.weight i y * v i y := by
    filter_upwards [hs] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra his
    apply hi
    change ρ.weight i y * v i y = 0
    rw [hy i his, zero_mul]
  rw [he.fderiv_eq, fderiv_fun_sum (fun i _ => hv i)]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra his
  apply hi
  change fderiv ℝ (fun y => ρ.weight i y * v i y) x = 0
  have hz : (fun y => ρ.weight i y * v i y) =ᶠ[𝓝 x] (fun _ => 0) :=
    hs.mono fun y hy => by
      change ρ.weight i y * v i y = 0
      rw [hy i his, zero_mul]
  rw [hz.fderiv_eq]
  exact fderiv_const_apply 0
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CirclePartitionGradient ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
 theorem adjustedCircleMix_contDiffAt
    (W : ι → Set EuclideanPlane) (hW : ∀ k, IsOpen (W k))
    (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k y, y ∈ W k → (u k y : UnitAddCircle) = f y)
    (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    (j : ι) {x : EuclideanPlane} (hx : x ∈ Ω) (hxj : x ∈ W j) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ρ.adjustedCircleMix u v (u j)) x := by
  classical
  let r : ι → EuclideanPlane → ℝ := fun k y => v k y + (u j y - u k y)
  have hterm (k : ι) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ρ.weight k y * r k y) x := by
    by_cases hk : x ∈ tsupport (ρ.weight k)
    · have ht := circle_lift_difference_contDiffAt ((hW j).inter (hW k))
        ((hu j).mono inter_subset_left) ((hu k).mono inter_subset_right)
        (fun y hy => (hlift j y hy.1).trans (hlift k y hy.2).symm) ⟨hxj, hsub k hk⟩
      exact (ρ.smooth k).contDiffAt.mul ((hv k).contDiffAt.add ht)
    · have hz : (fun y => ρ.weight k y * r k y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport (ρ.weight k)).isOpen_compl.mem_nhds hk] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  obtain ⟨s, hs⟩ := ρ.mix_eventually_eq_sum r hx
  exact (ContDiffAt.sum (fun k _ => hterm k)).congr_of_eventuallyEq hs
 theorem adjustedCircleMix_derivative
    (W : ι → Set EuclideanPlane) (hW : ∀ k, IsOpen (W k))
    (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k y, y ∈ W k → (u k y : UnitAddCircle) = f y)
    (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    (j : ι) {x : EuclideanPlane} (hx : x ∈ Ω) (hxj : x ∈ W j) (i : Fin 2) :
    (fderiv ℝ (ρ.adjustedCircleMix u v (u j)) x) (EuclideanSpace.single i 1) =
      ∑ᶠ k, (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
        (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x)) := by
  classical
  let r : ι → EuclideanPlane → ℝ := fun k y => v k y + (u j y - u k y)
  have hp (k : ι) :
      DifferentiableAt ℝ (fun y => ρ.weight k y * r k y) x ∧
      (fderiv ℝ (fun y => ρ.weight k y * r k y) x) (EuclideanSpace.single i 1) =
        ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
          (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * r k x := by
    by_cases hk : x ∈ tsupport (ρ.weight k)
    · have hxk := hsub k hk
      have ht := circle_lift_difference_eventually_constant ((hW j).inter (hW k))
        ((hu j).mono inter_subset_left) ((hu k).mono inter_subset_right)
        (fun y hy => (hlift j y hy.1).trans (hlift k y hy.2).symm) ⟨hxj, hxk⟩
      have hdiff : DifferentiableAt ℝ (fun y => u j y - u k y) x :=
        ((show ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : EuclideanPlane => u j x - u k x) x from
          contDiffAt_const).congr_of_eventuallyEq ht).differentiableAt (by simp)
      have hd : fderiv ℝ (fun y => u j y - u k y) x = 0 := by
        rw [ht.fderiv_eq]
        exact fderiv_const_apply _
      have hrv : DifferentiableAt ℝ (r k) x := ((hv k).differentiable (by simp) x).add hdiff
      refine ⟨((ρ.smooth k).differentiable (by simp) x).mul hrv, ?_⟩
      rw [fderiv_fun_mul ((ρ.smooth k).differentiable (by simp) x) hrv]
      change ((ρ.weight k x) • fderiv ℝ (fun y => v k y + (u j y - u k y)) x +
        r k x • fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) = _
      rw [fderiv_fun_add ((hv k).differentiable (by simp) x) hdiff, hd, add_zero]
      simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (r k x)]
    · have hz : (fun y => ρ.weight k y * r k y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport (ρ.weight k)).isOpen_compl.mem_nhds hk] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      refine ⟨((show ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : EuclideanPlane => (0 : ℝ)) x from
        contDiffAt_const).congr_of_eventuallyEq hz).differentiableAt (by simp), ?_⟩
      rw [hz.fderiv_eq, fderiv_const_apply, image_eq_zero_of_notMem_tsupport hk,
        fderiv_of_notMem_tsupport ℝ hk]
      simp
  obtain ⟨s, hs, _, _, hd⟩ := ρ.finite_weights_and_derivatives hx
  have hleft : (∑ᶠ k, fderiv ℝ (fun y => ρ.weight k y * r k y) x) =
      ∑ k ∈ s, fderiv ℝ (fun y => ρ.weight k y * r k y) x := by
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hks
    apply hk
    change fderiv ℝ (fun y => ρ.weight k y * r k y) x = 0
    have hw : ρ.weight k x = 0 := (hs k hks).1
    have hdw : fderiv ℝ (ρ.weight k) x = 0 := (hs k hks).2
    by_cases ht : x ∈ tsupport (ρ.weight k)
    · have hxk := hsub k ht
      have hdiff := circle_lift_difference_contDiffAt ((hW j).inter (hW k))
        ((hu j).mono inter_subset_left) ((hu k).mono inter_subset_right)
        (fun y hy => (hlift j y hy.1).trans (hlift k y hy.2).symm) ⟨hxj, hxk⟩
      have hr := (hv k).contDiffAt.add hdiff
      rw [fderiv_fun_mul ((ρ.smooth k).differentiable (by simp) x)
        (hr.differentiableAt (by simp)), hw, hdw]
      simp
    · have hzero : (fun y => ρ.weight k y * r k y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport (ρ.weight k)).isOpen_compl.mem_nhds ht] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      rw [hzero.fderiv_eq]
      exact fderiv_const_apply 0
  have hright : (∑ᶠ k, (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
      (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x))) =
      ∑ k ∈ s, (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
        (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x)) := by
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hks
    apply hk
    simp only [(hs k hks).1, (hs k hks).2, zero_apply, zero_mul, zero_add]
  have hd' : (∑ k ∈ s, (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1)) = 0 := by
    simpa only [sum_apply, zero_apply] using
      congrArg (fun A : EuclideanPlane →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hd
  change (fderiv ℝ (ρ.mix r) x) _ = _
  rw [ρ.mix_fderiv_of_products r hx (fun k => (hp k).1), hleft, hright]
  simp only [sum_apply]
  have heq (k : ι) :
      (fderiv ℝ (fun y => ρ.weight k y * r k y) x) (EuclideanSpace.single i 1) =
        (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
          (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x)) +
        (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * u j x := by
    rw [(hp k).2]
    dsimp [r]
    ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd', zero_mul, add_zero]
 theorem circleMix_derivative
    (W : ι → Set EuclideanPlane) (hW : ∀ k, IsOpen (W k))
    (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k y, y ∈ W k → (u k y : UnitAddCircle) = f y)
    (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    {x : EuclideanPlane} (hx : x ∈ Ω) (i : Fin 2) :
    FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x (EuclideanSpace.single i 1) =
      ∑ᶠ k, (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
        (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x)) := by
  classical
  have hj : ∃ j, ρ.weight j x ≠ 0 := by
    by_contra hn
    have hz : ∀ j, ρ.weight j x = 0 := fun j => not_not.mp (fun h => hn ⟨j, h⟩)
    have hh := ρ.sum_one ⟨x, hx⟩
    simp only [hz, finsum_zero] at hh
    norm_num at hh
  obtain ⟨j, hj⟩ := hj
  have hxj := hsub j (subset_tsupport (ρ.weight j) hj)
  have hsm := ρ.circleMix_smooth W hW hsub f u v hu hlift hv
  have hr := ρ.adjustedCircleMix_contDiffAt W hW hsub f u v hu hlift hv j hx hxj
  have he : (fun y => (ρ.adjustedCircleMix u v (u j) y : UnitAddCircle))
      =ᶠ[𝓝 x] ρ.circleMix f u v := by
    filter_upwards [Ω.isOpen.mem_nhds hx, (hW j).mem_nhds hxj] with y hy hyj
    exact (ρ.circleMix_eq_adjusted f u v (u j) hy (hlift j y hyj)).symm
  rw [FiniteTransfer.circleFDeriv_eq_lift
    (hsm.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx)) hr.continuousAt he]
  exact ρ.adjustedCircleMix_derivative W hW hsub f u v hu hlift hv j hx hxj i
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.UniformLocalMollification ===
section
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem planarMollification_uniform_on_compact
    {u : EuclideanPlane → ℝ} (hu : AEStronglyMeasurable u volume)
    {K V : Set EuclideanPlane} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hc : ContinuousOn u V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |planarMollification u n x - u x| < ε := by
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
  have huc := (hK.cthickening (r := r)).uniformContinuousOn_of_continuous (hc.mono hrV)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hrad : ∀ᶠ n in atTop, (DeGiorgi.shrinkingBump (d := 2) n).rOut < min r δ :=
    (tendsto_order.mp tendsto_planarMollifier_radius).2 _ (lt_min hr hδ)
  filter_upwards [hrad] with n hn x hx
  have hb : ∀ y ∈ ball x (DeGiorgi.shrinkingBump (d := 2) n).rOut,
      dist (u y) (u x) ≤ ε / 2 := by
    intro y hy
    have hyx : dist y x < min r δ := (mem_ball.mp hy).trans hn
    exact (hd y (mem_cthickening_of_dist_le y x r K hx (lt_of_lt_of_le hyx (min_le_left _ _)).le)
      x (self_subset_cthickening K hx) (lt_of_lt_of_le hyx (min_le_right _ _))).le
  have he := (DeGiorgi.shrinkingBump (d := 2) n).dist_normed_convolution_le hu hb
  exact (show |planarMollification u n x - u x| ≤ ε / 2 by
    simpa only [planarMollification, Real.dist_eq] using he).trans_lt (half_lt_self hε)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalLiftSmoothing ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_local_lift_sobolev_smoothing
    {Ω K : Set EuclideanPlane} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω) :
    ∃ (V : Set EuclideanPlane) (φ : ℕ → EuclideanPlane → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      (∀n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      (∀ᶠ n in atTop, tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict V))
        atTop (𝓝 0) ∧
      (∀i : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
        (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume.restrict V)) atTop (𝓝 0)) ∧
      (∀W : Set EuclideanPlane, IsOpen W → K ⊆ W → ∀c : ℝ,
        (∀x ∈ W, u x = c) → ∀ᶠ n in atTop, ∀x ∈ K, φ n x = c) ∧
      (∀ᶠ n in atTop, ∀a b : ℝ, (∀x ∈ Ω, u x ∈ Icc a b) →
        ∀x ∈ K, φ n x ∈ Icc a b) ∧
      (ContinuousOn u Ω → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ K, |φ n x - u x| < ε) := by
  obtain ⟨η, V, hη, hsη, _, hsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro x hx
    apply hsub
    apply subset_tsupport η
    change η x ≠ 0
    rw [hone x hx]
    exact one_ne_zero
  let w : EuclideanPlane → ℝ := fun x => η x * u x
  obtain ⟨hw⟩ := exists_global_compact_cutoff_witness hΩ hu.memW1p hη hsη hsub
  have hwLp : MemLp w 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  have hw_eq : EqOn w u V := fun x hx => by dsimp [w]; rw [hone x hx, one_mul]
  refine ⟨V, planarMollification w, hV, hKV, hVΩ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨planarMollification_smooth (hwLp.locallyIntegrable (by norm_num)) n,
      planarMollification_hasCompactSupport hsη.mul_right n⟩
  · exact planarMollification_support_eventually hsη.mul_right hΩ
      (tsupport_mul_subset_left.trans hsub)
  · have hl := tendsto_eLpNorm_restrict_zero (V := V) (planarMollification_tendsto_L2 hwLp)
    convert hl using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [hw_eq hx]
  · intro i
    have hgi := weakGrad_eq_on_cutoff_plateau hV hVΩ hu hw hone i
    have hl := tendsto_eLpNorm_restrict_zero (V := V)
      (planarMollification_tendsto_gradient_L2 hw i)
    convert hl using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hgi] with x hx
    rw [hx]
  · intro W hW hKW c hc
    apply planarMollification_eq_on_compact_eventually hK (hV.inter hW)
      (subset_inter hKV hKW)
    intro x hx
    rw [hw_eq hx.1, hc x hx.2]
  · filter_upwards [planarMollifier_samples_eventually hK hV hKV] with n hn a b hab x hx
    apply normed_convolution_mem_Icc volume (DeGiorgi.shrinkingBump n) hwLp.aestronglyMeasurable
    intro y hy
    have hyV := hn x hx hy
    rw [hw_eq hyV]
    exact hab y (hVΩ hyV)
  · intro hc ε hε
    have hwc : ContinuousOn w V := (hη.continuous.continuousOn).mul (hc.mono hVΩ)
    filter_upwards [planarMollification_uniform_on_compact hwLp.aestronglyMeasurable
      hK hV hKV hwc hε] with n hn x hx
    simpa only [hw_eq (hKV hx)] using hn x hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionLiftApproximation ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_partition_lift_approximants
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, IsOpen (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (u : ι → EuclideanPlane → ℝ) (hu : ∀j, DeGiorgi.MemW1pWitness 2 (u j) (W j))
    (ε : ι → ℝ≥0∞) (hε : ∀j, 0 < ε j) :
    ∃v : ι → EuclideanPlane → ℝ, ∀j,
      (ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j)) ∧
      (∀a b : ℝ, (∀x ∈ W j, u j x ∈ Icc a b) →
        ∀x ∈ tsupport (ρ.weight j), v j x ∈ Icc a b) ∧
      (∀i : Fin 2, eLpNorm (fun x =>
        ρ.weight j x * ((fderiv ℝ (v j) x) (EuclideanSpace.single i 1) -
          (hu j).weakGrad x i) +
        (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v j x - u j x))
        2 volume < ε j) := by
  classical
  suffices H : ∀j, ∃v : EuclideanPlane → ℝ,
      (ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v) ∧
      (∀a b : ℝ, (∀x ∈ W j, u j x ∈ Icc a b) →
        ∀x ∈ tsupport (ρ.weight j), v x ∈ Icc a b) ∧
      (∀i : Fin 2, eLpNorm (fun x =>
        ρ.weight j x * ((fderiv ℝ v x) (EuclideanSpace.single i 1) -
          (hu j).weakGrad x i) +
        (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v x - u j x))
        2 volume < ε j) by
    choose v hv using H
    exact ⟨v, hv⟩
  intro j
  obtain ⟨V, φ, hV, hKV, hVW, hsmooth, _, hvalue, hgrad, _, hinterval, _⟩ :=
    exists_local_lift_sobolev_smoothing (hW j) (ρ.compact j).isCompact
      (hsub j) (hu j)
  let hw := (hu j).restrict hV hVW
  have hgrad' (i : Fin 2) : Tendsto (fun n => eLpNorm (fun x =>
      (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
      2 (volume.restrict V)) atTop (𝓝 0) := by
    simpa only [hw, DeGiorgi.MemW1pWitness.restrict] using hgrad i
  have herr (i : Fin 2) := tendsto_partition_derivative_error hV hw
    (fun n => (hsmooth n).1) hvalue hgrad' (ρ.smooth j) (ρ.compact j) hKV i
  have he : ∀ᶠ n in atTop, ∀i : Fin 2, eLpNorm (fun x =>
      ρ.weight j x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
        (hu j).weakGrad x i) +
      (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (φ n x - u j x))
      2 volume < ε j := by
    apply eventually_all.mpr
    intro i
    simpa only [hw, DeGiorgi.MemW1pWitness.restrict] using
      (tendsto_order.1 (herr i)).2 (ε j) (hε j)
  obtain ⟨n, hn, hb⟩ := (he.and hinterval).exists
  exact ⟨φ n, hsmooth n, hb, hn⟩
theorem exists_partition_lift_approximants_with_accuracy
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, IsOpen (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (u : ι → EuclideanPlane → ℝ) (hu : ∀j, DeGiorgi.MemW1pWitness 2 (u j) (W j))
    (hc : ∀ j, ContinuousOn (u j) (W j))
    (δ : ι → ℝ) (hδ : ∀ j, 0 < δ j)
    (ε : ι → ℝ≥0∞) (hε : ∀j, 0 < ε j) :
    ∃v : ι → EuclideanPlane → ℝ, ∀j,
      (ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j)) ∧
      (∀a b : ℝ, (∀x ∈ W j, u j x ∈ Icc a b) →
        ∀x ∈ tsupport (ρ.weight j), v j x ∈ Icc a b) ∧
      (∀ x ∈ tsupport (ρ.weight j), |v j x - u j x| < δ j) ∧
      (∀i : Fin 2, eLpNorm (fun x =>
        ρ.weight j x * ((fderiv ℝ (v j) x) (EuclideanSpace.single i 1) -
          (hu j).weakGrad x i) +
        (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v j x - u j x))
        2 volume < ε j) := by
  classical
  suffices H : ∀j, ∃v : EuclideanPlane → ℝ,
      (ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v) ∧
      (∀a b : ℝ, (∀x ∈ W j, u j x ∈ Icc a b) →
        ∀x ∈ tsupport (ρ.weight j), v x ∈ Icc a b) ∧
      (∀ x ∈ tsupport (ρ.weight j), |v x - u j x| < δ j) ∧
      (∀i : Fin 2, eLpNorm (fun x =>
        ρ.weight j x * ((fderiv ℝ v x) (EuclideanSpace.single i 1) -
          (hu j).weakGrad x i) +
        (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v x - u j x))
        2 volume < ε j) by
    choose v hv using H
    exact ⟨v, hv⟩
  intro j
  obtain ⟨V, φ, hV, hKV, hVW, hsmooth, _, hvalue, hgrad, _, hinterval, huniform⟩ :=
    exists_local_lift_sobolev_smoothing (hW j) (ρ.compact j).isCompact
      (hsub j) (hu j)
  let hw := (hu j).restrict hV hVW
  have hgrad' (i : Fin 2) : Tendsto (fun n => eLpNorm (fun x =>
      (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
      2 (volume.restrict V)) atTop (𝓝 0) := by
    simpa only [hw, DeGiorgi.MemW1pWitness.restrict] using hgrad i
  have herr (i : Fin 2) := tendsto_partition_derivative_error hV hw
    (fun n => (hsmooth n).1) hvalue hgrad' (ρ.smooth j) (ρ.compact j) hKV i
  have he : ∀ᶠ n in atTop, ∀i : Fin 2, eLpNorm (fun x =>
      ρ.weight j x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
        (hu j).weakGrad x i) +
      (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (φ n x - u j x))
      2 volume < ε j := by
    apply eventually_all.mpr
    intro i
    simpa only [hw, DeGiorgi.MemW1pWitness.restrict] using
      (tendsto_order.1 (herr i)).2 (ε j) (hε j)
  obtain ⟨n, hn, hb, hv⟩ := (he.and (hinterval.and (huniform (hc j) (δ j) (hδ j)))).exists
  exact ⟨φ n, hsmooth n, hb, hv, hn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionLiftErrorSum ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
public def partitionLiftDerivativeError
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (u : ι → EuclideanPlane → ℝ)
    (G : ι → EuclideanPlane → EuclideanPlane) (v : ι → EuclideanPlane → ℝ)
    (i : Fin 2) (j : ι) (x : EuclideanPlane) : ℝ :=
  ρ.weight j x * ((fderiv ℝ (v j) x) (EuclideanSpace.single i 1) - G j x i) +
    (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v j x - u j x)
theorem partitionLiftDerivativeError_pointFinite
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (u : ι → EuclideanPlane → ℝ)
    (G : ι → EuclideanPlane → EuclideanPlane) (v : ι → EuclideanPlane → ℝ)
    (i : Fin 2) (x : EuclideanPlane) :
    HasFiniteSupport (fun j => partitionLiftDerivativeError ρ u G v i j x) := by
  classical
  by_cases hx : x ∈ Ω
  · obtain ⟨s, hs⟩ := ρ.eventually_finite_weights hx
    apply s.finite_toSet.subset
    intro j hj
    by_contra hjs
    apply hj
    change partitionLiftDerivativeError ρ u G v i j x = 0
    have hz : ρ.weight j =ᶠ[𝓝 x] (fun _ => 0) := hs.mono fun _ hy => hy j hjs
    have hd : fderiv ℝ (ρ.weight j) x = 0 := by
      rw [hz.fderiv_eq]
      exact fderiv_const_apply 0
    simp only [partitionLiftDerivativeError, hz.eq_of_nhds, hd,
      zero_apply, zero_mul, zero_add]
  · apply finite_empty.subset
    intro j hj
    apply False.elim
    apply hj
    change partitionLiftDerivativeError ρ u G v i j x = 0
    have hnot : x ∉ tsupport (ρ.weight j) := fun h => hx (ρ.inside j h)
    simp only [partitionLiftDerivativeError, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_of_notMem_tsupport ℝ hnot, zero_apply, zero_mul, zero_add]
theorem exists_partition_lift_approximation_with_summed_error
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, IsOpen (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (u : ι → EuclideanPlane → ℝ) (hu : ∀j, DeGiorgi.MemW1pWitness 2 (u j) (W j))
    (ε : ι → ℝ≥0∞) (hε : ∀j, 0 < ε j) :
    ∃v : ι → EuclideanPlane → ℝ,
      (∀j, (ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j)) ∧
        ∀a b : ℝ, (∀x ∈ W j, u j x ∈ Icc a b) →
          ∀x ∈ tsupport (ρ.weight j), v j x ∈ Icc a b) ∧
      ∀i : Fin 2, eLpNorm (fun x => ∑ᶠ j,
        partitionLiftDerivativeError ρ u (fun j => (hu j).weakGrad) v i j x)
        2 volume ≤ ∑' j, ε j := by
  obtain ⟨v, hv⟩ := exists_partition_lift_approximants ρ W hW hsub u hu ε hε
  refine ⟨v, fun j => ⟨(hv j).1, (hv j).2.1⟩, ?_⟩
  intro i
  apply (eLpNorm_finsum_le_tsum_of_pointFinite volume _ ?_
    (partitionLiftDerivativeError_pointFinite ρ u _ v i)).trans
  · exact ENNReal.tsum_le_tsum (fun j => ((hv j).2.2 i).le)
  · intro j
    exact aestronglyMeasurable_partition_derivative_error (hW j) (hu j)
      (hv j).1.1 (ρ.smooth j) (hsub j) i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CirclePartitionError ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
theorem circleMix_gradient_error_identity
    (W : ι → Set EuclideanPlane) (hW : ∀ k, IsOpen (W k))
    (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u v : ι → EuclideanPlane → ℝ)
    (hu : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k y, y ∈ W k → (u k y : UnitAddCircle) = f y)
    (hv : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k))
    (G : ι → EuclideanPlane → EuclideanPlane)
    {x : EuclideanPlane} (hx : x ∈ Ω) (i : Fin 2) :
    FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x (EuclideanSpace.single i 1) -
      (∑ᶠ k, ρ.weight k x * G k x i) =
      ∑ᶠ k, partitionLiftDerivativeError ρ u G v i k x := by
  classical
  obtain ⟨s, hs, _, _, _⟩ := ρ.finite_weights_and_derivatives hx
  have hleft : (∑ᶠ k, (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
      (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x))) =
      ∑ k ∈ s, (ρ.weight k x * (fderiv ℝ (v k) x) (EuclideanSpace.single i 1) +
        (fderiv ℝ (ρ.weight k) x) (EuclideanSpace.single i 1) * (v k x - u k x)) := by
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hks
    apply hk
    simp only [(hs k hks).1, (hs k hks).2, zero_apply, zero_mul, zero_add]
  have hG : (∑ᶠ k, ρ.weight k x * G k x i) = ∑ k ∈ s, ρ.weight k x * G k x i := by
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hks
    apply hk
    change ρ.weight k x * G k x i = 0
    rw [(hs k hks).1, zero_mul]
  have herr : (∑ᶠ k, partitionLiftDerivativeError ρ u G v i k x) =
      ∑ k ∈ s, partitionLiftDerivativeError ρ u G v i k x := by
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hks
    apply hk
    change partitionLiftDerivativeError ρ u G v i k x = 0
    simp only [partitionLiftDerivativeError, (hs k hks).1, (hs k hks).2,
      zero_apply, zero_mul, zero_add]
  rw [ρ.circleMix_derivative W hW hsub f u v hu hlift hv hx i, hleft, hG, herr,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [partitionLiftDerivativeError]
  ring
end OpenPlanePartition
 theorem exists_positive_circle_smoothing
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀ k, IsOpen (W k)) (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u : ι → EuclideanPlane → ℝ)
    (hc : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k x, x ∈ W k → (u k x : UnitAddCircle) = f x)
    (hu : ∀ k, DeGiorgi.MemW1pWitness 2 (u k) (W k))
    (ε : ι → ℝ≥0∞) (hε : ∀ k, 0 < ε k) :
    ∃ v : ι → EuclideanPlane → ℝ,
      (∀ k, (ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k)) ∧
        ∀ a b : ℝ, (∀ x ∈ W k, u k x ∈ Icc a b) →
          ∀ x ∈ tsupport (ρ.weight k), v k x ∈ Icc a b) ∧
      FiniteTransfer.SmoothCircleOn (ρ.circleMix f u v) Ω ∧
      ∀ i : Fin 2, eLpNorm (fun x =>
        FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x (EuclideanSpace.single i 1) -
          ∑ᶠ k, ρ.weight k x * (hu k).weakGrad x i) 2 (volume.restrict Ω) ≤ ∑' k, ε k := by
  obtain ⟨v, hv, he⟩ := exists_partition_lift_approximation_with_summed_error ρ W hW hsub u hu ε hε
  have hs (k : ι) := (hv k).1.1
  refine ⟨v, hv, ρ.circleMix_smooth W hW hsub f u v hc hlift hs, ?_⟩
  intro i
  calc
    _ = eLpNorm (fun x => ∑ᶠ k,
        partitionLiftDerivativeError ρ u (fun k => (hu k).weakGrad) v i k x)
        2 (volume.restrict Ω) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact ρ.circleMix_gradient_error_identity W hW hsub f u v hc hlift hs _ hx i
    _ ≤ eLpNorm (fun x => ∑ᶠ k,
        partitionLiftDerivativeError ρ u (fun k => (hu k).weakGrad) v i k x) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := he i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CirclePartitionEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem partition_field_energy
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀ k, MeasurableSet (W k)) (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (G : ι → EuclideanPlane → ℝ)
    (hGm : ∀ k, AEStronglyMeasurable (G k) (volume.restrict (W k)))
    {g D : EuclideanPlane → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hDm : AEStronglyMeasurable D (volume.restrict Ω))
    (hG : ∀ k, ∀ᵐ x ∂volume.restrict (W k), |G k x| ≤ g x)
    {ε : ℝ≥0∞}
    (herr : eLpNorm (fun x => D x - ∑ᶠ k, ρ.weight k x * G k x)
      2 (volume.restrict Ω) < ε) :
    MemLp D 2 (volume.restrict Ω) ∧
      eLpNorm D 2 (volume.restrict Ω) ≤ ε + eLpNorm g 2 (volume.restrict Ω) := by
  let P : EuclideanPlane → ℝ := fun x => ∑ᶠ k, ρ.weight k x * G k x
  have hP : MemLp P 2 (volume.restrict Ω) :=
    partition_component_memLp ρ W hW hsub G hGm hg hG
  have hE : MemLp (fun x => D x - P x) 2 (volume.restrict Ω) :=
    ⟨hDm.sub hP.aestronglyMeasurable, herr.trans_le le_top⟩
  have hsum : (fun x => (D x - P x) + P x) = D := by
    funext x
    exact sub_add_cancel _ _
  have hnormP : eLpNorm P 2 (volume.restrict Ω) ≤ eLpNorm g 2 (volume.restrict Ω) := by
    apply eLpNorm_mono_ae_real
    simpa only [Real.norm_eq_abs] using partition_component_bound ρ W hW hsub G g hG
  constructor
  · have hh := hE.add hP
    change MemLp (fun x => (D x - P x) + P x) 2 (volume.restrict Ω) at hh
    rwa [hsum] at hh
  · calc
      _ = eLpNorm (fun x => (D x - P x) + P x) 2 (volume.restrict Ω) := by rw [hsum]
      _ ≤ eLpNorm (fun x => D x - P x) 2 (volume.restrict Ω) +
          eLpNorm P 2 (volume.restrict Ω) := eLpNorm_add_le hE.aestronglyMeasurable hP.aestronglyMeasurable (by norm_num)
      _ ≤ _ := add_le_add herr.le hnormP
 theorem exists_positive_circle_smoothing_with_energy
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀ k, IsOpen (W k)) (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u : ι → EuclideanPlane → ℝ)
    (hc : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k x, x ∈ W k → (u k x : UnitAddCircle) = f x)
    (hu : ∀ k, DeGiorgi.MemW1pWitness 2 (u k) (W k))
    {g : EuclideanPlane → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hG : ∀ k (i : Fin 2), ∀ᵐ x ∂volume.restrict (W k), |(hu k).weakGrad x i| ≤ g x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : ι → EuclideanPlane → ℝ,
      (∀ k, (ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k)) ∧
        ∀ a b : ℝ, (∀ x ∈ W k, u k x ∈ Icc a b) →
          ∀ x ∈ tsupport (ρ.weight k), v k x ∈ Icc a b) ∧
      FiniteTransfer.SmoothCircleOn (ρ.circleMix f u v) Ω ∧
      ∀ i : Fin 2,
        MemLp (fun x => FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x
          (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ∧
        eLpNorm (fun x => FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x
          (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ≤
            ε + eLpNorm g 2 (volume.restrict Ω) := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  obtain ⟨v, hv, hs, he⟩ := exists_positive_circle_smoothing ρ W hW hsub f u hc hlift hu δ hδ
  refine ⟨v, hv, hs, ?_⟩
  intro i
  exact partition_field_energy ρ W (fun k => (hW k).measurableSet) hsub
    (fun k x => (hu k).weakGrad x i)
    (fun k => ((hu k).weakGrad_component_memLp i).aestronglyMeasurable) hg
    (by
      have hc : ContinuousOn (fun x => FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x (EuclideanSpace.single i (1 : ℝ))) Ω := by
        intro x hx
        obtain ⟨w, hw, hwl⟩ := FiniteTransfer.smoothCircleOn_iff_local_lifts.mp hs x hx
        have hwn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (1 : ℕ∞) w y := (hw.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).eventually (by simp)
        have hfn : ∀ᶠ y in 𝓝 x, (fun z => (w z : UnitAddCircle)) =ᶠ[𝓝 y] _ := Filter.eventually_of_mem (eventually_mem_nhds_iff.mpr hwl) fun _ h => h
        have hEq : (fun y => FiniteTransfer.circleFDeriv (ρ.circleMix f u v) y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
            (fun y => fderiv ℝ w y (EuclideanSpace.single i (1 : ℝ))) := by
          filter_upwards [hwn, hfn] with y hwy hfy
          have hcy : ContinuousAt (ρ.circleMix f u v) y :=
            ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hwy.continuousAt).congr hfy
          rw [FiniteTransfer.circleFDeriv_eq_lift hcy hwy.continuousAt hfy]
        exact (((hw.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).congr hEq.symm).continuousWithinAt
      exact hc.aestronglyMeasurable Ω.isOpen.measurableSet)
    (fun k => hG k i) ((he i).trans_lt hsum)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleSmoothingTolerance ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_circle_smoothing_with_tolerance
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀ k, IsOpen (W k)) (hsub : ∀ k, tsupport (ρ.weight k) ⊆ W k)
    (f : EuclideanPlane → UnitAddCircle) (u : ι → EuclideanPlane → ℝ)
    (hc : ∀ k, ContinuousOn (u k) (W k))
    (hlift : ∀ k x, x ∈ W k → (u k x : UnitAddCircle) = f x)
    (hu : ∀ k, DeGiorgi.MemW1pWitness 2 (u k) (W k))
    (e : EuclideanPlane → ℝ) (he : ContinuousOn e Ω) (hepos : ∀ x ∈ Ω, 0 < e x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : ι → EuclideanPlane → ℝ,
      (∀ k, (ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k)) ∧
        ∀ a b : ℝ, (∀ x ∈ W k, u k x ∈ Icc a b) →
          ∀ x ∈ tsupport (ρ.weight k), v k x ∈ Icc a b) ∧
      FiniteTransfer.SmoothCircleOn (ρ.circleMix f u v) Ω ∧
      (∀ x ∈ Ω, |ρ.mix (fun k y => v k y - u k y) x| ≤ e x) ∧
      ∀ i : Fin 2, eLpNorm (fun x =>
        FiniteTransfer.circleFDeriv (ρ.circleMix f u v) x (EuclideanSpace.single i 1) -
          ∑ᶠ k, ρ.weight k x * (hu k).weakGrad x i) 2 (volume.restrict Ω) < ε := by
  have hd (k : ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport (ρ.weight k), δ ≤ e x :=
    (ρ.compact k).isCompact.exists_forall_le' (he.mono (ρ.inside k))
      (fun x hx => hepos x (ρ.inside k hx))
  choose δ hδ hδe using hd
  obtain ⟨ξ, hξ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  obtain ⟨v, hv⟩ := exists_partition_lift_approximants_with_accuracy ρ W hW hsub u hu hc δ hδ ξ hξ
  have hs (k : ι) := (hv k).1.1
  refine ⟨v, (fun k => ⟨(hv k).1, (hv k).2.1⟩),
    ρ.circleMix_smooth W hW hsub f u v hc hlift hs, ?_, ?_⟩
  · intro x hx
    apply abs_le.mpr
    apply ρ.mix_mem_Icc _ hx
    intro k hk
    have hxk := subset_tsupport (ρ.weight k) hk
    have hb := abs_lt.mp ((hv k).2.2.1 x hxk)
    have he' := hδe k x hxk
    constructor <;> linarith [hb.1, hb.2]
  · intro i
    have hsumerr : eLpNorm (fun x => ∑ᶠ k,
        partitionLiftDerivativeError ρ u (fun k => (hu k).weakGrad) v i k x)
        2 volume ≤ ∑' k, ξ k := by
      apply (eLpNorm_finsum_le_tsum_of_pointFinite volume _ ?_
        (partitionLiftDerivativeError_pointFinite ρ u _ v i)).trans
      · exact ENNReal.tsum_le_tsum (fun k => ((hv k).2.2.2 i).le)
      · intro k
        exact aestronglyMeasurable_partition_derivative_error (hW k) (hu k)
          (hv k).1.1 (ρ.smooth k) (hsub k) i
    calc
      _ = eLpNorm (fun x => ∑ᶠ k,
          partitionLiftDerivativeError ρ u (fun k => (hu k).weakGrad) v i k x)
          2 (volume.restrict Ω) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact ρ.circleMix_gradient_error_identity W hW hsub f u v hc hlift hs _ hx i
      _ ≤ eLpNorm (fun x => ∑ᶠ k,
          partitionLiftDerivativeError ρ u (fun k => (hu k).weakGrad) v i k x) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ < ε := hsumerr.trans_lt hsum
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleSmoothingBands ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem tendsto_zero_of_abs_le_tolerance
    {X : Type*} {l : Filter X} {r e : X → ℝ}
    (he : Tendsto e l (𝓝 0)) (hbound : ∀ᶠ x in l, |r x| ≤ e x) :
    Tendsto r l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbound, (tendsto_order.mp he).2 ε hε] with x hx he'
  simpa only [dist_zero_right, Real.norm_eq_abs] using hx.trans_lt he'
 theorem bounded_bands_eq_of_sub_tendsto_zero
    {X : Type*} {l : Filter X} [NeBot l] {u v : X → ℝ}
    (hul : IsBoundedUnder (· ≥ ·) l u) (huu : IsBoundedUnder (· ≤ ·) l u)
    (hsub : Tendsto (fun x => v x - u x) l (𝓝 0)) :
    liminf v l = liminf u l ∧ limsup v l = limsup u l := by
  let r := fun x => v x - u x
  have heq : u + r = v := by
    funext x
    dsimp [r]
    ring
  have heq' : r + u = v := by rw [add_comm, heq]
  have hrl : IsBoundedUnder (· ≥ ·) l r := hsub.isBoundedUnder_ge
  have hru : IsBoundedUnder (· ≤ ·) l r := hsub.isBoundedUnder_le
  have hlo := le_liminf_add (u := u) (v := r) hul huu hrl hru.isCoboundedUnder_ge
  have hhi := liminf_add_le (u := r) (v := u) hrl hru hul huu.isCoboundedUnder_ge
  have hsuplo := le_limsup_add (u := u) (v := r) huu hul.isCoboundedUnder_le hru hrl
  have hsuphi := limsup_add_le (u := u) (v := r) hul huu hrl.isCoboundedUnder_le hru
  have hliminf : liminf r l = 0 := hsub.liminf_eq
  have hlimsup : limsup r l = 0 := hsub.limsup_eq
  rw [heq, hliminf, add_zero] at hlo hsuplo
  rw [heq', hlimsup, zero_add] at hhi
  rw [heq, hlimsup, add_zero] at hsuphi
  exact ⟨le_antisymm hhi hlo, le_antisymm hsuphi hsuplo⟩
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} (ρ : OpenPlanePartition Ω ι)
 theorem adjustedCircleMix_sub (u v : ι → EuclideanPlane → ℝ) (w : EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ Ω) :
    ρ.adjustedCircleMix u v w x - w x = ρ.mix (fun k y => v k y - u k y) x := by
  have he : (fun k y => v k y + (w y - u k y)) =
      (fun k y => (v k y - u k y) + w y) := by
    funext k y
    ring
  rw [adjustedCircleMix, he, ρ.mix_add_scalar _ w hx, add_sub_cancel_right]
 theorem adjustedCircleMix_bands_eq
    (u v : ι → EuclideanPlane → ℝ) (w e : EuclideanPlane → ℝ)
    (hbound : ∀ x ∈ Ω, |ρ.mix (fun k y => v k y - u k y) x| ≤ e x)
    {s : EuclideanPlane} (hs : s ∈ closure (Ω : Set EuclideanPlane))
    (he : Tendsto e (𝓝[(Ω : Set EuclideanPlane)] s) (𝓝 0))
    (hwl : IsBoundedUnder (· ≥ ·) (𝓝[(Ω : Set EuclideanPlane)] s) w)
    (hwu : IsBoundedUnder (· ≤ ·) (𝓝[(Ω : Set EuclideanPlane)] s) w) :
    liminf (ρ.adjustedCircleMix u v w) (𝓝[(Ω : Set EuclideanPlane)] s) =
        liminf w (𝓝[(Ω : Set EuclideanPlane)] s) ∧
      limsup (ρ.adjustedCircleMix u v w) (𝓝[(Ω : Set EuclideanPlane)] s) =
        limsup w (𝓝[(Ω : Set EuclideanPlane)] s) := by
  let : NeBot (𝓝[(Ω : Set EuclideanPlane)] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
  apply bounded_bands_eq_of_sub_tendsto_zero hwl hwu
  apply tendsto_zero_of_abs_le_tolerance he
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ρ.adjustedCircleMix_sub u v w hx]
  exact hbound x hx
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SliceDensityLp ===
section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem sliceChartDensity_complex_memLp
    (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    MemLp (fun z : ℂ => (sliceChartDensity B g z).toReal) 2 volume :=
  memLp_two_toReal_of_lintegral_sq_ne_top volume
    (measurable_sliceChartDensity B hg) (sliceChartDensity_sq_integral_finite B g hg henergy).ne
 theorem sliceChartDensity_realProd_memLp
    (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    MemLp (fun p : ℝ × ℝ => (sliceChartDensity B g ⟨p.1, p.2⟩).toReal) 2 volume :=
  (sliceChartDensity_complex_memLp B g hg henergy).comp_measurePreserving
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
 theorem sliceChartDensity_euclidean_memLp
    (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    MemLp (fun p : EuclideanPlane => (sliceChartDensity B g ⟨p 0, p 1⟩).toReal) 2 volume := by
  have heq : (fun p : EuclideanPlane => (sliceChartDensity B g ⟨p 0, p 1⟩).toReal) =
      (fun p : ℝ × ℝ => (sliceChartDensity B g ⟨p.1, p.2⟩).toReal) ∘
        euclideanPlaneCoordinates := by
    funext p
    rfl
  rw [heq]
  exact (sliceChartDensity_realProd_memLp B g hg henergy).comp_measurePreserving
    euclideanPlaneCoordinates_measurePreserving
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalCircleSmoothing ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem physical_mean_circle_smoothing
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (a₀ a b b₀ c₀ c d d₀ : ι → ℝ)
    (ha : ∀ j, a₀ j < a j) (hab : ∀ j, a j < b j) (hb : ∀ j, b j < b₀ j)
    (hc : ∀ j, c₀ j < c j) (hcd : ∀ j, c j < d j) (hd : ∀ j, d j < d₀ j)
    (hAG : ∀ j, MapsTo ((↑) : ℂ → Sphere)
      (planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j))) G)
    (B : ℝ≥0) (hB : ∀ j, LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j))))
    (Ψ : ι → ℂ → ℂ) (hΨ : ∀ j, ContinuousOn (Ψ j)
      (planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j))))
    (hpos : ∀ j z, z ∈ planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)) →
      0 ≤ (Ψ j z).im)
    (hproj : ∀ j z, z ∈ planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)) →
      diskRayProjection (Ψ j z) = F (π (z : Sphere)))
    (hF : ∀ j (γ : A), InjOn F (range γ.val ∪
      (fun z : ℂ => π (z : Sphere)) '' planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j))))
    (hinj : ∀ j, InjOn (fun z : ℂ => F (π (z : Sphere)))
      (planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j))))
    (hmiss : ∀ j z, z ∈ planarSliceBox (Icc (a₀ j) (b₀ j)) (Icc (c₀ j) (d₀ j)) →
      ∀ᵐ γ : A ∂(η : Measure A), π (z : Sphere) ∉ range γ.val)
    (hsub : ∀ j, tsupport (ρ.weight j) ⊆
      euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j)))
    (τ : EuclideanPlane → ℝ) (hτ : ContinuousOn τ Ω) (hτpos : ∀ x ∈ Ω, 0 < τ x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let m : EuclideanPlane → UnitAddCircle := fun p =>
      diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F (π ((⟨p 0, p 1⟩ : ℂ) : Sphere)))
    ∃ (w : EuclideanPlane → UnitAddCircle) (R : EuclideanPlane → ℝ),
      FiniteTransfer.SmoothCircleOn w Ω ∧ ContinuousOn R Ω ∧ (∀ x, w x = m x + (R x : UnitAddCircle)) ∧
      (∀ x ∈ Ω, |R x| ≤ τ x) ∧
      ∀ i : Fin 2,
        MemLp (fun x => FiniteTransfer.circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict Ω) ∧
        eLpNorm (fun x => FiniteTransfer.circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict Ω) ≤ ε +
          eLpNorm (fun x : EuclideanPlane => (sliceChartDensity B g ⟨x 0, x 1⟩).toReal)
            2 (volume.restrict Ω) := by
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j))
  let u : ι → EuclideanPlane → ℝ := fun j p =>
    liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (Ψ j) ⟨p 0, p 1⟩
  let m : EuclideanPlane → UnitAddCircle := fun p =>
    diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F (π ((⟨p 0, p 1⟩ : ℂ) : Sphere)))
  have hW (j : ι) : IsOpen (W j) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous
  have hlocal (j : ι) := continuous_meanIndex_rectangle_witness hsch hsep hcoarea e hU y₀ π hπ he
    A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap
    (ha j) (hab j) (hb j) (hc j) (hcd j) (hd j) (hAG j) B (hB j) (Ψ j)
    (hΨ j) (hpos j) (hproj j) (hF j) (hinj j) (hmiss j)
  choose H hH using fun j => (hlocal j).2.2
  obtain ⟨v, hv, hs, hvalue, herr⟩ := exists_circle_smoothing_with_tolerance
    ρ W hW hsub m u (fun j => (hlocal j).1) (fun j => (hlocal j).2.1) H τ hτ hτpos hε
  refine ⟨ρ.circleMix m u v, ρ.mix (fun j x => v j x - u j x), hs,
    ρ.mix_sub_continuousOn W hW hsub u v (fun j => (hlocal j).1)
      (fun j => (hv j).1.1.continuous), (fun _ => rfl), hvalue, ?_⟩
  intro i
  exact partition_field_energy ρ W (fun j => (hW j).measurableSet) hsub
    (fun j x => (H j).weakGrad x i)
    (fun j => ((H j).weakGrad_component_memLp i).aestronglyMeasurable)
    ((sliceChartDensity_euclidean_memLp B g hg henergy).restrict Ω)
    (by
      have hc : ContinuousOn (fun x => FiniteTransfer.circleFDeriv (ρ.circleMix m u v) x (EuclideanSpace.single i (1 : ℝ))) Ω := by
        intro x hx
        obtain ⟨w, hw, hwl⟩ := FiniteTransfer.smoothCircleOn_iff_local_lifts.mp hs x hx
        have hwn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (1 : ℕ∞) w y := (hw.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).eventually (by simp)
        have hfn : ∀ᶠ y in 𝓝 x, (fun z => (w z : UnitAddCircle)) =ᶠ[𝓝 y] _ := Filter.eventually_of_mem (eventually_mem_nhds_iff.mpr hwl) fun _ h => h
        have hEq : (fun y => FiniteTransfer.circleFDeriv (ρ.circleMix m u v) y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
            (fun y => fderiv ℝ w y (EuclideanSpace.single i (1 : ℝ))) := by
          filter_upwards [hwn, hfn] with y hwy hfy
          have hcy : ContinuousAt (ρ.circleMix m u v) y :=
            ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hwy.continuousAt).congr hfy
          rw [FiniteTransfer.circleFDeriv_eq_lift hcy hwy.continuousAt hfy]
        exact (((hw.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).congr hEq.symm).continuousWithinAt
      exact hc.aestronglyMeasurable Ω.isOpen.measurableSet)
    (fun j => hH j i) (herr i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.OpenMeanCircleSmoothing ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem open_physical_mean_circle_smoothing
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (D : TopologicalSpace.Opens ℂ) (hDG : MapsTo ((↑) : ℂ → Sphere) D G)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord (((↑) : ℂ → Sphere) '' D))
    (hw0 : ∀ z ∈ D, F (π (z : Sphere)) ≠ 0)
    (hw1 : ∀ z ∈ D, ‖F (π (z : Sphere))‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ (fun z : ℂ => π (z : Sphere)) '' D))
    (hinj : InjOn (fun z : ℂ => F (π (z : Sphere))) D)
    (hmiss : ∀ z ∈ D, ∀ᵐ γ : A ∂(η : Measure A), π (z : Sphere) ∉ range γ.val)
    (τ : EuclideanPlane → ℝ)
    (hτ : ContinuousOn τ (complexPlaneCoordinates ⁻¹' D))
    (hτpos : ∀ x ∈ complexPlaneCoordinates ⁻¹' D, 0 < τ x)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let Ω : TopologicalSpace.Opens EuclideanPlane :=
      ⟨complexPlaneCoordinates ⁻¹' D, D.isOpen.preimage complexPlaneCoordinates.continuous⟩
    let m : EuclideanPlane → UnitAddCircle := fun p =>
      diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F (π (planeSphere p)))
    ∃ (w : EuclideanPlane → UnitAddCircle) (R : EuclideanPlane → ℝ),
      FiniteTransfer.SmoothCircleOn w Ω ∧ ContinuousOn R Ω ∧
      (∀ x, w x = m x + (R x : UnitAddCircle)) ∧ (∀ x ∈ Ω, |R x| ≤ τ x) ∧
      ∀ i : Fin 2,
        MemLp (fun x => FiniteTransfer.circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict Ω) ∧
        eLpNorm (fun x => FiniteTransfer.circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict Ω) ≤ ε +
          eLpNorm (fun x : EuclideanPlane => (sliceChartDensity B g ⟨x 0, x 1⟩).toReal)
            2 (volume.restrict Ω) := by
  let Q : ℂ → ℂ := fun z => F (π (z : Sphere))
  have hQ : Continuous Q := F.continuous.comp (hπ.comp OnePoint.continuous_coe)
  obtain ⟨ι, hι, ρ, a₀, a, b, b₀, c₀, c, d, d₀, Ψ,
    hnest, hrect, hΨ, hpos, hproj, hsub⟩ :=
    exists_logarithmic_rectangle_partition D Q hQ.continuousOn hw0 hw1
  let : Countable ι := hι
  exact physical_mean_circle_smoothing hsch hsep hcoarea e hU y₀ π hπ he
    A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap
    ρ a₀ a b b₀ c₀ c d d₀
    (fun j => (hnest j).1) (fun j => (hnest j).2.1) (fun j => (hnest j).2.2.1)
    (fun j => (hnest j).2.2.2.1) (fun j => (hnest j).2.2.2.2.1)
    (fun j => (hnest j).2.2.2.2.2)
    (fun j => hDG.mono_left (hrect j)) B
    (fun j => hB.mono (image_mono (hrect j))) Ψ hΨ hpos hproj
    (fun j γ => (hF γ).mono (union_subset_union Subset.rfl (image_mono (hrect j))))
    (fun j => hinj.mono (hrect j)) (fun j z hz => hmiss z (hrect j hz))
    hsub τ hτ hτpos hε
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DustSmoothingTolerance ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def dustSmoothingTolerance {X Y : Type*} [MetricSpace Y]
    (q : X → Y) (B : Set Y) (ε : ℝ) (x : X) : ℝ :=
  min ε (infDist (q x) B) / 2
 theorem continuous_dustSmoothingTolerance
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {q : X → Y} (hq : Continuous q) (B : Set Y) (ε : ℝ) :
    Continuous (dustSmoothingTolerance q B ε) :=
  (continuous_const.min ((continuous_infDist_pt B).comp hq)).div_const 2
 theorem dustSmoothingTolerance_pos
    {X Y : Type*} [MetricSpace Y] (q : X → Y) {B : Set Y}
    (hB : IsClosed B) (hne : B.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {x : X} (hx : q x ∉ B) : 0 < dustSmoothingTolerance q B ε x :=
  div_pos (lt_min hε ((hB.notMem_iff_infDist_pos hne).mp hx)) (by norm_num)
 theorem dustSmoothingTolerance_le_half
    {X Y : Type*} [MetricSpace Y] (q : X → Y) (B : Set Y) (ε : ℝ) (x : X) :
    dustSmoothingTolerance q B ε x ≤ ε / 2 :=
  div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
 theorem dustSmoothingTolerance_tendsto_zero
    {X Y : Type*} [MetricSpace Y] {l : Filter X} (q : X → Y)
    (B : Set Y) {s : Y} (hs : s ∈ B) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : Tendsto q l (𝓝 s)) : Tendsto (dustSmoothingTolerance q B ε) l (𝓝 0) := by
  have hd : Tendsto (fun x => infDist (q x) B) l (𝓝 0) := by
    simpa only [Function.comp_def, infDist_zero_of_mem hs] using
      ((continuous_infDist_pt B).tendsto s).comp hq
  have hc : Tendsto (fun _ : X => ε) l (𝓝 ε) := tendsto_const_nhds
  have ht := (hc.min hd).div_const (2 : ℝ)
  change Tendsto (fun x => min ε (infDist (q x) B) / 2) l (𝓝 0)
  simpa only [min_eq_right hε, zero_div] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalDerivativeCover ===
section
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_local_derivative_bound
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ D) :
    ∃ U : Set ℂ, ∃ L : ℝ≥0, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      LipschitzOnWith L f U ∧ ∀ z ∈ U, (L : ℝ) ≤ ‖fderiv ℝ f z‖ + ε := by
  have hdf := (hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).continuousAt
    (hD.mem_nhds hx)
  have hnear : {z | ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε / 2} ∈ 𝓝 x := by
    have hc : ContinuousAt (fun z => ‖fderiv ℝ f z - fderiv ℝ f x‖) x :=
      (hdf.sub continuousAt_const).norm
    exact hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using half_pos hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hx) hnear)
  let L : ℝ≥0 := ⟨‖fderiv ℝ f x‖ + ε / 2, by positivity⟩
  refine ⟨ball x r, L, isOpen_ball, mem_ball_self hr, fun z hz => (hball hz).1, ?_, ?_⟩
  · apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hf.differentiableOn (by norm_num) z (hball hz).1).differentiableAt
        (hD.mem_nhds (hball hz).1)) ?_ (convex_ball x r)
    intro z hz
    change ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f x‖ + ε / 2
    have hn := norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f x)
    have hclose : ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε / 2 := (hball hz).2
    linarith
  · intro z hz
    change ‖fderiv ℝ f x‖ + ε / 2 ≤ ‖fderiv ℝ f z‖ + ε
    have hn := norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ f z)
    rw [norm_sub_rev] at hn
    have hclose : ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε / 2 := (hball hz).2
    linarith
theorem exists_countable_derivative_cover
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℕ → Set ℂ, ∃ L : ℕ → ℝ≥0,
      (∀ n, IsOpen (U n)) ∧ D ⊆ ⋃ n, U n ∧
      (∀ n, U n ⊆ D) ∧ (∀ n, LipschitzOnWith (L n) f (U n)) ∧
      ∀ n z, z ∈ U n → (L n : ℝ) ≤ ‖fderiv ℝ f z‖ + ε := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => isOpen_empty, empty_subset _,
      fun _ => empty_subset _, fun _ => ?_, ?_⟩
    · intro z hz
      exact hz.elim
    · simp
  let : Nonempty D := hne.to_subtype
  choose U L hU hxU hUD hLip hbound using
    fun x : D => exists_local_derivative_bound hD hf hε x.property
  have hcover : D ⊆ ⋃ x : D, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨q, hq⟩ := (IsLindelof.of_coe : IsLindelof D).indexed_countable_subcover U hU hcover
  exact ⟨fun n => U (q n), fun n => L (q n), fun n => hU (q n), hq,
    fun n => hUD (q n), fun n => hLip (q n), fun n => hbound (q n)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothCurveCoarea ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem curve_coarea_lipschitzOn
    (hcoarea : PlanarLipschitzFiberCoarea) {A : Set ℂ} (hA : MeasurableSet A)
    (hfin : (μH[1] : Measure ℂ) A < ∞) {f : ℂ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f A) :
    AEMeasurable (fun t => (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) volume ∧
      (∫⁻ t, (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) ≤
        (L : ℝ≥0∞) * (μH[1] : Measure ℂ) A := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  have hsets (t : ℝ) : A ∩ f ⁻¹' {t} = A ∩ g ⁻¹' {t} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_right (fun hz => by rw [he hz])
  simpa only [hsets] using hcoarea A hA hfin L g hg
theorem smooth_curve_coarea_add_error
    (hcoarea : PlanarLipschitzFiberCoarea)
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) A < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t, (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨U, L, hU, hcover, _, hLip, hbound⟩ := exists_countable_derivative_cover hD hf hε
  let E : ℕ → Set ℂ := fun n => A ∩ disjointed U n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    hA.inter (MeasurableSet.disjointed (fun n => (hU n).measurableSet) n)
  have hEU (n : ℕ) : E n ⊆ U n := fun z hz => disjointed_subset U n hz.2
  have hEA (n : ℕ) : E n ⊆ A := inter_subset_left
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hEq : (⋃ n, E n) = A := by
    ext z
    simp only [E, ← inter_iUnion, iUnion_disjointed, mem_inter_iff]
    exact ⟨And.left, fun hz => ⟨hz, hcover (hAD hz)⟩⟩
  have hpieces (n : ℕ) := curve_coarea_lipschitzOn hcoarea (hE n)
    ((measure_mono (hEA n)).trans_lt hfin) ((hLip n).mono (hEU n))
  have hcount (t : ℝ) : (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t}) ≤
      ∑' n, (μH[0] : Measure ℂ) (E n ∩ f ⁻¹' {t}) := by
    rw [← hEq, iUnion_inter]
    exact measure_iUnion_le _
  calc
    (∫⁻ t, (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) ≤
        ∫⁻ t, ∑' n, (μH[0] : Measure ℂ) (E n ∩ f ⁻¹' {t}) := lintegral_mono hcount
    _ = ∑' n, ∫⁻ t, (μH[0] : Measure ℂ) (E n ∩ f ⁻¹' {t}) :=
      lintegral_tsum (fun n => (hpieces n).1)
    _ ≤ ∑' n, (L n : ℝ≥0∞) * (μH[1] : Measure ℂ) (E n) :=
      ENNReal.tsum_le_tsum (fun n => (hpieces n).2)
    _ ≤ ∑' n, ∫⁻ z in E n, ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
        ∂(μH[1] : Measure ℂ) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← setLIntegral_const]
      apply setLIntegral_mono' (hE n)
      intro z hz
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) hε.le]
      exact ENNReal.ofReal_le_ofReal (hbound n z (hEU n hz))
    _ = ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
        ∂(μH[1] : Measure ℂ) := by
      rw [← lintegral_iUnion hE hdisj, hEq]
theorem smooth_curve_coarea_bound
    (hcoarea : PlanarLipschitzFiberCoarea)
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) A < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t, (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ) := by
  have hbound (n : ℕ) := smooth_curve_coarea_add_error hcoarea hD hA hAD hfin hf
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  simp only [lintegral_add_right _ measurable_const, setLIntegral_const] at hbound
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp := ENNReal.Tendsto.mul_const ht (Or.inr hfin.ne)
  have hall := (tendsto_const_nhds (x :=
    ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ))).add hp
  simp only [zero_mul, add_zero] at hall
  exact ge_of_tendsto hall (Eventually.of_forall hbound)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothCurveImage ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem smooth_curve_image_add_error
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {ε : ℝ} (hε : 0 < ε) :
    volume (f '' A) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨U, L, hU, hcover, _, hLip, hbound⟩ := exists_countable_derivative_cover hD hf hε
  let E : ℕ → Set ℂ := fun n => A ∩ disjointed U n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    hA.inter (MeasurableSet.disjointed (fun n => (hU n).measurableSet) n)
  have hEU (n : ℕ) : E n ⊆ U n := fun z hz => disjointed_subset U n hz.2
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hEq : (⋃ n, E n) = A := by
    ext z
    simp only [E, ← inter_iUnion, iUnion_disjointed, mem_inter_iff]
    exact ⟨And.left, fun hz => ⟨hz, hcover (hAD hz)⟩⟩
  calc
    volume (f '' A) = volume (⋃ n, f '' E n) := by rw [← image_iUnion, hEq]
    _ ≤ ∑' n, volume (f '' E n) := measure_iUnion_le _
    _ ≤ ∑' n, (L n : ℝ≥0∞) * (μH[1] : Measure ℂ) (E n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have h := ((hLip n).mono (hEU n)).hausdorffMeasure_image_le (d := 1) (by norm_num)
      simpa only [hausdorffMeasure_real, ENNReal.rpow_one] using h
    _ ≤ ∑' n, ∫⁻ z in E n, ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
        ∂(μH[1] : Measure ℂ) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← setLIntegral_const]
      apply setLIntegral_mono' (hE n)
      intro z hz
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) hε.le]
      exact ENNReal.ofReal_le_ofReal (hbound n z (hEU n hz))
    _ = ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ + ENNReal.ofReal ε
        ∂(μH[1] : Measure ℂ) := by
      rw [← lintegral_iUnion hE hdisj, hEq]
theorem smooth_curve_image_bound
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) A < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    volume (f '' A) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ) := by
  have hbound (n : ℕ) := smooth_curve_image_add_error hD hA hAD hf
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  simp only [lintegral_add_right _ measurable_const, setLIntegral_const] at hbound
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp := ENNReal.Tendsto.mul_const ht (Or.inr hfin.ne)
  have hall := (tendsto_const_nhds (x :=
    ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ))).add hp
  simp only [zero_mul, add_zero] at hall
  exact ge_of_tendsto hall (Eventually.of_forall hbound)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothCurveMeasurability ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem aemeasurable_smooth_curve_fiber
    (hcoarea : PlanarLipschitzFiberCoarea)
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) A < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    AEMeasurable (fun t => (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) volume := by
  obtain ⟨U, L, hU, hcover, _, hLip, _⟩ := exists_countable_derivative_cover hD hf zero_lt_one
  let E : ℕ → Set ℂ := fun n => A ∩ disjointed U n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    hA.inter (MeasurableSet.disjointed (fun n => (hU n).measurableSet) n)
  have hEU (n : ℕ) : E n ⊆ U n := fun z hz => disjointed_subset U n hz.2
  have hEA (n : ℕ) : E n ⊆ A := inter_subset_left
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hEq : (⋃ n, E n) = A := by
    ext z
    simp only [E, ← inter_iUnion, iUnion_disjointed, mem_inter_iff]
    exact ⟨And.left, fun hz => ⟨hz, hcover (hAD hz)⟩⟩
  have hm (n : ℕ) := (curve_coarea_lipschitzOn hcoarea (hE n)
    ((measure_mono (hEA n)).trans_lt hfin) ((hLip n).mono (hEU n))).1
  have hlevel (n : ℕ) (t : ℝ) : MeasurableSet (E n ∩ f ⁻¹' {t}) := by
    obtain ⟨g, hg, he⟩ := ((hLip n).mono (hEU n)).extend_real
    have heq : E n ∩ f ⁻¹' {t} = E n ∩ g ⁻¹' {t} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_right (fun hz => by rw [he hz])
    rw [heq]
    exact (hE n).inter (hg.continuous.measurable (measurableSet_singleton t))
  have heq : (fun t => (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})) =
      (fun t => ∑' n, (μH[0] : Measure ℂ) (E n ∩ f ⁻¹' {t})) := by
    funext t
    rw [← hEq, iUnion_inter]
    apply measure_iUnion
    · intro i j hij
      exact (hdisj hij).mono inter_subset_left inter_subset_left
    · exact fun n => hlevel n t
  rw [heq]
  exact AEMeasurable.tsum hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPathIntersections ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem smooth_curve_mod_one_coarea_bound
    (hcoarea : PlanarLipschitzFiberCoarea)
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) A < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t in Ico (0 : ℝ) 1,
      (μH[0] : Measure ℂ) (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)})) ≤
      ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ) := by
  let L : ℝ → ℝ≥0∞ := fun t => (μH[0] : Measure ℂ) (A ∩ f ⁻¹' {t})
  have hm : AEMeasurable L volume := aemeasurable_smooth_curve_fiber hcoarea hD hA hAD hfin hf
  have hpoint (t : ℝ) :
      (μH[0] : Measure ℂ) (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) ≤
        periodizedLevelLength L t := by
    rw [unitAddCircle_level_inter_eq_iUnion_integer_levels]
    exact measure_iUnion_le _
  exact (lintegral_mono hpoint).trans
    ((lintegral_periodizedLevelLength_of_aemeasurable L hm).le.trans
      (smooth_curve_coarea_bound hcoarea hD hA hAD hfin hf))
theorem integrated_smooth_pathImageCount_le_differential
    (hcoarea : PlanarLipschitzFiberCoarea) (γ : C(PathTime, ℂ))
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) (range γ ∩ A) < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t, pathImageCount (A ∩ f ⁻¹' {t}) γ) ≤
      ∫⁻ z in range γ ∩ A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ) := by
  apply (lintegral_mono (fun t => pathImageCount_le_hausdorffZero (A ∩ f ⁻¹' {t}) γ)).trans
  simp only [← inter_assoc]
  exact smooth_curve_coarea_bound hcoarea hD
    ((isCompact_range γ.continuous).isClosed.measurableSet.inter hA)
    (fun z hz => hAD hz.2) hfin hf
theorem integrated_smooth_circle_pathImageCount_le_differential
    (hcoarea : PlanarLipschitzFiberCoarea) (γ : C(PathTime, ℂ))
    {D A : Set ℂ} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hfin : (μH[1] : Measure ℂ) (range γ ∩ A) < ∞)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t in Ico (0 : ℝ) 1,
      pathImageCount (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) γ) ≤
      ∫⁻ z in range γ ∩ A, ENNReal.ofReal ‖fderiv ℝ f z‖ ∂(μH[1] : Measure ℂ) := by
  apply (lintegral_mono (fun t : ℝ => pathImageCount_le_hausdorffZero
    (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) γ)).trans
  simp only [← inter_assoc]
  exact smooth_curve_mod_one_coarea_bound hcoarea hD
    ((isCompact_range γ.continuous).isClosed.measurableSet.inter hA)
    (fun z hz => hAD hz.2) hfin hf
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.IntervalPath ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
public def intervalPath {X : Type*} [MetricSpace X] (γ : C(PathTime, X)) (a b : PathTime) :
    Path (γ a) (γ b) where
  toContinuousMap := affineRestrictedPath a b γ
  source' := by
    have h0 : (0 : PathTime) = ⊥ := Subtype.ext rfl
    change γ (affinePathTime a b 0) = γ a
    rw [h0, affinePathTime_zero]
  target' := by
    have h1 : (1 : PathTime) = ⊤ := Subtype.ext rfl
    change γ (affinePathTime a b 1) = γ b
    rw [h1, affinePathTime_one]
theorem intervalPath_range {X : Type*} [MetricSpace X] (γ : C(PathTime, X))
    {a b : PathTime} (hab : a < b) :
    range (intervalPath γ a b) = γ '' Icc a b := by
  change range (γ ∘ affinePathTime a b) = _
  rw [range_comp, range_affinePathTime hab]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedPhysicalChart ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
theorem physical_chart_length_measure_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) {A : Set ℂ} (hA : MapsTo φ A G)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (hφA : MeasurableSet (φ '' A)) (γ : FinitePhysicalPath e y₀) :
    (μH[1] : Measure ℂ).restrict (A ∩ (π ∘ φ) ⁻¹' range γ.val) ≤
      (B : ℝ≥0∞) • ((dyadicPhysicalOccupation e y₀ γ).restrict (φ '' A)).map j := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.map_apply hjm hS,
    Measure.restrict_apply (hjm hS), smul_eq_mul]
  let E := S ∩ (A ∩ (π ∘ φ) ⁻¹' range γ.val)
  have hEA : E ⊆ A := fun _ h => h.2.1
  have hid : j '' (φ '' E) = E := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hj z (hEA hz)]
    · intro hw
      exact ⟨φ w, ⟨w, hw, rfl⟩, hj w (hEA hw)⟩
  calc
    (μH[1] : Measure ℂ) E = (μH[1] : Measure ℂ) (j '' (φ '' E)) := congrArg _ hid.symm
    _ ≤ (B : ℝ≥0∞) * (μH[1] : Measure Y) (φ '' E) := by
      simpa only [ENNReal.rpow_one] using
        (hB.mono (image_mono hEA)).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ (B : ℝ≥0∞) * dyadicPhysicalOccupation e y₀ γ (j ⁻¹' S ∩ φ '' A) := by
      apply mul_le_mul' le_rfl
      calc
        (μH[1] : Measure Y) (φ '' E) ≤ (μH[1] : Measure Y)
            ((j ⁻¹' S ∩ φ '' A) ∩ ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U))) := by
          apply measure_mono
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨⟨?_, ⟨z, hEA hz, rfl⟩⟩, ?_⟩
          · change j (φ z) ∈ S
            rw [hj z (hEA hz)]
            exact hz.1
          · exact physical_chart_image_subset e y₀ π he φ hA γ.val ⟨z, hz.2, rfl⟩
        _ = ((μH[1] : Measure Y).restrict
            ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U))) (j ⁻¹' S ∩ φ '' A) :=
          (Measure.restrict_apply ((hjm hS).inter hφA)).symm
        _ ≤ _ := physical_image_hausdorff_le_occupation e hU y₀ γ _
theorem physical_chart_lintegral_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) {A : Set ℂ} (hA : MapsTo φ A G)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (hφA : MeasurableSet (φ '' A)) (γ : FinitePhysicalPath e y₀)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in A ∩ (π ∘ φ) ⁻¹' range γ.val, g z ∂(μH[1] : Measure ℂ)) ≤
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, g (j y) ∂dyadicPhysicalOccupation e y₀ γ := by
  have h := lintegral_mono'
    (physical_chart_length_measure_le e hU y₀ π he φ hA j hjm hj B hB hφA γ)
    (fun z => le_refl (g z))
  rwa [lintegral_smul_measure, lintegral_map hg hjm, smul_eq_mul] at h
theorem smooth_physical_chart_image_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A D : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAD : A ⊆ D) (hD : IsOpen D)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    volume (f '' (A ∩ (π ∘ φ) ⁻¹' range γ.val)) ≤
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖
        ∂dyadicPhysicalOccupation e y₀ γ := by
  have hlen := compact_chart_length_le_occupation e hU y₀ π he φ hAG j hj B hB hφA γ
  have hfin : (μH[1] : Measure ℂ) (A ∩ (π ∘ φ) ⁻¹' range γ.val) < ∞ := by
    apply hlen.trans_lt
    apply ENNReal.mul_lt_top ENNReal.coe_lt_top
    rw [physicalOccupationCode_eq e y₀ γ]
    exact (measure_mono (subset_univ _)).trans_lt (by
      rw [dyadicPhysicalOccupation_univ]
      exact γ.property)
  have hE := hA.inter
    (((isCompact_range γ.val.continuous).isClosed.preimage (hπ.comp hφ)).measurableSet)
  exact (smooth_curve_image_bound hD hE
    (inter_subset_left.trans hAD) hfin hf).trans
      (physical_chart_lintegral_le e hU y₀ π he φ hAG j hjm hj B hB hφA γ
        (fun z => ENNReal.ofReal ‖fderiv ℝ f z‖)
        (measurable_fderiv ℝ f).norm.ennreal_ofReal)
theorem quotient_smooth_image_le_physical (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A D : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAD : A ⊆ D) (hD : IsOpen D)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (F : X → ℝ) (Q : Set X) (hF : ∀ z ∈ A, F (π (φ z)) = f z)
    (hcover : ∀ x ∈ range γ.val ∩ Q, ∃ z ∈ A, π (φ z) = x) :
    volume (F '' (range γ.val ∩ Q)) ≤
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖
        ∂dyadicPhysicalOccupation e y₀ γ := by
  apply (measure_mono ?_).trans
    (smooth_physical_chart_image_le e hU y₀ π hπ he φ hφ hA hφA hAG hAD hD j hjm hj B hB γ hf)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzx⟩ := hcover x hx
  exact ⟨z, ⟨hz, by change π (φ z) ∈ range γ.val; rw [hzx]; exact hx.1⟩, (hF z hz).symm.trans (congrArg F hzx)⟩
theorem smooth_physical_chart_circle_count_le
    (hcoarea : PlanarLipschitzFiberCoarea)
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A D : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAD : A ⊆ D) (hD : IsOpen D)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    (∫⁻ t in Ico (0 : ℝ) 1,
      pathImageCount ((π ∘ φ) '' (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)})) γ.val) ≤
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖
        ∂dyadicPhysicalOccupation e y₀ γ := by
  let E := A ∩ (π ∘ φ) ⁻¹' range γ.val
  have hE : MeasurableSet E := hA.inter
    (((isCompact_range γ.val.continuous).isClosed.preimage (hπ.comp hφ)).measurableSet)
  have hlen := compact_chart_length_le_occupation e hU y₀ π he φ hAG j hj B hB hφA γ
  have hfin : (μH[1] : Measure ℂ) E < ∞ := by
    apply hlen.trans_lt
    apply ENNReal.mul_lt_top ENNReal.coe_lt_top
    rw [physicalOccupationCode_eq e y₀ γ]
    exact (measure_mono (subset_univ _)).trans_lt (by
      rw [dyadicPhysicalOccupation_univ]
      exact γ.property)
  have hpoint (t : ℝ) := pathImageCount_image_le_hausdorffZero (π ∘ φ)
    (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) γ.val
  have hcount := lintegral_mono hpoint (μ := volume.restrict (Ico (0 : ℝ) 1))
  have heq (t : ℝ) :
      (A ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)}) ∩
        (π ∘ φ) ⁻¹' range γ.val =
      E ∩ {z | (f z : UnitAddCircle) = (t : UnitAddCircle)} := by
    ext z
    simp only [E, mem_inter_iff]
    tauto
  simp_rw [heq] at hcount
  exact hcount.trans ((smooth_curve_mod_one_coarea_bound hcoarea hD hE
    (inter_subset_left.trans hAD) hfin hf).trans
      (physical_chart_lintegral_le e hU y₀ π he φ hAG j hjm hj B hB hφA γ
        (fun z => ENNReal.ofReal ‖fderiv ℝ f z‖)
        (measurable_fderiv ℝ f).norm.ennreal_ofReal))
variable [MeasurableSpace X] [BorelSpace X]
theorem quotient_smooth_interval_image_le_physical
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (φ : ℂ → Y) (hφ : Continuous φ) {A D : Set ℂ} (hA : MeasurableSet A)
    (hφA : MeasurableSet (φ '' A)) (hAG : MapsTo φ A G) (hAD : A ⊆ D) (hD : IsOpen D)
    (j : Y → ℂ) (hjm : Measurable j) (hj : ∀ z ∈ A, j (φ z) = z)
    (B : ℝ≥0) (hB : LipschitzOnWith B j (φ '' A))
    (γ : FinitePhysicalPath e y₀) {r s : PathTime} (hrs : r < s)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (F : X → ℝ) (Q : Set X) (hF : ∀ z ∈ A, F (π (φ z)) = f z)
    (hcover : ∀ x ∈ γ.val '' Icc r s ∩ Q, ∃ z ∈ A, π (φ z) = x) :
    volume (F '' (γ.val '' Icc r s ∩ Q)) ≤
      ∫⁻ t in Icc r s, (B : ℝ≥0∞) * (φ '' A).indicator
        (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖) (physicalValue e y₀ (γ.val t))
        ∂physicalTimeLength e y₀ γ := by
  let g : Y → ℝ≥0∞ := fun y => (B : ℝ≥0∞) *
    (φ '' A).indicator (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖) y
  have hg : Measurable g := measurable_const.mul
    ((((measurable_fderiv ℝ f).norm.ennreal_ofReal).comp hjm).indicator hφA)
  have hrange : range (affineFinitePhysicalPath e hU y₀ γ hrs).val = γ.val '' Icc r s :=
    intervalPath_range γ.val hrs
  have hp := quotient_smooth_image_le_physical e hU y₀ π hπ he φ hφ hA hφA
    hAG hAD hD j hjm hj B hB (affineFinitePhysicalPath e hU y₀ γ hrs) hf F Q hF
    (by simpa only [hrange] using hcover)
  rw [hrange] at hp
  have heq : (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀
      (affineFinitePhysicalPath e hU y₀ γ hrs)) =
      (B : ℝ≥0∞) * ∫⁻ y in φ '' A, ENNReal.ofReal ‖fderiv ℝ f (j y)‖
        ∂dyadicPhysicalOccupation e y₀ (affineFinitePhysicalPath e hU y₀ γ hrs) := by
    rw [show g = fun y => (B : ℝ≥0∞) *
      (φ '' A).indicator (fun y => ENNReal.ofReal ‖fderiv ℝ f (j y)‖) y from rfl,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_indicator hφA]
  rw [← heq, physicalCost_affine e hU y₀ γ hrs g hg] at hp
  exact hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SphericalChartCost ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem measurable_finiteCoord : Measurable finiteCoord := by
  classical
  obtain ⟨j, hj, he⟩ := OnePoint.isOpenEmbedding_coe.measurableEmbedding.exists_measurable_extend
    (measurable_id (α := ℂ)) (fun _ => inferInstance)
  have hfun : ({OnePoint.infty} : Set Sphere).piecewise (fun _ => (0 : ℂ)) j = finiteCoord := by
    funext p
    cases p using OnePoint.rec with
    | infty => simp [finiteCoord]
    | coe z =>
      simpa only [mem_singleton_iff, OnePoint.coe_ne_infty, not_false_eq_true, piecewise_eq_of_notMem,
        finiteCoord_coe, comp_apply, id_eq] using congrFun he z
  rw [← hfun]
  exact measurable_const.piecewise (measurableSet_singleton _) hj
public def localizedSphericalChartWeight (L : ℝ≥0) (A : Set ℂ) (k : ℂ → ℝ≥0∞) : Sphere → ℝ≥0∞ :=
  fun y => (L : ℝ≥0∞) * (((↑) : ℂ → Sphere) '' A).indicator (fun y => k (finiteCoord y)) y
theorem measurable_localizedSphericalChartWeight (L : ℝ≥0) {A : Set ℂ}
    (hA : MeasurableSet A) {k : ℂ → ℝ≥0∞} (hk : Measurable k) :
    Measurable (localizedSphericalChartWeight L A k) :=
  measurable_const.mul ((hk.comp measurable_finiteCoord).indicator
    (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA))
theorem localizedSphericalChartWeight_coe (L : ℝ≥0) (A : Set ℂ) (k : ℂ → ℝ≥0∞) (z : ℂ) :
    localizedSphericalChartWeight L A k (z : Sphere) = (L : ℝ≥0∞) * A.indicator k z := by
  classical
  by_cases hz : z ∈ A <;> simp [localizedSphericalChartWeight, hz]
theorem localizedSphericalChartWeight_square_finite (L : ℝ≥0) {A : Set ℂ}
    (hA : MeasurableSet A) {k : ℂ → ℝ≥0∞} (hk : Measurable k)
    (henergy : (∫⁻ z in A, k z ^ 2) < ∞) :
    (∫⁻ y, localizedSphericalChartWeight L A k y ^ 2 ∂sphericalArea) < ∞ := by
  rw [lintegral_sphericalArea _ ((measurable_localizedSphericalChartWeight L hA hk).pow_const 2)]
  simp_rw [localizedSphericalChartWeight_coe]
  have hb : (∫⁻ z, ENNReal.ofReal (sphericalAreaDensity z) * ((L : ℝ≥0∞) * A.indicator k z) ^ 2) ≤
      (4 : ℝ≥0∞) * (L : ℝ≥0∞) ^ 2 * ∫⁻ z in A, k z ^ 2 := by
    calc
      _ ≤ ∫⁻ z, ((4 : ℝ≥0∞) * (L : ℝ≥0∞) ^ 2) * A.indicator (fun z => k z ^ 2) z := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ A
        · simp only [indicator_of_mem hz, mul_pow]
          have hD : ENNReal.ofReal (sphericalAreaDensity z) ≤ 4 :=
            (ENNReal.ofReal_le_ofReal (sphericalAreaDensity_le_four z)).trans_eq (by norm_num)
          simpa only [mul_assoc] using mul_le_mul' hD (le_refl ((L : ℝ≥0∞) ^ 2 * k z ^ 2))
        · simp only [indicator_of_notMem hz, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
          exact le_rfl
      _ = _ := by rw [lintegral_const_mul' _ _ (by finiteness), lintegral_indicator hA]
  exact hb.trans_lt (ENNReal.mul_lt_top (by finiteness) henergy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientLocalChart ===
section
open Set Function
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem finiteCoord_lipschitz_quotient_neighborhood
    (π : Sphere → Sphere) (hπ : Continuous π) (G V : Set Sphere)
    (hinfty : π OnePoint.infty ∉ closure V) :
    ∃ L : ℝ≥0, LipschitzOnWith L finiteCoord
      (((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' G ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V)) := by
  have hK : IsCompact (((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' closure V)) :=
    isCompact_finite_preimage (isClosed_closure.preimage hπ) hinfty
  obtain ⟨L, hL⟩ := finiteCoord_lipschitz_on_compact_chart hK
  refine ⟨L, hL.mono (image_mono ?_)⟩
  intro z hz
  exact subset_closure hz.2
theorem quotient_neighborhood_chart_covers
    {G U V : Set Sphere} (e : G ≃ₜ U) (π : Sphere → Sphere)
    (he : ∀ y : G, (e y).val = π y.val)
    (hinfty : π OnePoint.infty ∉ V) :
    ∀ x ∈ U ∩ V, ∃ z : ℂ,
      z ∈ (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
      π (z : Sphere) = x := by
  intro x hx
  let y := e.symm ⟨x, hx.1⟩
  have hy : π y.val = x := by rw [← he y]; exact congrArg Subtype.val (e.apply_symm_apply _)
  have hyG : y.val ∈ G := y.property
  cases hp : y.val using OnePoint.rec with
  | infty =>
    have hyV : π y.val ∈ V := hy.symm ▸ hx.2
    exact (hinfty (by simpa only [hp] using hyV)).elim
  | coe z =>
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, ← hp] using hyG
    · change π (z : Sphere) ∈ V
      rw [← hp, hy]
      exact hx.2
    · rw [← hp]
      exact hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LocalPlaneCorrection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem exists_local_plane_correction
    {G U S : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hS : IsOpen S)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : G, (e y).val = π y.val) (hinf : π OnePoint.infty ∉ S)
    (δ : ℝ) (hδ : δ ∈ Icc 0 1) (r : EuclideanPlane → ℝ)
    (hr : ContinuousOn r (planeSphere ⁻¹' (G ∩ π ⁻¹' S)))
    (hbound : ∀ p ∈ planeSphere ⁻¹' (G ∩ π ⁻¹' S),
      |r p| ≤ dustSmoothingTolerance (π ∘ planeSphere) Uᶜ δ p) :
    ∃ R : Sphere → ℝ,
      ContinuousOn R (U ∩ S) ∧
      (∀ p ∈ planeSphere ⁻¹' (G ∩ π ⁻¹' S), R (π (planeSphere p)) = r p) ∧
      (∀ x, |R x| ≤ dustSmoothingTolerance id Uᶜ δ x) ∧
      (∀ x, |R x| ≤ 1) ∧
      ∀ x ∈ Uᶜ, Tendsto R (𝓝 x) (𝓝 0) := by
  classical
  let R : Sphere → ℝ := fun x => if hx : x ∈ U ∩ S then
    sphereFromPlaneFunction r (e.symm ⟨x, hx.1⟩).val else 0
  have hmap (p : G) : π p.val = (e p).val := (he p).symm
  have hRmap (p : Sphere) (hp : p ∈ G) (hS' : π p ∈ S) :
      R (π p) = sphereFromPlaneFunction r p := by
    have hx : π p ∈ U ∩ S := ⟨(hmap ⟨p, hp⟩) ▸ (e ⟨p, hp⟩).property, hS'⟩
    have heq : (⟨π p, hx.1⟩ : U) = e ⟨p, hp⟩ := Subtype.ext (hmap ⟨p, hp⟩)
    simp only [R, dif_pos hx, heq, Homeomorph.symm_apply_apply]
  have hplane (p : EuclideanPlane) (hp : p ∈ planeSphere ⁻¹' (G ∩ π ⁻¹' S)) :
      R (π (planeSphere p)) = r p := by
    rw [hRmap (planeSphere p) hp.1 hp.2]
    change sphereFromPlaneFunction r (complexPlaneCoordinates p : Sphere) = r p
    rw [sphereFromPlaneFunction_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hphysical : ContinuousOn (sphereFromPlaneFunction r) (G ∩ π ⁻¹' S) := by
    intro y hy
    cases y using OnePoint.rec with
    | infty => exact (hinf hy.2).elim
    | coe z =>
      have hz : complexPlaneCoordinates.symm z ∈ planeSphere ⁻¹' (G ∩ π ⁻¹' S) := by
        change (complexPlaneCoordinates (complexPlaneCoordinates.symm z) : Sphere) ∈ G ∩ π ⁻¹' S
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy
      have hopen := (hG.inter (hS.preimage hπ)).preimage continuous_planeSphere
      exact (sphereFromPlaneFunction_continuousAt_coe
        (hr.continuousAt (hopen.mem_nhds hz))).continuousWithinAt
  have hRcont : ContinuousOn R (U ∩ S) := by
    let q : ↥(U ∩ S) → G := fun x => e.symm ⟨x.val, x.property.1⟩
    have hq : Continuous q := e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun x => x.property.1)
    have hqs (x : ↥(U ∩ S)) : π (q x).val ∈ S := by
      have hx : π (q x).val = x.val := (he (q x)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨x.val, x.property.1⟩))
      rw [hx]
      exact x.property.2
    have hc := hphysical.comp_continuous (continuous_subtype_val.comp hq)
      (fun x => ⟨(q x).property, hqs x⟩)
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hc using 1
    funext x
    exact dif_pos x.property
  have hb (x : Sphere) : |R x| ≤ dustSmoothingTolerance id Uᶜ δ x := by
    by_cases hx : x ∈ U ∩ S
    · obtain ⟨z, hz, hez⟩ := quotient_neighborhood_chart_covers e π he hinf x hx
      let p := complexPlaneCoordinates.symm z
      have hp : p ∈ planeSphere ⁻¹' (G ∩ π ⁻¹' S) := by
        change (complexPlaneCoordinates (complexPlaneCoordinates.symm z) : Sphere) ∈ G ∩ π ⁻¹' S
        simpa only [ContinuousLinearEquiv.apply_symm_apply, mem_preimage, mem_inter_iff] using hz
      have hpq : π (planeSphere p) = x := by
        simpa only [p, planeSphere, ContinuousLinearEquiv.apply_symm_apply] using hez
      rw [← hpq, hplane p hp]
      exact hbound p hp
    · simp only [R, dif_neg hx, abs_zero]
      exact div_nonneg (le_min hδ.1 infDist_nonneg) (by norm_num)
  refine ⟨R, hRcont, hplane, hb, ?_, ?_⟩
  · intro x
    exact (hb x).trans ((dustSmoothingTolerance_le_half id Uᶜ δ x).trans (by linarith [hδ.2]))
  · intro x hx
    exact tendsto_zero_of_abs_le_tolerance
      (dustSmoothingTolerance_tendsto_zero id Uᶜ hx hδ.1 tendsto_id)
      (Eventually.of_forall hb)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OpenMeanCorrection ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_open_mean_circle_correction
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U S : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hU : IsOpen U) (hS : IsOpen S)
    (y₀ : Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : G, (e y).val = π y.val) (hinf : π OnePoint.infty ∉ S)
    (hne : Uᶜ.Nonempty)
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
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    let Ω : TopologicalSpace.Opens EuclideanPlane :=
      ⟨planeSphere ⁻¹' (G ∩ π ⁻¹' S), (hG.inter (hS.preimage hπ)).preimage continuous_planeSphere⟩
    ∃ (w : EuclideanPlane → UnitAddCircle) (R : Sphere → ℝ),
      FiniteTransfer.SmoothCircleOn w Ω ∧ ContinuousOn R (U ∩ S) ∧
      (∀ x, |R x| ≤ dustSmoothingTolerance id Uᶜ δ x) ∧
      (∀ x, |R x| ≤ 1) ∧
      (∀ x ∈ Uᶜ, Tendsto R (𝓝 x) (𝓝 0)) ∧
      (∀ p ∈ Ω, w p = diskMeanCircle hsch K hKS (η.map hf.aemeasurable)
        (F (π (planeSphere p))) + (R (π (planeSphere p)) : UnitAddCircle)) ∧
      ∀ i : Fin 2,
        MemLp (fun x => FiniteTransfer.circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict Ω) ∧
        eLpNorm (fun x => FiniteTransfer.circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict Ω) ≤ ε +
          eLpNorm (fun x : EuclideanPlane => (sliceChartDensity B g ⟨x 0, x 1⟩).toReal)
            2 (volume.restrict Ω) := by
  let D : TopologicalSpace.Opens ℂ :=
    ⟨((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S,
      (hG.preimage OnePoint.continuous_coe).inter
        (hS.preimage (hπ.comp OnePoint.continuous_coe))⟩
  have hqU (z : ℂ) (hz : z ∈ D) : π (z : Sphere) ∈ U := by
    rw [← he ⟨(z : Sphere), hz.1⟩]
    exact (e ⟨(z : Sphere), hz.1⟩).property
  have hQinj : InjOn (fun z : ℂ => F (π (z : Sphere))) D := by
    intro z hz t ht heq
    have hqt := hinj hz.2 ht.2 heq
    have het : e ⟨(z : Sphere), hz.1⟩ = e ⟨(t : Sphere), ht.1⟩ :=
      Subtype.ext ((he ⟨(z : Sphere), hz.1⟩).trans
        (hqt.trans (he ⟨(t : Sphere), ht.1⟩).symm))
    exact OnePoint.coe_injective (congrArg Subtype.val (e.injective het))
  let τ := dustSmoothingTolerance (π ∘ planeSphere) Uᶜ δ
  have hτ : Continuous τ := continuous_dustSmoothingTolerance
    (hπ.comp continuous_planeSphere) Uᶜ δ
  have hτpos : ∀ p ∈ complexPlaneCoordinates ⁻¹' D, 0 < τ p := by
    intro p hp
    apply dustSmoothingTolerance_pos (π ∘ planeSphere) hU.isClosed_compl hne hδ
    exact fun hn => hn (hqU (complexPlaneCoordinates p) hp)
  obtain ⟨w, r, hw, hr, hwr, hrtol, hgrad⟩ := open_physical_mean_circle_smoothing
    hsch hsep hcoarea e hU y₀ π hπ he A hA η hfinite g hg hocc henergy
    K hK hKS F f hf hmap D (fun _ hz => hz.1) B hB
    (fun z hz => h0 _ hz.2) (fun z hz => h1 _ hz.2)
    (fun γ => (hF γ).mono (union_subset_union Subset.rfl (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2))) hQinj (fun z hz => hmiss _ ⟨hqU z hz, hz.2⟩)
    τ hτ.continuousOn hτpos hε
  change ContinuousOn r (planeSphere ⁻¹' (G ∩ π ⁻¹' S)) at hr
  change ∀ p ∈ planeSphere ⁻¹' (G ∩ π ⁻¹' S),
    |r p| ≤ dustSmoothingTolerance (π ∘ planeSphere) Uᶜ δ p at hrtol
  obtain ⟨R, hRc, hRp, hRb, hR1, hRlim⟩ := exists_local_plane_correction e hG hS π hπ he
    hinf δ ⟨hδ.le, hδ1⟩ r hr hrtol
  refine ⟨w, R, hw, hRc, hRb, hR1, hRlim, ?_, hgrad⟩
  intro p hp
  rw [hRp p hp]
  exact hwr p
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanPeriodData ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public structure SmoothMeanPeriodData
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    (G U S M : Set Sphere) (b : Sphere) (π : Sphere → Sphere) where
  Index : Type
  countableIndex : Countable Index
  patch : Index → Set Sphere
  angle : Index → ℝ
  bound : Index → ℝ
  branch : Index → Sphere → ℝ
  error : Sphere → ℝ
  physical : ℂ → UnitAddCircle
  euclidean : EuclideanPlane → UnitAddCircle
  physical_eq : physical = euclidean ∘ complexPlaneCoordinates.symm
  cover : S ⊆ ⋃ i, patch i
  patch_open : ∀ i, IsOpen (patch i)
  patch_closure : ∀ i, closure (patch i) ⊆ S
  log_continuous : ∀ i, ContinuousOn
    (fun x => logarithmicCutChart (angle i) (F x)) (closure (patch i))
  bounded : ∀ i x, |branch i x| ≤ bound i
  continuous : ∀ i, ContinuousOn (branch i) (U ∩ patch i)
  branch_value : ∀ i x, x ∈ patch i → branch i x =
    meanGeometricIndex hsch K hKS η
      (upperHalfPlaneClamp (logarithmicCutChart (angle i) (F x))) + error x
  transition : ∀ i j x, x ∈ patch i → x ∈ patch j →
    ∃ k : ℤ, branch j =ᶠ[𝓝[U] x] fun y => branch i y + k
  closed : IsClosed (periodBandGraph U M b patch branch)
  domain_value : ∀ x ∈ U, ∀ θ : UnitAddCircle,
    (x, θ) ∈ periodBandGraph U M b patch branch ↔
      x ∈ M ∧ diskMeanCircle hsch K hKS η (F x) + (error x : UnitAddCircle) = θ
  error_continuous : ContinuousOn error (U ∩ S)
  error_bound : ∀ x, |error x| ≤ 1
  error_vanishes : ∀ x ∈ Uᶜ, Tendsto error (𝓝 x) (𝓝 0)
  physical_smooth : FiniteTransfer.SmoothCircleOn physical
    (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S)
  physical_value : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
    physical z = diskMeanCircle hsch K hKS η (F (π (z : Sphere))) +
      (error (π (z : Sphere)) : UnitAddCircle)
  physical_energy : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G ∩
    (fun z : ℂ => π (z : Sphere)) ⁻¹' S,
    ENNReal.ofReal ‖FiniteTransfer.circleFDeriv physical z‖ ^ 2) < ∞
  branch_smooth : ∀ i, ContDiffOn ℝ 1 (fun z : ℂ => branch i (π (z : Sphere)))
    (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' patch i)
  branch_energy : ∀ i, (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G ∩
    (fun z : ℂ => π (z : Sphere)) ⁻¹' patch i,
    ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => branch i (π (z : Sphere))) z‖ ^ 2) < ∞
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_smooth_mean_period_data
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U S M : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hU : IsOpen U)
    (hS : IsOpen S) (hM : IsClosed M) (b : Sphere) (hbS : b ∉ S) (hbU : b ∉ U)
    (hMS : M \ {b} ⊆ S) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (hinf : π OnePoint.infty ∉ S)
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
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π,
      (∀ x, |Q.error x| ≤ dustSmoothingTolerance id Uᶜ δ x) ∧
      ∀ i : Fin 2,
        MemLp (fun x => FiniteTransfer.circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
          2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))) ∧
        eLpNorm (fun x => FiniteTransfer.circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
          2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))) ≤ ε +
          eLpNorm (fun x : EuclideanPlane => (sliceChartDensity B g ⟨x 0, x 1⟩).toReal)
            2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))) := by
  obtain ⟨w, R, hw, hRc, hRtol, hRb, hRlim, hwp, hwgrad⟩ := exists_open_mean_circle_correction
    hsch hsep hcoarea e hG hU hS y₀ π hπ he hinf ⟨b, hbU⟩ A hA η hfinite
    g hg hocc henergy K hK hKS F f hf hmap B hB h0 h1 hF hinj hmiss δ hδ hδ1 hε
  have hmissK : ∀ x ∈ U ∩ S, ∀ᵐ γ : K ∂((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K),
      F x ∉ range γ.val := by
    intro x hx
    exact mapped_arc_point_avoidance A K η F f hf hmap x
      (fun γ => (hF γ).mono (union_subset_union Subset.rfl (singleton_subset_iff.mpr hx.2)))
      (hmiss x hx)
  obtain ⟨I, hI, V, a, C, u, hcover, hV, hlog, hbound, hcont, hu, htrans, hclosed, hdomain⟩ :=
    exists_perturbed_mean_period_graph hsch hsep K hK hKS (η.map hf.aemeasurable) F S U M hS hU hM
      b hbS hbU hMS h0 h1 hmissK R hRc hRb
  let Ω : Set EuclideanPlane := planeSphere ⁻¹' (G ∩ π ⁻¹' S)
  have hΩ : IsOpen Ω := (hG.inter (hS.preimage hπ)).preimage continuous_planeSphere
  obtain ⟨hwc, hwE⟩ := smooth_circle_complex_energy_finite hΩ w hw (fun i => (hwgrad i).1)
  let v := w ∘ complexPlaneCoordinates.symm
  have hv (z : ℂ) (hzG : (z : Sphere) ∈ G) (hzS : π (z : Sphere) ∈ S) :
      v z = diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F (π (z : Sphere))) +
        (R (π (z : Sphere)) : UnitAddCircle) := by
    have hplane : planeSphere (complexPlaneCoordinates.symm z) = (z : Sphere) :=
      congrArg ((↑) : ℂ → Sphere) (complexPlaneCoordinates.apply_symm_apply z)
    have hp : complexPlaneCoordinates.symm z ∈ Ω := by
      change planeSphere (complexPlaneCoordinates.symm z) ∈ G ∩ π ⁻¹' S
      rw [hplane]
      exact ⟨hzG, hzS⟩
    simpa only [v, Function.comp_apply, hplane] using hwp _ hp
  have hDom : complexPlaneCoordinates.symm ⁻¹' Ω =
      ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S := by
    ext z
    change planeSphere (complexPlaneCoordinates.symm z) ∈ G ∩ π ⁻¹' S ↔ _
    have hp : planeSphere (complexPlaneCoordinates.symm z) = (z : Sphere) :=
      congrArg ((↑) : ℂ → Sphere) (complexPlaneCoordinates.apply_symm_apply z)
    rw [hp]
    rfl
  rw [hDom] at hwc hwE
  have hve : (∫⁻ z in ((↑) : ℂ → Sphere) ⁻¹' G ∩
      (fun z : ℂ => π (z : Sphere)) ⁻¹' S,
      ENNReal.ofReal ‖FiniteTransfer.circleFDeriv v z‖ ^ 2) < ∞ := hwE
  have hvs : FiniteTransfer.SmoothCircleOn v
      (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S) := hwc
  have hproj (i : I) (z : ℂ) (hzG : (z : Sphere) ∈ G) (hzV : π (z : Sphere) ∈ V i) :
      (u i (π (z : Sphere)) : UnitAddCircle) = v z := by
    have hzS := (hV i).2 (subset_closure hzV)
    have hp : diskRayProjection
        (upperHalfPlaneClamp (logarithmicCutChart (a i) (F (π (z : Sphere))))).val =
        F (π (z : Sphere)) := by
      rw [upperHalfPlaneClamp_val (logarithmicCutChart_nonneg (a i) (h1 _ hzS))]
      exact logarithmicCutChart_projection (a i) (h0 _ hzS)
    rw [hu i _ hzV, AddCircle.coe_add, hv z hzG hzS]
    congr 1
    have hm := (diskMeanCircle_projection hsch hsep K hK hKS (η.map hf.aemeasurable)
      (upperHalfPlaneClamp (logarithmicCutChart (a i) (F (π (z : Sphere)))))).symm
    rw [hp] at hm
    exact hm
  have hbranches (i : I) := period_branch_physical_energy e hG (hV i).1
    (fun x hx => (hV i).2 (subset_closure hx)) π hπ he (u i) (hcont i) v hvs (hproj i) hve
  exact ⟨{
    Index := I, countableIndex := hI, patch := V, angle := a, bound := C,
    branch := u, error := R, physical := v, euclidean := w, physical_eq := rfl, cover := hcover,
    patch_open := fun i => (hV i).1, patch_closure := fun i => (hV i).2,
    log_continuous := hlog, bounded := hbound, continuous := hcont,
    branch_value := hu, transition := htrans, closed := hclosed, domain_value := hdomain,
    error_continuous := hRc, error_bound := hRb, error_vanishes := hRlim, physical_smooth := hvs,
    physical_value := hv, physical_energy := hve,
    branch_smooth := fun i => (hbranches i).1, branch_energy := fun i => (hbranches i).2 },
    hRtol, hwgrad⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PeriodWeightedCoarea ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem SmoothMeanPeriodData.ae_finite_weighted_levels
    (hcoarea : WeightedPlanarScalarCoarea)
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} (hG : IsOpen G) (hS : IsOpen S)
    {b : Sphere} (hbU : b ∉ U) (hMS : M \ {b} ⊆ S)
    {π : Sphere → Sphere} (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hg2 : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ p in G ∩ π ⁻¹' {x | (x, θ) ∈ periodBandGraph U M b Q.patch Q.branch},
        g p ∂(μH[1] : Measure Sphere)) < ∞ := by
  let D := ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S
  have hD : IsOpen D := (hG.preimage OnePoint.continuous_coe).inter
    (hS.preimage (hπ.comp OnePoint.continuous_coe))
  apply ae_finite_spherical_circle_weighted_levels hcoarea hD Q.physical_smooth
    Q.physical_energy _ _ g hg hg2
  intro θ z hz
  have hzU := hPU z hz.1
  have hv := (Q.domain_value (π (z : Sphere)) hzU θ).mp hz.2
  have hzS : π (z : Sphere) ∈ S := hMS ⟨hv.1, fun h => hbU (h ▸ hzU)⟩
  refine ⟨⟨hz.1, hzS⟩, ?_⟩
  change Q.physical z = θ
  rw [Q.physical_value z hz.1 hzS]
  exact hv.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorLevelFamily ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public structure PriorLevelFamily (G : Set Sphere) (π : Sphere → Sphere) where
  graph : ℕ → Set (Sphere × UnitAddCircle)
  closed : ∀ i, IsClosed (graph i)
  weighted : ∀ (i : ℕ) (g : Sphere → ℝ≥0∞), Measurable g →
    (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞ →
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ p in G ∩ π ⁻¹' {x | (x, θ) ∈ graph i}, g p ∂(μH[1] : Measure Sphere)) < ∞
 theorem PriorLevelFamily.length
    {G : Set Sphere} {π : Sphere → Sphere} (P : PriorLevelFamily G π) (i : ℕ) :
    ∀ᵐ θ : UnitAddCircle ∂volume,
      (μH[1] : Measure Sphere) (G ∩ π ⁻¹' {x | (x, θ) ∈ P.graph i}) < ∞ := by
  simpa only [lintegral_one, Measure.restrict_apply_univ] using
    P.weighted i (fun _ => 1) measurable_const (by simp)
variable [MeasurableSpace C(PathTime, Sphere)]
 public def PriorLevelFamily.ofReal (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere)
    (he : ∀ y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (Q : ℕ → PhysicalRealCoordinate d π) : PriorLevelFamily d.physicalDomain π where
  graph i := circleBandGraph d.quotientDomain (Q i).quotient
  closed i := (isCompact_circleBandGraph (fun x _ => by
    rw [abs_of_nonneg ((Q i).quotient_unit x).1]
    exact ((Q i).quotient_unit x).2)).isClosed
  weighted i := physicalRealCoordinate_ae_finite_weighted_levels hcoarea d hU hG π he (Q i)
 public def PriorLevelFamily.ofMeans
    (hcoarea : WeightedPlanarScalarCoarea) (hsch : PlanarSchoenflies)
    {G U : Set Sphere} (hG : IsOpen G) {π : Sphere → Sphere} (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (K : ℕ → Set C(PathTime, ℂ)) (hKS : ∀ i, K i ⊆ diskTerminalArcSet)
    (η : ∀ i, ProbabilityMeasure (K i)) (F : ℕ → C(Sphere, ℂ))
    (S M : ℕ → Set Sphere) (hS : ∀ i, IsOpen (S i)) (b : ℕ → Sphere)
    (hbU : ∀ i, b i ∉ U) (hMS : ∀ i, M i \ {b i} ⊆ S i)
    (Q : ∀ i, SmoothMeanPeriodData hsch (K i) (hKS i) (η i) (F i) G U (S i) (M i) (b i) π) :
    PriorLevelFamily G π where
  graph i := periodBandGraph U (M i) (b i) (Q i).patch (Q i).branch
  closed i := (Q i).closed
  weighted i := (Q i).ae_finite_weighted_levels hcoarea hsch (K i) (hKS i) (η i) (F i)
    hG (hS i) (hbU i) (hMS i) hπ hPU
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedGridSelection ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_grid_for_masked_wedge_cost
    {X P S : Type*} [MeasurableSpace X] [Fintype P] [Countable S]
    {μ : Measure X} [SFinite μ] {n : ℕ}
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (M : Fin n → Set X) (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hc : Measurable c)
    (hx : ∀ i, Measurable (x i)) (hχ : Measurable χ)
    (hu2 : ∀ i, MemLp (u i) 2 (μ.restrict (M i))) (hc2 : MemLp c 2 μ)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (Q : ℕ → (Fin n → ℝ) → Prop)
    (hQ : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, Q N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hsmall : (∑ p, ∫ z in M (pairs p).1 ∩ M (pairs p).2,
      |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ) < η / 4) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < ρ ∧ Q N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) pairs a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) pairs a b θ).ncard : ℝ) < η ∧
      ∃ᶠ k in atTop, maskedStaircaseCost μ pairs M u c x χ (reciprocalGridStep N)
        (staircaseWidth (reciprocalGridStep N) k) θ < η := by
  let W : ℕ → ℕ → (Fin n → ℝ) → ℝ := fun N k =>
    maskedStaircaseCost μ pairs M u c x χ (reciprocalGridStep N)
      (staircaseWidth (reciprocalGridStep N) k)
  have hestimate N k := integrable_maskedStaircaseCost_and_mean_le pairs hpairs
    M u c x χ hu hc hx hχ hu2 hc2 (reciprocalGridStep_pos N)
    (staircaseWidth_pos (reciprocalGridStep_pos N) k)
    (staircaseWidth_lt (reciprocalGridStep_pos N) k) hχ0 hχ1
  have hlimit := ((reciprocalGridStep_tendsto_zero.mul_const
    (∑ p, ∫ z in M (pairs p).1 ∩ M (pairs p).2,
      |planarWedge (u (pairs p).1 z) (c z)| +
        |planarWedge (c z) (u (pairs p).2 z)| ∂μ)).const_add
      (∑ p, ∫ z in M (pairs p).1 ∩ M (pairs p).2,
        |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ))
  simp only [zero_mul, add_zero] at hlimit
  have hmean : ∀ᶠ N in atTop, ∀ k, (∫ θ, W N k θ ∂reciprocalGridLaw n N) < η / 4 := by
    filter_upwards [hlimit.eventually_lt_const hsmall] with N hN k
    exact (hestimate N k).2.trans_lt hN
  exact exists_grid_with_finite_terminals_and_good_widths F hF pairs hpairs a b
    hwidth hwidth2 W Q hη hρ (fun N k => (hestimate N k).1)
    (fun N k => Filter.Eventually.of_forall
      (maskedStaircaseCost_nonneg μ pairs M u c x χ _ _)) hQ hmean
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCircleCost ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem masked_circle_cutoff_wedges_integrable_and_eq_cost
    {n : ℕ} {G K : Set (ℝ × ℝ)} (hG : IsOpen G) (hK : MeasurableSet K)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, MeasurableSet (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (χ : (ℝ × ℝ) → ℝ)
    (hf : ∀ i, SmoothCircleOn (f i) (G ∩ interior (M i)))
    (hmf : ∀ i, Measurable (f i)) (hdf : ∀ i, Measurable (circleGradient (f i)))
    (hf2 : ∀ i, MemLp (circleGradient (f i)) 2
      ((volume.restrict (G \ K)).restrict (M i)))
    (hχ : ContDiff ℝ ∞ χ) (hdχ : Measurable (planarGradient χ))
    (hχ2 : MemLp (planarGradient χ) 2 (volume.restrict (G \ K)))
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1) (θ : Fin n → ℝ) :
    IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N δ θ)) (G \ K) ∧
      (∫ z in G \ K, maskedCircleWedges M (circleCutoffFamily f χ N δ θ) z) =
        maskedStaircaseCost (volume.restrict (G \ K)) upperPair M
          (fun i => circleGradient (f i)) (planarGradient χ)
          (fun i z => circleRepresentative (f i z)) χ (reciprocalGridStep N) δ θ := by
  let μ := volume.restrict (G \ K)
  let d : UpperPairs n → (ℝ × ℝ) → ℝ := fun p z => |planarWedge
    (staircaseCovector (reciprocalGridStep N) δ (χ z) (θ (upperPair p).1)
      (circleRepresentative (f (upperPair p).1 z)) (circleGradient (f (upperPair p).1) z)
      (planarGradient χ z))
    (staircaseCovector (reciprocalGridStep N) δ (χ z) (θ (upperPair p).2)
      (circleRepresentative (f (upperPair p).2 z)) (circleGradient (f (upperPair p).2) z)
      (planarGradient χ z))|
  let e : UpperPairs n → (ℝ × ℝ) → ℝ := fun p z => |planarWedge
    ((M (upperPair p).1).indicator (circleGradient (circleCutoffFamily f χ N δ θ (upperPair p).1)) z)
    ((M (upperPair p).2).indicator (circleGradient (circleCutoffFamily f χ N δ θ (upperPair p).2)) z)|
  have hformula (z : ℝ × ℝ) (hz : z ∈ G \ K) (i : Fin n) (hzM : z ∈ M i) :
      circleGradient (circleCutoffFamily f χ N δ θ i) z =
        staircaseCovector (reciprocalGridStep N) δ (χ z) (θ i)
          (circleRepresentative (f i z)) (circleGradient (f i) z) (planarGradient χ z) := by
    have hzi : z ∈ interior (M i) :=
      (mem_interior_iff_notMem_frontier hzM).mpr (fun hb => hz.2 (hboundary i hb))
    exact circleGradient_reciprocal_cutoff
      ((hf i).continuousOn.continuousAt ((hG.inter isOpen_interior).mem_nhds ⟨hz.1, hzi⟩))
      (hf i z ⟨hz.1, hzi⟩ _ (circleCut_ne (f i) z)) hχ.contDiffAt
      (Filter.Eventually.of_forall (coe_circleBranch (f i) (circleCut (f i) z)))
      N hδ hδh (θ i)
  have heq (p : UpperPairs n) : e p =ᵐ[μ] (M (upperPair p).1 ∩ M (upperPair p).2).indicator (d p) := by
    filter_upwards [ae_restrict_mem (hG.measurableSet.diff hK)] with z hz
    dsimp only [e]
    rw [abs_wedge_indicators]
    by_cases hm : z ∈ M (upperPair p).1 ∩ M (upperPair p).2
    · simp only [indicator_of_mem hm]
      rw [hformula z hz _ hm.1, hformula z hz _ hm.2]
    · simp only [indicator_of_notMem hm]
  have hi (p : UpperPairs n) : Integrable (d p)
      (μ.restrict (M (upperPair p).1 ∩ M (upperPair p).2)) := by
    apply integrable_staircase_pair_at_shifts_of_memLp _ _ _ _ _ _
      (hdf _) (hdf _) hdχ (measurable_circleRepresentative.comp (hmf _))
      (measurable_circleRepresentative.comp (hmf _)) hχ.continuous.measurable
      ((hf2 _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      ((hf2 _).mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
      (hχ2.mono_measure Measure.restrict_le_self)
      (reciprocalGridStep_pos N) hδ hδh hχ0 hχ1
  have hei (p : UpperPairs n) : Integrable (e p) μ :=
    ((integrable_indicator_iff ((hM _).inter (hM _))).2 (hi p)).congr (heq p).symm
  refine ⟨integrable_finsetSum _ (fun p _ => hei p), ?_⟩
  change (∫ z, ∑ p, e p z ∂μ) = ∑ p, ∫ z, d p z ∂μ.restrict (M (upperPair p).1 ∩ M (upperPair p).2)
  rw [integral_finsetSum _ (fun p _ => hei p)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_congr_ae (heq p), integral_indicator ((hM _).inter (hM _))]
theorem exists_grid_for_actual_masked_circle_wedges
    {n : ℕ} {S : Type*} [Countable S] {G K : Set (ℝ × ℝ)}
    (hG : IsOpen G) (hK : MeasurableSet K)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, MeasurableSet (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (χ : (ℝ × ℝ) → ℝ)
    (hf : ∀ i, SmoothCircleOn (f i) (G ∩ interior (M i)))
    (hmf : ∀ i, Measurable (f i)) (hdf : ∀ i, Measurable (circleGradient (f i)))
    (hf2 : ∀ i, MemLp (circleGradient (f i)) 2
      ((volume.restrict (G \ K)).restrict (M i)))
    (hχ : ContDiff ℝ ∞ χ) (hdχ : Measurable (planarGradient χ))
    (hχ2 : MemLp (planarGradient χ) 2 (volume.restrict (G \ K)))
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (P : ℕ → (Fin n → ℝ) → Prop) (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hsmall : (∑ p : UpperPairs n, ∫ z in M (upperPair p).1 ∩ M (upperPair p).2,
      |planarWedge (circleGradient (f (upperPair p).1) z)
        (circleGradient (f (upperPair p).2) z)| ∂volume.restrict (G \ K)) < η / 4) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < ρ ∧ P N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ)) (G \ K)) ∧
      ∃ᶠ k in atTop, (∫ z in G \ K, maskedCircleWedges M (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ) z) < η := by
  obtain ⟨N, θ, hN, hPθ, hfin, hcard, hgood⟩ :=
    exists_grid_for_masked_wedge_cost upperPair upperPair_ne M
      (fun i => circleGradient (f i)) (planarGradient χ)
      (fun i z => circleRepresentative (f i z)) χ hdf hdχ
      (fun i => measurable_circleRepresentative.comp (hmf i)) hχ.continuous.measurable
      hf2 hχ2 hχ0 hχ1 F hF a b hwidth hwidth2 P hP hη hρ hsmall
  have hcost (k : ℕ) := masked_circle_cutoff_wedges_integrable_and_eq_cost hG hK M hM hboundary
    f χ hf hmf hdf hf2 hχ hdχ hχ2 N (staircaseWidth_pos (reciprocalGridStep_pos N) k)
      (staircaseWidth_lt (reciprocalGridStep_pos N) k) hχ0 hχ1 θ
  refine ⟨N, θ, hN, hPθ, hfin, hcard, fun k => (hcost k).1, ?_⟩
  exact hgood.mono (fun k hk => (hcost k).2.trans_lt hk)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCorePreparation ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem integrable_maskedCircleWedges_of_memLp
    {μ : Measure (ℝ × ℝ)} {n : ℕ}
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, MeasurableSet (M i))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, MemLp (circleGradient (f i)) 2 (μ.restrict (M i))) :
    Integrable (maskedCircleWedges M f) μ := by
  have hi (i : Fin n) : MemLp ((M i).indicator (circleGradient (f i))) 2 μ :=
    (memLp_indicator_iff_restrict (hM i)).mpr (hf i)
  exact integrable_finsetSum univ (fun p _ =>
    integrable_abs_planarWedge_of_memLp (hi (upperPair p).1) (hi (upperPair p).2))
theorem maskedCircleWedges_nonneg
    {n : ℕ} (M : Fin n → Set (ℝ × ℝ))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (z : ℝ × ℝ) :
    0 ≤ maskedCircleWedges M f z :=
  sum_nonneg (fun _ _ => abs_nonneg _)
theorem exists_regular_masked_core_and_cutoff
    (hsard : SmoothPlanarSard) {G K₀ : Set (ℝ × ℝ)}
    (hG : IsOpen G) (hGc : IsCompact Gᶜ) (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ G)
    {n : ℕ} (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, MeasurableSet (M i))
    (hboundaryG : ∀ i, frontier (M i) ⊆ G)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, MemLp (circleGradient (f i)) 2 ((volume.restrict G).restrict (M i)))
    {η : ℝ} (hη : 0 < η) :
    ∃ (ψ : (ℝ × ℝ) → ℝ) (t : ℝ) (K : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ t ∈ Set.Ioo 0 1 ∧
      (∀ z, ψ z = t → fderiv ℝ ψ z ≠ 0) ∧ K = {z | ψ z ≤ t} ∧
      IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧ IsCompact (closure Kᶜ) ∧
      (∀ i, frontier (M i) ⊆ interior K) ∧
      (∫ z in G \ K, maskedCircleWedges M f z) < η ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ∈ Set.Icc 0 1) ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧ (∀ᶠ z in 𝓝ˢ Gᶜ, χ z = 1) ∧
      MemLp (planarGradient χ) 2 volume := by
  let A := K₀ ∪ ⋃ i, frontier (M i)
  have hA : IsClosed A := hK₀.union (isClosed_iUnion_of_finite fun _ => isClosed_frontier)
  have hAG : A ⊆ G := union_subset hK₀G (iUnion_subset hboundaryG)
  obtain ⟨ψ, t, K, hψ, hψc, ht, hreg, hKeq, hK, hAK, hKG, hKc, htail⟩ :=
    exists_regular_core_small_tail hsard hG hGc hA hAG
      (integrable_maskedCircleWedges_of_memLp M hM f hf) (maskedCircleWedges_nonneg M f) hη
  obtain ⟨χ, hχ, hχc, hχrange, hχzero, hχone, hχ2⟩ :=
    exists_cutoff_near_complement hGc hK hKG
  refine ⟨ψ, t, K, χ, hψ, hψc, ht, hreg, hKeq, hK,
    subset_union_left.trans hAK, hKG, hKc, ?_, htail,
    hχ, hχc, hχrange, hχzero, hχone, hχ2⟩
  intro i
  exact (subset_iUnion_of_subset i (Subset.refl _)).trans (subset_union_right.trans hAK)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedFilledEnergy ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem IsMaskedFilledCircleFamily.integral_wedges_le_original
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K G : Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsMaskedFilledCircleFamily D Ω M v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsClosed Q) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (htail : Q ∩ closure Kᶜ ⊆ Ω) (hG : MeasurableSet G)
    (hM : ∀ i, IsClosed (M i)) (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (hcover : Q ⊆ G ∪ ⋃ i, D i)
    (hv : IntegrableOn (fun z => 2 * maskedCircleWedges M v z) (G \ K)) :
    (∫ z in Q \ K, 2 * maskedCircleWedges M F z) ≤
      ∫ z in G \ K, 2 * maskedCircleWedges M v z := by
  let S := (Q \ K) ∩ G
  have hSt : S ⊆ Q \ K := inter_subset_left
  have hSG : S ⊆ G \ K := fun z hz => ⟨hz.2, hz.1.2⟩
  have hS : MeasurableSet S := (hQ.measurableSet.diff hK.measurableSet).inter hG
  have hC : IsCompact (Q ∩ closure Kᶜ) :=
    hKc.of_isClosed_subset (hQ.inter isClosed_closure) inter_subset_right
  have hCΩ : Q ∩ closure Kᶜ ⊆ Ω \ ⋃ i, frontier (M i) := by
    intro z hz
    refine ⟨htail hz, ?_⟩
    intro hb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    have hn : z ∉ interior K := by
      simpa only [closure_compl, mem_compl_iff] using hz.2
    exact hn (hboundary i hi)
  have hcont := ((continuousOn_maskedCircleWedges_off_boundaries hΩ M hM F hF.1).const_mul 2).mono hCΩ
  have hFi : IntegrableOn (fun z => 2 * maskedCircleWedges M F z) (Q \ K) :=
    (hcont.integrableOn_compact hC).mono_set (fun z hz => ⟨hz.1, subset_closure hz.2⟩)
  have hle (z : ℝ × ℝ) : maskedCircleWedges M F z ≤ maskedCircleWedges M v z := by
    by_cases hm : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := hm
      rw [hF.masked_wedges_eq_zero hi]
      exact maskedCircleWedges_nonneg M v z
    · rw [hF.masked_wedges_eq_outside hD (not_exists.mp hm)]
  have heq : (∫ z in Q \ K, 2 * maskedCircleWedges M F z) =
      ∫ z in S, 2 * maskedCircleWedges M F z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hQ.measurableSet.diff hK.measurableSet) hSt
    intro z hz
    have hzG : z ∉ G := fun hzG => hz.2 ⟨hz.1, hzG⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((hcover hz.1.1).resolve_left hzG)
    rw [hF.masked_wedges_eq_zero hi, mul_zero]
  calc
    _ = ∫ z in S, 2 * maskedCircleWedges M F z := heq
    _ ≤ ∫ z in S, 2 * maskedCircleWedges M v z :=
      setIntegral_mono_on (hFi.mono_set hSt) (hv.mono_set hSG) hS
        (fun z _ => mul_le_mul_of_nonneg_left (hle z) (by norm_num))
    _ ≤ _ := setIntegral_mono_set hv
      (Eventually.of_forall fun z => mul_nonneg (by norm_num) (maskedCircleWedges_nonneg M v z))
      (Eventually.of_forall hSG)
theorem IsMaskedFilledCircleFamily.exists_spherical_metric_of_original_cost
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K G : Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsMaskedFilledCircleFamily D Ω M v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsClosed Q) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (htail : Q ∩ closure Kᶜ ⊆ Ω) (hG : MeasurableSet G)
    (hM : ∀ i, IsClosed (M i)) (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (hcover : Q ⊆ G ∪ ⋃ i, D i)
    (hv : IntegrableOn (fun z => 2 * maskedCircleWedges M v z) (G \ K))
    {ε : ℝ} (hε : (∫ z in G \ K, 2 * maskedCircleWedges M v z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (F i)) g z) < ε := by
  have hbudget := (hF.integral_wedges_le_original hD hΩ hQ hK hKc htail hG hM hboundary hcover hv).trans_lt hε
  exact exists_spherical_metric_for_masked_cofinite_circles hΩ hQ hK hKc htail M hM hboundary F hF.1 hbudget
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedFiniteTransfer ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_masked_circle_transfer_at_good_width
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q)
    (hG : MeasurableSet G) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (htail : Q ∩ closure Kᶜ ⊆ Ω) (hKG : K ⊆ G)
    (hcover : Q ⊆ G ∪ ⋃ i, D i) (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (v : ℝ → Fin n → (ℝ × ℝ) → UnitAddCircle)
    (u : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hu : ∀ i, MemLp (circleGradient (u i)) 2 (volume.restrict (G ∩ M i)))
    (hretain : ∀ δ, ∀ᶠ x in 𝓝ˢ K, ∀ i, v δ i x = u i x)
    {h : ℝ} (hh : 0 < h)
    (hfill : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → UnitAddCircle,
      IsMaskedFilledCircleFamily D Ω M (v δ) F)
    (hvi : ∀ k, IntegrableOn
      (fun z => 2 * maskedCircleWedges M (v (staircaseWidth h k)) z) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop,
      (∫ z in G \ K, 2 * maskedCircleWedges M (v (staircaseWidth h k)) z) < ε)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → UnitAddCircle)
      (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric),
      k₀ ≤ k ∧ IsMaskedFilledCircleFamily D Ω M (v (staircaseWidth h k)) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = u i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (F i)) g z) < ε ∧
      ∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (Q \ E) ∩ M i, fieldEnergy (circleGradient (F i)) g z) <
          (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (u i))
            (fun z => sphericalMetricFactor z • 1) z) + ε := by
  have hwidth : Tendsto (staircaseWidth h) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨staircaseWidth_tendsto_zero h,
      Filter.Eventually.of_forall (staircaseWidth_pos hh)⟩
  obtain ⟨k, hkcost, hlate, F, hF⟩ :=
    (hgood.and_eventually ((eventually_ge_atTop k₀).and (hwidth.eventually hfill))).exists
  have hcore : ∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = u i z := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro z hz
    apply eventually_all.mpr
    intro i
    have hvu := (hretain (staircaseWidth h k)).filter_mono (nhds_le_nhdsSet hz)
    filter_upwards [hF.2.eventuallyEq_outside hD (hKD z hz) i, hvu] with x hx hxu
    exact hx.trans (hxu i)
  obtain ⟨R, g, hR, hg, hPD, hmetric, hfar, hsum⟩ :=
    hF.exists_spherical_metric_of_original_cost hD hΩ hQ hK hKc htail hG hM hboundary
      hcover (hvi k) hkcost
  refine ⟨k, F, R, g, hlate, hF, hcore, hR, hg, hPD, hmetric, hfar, hsum, ?_⟩
  intro i E hE hEK
  have hsingle : (∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (F i)) g z) < ε := by
    apply lt_of_le_of_lt _ hsum
    exact single_le_sum
      (f := fun j : Fin n => ∫ z in (Q \ K) ∩ M j, fieldEnergy (circleGradient (F j)) g z)
      (fun j _ => integral_nonneg fun z => covectorEnergy_nonneg _ (hPD z)) (mem_univ i)
  exact localized_masked_circle_energy_lt hΩ hQ hG hK hKc htail hKG (hM i) (hboundary i)
    (hF.1 i) (hu i) (hcore.mono fun _ hz => hz i) hg.continuous hPD hmetric hsingle hE hEK
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ActualMaskedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem transfer_actual_masked_circle_cutoff
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G Q K : Set (ℝ × ℝ)} (hG : IsOpen G) (hQ : IsClosed Q)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    (hcover : Q ⊆ G ∪ ⋃ i, D i) (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (G ∩ interior (M l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2 (volume.restrict (G ∩ M l)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχzero : ∀ᶠ x in 𝓝ˢ K, χ x = 0)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ i l x, x ∈ O i → (u i l x : UnitAddCircle) = f l x)
    (N : ℕ) (active : I → Fin n) (θ : Fin n → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice (reciprocalGridStep N) (θ l)))
    (hvi : ∀ k, IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N
      (staircaseWidth (reciprocalGridStep N) k) θ)) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop, (∫ z in G \ K, maskedCircleWedges M
      (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < ε / 2)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → UnitAddCircle)
      (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric),
      k₀ ≤ k ∧ IsMaskedFilledCircleFamily D (G ∪ ⋃ i, D i) M
        (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = f i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (F i)) g z) < ε ∧
      ∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (Q \ E) ∩ M i, fieldEnergy (circleGradient (F i)) g z) <
          (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (f i))
            (fun z => sphericalMetricFactor z • 1) z) + ε := by
  have hfill := eventually_fill_actual_masked_circle_cutoff D hD hdisj hfrontc hfrontconn
    M f hf χ hχ O hO hDO hχone u hu hproj N active θ havoid
  have hretain (δ : ℝ) : ∀ᶠ x in 𝓝ˢ K, ∀ i, circleCutoffFamily f χ N δ θ i x = f i x := by
    filter_upwards [hχzero] with x hx i
    exact circleCutoff_eq_of_zero (f i) χ (shiftedStaircase (reciprocalGridStep N) δ (θ i)) hx
  have hcost : ∃ᶠ k in atTop, (∫ z in G \ K, 2 * maskedCircleWedges M
      (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < ε := by
    apply hgood.mono
    intro k hk
    rw [integral_const_mul]
    linarith
  exact exists_masked_circle_transfer_at_good_width D hD
    (hG.union (isOpen_iUnion hD)) hQ hG.measurableSet hK hKc
    (fun z hz => hcover hz.1) hKG hcover hKD M hM hboundary
    (fun δ => circleCutoffFamily f χ N δ θ) f hf2 hretain (reciprocalGridStep_pos N)
    hfill (fun k => (hvi k).const_mul 2) hcost k₀
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ExteriorMaskReplacement ===
section
open Set Filter Function MeasureTheory Classical
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 public def exteriorMaskReplacement (W : Set (ℝ × ℝ)) (c : UnitAddCircle)
    (f : (ℝ × ℝ) → UnitAddCircle) : (ℝ × ℝ) → UnitAddCircle :=
  W.piecewise (fun _ => c) f
 theorem exteriorMaskReplacement_eventuallyEq
    {W A : Set (ℝ × ℝ)} (hW : IsClosed W) (hWA : Disjoint W A)
    (c : UnitAddCircle) (f : (ℝ × ℝ) → UnitAddCircle) :
    exteriorMaskReplacement W c f =ᶠ[𝓝ˢ A] f := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have hxW : x ∉ W := fun h => Set.disjoint_left.mp hWA h hx
  filter_upwards [hW.isOpen_compl.mem_nhds hxW] with y hy
  exact piecewise_eq_of_notMem W _ _ hy
 theorem exteriorMaskReplacement_smooth
    {W M G : Set (ℝ × ℝ)} (hW : IsClosed W) (hWM : Disjoint W M)
    (c : UnitAddCircle) (f : (ℝ × ℝ) → UnitAddCircle)
    (hf : SmoothCircleOn f (G ∩ interior M)) :
    SmoothCircleOn (exteriorMaskReplacement W c f) (G ∩ interior M) := by
  apply smoothCircleOn_iff_local_lifts.mpr
  intro x hx
  obtain ⟨u, hu, huf⟩ := smoothCircleOn_iff_local_lifts.mp hf x hx
  exact ⟨u, hu, huf.trans ((exteriorMaskReplacement_eventuallyEq hW hWM c f).filter_mono
    (nhds_le_nhdsSet (interior_subset hx.2))).symm⟩
 theorem exteriorMaskReplacement_gradient
    {W M : Set (ℝ × ℝ)} (hW : IsClosed W) (hWM : Disjoint W M)
    (c : UnitAddCircle) (f : (ℝ × ℝ) → UnitAddCircle) {x : ℝ × ℝ} (hx : x ∈ M) :
    circleGradient (exteriorMaskReplacement W c f) x = circleGradient f x :=
  circleGradient_congr_of_eventuallyEq
    ((exteriorMaskReplacement_eventuallyEq hW hWM c f).filter_mono (nhds_le_nhdsSet hx))
 theorem exteriorMaskReplacement_memLp
    {W M G : Set (ℝ × ℝ)} (hW : IsClosed W) (hWM : Disjoint W M)
    (hG : MeasurableSet G) (hM : MeasurableSet M) (c : UnitAddCircle) (f : (ℝ × ℝ) → UnitAddCircle)
    (hf : MeasureTheory.MemLp (circleGradient f) 2 (MeasureTheory.volume.restrict (G ∩ M))) :
    MeasureTheory.MemLp (circleGradient (exteriorMaskReplacement W c f)) 2
      (MeasureTheory.volume.restrict (G ∩ M)) := by
  apply MemLp.ae_eq (hf_Lp := hf)
  filter_upwards [MeasureTheory.ae_restrict_mem₀
    ((hG.inter hM).nullMeasurableSet)] with x hx
  · exact (exteriorMaskReplacement_gradient hW hWM c f hx.2).symm
 theorem exteriorMaskReplacement_cutoff_gradient
    {W M : Set (ℝ × ℝ)} (hW : IsClosed W) (hWM : Disjoint W M)
    (c : UnitAddCircle) (f : (ℝ × ℝ) → UnitAddCircle)
    (χ : (ℝ × ℝ) → ℝ) (P : ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ M) :
    circleGradient (circleCutoff (exteriorMaskReplacement W c f) χ P) x =
      circleGradient (circleCutoff f χ P) x := by
  apply circleGradient_congr_of_eventuallyEq
  filter_upwards [(exteriorMaskReplacement_eventuallyEq hW hWM c f).filter_mono
    (nhds_le_nhdsSet hx)] with y hy
  simp only [circleCutoff, cutoffStaircase, hy]
 theorem exteriorMaskReplacement_masked_wedges
    {n : ℕ} (W M : Fin n → Set (ℝ × ℝ)) (hW : ∀ l, IsClosed (W l))
    (hWM : ∀ l, Disjoint (W l) (M l)) (c : Fin n → UnitAddCircle)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (χ : (ℝ × ℝ) → ℝ)
    (N : ℕ) (δ : ℝ) (θ : Fin n → ℝ) :
    maskedCircleWedges M (circleCutoffFamily
      (fun l => exteriorMaskReplacement (W l) (c l) (f l)) χ N δ θ) =
      maskedCircleWedges M (circleCutoffFamily f χ N δ θ) := by
  funext x
  unfold maskedCircleWedges
  apply Finset.sum_congr rfl
  intro p _
  rw [abs_wedge_indicators, abs_wedge_indicators]
  by_cases hx : x ∈ M (upperPair p).1 ∩ M (upperPair p).2
  · simp only [indicator_of_mem hx, circleCutoffFamily]
    rw [exteriorMaskReplacement_cutoff_gradient (hW _) (hWM _) _ _ _ _ hx.1,
      exteriorMaskReplacement_cutoff_gradient (hW _) (hWM _) _ _ _ _ hx.2]
  · simp only [indicator_of_notMem hx]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskBranchCollars ===
section
open Set Filter Function MeasureTheory Classical
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem exists_disjoint_closed_collars
    {I : Type*} [Finite I] (B : I → Set (ℝ × ℝ))
    (hB : ∀ i, IsCompact (B i)) (hdisj : Pairwise (Disjoint on B))
    (V : I → Set (ℝ × ℝ)) (hV : ∀ i, IsOpen (V i)) (hBV : ∀ i, B i ⊆ V i) :
    ∃ O C : I → Set (ℝ × ℝ),
      (∀ i, IsOpen (O i) ∧ B i ⊆ O i ∧ IsClosed (C i) ∧ O i ⊆ C i ∧ C i ⊆ V i) ∧
      Pairwise (Disjoint on C) := by
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (B i)) := fun i j hij =>
    disjoint_nhdsSet_nhdsSet (hB i).isClosed (hB j).isClosed (hdisj hij)
  obtain ⟨W, hW, hWd⟩ := hn.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (B i))
  have hc (i : I) : ∃ O, IsOpen O ∧ B i ⊆ O ∧ closure O ⊆ W i ∩ V i :=
    (hB i).exists_isOpen_closure_subset
      (((hW i).1.inter (hV i)).mem_nhdsSet.mpr (subset_inter (hW i).2 (hBV i)))
  choose O hOo hBO hOsub using hc
  refine ⟨O, fun i => closure (O i), fun i =>
    ⟨hOo i, hBO i, isClosed_closure, subset_closure, (hOsub i).trans inter_subset_right⟩, ?_⟩
  exact fun i j hij => (hWd hij).mono
    ((hOsub i).trans inter_subset_left) ((hOsub j).trans inter_subset_left)
 theorem midpoint_notMem_shiftedLattice {h θ : ℝ} (hh : 0 < h) :
    θ + h / 2 ∉ shiftedLattice h θ := by
  rintro ⟨k, hk⟩
  have heq : (k : ℝ) = 1 / 2 := by nlinarith
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by rw [heq]; norm_num)
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by rw [heq]; norm_num)
  omega
 theorem exists_mask_branch_collars
    {I : Type*} [Fintype I] {n : ℕ}
    (B : I → Set (ℝ × ℝ)) (hB : ∀ i, IsCompact (B i))
    (hdisj : Pairwise (Disjoint on B))
    (V : I → Set (ℝ × ℝ)) (hV : ∀ i, IsOpen (V i)) (hBV : ∀ i, B i ⊆ V i)
    {K : Set (ℝ × ℝ)} (hVK : ∀ i, Disjoint (V i) K)
    (M : Fin n → Set (ℝ × ℝ)) (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (present : I → Fin n → Prop)
    (habsent : ∀ i l, ¬present i l → Disjoint (V i) (M l))
    (v : I → Fin n → (ℝ × ℝ) → ℝ)
    (hv : ∀ i l, present i l → ContDiffOn ℝ ∞ (v i l) (V i))
    (hproj : ∀ i l, present i l → ∀ x ∈ V i, (v i l x : UnitAddCircle) = f l x)
    {h : ℝ} (hh : 0 < h) (θ : Fin n → ℝ)
    (active : I → Fin n)
    (havoid : ∀ i l, present i l → l ≠ active i →
      Disjoint (v i l '' B i) (shiftedLattice h (θ l))) :
    ∃ (O : I → Set (ℝ × ℝ)) (W : Fin n → Set (ℝ × ℝ))
      (u : I → Fin n → (ℝ × ℝ) → ℝ),
      (∀ i, IsOpen (O i) ∧ B i ⊆ O i ∧ O i ⊆ V i) ∧
      (∀ l, IsClosed (W l) ∧ Disjoint (W l) (M l) ∧ Disjoint (W l) K) ∧
      (∀ i l, ContDiffOn ℝ ∞ (u i l) (O i)) ∧
      (∀ i l x, x ∈ O i → (u i l x : UnitAddCircle) =
        exteriorMaskReplacement (W l) ((θ l + h / 2 : ℝ) : UnitAddCircle) (f l) x) ∧
      (∀ i l, l ≠ active i → Disjoint (u i l '' B i) (shiftedLattice h (θ l))) ∧
      (∀ i l, present i l → EqOn (u i l) (v i l) (O i)) := by
  obtain ⟨O, C, hC, hCd⟩ := exists_disjoint_closed_collars B hB hdisj V hV hBV
  let W : Fin n → Set (ℝ × ℝ) := fun l => ⋃ i : {i // ¬present i l}, C i
  let u : I → Fin n → (ℝ × ℝ) → ℝ := fun i l =>
    if present i l then v i l else fun _ => θ l + h / 2
  have hWM (l : Fin n) : Disjoint (W l) (M l) := by
    apply Set.disjoint_left.mpr
    rintro x hx hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (habsent i l i.property) ((hC i).2.2.2.2 hi) hm
  have hWK (l : Fin n) : Disjoint (W l) K := by
    apply Set.disjoint_left.mpr
    rintro x hx hk
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hVK i) ((hC i).2.2.2.2 hi) hk
  have hpW (i : I) (l : Fin n) (hi : present i l) {x} (hx : x ∈ O i) : x ∉ W l := by
    intro hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    have hne : i ≠ j.val := fun heq => j.property (heq ▸ hi)
    exact Set.disjoint_left.mp (hCd hne) ((hC i).2.2.2.1 hx) hj
  refine ⟨O, W, u, fun i => ⟨(hC i).1, (hC i).2.1,
    ((hC i).2.2.2.1).trans (hC i).2.2.2.2⟩,
    fun l => ⟨isClosed_iUnion_of_finite fun i => (hC i).2.2.1, hWM l, hWK l⟩, ?_, ?_, ?_, ?_⟩
  · intro i l
    by_cases hi : present i l
    · simpa only [u, if_pos hi] using (hv i l hi).mono
        (((hC i).2.2.2.1).trans (hC i).2.2.2.2)
    · simp only [u, if_neg hi]
      exact contDiffOn_const
  · intro i l x hx
    by_cases hi : present i l
    · rw [show u i l x = v i l x by simp only [u, if_pos hi]]
      rw [exteriorMaskReplacement, piecewise_eq_of_notMem _ _ _ (hpW i l hi hx)]
      exact hproj i l hi x (((hC i).2.2.2.1).trans (hC i).2.2.2.2 hx)
    · have hxW : x ∈ W l := mem_iUnion.mpr ⟨⟨i, hi⟩, (hC i).2.2.2.1 hx⟩
      simp only [u, if_neg hi, exteriorMaskReplacement, piecewise_eq_of_mem _ _ _ hxW]
  · intro i l hla
    by_cases hi : present i l
    · simpa only [u, if_pos hi] using havoid i l hi hla
    · apply Set.disjoint_left.mpr
      rintro r ⟨x, _, rfl⟩ hr
      exact midpoint_notMem_shiftedLattice hh (by simpa only [u, if_neg hi] using hr)
  · intro i l hi x _
    simp only [u, if_pos hi]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalMaskedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_actual_masked_transfer
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {J : Type*} [Finite J] (T : J → ℂ ≃ₜ ℂ)
    (hTdisj : Pairwise (Disjoint on fun j => closure (jordanInterior (T j))))
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G K : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (hcover : realChartDomain (completedRegion T) ⊆ G ∪ ⋃ i, D i)
    (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (G ∩ interior (M l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2 (volume.restrict (G ∩ M l)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχzero : ∀ᶠ x in 𝓝ˢ K, χ x = 0)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ i l x, x ∈ O i → (u i l x : UnitAddCircle) = f l x)
    (N : ℕ) (active : I → Fin n) (θ : Fin n → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice (reciprocalGridStep N) (θ l)))
    (hvi : ∀ k, IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N
      (staircaseWidth (reciprocalGridStep N) k) θ)) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop, (∫ z in G \ K, maskedCircleWedges M
      (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < ε / 2)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → UnitAddCircle)
      (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric)
      (V : Set Sphere) (φ φi : Sphere → Sphere),
      k₀ ≤ k ∧ IsMaskedFilledCircleFamily D (G ∪ ⋃ i, D i) M
        (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = f i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (realChartDomain (completedRegion T) \ K) ∩ M i,
        fieldEnergy (circleGradient (F i)) g z) < ε ∧
      (∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (realChartDomain (completedRegion T) \ E) ∩ M i,
          fieldEnergy (circleGradient (F i)) g z) <
        (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (f i))
          (fun z => sphericalMetricFactor z • 1) z) + ε) ∧
      IsCircleDomain V ∧ IsSmoothSphereEquivalence φ φi (openCompletedRegion T) V ∧
      IsConformalOn φ (sphericalCore K) ∧ IsPrincipalNormalized φ ∧
      (∀ l, IsOpen (sphereRealMap φ '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        SmoothCircleOn (F l ∘ sphereRealMap φi)
          (sphereRealMap φ '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        (∀ x ∈ realChartDomain (openCompletedRegion T) ∩ interior (M l),
          ((F l ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] F l)) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s →
        s ⊆ realChartDomain (openCompletedRegion T) ∩ interior (M l) →
        (∫ y in sphereRealMap φ '' s,
          fieldEnergy (circleGradient (F l ∘ sphereRealMap φi)) (fun _ => 1) y) =
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) := by
  obtain ⟨k, F, R, g, hlate, hfill, hretain, hR, hg, hPD, hcore, hfar, htail, hlocal⟩ :=
    transfer_actual_masked_circle_cutoff D hD hdisj hfrontc hfrontconn hG
      (isClosed_real_completedRegion T) hK hKc hKG hcover hKD M hM hboundary f hf hf2
      χ hχ hχzero O hO hDO hχone u hu hproj N active θ havoid hvi hgood k₀
  obtain ⟨V, φ, φi, hV, heq, hconf, hnorm, hcoordinates, henergy⟩ :=
    finite_metric_model_with_masked_fillings hcompact hfinite T hTdisj hKQ hcover
      g hg hPD ⟨R, hR, hfar⟩ hcore hfill
  exact ⟨k, F, R, g, V, φ, φi, hlate, hfill, hretain, hR, hg, hPD, hcore, hfar,
    htail, hlocal, hV, heq, hconf, hnorm, hcoordinates, henergy⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalAbsentMaskedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_absent_masked_transfer
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {J : Type*} [Finite J] (T : J → ℂ ≃ₜ ℂ)
    (hTdisj : Pairwise (Disjoint on fun j => closure (jordanInterior (T j))))
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G K : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (hcover : realChartDomain (completedRegion T) ⊆ G ∪ ⋃ i, D i)
    (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (G ∩ interior (M l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2 (volume.restrict (G ∩ M l)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχzero : ∀ᶠ x in 𝓝ˢ K, χ x = 0)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (hOK : ∀ i, Disjoint (O i) K)
    (present : I → Fin n → Prop)
    (habsent : ∀ i l, ¬present i l → Disjoint (O i) (M l))
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ i l, present i l → ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ i l, present i l → ∀ x, x ∈ O i → (u i l x : UnitAddCircle) = f l x)
    (N : ℕ) (active : I → Fin n) (θ : Fin n → ℝ)
    (havoid : ∀ i l, present i l → l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice (reciprocalGridStep N) (θ l)))
    (hvi : ∀ k, IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N
      (staircaseWidth (reciprocalGridStep N) k) θ)) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop, (∫ z in G \ K, maskedCircleWedges M
      (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < ε / 2)
    (k₀ : ℕ) :
    ∃ f₀ : Fin n → (ℝ × ℝ) → UnitAddCircle,
      (∀ l, f₀ l =ᶠ[𝓝ˢ (M l)] f l) ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ l, f₀ l z = f l z) ∧
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → UnitAddCircle)
      (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric)
      (V : Set Sphere) (φ φi : Sphere → Sphere),
      k₀ ≤ k ∧ IsMaskedFilledCircleFamily D (G ∪ ⋃ i, D i) M
        (circleCutoffFamily f₀ χ N (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = f i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (realChartDomain (completedRegion T) \ K) ∩ M i,
        fieldEnergy (circleGradient (F i)) g z) < ε ∧
      (∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (realChartDomain (completedRegion T) \ E) ∩ M i,
          fieldEnergy (circleGradient (F i)) g z) <
        (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (f i))
          (fun z => sphericalMetricFactor z • 1) z) + ε) ∧
      IsCircleDomain V ∧ IsSmoothSphereEquivalence φ φi (openCompletedRegion T) V ∧
      IsConformalOn φ (sphericalCore K) ∧ IsPrincipalNormalized φ ∧
      (∀ l, IsOpen (sphereRealMap φ '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        SmoothCircleOn (F l ∘ sphereRealMap φi)
          (sphereRealMap φ '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        (∀ x ∈ realChartDomain (openCompletedRegion T) ∩ interior (M l),
          ((F l ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] F l)) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s →
        s ⊆ realChartDomain (openCompletedRegion T) ∩ interior (M l) →
        (∫ y in sphereRealMap φ '' s,
          fieldEnergy (circleGradient (F l ∘ sphereRealMap φi)) (fun _ => 1) y) =
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) := by
  classical
  have hBd : Pairwise (Disjoint on fun i => frontier (D i)) :=
    fun i j hij => (hdisj hij).mono frontier_subset_closure frontier_subset_closure
  obtain ⟨V, W, v, hV, hW, hv, hvproj, hvavoid, _⟩ := exists_mask_branch_collars
    (fun i => frontier (D i)) hfrontc hBd O hO hDO hOK M f present habsent u hu hproj
      (reciprocalGridStep_pos N) θ active havoid
  let f₀ : Fin n → (ℝ × ℝ) → UnitAddCircle := fun l =>
    exteriorMaskReplacement (W l) ((θ l + reciprocalGridStep N / 2 : ℝ) : UnitAddCircle) (f l)
  have heqM (l : Fin n) : f₀ l =ᶠ[𝓝ˢ (M l)] f l :=
    exteriorMaskReplacement_eventuallyEq (hW l).1 (hW l).2.1 _ _
  have heqK : ∀ᶠ z in 𝓝ˢ K, ∀ l, f₀ l z = f l z :=
    eventually_all.mpr fun l =>
      exteriorMaskReplacement_eventuallyEq (hW l).1 (hW l).2.2 _ _
  have hgrad (l : Fin n) (z : ℝ × ℝ) (hz : z ∈ M l) :
      circleGradient (f₀ l) z = circleGradient (f l) z :=
    exteriorMaskReplacement_gradient (hW l).1 (hW l).2.1 _ _ hz
  have hcost (k : ℕ) : maskedCircleWedges M
      (circleCutoffFamily f₀ χ N (staircaseWidth (reciprocalGridStep N) k) θ) =
      maskedCircleWedges M (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ) :=
    exteriorMaskReplacement_masked_wedges W M (fun l => (hW l).1)
      (fun l => (hW l).2.1) _ f χ N _ θ
  obtain ⟨k, F, R, g, V₀, φ, φi, hlate, hfill, hretain, hR, hg, hPD, hcore, hfar,
      htail, hlocal, hV₀, heq, hconf, hnorm, hcoordinates, henergy⟩ :=
    principal_actual_masked_transfer hcompact hfinite T hTdisj D hD hdisj hfrontc hfrontconn
      hG hK hKc hKG hKQ hcover hKD M hM hboundary f₀
      (fun l => exteriorMaskReplacement_smooth (hW l).1 (hW l).2.1 _ _ (hf l))
      (fun l => exteriorMaskReplacement_memLp (hW l).1 (hW l).2.1
        hG.measurableSet (hM l).measurableSet _ _ (hf2 l))
      χ hχ hχzero V (fun i => (hV i).1) (fun i => (hV i).2.1)
      (fun i z hz => hχone i z ((hV i).2.2 hz)) v hv hvproj N active θ hvavoid
      (fun k => by rw [hcost k]; exact hvi k)
      (hgood.mono fun k hk => by rw [hcost k]; exact hk) k₀
  refine ⟨f₀, heqM, heqK, k, F, R, g, V₀, φ, φi, hlate, hfill, ?_, hR, hg, hPD,
    hcore, hfar, htail, ?_, hV₀, heq, hconf, hnorm, hcoordinates, henergy⟩
  · filter_upwards [hretain, heqK] with z hz he l
    exact (hz l).trans (he l)
  · intro l E hE hEK
    have hi := hlocal l E hE hEK
    have he : (∫ z in (G \ E) ∩ M l, fieldEnergy (circleGradient (f₀ l))
        (fun z => sphericalMetricFactor z • 1) z) =
        ∫ z in (G \ E) ∩ M l, fieldEnergy (circleGradient (f l))
          (fun z => sphericalMetricFactor z • 1) z := by
      apply setIntegral_congr_fun ((hG.measurableSet.diff hE).inter (hM l).measurableSet)
      intro z hz
      simp only [fieldEnergy, hgrad l z hz.2]
    rwa [he] at hi
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactBandNeighborhood ===
section
open Set
open scoped Topology
namespace CircleDomainRigidity
theorem exists_open_compact_band_range
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set (X × ℝ)} (hK : IsCompact K) {x : X} {W : Set ℝ}
    (hW : IsOpen W) (hfiber : ∀ t, (x, t) ∈ K → t ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ t, (y, t) ∈ K → t ∈ W := by
  let F := Prod.fst '' (K ∩ Prod.snd ⁻¹' Wᶜ)
  have hF : IsClosed F :=
    ((hK.inter_right (hW.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  refine ⟨Fᶜ, hF.isOpen_compl, ?_, ?_⟩
  · rintro ⟨⟨y, t⟩, ⟨ht, hnot⟩, hy⟩
    change y = x at hy
    subst y
    exact hnot (hfiber t ht)
  · intro y hy t ht
    by_contra hnot
    exact hy ⟨(y, t), ⟨ht, hnot⟩, rfl⟩
theorem exists_narrow_real_band_neighborhood
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M)
    {x : X} {a : ℝ}
    (htrace : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) → t = a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
        t ∈ Ioo (a - ε) (a + ε) := by
  apply exists_open_compact_band_range
    (isCompact_intervalFiberHull (isCompact_clusterGraph hM)) isOpen_Ioo
  intro t ht
  rw [htrace t ht]
  constructor <;> linarith
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CountableBandNeighborhoods ===
section
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem countable_narrow_real_band_cover
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X]
    {D F W : Set X} {f a : X → ℝ} {M : ℝ}
    (hM : ∀ z ∈ D, |f z| ≤ M) (hW : IsOpen W) (hFW : F ⊆ W)
    (htrace : ∀ x ∈ F, ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) → t = a x) :
    ∃ (S : Set X) (V : X → Set X), S ⊆ F ∧ S.Countable ∧
      F ⊆ ⋃ x ∈ S, V x ∧ ∀ x ∈ S,
        IsOpen (V x) ∧ x ∈ V x ∧ V x ⊆ W ∧
        ∀ y ∈ V x, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
          t ∈ Ico (a x - 1 / 2) (a x - 1 / 2 + 1) := by
  have hn : ∀ x ∈ F, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ y ∈ V, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
        t ∈ Ico (a x - 1 / 2) (a x - 1 / 2 + 1) := by
    intro x hx
    obtain ⟨V, hV, hxV, hv⟩ := exists_narrow_real_band_neighborhood hM (htrace x hx)
      (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hFW hx⟩, inter_subset_right, ?_⟩
    intro y hy t ht
    have hb := hv y hy.1 t ht
    constructor <;> linarith [hb.1, hb.2]
  have hchoice : ∀ x, ∃ V : Set X, x ∈ F → IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ y ∈ V, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
        t ∈ Ico (a x - 1 / 2) (a x - 1 / 2 + 1) := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨V, hV⟩ := hn x hx
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose V hV using hchoice
  obtain ⟨S, hSF, hSc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := F) (f := V) (fun x hx => mem_nhdsWithin_of_mem_nhds ((hV x hx).1.mem_nhds (hV x hx).2.1))
  exact ⟨S, V, hSF, hSc, hcover, fun x hx => hV x (hSF hx)⟩
theorem circle_null_image_of_countable_local_traces
    {X I : Type*} [Countable I] (F : Set X) (w : X → UnitAddCircle)
    (V : I → Set X) (v : I → X → ℝ)
    (hcover : F ⊆ ⋃ i, V i)
    (hbranch : ∀ i x, x ∈ F ∩ V i → (v i x : UnitAddCircle) = w x)
    (hnull : ∀ i, volume (v i '' (F ∩ V i)) = 0) :
    volume (w '' F) = 0 := by
  have hs : w '' F ⊆ ⋃ i, ((↑) : ℝ → UnitAddCircle) '' (v i '' (F ∩ V i)) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, v i x, ⟨x, ⟨hx, hi⟩, rfl⟩, hbranch i x ⟨hx, hi⟩⟩
  exact measure_mono_null hs (measure_iUnion_null fun i => volume_addCircle_image_eq_zero (hnull i))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FreeBandNeighborhoods ===
section
open Set Filter
open scoped Topology
namespace CircleDomainRigidity
theorem real_band_fiber_eq_trace_of_zero_width
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [FirstCountableTopology X] {D : Set X} {f : X → ℝ} {M : ℝ}
    (hM : ∀ z ∈ D, |f z| ≤ M) {x : X} (hx : x ∈ closure D)
    (hwidth : limsup f (𝓝[D] x) - liminf f (𝓝[D] x) ≤ 0) :
    ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) ↔ t = realBoundaryTrace D f x := by
  have he := intervalFiberHull_clusterGraph_eq_boundary_band hM hx
  obtain ⟨t, ht⟩ := clusterGraph_fiber_nonempty_of_mem_closure hM hx
  have hh := subset_intervalFiberHull (clusterGraph D f) ht
  have hi : liminf f (𝓝[D] x) ≤ limsup f (𝓝[D] x) := by
    have hmem : t ∈ Icc (liminf f (𝓝[D] x)) (limsup f (𝓝[D] x)) := he ▸ hh
    exact hmem.1.trans hmem.2
  have heq : limsup f (𝓝[D] x) = liminf f (𝓝[D] x) := by linarith
  intro t
  change t ∈ {t | (x, t) ∈ intervalFiberHull (clusterGraph D f)} ↔ _
  rw [he, heq, Icc_self]
  rfl
theorem exists_narrow_real_band_neighborhood_closure
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D W : Set X} {f : X → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |f z| ≤ M)
    {x : X} {a : ℝ} (hW : IsOpen W) (hxW : x ∈ W)
    (htrace : ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) → t = a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ W ∧
      ∀ y ∈ V, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
        t ∈ Ioo (a - ε) (a + ε) := by
  obtain ⟨V, hV, hxV, hv⟩ := exists_narrow_real_band_neighborhood hM htrace hε
  obtain ⟨Q, hQ, hxQ, hQV⟩ := normal_exists_closure_subset
    (isClosed_singleton : IsClosed ({x} : Set X)) (hV.inter hW)
      (singleton_subset_iff.mpr ⟨hxV, hxW⟩)
  refine ⟨Q, hQ, hxQ (mem_singleton x), hQV.trans inter_subset_right, ?_⟩
  intro y hy t ht
  exact hv y (hQV (subset_closure hy)).1 t ht
theorem countable_narrow_real_band_cover_closure
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X]
    {D F W : Set X} {f a : X → ℝ} {M : ℝ}
    (hM : ∀ z ∈ D, |f z| ≤ M) (hW : IsOpen W) (hFW : F ⊆ W)
    (htrace : ∀ x ∈ F, ∀ t, (x, t) ∈ intervalFiberHull (clusterGraph D f) → t = a x) :
    ∃ (S : Set X) (V : X → Set X), S ⊆ F ∧ S.Countable ∧
      F ⊆ ⋃ x ∈ S, V x ∧ ∀ x ∈ S,
        IsOpen (V x) ∧ x ∈ V x ∧ closure (V x) ⊆ W ∧
        ∀ y ∈ V x, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
          t ∈ Ico (a x - 1 / 2) (a x - 1 / 2 + 1) := by
  have hn : ∀ x ∈ F, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ W ∧
      ∀ y ∈ V, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
        t ∈ Ico (a x - 1 / 2) (a x - 1 / 2 + 1) := by
    intro x hx
    obtain ⟨V, hV, hxV, hVW, hv⟩ := exists_narrow_real_band_neighborhood_closure
      hM hW (hFW hx) (htrace x hx) (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨V, hV, hxV, hVW, ?_⟩
    intro y hy t ht
    have hb := hv y hy t ht
    constructor <;> linarith [hb.1, hb.2]
  have hc : ∀ x, ∃ V : Set X, x ∈ F → IsOpen V ∧ x ∈ V ∧ closure V ⊆ W ∧
      ∀ y ∈ V, ∀ t, (y, t) ∈ intervalFiberHull (clusterGraph D f) →
        t ∈ Ico (a x - 1 / 2) (a x - 1 / 2 + 1) := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨V, hV⟩ := hn x hx
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose V hV using hc
  obtain ⟨S, hSF, hSc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := F) (f := V) (fun x hx =>
      mem_nhdsWithin_of_mem_nhds ((hV x hx).1.mem_nhds (hV x hx).2.1))
  exact ⟨S, V, hSF, hSc, hcover, fun x hx => hV x (hSF hx)⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PeriodBandBudget ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem periodBandGraph_incidence_le_budget {ι : Type*}
    (D M : Set Sphere) (hdense : Dense D) (b : Sphere)
    (V : ι → Set Sphere) (hmiss : ∀ i, b ∉ V i) (hcover : M \ {b} ⊆ ⋃ i, V i)
    (f : ι → Sphere → ℝ) (bound : ι → ℝ)
    (hbound : ∀ i x, x ∈ D → |f i x| ≤ bound i)
    (hcompat : ∀ i j x, x ∈ V i → x ∈ V j → ∀ θ,
      (x, θ) ∈ circleBandGraph D (f i) ↔ (x, θ) ∈ circleBandGraph D (f j))
    (m : Sphere → ℝ≥0∞) (hb : 1 ≤ m b)
    (hband : ∀ i x, x ∈ M ∩ V i → ENNReal.ofReal
      (limsup (f i) (𝓝[D] x) - liminf (f i) (𝓝[D] x)) ≤ m x) (x : Sphere) :
    volume {θ | (x, θ) ∈ periodBandGraph D M b V f} ≤ m x := by
  by_cases hxM : x ∈ M
  · by_cases hxb : x = b
    · subst x
      exact (measure_mono (subset_univ _)).trans (by simpa [AddCircle.measure_univ] using hb)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hxM, hxb⟩)
      rw [periodBandGraph_fiber_on_patch D M b V f hmiss hcompat hxM hi]
      exact (volume_circleBandGraph_incidence_le_budget (hbound i)
        (by rw [hdense.closure_eq]; trivial) le_rfl).trans (hband i x ⟨hxM, hi⟩)
  · have hempty : {θ | (x, θ) ∈ periodBandGraph D M b V f} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun θ hθ => hxM hθ.1
    rw [hempty, measure_empty]
    exact bot_le
theorem periodBandGraph_unique_of_zero_band {ι : Type*}
    (D M : Set Sphere) (hdense : Dense D) (b : Sphere)
    (V : ι → Set Sphere) (hmiss : ∀ i, b ∉ V i) (hcover : M \ {b} ⊆ ⋃ i, V i)
    (f : ι → Sphere → ℝ) (bound : ι → ℝ)
    (hbound : ∀ i x, x ∈ D → |f i x| ≤ bound i)
    (hcompat : ∀ i j x, x ∈ V i → x ∈ V j → ∀ θ,
      (x, θ) ∈ circleBandGraph D (f i) ↔ (x, θ) ∈ circleBandGraph D (f j))
    {x : Sphere} (hxb : x ≠ b)
    (hband : ∀ i, x ∈ M ∩ V i → limsup (f i) (𝓝[D] x) - liminf (f i) (𝓝[D] x) ≤ 0)
    {s t : UnitAddCircle} (hs : (x, s) ∈ periodBandGraph D M b V f)
    (ht : (x, t) ∈ periodBandGraph D M b V f) : s = t := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hs.1, hxb⟩)
  have hxcl : x ∈ closure D := by rw [hdense.closure_eq]; trivial
  have htrace := real_band_fiber_eq_trace_of_zero_width (hbound i) hxcl (hband i ⟨hs.1, hi⟩)
  have hs' := (periodBandGraph_on_patch D M b V f hmiss hcompat hi s).mp hs
  have ht' := (periodBandGraph_on_patch D M b V f hmiss hcompat hi t).mp ht
  have heq (θ : UnitAddCircle) (hθ : (x, θ) ∈ circleBandGraph D (f i)) :
      (realBoundaryTrace D (f i) x : UnitAddCircle) = θ := by
    obtain ⟨⟨y, r⟩, hr, he⟩ := hθ
    have hy : y = x := congrArg Prod.fst he
    subst y
    have hrEq := (htrace r).mp hr
    simpa only [hrEq] using congrArg Prod.snd he
  exact (heq s hs'.2).symm.trans (heq t ht'.2)
end CircleDomainRigidity
end
-- === MOD: OAI.Analysis.CircleDomains.Selection.PerturbedMeanBands ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem perturbed_mapped_mean_bands
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (x : X) (hF : ∀ γ : A, InjOn F (range γ.val ∪ {x}))
    {Y : Type*} [TopologicalSpace Y] (S : Set Y) (s : Y) (hs : s ∈ closure S)
    (L : Y → ClosedUpperHalfPlane) (hL : ContinuousWithinAt L S s)
    (hz : 0 < (L s).val.im) (hproj : diskRayProjection (L s).val = F x)
    (v : Y → ℝ)
    (herr : Tendsto (fun y => v y - meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L y))
      (𝓝[S] s) (𝓝 0)) :
    (liminf v (𝓝[S] s) =
      liminf (fun y => meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L y)) (𝓝[S] s)) ∧
    (limsup v (𝓝[S] s) =
      limsup (fun y => meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L y)) (𝓝[S] s)) ∧
    limsup v (𝓝[S] s) - liminf v (𝓝[S] s) ≤
      (η : Measure A).real {γ | x ∈ range γ.val} := by
  let : NeBot (𝓝[S] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
  let u : Y → ℝ := fun y => meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L y)
  let C := ((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K).real
    {γ | diskRayProjection (L s).val ∈ range γ.val}
  have hbase := meanGeometricIndex_oscillation_le_hit hsch hsep K hK hKS (η.map hf.aemeasurable)
    (L s) hz zero_lt_one
  have hnear : ∀ᶠ y in 𝓝[S] s, |u y - u s| < C + 1 :=
    (hL.prodMk_nhds tendsto_const_nhds).eventually hbase
  have hlo : IsBoundedUnder (· ≥ ·) (𝓝[S] s) u :=
    isBoundedUnder_of_eventually_ge (hnear.mono fun y hy => by
      have hh := (abs_lt.mp hy).1
      exact (show u s - C - 1 ≤ u y by linarith))
  have hhi : IsBoundedUnder (· ≤ ·) (𝓝[S] s) u :=
    isBoundedUnder_of_eventually_le (hnear.mono fun y hy => by
      have hh := (abs_lt.mp hy).2
      exact (show u y ≤ u s + C + 1 by linarith))
  have heq := bounded_bands_eq_of_sub_tendsto_zero hlo hhi herr
  refine ⟨heq.1, heq.2, ?_⟩
  rw [heq.1, heq.2]
  exact mapped_meanGeometricIndex_band_width hsch hsep A K hK hKS η F f hf hmap
    x hF S s hs L hL hz hproj
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MeanPeriodBudget ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem logarithmicCutChart_im_pos (a : ℝ) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    0 < (logarithmicCutChart a z).im := by
  have hlog := Real.log_neg (norm_pos_iff.mpr h0) h1
  simpa only [logarithmicCutChart, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, add_zero, zero_add] using neg_pos.mpr hlog
variable [MeasurableSpace C(PathTime, Sphere)]
theorem mean_period_graph_incidence_le_hit
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (U M S : Set Sphere) (hU : IsOpen U) (hdense : Dense U) (b : Sphere)
    (h0 : ∀ x ∈ S, F x ≠ 0)
    (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ x ∈ M \ (U ∪ {b}), ∀ γ : A, InjOn F (range γ.val ∪ {x}))
    {I : Type*} (V : I → Set Sphere) (hV : ∀ i, IsOpen (V i))
    (hVS : ∀ i, closure (V i) ⊆ S) (hbV : ∀ i, b ∉ V i)
    (hcover : M \ {b} ⊆ ⋃ i, V i)
    (a B : I → ℝ) (u : I → Sphere → ℝ)
    (hbound : ∀ i x, x ∈ U → |u i x| ≤ B i)
    (hcont : ∀ i, ContinuousOn (u i) (U ∩ V i))
    (hlog : ∀ i, ContinuousOn (fun x => logarithmicCutChart (a i) (F x)) (closure (V i)))
    (htrans : ∀ i j x, x ∈ V i → x ∈ V j →
      ∃ k : ℤ, u j =ᶠ[𝓝[U] x] fun y => u i y + k)
    (error : Sphere → ℝ) (herror : ∀ x ∈ M \ U, Tendsto error (𝓝[U] x) (𝓝 0))
    (hu : ∀ i x, x ∈ V i → u i x =
      meanGeometricIndex hsch K hKS (η.map hf.aemeasurable)
        (upperHalfPlaneClamp (logarithmicCutChart (a i) (F x))) + error x)
    (x : Sphere) :
    volume {θ | (x, θ) ∈ periodBandGraph U M b V u} ≤
      if x = b then 1 else (η : Measure A) {γ | x ∈ range γ.val} := by
  classical
  apply periodBandGraph_incidence_le_budget U M hdense b V hbV hcover u B hbound
  · intro i j y hi hj θ
    obtain ⟨k, hk⟩ := htrans i j y hi hj
    exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hk) θ).symm
  · simp only [ite_true]
    exact le_rfl
  · intro i y hy
    have hyb : y ≠ b := fun he => hbV i (he ▸ hy.2)
    simp only [hyb, ite_false]
    let : NeBot (𝓝[U] y) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [hdense.closure_eq]; trivial)
    by_cases hyU : y ∈ U
    · have ht : Tendsto (u i) (𝓝[U] y) (𝓝 (u i y)) :=
        ((hcont i).continuousAt ((hU.inter (hV i)).mem_nhds ⟨hyU, hy.2⟩)).continuousWithinAt
      rw [ht.limsup_eq, ht.liminf_eq, sub_self, ENNReal.ofReal_zero]
      exact bot_le
    · have hyS : y ∈ S := hVS i (subset_closure hy.2)
      let L : Sphere → ClosedUpperHalfPlane := fun z =>
        upperHalfPlaneClamp (logarithmicCutChart (a i) (F z))
      have hLC : ContinuousAt L y := continuous_upperHalfPlaneClamp.continuousAt.comp
        ((hlog i).continuousAt (mem_of_superset ((hV i).mem_nhds hy.2) subset_closure))
      have him : 0 < (logarithmicCutChart (a i) (F y)).im :=
        logarithmicCutChart_im_pos (a i) (h0 y hyS) (h1 y ⟨hy.1, hyU⟩)
      have hLv : (L y).val = logarithmicCutChart (a i) (F y) :=
        upperHalfPlaneClamp_val him.le
      have hproj : diskRayProjection (L y).val = F y := by
        rw [hLv]
        exact logarithmicCutChart_projection (a i) (h0 y hyS)
      have heq : (fun z => u i z - meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L z))
          =ᶠ[𝓝[U] y] error := by
        filter_upwards [nhdsWithin_le_nhds ((hV i).mem_nhds hy.2)] with z hz
        rw [hu i z hz]
        exact add_sub_cancel_left _ _
      have herr := (herror y ⟨hy.1, hyU⟩).congr' heq.symm
      have hbnd := (perturbed_mapped_mean_bands hsch hsep A K hK hKS η F f hf hmap y
        (hF y ⟨hy.1, fun h => h.elim hyU hyb⟩) U y
        (by rw [hdense.closure_eq]; trivial) L hLC.continuousWithinAt
        (by simpa only [hLv] using him) hproj (u i) herr).2.2
      apply (ENNReal.ofReal_le_ofReal hbnd).trans
      rw [ofReal_measureReal]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedLevelCompatibility ===
section
open Set Function
namespace CircleDomainRigidity
theorem freeComponentFailure_inter_eq_of_support
    {X T J Λ : Type*} [TopologicalSpace X]
    (Free S : Set X) (Rnew : Set (X × T)) (R : Λ → Set (X × T)) (labels : J → Λ)
    (hs : ∀ x ∈ Free, ∀ t, (x, t) ∈ Rnew → x ∈ S) :
    freeComponentFailure (Free ∩ S) Rnew R labels =
      freeComponentFailure Free Rnew R labels := by
  apply Subset.antisymm
  · rintro p ⟨⟨x, q⟩, h, rfl⟩
    exact ⟨(x, q), ⟨h.1.1, h.2⟩, rfl⟩
  · rintro p ⟨⟨x, q⟩, h, rfl⟩
    exact ⟨(x, q), ⟨⟨h.1, hs x h.1 q.1 h.2.1⟩, h.2⟩, rfl⟩
theorem freeComponentFailure_periodBandGraph_eq
    {I J Λ : Type*} (D M Free S : Set Sphere) (b : Sphere) (hb : b ∉ Free)
    (hMS : M \ {b} ⊆ S) (V : I → Set Sphere) (f : I → Sphere → ℝ)
    (R : Λ → Set (Sphere × UnitAddCircle)) (labels : J → Λ) :
    freeComponentFailure (Free ∩ S) (periodBandGraph D M b V f) R labels =
      freeComponentFailure Free (periodBandGraph D M b V f) R labels := by
  apply freeComponentFailure_inter_eq_of_support
  intro x hx θ hθ
  exact hMS ⟨hθ.1, fun he => hb (he ▸ hx)⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PerturbedMeanFreeTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem tendsto_perturbed_mean_at_avoided_point
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) {X : Type*} [TopologicalSpace X]
    (D : Set X) (x : X) (L : X → ClosedUpperHalfPlane)
    (hL : ContinuousWithinAt L D x)
    (hmiss : ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (L x).val ∉ range γ.val)
    (u R : X → ℝ) (hR : Tendsto R (𝓝[D] x) (𝓝 0))
    (hu : u =ᶠ[𝓝[D] x] fun y => meanGeometricIndex hsch K hKS η (L y) + R y) :
    Tendsto u (𝓝[D] x) (𝓝 (meanGeometricIndex hsch K hKS η (L x))) := by
  have hmean := (continuousAt_meanGeometricIndex hsch hsep K hK hKS η (L x) hmiss).tendsto.comp hL
  have hsum := hmean.add hR
  simp only [add_zero] at hsum
  exact Tendsto.congr' hu.symm hsum
theorem perturbed_mean_band_at_avoided_point
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [CompactSpace X] [T2Space X]
    (D : Set X) (x : X) (hx : x ∈ closure D) (L : X → ClosedUpperHalfPlane)
    (hL : ContinuousWithinAt L D x)
    (hmiss : ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (L x).val ∉ range γ.val)
    (u R : X → ℝ) (hR : Tendsto R (𝓝[D] x) (𝓝 0))
    (hu : u =ᶠ[𝓝[D] x] fun y => meanGeometricIndex hsch K hKS η (L y) + R y)
    {B : ℝ} (hbound : ∀ y ∈ D, |u y| ≤ B) (θ : UnitAddCircle) :
    (x, θ) ∈ circleBandGraph D u ↔
      diskMeanCircle hsch K hKS η (diskRayProjection (L x).val) = θ := by
  rw [circleBandGraph_of_trace hbound hx
    (tendsto_perturbed_mean_at_avoided_point hsch hsep K hK hKS η D x L hL hmiss u R hR hu)]
  rw [diskMeanCircle_projection hsch hsep K hK hKS η]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanPeriodFreeValues ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem period_graph_mean_free_value
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    (D M S Free : Set Sphere) (hdense : Dense D) (b : Sphere) (hb : b ∉ Free)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hmiss : ∀ x ∈ Free ∩ S, ∀ᵐ γ : K ∂(η : Measure K), F x ∉ range γ.val)
    {I : Type*} (V : I → Set Sphere) (hV : ∀ i, IsOpen (V i))
    (hVS : ∀ i, closure (V i) ⊆ S) (hbV : ∀ i, b ∉ V i)
    (hcover : M \ {b} ⊆ ⋃ i, V i)
    (a B : I → ℝ) (f : I → Sphere → ℝ)
    (hbound : ∀ i x, x ∈ D → |f i x| ≤ B i)
    (hlog : ∀ i, ContinuousOn (fun x => logarithmicCutChart (a i) (F x)) (closure (V i)))
    (htrans : ∀ i j x, x ∈ V i → x ∈ V j →
      ∃ k : ℤ, f j =ᶠ[𝓝[D] x] fun y => f i y + k)
    (R : Sphere → ℝ) (hR : ∀ x ∈ Free, Tendsto R (𝓝[D] x) (𝓝 0))
    (hf : ∀ i x, x ∈ V i → f i x =
      meanGeometricIndex hsch K hKS η (upperHalfPlaneClamp (logarithmicCutChart (a i) (F x))) + R x)
    (x : Sphere) (hx : x ∈ Free) (θ : UnitAddCircle) :
    (x, θ) ∈ periodBandGraph D M b V f ↔
      x ∈ M ∧ diskMeanCircle hsch K hKS η (F x) = θ := by
  by_cases hxM : x ∈ M
  · have hxb : x ≠ b := fun he => hb (he ▸ hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hxM, hxb⟩)
    have hcompat : ∀ i j x, x ∈ V i → x ∈ V j → ∀ θ,
        (x, θ) ∈ circleBandGraph D (f i) ↔ (x, θ) ∈ circleBandGraph D (f j) := by
      intro i j x hxi hxj θ
      obtain ⟨k, hk⟩ := htrans i j x hxi hxj
      exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hk) θ).symm
    rw [periodBandGraph_on_patch D M b V f hbV hcompat hi θ]
    have hxS : x ∈ S := hVS i (subset_closure hi)
    let L : Sphere → ClosedUpperHalfPlane := fun y =>
      upperHalfPlaneClamp (logarithmicCutChart (a i) (F y))
    have hLC : ContinuousAt L x := continuous_upperHalfPlaneClamp.continuousAt.comp
      ((hlog i).continuousAt (mem_of_superset ((hV i).mem_nhds hi) subset_closure))
    have hproj : diskRayProjection (L x).val = F x := by
      dsimp only [L]
      rw [upperHalfPlaneClamp_val (logarithmicCutChart_nonneg (a i) (h1 x hxS))]
      exact logarithmicCutChart_projection (a i) (h0 x hxS)
    have havoid : ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (L x).val ∉ range γ.val := by
      simpa only [hproj] using hmiss x ⟨hx, hxS⟩
    have heq : f i =ᶠ[𝓝[D] x] fun y => meanGeometricIndex hsch K hKS η (L y) + R y := by
      filter_upwards [nhdsWithin_le_nhds ((hV i).mem_nhds hi)] with y hy
      exact hf i y hy
    have hbnd := perturbed_mean_band_at_avoided_point hsch hsep K hK hKS η D x
      (by rw [hdense.closure_eq]; trivial) L hLC.continuousWithinAt havoid
      (f i) R (hR x hx) heq (hbound i) θ
    rw [hproj] at hbnd
    rw [hbnd]
  · constructor
    · exact fun h => (hxM h.1).elim
    · exact fun h => (hxM h.1).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteLevelAssembly ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem pathImageCount_lt_top_iff (H : Set X) (γ : C(PathTime, X)) :
    pathImageCount H γ < ∞ ↔ (range γ ∩ H).Finite := by
  have he : pathImageCount H γ = ((range γ ∩ H).encard : ℝ≥0∞) := by
    rw [pathImageCount, ← ENNReal.tsum_set_one]
    rw [tsum_subtype (range γ ∩ H) (fun _ : X => (1 : ℝ≥0∞))]
    simp only [Set.indicator]
  rw [he]
  constructor
  · intro h
    by_contra hn
    have hi : (range γ ∩ H).Infinite := hn
    rw [hi.encard_eq] at h
    exact (not_lt_of_ge le_rfl) h
  · intro h
    exact_mod_cast h.encard_lt_top
theorem pathImageCount_le_of_cover (H A B : Set X) (γ : C(PathTime, X))
    (hcover : ∀ x ∈ range γ ∩ H, x ∈ A ∪ B) :
    pathImageCount H γ ≤ pathImageCount A γ + pathImageCount B γ := by
  rw [pathImageCount, pathImageCount, pathImageCount, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ range γ ∩ H
  · rcases hcover x hx with ha | hb
    · simp only [if_pos hx, if_pos (show x ∈ range γ ∩ A from ⟨hx.1, ha⟩)]
      exact le_self_add
    · simp only [if_pos hx, if_pos (show x ∈ range γ ∩ B from ⟨hx.1, hb⟩)]
      exact le_add_self
  · simp only [if_neg hx]
    exact bot_le
theorem pathImageCount_mono_target {A B : Set X} (hAB : A ⊆ B) (γ : C(PathTime, X)) :
    pathImageCount A γ ≤ pathImageCount B γ := by
  unfold pathImageCount
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ range γ ∩ A
  · simp only [hx, show x ∈ range γ ∩ B from ⟨hx.1, hAB hx.2⟩, ite_true, le_refl]
  · simp only [hx, ite_false, zero_le]
theorem pathImageCount_level_le_of_no_free_hits
    (U Flags H : Set X) (γ : C(PathTime, X))
    (hfree : ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), x ∈ H) :
    pathImageCount H γ ≤ pathImageCount (U ∩ H) γ + pathImageCount (Flags ∩ H) γ := by
  apply pathImageCount_le_of_cover
  intro x hx
  by_cases hu : x ∈ U
  · exact Or.inl ⟨hu, hx.2⟩
  · by_cases hf : x ∈ Flags
    · exact Or.inr ⟨hf, hx.2⟩
    · exact (hfree ⟨x, ⟨hx.1, hu, hf⟩, hx.2⟩).elim
theorem finite_level_of_no_free_hits
    (U Flags H : Set X) (γ : C(PathTime, X))
    (hfree : ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), x ∈ H)
    (hU : pathImageCount (U ∩ H) γ < ∞)
    (hFlags : pathImageCount (Flags ∩ H) γ < ∞) :
    (range γ ∩ H).Finite :=
  (pathImageCount_lt_top_iff H γ).mp
    ((pathImageCount_level_le_of_no_free_hits U Flags H γ hfree).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hU, hFlags⟩))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteFreeCount ===
section
open Set Function
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem pathImageCount_eq_encard (H : Set X) (γ : C(PathTime, X)) :
    pathImageCount H γ = ((range γ ∩ H).encard : ℝ≥0∞) := by
  rw [pathImageCount, ← ENNReal.tsum_set_one,
    tsum_subtype (range γ ∩ H) (fun _ : X => (1 : ℝ≥0∞))]
  simp only [Set.indicator]
theorem pathImageCount_union_of_disjoint {A B : Set X} (hAB : Disjoint A B)
    (γ : C(PathTime, X)) :
    pathImageCount (A ∪ B) γ = pathImageCount A γ + pathImageCount B γ := by
  rw [pathImageCount, pathImageCount, pathImageCount, ← ENNReal.tsum_add]
  apply tsum_congr
  intro x
  have hh : ¬ (x ∈ A ∧ x ∈ B) := fun h => disjoint_left.mp hAB h.1 h.2
  by_cases hr : x ∈ range γ <;> by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp_all only [mem_inter_iff, mem_union, ite_true, ite_false, and_true, and_false,
      or_true, or_false, add_zero, zero_add,
      not_true_eq_false, not_false_eq_true, and_self]
theorem no_free_hits_of_finite_count_le
    (U Flags H : Set X) (hdisj : Disjoint U Flags) (γ : C(PathTime, X))
    (hfinite : pathImageCount H γ < ∞)
    (hcount : pathImageCount H γ ≤ pathImageCount (U ∩ H) γ + pathImageCount (Flags ∩ H) γ) :
    ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), x ∈ H := by
  let A := range γ ∩ H
  let B := range γ ∩ ((U ∩ H) ∪ (Flags ∩ H))
  have hA : A.Finite := (pathImageCount_lt_top_iff H γ).mp hfinite
  have hBA : B ⊆ A := by
    rintro x ⟨hx, h | h⟩ <;> exact ⟨hx, h.2⟩
  have hbcount : pathImageCount H γ ≤ pathImageCount ((U ∩ H) ∪ (Flags ∩ H)) γ := by
    rw [pathImageCount_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    exact hcount
  have hcard : A.encard ≤ B.encard := by
    rw [pathImageCount_eq_encard, pathImageCount_eq_encard] at hbcount
    exact_mod_cast hbcount
  have heq : B = A := hA.eq_of_subset_of_encard_le' hBA hcard
  rintro ⟨x, ⟨hx, hu, hf⟩, hxH⟩
  have hxB : x ∈ B := heq.symm ▸ (show x ∈ A from ⟨hx, hxH⟩)
  rcases hxB.2 with h | h
  · exact hu h.1
  · exact hf h.1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FiniteTupleLevelLaws ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem pathImageCount_iUnion_le_sum {n : ℕ} (H : Fin n → Set X)
    (γ : C(PathTime, X)) :
    pathImageCount (⋃ i, H i) γ ≤ ∑ i, pathImageCount (H i) γ := by
  simpa only [pathImageCount_eq_encard, ENNReal.tsum_set_one, ← inter_iUnion] using
    (ENNReal.tsum_iUnion_le (fun _ : X => (1 : ℝ≥0∞)) (fun i => range γ ∩ H i))
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩
theorem ae_finite_tuple_level_law {n : ℕ}
    (H : Fin n → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (Free : Set X) {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z)
    (γmap : Z → C(PathTime, X)) (hγmap : Measurable γmap)
    (hgood : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ z, pathImageCount {x | (t, x) ∈ H i} (γmap z) ∂(P : Measure Z)) < ∞ ∧
      ∀ᵐ z ∂(P : Measure Z), ¬ ∃ x ∈ range (γmap z) ∩ Free, (t, x) ∈ H i) :
    ∀ᵐ t ∂(Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))),
      (∫⁻ z, pathImageCount (⋃ i, {x | (t i, x) ∈ H i}) (γmap z) ∂(P : Measure Z)) < ∞ ∧
      ∀ᵐ z ∂(P : Measure Z),
        ¬ ∃ x ∈ range (γmap z) ∩ Free, x ∈ ⋃ i, {x | (t i, x) ∈ H i} := by
  have hall : ∀ᵐ t ∂(Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))),
      ∀ i, (∫⁻ z, pathImageCount {x | (t i, x) ∈ H i} (γmap z) ∂(P : Measure Z)) < ∞ ∧
        ∀ᵐ z ∂(P : Measure Z), ¬ ∃ x ∈ range (γmap z) ∩ Free, (t i, x) ∈ H i :=
    ae_all_iff.mpr fun i => (measurePreserving_eval
      (fun _ : Fin n => (volume : Measure UnitAddCircle)) i).quasiMeasurePreserving.ae (hgood i)
  filter_upwards [hall] with t ht
  constructor
  · have hc (i : Fin n) : Measurable (fun z => pathImageCount {x | (t i, x) ∈ H i} (γmap z)) :=
      (measurable_pathImageCount ((hH i).preimage (continuous_const.prodMk continuous_id))).comp hγmap
    apply (show (∫⁻ z, pathImageCount (⋃ i, {x | (t i, x) ∈ H i}) (γmap z) ∂(P : Measure Z)) ≤
        ∑ i, ∫⁻ z, pathImageCount {x | (t i, x) ∈ H i} (γmap z) ∂(P : Measure Z) from ?_).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => (ht i).1)
    calc
      _ ≤ ∫⁻ z, ∑ i, pathImageCount {x | (t i, x) ∈ H i} (γmap z) ∂(P : Measure Z) :=
        lintegral_mono fun z => pathImageCount_iUnion_le_sum _ (γmap z)
      _ = _ := lintegral_finsetSum _ (fun i _ => hc i)
  · filter_upwards [ae_all_iff.mpr (fun i => (ht i).2)] with z hz
    rintro ⟨x, hx, hmem⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact hz i ⟨x, hx, hi⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathIntersectionMeasure ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem pathImageCount_eq_count (E : Set X) (hE : MeasurableSet E)
    (γ : C(PathTime, X)) :
    pathImageCount E γ = Measure.count (range γ ∩ E) := by
  have hs : MeasurableSet (range γ ∩ E) :=
    (isCompact_range γ.continuous).isClosed.measurableSet.inter hE
  rw [pathImageCount, Measure.count, Measure.sum_apply _ hs]
  congr 1
  funext x
  rw [Measure.dirac_apply' x hs]
  by_cases hx : x ∈ range γ ∩ E <;> simp [hx]
public def pathIntersectionMeasure (H : Set X) (γ : C(PathTime, X)) : Measure X :=
  if pathImageCount H γ < ∞ then Measure.count.restrict (range γ ∩ H) else 0
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem pathIntersectionMeasure_finite (H : Set X) (hH : IsClosed H)
    (γ : C(PathTime, X)) : IsFiniteMeasure (pathIntersectionMeasure H γ) := by
  constructor
  by_cases h : pathImageCount H γ < ∞
  · simpa only [pathIntersectionMeasure, if_pos h, Measure.restrict_apply_univ,
      ← pathImageCount_eq_count H hH.measurableSet γ] using h
  · simp [pathIntersectionMeasure, h]
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem pathIntersectionMeasure_apply (H : Set X) (hH : IsClosed H)
    (E : Set X) (hE : MeasurableSet E)
    (γ : C(PathTime, X)) :
    pathIntersectionMeasure H γ E =
      if pathImageCount H γ < ∞ then pathImageCount (H ∩ E) γ else 0 := by
  by_cases h : pathImageCount H γ < ∞
  · rw [pathIntersectionMeasure, if_pos h, if_pos h, Measure.restrict_apply hE]
    rw [pathImageCount_eq_count (H ∩ E)]
    · congr 1
      ext x
      simp only [mem_inter_iff, and_comm, and_left_comm, and_assoc]
    · exact hH.measurableSet.inter hE
  · simp [pathIntersectionMeasure, h]
theorem measurable_pathIntersectionMeasure (H : Set X) (hH : IsClosed H) :
    Measurable (pathIntersectionMeasure H) := by
  let : ∀ γ : C(PathTime, X), IsFiniteMeasure (pathIntersectionMeasure H γ) :=
    pathIntersectionMeasure_finite H hH
  apply Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  · intro E hE
    simp_rw [pathIntersectionMeasure_apply H hH E hE.measurableSet]
    exact Measurable.ite ((measurable_pathImageCount hH) measurableSet_Iio)
      (measurable_pathImageCount (hH.inter hE)) measurable_const
  · simp_rw [pathIntersectionMeasure_apply H hH univ MeasurableSet.univ,
      inter_univ]
    exact Measurable.ite ((measurable_pathImageCount hH) measurableSet_Iio)
      (measurable_pathImageCount hH) measurable_const
public def meanPathIntersectionMeasure (H : Set X) (μ : Measure C(PathTime, X)) : Measure X :=
  μ.bind (pathIntersectionMeasure H)
theorem meanPathIntersectionMeasure_apply (H : Set X) (hH : IsClosed H)
    (μ : Measure C(PathTime, X))
    (hfinite : (∫⁻ γ, pathImageCount H γ ∂μ) < ∞)
    (E : Set X) (hE : MeasurableSet E) :
    meanPathIntersectionMeasure H μ E = ∫⁻ γ, pathImageCount (H ∩ E) γ ∂μ := by
  rw [meanPathIntersectionMeasure,
    Measure.bind_apply hE (measurable_pathIntersectionMeasure H hH).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_lt_top (measurable_pathImageCount hH) hfinite.ne] with γ hγ
  rw [pathIntersectionMeasure_apply H hH E hE, if_pos hγ]
theorem meanPathIntersectionMeasure_finite (H : Set X) (hH : IsClosed H)
    (μ : Measure C(PathTime, X))
    (hfinite : (∫⁻ γ, pathImageCount H γ ∂μ) < ∞) :
    IsFiniteMeasure (meanPathIntersectionMeasure H μ) := by
  constructor
  simpa only [meanPathIntersectionMeasure_apply H hH μ hfinite univ MeasurableSet.univ,
    inter_univ] using hfinite
theorem meanPathIntersectionMeasure_apply_subset (H : Set X) (hH : IsClosed H)
    (μ : Measure C(PathTime, X))
    (hfinite : (∫⁻ γ, pathImageCount H γ ∂μ) < ∞)
    (E : Set X) (hE : MeasurableSet E) (hEH : E ⊆ H) :
    meanPathIntersectionMeasure H μ E = ∫⁻ γ, pathImageCount E γ ∂μ := by
  rw [meanPathIntersectionMeasure_apply H hH μ hfinite E hE,
    inter_eq_right.mpr hEH]
theorem meanPathIntersectionMeasure_map_null
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (a : Y → C(PathTime, X)) (ha : Measurable a)
    (H : Set X) (hH : IsClosed H) (E : Set X) (hE : MeasurableSet E)
    (hmiss : ∀ᵐ y ∂μ, Disjoint (range (a y) ∩ H) E) :
    meanPathIntersectionMeasure H (μ.map a) E = 0 := by
  have hm : Measurable (fun γ => pathIntersectionMeasure H γ E) :=
    (Measure.measurable_coe hE).comp (measurable_pathIntersectionMeasure H hH)
  rw [meanPathIntersectionMeasure, Measure.bind_apply hE
    (measurable_pathIntersectionMeasure H hH).aemeasurable,
    lintegral_map hm ha]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hmiss] with y hy
  by_cases h : pathImageCount H (a y) < ∞
  · rw [pathIntersectionMeasure, if_pos h, Measure.restrict_apply hE]
    have he : E ∩ (range (a y) ∩ H) = ∅ := hy.symm.eq_bot
    rw [he, measure_empty]
    rfl
  · simp [pathIntersectionMeasure, h]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MeanIndexArcPayment ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem lifted_mean_index_arc_payment
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {H V : Set X} (hH : IsClosed H)
    (hfinite : (∫⁻ γ, pathImageCount H γ
      ∂((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)) < ∞)
    (Ψ : X → ℂ) (hΨ : ContinuousOn Ψ V)
    (hpos : ∀ x ∈ V, 0 ≤ (Ψ x).im)
    (hproj : ∀ x ∈ V, diskRayProjection (Ψ x) = F x)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ V)) (hinj : InjOn F V)
    (α : C(PathTime, X)) (hα : Injective α)
    (hαV : range α ⊆ V) (hαH : range α ⊆ H) :
    ENNReal.ofReal
      |liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) id (Ψ (α 1)) -
        liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) id (Ψ (α 0))| ≤
      meanPathIntersectionMeasure H
        ((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _) (range α) := by
  let δ : C(PathTime, ℂ) :=
    ⟨Ψ ∘ α, hΨ.comp_continuous α.continuous (fun t => hαV (mem_range_self t))⟩
  have hδ : ∀ t, 0 ≤ (δ t).im := fun t => hpos (α t) (hαV (mem_range_self t))
  have hδproj : ∀ t, diskRayProjection (δ t) = F (α t) :=
    fun t => hproj (α t) (hαV (mem_range_self t))
  have hδinj : Injective (diskRayProjection ∘ δ) := by
    intro t u h
    apply hα
    apply hinj (hαV (mem_range_self t)) (hαV (mem_range_self u))
    exact (hδproj t).symm.trans (h.trans (hδproj u))
  have hp := meanGeometricIndex_mapped_difference_le_intersections hsch hsep A K hK
    hKS η F f hf hmap α δ hδ hδproj hδinj
    (fun γ => (hF γ).mono (union_subset_union_right _ hαV))
  have hν : meanPathIntersectionMeasure H
      ((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _) (range α) =
      ∫⁻ γ : A, pathImageCount (range α) γ.val ∂(η : Measure A) := by
    rw [meanPathIntersectionMeasure_apply_subset H hH _ hfinite (range α)
      (isCompact_range α.continuous).isClosed.measurableSet hαH,
      ProbabilityMeasure.toMeasure_map]
    exact lintegral_map (measurable_pathImageCount
      (isCompact_range α.continuous).isClosed) measurable_subtype_coe
  rw [hν, liftedMeanGeometricIndex_eq hsch K hKS (η.map hf.aemeasurable) id (Ψ (α 1)) (hδ 1),
    liftedMeanGeometricIndex_eq hsch K hKS (η.map hf.aemeasurable) id (Ψ (α 0)) (hδ 0)]
  exact hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MeanIndexNullTrace ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem mean_index_null_trace_on_continuum
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {H V Free C : Set X} (hH : IsClosed H) (hV : IsOpen V)
    (hFree : MeasurableSet Free)
    (hmiss : ∀ᵐ γ : A ∂(η : Measure A), Disjoint (range γ.val ∩ H) Free)
    (hC : IsCompact C) (hCH : C ⊆ H) [LocallyConnectedSpace C]
    (harcs : HasSimpleArcsInConnectedOpens C)
    (hfinite : (∫⁻ γ, pathImageCount H γ
      ∂((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)) < ∞)
    (Ψ : X → ℂ) (hΨ : ContinuousOn Ψ V)
    (hpos : ∀ x ∈ V, 0 ≤ (Ψ x).im)
    (hproj : ∀ x ∈ V, diskRayProjection (Ψ x) = F x)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ V)) (hinj : InjOn F V) :
    volume ((fun x => liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) id (Ψ x)) ''
      (Free ∩ C ∩ V)) = 0 := by
  let u : X → ℝ := fun x => liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) id (Ψ x)
  let ν := meanPathIntersectionMeasure H
    ((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)
  let : IsFiniteMeasure ν := meanPathIntersectionMeasure_finite H hH _ hfinite
  have hνFree : ν Free = 0 := by
    exact meanPathIntersectionMeasure_map_null (η : Measure A) Subtype.val
      measurable_subtype_coe H hH Free hFree hmiss
  let μC : Measure C := ν.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : C → X) :=
    MeasurableEmbedding.subtype_coe hC.isClosed.measurableSet
  let : IsFiniteMeasure μC := ⟨by
    change ν.comap Subtype.val univ < ∞
    rw [hemb.comap_apply]
    exact measure_lt_top ν _⟩
  have hμFree : μC (Subtype.val ⁻¹' Free) = 0 := by
    rw [show μC (Subtype.val ⁻¹' Free) = ν (Subtype.val '' (Subtype.val ⁻¹' Free)) from
      hemb.comap_apply ν _]
    exact measure_mono_null (image_preimage_subset _ _) hνFree
  have hn : volume ((fun x : C => u x.val) ''
      ((Subtype.val ⁻¹' Free) ∩ (Subtype.val ⁻¹' V))) = 0 := by
    apply null_image_of_simple_arc_payment (μ := μC) harcs
      (hV.preimage continuous_subtype_val)
      (measure_mono_null inter_subset_left hμFree) (fun x : C => u x.val)
      (by norm_num : (0 : ℝ) ≤ 1)
    intro x hx y hy γ hγ hγV
    let α : Path x.val y.val := γ.map continuous_subtype_val
    have hα : Injective α := Subtype.val_injective.comp hγ
    have hαV : range α ⊆ V := by
      rintro z ⟨t, rfl⟩
      exact hγV (mem_range_self t)
    have hαH : range α ⊆ H := by
      rintro z ⟨t, rfl⟩
      exact hCH (γ t).property
    have hp := lifted_mean_index_arc_payment hsch hsep A K hK hKS η F f hf hmap
      hH hfinite Ψ hΨ hpos hproj hF hinj α.toContinuousMap hα hαV hαH
    have hr := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν (range α))).mp hp
    have hmass : μC.real (range γ) = ν.real (range α) := by
      rw [measureReal_def, measureReal_def, hemb.comap_apply]
      congr 1
      apply congrArg ν
      change Subtype.val '' range γ = range (Subtype.val ∘ γ)
      exact (range_comp _ _).symm
    rw [one_mul, hmass]
    rw [abs_sub_comm, measureReal_def]
    exact (by simpa only [α, Path.coe_toContinuousMap, Path.target, Path.source] using hr : |u y.val - u x.val| ≤ (ν (range ⇑α)).toReal)
  have himage : (fun x : C => u x.val) ''
      ((Subtype.val ⁻¹' Free) ∩ (Subtype.val ⁻¹' V)) = u '' (Free ∩ C ∩ V) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxF, hxV⟩, rfl⟩
      exact ⟨x.val, ⟨⟨hxF, x.property⟩, hxV⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hxF, hxC⟩, hxV⟩, rfl⟩
      exact ⟨⟨x, hxC⟩, ⟨hxF, hxV⟩, rfl⟩
  exact himage ▸ hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MeanCircleNullTrace ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem mean_circle_null_trace_on_continuum
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {H S Free C : Set X} (hH : IsClosed H) (hS : IsOpen S)
    (hFree : MeasurableSet Free)
    (hmiss : ∀ᵐ γ : A ∂(η : Measure A), Disjoint (range γ.val ∩ H) Free)
    (hC : IsCompact C) (hCH : C ⊆ H) [LocallyConnectedSpace C]
    (harcs : HasSimpleArcsInConnectedOpens C)
    (hfinite : (∫⁻ γ, pathImageCount H γ
      ∂((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)) < ∞)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S) :
    volume ((fun x => diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x)) ''
      (Free ∩ C ∩ S)) = 0 := by
  let W : ℝ → Set X := logarithmicCutDomain F S
  let Ψ : ℝ → X → ℂ := fun a x => logarithmicCutChart a (F x)
  let u : ℝ → X → ℝ := fun a x =>
    liftedMeanGeometricIndex hsch K hKS (η.map hf.aemeasurable) id (Ψ a x)
  let w : X → UnitAddCircle := fun x => diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x)
  have hWS (a : ℝ) : W a ⊆ S := fun _ hx => hx.1
  have hWo (a : ℝ) : IsOpen (W a) :=
    isOpen_logarithmicCutDomain F F.continuous hS h0 a
  have hΨ (a : ℝ) : ContinuousOn (Ψ a) (W a) := by
    intro x hx
    exact ((continuousAt_logarithmicCutChart a (h0 x hx.1) hx.2).comp
      F.continuous.continuousAt).continuousWithinAt
  have hp (a : ℝ) (x : X) (hx : x ∈ W a) : 0 ≤ (Ψ a x).im :=
    logarithmicCutChart_nonneg a (h1 x hx.1)
  have hproj (a : ℝ) (x : X) (hx : x ∈ W a) : diskRayProjection (Ψ a x) = F x :=
    logarithmicCutChart_projection a (h0 x hx.1)
  have hlocal (a : ℝ) (x : X) (hx : x ∈ W a) : (u a x : UnitAddCircle) = w x := by
    dsimp only [u, w]
    rw [liftedMeanGeometricIndex_eq hsch K hKS (η.map hf.aemeasurable) id (Ψ a x) (hp a x hx),
      ← hproj a x hx]
    exact (diskMeanCircle_projection hsch hsep K hK hKS (η.map hf.aemeasurable) ⟨Ψ a x, hp a x hx⟩).symm
  have hn (a : ℝ) : volume (w '' (Free ∩ C ∩ W a)) = 0 := by
    have hreal := mean_index_null_trace_on_continuum hsch hsep A K hK hKS η F f hf
      hmap hH (hWo a) hFree hmiss hC hCH harcs hfinite (Ψ a) (hΨ a) (hp a)
      (hproj a) (fun γ => (hF γ).mono (union_subset_union_right _ (hWS a)))
      (hinj.mono (hWS a))
    apply measure_mono_null ?_ (volume_addCircle_image_eq_zero hreal)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨u a x, ⟨x, hx, rfl⟩, hlocal a x hx.2⟩
  apply measure_mono_null ?_ (measure_union_null (hn 0) (hn (1 / 2)))
  rintro _ ⟨x, ⟨⟨hxF, hxC⟩, hxS⟩, rfl⟩
  rcases logarithmicCutDomain_cover F S hxS with hx | hx
  · exact Or.inl ⟨x, ⟨⟨hxF, hxC⟩, hx⟩, rfl⟩
  · exact Or.inr ⟨x, ⟨⟨hxF, hxC⟩, hx⟩, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MeanCircleLevelTrace ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem mean_circle_null_component_traces
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B H Free S : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (hH : IsCompact H) (hlength : (μH[1] : Measure Y) (π ⁻¹' H ∩ G) < ∞)
    (hFree : MeasurableSet Free) (hS : IsOpen S)
    (harcs : ∀ C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (hmiss : ∀ᵐ γ : A ∂(η : Measure A), Disjoint (range γ.val ∩ H) Free)
    (hfinite : (∫⁻ γ, pathImageCount H γ
      ∂((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)) < ∞)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S) :
    HasFiniteLargeContinuumBound H ∧
      ∀ C : Set H, (∃ x, C = connectedComponent x) → C.Nontrivial →
        volume ((fun x : H => diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x.val)) ''
          ((Subtype.val ⁻¹' (Free ∩ S)) ∩ C)) = 0 := by
  obtain ⟨hbound, _, hloc⟩ := level_topology_of_finite_physical_length
    π hπ hsurj hfiber hG hB hTD hdust hH hlength
  refine ⟨hbound, ?_⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  rintro C ⟨x, rfl⟩ _
  let C := connectedComponent x
  have hC : IsCompact C := isClosed_connectedComponent.isCompact
  let : LocallyConnectedSpace C := hloc C hC isConnected_connectedComponent
  let D : Set X := Subtype.val '' C
  have hD : IsCompact D := hC.image continuous_subtype_val
  have hDH : D ⊆ H := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let e : C ≃ₜ D := Topology.IsEmbedding.subtypeVal.homeomorphImage C
  let : LocallyConnectedSpace D := e.symm.isOpenEmbedding.locallyConnectedSpace
  have hn := mean_circle_null_trace_on_continuum hsch hsep A K hK hKS η F f hf hmap
    hH.isClosed hS hFree hmiss hD hDH (harcs D hD inferInstance)
    hfinite h0 h1 hF hinj
  have himage : (fun z : H => diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F z.val)) ''
      ((Subtype.val ⁻¹' (Free ∩ S)) ∩ C) =
      (fun z => diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F z)) '' (Free ∩ D ∩ S) := by
    ext t
    constructor
    · rintro ⟨z, ⟨⟨hzF, hzS⟩, hzC⟩, rfl⟩
      exact ⟨z.val, ⟨⟨hzF, z, hzC, rfl⟩, hzS⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hzF, y, hyC, rfl⟩, hzS⟩, rfl⟩
      exact ⟨y, ⟨⟨hzF, hzS⟩, hyC⟩, rfl⟩
  rwa [himage]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanCircleCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem mean_circle_compatibility_of_generic_levels
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B Free S : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (hFree : MeasurableSet Free) (hS : IsOpen S)
    (harcs : ∀ C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (R : ℕ → Set (X × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (hlength : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (μH[1] : Measure Y) (G ∩ π ⁻¹' {x | (x, t) ∈ R i}) < ∞)
    (hgeneric : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, t) ∈ R i} γ
        ∂((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)) < ∞ ∧
      ∀ᵐ γ : A ∂(η : Measure A),
        ¬ ∃ x ∈ range γ.val ∩ Free, (x, t) ∈ R i)
    (Rnew : Set (X × UnitAddCircle)) (hnew : IsClosed Rnew)
    (hnewlevel : ∀ x ∈ Free ∩ S, ∀ t, (x, t) ∈ Rnew ↔
      diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x) = t)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (Free ∩ S) Rnew R labels) = 0 := by
  let H : (Fin n → UnitAddCircle) → Set X :=
    fun θ => {x | (x, θ) ∈ finiteLevelUnionGraph R labels}
  have hHunion (θ) : H θ = ⋃ j, {x | (x, θ j) ∈ R (labels j)} := by
    ext x
    simp [H, finiteLevelUnionGraph]
  have hcounts := ae_finite_tuple_level_law
    (fun j : Fin n => Prod.swap ⁻¹' R (labels j))
    (fun j => (hR (labels j)).preimage continuous_swap) Free η Subtype.val measurable_subtype_coe
    (fun j => (hgeneric (labels j)).mono fun t ht => by
      refine ⟨?_, ht.2⟩
      have hclosed : IsClosed {x | (x, t) ∈ R (labels j)} :=
        (hR (labels j)).preimage (continuous_id.prodMk continuous_const)
      have htfin := ht.1
      rw [ProbabilityMeasure.toMeasure_map,
        lintegral_map' (measurable_pathImageCount hclosed).aemeasurable
          measurable_subtype_coe.aemeasurable] at htfin
      exact htfin)
  have hlen := ae_finite_lintegral_level_union (μH[1] : Measure Y) volume
    (fun i t => G ∩ π ⁻¹' {x | (x, t) ∈ R i}) (fun _ => 1) labels
    (by simpa only [lintegral_one, Measure.restrict_apply_univ] using hlength)
  apply measure_freeComponentFailure_eq_zero hLusin n (hFree.inter hS.measurableSet)
    hnew hR labels (fun x => diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x)) hnewlevel
  filter_upwards [hcounts, hlen] with θ hc hl
  have hcompact : IsCompact (H θ) :=
    ((isClosed_finiteLevelUnionGraph hR labels).preimage
      (continuous_id.prodMk continuous_const)).isCompact
  have hlengthH : (μH[1] : Measure Y) (π ⁻¹' H θ ∩ G) < ∞ := by
    have hset : (⋃ j, G ∩ π ⁻¹' {x | (x, θ j) ∈ R (labels j)}) = π ⁻¹' H θ ∩ G := by
      rw [hHunion, preimage_iUnion, inter_comm, inter_iUnion]
    simpa only [lintegral_one, Measure.restrict_apply_univ, hset] using hl
  have hfinite : (∫⁻ γ, pathImageCount (H θ) γ
      ∂((η.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure C(PathTime, X)) : Measure _)) < ∞ := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map'
      (measurable_pathImageCount hcompact.isClosed).aemeasurable measurable_subtype_coe.aemeasurable]
    simpa only [hHunion, Prod.swap_prod_mk, mem_preimage] using hc.1
  have hmiss : ∀ᵐ γ : A ∂(η : Measure A), Disjoint (range γ.val ∩ H θ) Free := by
    filter_upwards [hc.2] with γ hγ
    apply disjoint_left.mpr
    rintro x ⟨hx, hxH⟩ hxF
    apply hγ
    refine ⟨x, ⟨hx, hxF⟩, ?_⟩
    simpa only [← hHunion, Prod.swap_prod_mk, mem_preimage] using hxH
  exact mean_circle_null_component_traces hsch hsep π hπ hsurj hfiber hG hB hTD hdust
    hcompact hlengthH hFree hS harcs A K hK hKS η F f hf hmap hmiss hfinite h0 h1 hF hinj
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FlagIntersectionCount ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem pathImageCount_inter_eq_tsum (S T : Set X) (γ : C(PathTime, X)) :
    pathImageCount (S ∩ T) γ =
      ∑' x : S, if x.val ∈ range γ ∩ T then (1 : ℝ≥0∞) else 0 := by
  classical
  rw [pathImageCount]
  symm
  rw [tsum_subtype S (fun x => if x ∈ range γ ∩ T then (1 : ℝ≥0∞) else 0)]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem mean_flag_intersection_count_le
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (S : Set X) (hS : S.Countable) (a : X → ℝ≥0∞)
    (hband : ∀ x ∈ S, volume {t : UnitAddCircle | (t, x) ∈ H} ≤ a x)
    (μ : ProbabilityMeasure C(PathTime, X)) :
    (∫⁻ t : UnitAddCircle, ∫⁻ γ, pathImageCount (S ∩ {x | (t, x) ∈ H}) γ
      ∂(μ : Measure _)) ≤ ∑' x : S, a x.val * pathHitProbability μ x.val := by
  classical
  let : Countable S := hS.to_subtype
  have hlevel (x : S) : MeasurableSet {t : UnitAddCircle | (t, x.val) ∈ H} :=
    (hH.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have hhit (x : S) : MeasurableSet {γ : C(PathTime, X) | x.val ∈ range γ} :=
    (isClosed_paths_hitting x.val).measurableSet
  have hi (t : UnitAddCircle) :
      (∫⁻ γ, pathImageCount (S ∩ {x | (t, x) ∈ H}) γ ∂(μ : Measure _)) =
        ∑' x : S, (if (t, x.val) ∈ H then (1 : ℝ≥0∞) else 0) * pathHitProbability μ x.val := by
    simp_rw [pathImageCount_inter_eq_tsum]
    have hprod (x : S) (γ : C(PathTime, X)) :
        (if x.val ∈ range γ ∩ {x | (t, x) ∈ H} then (1 : ℝ≥0∞) else 0) =
        (if (t, x.val) ∈ H then (1 : ℝ≥0∞) else 0) * (if x.val ∈ range γ then 1 else 0) := by
      by_cases hl : (t, x.val) ∈ H <;> by_cases hh : x.val ∈ range γ <;> simp [hl, hh]
    simp_rw [hprod]
    rw [lintegral_tsum]
    · apply tsum_congr
      intro x
      rw [lintegral_const_mul]
      · congr 1
        change (∫⁻ γ, Set.indicator {γ : C(PathTime, X) | x.val ∈ range γ} 1 γ
          ∂(μ : Measure C(PathTime, X))) =
          (μ : Measure C(PathTime, X)) {γ : C(PathTime, X) | x.val ∈ range γ}
        exact lintegral_indicator_one (hhit x)
      · exact (measurable_one.indicator (hhit x))
    · intro x
      exact (measurable_const.mul (measurable_one.indicator (hhit x))).aemeasurable
  simp_rw [hi]
  rw [lintegral_tsum]
  · apply ENNReal.tsum_le_tsum
    intro x
    change (∫⁻ t, {t : UnitAddCircle | (t, x.val) ∈ H}.indicator 1 t *
      pathHitProbability μ x.val) ≤ _
    rw [lintegral_mul_const _ (measurable_one.indicator (hlevel x)), lintegral_indicator_one (hlevel x)]
    exact mul_le_mul' (hband x.val x.property) le_rfl
  · intro x
    exact ((measurable_one.indicator (hlevel x)).mul measurable_const).aemeasurable
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteFlagIntersections ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_flag_intersection_count
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (S : Set X) (hS : S.Countable) :
    Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount (S ∩ {x | (p.2, x) ∈ H}) p.1) := by
  let : Countable S := hS.to_subtype
  simp_rw [pathImageCount_inter_eq_tsum]
  apply Measurable.tsum
  intro x
  apply measurable_const.piecewise _ measurable_const
  exact (((isClosed_paths_hitting x.val).preimage continuous_fst).inter
    (hH.preimage (continuous_snd.prodMk continuous_const))).measurableSet
theorem ae_flag_intersection_count_finite_of_sum
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (S : Set X) (hS : S.Countable) (a : X → ℝ≥0∞)
    (hband : ∀ x ∈ S, volume {t : UnitAddCircle | (t, x) ∈ H} ≤ a x)
    (μ : ProbabilityMeasure C(PathTime, X))
    (hsum : (∑' x : S, a x.val * pathHitProbability μ x.val) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount (S ∩ {x | (t, x) ∈ H}) γ < ∞ := by
  let : Countable S := hS.to_subtype
  have hmean : (∫⁻ t : UnitAddCircle, ∫⁻ γ,
      pathImageCount (S ∩ {x | (t, x) ∈ H}) γ ∂(μ : Measure _)) < ∞ :=
    (mean_flag_intersection_count_le hH S hS a hband μ).trans_lt hsum
  have hc := measurable_flag_intersection_count hH S hS
  have hm := (hc.comp measurable_swap).lintegral_prod_right' (ν := (μ : Measure _))
  have hg : ∀ᵐ t : UnitAddCircle ∂volume, ∀ᵐ γ ∂(μ : Measure _),
      pathImageCount (S ∩ {x | (t, x) ∈ H}) γ < ∞ := by
    filter_upwards [ae_lt_top hm hmean.ne] with t ht
    exact ae_lt_top (hc.comp (measurable_id.prodMk measurable_const)) ht.ne
  have hmeas : MeasurableSet {p : C(PathTime, X) × UnitAddCircle |
      pathImageCount (S ∩ {x | (p.2, x) ∈ H}) p.1 < ∞} :=
    measurableSet_lt hc measurable_const
  exact (Measure.ae_ae_comm hmeas).mpr hg
theorem ae_flag_intersection_count_finite
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (S : Set X) (hS : S.Countable) (a : X → ℝ≥0∞)
    (hband : ∀ x ∈ S, volume {t : UnitAddCircle | (t, x) ∈ H} ≤ a x)
    (μ : ProbabilityMeasure C(PathTime, X))
    (ha : countingSquareNorm (fun x : S => a x.val) < ∞)
    (hhit : countingSquareNorm (fun x : S => pathHitProbability μ x.val) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount (S ∩ {x | (t, x) ∈ H}) γ < ∞ := by
  let : Countable S := hS.to_subtype
  exact ae_flag_intersection_count_finite_of_sum hH S hS a hband μ
    ((tsum_mul_le_countingSquareNorm _ _).trans_lt (ENNReal.mul_lt_top ha hhit))
theorem tsum_flag_weight_hit_finite
    (S : Set X) (m : X → ℝ≥0∞) (μ : ProbabilityMeasure C(PathTime, X))
    (hm : (support m).Countable)
    (ha : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞) :
    (∑' x : S, m x.val * pathHitProbability μ x.val) < ∞ := by
  let : Countable (support m) := hm.to_subtype
  have hs : (∑' x : X, m x * pathHitProbability μ x) =
      ∑' x : support m, m x.val * pathHitProbability μ x.val := by
    symm
    apply tsum_subtype_eq_of_support_subset
      (f := fun x : X => m x * pathHitProbability μ x)
    intro x hx
    by_contra hn
    have hz : m x = 0 := notMem_support.mp hn
    simp only [mem_support, hz, zero_mul, ne_eq, not_true_eq_false] at hx
  calc
    _ ≤ ∑' x : X, m x * pathHitProbability μ x :=
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ = _ := hs
    _ ≤ countingSquareNorm (fun x : support m => m x.val) *
        countingSquareNorm (fun x : support m => pathHitProbability μ x.val) :=
      tsum_mul_le_countingSquareNorm _ _
    _ ≤ countingSquareNorm (fun x : support m => m x.val) *
        countingSquareNorm (fun x : support m => meanVisitCount μ x.val) :=
      mul_le_mul' le_rfl (countingSquareNorm_mono fun x => pathHitProbability_le_meanVisitCount μ x.val)
    _ < ∞ := ENNReal.mul_lt_top ha hvisits
theorem ae_flag_intersection_count_finite_of_support
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (S : Set X) (hS : S.Countable) (m : X → ℝ≥0∞)
    (hband : ∀ x ∈ S, volume {t : UnitAddCircle | (t, x) ∈ H} ≤ m x)
    (μ : ProbabilityMeasure C(PathTime, X))
    (hm : (support m).Countable)
    (ha : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount (S ∩ {x | (t, x) ∈ H}) γ < ∞ := by
  exact ae_flag_intersection_count_finite_of_sum hH S hS m hband μ
    (tsum_flag_weight_hit_finite S m μ hm ha hvisits)
theorem mean_flag_intersection_count_finite_of_support
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (S : Set X) (hS : S.Countable) (m : X → ℝ≥0∞)
    (hband : ∀ x ∈ S, volume {t : UnitAddCircle | (t, x) ∈ H} ≤ m x)
    (μ : ProbabilityMeasure C(PathTime, X))
    (hm : (support m).Countable)
    (ha : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞) :
    (∫⁻ t : UnitAddCircle, ∫⁻ γ, pathImageCount (S ∩ {x | (t, x) ∈ H}) γ
      ∂(μ : Measure _)) < ∞ :=
  (mean_flag_intersection_count_le hH S hS m hband μ).trans_lt
    (tsum_flag_weight_hit_finite S m μ hm ha hvisits)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactLevelCount ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_closed_relation_path_count
    {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    {H : Set (X × T)} (hH : IsClosed H)
    (K : Set C(PathTime, X)) (hK : ∀ γ ∈ K, Injective γ) :
    Measurable (fun p : K × T => pathImageCount {x | (x, p.2) ∈ H} p.1.val) := by
  let R : Set ((K × T) × PathTime) := {p | (p.1.1.val p.2, p.1.2) ∈ H}
  have hR : IsClosed R := hH.preimage
    ((continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))
  convert measurable_timeCount hR using 1
  funext p
  rw [pathImageCount_eq_timeCount_of_injective _ p.1.val (hK _ p.1.property)]
  rfl
theorem measurable_compact_chart_circle_count
    (π : ℂ → X) (hπ : Continuous π) {A : Set ℂ} (hA : IsCompact A)
    (f : ℂ → ℝ) (hf : ContinuousOn f A) (K : Set C(PathTime, X))
    (hK : ∀ γ ∈ K, Injective γ) :
    Measurable (fun p : K × UnitAddCircle =>
      pathImageCount (π '' (A ∩ {z | (f z : UnitAddCircle) = p.2})) p.1.val) := by
  let H : Set (X × UnitAddCircle) := (fun z => (π z, (f z : UnitAddCircle))) '' A
  have hH : IsClosed H := (hA.image_of_continuousOn
    (hπ.continuousOn.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn hf))).isClosed
  have hs (t : UnitAddCircle) : {x | (x, t) ∈ H} =
      π '' (A ∩ {z | (f z : UnitAddCircle) = t}) := by
    ext x
    change (∃ z ∈ A, (π z, (f z : UnitAddCircle)) = (x, t)) ↔
      ∃ z, (z ∈ A ∧ (f z : UnitAddCircle) = t) ∧ π z = x
    simp only [Prod.mk.injEq]
    aesop
  simpa only [hs] using measurable_closed_relation_path_count hH K hK
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CountableClosedLevelCount ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X T : Type*} [MetricSpace X]
  [TopologicalSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
private def indexedSeparatedHits (H : ℕ → Set (X × T)) (n : ℕ)
    (a : Fin n → ℕ) (r : ℝ) : Set (C(PathTime, X) × T) :=
  {p | ∃ s : Fin n → PathTime,
    (∀ i j, i ≠ j → r ≤ dist (p.1 (s i)) (p.1 (s j))) ∧
    ∀ i, (p.1 (s i), p.2) ∈ H (a i)}
omit [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
private theorem isClosed_indexedSeparatedHits
    {H : ℕ → Set (X × T)} (hH : ∀ n, IsClosed (H n))
    (n : ℕ) (a : Fin n → ℕ) (r : ℝ) : IsClosed (indexedSeparatedHits H n a r) := by
  let E : Set ((C(PathTime, X) × T) × (Fin n → PathTime)) :=
    {p | (∀ i j, i ≠ j → r ≤ dist (p.1.1 (p.2 i)) (p.1.1 (p.2 j))) ∧
      ∀ i, (p.1.1 (p.2 i), p.1.2) ∈ H (a i)}
  have he (i : Fin n) : Continuous
      (fun p : (C(PathTime, X) × T) × (Fin n → PathTime) => p.1.1 (p.2 i)) :=
    continuous_eval.comp (continuous_fst.fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hE : IsClosed E := by
    have hs : IsClosed {p : (C(PathTime, X) × T) × (Fin n → PathTime) |
        ∀ i j, i ≠ j → r ≤ dist (p.1.1 (p.2 i)) (p.1.1 (p.2 j))} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((he i).dist (he j))
    have hm : IsClosed {p : (C(PathTime, X) × T) × (Fin n → PathTime) |
        ∀ i, (p.1.1 (p.2 i), p.1.2) ∈ H (a i)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => (hH (a i)).preimage ((he i).prodMk continuous_fst.snd)
    exact hs.inter hm
  have hp : Prod.fst '' E = indexedSeparatedHits H n a r := by
    ext p
    constructor
    · rintro ⟨⟨_, s⟩, hs, rfl⟩
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨(p, s), hs, rfl⟩
  rw [← hp]
  exact isClosedMap_fst_of_compactSpace E hE
theorem measurable_countable_closed_relation_path_count
    {H : ℕ → Set (X × T)} (hH : ∀ n, IsClosed (H n)) :
    Measurable (fun p : C(PathTime, X) × T =>
      pathImageCount {x | ∃ n, (x, p.2) ∈ H n} p.1) := by
  simp_rw [pathImageCount_eq_iSup]
  apply Measurable.iSup
  intro n
  apply measurable_const.piecewise _ measurable_const
  have he : {p : C(PathTime, X) × T |
      p.1 ∈ imageHitAtLeast {x | ∃ n, (x, p.2) ∈ H n} n} =
      ⋃ a : Fin n → ℕ, ⋃ m : ℕ, indexedSeparatedHits H n a (1 / ((m : ℝ) + 1)) := by
    ext p
    constructor
    · rintro ⟨s, hs, hmem⟩
      choose a ha using hmem
      obtain ⟨m, hm⟩ := exists_reciprocal_separation (p.1 ∘ s) hs
      exact mem_iUnion₂.mpr ⟨a, m, s, hm, ha⟩
    · intro hp
      obtain ⟨a, m, s, hsep, ha⟩ := mem_iUnion₂.mp hp
      refine ⟨s, ?_, fun i => ⟨a i, ha i⟩⟩
      intro i j hij
      by_contra hne
      have h := hsep i j hne
      change p.1 (s i) = p.1 (s j) at hij
      rw [hij, dist_self] at h
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  change MeasurableSet {p : C(PathTime, X) × T |
    p.1 ∈ imageHitAtLeast {x | ∃ n, (x, p.2) ∈ H n} n}
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun m =>
    (isClosed_indexedSeparatedHits hH n a (1 / ((m : ℝ) + 1))).measurableSet
theorem measurable_sigmaCompact_chart_circle_count
    (π : ℂ → X) (hπ : Continuous π) {A : Set ℂ} (hA : IsSigmaCompact A)
    (f : ℂ → ℝ) (hf : ContinuousOn f A) :
    Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount (π '' (A ∩ {z | (f z : UnitAddCircle) = p.2})) p.1) := by
  obtain ⟨K, hK, hcover⟩ := hA
  let H : ℕ → Set (X × UnitAddCircle) := fun n =>
    (fun z => (π z, (f z : UnitAddCircle))) '' K n
  have hKA (n : ℕ) : K n ⊆ A := hcover ▸ subset_iUnion K n
  have hH (n : ℕ) : IsClosed (H n) :=
    ((hK n).image_of_continuousOn (hπ.continuousOn.prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn (hf.mono (hKA n))))).isClosed
  have hs (t : UnitAddCircle) : {x | ∃ n, (x, t) ∈ H n} =
      π '' (A ∩ {z | (f z : UnitAddCircle) = t}) := by
    ext x
    constructor
    · rintro ⟨n, z, hz, heq⟩
      exact ⟨z, ⟨hKA n hz, (Prod.mk.inj heq).2⟩, (Prod.mk.inj heq).1⟩
    · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hz)
      exact ⟨n, z, hn, Prod.ext rfl hzt⟩
  simpa only [hs] using measurable_countable_closed_relation_path_count hH
theorem measurable_sigmaCompact_restricted_relation_path_count
    {A : Set X} (hA : IsSigmaCompact A) {H : Set (X × T)} (hH : IsClosed H) :
    Measurable (fun p : C(PathTime, X) × T =>
      pathImageCount (A ∩ {x | (x, p.2) ∈ H}) p.1) := by
  obtain ⟨K, hK, hcover⟩ := hA
  let R : ℕ → Set (X × T) := fun n => (K n ×ˢ univ) ∩ H
  have hR (n : ℕ) : IsClosed (R n) := ((hK n).isClosed.prod isClosed_univ).inter hH
  have hs (t : T) : {x | ∃ n, (x, t) ∈ R n} = A ∩ {x | (x, t) ∈ H} := by
    ext x
    change (∃ n, (x ∈ K n ∧ t ∈ (univ : Set T)) ∧ (x, t) ∈ H) ↔ _
    rw [← hcover]
    simp only [mem_univ, and_true, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_and_right]
  simpa only [hs] using measurable_countable_closed_relation_path_count hR
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanLevelAssembly ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem mean_parameter_level_count_le_of_no_free_hits
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (U Flags : Set X) (hU : IsSigmaCompact U) (hFlags : Flags.Countable)
    {Z : Type*} [MeasurableSpace Z] (μ : ProbabilityMeasure Z)
    (γmap : Z → C(PathTime, X)) (hγmap : Measurable γmap)
    (hfree : ∀ᵐ z ∂(μ : Measure Z), ∀ᵐ t : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (γmap z) ∩ (Uᶜ \ Flags), (t, x) ∈ H) :
    (∫⁻ t : UnitAddCircle, ∫⁻ z, pathImageCount {x | (t, x) ∈ H} (γmap z) ∂(μ : Measure Z)) ≤
      (∫⁻ t : UnitAddCircle, ∫⁻ z, pathImageCount (U ∩ {x | (t, x) ∈ H}) (γmap z) ∂(μ : Measure Z)) +
      (∫⁻ t : UnitAddCircle, ∫⁻ z, pathImageCount (Flags ∩ {x | (t, x) ∈ H}) (γmap z) ∂(μ : Measure Z)) := by
  have hfull : Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount {x | (p.2, x) ∈ H} p.1) := by
    simpa only [exists_const, Prod.swap_prod_mk, mem_preimage] using
      (measurable_countable_closed_relation_path_count
        (H := fun _ : ℕ => Prod.swap ⁻¹' H) (fun _ => hH.preimage continuous_swap))
  have hdom : Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount (U ∩ {x | (p.2, x) ∈ H}) p.1) :=
    measurable_sigmaCompact_restricted_relation_path_count hU (hH.preimage continuous_swap)
  have hflag := measurable_flag_intersection_count hH Flags hFlags
  have hfullZ := hfull.comp (hγmap.prodMap (measurable_id (α := UnitAddCircle)))
  have hdomZ := hdom.comp (hγmap.prodMap (measurable_id (α := UnitAddCircle)))
  have hflagZ := hflag.comp (hγmap.prodMap (measurable_id (α := UnitAddCircle)))
  have hbound : ∀ᵐ z ∂(μ : Measure Z), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount {x | (t, x) ∈ H} (γmap z) ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) (γmap z) +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) (γmap z) := by
    filter_upwards [hfree] with z hz
    filter_upwards [hz] with t ht
    exact pathImageCount_level_le_of_no_free_hits U Flags _ (γmap z) ht
  have hmeas : MeasurableSet {p : Z × UnitAddCircle |
      pathImageCount {x | (p.2, x) ∈ H} (γmap p.1) ≤
        pathImageCount (U ∩ {x | (p.2, x) ∈ H}) (γmap p.1) +
        pathImageCount (Flags ∩ {x | (p.2, x) ∈ H}) (γmap p.1)} :=
    measurableSet_le hfullZ (hdomZ.add hflagZ)
  have hswap := (Measure.ae_ae_comm hmeas).mp hbound
  have hmeanD : Measurable (fun t : UnitAddCircle => ∫⁻ z,
      pathImageCount (U ∩ {x | (t, x) ∈ H}) (γmap z) ∂(μ : Measure Z)) :=
    (hdomZ.comp measurable_swap).lintegral_prod_right' (ν := (μ : Measure Z))
  rw [← lintegral_add_left hmeanD]
  apply lintegral_mono_ae
  filter_upwards [hswap] with t ht
  have hsection : Measurable (fun z : Z => pathImageCount (U ∩ {x | (t, x) ∈ H}) (γmap z)) :=
    hdomZ.comp (measurable_id.prodMk measurable_const)
  exact (lintegral_mono_ae ht).trans_eq
    (lintegral_add_left hsection (fun z => pathImageCount (Flags ∩ {x | (t, x) ∈ H}) (γmap z)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LevelLawQuantifiers ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_level_parameter_free_avoidance
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (U Flags : Set X) (hU : IsSigmaCompact U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags)
    {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z)
    (γmap : Z → C(PathTime, X)) (hγmap : Measurable γmap)
    (hfree : ∀ᵐ z ∂(P : Measure Z), ∀ᵐ t : UnitAddCircle ∂volume,
      ¬ ∃ x ∈ range (γmap z) ∩ (Uᶜ \ Flags), (t, x) ∈ H)
    (hmean : (∫⁻ t : UnitAddCircle, ∫⁻ z,
      pathImageCount {x | (t, x) ∈ H} (γmap z) ∂(P : Measure Z)) < ∞) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ z, pathImageCount {x | (t, x) ∈ H} (γmap z) ∂(P : Measure Z)) < ∞ ∧
      ∀ᵐ z ∂(P : Measure Z), ¬ ∃ x ∈ range (γmap z) ∩ (Uᶜ \ Flags), (t, x) ∈ H := by
  have hfull : Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount {x | (p.2, x) ∈ H} p.1) := by
    simpa only [exists_const, Prod.swap_prod_mk, mem_preimage] using
      (measurable_countable_closed_relation_path_count
        (H := fun _ : ℕ => Prod.swap ⁻¹' H) (fun _ => hH.preimage continuous_swap))
  have hdom : Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount (U ∩ {x | (p.2, x) ∈ H}) p.1) :=
    measurable_sigmaCompact_restricted_relation_path_count hU (hH.preimage continuous_swap)
  have hflag := measurable_flag_intersection_count hH Flags hFlags
  have hfullZ := hfull.comp (hγmap.prodMap (measurable_id (α := UnitAddCircle)))
  have hdomZ := hdom.comp (hγmap.prodMap (measurable_id (α := UnitAddCircle)))
  have hflagZ := hflag.comp (hγmap.prodMap (measurable_id (α := UnitAddCircle)))
  have hbound : ∀ᵐ z ∂(P : Measure Z), ∀ᵐ t : UnitAddCircle ∂volume,
      pathImageCount {x | (t, x) ∈ H} (γmap z) ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) (γmap z) +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) (γmap z) := by
    filter_upwards [hfree] with z hz
    filter_upwards [hz] with t ht
    exact pathImageCount_level_le_of_no_free_hits U Flags _ (γmap z) ht
  have hmeas : MeasurableSet {p : Z × UnitAddCircle |
      pathImageCount {x | (p.2, x) ∈ H} (γmap p.1) ≤
        pathImageCount (U ∩ {x | (p.2, x) ∈ H}) (γmap p.1) +
        pathImageCount (Flags ∩ {x | (p.2, x) ∈ H}) (γmap p.1)} :=
    measurableSet_le hfullZ (hdomZ.add hflagZ)
  have hswap := (Measure.ae_ae_comm hmeas).mp hbound
  have hm : Measurable (fun t : UnitAddCircle => ∫⁻ z,
      pathImageCount {x | (t, x) ∈ H} (γmap z) ∂(P : Measure Z)) :=
    (hfullZ.comp measurable_swap).lintegral_prod_right' (ν := (P : Measure Z))
  filter_upwards [hswap, ae_lt_top hm hmean.ne] with t ht he
  refine ⟨he, ?_⟩
  have hsection : Measurable (fun z : Z => pathImageCount {x | (t, x) ∈ H} (γmap z)) :=
    hfullZ.comp (measurable_id.prodMk measurable_const)
  filter_upwards [ht, ae_lt_top hsection he.ne] with z hz hf
  exact no_free_hits_of_finite_count_le U Flags _ hdisj (γmap z) hf hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SubarcGenericLevels ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem subarc_generic_levels
    (μ η : ProbabilityMeasure C(PathTime, X))
    (f : C(PathTime, X) → C(PathTime, X))
    (hf : AEMeasurable f (μ : Measure C(PathTime, X)))
    (hs : ∀ᵐ γ : C(PathTime, X) ∂(μ : Measure C(PathTime, X)), range (f γ) ⊆ range γ)
    (hη : (η : Measure C(PathTime, X)) ≤
      (2 : ℝ≥0∞) • (μ.map hf : Measure C(PathTime, X)))
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (U Flags : Set X) (hU : IsSigmaCompact U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags)
    (hgeneric : ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (t, x) ∈ H} γ ∂(μ : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, X) ∂(μ : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), (t, x) ∈ H) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ α, pathImageCount {x | (t, x) ∈ H} α ∂(η : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ α : C(PathTime, X) ∂(η : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range α ∩ (Uᶜ \ Flags), (t, x) ∈ H := by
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
  have hclosed : IsClosed {x | (t, x) ∈ H} :=
    hH.preimage (continuous_const.prodMk continuous_id)
  have hm := hfull.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hd := hdom.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hb := hflag.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hp : MeasurableSet {α : C(PathTime, X) |
      pathImageCount {x | (t, x) ∈ H} α < ∞ ∧
      pathImageCount {x | (t, x) ∈ H} α ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) α +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) α} :=
    (measurableSet_lt hm measurable_const).inter (measurableSet_le hm (hd.add hb))
  have hselected : ∀ᵐ γ : C(PathTime, X) ∂(μ : Measure C(PathTime, X)),
      pathImageCount {x | (t, x) ∈ H} (f γ) < ∞ ∧
      pathImageCount {x | (t, x) ∈ H} (f γ) ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) (f γ) +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) (f γ) := by
    filter_upwards [hs, ht.2, ae_lt_top hm ht.1.ne] with γ hsub hfree hfin
    have hfree' : ¬ ∃ x ∈ range (f γ) ∩ (Uᶜ \ Flags), (t, x) ∈ H := by
      rintro ⟨x, ⟨hx, hxf⟩, hxH⟩
      exact hfree ⟨x, ⟨hsub hx, hxf⟩, hxH⟩
    exact ⟨(pathImageCount_mono_range _ hsub).trans_lt hfin,
      pathImageCount_level_le_of_no_free_hits U Flags _ (f γ) hfree'⟩
  have hmap : ∀ᵐ α : C(PathTime, X) ∂(μ.map hf : Measure C(PathTime, X)),
      pathImageCount {x | (t, x) ∈ H} α < ∞ ∧
      pathImageCount {x | (t, x) ∈ H} α ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) α +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) α := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hf hp).mpr hselected
  refine ⟨finite_mean_subarc_intersections μ η f hf hs hη hclosed ht.1, ?_⟩
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul hη).ae_le hmap] with α hα
  exact no_free_hits_of_finite_count_le U Flags _ hdisj α hα.1 hα.2
theorem IsSubarcLawReduction.generic_levels
    {μ η : ProbabilityMeasure C(PathTime, X)} (hred : IsSubarcLawReduction μ η)
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (U Flags : Set X) (hU : IsSigmaCompact U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags)
    (hgeneric : ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (t, x) ∈ H} γ ∂(μ : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, X) ∂(μ : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), (t, x) ∈ H) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ α, pathImageCount {x | (t, x) ∈ H} α ∂(η : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ α : C(PathTime, X) ∂(η : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range α ∩ (Uᶜ \ Flags), (t, x) ∈ H := by
  obtain ⟨f, hf, hs, hη⟩ := hred
  exact subarc_generic_levels μ η f hf hs hη hH U Flags hU hFlags hdisj hgeneric
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SubarcMeanCircleCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem subarc_mean_circle_compatibility
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B U Flags S : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (hU : IsSigmaCompact U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags) (hS : IsOpen S)
    (harcs : ∀ C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (A : Set C(PathTime, X)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(X, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (μ ν : ProbabilityMeasure C(PathTime, X)) (hred : IsSubarcLawReduction μ ν)
    (hη : η.map measurable_subtype_coe.aemeasurable = ν)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (R : ℕ → Set (X × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (hlength : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (μH[1] : Measure Y) (G ∩ π ⁻¹' {x | (x, t) ∈ R i}) < ∞)
    (hgeneric : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, t) ∈ R i} γ
        ∂(μ : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, X) ∂(μ : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), (x, t) ∈ R i)
    (Rnew : Set (X × UnitAddCircle)) (hnew : IsClosed Rnew)
    (hnewlevel : ∀ x ∈ (Uᶜ \ Flags) ∩ S, ∀ t, (x, t) ∈ Rnew ↔
      diskMeanCircle hsch K hKS (η.map hf.aemeasurable) (F x) = t)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure ((Uᶜ \ Flags) ∩ S) Rnew R labels) = 0 := by
  have hUm : MeasurableSet U := by
    obtain ⟨Q, hQ, hcov⟩ := hU
    rw [← hcov]
    exact MeasurableSet.iUnion (fun n => (hQ n).measurableSet)
  apply mean_circle_compatibility_of_generic_levels hsch hsep hLusin π hπ hsurj hfiber
    hG hB hTD hdust (hUm.compl.diff hFlags.measurableSet) hS harcs
    A K hK hKS η F f hf hmap h0 h1 hF hinj R hR hlength _ Rnew hnew hnewlevel n labels
  intro i
  have hgood := hred.generic_levels ((hR i).preimage continuous_swap)
    U Flags hU hFlags hdisj (hgeneric i)
  filter_upwards [hgood] with t ht
  refine ⟨by simpa only [hη, mem_preimage, Prod.swap_prod_mk] using ht.1, ?_⟩
  have hm := ht.2
  rw [← hη, ProbabilityMeasure.toMeasure_map] at hm
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanPeriodCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem mean_period_graph_compatibility
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (π : Y → Sphere) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {Dust U Flags S M : Set Sphere}
    (hDust : IsCompact Dust) (hTD : IsTotallyDisconnected Dust) (hdust : π '' Gᶜ ⊆ Dust)
    (hU : IsSigmaCompact U) (hdense : Dense U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags) (b : Sphere) (hb : b ∈ Flags)
    (hboundary : M \ interior M ⊆ U) (hMS : M \ {b} ⊆ S)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (μ ν : ProbabilityMeasure C(PathTime, Sphere)) (hred : IsSubarcLawReduction μ ν)
    (hη : η.map measurable_subtype_coe.aemeasurable = ν)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ (interior M \ {b})))
    (hinj : InjOn F (interior M \ {b}))
    (hmiss : ∀ x ∈ (Uᶜ \ Flags) ∩ S, ∀ᵐ γ : K ∂((η.map hf.aemeasurable : ProbabilityMeasure K) : Measure K),
      F x ∉ range γ.val)
    {I : Type*} (V : I → Set Sphere) (hV : ∀ i, IsOpen (V i))
    (hVS : ∀ i, closure (V i) ⊆ S) (hbV : ∀ i, b ∉ V i)
    (hcover : M \ {b} ⊆ ⋃ i, V i)
    (a B : I → ℝ) (u : I → Sphere → ℝ)
    (hbound : ∀ i x, x ∈ U → |u i x| ≤ B i)
    (hlog : ∀ i, ContinuousOn (fun x => logarithmicCutChart (a i) (F x)) (closure (V i)))
    (htrans : ∀ i j x, x ∈ V i → x ∈ V j →
      ∃ k : ℤ, u j =ᶠ[𝓝[U] x] fun y => u i y + k)
    (error : Sphere → ℝ) (herror : ∀ x ∈ Uᶜ \ Flags, Tendsto error (𝓝[U] x) (𝓝 0))
    (hu : ∀ i x, x ∈ V i → u i x =
      meanGeometricIndex hsch K hKS (η.map hf.aemeasurable)
        (upperHalfPlaneClamp (logarithmicCutChart (a i) (F x))) + error x)
    (hclosed : IsClosed (periodBandGraph U M b V u))
    (R : ℕ → Set (Sphere × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (hlength : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (μH[1] : Measure Y) (G ∩ π ⁻¹' {x | (x, t) ∈ R i}) < ∞)
    (hgeneric : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, t) ∈ R i} γ
        ∂(μ : Measure C(PathTime, Sphere))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
        ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), (x, t) ∈ R i)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (Uᶜ \ Flags) (periodBandGraph U M b V u) R labels) = 0 := by
  have hbfree : b ∉ Uᶜ \ Flags := fun hx => hx.2 hb
  have hWS : interior M \ {b} ⊆ S := fun x hx => hMS ⟨interior_subset hx.1, hx.2⟩
  have hsupport : ∀ x ∈ Uᶜ \ Flags, ∀ t, (x, t) ∈ periodBandGraph U M b V u →
      x ∈ interior M \ {b} := by
    intro x hx t ht
    refine ⟨?_, fun he => hx.2 (he ▸ hb)⟩
    by_contra hn
    exact hx.1 (hboundary ⟨ht.1, hn⟩)
  rw [← freeComponentFailure_inter_eq_of_support (Uᶜ \ Flags) (interior M \ {b})
    (periodBandGraph U M b V u) R labels hsupport]
  apply subarc_mean_circle_compatibility hsch hsep hLusin π hπ hsurj hfiber
    hG hDust hTD hdust hU hFlags hdisj (isOpen_interior.sdiff isClosed_singleton)
    harcs A K hK hKS η F f hf hmap μ ν hred hη
    (fun x hx => h0 x (hWS hx)) (fun x hx => h1 x (hWS hx)) hF hinj
    R hR hlength hgeneric (periodBandGraph U M b V u) hclosed _ n labels
  intro x hx t
  rw [period_graph_mean_free_value hsch hsep K hK hKS (η.map hf.aemeasurable) F U M S
    (Uᶜ \ Flags) hdense b hbfree h0 h1 hmiss V hV hVS hbV hcover a B u
    hbound hlog htrans error herror hu x hx.1 t]
  exact and_iff_right (interior_subset hx.2.1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanPeriodConsequences ===
section
open Set Function Filter MeasureTheory Classical
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem SmoothMeanPeriodData.incidence_le_hit
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (G U S M : Set Sphere) (hU : IsOpen U) (hdense : Dense U) (b : Sphere)
    (hbS : b ∉ S) (hMS : M \ {b} ⊆ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (π : Sphere → Sphere)
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π) (x : Sphere) :
    volume {θ | (x, θ) ∈ periodBandGraph U M b Q.patch Q.branch} ≤
      if x = b then 1 else (η : Measure A) {γ | x ∈ range γ.val} := by
  classical
  exact mean_period_graph_incidence_le_hit hsch hsep A K hK hKS η F f hf hmap
    U M S hU hdense b h0 h1
    (fun x hx γ => (hF γ).mono (union_subset_union Subset.rfl
      (singleton_subset_iff.mpr (hMS ⟨hx.1, fun he => hx.2 (Or.inr he)⟩))))
    Q.patch Q.patch_open Q.patch_closure
    (fun i hi => hbS (Q.patch_closure i (subset_closure hi)))
    (hMS.trans Q.cover) Q.angle Q.bound Q.branch (fun i x _ => Q.bounded i x)
    Q.continuous Q.log_continuous Q.transition Q.error
    (fun x hx => (Q.error_vanishes x hx.2).mono_left nhdsWithin_le_nhds) Q.branch_value x
theorem SmoothMeanPeriodData.compatibility
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (π : Sphere → Sphere) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G U Dust Flags S M : Set Sphere} (hG : IsOpen G)
    (hDust : IsCompact Dust) (hTD : IsTotallyDisconnected Dust) (hdust : π '' Gᶜ ⊆ Dust)
    (hU : IsSigmaCompact U) (hdense : Dense U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags) (b : Sphere) (hb : b ∈ Flags) (hbS : b ∉ S)
    (hboundary : M \ interior M ⊆ U) (hMS : M \ {b} ⊆ S)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (μ ν : ProbabilityMeasure C(PathTime, Sphere)) (hred : IsSubarcLawReduction μ ν)
    (hη : η.map measurable_subtype_coe.aemeasurable = ν)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (hmiss : ∀ x ∈ (Uᶜ \ Flags) ∩ S, ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val)
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    (R : ℕ → Set (Sphere × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (hlength : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (μH[1] : Measure Sphere) (G ∩ π ⁻¹' {x | (x, t) ∈ R i}) < ∞)
    (hgeneric : ∀ i, ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, t) ∈ R i} γ
        ∂(μ : Measure C(PathTime, Sphere))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
        ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), (x, t) ∈ R i)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (Uᶜ \ Flags) (periodBandGraph U M b Q.patch Q.branch) R labels) = 0 := by
  have hWS : interior M \ {b} ⊆ S := fun x hx => hMS ⟨interior_subset hx.1, hx.2⟩
  exact mean_period_graph_compatibility hsch hsep hLusin π hπ hsurj hfiber hG
    hDust hTD hdust hU hdense hFlags hdisj b hb hboundary hMS harcs A K hK hKS η F f hf hmap
    μ ν hred hη h0 h1 (fun γ => (hF γ).mono (union_subset_union Subset.rfl hWS))
    (hinj.mono hWS)
    (fun x hx => mapped_arc_point_avoidance A K η F f hf hmap x
      (fun γ => (hF γ).mono (union_subset_union Subset.rfl (singleton_subset_iff.mpr hx.2)))
      (hmiss x hx))
    Q.patch Q.patch_open Q.patch_closure
    (fun i hi => hbS (Q.patch_closure i (subset_closure hi))) (hMS.trans Q.cover)
    Q.angle Q.bound Q.branch (fun i x _ => Q.bounded i x) Q.log_continuous Q.transition
    Q.error (fun x hx => (Q.error_vanishes x hx.1).mono_left nhdsWithin_le_nhds)
    Q.branch_value Q.closed R hR hlength hgeneric n labels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanGraphGeometry ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem SmoothMeanPeriodData.branch_width_le_hit
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    (i : Q.Index) {x : Sphere} (hx : x ∈ M \ U) (hxi : x ∈ Q.patch i) :
    limsup (Q.branch i) (𝓝[U] x) - liminf (Q.branch i) (𝓝[U] x) ≤
      (η : Measure A).real {γ | x ∈ range γ.val} := by
  have hxS : x ∈ S := Q.patch_closure i (subset_closure hxi)
  let L : Sphere → ClosedUpperHalfPlane := fun z =>
    upperHalfPlaneClamp (logarithmicCutChart (Q.angle i) (F z))
  have hLC : ContinuousAt L x := continuous_upperHalfPlaneClamp.continuousAt.comp
    ((Q.log_continuous i).continuousAt
      (mem_of_superset ((Q.patch_open i).mem_nhds hxi) subset_closure))
  have him : 0 < (logarithmicCutChart (Q.angle i) (F x)).im :=
    logarithmicCutChart_im_pos (Q.angle i) (h0 x hxS) (h1 x hx)
  have hLv : (L x).val = logarithmicCutChart (Q.angle i) (F x) :=
    upperHalfPlaneClamp_val him.le
  have hproj : diskRayProjection (L x).val = F x := by
    rw [hLv]
    exact logarithmicCutChart_projection (Q.angle i) (h0 x hxS)
  have heq : (fun z => Q.branch i z - meanGeometricIndex hsch K hKS (η.map hf.aemeasurable) (L z))
      =ᶠ[𝓝[U] x] Q.error := by
    filter_upwards [nhdsWithin_le_nhds ((Q.patch_open i).mem_nhds hxi)] with z hz
    rw [Q.branch_value i z hz]
    exact add_sub_cancel_left _ _
  have herr := ((Q.error_vanishes x hx.2).mono_left nhdsWithin_le_nhds).congr' heq.symm
  exact (perturbed_mapped_mean_bands hsch hsep A K hK hKS η F f hf hmap x
    (fun γ => (hF γ).mono (union_subset_union Subset.rfl (singleton_subset_iff.mpr hxS)))
    U x (by rw [hdense.closure_eq]; trivial) L hLC.continuousWithinAt
    (by simpa only [hLv] using him) hproj (Q.branch i) herr).2.2
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem SmoothMeanPeriodData.free_fiber_subsingleton
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (Free : Set Sphere) (hFree : Free ⊆ Uᶜ) (hb : b ∉ Free)
    (hMS : M \ {b} ⊆ S) (hbS : b ∉ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hmiss : ∀ x ∈ Free ∩ S, ∀ᵐ γ : K ∂(η : Measure K), F x ∉ range γ.val)
    {x : Sphere} (hx : x ∈ Free) :
    {θ : UnitAddCircle | (x, θ) ∈ periodBandGraph U M b Q.patch Q.branch}.Subsingleton := by
  have heq (θ : UnitAddCircle) := period_graph_mean_free_value hsch hsep K hK hKS η F
    U M S Free hdense b hb h0 h1 hmiss Q.patch Q.patch_open Q.patch_closure
    (fun i hi => hbS (Q.patch_closure i (subset_closure hi)))
    (hMS.trans Q.cover) Q.angle Q.bound Q.branch (fun i y _ => Q.bounded i y)
    Q.log_continuous Q.transition Q.error
    (fun y hy => (Q.error_vanishes y (hFree hy)).mono_left nhdsWithin_le_nhds)
    Q.branch_value x hx θ
  intro s hs t ht
  exact ((heq s).mp hs).2.symm.trans ((heq t).mp ht).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanPhysicalBranches ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem SmoothMeanPeriodData.branch_physical_projection
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} {b : Sphere} {π : Sphere → Sphere}
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (i : Q.Index) {z : ℂ} (hz : (z : Sphere) ∈ G) (hi : π (z : Sphere) ∈ Q.patch i) :
    (Q.branch i (π (z : Sphere)) : UnitAddCircle) = Q.physical z := by
  have hs : π (z : Sphere) ∈ S := Q.patch_closure i (subset_closure hi)
  rw [Q.branch_value i _ hi, Q.physical_value z hz hs, AddCircle.coe_add]
  congr 1
  rw [← diskMeanCircle_projection hsch hsep K hK hKS η,
    upperHalfPlaneClamp_val (logarithmicCutChart_nonneg (Q.angle i) (h1 _ hs)),
    logarithmicCutChart_projection (Q.angle i) (h0 _ hs)]
 theorem SmoothMeanPeriodData.branch_physical_smooth
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} (hG : IsOpen G) {b : Sphere}
    {π : Sphere → Sphere} (hπ : Continuous π)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π) (i : Q.Index) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => Q.branch i (π (z : Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' Q.patch i) := by
  have hO : IsOpen (((↑) : ℂ → Sphere) ⁻¹' G ∩
      (fun z : ℂ => π (z : Sphere)) ⁻¹' Q.patch i) :=
    (hG.preimage OnePoint.continuous_coe).inter
      ((Q.patch_open i).preimage (hπ.comp OnePoint.continuous_coe))
  apply contDiffOn_real_lift hO
    (fun z hz => Q.physical_smooth z
      ⟨hz.1, Q.patch_closure i (subset_closure hz.2)⟩)
    (Q.branch_smooth i).continuousOn
  intro z hz
  exact Q.branch_physical_projection hsch hsep K hK hKS η F h0 h1 i hz.1 hz.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GraphGridCompatibility ===
section
open Set Function Filter MeasureTheory
namespace CircleDomainRigidity.FiniteTransfer
public def reciprocalGraphLevel (R : Set (Sphere × UnitAddCircle))
    (θ : ℝ) (N : ℕ) (k : Fin (N + 1)) : Set Sphere :=
  {x | (x, ((θ + (k.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)) ∈ R}
public def OrderedGraphGridCompatibility {S : Type*} {n : ℕ}
    (R : Fin n → Set (Sphere × UnitAddCircle)) (θ : Fin n → ℝ) (N : ℕ)
    (A : Set Sphere) (σ : S → Sphere) : Prop :=
  ∀ x ∈ A, x ∉ range σ → ∀ j : Fin n,
    x ∈ ⋃ k, reciprocalGraphLevel (R j) (θ j) N k →
    ∀ I : Finset (Fin n), (∀ i ∈ I, i.val < j.val) → ∀ k : Fin n → Fin (N + 1),
      ¬ (connectedComponentIn
        (⋃ i ∈ I, reciprocalGraphLevel (R i) (θ i) N (k i)) x).Nontrivial
 theorem isClosed_reciprocalGraphLevel
    {R : Set (Sphere × UnitAddCircle)} (hR : IsClosed R)
    (θ : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    IsClosed (reciprocalGraphLevel R θ N k) :=
  hR.preimage (continuous_id.prodMk continuous_const)
theorem ae_ordered_graph_grid_compatibility
    {S : Type*} {n : ℕ}
    (R : Fin n → Set (Sphere × UnitAddCircle)) (B : Set Sphere) (σ : S → Sphere)
    (hnull : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (B \ range σ) (R j)
          R labels) = 0)
    (N : ℕ) :
    ∀ᵐ θ ∂reciprocalGridLaw n N, OrderedGraphGridCompatibility R θ N B σ := by
  classical
  let E (d : ℕ) (labels : Fin (d + 1) → Fin n) :
      Set (UnitAddCircle × (Fin d → UnitAddCircle)) :=
    if h : ∀ i : Fin d, (labels i.succ).val < (labels 0).val then
      freeComponentFailure (B \ range σ) (R (labels 0))
        R (fun i => labels i.succ)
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
  have hnot : (t, τ) ∉ freeComponentFailure (B \ range σ) (R j)
      R e := by
    simpa only [E, dif_pos hlt, labels, offsets, Fin.cons_zero, Fin.cons_succ,
      Int.cast_natCast, t, τ] using hav
  apply hnot
  refine ⟨(x, t, τ), ⟨⟨hxB, hxσ⟩, hxj, ?_⟩, rfl⟩
  change (connectedComponentIn
    {z | (z, τ) ∈ finiteLevelUnionGraph R e} x).Nontrivial
  have hset : {z | (z, τ) ∈ finiteLevelUnionGraph R e} =
      ⋃ i ∈ I, reciprocalGraphLevel (R i) (θ i) N (k i) := by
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


-- === MOD: OAI.Analysis.CircleDomains.Topology.GraphFillingDisks ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity.FiniteTransfer
 theorem reciprocalGraphLevel_unique_of_subsingleton
    {R : Set (Sphere × UnitAddCircle)} {x : Sphere} {θ : ℝ} {N : ℕ}
    (htrace : {t : UnitAddCircle | (x, t) ∈ R}.Subsingleton)
    {k l : Fin (N + 1)} (hk : x ∈ reciprocalGraphLevel R θ N k)
    (hl : x ∈ reciprocalGraphLevel R θ N l) : k = l :=
  reciprocal_circle_levels_injective θ N (htrace hk hl)
 theorem latticeBandIncidence_of_reciprocalGraphLevel
    {R : Set (Sphere × UnitAddCircle)} {x : Sphere} {θ a b : ℝ} {N : ℕ}
    (hband : {t : UnitAddCircle | (x, t) ∈ R} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc a b)
    {k : Fin (N + 1)} (hk : x ∈ reciprocalGraphLevel R θ N k) :
    θ ∈ latticeBandIncidence (reciprocalGridStep N) a b := by
  obtain ⟨r, hr, heq⟩ := hband hk
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 _ _).mp heq
  refine ⟨(k.val : ℤ) + m * (N + 1), ?_⟩
  have hden : ((N : ℝ) + 1) * reciprocalGridStep N = 1 := by
    simpa only [mul_comm] using reciprocalGridStep_mul_denominator N
  have hval : θ + (((k.val : ℤ) + m * (N + 1) : ℤ) : ℝ) * reciprocalGridStep N = r := by
    push_cast
    calc
      _ = θ + (k.val : ℝ) * reciprocalGridStep N +
          (m : ℝ) * (((N : ℝ) + 1) * reciprocalGridStep N) := by ring
      _ = r := by rw [hden]; simpa only [mul_one] using hm.symm
  exact hval.symm ▸ hr
theorem no_two_flagged_graph_grids_outside_terminals
    {n N : ℕ} {P S : Type*}
    (R : Fin n → Set (Sphere × UnitAddCircle)) (σ : S → Sphere)
    (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {t : UnitAddCircle | (σ s, t) ∈ R i} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a i s) (b i s))
    {s : S} (hs : s ∉ gridTerminalIndices F (reciprocalGridStep N) pairs a b θ)
    {i j : Fin n} (hij : i ≠ j)
    (hi : σ s ∈ ⋃ k, reciprocalGraphLevel (R i) (θ i) N k)
    (hj : σ s ∈ ⋃ k, reciprocalGraphLevel (R j) (θ j) N k) : False := by
  obtain ⟨p, hp⟩ := hpairs i j hij
  obtain ⟨k, hk⟩ := mem_iUnion.mp hi
  obtain ⟨l, hl⟩ := mem_iUnion.mp hj
  apply hs
  right
  refine ⟨p, ?_⟩
  change θ (pairs p).1 ∈ latticeBandIncidence _ _ _ ∧
    θ (pairs p).2 ∈ latticeBandIncidence _ _ _
  rcases hp with hp | hp
  · rw [hp]
    exact ⟨latticeBandIncidence_of_reciprocalGraphLevel (hband i s) hk,
      latticeBandIncidence_of_reciprocalGraphLevel (hband j s) hl⟩
  · rw [hp]
    exact ⟨latticeBandIncidence_of_reciprocalGraphLevel (hband j s) hl,
      latticeBandIncidence_of_reciprocalGraphLevel (hband i s) hk⟩
theorem lower_obstacle_singleton_of_compatible_graphs
    {n N : ℕ} {P S : Type*}
    (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (σ : S → Sphere) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {t : UnitAddCircle | (σ s, t) ∈ R i} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a i s) (b i s))
    {B A : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B) (hAB : A ⊆ B)
    (hnoterm : Disjoint A (σ '' gridTerminalIndices F (reciprocalGridStep N) pairs a b θ))
    (hfree : ∀ x ∈ A, x ∉ range σ → ∀ i,
      {t : UnitAddCircle | (x, t) ∈ R i}.Subsingleton)
    (hcompat : OrderedGraphGridCompatibility R θ N A σ)
    (j : Fin n) {x : Sphere}
    (hx : x ∈ A ∩ ⋃ k, reciprocalGraphLevel (R j) (θ j) N k) :
    connectedComponentIn
      (B ∪ ⋃ i : Fin n, ⋃ (_ : i.val < j.val), ⋃ k,
        reciprocalGraphLevel (R i) (θ i) N k) x = {x} := by
  let L : Fin n → Fin (N + 1) → Set Sphere := fun i k =>
    reciprocalGraphLevel (R i) (θ i) N k
  have hL (i : Fin n) (k : Fin (N + 1)) : IsClosed (L i k) :=
    isClosed_reciprocalGraphLevel (hR i) (θ i) N k
  by_cases hflag : x ∈ range σ
  · obtain ⟨s, rfl⟩ := hflag
    have hs : s ∉ gridTerminalIndices F (reciprocalGridStep N) pairs a b θ := by
      intro hs
      exact Set.disjoint_left.mp hnoterm hx.1 ⟨s, hs, rfl⟩
    have hlower : σ s ∉ ⋃ i : Fin n, ⋃ (_ : i.val < j.val), ⋃ k, L i k := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨hij, hi⟩ := mem_iUnion.mp hi
      exact no_two_flagged_graph_grids_outside_terminals R σ a b θ pairs hpairs F hband hs
        (fun heq => (ne_of_lt hij) (congrArg Fin.val heq)) hi hx.2
    rw [union_comm]
    apply component_union_dust_eq_singleton
      (isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite
        (fun _ => isClosed_iUnion_of_finite (hL i)))) hB hTD (Or.inr (hAB hx.1))
    exact fun h => (hlower h).elim
  · let e : Fin j.val → Fin n := fun i => ⟨i.val, i.isLt.trans j.isLt⟩
    have heq : (⋃ i : Fin j.val, ⋃ k, L (e i) k) =
        ⋃ i : Fin n, ⋃ (_ : i.val < j.val), ⋃ k, L i k := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hy⟩
        exact mem_iUnion₂.mpr ⟨e i, i.isLt, hy⟩
      · intro hy
        obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
        exact mem_iUnion.mpr ⟨⟨i.val, hi⟩, hy⟩
    have hwhole : connectedComponentIn ((⋃ i : Fin j.val, ⋃ k, L (e i) k) ∪ B) x = {x} := by
      apply component_lower_grid_union_dust_eq_singleton (fun i k => L (e i) k)
        (fun i k => hL (e i) k) hB hTD (hAB hx.1)
      · intro i k l hk hl
        exact reciprocalGraphLevel_unique_of_subsingleton (hfree x hx.1 hflag (e i)) hk hl
      · intro I k hnon
        let k' : Fin n → Fin (N + 1) := fun i => if hi : i.val < j.val then k ⟨i.val, hi⟩ else 0
        have hsmall : ∀ i ∈ I.image e, i.val < j.val := by
          intro i hi
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
          exact r.isLt
        apply hcompat x hx.1 hflag j hx.2 (I.image e) hsmall k'
        apply hnon.mono (connectedComponentIn_mono x ?_)
        intro y hy
        obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
        apply mem_iUnion₂.mpr
        refine ⟨e i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
        simpa only [k', e, dif_pos i.isLt] using hy
    rw [union_comm, ← heq]
    exact hwhole
theorem exists_filling_disks_of_compatible_graphs
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {n N : ℕ} {P S : Type*} (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (σ : S → Sphere) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {t : UnitAddCircle | (σ s, t) ∈ R i} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a i s) (b i s))
    {B A W : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (hnoterm : Disjoint A (σ '' gridTerminalIndices F (reciprocalGridStep N) pairs a b θ))
    (hfree : ∀ x ∈ A, x ∉ range σ → ∀ i,
      {t : UnitAddCircle | (x, t) ∈ R i}.Subsingleton)
    (hcompat : OrderedGraphGridCompatibility R θ N A σ) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ k : ℕ, ∀ j : Fin n, j.val ≠ k →
          Disjoint (frontier (jordanInterior (H i)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalGraphLevel (R j) (θ j) N l)) := by
  classical
  let L : Fin n → Set Sphere := fun j => ⋃ k, reciprocalGraphLevel (R j) (θ j) N k
  let J : ℕ → Set Sphere := fun j => if hj : j < n then L ⟨j, hj⟩ else ∅
  have hJ (j : ℕ) : IsClosed (J j) := by
    by_cases hj : j < n
    · simpa only [J, dif_pos hj] using
        (isClosed_iUnion_of_finite (fun k =>
          isClosed_reciprocalGraphLevel (hR ⟨j, hj⟩) (θ ⟨j, hj⟩) N k))
    · simp only [J, dif_neg hj, isClosed_empty]
  have hlower (j : Fin n) : (⋃ k ∈ Finset.range j.val, J k) =
      ⋃ i : Fin n, ⋃ (_ : i.val < j.val), L i := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      have hkj := Finset.mem_range.mp hk
      have hkn := hkj.trans j.isLt
      exact mem_iUnion₂.mpr ⟨⟨k, hkn⟩, hkj, by simpa only [J, dif_pos hkn] using hx⟩
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr hi,
        by simpa only [J, dif_pos i.isLt] using hx⟩
  have hsingle (j : ℕ) (hj : j < n) (x : Sphere) (hx : x ∈ A ∩ J j) :
      connectedComponentIn (B ∪ ⋃ k ∈ Finset.range j, J k) x = {x} := by
    rw [hlower ⟨j, hj⟩]
    apply lower_obstacle_singleton_of_compatible_graphs R hR σ a b θ pairs
      hpairs F hband hB hTD hAB hnoterm hfree hcompat ⟨j, hj⟩
    simpa only [J, dif_pos hj] using hx
  obtain ⟨m, H, γ, hc, hd, hcurves⟩ := exists_finite_filling_disks hsard hschoenflies
    G π hπ hclosed hsurj hr hB hTD J hJ hbad n hA hAB hBA hW hAW hinfty hsingle
  refine ⟨m, H, γ, hc, hd, ?_⟩
  intro i
  obtain ⟨hi, hsm, hemb, hfront, hb, k, hk⟩ := hcurves i
  refine ⟨hi, hsm, hemb, hfront, hb, k, ?_⟩
  intro j hj
  simpa only [J, dif_pos j.isLt] using hk j.val j.isLt hj
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GraphBoundaryBranches ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem graph_branch_avoids_lattice_on_real_boundary
    (R : Set (Sphere × UnitAddCircle)) (q : ℂ → Sphere) (H : ℂ ≃ₜ ℂ)
    (u : (ℝ × ℝ) → ℝ)
    (hgraph : ∀ z ∈ frontier (jordanInterior H),
      (q z, (u (Complex.equivRealProdCLM z) : UnitAddCircle)) ∈ R)
    {N : ℕ} {θ : ℝ}
    (havoid : Disjoint (frontier (jordanInterior H))
      (q ⁻¹' (⋃ j, reciprocalGraphLevel R θ N j))) :
    Disjoint (u '' frontier (realJordanInterior H)) (shiftedLattice (reciprocalGridStep N) θ) := by
  apply Set.disjoint_left.mpr
  rintro r ⟨x, hx, rfl⟩ hr
  rw [frontier_realJordanInterior] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨j, hj⟩ := exists_reciprocal_level_of_mem_lattice hr
  apply Set.disjoint_left.mp havoid hz
  refine mem_iUnion.mpr ⟨j, ?_⟩
  change (q z, ((θ + (j.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)) ∈ R
  rw [← hj]
  exact hgraph z hz
 theorem exists_masked_graph_boundary_active
    {I : Type*} {n N : ℕ} (hn : 0 < n)
    (R : Fin n → Set (Sphere × UnitAddCircle)) (q : ℂ → Sphere)
    (H : I → ℂ ≃ₜ ℂ) (u : I → Fin n → (ℝ × ℝ) → ℝ)
    (present : I → Fin n → Prop)
    (hgraph : ∀ i l, present i l → ∀ z ∈ frontier (jordanInterior (H i)),
      (q z, (u i l (Complex.equivRealProdCLM z) : UnitAddCircle)) ∈ R l)
    (θ : Fin n → ℝ)
    (hgrid : ∀ i, ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (jordanInterior (H i)))
        (q ⁻¹' (⋃ j, reciprocalGraphLevel (R l) (θ l) N j))) :
    ∃ active : I → Fin n, ∀ i l, present i l → l ≠ active i →
      Disjoint (u i l '' frontier (realJordanInterior (H i)))
        (shiftedLattice (reciprocalGridStep N) (θ l)) := by
  have hex (i : I) : ∃ a : Fin n, ∀ l, l ≠ a →
      (present i l → Disjoint (u i l '' frontier (realJordanInterior (H i)))
        (shiftedLattice (reciprocalGridStep N) (θ l))) := by
    apply exists_active_coordinate_of_single_exception hn
    obtain ⟨k, hk⟩ := hgrid i
    refine ⟨k, fun l hl hp => ?_⟩
    exact graph_branch_avoids_lattice_on_real_boundary (R l) q (H i) (u i l)
      (hgraph i l hp) (hk l hl)
  choose a ha using hex
  exact ⟨a, fun i l hp hl => ha i l hl hp⟩
end CircleDomainRigidity.FiniteTransfer
namespace CircleDomainRigidity
open FiniteTransfer
 theorem SmoothMeanPeriodData.physical_mem_graph
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : MeasureTheory.ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} {b : Sphere} {π : Sphere → Sphere}
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    {z : ℂ} (hzG : (z : Sphere) ∈ G) (hzU : π (z : Sphere) ∈ U)
    (hzM : π (z : Sphere) ∈ M) (hzS : π (z : Sphere) ∈ S) :
    (π (z : Sphere), Q.physical z) ∈ periodBandGraph U M b Q.patch Q.branch := by
  exact (Q.domain_value _ hzU _).mpr ⟨hzM, (Q.physical_value z hzG hzS).symm⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SubordinateMaskedBranches ===
section
open Set Function Filter Classical
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem exists_subordinate_masked_branches
    {I : Type*} {n : ℕ} (L : Fin n → Type*)
    (G K : Set (ℝ × ℝ)) (hG : IsOpen G) (hK : IsClosed K)
    (M : Fin n → Set (ℝ × ℝ)) (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (P : ∀ l, L l → Set (ℝ × ℝ))
    (v : ∀ l, L l → (ℝ × ℝ) → ℝ)
    (hv : ∀ l a, ContDiffOn ℝ ∞ (v l a) (G ∩ P l a))
    (hproj : ∀ l a x, x ∈ G ∩ P l a → (v l a x : UnitAddCircle) = f l x)
    (B Nbh : I → Set (ℝ × ℝ)) (hNbh : ∀ i, IsOpen (Nbh i))
    (hBN : ∀ i, B i ⊆ Nbh i)
    (hbranch : ∀ i l, Disjoint (Nbh i) (M l) ∨ ∃ a, Nbh i ⊆ interior (M l) ∩ P l a)
    (χ : (ℝ × ℝ) → ℝ)
    (hBG : ∀ i, B i ⊆ G) (hBK : ∀ i, Disjoint (B i) K)
    (hBχ : ∀ i, B i ⊆ interior {x | χ x = 1}) :
    ∃ (O : I → Set (ℝ × ℝ)) (present : I → Fin n → Prop)
      (u : I → Fin n → (ℝ × ℝ) → ℝ),
      (∀ i, IsOpen (O i) ∧ B i ⊆ O i ∧ O i ⊆ G ∧ Disjoint (O i) K ∧
        ∀ x ∈ O i, χ x = 1) ∧
      (∀ i l, ¬present i l → Disjoint (O i) (M l)) ∧
      (∀ i l, present i l → ContDiffOn ℝ ∞ (u i l) (O i)) ∧
      (∀ i l, present i l → ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x) ∧
      ∀ i l, present i l → O i ⊆ interior (M l) := by
  let present (i : I) (l : Fin n) : Prop := ¬Disjoint (Nbh i) (M l)
  have ha (i : I) (l : Fin n) (h : present i l) : ∃ a, Nbh i ⊆ interior (M l) ∩ P l a :=
    (hbranch i l).resolve_left h
  let u (i : I) (l : Fin n) : (ℝ × ℝ) → ℝ :=
    if h : present i l then v l (Classical.choose (ha i l h)) else fun _ => 0
  let O (i : I) := ((G ∩ Nbh i) ∩ interior {x | χ x = 1}) ∩ Kᶜ
  have hON (i : I) : O i ⊆ Nbh i := fun _ hx => hx.1.1.2
  refine ⟨O, present, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨((hG.inter (hNbh i)).inter isOpen_interior).inter hK.isOpen_compl,
      ?_, fun _ hx => hx.1.1.1, ?_, fun x hx => (show x ∈ {y | χ y = 1} from interior_subset hx.1.2)⟩
    · intro x hx
      exact ⟨⟨⟨hBG i hx, hBN i hx⟩, hBχ i hx⟩,
        fun hk => Set.disjoint_left.mp (hBK i) hx hk⟩
    · exact disjoint_compl_left.mono_left inter_subset_right
  · intro i l h
    exact (not_not.mp h).mono_left (hON i)
  · intro i l h
    simp only [u, dif_pos h]
    apply (hv l (Classical.choose (ha i l h))).mono
    intro x hx
    exact ⟨hx.1.1.1, (Classical.choose_spec (ha i l h) (hON i hx)).2⟩
  · intro i l h x hx
    simp only [u, dif_pos h]
    exact hproj l (Classical.choose (ha i l h)) x
      ⟨hx.1.1.1, (Classical.choose_spec (ha i l h) (hON i hx)).2⟩
  · intro i l h x hx
    exact (Classical.choose_spec (ha i l h) (hON i hx)).1
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PrincipalSubordinateGraphTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_subordinate_graph_transfer
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {J : Type*} [Finite J] (T : J → ℂ ≃ₜ ℂ)
    (hTdisj : Pairwise (Disjoint on fun j => closure (jordanInterior (T j))))
    {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G K : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (hcover : realChartDomain (completedRegion T) ⊆ G ∪ ⋃ i, D i)
    (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (G ∩ interior (M l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2 (volume.restrict (G ∩ M l)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχzero : ∀ᶠ x in 𝓝ˢ K, χ x = 0)
    (L : Fin n → Type*) (P : ∀ l, L l → Set (ℝ × ℝ))
    (v : ∀ l, L l → (ℝ × ℝ) → ℝ)
    (hv : ∀ l a, ContDiffOn ℝ ∞ (v l a) (G ∩ P l a))
    (hproj : ∀ l a x, x ∈ G ∩ P l a → (v l a x : UnitAddCircle) = f l x)
    (Nbh : I → Set (ℝ × ℝ)) (hNbh : ∀ i, IsOpen (Nbh i))
    (hBN : ∀ i, frontier (D i) ⊆ Nbh i)
    (hbranch : ∀ i l, Disjoint (Nbh i) (M l) ∨
      ∃ a, Nbh i ⊆ interior (M l) ∩ P l a)
    (hBG : ∀ i, frontier (D i) ⊆ G)
    (hBK : ∀ i, Disjoint (frontier (D i)) K)
    (hBχ : ∀ i, frontier (D i) ⊆ interior {x | χ x = 1})
    (R : Fin n → Set (Sphere × UnitAddCircle)) (q : (ℝ × ℝ) → Sphere)
    (hgraph : ∀ l x, x ∈ G ∩ interior (M l) → (q x, f l x) ∈ R l)
    (N : ℕ) (θ : Fin n → ℝ)
    (hgrid : ∀ i, ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (D i)) (q ⁻¹' (⋃ j, reciprocalGraphLevel (R l) (θ l) N j)))
    (hvi : ∀ k, IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N
      (staircaseWidth (reciprocalGridStep N) k) θ)) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop, (∫ z in G \ K, maskedCircleWedges M
      (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < ε / 2)
    (k₀ : ℕ) :
    ∃ f₀ : Fin n → (ℝ × ℝ) → UnitAddCircle,
      (∀ l, f₀ l =ᶠ[𝓝ˢ (M l)] f l) ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ l, f₀ l z = f l z) ∧
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → UnitAddCircle)
      (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric)
      (V : Set Sphere) (φ φi : Sphere → Sphere),
      k₀ ≤ k ∧ IsMaskedFilledCircleFamily D (G ∪ ⋃ i, D i) M
        (circleCutoffFamily f₀ χ N (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = f i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (realChartDomain (completedRegion T) \ K) ∩ M i,
        fieldEnergy (circleGradient (F i)) g z) < ε ∧
      (∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (realChartDomain (completedRegion T) \ E) ∩ M i,
          fieldEnergy (circleGradient (F i)) g z) <
        (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (f i))
          (fun z => sphericalMetricFactor z • 1) z) + ε) ∧
      IsCircleDomain V ∧ IsSmoothSphereEquivalence φ φi (openCompletedRegion T) V ∧
      IsConformalOn φ (sphericalCore K) ∧ IsPrincipalNormalized φ ∧
      (∀ l, IsOpen (sphereRealMap φ '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        SmoothCircleOn (F l ∘ sphereRealMap φi)
          (sphereRealMap φ '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        (∀ x ∈ realChartDomain (openCompletedRegion T) ∩ interior (M l),
          ((F l ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] F l)) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s →
        s ⊆ realChartDomain (openCompletedRegion T) ∩ interior (M l) →
        (∫ y in sphereRealMap φ '' s,
          fieldEnergy (circleGradient (F l ∘ sphereRealMap φi)) (fun _ => 1) y) =
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) := by
  classical
  obtain ⟨O, present, u, hO, habsent, hu, hproj', hOM⟩ :=
    exists_subordinate_masked_branches L G K hG hK M f P v hv hproj
      (fun i => frontier (D i)) Nbh hNbh hBN hbranch χ hBG hBK hBχ
  have hex (i : I) : ∃ a : Fin n, ∀ l, l ≠ a →
      (present i l → Disjoint (u i l '' frontier (D i))
        (shiftedLattice (reciprocalGridStep N) (θ l))) := by
    apply exists_active_coordinate_of_single_exception hn
    obtain ⟨k, hk⟩ := hgrid i
    refine ⟨k, fun l hl hp => ?_⟩
    apply Set.disjoint_left.mpr
    rintro r ⟨x, hx, rfl⟩ hr
    obtain ⟨j, hj⟩ := exists_reciprocal_level_of_mem_lattice hr
    apply Set.disjoint_left.mp (hk l hl) hx
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change (q x, ((θ l + (j.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)) ∈ R l
    rw [← hj, hproj' i l hp x ((hO i).2.1 hx)]
    exact hgraph l x ⟨hBG i hx, hOM i l hp ((hO i).2.1 hx)⟩
  choose active hactive using hex
  exact principal_absent_masked_transfer hcompact hfinite T hTdisj
    D hD hdisj hfrontc hfrontconn hG hK hKc hKG hKQ hcover hKD
    M hM hboundary f hf hf2 χ hχ hχzero O (fun i => (hO i).1)
    (fun i => (hO i).2.1) (fun i => (hO i).2.2.2.2)
    (fun i => (hO i).2.2.2.1) present habsent u hu hproj' N active θ
    (fun i l hp hl => hactive i l hl hp) hvi hgood k₀
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedModelData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure MaskedModelData {J I : Type*} {n : ℕ}
    (T : J → ℂ ≃ₜ ℂ) (H : I → ℂ ≃ₜ ℂ) (G K : Set (ℝ × ℝ))
    (M : Fin n → Set (ℝ × ℝ)) (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ) (ε : ℝ) where
  widthIndex : ℕ
  base : Fin n → (ℝ × ℝ) → UnitAddCircle
  base_mask : ∀ l, base l =ᶠ[𝓝ˢ (M l)] f l
  base_core : ∀ᶠ z in 𝓝ˢ K, ∀ l, base l z = f l z
  functions : Fin n → (ℝ × ℝ) → UnitAddCircle
  filled : IsMaskedFilledCircleFamily (fun i => realJordanInterior (H i))
    (G ∪ ⋃ i, realJordanInterior (H i)) M
    (circleCutoffFamily base χ N (staircaseWidth (reciprocalGridStep N) widthIndex) θ) functions
  extension_contains : realChartDomain (completedRegion T) ⊆ G ∪ ⋃ i, realJordanInterior (H i)
  mask_boundary_core : ∀ l, frontier (M l) ⊆ interior K
  retained : ∀ᶠ z in 𝓝ˢ K, ∀ l, functions l z = f l z
  radius : ℝ
  radius_pos : 0 < radius
  metric : (ℝ × ℝ) → PlanarMetric
  metric_smooth : ContDiff ℝ ∞ metric
  metric_pos : ∀ z, (metric z).PosDef
  metric_core : ∀ᶠ z in 𝓝ˢ K, metric z = sphericalMetricFactor z • 1
  metric_far : ∀ z ∉ Metric.closedBall 0 radius, metric z = sphericalMetricFactor z • 1
  tail : (∑ l : Fin n, ∫ z in (realChartDomain (completedRegion T) \ K) ∩ M l,
    fieldEnergy (circleGradient (functions l)) metric z) < ε
  localized : ∀ l (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ K →
    (∫ z in (realChartDomain (completedRegion T) \ E) ∩ M l,
      fieldEnergy (circleGradient (functions l)) metric z) <
    (∫ z in (G \ E) ∩ M l, fieldEnergy (circleGradient (f l))
      (fun z => sphericalMetricFactor z • 1) z) + ε
  domain : Set Sphere
  forward : Sphere → Sphere
  inverse : Sphere → Sphere
  circle_domain : IsCircleDomain domain
  equivalence : IsSmoothSphereEquivalence forward inverse (openCompletedRegion T) domain
  conformal_core : IsConformalOn forward (sphericalCore K)
  principal : IsPrincipalNormalized forward
  transported : ∀ l, IsOpen (sphereRealMap forward ''
      (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
    SmoothCircleOn (functions l ∘ sphereRealMap inverse)
      (sphereRealMap forward '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
    (∀ x ∈ realChartDomain (openCompletedRegion T) ∩ interior (M l),
      ((functions l ∘ sphereRealMap inverse) ∘ sphereRealMap forward) =ᶠ[𝓝 x] functions l)
  transported_energy : ∀ l (s : Set (ℝ × ℝ)), MeasurableSet s →
    s ⊆ realChartDomain (openCompletedRegion T) ∩ interior (M l) →
    (∫ y in sphereRealMap forward '' s,
      fieldEnergy (circleGradient (functions l ∘ sphereRealMap inverse)) (fun _ => 1) y) =
    ∫ x in s, fieldEnergy (circleGradient (functions l)) metric x
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.LocalMaskNeighborhoods ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem exists_common_mask_branch_neighborhood
    {J : Type*} [Finite J] (I : J → Type*) (U : Set Sphere)
    (M : J → Set Sphere) (hM : ∀ j, IsClosed (M j))
    (hboundary : ∀ j, frontier (M j) ⊆ U)
    (b : J → Sphere) (V : ∀ j, I j → Set Sphere)
    (hV : ∀ j i, IsOpen (V j i))
    (hcover : ∀ j, M j \ {b j} ⊆ ⋃ i, V j i)
    {x : Sphere} (hx : x ∉ U) (hxb : ∀ j, x ≠ b j) :
    ∃ N : Set Sphere, IsOpen N ∧ x ∈ N ∧
      ∀ j, Disjoint N (M j) ∨ ∃ i, N ⊆ interior (M j) ∩ V j i := by
  classical
  have hlocal (j : J) : ∃ N : Set Sphere, IsOpen N ∧ x ∈ N ∧
      (Disjoint N (M j) ∨ ∃ i, N ⊆ interior (M j) ∩ V j i) := by
    by_cases hxm : x ∈ M j
    · have hxi : x ∈ interior (M j) :=
        (mem_interior_iff_notMem_frontier hxm).mpr (fun h => hx (hboundary j h))
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover j ⟨hxm, hxb j⟩)
      exact ⟨interior (M j) ∩ V j i, isOpen_interior.inter (hV j i),
        ⟨hxi, hi⟩, Or.inr ⟨i, Subset.rfl⟩⟩
    · exact ⟨(M j)ᶜ, (hM j).isOpen_compl, hxm, Or.inl disjoint_compl_left⟩
  choose N hNo hxN hchoice using hlocal
  refine ⟨⋂ j, N j, isOpen_iInter_of_finite hNo, mem_iInter.mpr hxN, ?_⟩
  intro j
  have hsub : (⋂ k, N k) ⊆ N j := iInter_subset N j
  rcases hchoice j with hd | ⟨i, hi⟩
  · exact Or.inl (hd.mono_left hsub)
  · exact Or.inr ⟨i, hsub.trans hi⟩
 theorem exists_common_mask_branch_neighborhood_of_subset
    {X J : Type*} [TopologicalSpace X] [Finite J] (I : J → Type*)
    (C : Set X) (M : J → Set X) (hM : ∀ j, IsClosed (M j))
    (V : ∀ j, I j → Set X) (hV : ∀ j i, IsOpen (V j i))
    (hchoice : ∀ j, Disjoint C (M j) ∨ ∃ i, C ⊆ interior (M j) ∩ V j i) :
    ∃ N : Set X, IsOpen N ∧ C ⊆ N ∧
      ∀ j, Disjoint N (M j) ∨ ∃ i, N ⊆ interior (M j) ∩ V j i := by
  have hlocal (j : J) : ∃ N : Set X, IsOpen N ∧ C ⊆ N ∧
      (Disjoint N (M j) ∨ ∃ i, N ⊆ interior (M j) ∩ V j i) := by
    rcases hchoice j with hd | ⟨i, hi⟩
    · exact ⟨(M j)ᶜ, (hM j).isOpen_compl, hd.subset_compl_right,
        Or.inl disjoint_compl_left⟩
    · exact ⟨interior (M j) ∩ V j i, isOpen_interior.inter (hV j i),
        hi, Or.inr ⟨i, Subset.rfl⟩⟩
  choose N hNo hCN hchoiceN using hlocal
  refine ⟨⋂ j, N j, isOpen_iInter_of_finite hNo,
    fun x hx => mem_iInter.mpr (fun j => hCN j hx), ?_⟩
  intro j
  have hsub : (⋂ k, N k) ⊆ N j := iInter_subset N j
  rcases hchoiceN j with hd | ⟨i, hi⟩
  · exact Or.inl (hd.mono_left hsub)
  · exact Or.inr ⟨i, hsub.trans hi⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GraphGeometricCompletion ===
section
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_geometric_completion_for_graphs
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B C : Set Sphere} (hB : IsClosed B) (hBdef : B = π '' Gᶜ)
    (hTD : IsTotallyDisconnected B) (hC : IsCompact C) (hCG : C ⊆ G)
    (hinfty : OnePoint.infty ∈ C)
    {n N : ℕ} {S : Type*} (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (σ : S → Sphere) (hσB : ∀ s, σ s ∈ B)
    (a b : Fin n → S → ℝ) (θ : Fin n → ℝ) (F : Set S)
    (hband : ∀ i s, {t : UnitAddCircle | (σ s, t) ∈ R i} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a i s) (b i s))
    (hfin : (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite)
    (O : (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) → Set Sphere)
    (D : PhysicalTerminalDisks G π B (fun s : gridTerminalIndices F (reciprocalGridStep N)
      upperPair a b θ => σ s) O)
    (hDcore : ∀ i, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (D.H i))) C)
    (hfree : ∀ x ∈ terminalRemainder π B D.H, x ∉ range σ → ∀ i,
      {t : UnitAddCircle | (x, t) ∈ R i}.Subsingleton)
    (hcompat : OrderedGraphGridCompatibility R θ N (terminalRemainder π B D.H) σ) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ i j, Disjoint (closure (jordanInterior (D.H i))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) C) ∧
      π ⁻¹' B ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      C ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ k : ℕ, ∀ i : Fin n, i.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalGraphLevel (R i) (θ i) N l))) := by
  classical
  let : Fintype (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) := hfin.fintype
  have hBC : B ⊆ (π '' C)ᶜ := by
    rw [hBdef]
    exact (quotient_core_safe_open π hπ hC hCG hr).2.1
  obtain ⟨hA, hAB, hBA, hW, hAW, hAinf⟩ :=
    terminal_remainder_safe_region hπ hclosed hsurj hr hB hBC hC hinfty D
  have hpinf (s : gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) :
      σ s ≠ π OnePoint.infty := by
    intro heq
    exact hBC (hσB s) (heq ▸ (show π OnePoint.infty ∈ π '' C from
      ⟨OnePoint.infty, hinfty, rfl⟩))
  have hnoterm : Disjoint (terminalRemainder π B D.H)
      (σ '' gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨s, hs, hσ⟩
    exact Set.disjoint_left.mp (D.remainder_avoids_indices hsurj hpinf) hx ⟨⟨s, hs⟩, hσ⟩
  obtain ⟨m, H, γ, hcover, hdisj, hcurves⟩ := exists_filling_disks_of_compatible_graphs
    hsard hschoenflies G π hπ hclosed hsurj hr R hR σ a b θ
    upperPair upperPair_covers F hband hB hTD hA hAB hBA hW hAW hAinf
    (fun x hx => hBdef.symm ▸ (show π x ∈ π '' Gᶜ from ⟨x, hx, rfl⟩))
    hnoterm hfree hcompat
  have hsafe := filling_closures_avoid_core_and_terminals D.H H
    (fun j => (hcurves j).1)
  have hfill := spherical_remainder_cover_of_physical_cover D.H H B π hAinf hcover
  have htotal := dust_preimage_covered_of_remainder_cover D.H H G B π hsurj hr
    (fun i z hz => (D.frontier_good i z hz).1) hfill
  refine ⟨m, H, γ, hdisj, hsafe.2, hsafe.1, htotal, ?_,
    completionCore_subset_domain D.H H G B π
      (fun x hx => hBdef.symm ▸ (show π x ∈ π '' Gᶜ from ⟨x, hx, rfl⟩)) htotal, ?_⟩
  · intro x hx hbad
    rcases hbad with ht | hf
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp ht
      exact Set.disjoint_left.mp (hDcore i) ⟨z, subset_closure hz, rfl⟩ hx
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hf
      exact Set.disjoint_left.mp (hsafe.1 j) ⟨z, subset_closure hz, rfl⟩ hx
  · intro j
    exact (hcurves j).2
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SubordinateDustCover ===
section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_subordinate_smooth_physical_dust_cover
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B A W : Set Sphere} (_hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (Q : A → Set Sphere) (hQ : ∀ a, IsOpen (Q a)) (haQ : ∀ a, a.val ∈ Q a) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ a : A, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' Q a := by
  classical
  have hlocal (a : A) : ∃ V : Set Sphere, IsOpen V ∧ a.val ∈ V ∧
      closure V ⊆ (W ∩ {π OnePoint.infty}ᶜ) ∩ Q a ∧ IsConnected Vᶜ := by
    apply exists_sphere_neighborhood_connected_compl
      ((hW.inter isClosed_singleton.isOpen_compl).inter (hQ a))
    exact ⟨⟨hAW a.property, fun heq => hinfty (heq ▸ a.property)⟩, haQ a⟩
  choose V hVo haV hVW hVc using hlocal
  obtain ⟨m, C, a, hC, hCd, hCcover⟩ := exists_compact_clopen_refinement hA
    (fun T hT hconn => hTD T (hT.trans hAB) hconn) V hVo haV
  let q : ℂ → Sphere := fun z => π (z : Sphere)
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hCpi (i : Fin m) : π OnePoint.infty ∉ C i := by
    intro h
    exact (hVW (a i) (subset_closure ((hC i).2.2.1 h))).1.2 rfl
  have hCp (i : Fin m) : IsCompact (q ⁻¹' C i) :=
    isCompact_finite_preimage ((hC i).1.isClosed.preimage hπ) (hCpi i)
  have hCpd : Pairwise (Disjoint on fun i => q ⁻¹' C i) := by
    intro i j hij
    exact (hCd hij).preimage q
  have hCsub (i : Fin m) : q ⁻¹' C i ⊆ q ⁻¹' B :=
    preimage_mono ((hC i).2.1.trans hAB)
  have hdiff (i : Fin m) : IsClosed ((q ⁻¹' B) \ (q ⁻¹' C i)) := by
    have heq : B \ C i = (B \ A) ∪ (A \ C i) := by
      apply Set.Subset.antisymm
      · rintro z ⟨hzB, hzC⟩
        by_cases hzA : z ∈ A
        · exact Or.inr ⟨hzA, hzC⟩
        · exact Or.inl ⟨hzB, hzA⟩
      · rintro z (hz | hz)
        · exact ⟨hz.1, fun hzC => hz.2 ((hC i).2.1 hzC)⟩
        · exact ⟨hAB hz.1, hz.2⟩
    have hc : IsClosed (B \ C i) := by
      rw [heq]
      exact hBA.union (hC i).2.2.2
    simpa only [preimage_sdiff] using hc.preimage hq
  have hVpu (i : Fin m) : IsPreconnected (q ⁻¹' V (a i))ᶜ ∧
      ¬ Bornology.IsBounded (q ⁻¹' V (a i))ᶜ := by
    apply physical_exterior_connected_unbounded_of_component_collapse
      G π hπ hclosed hsurj hr (hVo (a i)) (hVc (a i))
    exact fun h => (hVW (a i) h).1.2 rfl
  obtain ⟨f, t, γ, H, s, hs, hcover, hpair, hcurves⟩ :=
    exists_disjoint_dust_contours hsard hschoenflies (fun i => q ⁻¹' C i)
      (fun i => q ⁻¹' V (a i)) (q ⁻¹' B) hCp hCpd hCsub hdiff
      (fun i => (hVo (a i)).preimage hq) (fun i => preimage_mono (hC i).2.2.1)
      (fun i => (hVpu i).1) (fun i => (hVpu i).2)
  let : Fintype s := hs.fintype
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, (fun i => H (e.symm i)), (fun i => γ (e.symm i)), ?_, ?_, ?_⟩
  · intro z hz
    have hzC : q z ∈ ⋃ i, C i := hCcover.symm ▸ hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzC
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hcover (mem_iUnion.mpr ⟨i, hi⟩))
    refine mem_iUnion.mpr ⟨e ⟨p, hp⟩, ?_⟩
    simpa only [e.symm_apply_apply] using hzp
  · intro i j hij
    exact hpair (e.symm i).property (e.symm j).property
      (fun h => hij (e.symm.injective (Subtype.ext h)))
  · intro i
    let p := e.symm i
    obtain ⟨hinside, hsmooth, hemb, hfront, havoid⟩ := hcurves p p.property
    refine ⟨?_, hsmooth, hemb, hfront, ?_, a p.val.1, ?_⟩
    · exact hinside.trans (preimage_mono (subset_closure.trans
        (fun z hz => (hVW (a p.val.1) hz).1.1)))
    · intro z hz
      have hnotB : π (z : Sphere) ∉ B := fun h => Set.disjoint_left.mp havoid hz h
      refine ⟨?_, hnotB⟩
      by_contra h
      exact hnotB (hbad _ h)
    · exact hinside.trans (preimage_mono (subset_closure.trans
        (fun z hz => (hVW (a p.val.1) hz).2)))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SubordinateGridStage ===
section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_subordinate_grid_stage_contours
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B A W J F : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hJ : IsClosed J) (hF : IsClosed F) (hBF : B ⊆ F)
    (hsingle : ∀ x ∈ A ∩ J, connectedComponentIn F x = {x})
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (Nbh : A → Set Sphere) (hNbh : ∀ a, IsOpen (Nbh a))
    (haNbh : ∀ a, a.val ∈ Nbh a) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' (A ∩ J) ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F) ∧
        ∃ a : A, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' Nbh a := by
  classical
  obtain ⟨m, D, _, hcover, hdisj, hD⟩ :=
    exists_subordinate_smooth_physical_dust_cover hsard hschoenflies G π hπ
      hclosed hsurj hr hB hTD hA hAB hBA hW hAW hinfty hbad Nbh hNbh haNbh
  let q : ℂ → Sphere := fun z => π (z : Sphere)
  let V : Fin m → Set Sphere := fun i => π '' (((↑) : ℂ → Sphere) '' jordanInterior (D i))
  let Q : Fin m → Set Sphere := fun i =>
    π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (D i)))
  let T : Fin m → Set Sphere := fun i => (A ∩ J) ∩ Q i
  have hboundary (i : Fin m) (z : ℂ) (hz : z ∈ frontier (jordanInterior (D i))) :
      (z : Sphere) ∈ G := ((hD i).2.2.2.2.1 z hz).1
  have hVo (i : Fin m) : IsOpen (V i) :=
    isOpen_image_jordanInterior_of_component_collapse G π hπ hclosed hsurj hr
      (D i) (hboundary i)
  have hqV (i : Fin m) : q ⁻¹' V i = jordanInterior (D i) :=
    physical_preimage_image_jordanInterior G π hsurj hr (D i) (hboundary i)
  have hTc (i : Fin m) : IsCompact (T i) :=
    (hA.inter_right hJ).inter_right
      ((((isCompact_closure_jordanInterior (D i)).image OnePoint.continuous_coe).image hπ).isClosed)
  have hTV (i : Fin m) : T i ⊆ V i := by
    rintro x ⟨hx, z, hz, hzx⟩
    obtain ⟨w, hw, rfl⟩ := hz
    by_cases hwU : w ∈ jordanInterior (D i)
    · exact ⟨(w : Sphere), ⟨w, hwU, rfl⟩, hzx⟩
    · have hwfront : w ∈ frontier (jordanInterior (D i)) := by
        rw [(jordanInterior_isOpen (D i)).frontier_eq]
        exact ⟨hw, hwU⟩
      exact (((hD i).2.2.2.2.1 w hwfront).2 (hzx.symm ▸ hAB hx.1)).elim
  have hVphys (i : Fin m) : IsPreconnected (q ⁻¹' V i)ᶜ ∧
      ¬ Bornology.IsBounded (q ⁻¹' V i)ᶜ :=
    physical_exterior_connected_unbounded_of_component_collapse G π hπ hclosed hsurj hr
      (hVo i)
      (isConnected_compl_image_jordanInterior_of_component_collapse
        G π hπ hsurj hr (D i) (hboundary i))
      (infty_notMem_closure_image_jordanInterior G π hπ hclosed hsurj hr
        (D i) (hboundary i))
  have hlocal (i : Fin m) := exists_physical_contours_for_compact_singleton_target
    hsard hschoenflies π hπ hF (hTc i)
      (fun _ hx => hBF (hAB hx.1.1))
      (fun x hx => hsingle x hx.1) (hVo i) (hTV i)
      (fun h => infty_notMem_closure_image_jordanInterior G π hπ hclosed hsurj hr
        (D i) (hboundary i) (subset_closure h))
      (hVphys i).1 (hVphys i).2 (fun p hp => hBF (hbad p hp))
  choose f t γ H s hs hc hd hi hcurves using hlocal
  let : ∀ i : Fin m, Fintype (s i) := fun i => (hs i).fintype
  let P := Σ i : Fin m, s i
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let K : P → ℂ ≃ₜ ℂ := fun p => H p.1 p.2
  have hKinside (p : P) : closure (jordanInterior (K p)) ⊆ jordanInterior (D p.1) := by
    rw [← hqV p.1]
    exact hi p.1 p.2 p.2.property
  have hKdisj : Pairwise (Disjoint on fun p => closure (jordanInterior (K p))) := by
    intro p r hpr
    by_cases heq : p.1 = r.1
    · obtain ⟨i, p⟩ := p
      obtain ⟨j, r⟩ := r
      dsimp at heq
      subst j
      apply hd i p.property r.property
      intro h
      apply hpr
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · exact (hdisj heq).mono ((hKinside p).trans subset_closure)
        ((hKinside r).trans subset_closure)
  refine ⟨Fintype.card P, (fun k => K (e.symm k)),
    (fun k => γ (e.symm k).1 (e.symm k).2), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcover hz.1)
    have hzT : q z ∈ T i :=
      ⟨hz, (mem_image_of_mem π (mem_image_of_mem ((↑) : ℂ → Sphere) (subset_closure hzi)))⟩
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hc i hzT)
    refine mem_iUnion.mpr ⟨e ⟨i, ⟨j, hj⟩⟩, ?_⟩
    simpa only [e.symm_apply_apply] using hzj
  · intro i j hij
    exact hKdisj (fun h => hij (e.symm.injective h))
  · intro i
    let p := e.symm i
    obtain ⟨hsm, hemb, hfront, hav⟩ := hcurves p.1 p.2 p.2.property
    obtain ⟨a, ha⟩ := (hD p.1).2.2.2.2.2
    exact ⟨(hKinside p).trans (subset_closure.trans (hD p.1).1),
      hsm, hemb, hfront, hav, a, (hKinside p).trans (subset_closure.trans ha)⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SubordinateFillingDisks ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_subordinate_finite_filling_disks
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (J : ℕ → Set Sphere) (hJ : ∀ j, IsClosed (J j))
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (n : ℕ) {A W : Set Sphere}
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hsingle : ∀ j < n, ∀ x ∈ A ∩ J j,
      connectedComponentIn (B ∪ ⋃ k ∈ Finset.range j, J k) x = {x})
    (Nbh : A → Set Sphere) (hNbh : ∀ a, IsOpen (Nbh a))
    (haNbh : ∀ a, a.val ∈ Nbh a) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        (∃ k : ℕ, ∀ j < n, j ≠ k →
          Disjoint (frontier (jordanInterior (H i))) ((fun z : ℂ => π (z : Sphere)) ⁻¹' J j)) ∧
        ∃ a : A, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' Nbh a := by
  classical
  induction n generalizing A W with
  | zero =>
    obtain ⟨m, H, γ, hc, hd, hcurves⟩ :=
      exists_subordinate_smooth_physical_dust_cover hsard hschoenflies G π hπ
        hclosed hsurj hr hB hTD hA hAB hBA hW hAW hinfty hbad Nbh hNbh haNbh
    refine ⟨m, H, γ, hc, hd, ?_⟩
    intro i
    exact ⟨(hcurves i).1, (hcurves i).2.1, (hcurves i).2.2.1,
      (hcurves i).2.2.2.1, (hcurves i).2.2.2.2.1, ⟨0, by simp⟩,
      (hcurves i).2.2.2.2.2⟩
  | succ n ih =>
    let q : ℂ → Sphere := fun z => π (z : Sphere)
    let F : Set Sphere := B ∪ ⋃ k ∈ Finset.range n, J k
    have hF : IsClosed F := hB.union (isClosed_biUnion_finset fun k _ => hJ k)
    obtain ⟨m, H, γ, hcover, hd, hcurves⟩ :=
      exists_subordinate_grid_stage_contours hsard hschoenflies G π hπ hclosed hsurj hr
        hB hTD hA hAB hBA hW hAW hinfty (hJ n) hF subset_union_left
        (hsingle n (Nat.lt_succ_self n)) hbad Nbh hNbh haNbh
    let U : Set Sphere := ⋃ i, π '' (((↑) : ℂ → Sphere) '' jordanInterior (H i))
    let C : Set Sphere := ⋃ i, π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (H i)))
    let A' := A \ U
    let W' := W \ (C ∪ J n)
    have hb (i : Fin m) (z : ℂ) (hz : z ∈ frontier (jordanInterior (H i))) :
        (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B :=
      ⟨((hcurves i).2.2.2.2.1 z hz).1,
        fun h => ((hcurves i).2.2.2.2.1 z hz).2 (Or.inl h)⟩
    obtain ⟨hA'c, hA'B, hBA', hA'C⟩ :=
      compact_clopen_dust_remainder G π hπ hclosed hsurj hr H hB hA hAB hBA hb
    have hcovered : A ∩ J n ⊆ U :=
      quotient_cover_of_physical_cover π hsurj (fun i => jordanInterior (H i))
        (fun h => hinfty h.1) hcover
    have hA'Jn : Disjoint A' (J n) := remainder_avoids_covered_set hcovered
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
      (((isCompact_closure_jordanInterior (H i)).image OnePoint.continuous_coe).image hπ).isClosed
    have hW' : IsOpen W' := hW.sdiff (hC.union (hJ n))
    have hA'W' : A' ⊆ W' := by
      intro x hx
      refine ⟨hAW hx.1, ?_⟩
      rintro (hxC | hxJ)
      · exact Set.disjoint_left.mp hA'C hx hxC
      · exact Set.disjoint_left.mp hA'Jn hx hxJ
    obtain ⟨r, K, δ, hcK, hdK, hK⟩ := ih hA'c hA'B hBA' hW' hA'W'
      (fun h => hinfty h.1) (fun j hj x hx => hsingle j (Nat.lt_succ_of_lt hj) x ⟨hx.1.1, hx.2⟩)
      (fun a => Nbh ⟨a.val, a.property.1⟩) (fun a => hNbh _) (fun a => haNbh _)
    let P := Sum (Fin m) (Fin r)
    let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    let D : P → ℂ ≃ₜ ℂ := Sum.elim H K
    let η : P → Circle → ℂ := Sum.elim γ δ
    have hDpair : Pairwise (Disjoint on fun p => closure (jordanInterior (D p))) := by
      intro p t hpt
      cases p with
      | inl i =>
        cases t with
        | inl j => exact hd (fun h => hpt (congrArg Sum.inl h))
        | inr j =>
          apply Set.disjoint_left.mpr
          intro z hzi hzj
          have hqC : q z ∈ C := mem_iUnion.mpr ⟨i, _, ⟨z, hzi, rfl⟩, rfl⟩
          exact ((hK j).1 hzj).2 (Or.inl hqC)
      | inr i =>
        cases t with
        | inl j =>
          apply Set.disjoint_left.mpr
          intro z hzi hzj
          have hqC : q z ∈ C := mem_iUnion.mpr ⟨j, _, ⟨z, hzj, rfl⟩, rfl⟩
          exact ((hK i).1 hzi).2 (Or.inl hqC)
        | inr j => exact hdK (fun h => hpt (congrArg Sum.inr h))
    refine ⟨Fintype.card P, (fun i => D (e.symm i)), (fun i => η (e.symm i)), ?_, ?_, ?_⟩
    · intro z hz
      by_cases hzU : q z ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
        have hzi : z ∈ jordanInterior (H i) := by
          rw [← physical_preimage_image_jordanInterior G π hsurj hr (H i)
            (fun w hw => (hb i w hw).1)]
          exact hi
        refine mem_iUnion.mpr ⟨e (Sum.inl i), ?_⟩
        simpa only [e.symm_apply_apply, D, Sum.elim_inl] using hzi
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcK ⟨hz, hzU⟩)
        refine mem_iUnion.mpr ⟨e (Sum.inr i), ?_⟩
        simpa only [e.symm_apply_apply, D, Sum.elim_inr] using hi
    · intro i j hij
      exact hDpair (fun h => hij (e.symm.injective h))
    · intro i
      change closure (jordanInterior (D (e.symm i))) ⊆ q ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (η (e.symm i)) ∧
        Topology.IsEmbedding (η (e.symm i)) ∧
        frontier (jordanInterior (D (e.symm i))) = range (η (e.symm i)) ∧
        (∀ z ∈ frontier (jordanInterior (D (e.symm i))),
          (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        (∃ k : ℕ, ∀ j < n + 1, j ≠ k →
          Disjoint (frontier (jordanInterior (D (e.symm i)))) (q ⁻¹' J j)) ∧
        ∃ a : A, closure (jordanInterior (D (e.symm i))) ⊆ q ⁻¹' Nbh a
      generalize e.symm i = p
      cases p with
      | inl j =>
        dsimp only [D, η, Sum.elim_inl]
        refine ⟨(hcurves j).1, (hcurves j).2.1, (hcurves j).2.2.1,
          (hcurves j).2.2.2.1, hb j, ⟨n, ?_⟩, (hcurves j).2.2.2.2.2⟩
        intro k hk hkn
        apply Set.disjoint_left.mpr
        intro z hz hzk
        apply ((hcurves j).2.2.2.2.1 z hz).2
        exact Or.inr (mem_iUnion₂.mpr ⟨k,
          Finset.mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn), hzk⟩)
      | inr j =>
        dsimp only [D, η, Sum.elim_inr]
        obtain ⟨hinside, hsm, hemb, hfront, hav, ⟨k, hk⟩, a, ha⟩ := hK j
        refine ⟨(fun z hz => (hinside hz).1), hsm, hemb, hfront, hav, ⟨k, ?_⟩,
          ⟨a.val, a.property.1⟩, ha⟩
        intro t ht htk
        by_cases htn : t < n
        · exact hk t htn htk
        · have hteq : t = n := by omega
          subst t
          apply Set.disjoint_left.mpr
          intro z hz hzn
          exact (hinside (frontier_subset_closure hz)).2 (Or.inr hzn)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SubordinateGraphFilling ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_subordinate_filling_disks_of_compatible_graphs
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {n N : ℕ} {P S : Type*} (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ i, IsClosed (R i))
    (σ : S → Sphere) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {t : UnitAddCircle | (σ s, t) ∈ R i} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a i s) (b i s))
    {B A W : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (hnoterm : Disjoint A (σ '' gridTerminalIndices F (reciprocalGridStep N) pairs a b θ))
    (hfree : ∀ x ∈ A, x ∉ range σ → ∀ i,
      {t : UnitAddCircle | (x, t) ∈ R i}.Subsingleton)
    (hcompat : OrderedGraphGridCompatibility R θ N A σ)
    (Nbh : A → Set Sphere) (hNbh : ∀ a, IsOpen (Nbh a))
    (haNbh : ∀ a, a.val ∈ Nbh a) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        (∃ k : ℕ, ∀ j : Fin n, j.val ≠ k →
          Disjoint (frontier (jordanInterior (H i)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalGraphLevel (R j) (θ j) N l))) ∧
        ∃ a : A, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' Nbh a := by
  classical
  let L : Fin n → Set Sphere := fun j => ⋃ k, reciprocalGraphLevel (R j) (θ j) N k
  let J : ℕ → Set Sphere := fun j => if hj : j < n then L ⟨j, hj⟩ else ∅
  have hJ (j : ℕ) : IsClosed (J j) := by
    by_cases hj : j < n
    · simpa only [J, dif_pos hj] using
        (isClosed_iUnion_of_finite (fun k =>
          isClosed_reciprocalGraphLevel (hR ⟨j, hj⟩) (θ ⟨j, hj⟩) N k))
    · simp only [J, dif_neg hj, isClosed_empty]
  have hlower (j : Fin n) : (⋃ k ∈ Finset.range j.val, J k) =
      ⋃ i : Fin n, ⋃ (_ : i.val < j.val), L i := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      have hkj := Finset.mem_range.mp hk
      have hkn := hkj.trans j.isLt
      exact mem_iUnion₂.mpr ⟨⟨k, hkn⟩, hkj, by simpa only [J, dif_pos hkn] using hx⟩
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr hi,
        by simpa only [J, dif_pos i.isLt] using hx⟩
  have hsingle (j : ℕ) (hj : j < n) (x : Sphere) (hx : x ∈ A ∩ J j) :
      connectedComponentIn (B ∪ ⋃ k ∈ Finset.range j, J k) x = {x} := by
    rw [hlower ⟨j, hj⟩]
    apply lower_obstacle_singleton_of_compatible_graphs R hR σ a b θ pairs
      hpairs F hband hB hTD hAB hnoterm hfree hcompat ⟨j, hj⟩
    simpa only [J, dif_pos hj] using hx
  obtain ⟨m, H, γ, hc, hd, hcurves⟩ := exists_subordinate_finite_filling_disks hsard hschoenflies
    G π hπ hclosed hsurj hr hB hTD J hJ hbad n hA hAB hBA hW hAW hinfty hsingle Nbh hNbh haNbh
  refine ⟨m, H, γ, hc, hd, ?_⟩
  intro i
  obtain ⟨hi, hsm, hemb, hfront, hb, ⟨k, hk⟩, ha⟩ := hcurves i
  refine ⟨hi, hsm, hemb, hfront, hb, ⟨k, ?_⟩, ha⟩
  intro j hj
  simpa only [J, dif_pos j.isLt] using hk j.val j.isLt hj
end CircleDomainRigidity.FiniteTransfer
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m15 : Prop := Function.Bijective OAI.CircleDomainRigidity.planarAxisSwap
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m15
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
