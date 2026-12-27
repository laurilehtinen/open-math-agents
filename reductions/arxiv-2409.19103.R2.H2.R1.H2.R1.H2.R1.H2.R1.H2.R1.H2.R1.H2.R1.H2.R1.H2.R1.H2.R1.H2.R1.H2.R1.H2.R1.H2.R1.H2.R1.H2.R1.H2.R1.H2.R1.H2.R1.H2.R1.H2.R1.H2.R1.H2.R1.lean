import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Geometry.Cannon.PlaneTopology.RegionEdges ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPlanarNeighborhood
variable {ι D : Type*} [Finite ι] [TopologicalSpace D] [DiscreteTopology D]
lemma interior_dense_interval : closure (Ioo (0:I) 1)=univ := by
  rw [closure_Ioo zero_ne_one]
  ext t
  simp only [mem_Icc,mem_univ,iff_true]
  exact ⟨t.property.1,t.property.2⟩
lemma range_in_closed_of_interior {X : Type*} [TopologicalSpace X] (a : Arc X)
    {S : Set X} (hS : IsClosed S) (hI : ∀ t : I, 0<t → t<1 → a t∈S) : range a⊆S := by
  have hs : closure (Ioo (0:I) 1)⊆a ⁻¹' S :=
    closure_minimal (fun t ht => hI t ht.1 ht.2) (hS.preimage a.continuous)
  rw [interior_dense_interval] at hs
  rintro x ⟨t,rfl⟩
  exact hs (mem_univ t)
omit [Finite ι] in
lemma graph_no_isolated (F : ι → Arc ℂ) {x : ℂ} (hx : x∈⋃ i, range (F i))
    {U : Set ℂ} (hU : IsOpen U) (hxU : x∈U) :
    ∃ y∈⋃ i, range (F i), y∈U ∧ y≠x := by
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨s,hst,hsU⟩ := (dense_compl_singleton t).exists_mem_open
    ((F i).continuous.isOpen_preimage U hU) ⟨t,hxU⟩
  exact ⟨F i s,mem_iUnion.mpr ⟨i,mem_range_self s⟩,hsU,
    fun h => hst (mem_singleton_iff.mpr ((F i).injective h))⟩
public def regionEdges (F : ι → Arc ℂ) (π : ((⋃ j,range (F j))ᶜ : Set ℂ) → D) (d : D) : Set ι :=
  {i | ∃ t : I, 0<t ∧ t<1 ∧ d∈incident _ π (F i t)}
lemma region_edge_in_closure (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {π : ((⋃ j,range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π)
    {d : D} {i : ι} (hi : i∈regionEdges F π d) :
    range (F i)⊆closure (region _ π d) := by
  obtain ⟨s,hs₀,hs₁,hds⟩ := hi
  obtain ⟨labels,hlabels⟩ := tame_edge_incident_labels F hF Q hQ hπ i
  apply range_in_closed_of_interior (F i) isClosed_closure
  intro t ht₀ ht₁
  show d∈incident _ π (F i t)
  rwa [hlabels t ht₀ ht₁,←hlabels s hs₀ hs₁]
theorem tame_region_closure (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {π : ((⋃ j,range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π) (d : D) :
    closure (region _ π d)=region _ π d∪⋃ i∈regionEdges F π d,range (F i) := by
  let K : Set ℂ := ⋃ i,range (F i)
  let R := region Kᶜ π d
  let S : Set ℂ := ⋃ i∈regionEdges F π d,range (F i)
  let T : Set ℂ := {x | Vertex F x}
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun i => (F i).compact_range.isClosed)
  have hR : IsOpen R := region_isOpen hK.isOpen_compl hπ d
  have hS : IsClosed S := isClosed_iUnion_of_finite (fun i =>
    isClosed_iUnion_of_finite (fun _ => (F i).compact_range.isClosed))
  have hT : T.Finite := finite_vertex_set F
  have hnonvert : ∀ x∈closure R, x∉R → x∉T → x∈S := by
    intro x hx hxR hxT
    have hxK : x∈K := by
      by_contra hn
      exact hxR (closure_region_inside hK.isOpen_compl hπ hx hn)
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hxK
    have ht₀ : t≠0 := fun he => hxT ⟨i,Or.inl (congrArg (F i) he.symm)⟩
    have ht₁ : t≠1 := fun he => hxT ⟨i,Or.inr (congrArg (F i) he.symm)⟩
    exact mem_iUnion₂.mpr ⟨i,⟨t,lt_of_le_of_ne t.property.1 ht₀.symm,
      lt_of_le_of_ne t.property.2 ht₁,hx⟩,mem_range_self t⟩
  apply Subset.antisymm
  · intro x hx
    by_cases hxR : x∈R
    · exact Or.inl hxR
    right
    by_contra hxS
    have hxK : x∈K := by
      by_contra hn
      exact hxR (closure_region_inside hK.isOpen_compl hπ hx hn)
    let W := (S∪(T\{x}))ᶜ
    have hW : IsOpen W := (hS.union hT.sdiff.isClosed).isOpen_compl
    have hxW : x∈W := by
      rintro (h|h)
      · exact hxS h
      · exact h.2 rfl
    obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW x hxW
    have hall : ball x r\{x}⊆R := by
      apply isolated_frontier_forces_punctured_ball hR hr hx hxR
      rintro y ⟨hy,hyB,hyx⟩
      by_contra hyR
      have hyW := hrW hyB
      by_cases hyT : y∈T
      · exact hyW (Or.inr ⟨hyT,hyx⟩)
      · exact hyW (Or.inl (hnonvert y hy hyR hyT))
    obtain ⟨y,hyK,hyB,hyx⟩ := graph_no_isolated F hxK isOpen_ball (mem_ball_self hr)
    exact (region_subset Kᶜ π d (hall ⟨hyB,hyx⟩)) hyK
  · rintro x (hx|hx)
    · exact subset_closure hx
    · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      exact region_edge_in_closure F hF Q hQ hπ hi hxi
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
public def pullChart (e : X → Y) (he : IsEmbedding e) (a : Arc Y)
    (ha : range a⊆range e) : Arc X where
  map := ⟨fun t => he.toHomeomorph.symm ⟨a t,ha (mem_range_self t)⟩,
    he.toHomeomorph.symm.continuous.comp (a.continuous.subtype_mk _)⟩
  injective := by
    intro s t h
    apply a.injective
    exact congrArg Subtype.val (he.toHomeomorph.symm.injective h)
lemma map_pullChart (e : X → Y) (he : IsEmbedding e) (a : Arc Y)
    (ha : range a⊆range e) (t : I) : e (pullChart e he a ha t)=a t := by
  exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨a t,ha (mem_range_self t)⟩)
lemma pullChart_range (e : X → Y) (he : IsEmbedding e) (a : Arc Y)
    (ha : range a⊆range e) : range (pullChart e he a ha)=e ⁻¹' range a := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,(map_pullChart e he a ha t).symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,he.injective ((map_pullChart e he a ha t).trans ht)⟩
lemma pullChart_compatible (e : X → Y) (he : IsEmbedding e) (a b : Arc Y)
    (ha : range a⊆range e) (hb : range b⊆range e) (hab : Compatible a b) :
    Compatible (pullChart e he a ha) (pullChart e he b hb) := by
  constructor
  · intro s t h
    apply hab.1 s t
    simpa only [map_pullChart] using congrArg e h
  · intro x hx y hy
    apply he.injective
    simp only [mem_inter_iff,pullChart_range,mem_preimage] at hx hy
    exact hab.2 hx hy
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.PullChartUnionCompl ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonEmbeddedArc.Arc
open Set Topology CannonFaceIncidence unitInterval
variable {ι X D : Type*} [Fintype ι] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace D] [DiscreteTopology D]
omit [Fintype ι] [T2Space X] in
lemma pullChart_union_compl (e : ℂ → X) (he : IsEmbedding e) (F : ι → Arc X)
    (hF : ∀ i, range (F i)⊆range e) :
    (⋃ i,range (pullChart e he (F i) (hF i)))ᶜ=e ⁻¹' (⋃ i,range (F i))ᶜ := by
  simp only [pullChart_range,preimage_compl,preimage_iUnion]
theorem chart_tame_face_structure (e : ℂ → X) (he : IsOpenEmbedding e)
    (F : ι → Arc X) (hrange : ∀ i, range (F i)⊆range e)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ))
    (hQ : ∀ i, e ⁻¹' range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {π : ((⋃ j,range (F j))ᶜ : Set X) → D} (hπ : Continuous π) :
    ∃ (S : D → Set ι) (labels : ι → Bool → D),
      (∀ d, closure (region _ π d)=region _ π d∪⋃ i∈S d,range (F i)) ∧
      (∀ d i, i∈S d ↔ d∈range (labels i)) := by
  let Fc : ι → Arc ℂ := fun i => pullChart e he.isEmbedding (F i) (hrange i)
  have heFc (i : ι) (t : I) : e (Fc i t)=F i t := map_pullChart e he.isEmbedding (F i) (hrange i) t
  have hEq : (⋃ i,range (Fc i))ᶜ=e ⁻¹' (⋃ i,range (F i))ᶜ :=
    pullChart_union_compl e he.isEmbedding F hrange
  let πc := labelPull e hEq π
  have hπc : Continuous πc := labelPull_continuous e he.continuous hEq hπ
  have hFc : Pairwise (fun i j => Compatible (Fc i) (Fc j)) := by
    intro i j hij
    exact pullChart_compatible e he.isEmbedding (F i) (F j) (hrange i) (hrange j) (hF hij)
  have hQc : ∀ i, range (Fc i)⊆⋃ q∈Q,segment ℝ q.1 q.2 := by
    intro i
    rw [show range (Fc i)=e ⁻¹' range (F i) from pullChart_range ..]
    exact hQ i
  choose labels hlabels using tame_edge_incident_labels Fc hFc Q hQc hπc
  refine ⟨fun d => regionEdges Fc πc d,labels,?_,?_⟩
  · intro d
    have hc := tame_region_closure Fc hFc Q hQc hπc d
    have hinc : ∀ z, incident _ πc z=incident _ π (e z) :=
      incident_labelPull e he.isOpenMap he.continuous hEq π
    apply Subset.antisymm
    · intro x hx
      by_cases hxR : x∈region _ π d
      · exact Or.inl hxR
      have hxK : x∈⋃ i,range (F i) := by
        by_contra hn
        exact hxR (closure_region_inside
          (isClosed_iUnion_of_finite (fun i => (F i).compact_range.isClosed)).isOpen_compl hπ hx hn)
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hxK
      have hx' : Fc i t∈closure (region _ πc d) := by
        change d∈incident _ πc (Fc i t)
        rw [hinc,heFc]
        exact hx
      rw [hc] at hx'
      rcases hx' with hx'|hx'
      · have hx'' := hx'
        rw [show region _ πc d=e ⁻¹' region _ π d from region_labelPull e hEq π d] at hx''
        exact (hxR (by simpa only [mem_preimage,heFc] using hx'')).elim
      · right
        obtain ⟨j,hj,s,hs⟩ := mem_iUnion₂.mp hx'
        exact mem_iUnion₂.mpr ⟨j,hj,s,by simpa only [heFc] using congrArg e hs⟩
    · rintro x (hx|hx)
      · exact subset_closure hx
      · obtain ⟨i,hi,t,rfl⟩ := mem_iUnion₂.mp hx
        have hx' := region_edge_in_closure Fc hFc Q hQc hπc hi (mem_range_self t)
        change d∈incident _ πc (Fc i t) at hx'
        rw [hinc,heFc] at hx'
        exact hx'
  · intro d i
    constructor
    · rintro ⟨t,ht₀,ht₁,ht⟩
      rwa [hlabels i t ht₀ ht₁] at ht
    · intro hd
      let t : I := ⟨1/2,by constructor <;> norm_num⟩
      have ht₀ : (0:I)<t := by change (0:ℝ)<1/2; norm_num
      have ht₁ : t<(1:I) := by change (1/2:ℝ)<1; norm_num
      refine ⟨t,ht₀,ht₁,?_⟩
      rwa [hlabels i t ht₀ ht₁]
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.ComponentRegionConnected ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonFaceLabels
open Set Topology CannonFaceIncidence
variable {X : Type*} [TopologicalSpace X]
theorem component_region_connected (V : Set X) (d : ConnectedComponents V) :
    IsConnected (region V ConnectedComponents.mk d) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe d
  have he : region V ConnectedComponents.mk (ConnectedComponents.mk x)=
      Subtype.val '' connectedComponent x := by
    ext y
    constructor
    · rintro ⟨hy,hπ⟩
      exact ⟨⟨y,hy⟩,ConnectedComponents.coe_eq_coe'.mp hπ,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,ConnectedComponents.coe_eq_coe'.mpr hz⟩
  rw [he]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
end CannonFaceLabels
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.Plane ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
namespace CannonPlaneLinear
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public def complexPlaneL : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 2)).symm)
lemma preimage_segment (x y : Plane) :
    complexPlaneL ⁻¹' segment ℝ x y=segment ℝ (complexPlaneL.symm x) (complexPlaneL.symm y) := by
  calc
    _=complexPlaneL.symm '' segment ℝ x y := by
      ext z
      constructor
      · intro hz
        exact ⟨complexPlaneL z,hz,complexPlaneL.symm_apply_apply z⟩
      · rintro ⟨w,hw,rfl⟩
        simpa using hw
    _=segment ℝ (complexPlaneL.symm x) (complexPlaneL.symm y) := by
      simpa using image_segment ℝ complexPlaneL.symm.toLinearEquiv.toAffineEquiv.toAffineMap x y
lemma finite_segments_pull (P : Finset (Plane × Plane)) :
    ∃ Q : Finset (ℂ × ℂ), complexPlaneL ⁻¹' (⋃ p∈P,segment ℝ p.1 p.2)=
      ⋃ q∈Q,segment ℝ q.1 q.2 := by
  classical
  refine ⟨P.image (fun p => (complexPlaneL.symm p.1,complexPlaneL.symm p.2)),?_⟩
  simp only [preimage_iUnion,preimage_segment]
  ext z
  simp
end CannonPlaneLinear
noncomputable section
open Set Topology
namespace CannonConnectedSupport
variable {X : Type*} [TopologicalSpace X] [T1Space X]
theorem finite_extras_absorbed {K T : Set X} (hK : IsClosed K) (hT : T.Finite)
    (hconn : IsPreconnected (K∪T)) (hnt : (K∪T).Nontrivial) : T⊆K := by
  intro x hxT
  by_contra hxK
  let S := K∪T
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  let z : S := ⟨x,Or.inr hxT⟩
  have he : ({z} : Set S)ᶜ=Subtype.val ⁻¹' (K∪(T\{x})) := by
    ext y
    simp only [mem_compl_iff,mem_singleton_iff,mem_preimage,mem_union,mem_sdiff]
    constructor
    · intro hy
      rcases y.property with hyK|hyT
      · exact Or.inl hyK
      · exact Or.inr ⟨hyT,fun h => hy (Subtype.ext h)⟩
    · intro hy h
      subst y
      rcases hy with hzK|hzT
      · exact hxK hzK
      · exact hzT.2 rfl
  have hc : IsClopen ({z} : Set S) := by
    refine ⟨isClosed_singleton,?_⟩
    rw [←isClosed_compl_iff,he]
    exact (hK.union (hT.sdiff).isClosed).preimage continuous_subtype_val
  have hall := hc.eq_univ (singleton_nonempty z)
  obtain ⟨a,ha,b,hb,hab⟩ := hnt
  have ha' : (⟨a,ha⟩ : S)=z := mem_singleton_iff.mp (hall.symm ▸ mem_univ _)
  have hb' : (⟨b,hb⟩ : S)=z := mem_singleton_iff.mp (hall.symm ▸ mem_univ _)
  exact hab (congrArg Subtype.val (ha'.trans hb'.symm))
end CannonConnectedSupport
noncomputable section
open Set Topology
namespace CannonFaceLabels
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
lemma complement_component_label_continuous {K : Set X} (hK : IsClosed K) :
    Continuous (ConnectedComponents.mk : (Kᶜ : Set X) → ConnectedComponents (Kᶜ : Set X)) := by
  let _ : LocallyConnectedSpace (Kᶜ : Set X) := hK.isOpen_compl.locallyConnectedSpace
  apply continuous_discrete_rng.mpr
  intro component
  obtain ⟨point, rfl⟩ := ConnectedComponents.surjective_coe component
  simpa only [connectedComponents_preimage_singleton] using
    (isOpen_connectedComponent : IsOpen (connectedComponent point))
lemma complement_components_discrete {K : Set X} (hK : IsClosed K) :
    DiscreteTopology (ConnectedComponents (Kᶜ : Set X)) := by
  let _ : LocallyConnectedSpace (Kᶜ : Set X) := hK.isOpen_compl.locallyConnectedSpace
  infer_instance
end CannonFaceLabels
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.TraceCard ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
namespace CannonIncidence
open Set Metric
variable {X ι : Type*} [MetricSpace X] [Fintype ι]
public noncomputable def traceCard (E : ι → Set X) (S : Set X) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => (E i∩S).Nonempty)).card
omit [MetricSpace X] in
lemma traceCard_mono (E : ι → Set X) {S T : Set X} (h : S⊆T) :
    traceCard E S≤traceCard E T := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,x,hxE,hxS⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hxE,h hxS⟩
omit [MetricSpace X] in
lemma traceCard_finite_cover (E : ι → Set X) (T : Finset X) (U : X → Set X)
    (S : Set X) (hcover : S⊆⋃ x∈T,U x) (K : ℕ)
    (hK : ∀ x∈T, traceCard E (U x)≤K) : traceCard E S≤T.card*K := by
  classical
  let IX (S : Set X) := Finset.univ.filter (fun i => (E i∩S).Nonempty)
  have hsub : IX S⊆T.biUnion (fun x => IX (U x)) := by
    intro i hi
    obtain ⟨y,hyE,hyS⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨x,hx,hyU⟩ := mem_iUnion₂.mp (hcover hyS)
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hyE,hyU⟩⟩
  calc
    traceCard E S=(IX S).card := rfl
    _≤(T.biUnion (fun x => IX (U x))).card := Finset.card_le_card hsub
    _≤∑ x∈T,(IX (U x)).card := Finset.card_biUnion_le
    _≤∑ _x∈T,K := Finset.sum_le_sum (fun x hx => hK x hx)
    _=T.card*K := by simp
theorem uniform_larger_trace (Q : ℕ) (C R : ℝ)
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C) (hR : 0<R) :
    ∃ B : ℕ, ∀ (r A : ℝ), 0<r → 1≤A → (R+1)*r≤1 →
      ∀ T : Finset X, (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : X, ∃ t∈T, dist x t≤r) →
      ∀ {κ : Type*} [Fintype κ], ∀ E : κ → Set X, ∀ K : ℕ, (∀ x, traceCard E (ball x (2*A*r))≤K) →
      ∀ x, traceCard E (ball x (R*r))≤B*K := by
  classical
  obtain ⟨B,hB⟩ := CannonPacking.exists_overlap_bound Q C (R+1) 1 hpack hC (by linarith) zero_lt_one
  refine ⟨B,?_⟩
  intro r A hr hA hscale T hsep hcover κ _ E K hK x
  let T' := T.filter (fun t => dist x t≤(R+1)*r)
  have hTc : T'.card≤B := by
    apply hB id T x r hr
    · simpa [max_eq_left (by linarith : (1:ℝ)≤R+1)] using hscale
    · simpa using hsep
  have hcov : ball x (R*r)⊆⋃ t∈T',ball t (2*A*r) := by
    intro y hy
    obtain ⟨t,ht,hyT⟩ := hcover y
    refine mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,?_⟩,?_⟩
    · have hh := dist_triangle x y t
      have hyx : dist x y<R*r := by simpa only [mem_ball,dist_comm] using hy
      linarith
    · change dist y t<2*A*r
      have hh : 2*r≤2*A*r := by nlinarith
      linarith
  exact (traceCard_finite_cover E T' (fun t => ball t (2*A*r)) _ hcov K
    (fun t _ => hK t)).trans (Nat.mul_le_mul_right K hTc)
end CannonIncidence
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonRegularDisk CannonEmbeddedArc CannonEmbeddedArc.Arc
  CannonFaceIncidence CannonFaceLabels CannonPlaneLinear CannonIncidence
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_controlled_faces (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A L r₀ : ℝ, 1≤A ∧ 1≤L ∧ 0<r₀ ∧ ∃ K J : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∀ p : Boundary D, p∉T →
      ∃ e : ℂ → Boundary D, IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ Q : Finset (ℂ × ℂ), ∃ n : ℕ, 0<n ∧ ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun i j => Compatible (F i) (F j)) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        (∀ x, intersectionCount F (ball x ((L+1)*r))≤J) ∧
        IsPathConnected (⋃ j,range (F j)) ∧ (T:Set (Boundary D))⊆(⋃ j,range (F j)) ∧
        (⋃ j,range (F j))⊆e '' (⋃ q∈Q,segment ℝ q.1 q.2) ∧
        Finite (ConnectedComponents ((⋃ j,range (F j))ᶜ : Set (Boundary D))) ∧
        (∀ R : Set (Boundary D), IsPreconnected R → R⊆(⋃ j,range (F j))ᶜ →
          ∀ x∈R, ∀ y∈R, dist x y<L*r) ∧
        (let Faces := ConnectedComponents ((⋃ j,range (F j))ᶜ : Set (Boundary D))
         let π : ((⋃ j,range (F j))ᶜ : Set (Boundary D)) → Faces := ConnectedComponents.mk
         ∃ (S : Faces → Set (Fin n)) (labels : Fin n → Bool → Faces),
           (∀ d, closure (region _ π d)=region _ π d∪⋃ i∈S d,range (F i)) ∧
           (∀ d i, i∈S d ↔ d∈range (labels i)) ∧
           (∀ d, Nat.card (S d)≤J)) := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyConnectedSpace (Boundary D) := φ.locallyConnectedSpace
  let _ : PathConnectedSpace SphereTwo := CannonPaths.sphere_pathConnected
  let _ : PathConnectedSpace (Boundary D) := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  let s : SphereTwo := Classical.choice inferInstance
  let _ : Nontrivial (Boundary D) := ⟨⟨φ.symm s,φ.symm (-s),
    fun h => (ne_neg_of_mem_unit_sphere ℝ s) (φ.symm.injective h)⟩⟩
  obtain ⟨a,b,hab⟩ := exists_pair_ne (Boundary D)
  have hdist : 0<dist a b := dist_pos.mpr hab
  dsimp only
  obtain ⟨A,L,rG,hA,hL,hrG,K,hgraph⟩ := boundary_uniform_finite_face_graph D hδ φ
  obtain ⟨Q₀,C,hQ₀,hC,hpoly⟩ := relative_polynomial_packing D hδ
  obtain ⟨B,hB⟩ := uniform_larger_trace Q₀ C (L+1) hpoly hC.le (by linarith)
  refine ⟨A,L,min rG (min (dist a b/4) (1/(L+2))),hA,hL,
    lt_min hrG (lt_min (by positivity) (by positivity)),K,B*K,?_⟩
  intro r hr hrs T hsep hcover p hpT
  have hrG' : r≤rG := hrs.trans (min_le_left ..)
  have hrD : r≤dist a b/4 := hrs.trans ((min_le_right ..).trans (min_le_left ..))
  have hrL : r≤1/(L+2) := hrs.trans ((min_le_right ..).trans (min_le_right ..))
  have hscale : (L+2)*r≤1 := by have hh := (le_div_iff₀ (by linarith : 0<L+2)).mp hrL; nlinarith
  have hTnt : (T:Set (Boundary D)).Nontrivial := by
    obtain ⟨u,hu,hau⟩ := hcover a
    obtain ⟨v,hv,hbv⟩ := hcover b
    refine ⟨u,hu,v,hv,?_⟩
    intro heq
    subst v
    have hh := dist_triangle a u b
    rw [dist_comm u b] at hh
    linarith
  obtain ⟨e₀,he₀,he₀R,P,n,F,hFc,hFd,hFt,hconn,hFS,hfinite,hsmall⟩ :=
    hgraph r hr hrG' T hsep hcover p hpT
  let V : Set (Boundary D) := ⋃ j,range (F j)
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun j => (F j).compact_range.isClosed)
  have hTV : (T:Set (Boundary D))⊆V := CannonConnectedSupport.finite_extras_absorbed
    hV T.finite_toSet hconn.isConnected.isPreconnected (hTnt.mono subset_union_right)
  have heq : V∪(T:Set (Boundary D))=V := union_eq_left.mpr hTV
  change IsPathConnected (V∪(T:Set (Boundary D))) at hconn
  change V∪(T:Set (Boundary D))⊆e₀ '' _ at hFS
  change Finite (ConnectedComponents ((V∪(T:Set (Boundary D)))ᶜ : Set (Boundary D))) at hfinite
  change ∀ R : Set (Boundary D), IsPreconnected R → R⊆(V∪(T:Set (Boundary D)))ᶜ →
    ∀ x∈R, ∀ y∈R, dist x y<L*r at hsmall
  rw [heq] at hconn hFS hfinite hsmall
  have hn : 0<n := by
    by_contra hn
    have hn0 : n=0 := Nat.eq_zero_of_not_pos hn
    obtain ⟨x,hx⟩ := hTnt.nonempty
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hTV hx)
    exact (Nat.not_lt_zero i.val) (hn0 ▸ i.isLt)
  let e : ℂ → Boundary D := e₀ ∘ complexPlaneL
  have he : IsOpenEmbedding e := he₀.comp complexPlaneL.toHomeomorph.isOpenEmbedding
  have heR : range e={p}ᶜ := by rw [show range e=range e₀ from (complexPlaneL.surjective.range_comp e₀),he₀R]
  obtain ⟨Q,hQ⟩ := finite_segments_pull P
  have hVS : V⊆e '' (⋃ q∈Q,segment ℝ q.1 q.2) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hFS hx
    refine ⟨complexPlaneL.symm y,?_,by simp [e,Function.comp_def]⟩
    rw [←hQ]
    simpa using hy
  have hrange (i : Fin n) : range (F i)⊆range e :=
    (subset_iUnion (fun j => range (F j)) i).trans (hVS.trans (image_subset_range ..))
  have hQs (i : Fin n) : e ⁻¹' range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2 := by
    intro z hz
    obtain ⟨w,hw,heq⟩ := hVS (mem_iUnion.mpr ⟨i,hz⟩)
    exact he.injective heq ▸ hw
  have hwide (x : Boundary D) : intersectionCount F (ball x ((L+1)*r))≤B*K := by
    have hh := hB r A hr hA (by convert hscale using 1; ring) T hsep hcover
      (fun i => range (F i)) K (fun x => by simpa only [traceCard,intersectionCount_eq_card] using hFt x) x
    simpa only [traceCard,intersectionCount_eq_card] using hh
  let Faces := ConnectedComponents (Vᶜ : Set (Boundary D))
  let _ : DiscreteTopology Faces := complement_components_discrete hV
  let π : (Vᶜ : Set (Boundary D)) → Faces := ConnectedComponents.mk
  have hπ : Continuous π := ConnectedComponents.continuous_coe
  obtain ⟨S,labels,hcl,hlabels⟩ := chart_tame_face_structure e he F hrange hFc Q hQs hπ
  refine ⟨e,he,heR,Q,n,hn,F,hFc,hFd,hFt,hwide,hconn,hTV,hVS,hfinite,hsmall,
    S,labels,hcl,hlabels,?_⟩
  intro d
  have hR := component_region_connected Vᶜ d
  obtain ⟨x,hx⟩ := hR.nonempty
  have hRd : region Vᶜ π d⊆closedBall x (L*r) := by
    intro y hy
    simpa only [mem_closedBall,dist_comm] using (hsmall _ hR.isPreconnected (region_subset Vᶜ π d) x hx y hy).le
  have hclose : closure (region Vᶜ π d)⊆closedBall x (L*r) :=
    closure_minimal hRd isClosed_closedBall
  have hsub : S d⊆{i | (range (F i)∩ball x ((L+1)*r)).Nonempty} := by
    intro i hi
    refine ⟨F i 0,mem_range_self 0,?_⟩
    have hh : F i 0∈closure (region Vᶜ π d) := by
      rw [hcl d]
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,mem_range_self 0⟩)
    have hd := hclose hh
    change dist (F i 0) x≤L*r at hd
    change dist (F i 0) x<(L+1)*r
    nlinarith
  calc
    Nat.card (S d)≤Nat.card {i | (range (F i)∩ball x ((L+1)*r)).Nonempty} :=
      Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _=intersectionCount F (ball x ((L+1)*r)) := by
      simp [intersectionCount_eq_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
    _≤B*K := hwide x
end CannonRelease
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.UnitCircle ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonCircleBoundary
open Set Topology Metric
open scoped OnePoint
lemma real_interval_bounded {S : Set ℝ} (hS : IsPreconnected S)
    {b c : ℝ} (hbc : b<c) (hb : b∈closure S\S) (hc : c∈closure S\S) :
    S⊆Icc b c := by
  intro z hz
  constructor
  · by_contra h
    have hzb : z<b := lt_of_not_ge h
    obtain ⟨w,hw,hwS⟩ := (mem_closure_iff_nhds.mp hc.1) (Ioi b) (isOpen_Ioi.mem_nhds hbc)
    exact hb.2 (hS.ordConnected.out hz hwS ⟨hzb.le,hw.le⟩)
  · by_contra h
    have hcz : c<z := lt_of_not_ge h
    obtain ⟨w,hw,hwS⟩ := (mem_closure_iff_nhds.mp hb.1) (Iio c) (isOpen_Iio.mem_nhds hbc)
    exact hc.2 (hS.ordConnected.out hwS hz ⟨hw.le,hcz.le⟩)
lemma onePoint_boundary_unique {S : Set (OnePoint ℝ)} (hS : IsPreconnected S)
    (hinf : (∞ : OnePoint ℝ)∈closure S\S) {b c : ℝ}
    (hb : (b : OnePoint ℝ)∈closure S\S) (hc : (c : OnePoint ℝ)∈closure S\S) : b=c := by
  let T : Set ℝ := ((↑) : ℝ → OnePoint ℝ) ⁻¹' S
  have he : ((↑) : ℝ → OnePoint ℝ) '' T=S := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro z hz
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h => hinf.2 (h ▸ hz))
    exact ⟨w,hz,rfl⟩
  have hT : IsPreconnected T := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.mp (he ▸ hS)
  have hcl : closure T=((↑) : ℝ → OnePoint ℝ) ⁻¹' closure S := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image,he]
  have hbT : b∈closure T\T := ⟨by rw [hcl]; exact hb.1,hb.2⟩
  have hcT : c∈closure T\T := ⟨by rw [hcl]; exact hc.1,hc.2⟩
  by_contra hbc
  have hbounded : ∃ l u : ℝ,T⊆Icc l u := by
    rcases lt_or_gt_of_ne hbc with h|h
    · exact ⟨b,c,real_interval_bounded hT h hbT hcT⟩
    · exact ⟨c,b,real_interval_bounded hT h hcT hbT⟩
  obtain ⟨l,u,hlu⟩ := hbounded
  have hcompact := (isCompact_Icc (a:=l) (b:=u)).image OnePoint.continuous_coe
  have hsub : S⊆((↑) : ℝ → OnePoint ℝ) '' Icc l u := by
    rw [←he]
    exact image_mono hlu
  have hinfmem := (closure_minimal hsub hcompact.isClosed) hinf.1
  exact OnePoint.infty_notMem_image_coe hinfmem
public abbrev UnitCircle := sphere (0 : ℂ) 1
public def circleChart (a : UnitCircle) : OnePoint ℝ ≃ₜ UnitCircle := by
  have ha : ‖(a:ℂ)‖=1 := by simpa only [mem_sphere_zero_iff_norm] using a.property
  have hane : (a:ℂ)≠0 := by intro h; simp [h] at ha
  letI : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hdim : Module.finrank ℝ (ℝ ∙ (a:ℂ))ᗮ=1 :=
    Submodule.finrank_orthogonal_span_singleton (n:=1) hane
  let e : ℝ ≃L[ℝ] (ℝ ∙ (a:ℂ))ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simpa using hdim.symm)).some
  exact e.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere ha)
@[simp] lemma circleChart_infty (a : UnitCircle) : circleChart a ∞=a := by
  rfl
theorem circle_boundary_no_three {S : Set UnitCircle} (hS : IsPreconnected S)
    {a b c : UnitCircle} (ha : a∈closure S\S) (hb : b∈closure S\S)
    (hc : c∈closure S\S) (hab : a≠b) (hac : a≠c) : b=c := by
  let H := circleChart a
  let T : Set (OnePoint ℝ) := H.symm '' S
  have hT : IsPreconnected T := hS.image H.symm H.symm.continuous.continuousOn
  have hcl : closure T=H.symm '' closure S := H.symm.isClosedEmbedding.closure_image_eq S
  have hboundary {z : UnitCircle} (hz : z∈closure S\S) : H.symm z∈closure T\T := by
    refine ⟨?_,?_⟩
    · rw [hcl]; exact mem_image_of_mem _ hz.1
    · rintro ⟨w,hw,he⟩
      exact hz.2 (H.symm.injective he ▸ hw)
  have hH : H ∞=a := circleChart_infty a
  have hainf : H.symm a=∞ := H.symm_apply_eq.mpr hH.symm
  have hinf : (∞ : OnePoint ℝ)∈closure T\T := hainf ▸ hboundary ha
  have hbinf : H.symm b≠∞ := fun h => hab (H.symm.injective (hainf.trans h.symm))
  have hcinf : H.symm c≠∞ := fun h => hac (H.symm.injective (hainf.trans h.symm))
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp hbinf
  obtain ⟨y,hy⟩ := OnePoint.ne_infty_iff_exists.mp hcinf
  have he := onePoint_boundary_unique hT hinf (hx.symm ▸ hboundary hb) (hy.symm ▸ hboundary hc)
  apply H.symm.injective
  rw [←hx,←hy,he]
end CannonCircleBoundary
namespace CannonCircleBoundary
open Set Topology Metric
public abbrev Punctured (q : ℂ) := {z : ℂ // z≠q}
public def radialDirection (q : ℂ) (z : Punctured q) : UnitCircle :=
  ⟨‖(z:ℂ)-q‖⁻¹ • ((z:ℂ)-q),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.property))⟩
lemma radialDirection_continuous (q : ℂ) : Continuous (radialDirection q) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun z : Punctured q => (z:ℂ)-q) :=
    continuous_subtype_val.sub continuous_const
  exact (h.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.property))).smul h
lemma radialDirection_reconstruct (q : ℂ) (z : Punctured q) :
    (z:ℂ)=q+‖(z:ℂ)-q‖ • (radialDirection q z:ℂ) := by
  have hn : ‖(z:ℂ)-q‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.property)
  simp only [radialDirection,smul_smul,mul_inv_cancel₀ hn,one_smul]
  abel
lemma radial_ne (q : ℂ) (u : UnitCircle) {s : ℝ} (hs : 0<s) : q+s•(u:ℂ)≠q := by
  have hu : (u:ℂ)≠0 := by
    have hh : ‖(u:ℂ)‖=1 := mem_sphere_zero_iff_norm.mp u.property
    intro h
    simp [h] at hh
  intro he
  have h : s•(u:ℂ)=0 := add_left_cancel (he.trans (add_zero q).symm)
  exact (smul_ne_zero hs.ne' hu) h
lemma radialDirection_radial (q : ℂ) (u : UnitCircle) {s : ℝ} (hs : 0<s) :
    radialDirection q ⟨q+s•(u:ℂ),radial_ne q u hs⟩=u := by
  apply Subtype.ext
  have hu : ‖(u:ℂ)‖=1 := mem_sphere_zero_iff_norm.mp u.property
  simp only [radialDirection,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    hu,mul_one,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
theorem radial_face_degree_two {q : ℂ} {r : ℝ} {U : Set ℂ}
    (hU : IsPreconnected U) (hUball : U⊆ball q r\{q})
    (u : Fin 3 → UnitCircle)
    (hnot : ∀ i,∀ s : ℝ,0<s → s<r → q+s•(u i:ℂ)∉U)
    (hcl : ∀ i,∃ s : ℝ,0<s ∧ q+s•(u i:ℂ)∈closure U) :
    ¬Function.Injective u := by
  let V : Set (Punctured q) := Subtype.val ⁻¹' U
  have he : Subtype.val '' V=U := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro z hz
    exact ⟨⟨z,(hUball hz).2⟩,hz,rfl⟩
  have hV : IsPreconnected V := IsInducing.subtypeVal.isPreconnected_image.mp (he ▸ hU)
  let S := radialDirection q '' V
  have hS : IsPreconnected S := hV.image _ (radialDirection_continuous q).continuousOn
  have hb (i : Fin 3) : u i∈closure S\S := by
    constructor
    · obtain ⟨s,hs,hsi⟩ := hcl i
      let z : Punctured q := ⟨q+s•(u i:ℂ),radial_ne q (u i) hs⟩
      have hz : z∈closure V := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,he]
        exact hsi
      have hh := mem_closure_image (radialDirection_continuous q).continuousAt hz
      rwa [radialDirection_radial q (u i) hs] at hh
    · rintro ⟨z,hz,heq⟩
      have hs : 0<‖(z:ℂ)-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr z.property)
      have hsr : ‖(z:ℂ)-q‖<r := by simpa only [mem_ball,dist_eq_norm] using (hUball hz).1
      have hz' : q+‖(z:ℂ)-q‖•(u i:ℂ)∈U := by
        rw [←heq,←radialDirection_reconstruct q z]
        exact hz
      exact hnot i _ hs hsr hz'
  intro hu
  have hh := circle_boundary_no_three hS (hb 0) (hb 1) (hb 2)
    (hu.ne (by decide)) (hu.ne (by decide))
  exact (by decide : (1:Fin 3)≠2) (hu hh)
end CannonCircleBoundary
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.IncidentSubsetPatch ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonFaceIncidence
open Set Topology
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
omit [TopologicalSpace D] [DiscreteTopology D] in
lemma incident_subset_of_patch {V W : Set X} {π : V → D} (hW : IsOpen W)
    {d : D} (hl : W∩V⊆region V π d) {x : X} (hx : x∈W) :
    incident V π x⊆{d} := by
  intro e he
  obtain ⟨y,hyW,hyR⟩ := (mem_closure_iff_nhds.mp he) W (hW.mem_nhds hx)
  have hy := hl ⟨hyW,region_subset _ _ _ hyR⟩
  exact hyR.2.symm.trans hy.2
end CannonFaceIncidence
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.RegionBoundaryHitsOpen ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonFaceIncidence
open Set Topology
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
lemma region_boundary_hits_in_open {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V⊆U) (hconn : IsPreconnected U) (hne : (U\V).Nonempty)
    {π : V → D} (hπ : Continuous π) (d : D) (hd : (region V π d).Nonempty) :
    ∃ x∈U\V, d∈incident V π x := by
  by_contra hn
  have hbound : closure (region V π d)⊆region V π d∪Uᶜ := by
    intro x hx
    by_cases hxU : x∈U
    · left
      have hxV : x∈V := by by_contra hxV; exact hn ⟨x,⟨hxU,hxV⟩,hx⟩
      exact closure_region_inside hV hπ hx hxV
    · exact Or.inr hxU
  have hclosed : IsClosed (region V π d∪Uᶜ) := by
    apply isClosed_of_closure_subset
    rw [closure_union,hU.isClosed_compl.closure_eq]
    exact union_subset hbound subset_union_right
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  let C : Set U := Subtype.val ⁻¹' region V π d
  have hC : IsClopen C := by
    constructor
    · have he : C=Subtype.val ⁻¹' (region V π d∪Uᶜ) := by
        ext x
        simp only [C,mem_preimage,mem_union,mem_compl_iff]
        exact or_iff_left (not_not.mpr x.property) |>.symm
      rw [he]
      exact hclosed.preimage continuous_subtype_val
    · exact (region_isOpen hV hπ d).preimage continuous_subtype_val
  obtain ⟨x,hx⟩ := hd
  have hxU : x∈U := hVU (region_subset _ _ _ hx)
  have hCe : C=univ := hC.eq_univ ⟨⟨x,hxU⟩,hx⟩
  obtain ⟨y,hyU,hyV⟩ := hne
  have hyC : (⟨y,hyU⟩ : U)∈C := hCe.symm ▸ mem_univ _
  exact hyV (region_subset _ _ _ hyC)
end CannonFaceIncidence
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.OpenPreconnectedRemovePoint ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonPlanarNeighborhood
open Set Metric Topology
open CannonFaceIncidence
theorem open_preconnected_remove_point {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (x : ℂ) : IsPreconnected (U\{x}) := by
  by_cases hx : x∈U
  swap
  · have he : U\{x}=U := by ext z; simp only [mem_sdiff,mem_singleton_iff]; constructor; exact And.left; intro hz; exact ⟨hz,fun h => hx (h ▸ hz)⟩
    rwa [he]
  have hV : IsOpen (U\{x}) := hU.sdiff isClosed_singleton
  let _ : LocallyConnectedSpace (U\{x} : Set ℂ) := hV.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (U\{x} : Set ℂ)) := inferInstance
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : ball x r\{x}⊆U\{x} := sdiff_subset_sdiff_left hrU
  obtain ⟨d,hd⟩ := label_on_connected ConnectedComponents.continuous_coe
    (punctured_ball_connected x hr) hsub
  have hi : incident (U\{x}) ConnectedComponents.mk x⊆{d} := by
    apply incident_subset_of_patch isOpen_ball _ (mem_ball_self hr)
    intro y hy
    exact hd ⟨hy.1,hy.2.2⟩
  have hconstant (e : ConnectedComponents (U\{x} : Set ℂ)) : e=d := by
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe e
    obtain ⟨y,⟨hyU,hyV⟩,hy⟩ := region_boundary_hits_in_open hU hV sdiff_subset hc
      ⟨x,hx,fun h => h.2 (mem_singleton x)⟩ ConnectedComponents.continuous_coe
      (ConnectedComponents.mk z) ⟨z,z.property,rfl⟩
    have hyx : y=x := by by_contra hn; exact hyV ⟨hyU,hn⟩
    subst y
    exact hi hy
  have : PreconnectedSpace (U\{x} : Set ℂ) := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro a
    apply eq_univ_of_forall
    intro b
    exact ConnectedComponents.coe_eq_coe'.mp ((hconstant _).trans (hconstant _).symm)
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
theorem open_preconnected_remove_finite {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (T : Finset ℂ) : IsPreconnected (U\(T:Set ℂ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hc
  | @insert x T hx ih =>
    have he : U\(↑(insert x T):Set ℂ)=(U\(T:Set ℂ))\{x} := by ext z; simp; tauto
    rw [he]
    exact open_preconnected_remove_point (hU.sdiff T.finite_toSet.isClosed) ih x
end CannonPlanarNeighborhood
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.ComponentRegion ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonFaceIncidence
open Set Topology
variable {X : Type*} [TopologicalSpace X]
lemma component_region_eq (V : Set X) (x : V) :
    region V ConnectedComponents.mk (ConnectedComponents.mk x)=connectedComponentIn V x.val := by
  rw [connectedComponentIn_eq_image x.property]
  ext y
  constructor
  · rintro ⟨hy,hye⟩
    exact ⟨⟨y,hy⟩,ConnectedComponents.coe_eq_coe'.mp hye,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,ConnectedComponents.coe_eq_coe'.mpr hy⟩
lemma component_region_connected (V : Set X) (d : ConnectedComponents V) :
    IsConnected (region V ConnectedComponents.mk d) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe d
  rw [component_region_eq]
  exact isConnected_connectedComponentIn_iff.mpr x.property
lemma component_regions_disjoint (V : Set X) {d e : ConnectedComponents V} (hne : d≠e) :
    Disjoint (region V ConnectedComponents.mk d) (region V ConnectedComponents.mk e) := by
  apply disjoint_left.mpr
  rintro x ⟨hx,hd⟩ ⟨hx',he⟩
  exact hne (hd.symm.trans he)
end CannonFaceIncidence
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Reverse ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonPlanarCorner
public def reverse (a : Arc ℂ) : Arc ℂ where
  map := a.path.symm.toContinuousMap
  injective := fun _ _ h => unitInterval.symm_bijective.injective (a.injective h)
@[simp] lemma reverse_apply (a : Arc ℂ) (t : I) : a.reverse t=a (unitInterval.symm t) := rfl
@[simp] lemma reverse_zero (a : Arc ℂ) : a.reverse 0=a 1 := by simp
@[simp] lemma reverse_one (a : Arc ℂ) : a.reverse 1=a 0 := by simp
@[simp] lemma reverse_range (a : Arc ℂ) : range a.reverse=range a :=
  Path.symm_range a.path
lemma local_arc_flat {K : Set ℂ} {x : ℂ} (a : Arc ℂ)
    (Q : Finset (ℂ × ℂ)) (hQ : range a ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {t : I} (ht₀ : 0<t) (ht₁ : t<1) (ht : a t=x)
    {U : Set ℂ} (hU : IsOpen U) (hxU : x∈U)
    (hUK : ∀ z∈U, z∈K ↔ z∈range a) :
    ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ x∈W ∧
      H (0,0)=x ∧ ∀ z∈W, (z∈K ↔ z∈H '' horizontal) := by
  obtain ⟨H,W,hW,htW,h₀,hW'⟩ := tame_graph_flat_chart (fun _ : Unit => a)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) Q (fun _ => hQ) () ht₀ ht₁
  refine ⟨H,W∩U,hW.inter hU,⟨ht ▸ htW,hxU⟩,h₀.trans ht,?_⟩
  intro z hz
  exact (hUK z hz.2).trans (by simpa only [iUnion_const] using hW' z hz.1)
lemma pair_start_local_arc (a b : Arc ℂ) (hab : a 0=b 0)
    (hc : ∀ s t, a s=b t → (s=0∨s=1) ∧ (t=0∨t=1)) :
    ∃ (c : Arc ℂ) (t : I) (U : Set ℂ), 0<t ∧ t<1 ∧ c t=a 0 ∧
      IsOpen U ∧ a 0∈U ∧ range c⊆range a∪range b ∧
      ∀ z∈U, (z∈range a∪range b ↔ z∈range c) := by
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have hm₀ : 0 < m := by change (0:ℝ)<1/2; norm_num
  have hm₁ : m < 1 := by change (1/2:ℝ)<1; norm_num
  let A := a.subarc 0 m hm₀.ne
  let B := b.subarc 0 m hm₀.ne
  let p : Path (a m) (a 0) := A.path.symm.cast (by simp [A]) (by simp [A])
  let q : Path (a 0) (b m) := B.path.cast (by simpa [B] using hab) (by simp [B])
  have hp (s : I) : p s=a (Icc.convexComb 0 m (unitInterval.symm s)) := rfl
  have hq (s : I) : q s=b (Icc.convexComb 0 m s) := rfl
  have hpq (s t : I) (he : p s=q t) : s=1 ∧ t=0 := by
    obtain ⟨hs,ht⟩ := hc _ _ he
    have hsₘ : Icc.convexComb 0 m (unitInterval.symm s) ≤ m := Icc.convexComb_le hm₀.le _
    have htₘ : Icc.convexComb 0 m t ≤ m := Icc.convexComb_le hm₀.le _
    have hs₀ : Icc.convexComb 0 m (unitInterval.symm s)=0 := hs.resolve_right (fun h => hm₁.not_ge (h ▸ hsₘ))
    have ht₀ : Icc.convexComb 0 m t=0 := ht.resolve_right (fun h => hm₁.not_ge (h ▸ htₘ))
    have hsval := congrArg Subtype.val hs₀
    have htval := congrArg Subtype.val ht₀
    constructor <;> apply Subtype.ext
    · simp only [Icc.coe_convexComb,unitInterval.coe_symm_eq] at hsval
      change (s:ℝ)=1
      dsimp [m] at hsval
      linarith
    · simp only [Icc.coe_convexComb] at htval
      change (t:ℝ)=0
      dsimp [m] at htval
      linarith
  have hpi : Function.Injective p := fun s t he =>
    unitInterval.symm_bijective.injective (A.injective he)
  have hqi : Function.Injective q := B.injective
  let c : Arc ℂ := ⟨(p.trans q).toContinuousMap,trans_injective p q hpi hqi hpq⟩
  have hcrange : range c=a '' Icc 0 m ∪ b '' Icc 0 m := by
    change range (p.trans q)=_
    rw [Path.trans_range]
    have hpR : range p=range A := by exact Path.symm_range A.path
    rw [hpR]
    change range A∪range B=_
    rw [subarc_range_eq a hm₀,subarc_range_eq b hm₀]
  let T : Set ℂ := a '' Ici m ∪ b '' Ici m
  have hT : IsClosed T :=
    (isClosed_Ici.isCompact.image a.continuous).isClosed.union
      (isClosed_Ici.isCompact.image b.continuous).isClosed
  have hxT : a 0∉T := by
    rintro (⟨s,hs,he⟩|⟨s,hs,he⟩)
    · have he₀ := a.injective he
      subst s
      exact hm₀.not_ge hs
    · have he₀ := b.injective (he.trans hab)
      subst s
      exact hm₀.not_ge hs
  refine ⟨c,m,Tᶜ,hm₀,hm₁,?_,hT.isOpen_compl,hxT,?_,?_⟩
  · change (p.trans q) m=a 0
    rw [Path.trans_apply]
    split_ifs with h
    · have hr : (⟨2*(m:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨m.2.1,h⟩⟩:I)=1 := by apply Subtype.ext; dsimp [m]; norm_num
      rw [hr,Path.target]
    · exact (h (by change (1/2:ℝ)≤1/2; rfl)).elim
  · rw [hcrange]
    exact union_subset_union (image_subset_range _ _) (image_subset_range _ _)
  · intro z hz
    rw [hcrange]
    constructor
    · rintro (⟨s,rfl⟩|⟨s,rfl⟩)
      · exact Or.inl ⟨s,⟨unitInterval.nonneg s,le_of_not_ge (fun hm => hz (Or.inl ⟨s,hm,rfl⟩))⟩,rfl⟩
      · exact Or.inr ⟨s,⟨unitInterval.nonneg s,le_of_not_ge (fun hm => hz (Or.inr ⟨s,hm,rfl⟩))⟩,rfl⟩
    · intro hh
      exact union_subset_union (image_subset_range _ _) (image_subset_range _ _) hh
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonPlanarCorner CannonFaceIncidence
lemma pair_start_flat (a b : Arc ℂ) (hab : a 0 = b 0)
    (hc : ∀ s t, a s = b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2) :
    ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ a 0 ∈ W ∧
      H (0,0)=a 0 ∧ ∀ z∈W, (z∈range a ∪ range b ↔ z∈H '' horizontal) := by
  obtain ⟨c,t,U,ht₀,ht₁,ht,hU,hxU,hsub,hUK⟩ := pair_start_local_arc a b hab hc
  exact local_arc_flat c Q (fun z hz => (hsub hz).elim (fun h => ha h) (fun h => hb h)) ht₀ ht₁ ht hU hxU hUK
theorem pair_flat_at_left (a b : Arc ℂ) (hab₀ : a 0 = b 0) (hab₁ : a 1 = b 1)
    (hc : ∀ s t, a s = b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2) (t : I) :
    ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ a t ∈ W ∧
      H (0,0)=a t ∧ ∀ z∈W, (z∈range a ∪ range b ↔ z∈H '' horizontal) := by
  by_cases ht₀ : t=0
  · subst t
    exact pair_start_flat a b hab₀ hc Q ha hb
  by_cases ht₁ : t=1
  · subst t
    have hc' : ∀ s t, a.reverse s = b.reverse t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
      intro s t he
      obtain ⟨hs,ht⟩ := hc _ _ he
      simpa only [unitInterval.symm_eq_zero,unitInterval.symm_eq_one,or_comm] using And.intro hs ht
    have hh := pair_start_flat a.reverse b.reverse (by simpa) hc' Q
      (by simpa using ha) (by simpa using hb)
    simpa using hh
  have ht₀' : 0<t := lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht₀)
  have ht₁' : t<1 := lt_of_le_of_ne (unitInterval.le_one t) ht₁
  have htB : a t ∉ range b := by
    rintro ⟨s,hs⟩
    exact ((hc t s hs.symm).1).elim ht₀ ht₁
  exact local_arc_flat a Q ha ht₀' ht₁' rfl
    b.compact_range.isClosed.isOpen_compl htB (fun z hz => or_iff_left hz)
theorem pair_incident_labels (a b : Arc ℂ) (hab₀ : a 0 = b 0) (hab₁ : a 1 = b 1)
    (hc : ∀ s t, a s = b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {π : ((range a ∪ range b)ᶜ : Set ℂ) → D} (hπ : Continuous π) :
    ∃ labels : Bool → D, ∀ x∈range a ∪ range b,
      incident _ π x=range labels := by
  let K : Set ℂ := range a ∪ range b
  have hK : IsPreconnected K :=
    IsPreconnected.union' ⟨a 0,mem_range_self 0,⟨0,hab₀.symm⟩⟩
      (isPreconnected_range a.continuous) (isPreconnected_range b.continuous)
  have hflat : ∀ x∈K, ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ x∈W ∧
      H (0,0)=x ∧ ∀ z∈W, (z∈K ↔ z∈H '' horizontal) := by
    rintro x (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact pair_flat_at_left a b hab₀ hab₁ hc Q ha hb t
    · have hh := pair_flat_at_left b a hab₀.symm hab₁.symm
        (fun s t he => (hc t s he.symm).symm) Q hb ha t
      simpa only [K,union_comm] using hh
  have hloc₀ : ∀ x∈K, ∃ U : Set ℂ, IsOpen U ∧ x∈U ∧
      ∃ labels : Bool → D, ∀ y∈U∩K, incident _ π y=range labels := by
    intro x hx
    obtain ⟨H,W,hW,hxW,h₀,hW'⟩ := hflat x hx
    have he (z : ℂ) : z∈H '' horizontal ↔ (H.symm z).2=0 := by
      rw [H.image_eq_preimage_symm]
      rfl
    obtain ⟨U,hU,h₀U,_,labels,hlabels⟩ := flat_chart_incidence hπ H hW (h₀.symm ▸ hxW)
      (fun z hz => not_congr ((hW' z hz).trans (he z)))
    exact ⟨U,hU,h₀ ▸ h₀U,labels,by simpa only [compl_compl] using hlabels⟩
  have hloc : ∀ x∈K, ∃ U : Set ℂ, IsOpen U ∧ x∈U ∧
      ∀ y∈K∩U, incident _ π y=incident _ π x := by
    intro x hx
    obtain ⟨U,hU,hxU,l,hl⟩ := hloc₀ x hx
    exact ⟨U,hU,hxU,fun y hy => (hl y hy.symm).trans (hl x ⟨hxU,hx⟩).symm⟩
  have hxK : a 0∈K := Or.inl (mem_range_self 0)
  obtain ⟨U,hU,hxU,l,hl⟩ := hloc₀ (a 0) hxK
  refine ⟨l,fun x hx => ?_⟩
  exact (incident_constant_on_preconnected hK hloc x hx (a 0) hxK).trans (hl (a 0) ⟨hxU,hxK⟩)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
theorem pair_labels_surjective (a b : Arc ℂ) (hab₀ : a 0 = b 0) (hab₁ : a 1 = b 1)
    (hc : ∀ s t, a s = b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {π : ((range a ∪ range b)ᶜ : Set ℂ) → D} (hπ : Continuous π)
    (hπs : Function.Surjective π) :
    ∃ labels : Bool → D, Function.Surjective labels ∧
      ∀ x∈range a ∪ range b, incident _ π x=range labels := by
  obtain ⟨l,hl⟩ := pair_incident_labels a b hab₀ hab₁ hc Q ha hb hπ
  refine ⟨l,?_,hl⟩
  intro d
  obtain ⟨z,hz⟩ := hπs d
  have hd : (region _ π d).Nonempty := ⟨z.val,z.property,hz⟩
  have hK : IsClosed (range a ∪ range b) := a.compact_range.isClosed.union b.compact_range.isClosed
  obtain ⟨x,hx,_,hxd⟩ := region_boundary_hits hK (T:=∅) isClosed_empty (empty_subset _)
    (by simpa using (isPreconnected_univ : IsPreconnected (univ : Set ℂ)))
    ⟨a 0,Or.inl (mem_range_self 0),notMem_empty _⟩ hπ d hd
  change d∈range l
  rw [←hl x hx]
  exact hxd
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval
lemma centered_chord_endpoints (A B : ℂ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1/2) :
    let x := A+(1/2:ℝ)•(B-A)
    let c := ε•(B-A)
    x-c∈segment ℝ A B ∧ x+c∈segment ℝ A B := by
  dsimp
  rw [segment_eq_image']
  constructor
  · refine ⟨1/2-ε,⟨by linarith,by linarith⟩,?_⟩
    simp only [sub_smul]
    abel
  · refine ⟨1/2+ε,⟨by linarith,by linarith⟩,?_⟩
    simp only [add_smul]
    abel
lemma centered_chord_ball (A B : ℂ) (hAB : A≠B) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z∈segment ℝ A B)
    (hb : z∈ball (A+(1/2:ℝ)•(B-A)) ‖ε•(B-A)‖) :
    z∈segment ℝ (A+(1/2:ℝ)•(B-A)-ε•(B-A))
      (A+(1/2:ℝ)•(B-A)+ε•(B-A)) := by
  rw [segment_eq_image'] at hz ⊢
  obtain ⟨s,hs,rfl⟩ := hz
  have hD : 0 < ‖B-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have he : A+s•(B-A)-(A+(1/2:ℝ)•(B-A))=(s-1/2)•(B-A) := by rw [sub_smul]; abel
  have habs : |s-1/2| < ε := by
    rw [mem_ball,dist_eq_norm,he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hε] at hb
    exact (mul_lt_mul_iff_left₀ hD).mp hb
  have hlo := (abs_lt.mp habs).1
  have hhi := (abs_lt.mp habs).2
  refine ⟨(s-1/2+ε)/(2*ε),⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity : 0 < 2*ε)).mpr (by linarith)⟩,?_⟩
  have hd : (A+(1/2:ℝ)•(B-A)+ε•(B-A))-
      (A+(1/2:ℝ)•(B-A)-ε•(B-A))=(2*ε)•(B-A) := by
    rw [mul_smul,two_smul]; abel
  dsimp only
  rw [hd,smul_smul,div_mul_cancel₀ _ (by positivity : 2*ε≠0)]
  simp only [add_smul,sub_smul]
  abel
theorem pair_isolated_chord (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ)) (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2) :
    ∃ (u v : I) (x c : ℂ), u < v ∧ c≠0 ∧ a u=x-c ∧ a v=x+c ∧
      a '' Icc u v=segment ℝ (a u) (a v) ∧
      (range a ∪ range b)∩ball x ‖c‖ ⊆ a '' Icc u v := by
  let m : I := ⟨1/2,by constructor  <;> norm_num⟩
  obtain ⟨p,q,hpm,hmq,hleft,_,_⟩ := tame_interior_corner Q a ha
    (t:=m) (by change (0:ℝ) < 1/2; norm_num) (by change (1/2:ℝ) < 1; norm_num)
  let D := a m-a p
  have hD : D≠0 := sub_ne_zero.mpr (a.injective.ne hpm.ne.symm)
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  let x := a p+(1/2:ℝ)•D
  have hxseg : x∈segment ℝ (a p) (a m) := by
    rw [segment_eq_image']
    exact ⟨1/2,by constructor  <;> norm_num,rfl⟩
  obtain ⟨w,hw,hwx⟩ := hleft.symm ▸ hxseg
  have hxp : x≠a p := by
    intro he
    have hh : (1/2:ℝ)•D=0 := by
      change a p+(1/2:ℝ)•D=a p at he
      exact add_left_cancel (he.trans (add_zero (a p)).symm)
    exact hD ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  have hxm : x≠a m := by
    intro he
    have hh : (1/2:ℝ)•D=D := by
      change a p+(1/2:ℝ)•D=a m at he
      exact eq_sub_of_add_eq (by rwa [add_comm])
    have hh' : ((1/2:ℝ)-1)•D=0 := by rw [sub_smul,one_smul,hh,sub_self]
    exact hD ((smul_eq_zero.mp hh').resolve_left (by norm_num))
  have hpw : p < w := lt_of_le_of_ne hw.1 (fun he => hxp (he ▸ hwx).symm)
  have hwm : w  <  m := lt_of_le_of_ne hw.2 (fun he => hxm (he ▸ hwx).symm)
  let T : Set ℂ := a '' Iic p ∪ a '' Ici m ∪ range b
  have hT : IsClosed T :=
    ((isClosed_Iic.isCompact.image a.continuous).isClosed.union
      (isClosed_Ici.isCompact.image a.continuous).isClosed).union b.compact_range.isClosed
  have hxT : x∉T := by
    rintro ((⟨s,hs,he⟩|⟨s,hs,he⟩)|⟨s,hs⟩)
    · have he' := a.injective (he.trans hwx.symm)
      subst s
      exact hpw.not_ge hs
    · have he' := a.injective (he.trans hwx.symm)
      subst s
      exact hwm.not_ge hs
    · rcases (hc w s (hwx.trans hs.symm)).2 with rfl | rfl
      · have hwzero := a.injective ((hwx.trans hs.symm).trans hab₀.symm)
        exact (not_lt_of_ge (show (0:I) ≤ p from p.2.1)) (hwzero ▸ hpw)
      · have hwone := a.injective ((hwx.trans hs.symm).trans hab₁.symm)
        exact (not_lt_of_ge (show m ≤ (1:I) from m.2.2)) (hwone ▸ hwm)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hT.isOpen_compl.mem_nhds hxT)
  let ε := min (1/4) (δ/(2*‖D‖))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε₁ : ε < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  let c : ℂ := ε•D
  have hcn : ‖c‖=ε*‖D‖ := by simp [c,Real.norm_eq_abs,abs_of_pos hε]
  have hc₀ : c≠0 := smul_ne_zero hε.ne' hD
  have hcδ : ‖c‖ < δ := by
    rw [hcn]
    have hh : ε*(2*‖D‖) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right (1/4) (δ/(2*‖D‖)))
    nlinarith
  have hend := centered_chord_endpoints (a p) (a m) hε hε₁
  change x-c∈segment ℝ (a p) (a m) ∧ x+c∈segment ℝ (a p) (a m) at hend
  obtain ⟨u,hu,hu'⟩ := hleft.symm ▸ hend.1
  obtain ⟨v,hv,hv'⟩ := hleft.symm ▸ hend.2
  have huv : u≠v := by
    intro he
    have hh : x-c=x+c := hu'.symm.trans (he ▸ hv')
    have hh' : c+c=0 := by linear_combination -hh
    exact hc₀ (by linear_combination (1/2:ℂ)*hh')
  have hsmall : (range a ∪ range b)∩ball x ‖c‖ ⊆ segment ℝ (x-c) (x+c) := by
    rintro z ⟨hz,hzb⟩
    have hzT : z∉T := hball (ball_subset_ball hcδ.le hzb)
    rcases hz with ⟨s,rfl⟩|hz
    · have hsp : p ≤ s := le_of_not_ge (fun hh => hzT (Or.inl (Or.inl ⟨s,hh,rfl⟩)))
      have hsm : s  ≤  m := le_of_not_ge (fun hh => hzT (Or.inl (Or.inr ⟨s,hh,rfl⟩)))
      exact centered_chord_ball (a p) (a m) (a.injective.ne hpm.ne) hε
        (hleft ▸ ⟨s,⟨hsp,hsm⟩,rfl⟩) hzb
    · exact (hzT (Or.inr hz)).elim
  rcases lt_or_gt_of_ne huv with huv|hvu
  · have he := segment_subarc_image a hpm huv hleft
      (fun s hs => ⟨hu.1.trans hs.1,hs.2.trans hv.2⟩)
    refine ⟨u,v,x,c,huv,hc₀,hu',hv',he,?_⟩
    rw [he,hu',hv']
    exact hsmall
  · have he := segment_subarc_image a hpm hvu hleft
      (fun s hs => ⟨hv.1.trans hs.1,hs.2.trans hu.2⟩)
    refine ⟨v,u,x,-c,hvu,neg_ne_zero.mpr hc₀,?_,?_,he,?_⟩
    · simpa using hv'
    · simpa only [sub_eq_add_neg] using hu'
    · rw [norm_neg,he,hv',hu',segment_symm]
      exact hsmall
end CannonEmbeddedArc.Arc
noncomputable section
open Set Topology unitInterval
namespace CannonWinding
open Set Topology unitInterval
lemma turn_path_trans {a b c : Circle} (p : Path a b) (q : Path b c) :
    turn (p.trans q).toContinuousMap=turn p.toContinuousMap+turn q.toContinuousMap := by
  let f := lift p.toContinuousMap
  let g := lift q.toContinuousMap
  let P : Path (f 0) (f 1) := ⟨f,rfl,rfl⟩
  let Q : Path (f 1) (g 1+f 1-g 0) :=
    ⟨⟨fun t => g t+f 1-g 0,by fun_prop⟩,by ring,rfl⟩
  have hP (t : I) : Circle.exp (P t)=p t := lift_exp _ t
  have hQ (t : I) : Circle.exp (Q t)=q t := by
    change Circle.exp (g t+f 1-g 0)=q t
    simp only [Circle.exp_sub,Circle.exp_add,f,g,lift_exp]
    simp
  have hL (t : I) : Circle.exp ((P.trans Q) t)=(p.trans q) t := by
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> simp only [hP,hQ]
  rw [turn_eq_of_lift _ (P.trans Q).toContinuousMap hL]
  change (P.trans Q) 1-(P.trans Q) 0=_
  rw [Path.target,Path.source]
  dsimp only [turn,f,g]
  ring
lemma winding_path_trans {a b c : ℂ} (p : Path a b) (q : Path b c)
    (z : ℂ) (hp : z∉range p) (hq : z∉range q) :
    winding (p.trans q).toContinuousMap z (by change z∉range (p.trans q); rw [Path.trans_range]; exact not_or.mpr ⟨hp,hq⟩)=
      winding p.toContinuousMap z hp+winding q.toContinuousMap z hq := by
  let f := direction (p.toContinuousMap-.const I z) (fun t ht => hp ⟨t,sub_eq_zero.mp ht⟩)
  let g := direction (q.toContinuousMap-.const I z) (fun t ht => hq ⟨t,sub_eq_zero.mp ht⟩)
  have hfg : f 1=g 0 := by
    apply Circle.ext
    simp [f,g,direction_coe]
  let P : Path (f 0) (f 1) := ⟨f,rfl,rfl⟩
  let Q : Path (f 1) (g 1) := ⟨g,hfg.symm,rfl⟩
  have he : direction ((p.trans q).toContinuousMap-.const I z)
      (fun t ht => (show z∉range (p.trans q) by rw [Path.trans_range]; exact not_or.mpr ⟨hp,hq⟩)
        ⟨t,sub_eq_zero.mp ht⟩)=(P.trans Q).toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    apply Circle.ext
    change ((p.trans q) t-z)/(‖(p.trans q) t-z‖:ℂ)=((P.trans Q) t:ℂ)
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> rfl
  change turn (direction _ _)=turn f+turn g
  rw [he]
  exact turn_path_trans P Q
lemma winding_path_homotopy {a : ℂ} {p q : Path a a} (H : p.Homotopy q)
    (z : ℂ) (hz : z∉range H) :
    winding p.toContinuousMap z (fun ⟨t,ht⟩ => hz ⟨(0,t),by simpa using ht⟩)=
      winding q.toContinuousMap z (fun ⟨t,ht⟩ => hz ⟨(1,t),by simpa using ht⟩) := by
  exact winding_eq_of_homotopy _ _ _ _ _ H.toHomotopy.toContinuousMap
    (fun s => (H.source s).trans (H.target s).symm)
    (fun t => H.map_zero_left t) (fun t => H.map_one_left t) hz
public def blendPaths {a b : ℂ} (p q : Path a b) : p.Homotopy q where
  toFun st := (1-(st.1:ℝ)) • p st.2+(st.1:ℝ) • q st.2
  continuous_toFun := by fun_prop
  map_zero_left := by intro t; simp
  map_one_left := by intro t; simp
  prop' := by
    intro s t ht
    rcases ht with rfl|ht
    · simp
      ring
    · have : t=1 := ht
      subst t
      simp
      ring
public def upperSemi : Path (-1 : ℂ) 1 where
  toFun t := Circle.exp (Real.pi*(1-(t:ℝ)))
  continuous_toFun := by fun_prop
  source' := by change (Circle.exp (Real.pi*(1-(0:ℝ))):ℂ)= -1; simp [Circle.coe_exp]
  target' := by simp
public def lowerSemi : Path (-1 : ℂ) 1 where
  toFun t := Circle.exp (Real.pi*(1+(t:ℝ)))
  continuous_toFun := by fun_prop
  source' := by change (Circle.exp (Real.pi*(1+(0:ℝ))):ℂ)= -1; simp [Circle.coe_exp]
  target' := by
    change (Circle.exp (Real.pi*(1+(1:ℝ))):ℂ)=1
    rw [show Real.pi*(1+(1:ℝ))=2*Real.pi by ring,Circle.exp_two_pi]
    rfl
lemma upperSemi_norm (t : I) : ‖upperSemi t‖=1 := Circle.norm_coe _
lemma lowerSemi_norm (t : I) : ‖lowerSemi t‖=1 := Circle.norm_coe _
lemma upperSemi_im (t : I) : 0≤(upperSemi t).im := by
  change 0≤(Circle.exp (Real.pi*(1-(t:ℝ))):ℂ).im
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.property.2),
    by nlinarith [t.property.1,Real.pi_pos]⟩
lemma lowerSemi_im (t : I) : (lowerSemi t).im≤0 := by
  change (Circle.exp (Real.pi*(1+(t:ℝ))):ℂ).im≤0
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
    show Real.pi*(1+(t:ℝ))=(Real.pi*(t:ℝ))+Real.pi by ring,Real.sin_add_pi]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le t.property.1,mul_le_of_le_one_right Real.pi_pos.le t.property.2⟩)
lemma winding_upperSemi :
    winding upperSemi.toContinuousMap 0 (by rintro ⟨t,ht⟩; change upperSemi t=0 at ht; have := upperSemi_norm t; rw [ht,norm_zero] at this; norm_num at this) = -Real.pi := by
  let f : C(I,ℝ) := ⟨fun t => Real.pi*(1-(t:ℝ)),by fun_prop⟩
  have he : direction (upperSemi.toContinuousMap-.const I 0) (by
      intro t ht
      have hn := upperSemi_norm t
      change upperSemi t-0=0 at ht
      rw [sub_zero] at ht
      rw [ht,norm_zero] at hn
      norm_num at hn)=Circle.exp.comp f := by
    apply ContinuousMap.ext
    intro t
    apply Circle.ext
    change (upperSemi t-0)/(‖upperSemi t-0‖:ℂ)=(Circle.exp (f t):ℂ)
    simp only [sub_zero,upperSemi_norm,Complex.ofReal_one,div_one]
    rfl
  change turn (direction _ _)=_
  rw [he,turn_eq_of_lift _ f (fun _ => rfl)]
  simp [f]
lemma winding_lowerSemi :
    winding lowerSemi.toContinuousMap 0 (by rintro ⟨t,ht⟩; change lowerSemi t=0 at ht; have := lowerSemi_norm t; rw [ht,norm_zero] at this; norm_num at this) = Real.pi := by
  let f : C(I,ℝ) := ⟨fun t => Real.pi*(1+(t:ℝ)),by fun_prop⟩
  have he : direction (lowerSemi.toContinuousMap-.const I 0) (by
      intro t ht
      have hn := lowerSemi_norm t
      change lowerSemi t-0=0 at ht
      rw [sub_zero] at ht
      rw [ht,norm_zero] at hn
      norm_num at hn)=Circle.exp.comp f := by
    apply ContinuousMap.ext
    intro t
    apply Circle.ext
    change (lowerSemi t-0)/(‖lowerSemi t-0‖:ℂ)=(Circle.exp (f t):ℂ)
    simp only [sub_zero,lowerSemi_norm,Complex.ofReal_one,div_one]
    rfl
  change turn (direction _ _)=_
  rw [he,turn_eq_of_lift _ f (fun _ => rfl)]
  simp [f]
  ring
end CannonWinding
namespace CannonWinding
open Set Topology unitInterval Metric
lemma path_outside_avoids {a b : ℂ} (p : Path a b) (hp : ∀ t, 1≤‖p t‖)
    {z : ℂ} (hz : ‖z‖<1) : z∉range p := by
  rintro ⟨t,rfl⟩
  exact (hp t).not_gt hz
lemma winding_outside_move {a : ℂ} (p : Path a a) (hp : ∀ t, 1≤‖p t‖)
    {z : ℂ} (hz : ‖z‖<1) :
    winding p.toContinuousMap z (path_outside_avoids p hp hz)=
      winding p.toContinuousMap 0 (path_outside_avoids p hp (by simp)) := by
  have hw (s : I) : ‖Path.segment z 0 s‖<1 := by
    have hs : Path.segment z 0 s∈ball (0:ℂ) 1 := by
      apply (convex_ball (0:ℂ) 1).segment_subset
        (by simpa [mem_ball,dist_zero_right] using hz) (show (0:ℂ)∈ball (0:ℂ) 1 by simp)
      rw [←Path.range_segment]
      exact mem_range_self s
    simpa [mem_ball,dist_zero_right] using hs
  have he := winding_moving_point p.toContinuousMap (by change p 0=p 1; simp)
    (Path.segment z 0).toContinuousMap (fun s => path_outside_avoids p hp (hw s))
  change winding _ (Path.segment z 0 0) _=winding _ (Path.segment z 0 1) _ at he
  simpa only [Path.source,Path.target] using he
lemma segment_diameter_im (t : I) : (Path.segment (-1:ℂ) 1 t).im=0 := by
  simp [Path.segment,AffineMap.lineMap_apply]
theorem winding_chord_replace (γ : Path (1:ℂ) (-1)) (hγ : ∀ t, 1≤‖γ t‖)
    (q : Path (-1:ℂ) 1) (hq : ∀ t, ‖q t‖=1)
    (sgn : ℝ) (hsgn : sgn=1 ∨ sgn= -1) (hside : ∀ t, sgn*(q t).im≤0)
    (η : ℝ) (hη : 0<η) (hη₁ : η<1) :
    ∃ hz : ((sgn*η:ℝ):ℂ)*Complex.I∉range ((Path.segment (-1:ℂ) 1).trans γ),
      winding ((Path.segment (-1:ℂ) 1).trans γ).toContinuousMap
        (((sgn*η:ℝ):ℂ)*Complex.I) hz =
      winding (q.trans γ).toContinuousMap 0 (by
        apply path_outside_avoids (q.trans γ) _ (by simp)
        intro t
        rw [Path.trans_apply]
        split_ifs
        · exact (hq _).ge
        · exact hγ _) := by
  let z : ℂ := ((sgn*η:ℝ):ℂ)*Complex.I
  have hnz : ‖z‖<1 := by
    rcases hsgn with rfl|rfl <;> simpa [z,norm_mul,Complex.norm_I,abs_of_pos hη] using hη₁
  have himz : sgn*z.im=η := by
    rcases hsgn with rfl|rfl <;> simp [z]
  have him (s t : I) : sgn*(blendPaths (Path.segment (-1:ℂ) 1) q (s,t)).im≤0 := by
    change sgn*(((1-(s:ℝ)) • Path.segment (-1:ℂ) 1 t+(s:ℝ) • q t).im)≤0
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,segment_diameter_im,mul_zero,zero_add]
    nlinarith [hside t,s.property.1]
  let H := (blendPaths (Path.segment (-1:ℂ) 1) q).hcomp (Path.Homotopy.refl γ)
  have hzH : z∉range H := by
    rintro ⟨⟨s,t⟩,he⟩
    change (blendPaths (Path.segment (-1:ℂ) 1) q).hcomp (Path.Homotopy.refl γ) (s,t)=z at he
    rw [Path.Homotopy.hcomp_apply] at he
    split_ifs at he with h
    · change blendPaths (Path.segment (-1:ℂ) 1) q (s,_) = z at he
      have hh := him s ⟨2*(t:ℝ),(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,h⟩⟩
      rw [he,himz] at hh
      exact hη.not_ge hh
    · exact path_outside_avoids γ hγ hnz ⟨_,he⟩
  have hp : z∉range ((Path.segment (-1:ℂ) 1).trans γ) := by
    rintro ⟨t,ht⟩
    exact hzH ⟨(0,t),by simpa [H] using ht⟩
  refine ⟨hp,?_⟩
  have he := winding_path_homotopy H z hzH
  change winding _ z hp=_
  rw [he]
  apply winding_outside_move (q.trans γ) _ hnz
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact (hq _).ge
  · exact hγ _
theorem chord_winding_jump (γ : Path (1:ℂ) (-1)) (hγ : ∀ t, 1≤‖γ t‖)
    (η : ℝ) (hη : 0<η) (hη₁ : η<1) :
    ∃ (hplus : (η:ℂ)*Complex.I∉range ((Path.segment (-1:ℂ) 1).trans γ))
      (hminus : -(η:ℂ)*Complex.I∉range ((Path.segment (-1:ℂ) 1).trans γ)),
    winding ((Path.segment (-1:ℂ) 1).trans γ).toContinuousMap ((η:ℂ)*Complex.I) hplus -
      winding ((Path.segment (-1:ℂ) 1).trans γ).toContinuousMap (-(η:ℂ)*Complex.I) hminus
      =2*Real.pi := by
  obtain ⟨hp,hp'⟩ := winding_chord_replace γ hγ lowerSemi lowerSemi_norm 1 (Or.inl rfl)
    (fun t => by simpa using lowerSemi_im t) η hη hη₁
  obtain ⟨hm,hm'⟩ := winding_chord_replace γ hγ upperSemi upperSemi_norm (-1) (Or.inr rfl)
    (fun t => by simpa using upperSemi_im t) η hη hη₁
  simp only [one_mul,neg_one_mul,Complex.ofReal_neg] at hp hm hp' hm'
  refine ⟨hp,hm,?_⟩
  have hγ₀ := path_outside_avoids γ hγ (z:=0) (by simp)
  have hl₀ := path_outside_avoids lowerSemi (fun t => (lowerSemi_norm t).ge) (z:=0) (by simp)
  have hu₀ := path_outside_avoids upperSemi (fun t => (upperSemi_norm t).ge) (z:=0) (by simp)
  rw [hp',hm',winding_path_trans lowerSemi γ 0 hl₀ hγ₀,
    winding_path_trans upperSemi γ 0 hu₀ hγ₀,winding_lowerSemi,winding_upperSemi]
  ring
end CannonWinding
namespace CannonWinding
open Set Topology unitInterval
lemma winding_on_component (f : C(I,ℂ)) (hf : f 0=f 1) {z w : ℂ}
    (hz : z∉range f) (hw : w∈connectedComponentIn (range f)ᶜ z) :
    winding f z hz=winding f w (connectedComponentIn_subset _ _ hw) := by
  let V : Set ℂ := (range f)ᶜ
  let z' : V := ⟨z,hz⟩
  let w' : V := ⟨w,connectedComponentIn_subset _ _ hw⟩
  have hwc : w'∈connectedComponent z' := by
    have hwi : w∈Subtype.val '' connectedComponent z' :=
      (connectedComponentIn_eq_image (F:=V) (x:=z) hz) ▸ hw
    obtain ⟨v,hv,hve⟩ := hwi
    have he : v=w' := Subtype.ext hve
    exact he ▸ hv
  exact (winding_locally_constant f hf).apply_eq_of_isPreconnected
    (s:=connectedComponent z') isPreconnected_connectedComponent
    (x:=z') (y:=w') (mem_connectedComponent (x:=z')) hwc
theorem chord_separates (γ : Path (1:ℂ) (-1)) (hγ : ∀ t, 1≤‖γ t‖)
    (η : ℝ) (hη : 0<η) (hη₁ : η<1) :
    -(η:ℂ)*Complex.I∉connectedComponentIn
      (range ((Path.segment (-1:ℂ) 1).trans γ))ᶜ ((η:ℂ)*Complex.I) := by
  obtain ⟨hp,hm,he⟩ := chord_winding_jump γ hγ η hη hη₁
  intro hh
  have hc : ((Path.segment (-1:ℂ) 1).trans γ).toContinuousMap 0=
      ((Path.segment (-1:ℂ) 1).trans γ).toContinuousMap 1 := by
    change ((Path.segment (-1:ℂ) 1).trans γ) 0=((Path.segment (-1:ℂ) 1).trans γ) 1
    simp
  have heq := winding_on_component _ hc hp hh
  rw [heq,sub_self] at he
  linarith [Real.pi_pos]
end CannonWinding
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Portion ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval
public def portion (a : Arc ℂ) (u v : I) : Path (a u) (a v) where
  toFun t := a (Icc.convexComb u v t)
  continuous_toFun := a.continuous.comp (Icc.continuous_convexComb u v)
  source' := by simp
  target' := by simp
@[simp] lemma portion_apply (a : Arc ℂ) (u v t : I) :
    a.portion u v t=a (Icc.convexComb u v t) := rfl
lemma portion_range (a : Arc ℂ) {u v : I} (huv : u ≤ v) :
    range (a.portion u v)=a '' Icc u v := by
  rcases huv.eq_or_lt with he|hl
  · subst v
    simp [portion,Icc.convexComb_eq]
  · exact subarc_range_eq a hl
lemma pair_closing_path (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (u v : I) :
    ∃ γ : Path (a v) (a u), range γ=
      a '' Icc v 1 ∪ range b ∪ a '' Icc 0 u := by
  let p : Path (a 1) (a 0) := b.path.symm.cast hab₁ hab₀
  refine ⟨((a.portion v 1).trans p).trans (a.portion 0 u),?_⟩
  rw [Path.trans_range,Path.trans_range,portion_range a (unitInterval.le_one v),
    portion_range a (unitInterval.nonneg u)]
  have hp : range p=range b := Path.symm_range b.path
  rw [hp]
lemma isolated_chord_closer (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    {u v : I} (huv : u < v) {x c : ℂ} (hu : a u=x-c) (hv : a v=x+c)
    (he : a '' Icc u v=segment ℝ (a u) (a v))
    (hsmall : (range a ∪ range b)∩ball x ‖c‖ ⊆ a '' Icc u v) :
    ∃ γ : Path (a v) (a u),
      range (Path.segment (a u) (a v))∪range γ=range a∪range b ∧
      ∀ t, ‖c‖ ≤ dist (γ t) x := by
  obtain ⟨γ,hγ⟩ := pair_closing_path a b hab₀ hab₁ u v
  have hball : ∀ z∈(range a∪range b)∩ball x ‖c‖,
      ∃ s∈Ioo u v, a s=z := by
    intro z hz
    obtain ⟨s,hs,hsz⟩ := hsmall hz
    have hsu : s≠u := by
      intro h
      have hh := hz.2
      rw [←hsz,h,hu,mem_ball,dist_eq_norm] at hh
      have hd : x-c-x=-c := by abel
      rw [hd,norm_neg] at hh
      exact lt_irrefl _ hh
    have hsv : s≠v := by
      intro h
      have hh := hz.2
      rw [←hsz,h,hv,mem_ball,dist_eq_norm,add_sub_cancel_left] at hh
      exact lt_irrefl _ hh
    exact ⟨s,⟨lt_of_le_of_ne hs.1 hsu.symm,lt_of_le_of_ne hs.2 hsv⟩,hsz⟩
  refine ⟨γ,?_,?_⟩
  · rw [Path.range_segment,hγ,←he]
    apply Subset.antisymm
    · exact union_subset (fun _ h => Or.inl (image_subset_range _ _ h))
        (union_subset (union_subset (fun _ h => Or.inl (image_subset_range _ _ h)) subset_union_right)
          (fun _ h => Or.inl (image_subset_range _ _ h)))
    · rintro z (⟨s,rfl⟩|hz)
      · rcases lt_trichotomy s u with hsu | rfl | hus
        · exact Or.inr (Or.inr ⟨s,⟨unitInterval.nonneg s,hsu.le⟩,rfl⟩)
        · exact Or.inl ⟨s,⟨le_rfl,huv.le⟩,rfl⟩
        · by_cases hvs : v < s
          · exact Or.inr (Or.inl (Or.inl ⟨s,⟨hvs.le,unitInterval.le_one s⟩,rfl⟩))
          · exact Or.inl ⟨s,⟨hus.le,le_of_not_gt hvs⟩,rfl⟩
      · exact Or.inr (Or.inl (Or.inr hz))
  · intro t
    apply le_of_not_gt
    intro ht
    have htγ := mem_range_self (f:=γ) t
    rw [hγ] at htγ
    have htK : γ t∈range a∪range b := by
      rcases htγ with ((⟨s,_,he'⟩|hh)|⟨s,_,he'⟩)
      · exact Or.inl ⟨s,he'⟩
      · exact Or.inr hh
      · exact Or.inl ⟨s,he'⟩
    obtain ⟨s,hs,hse⟩ := hball (γ t) ⟨htK,ht⟩
    rcases htγ with ((⟨r,hr,he'⟩|⟨r,he'⟩)|⟨r,hr,he'⟩)
    · have hsr := a.injective (hse.trans he'.symm)
      subst r
      exact hs.2.not_ge hr.1
    · have hh := (hc s r (hse.trans he'.symm)).1
      rcases hh with hh|hh
      · exact (not_lt_of_ge (show (0:I) ≤ u from u.2.1)) (hh ▸ hs.1)
      · exact (not_lt_of_ge (show v ≤ (1:I) from v.2.2)) (hh ▸ hs.2)
    · have hsr := a.injective (hse.trans he'.symm)
      subst r
      exact hs.1.not_ge hr.2
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval
lemma isolated_chord_not_preconnected (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    {u v : I} (huv : u < v) {x c : ℂ} (hc₀ : c≠0) (hu : a u=x-c) (hv : a v=x+c)
    (he : a '' Icc u v=segment ℝ (a u) (a v))
    (hsmall : (range a ∪ range b)∩ball x ‖c‖ ⊆ a '' Icc u v) :
    ¬IsPreconnected (range a ∪ range b)ᶜ := by
  obtain ⟨γ,hγK,hγ⟩ := isolated_chord_closer a b hab₀ hab₁ hc huv hu hv he hsmall
  let L : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-x)).trans
    (Homeomorph.mulRight₀ c⁻¹ (inv_ne_zero hc₀))
  have hL (z : ℂ) : L z=(z-x)/c := by rfl
  have hLu : L (a u)=-1 := by rw [hL,hu]; simp [sub_sub_cancel_left,hc₀]
  have hLv : L (a v)=1 := by rw [hL,hv]; simp [hc₀]
  let Γ : Path (1:ℂ) (-1) := (γ.map L.continuous).cast hLv.symm hLu.symm
  have hΓ (t : I) : 1 ≤ ‖Γ t‖ := by
    change 1 ≤ ‖L (γ t)‖
    rw [hL,norm_div]
    apply (le_div_iff₀ (norm_pos_iff.mpr hc₀)).mpr
    simpa only [one_mul,dist_eq_norm] using hγ t
  let N : ℂ →ᵃ[ℝ] ℂ := {
    toFun := fun z => (z-x)/c
    linear := {
      toFun := fun z => z/c
      map_add' := fun z w => add_div z w c
      map_smul' := fun r z => by simp only [Complex.real_smul, RingHom.id_apply]; ring }
    map_vadd' := fun z w => by change (w+z-x)/c=w/c+(z-x)/c; ring }
  have hseg : L '' segment ℝ (a u) (a v)=segment ℝ (-1:ℂ) 1 := by
    change N '' segment ℝ (a u) (a v)=_
    rw [image_segment ℝ N]
    change segment ℝ (L (a u)) (L (a v))=_
    rw [hLu,hLv]
  have hΓR : range Γ=L '' range γ := by
    change range (L ∘ γ)=_
    exact range_comp L γ
  let f := (Path.segment (-1:ℂ) 1).trans Γ
  have hfR : range f=L '' (range a∪range b) := by
    rw [show f=(Path.segment (-1:ℂ) 1).trans Γ from rfl,Path.trans_range,
      Path.range_segment,←hseg,hΓR,←image_union,←Path.range_segment,hγK]
  intro hconn
  have hconn' : IsPreconnected (range f)ᶜ := by
    rw [hfR,←L.image_compl]
    exact hconn.image L L.continuous.continuousOn
  obtain ⟨hp,hm,_⟩ := CannonWinding.chord_winding_jump Γ hΓ (1/2)
    (by norm_num) (by norm_num)
  exact CannonWinding.chord_separates Γ hΓ (1/2) (by norm_num) (by norm_num)
    (hconn'.subset_connectedComponentIn hp subset_rfl hm)
theorem pair_complement_not_preconnected (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ)) (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2) :
    ¬IsPreconnected (range a ∪ range b)ᶜ := by
  obtain ⟨u,v,x,c,huv,hc₀,hu,hv,he,hs⟩ := pair_isolated_chord a b hab₀ hab₁ hc Q ha
  exact isolated_chord_not_preconnected a b hab₀ hab₁ hc huv hc₀ hu hv he hs
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
theorem tame_pair_jordan (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q∈Q, segment ℝ q.1 q.2) :
    ∃ labels : Bool ≃ ConnectedComponents ((range a ∪ range b)ᶜ : Set ℂ),
      ∀ x∈range a ∪ range b,
        incident _ ConnectedComponents.mk x=range labels := by
  let K : Set ℂ := range a ∪ range b
  have hK : IsClosed K := a.compact_range.isClosed.union b.compact_range.isClosed
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hK.isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (Kᶜ : Set ℂ)) := inferInstance
  obtain ⟨l,hls,hl⟩ := pair_labels_surjective a b hab₀ hab₁ hc Q ha hb
    (π:=ConnectedComponents.mk) ConnectedComponents.continuous_coe ConnectedComponents.surjective_coe
  have hne : l false ≠ l true := by
    intro he
    have hconst (s t : Bool) : l s=l t := by
      cases s <;> cases t
      · rfl
      · exact he
      · exact he.symm
      · rfl
    have hsub (d e : ConnectedComponents (Kᶜ : Set ℂ)) : d=e := by
      obtain ⟨s,rfl⟩ := hls d
      obtain ⟨t,rfl⟩ := hls e
      exact hconst s t
    have hconn : PreconnectedSpace (Kᶜ : Set ℂ) := by
      rw [preconnectedSpace_iff_connectedComponent]
      intro x
      apply eq_univ_of_forall
      intro y
      exact ConnectedComponents.coe_eq_coe'.mp (hsub _ _)
    exact pair_complement_not_preconnected a b hab₀ hab₁ hc Q ha
      (isPreconnected_iff_preconnectedSpace.mpr hconn)
  have hli : Function.Injective l := by
    intro s t h
    cases s <;> cases t
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  exact ⟨Equiv.ofBijective l ⟨hli,hls⟩,hl⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.CrosscutIncidenceLocal ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence CannonPlanarCorner
variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
lemma crosscut_incidence_local (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hUa : a '' Ioo (0:I) 1 ⊆ U)
    {π : (U \ range a : Set ℂ) → D} (hπ : Continuous π)
    {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ W : Set ℂ, IsOpen W ∧ a t∈W ∧ ∃ l : Bool → D,
      ∀ x∈W∩range a, incident (U \ range a) π x=range l := by
  obtain ⟨H,W,hW,htW,h₀,hflat⟩ := tame_graph_flat_chart (fun _ : Unit => a)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) Q (fun _ => ha) () ht₀ ht₁
  have htU : a t∈U := hUa ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  have hf : ∀ z∈W∩U, z∈U\range a ↔ (H.symm z).2≠0 := by
    intro z hz
    have he : z∈range a ↔ (H.symm z).2=0 := by
      have hh := hflat z hz.1
      simp only [iUnion_const] at hh
      rw [H.image_eq_preimage_symm] at hh
      exact hh
    simp only [mem_sdiff,hz.2,true_and,he]
  obtain ⟨W',hW',h₀W',_,l,hl⟩ := flat_chart_incidence hπ H (hW.inter hU)
    (h₀.symm ▸ ⟨htW,htU⟩) hf
  refine ⟨W',hW',h₀ ▸ h₀W',l,?_⟩
  intro x hx
  exact hl x ⟨hx.1,fun h => h.2 hx.2⟩
theorem crosscut_incident_labels (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hUa : a '' Ioo (0:I) 1 ⊆ U)
    {π : (U \ range a : Set ℂ) → D} (hπ : Continuous π) :
    ∃ l : Bool → D, ∀ t : I, 0<t → t<1 →
      incident (U\range a) π (a t)=range l := by
  let A := a '' Ioo (0:I) 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image a a.continuous.continuousOn
  have hloc : ∀ x∈A, ∃ W : Set ℂ, IsOpen W ∧ x∈W ∧
      ∀ y∈A∩W, incident (U\range a) π y=incident (U\range a) π x := by
    rintro x ⟨t,ht,rfl⟩
    obtain ⟨W,hW,htW,l,hl⟩ := crosscut_incidence_local a Q ha hU hUa hπ ht.1 ht.2
    refine ⟨W,hW,htW,?_⟩
    rintro y ⟨⟨s,hs,hsy⟩,hyW⟩
    exact (hl y ⟨hyW,⟨s,hsy⟩⟩).trans (hl (a t) ⟨htW,mem_range_self t⟩).symm
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have hm₀ : 0 < m := by change (0:ℝ)<1/2; norm_num
  have hm₁ : m<1 := by change (1/2:ℝ)<1; norm_num
  obtain ⟨W,hW,hmW,l,hl⟩ := crosscut_incidence_local a Q ha hU hUa hπ hm₀ hm₁
  refine ⟨l,fun t ht₀ ht₁ => ?_⟩
  exact (incident_constant_on_preconnected hA hloc (a t) ⟨t,⟨ht₀,ht₁⟩,rfl⟩
    (a m) ⟨m,⟨hm₀,hm₁⟩,rfl⟩).trans (hl (a m) ⟨hmW,mem_range_self m⟩)
theorem crosscut_labels_surjective (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hUa : a '' Ioo (0:I) 1 ⊆ U) (ha₀ : a 0∉U) (ha₁ : a 1∉U)
    {π : (U \ range a : Set ℂ) → D} (hπ : Continuous π) (hπs : Function.Surjective π) :
    ∃ l : Bool → D, Function.Surjective l ∧ ∀ t : I, 0<t → t<1 →
      incident (U\range a) π (a t)=range l := by
  have hV : IsOpen (U\range a) := hU.sdiff a.compact_range.isClosed
  obtain ⟨l,hl⟩ := crosscut_incident_labels a Q ha hU hUa hπ
  refine ⟨l,?_,hl⟩
  intro d
  have hne : (U\(U\range a)).Nonempty := by
    let m : I := ⟨1/2,by constructor <;> norm_num⟩
    have hm : 0 < m ∧ m<1 := by change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1; constructor <;> norm_num
    exact ⟨a m,hUa ⟨m,hm,rfl⟩,fun h => h.2 (mem_range_self m)⟩
  obtain ⟨z,⟨hzU',hzV⟩,hzd⟩ := region_boundary_hits_in_open hU hV sdiff_subset hconn hne hπ d
    (by obtain ⟨z,hz⟩ := hπs d; exact ⟨z,z.property,hz⟩)
  have hza : z∈range a := by by_contra h; exact hzV ⟨hzU',h⟩
  obtain ⟨t,rfl⟩ := hza
  have ht₀ : 0<t := lt_of_le_of_ne (unitInterval.nonneg t) (fun h => ha₀ (h ▸ hzU'))
  have ht₁ : t<1 := lt_of_le_of_ne (unitInterval.le_one t) (fun h => ha₁ (h ▸ hzU'))
  rw [hl t ht₀ ht₁] at hzd
  exact hzd
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
theorem crosscut_not_preconnected (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hUa : a '' Ioo (0:I) 1 ⊆ U) (hbU : range b⊆Uᶜ) :
    ¬IsPreconnected (U\range a) := by
  let K := range a∪range b
  have hK : IsClosed K := a.compact_range.isClosed.union b.compact_range.isClosed
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hK.isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (Kᶜ : Set ℂ)) := inferInstance
  obtain ⟨l,hl⟩ := tame_pair_jordan a b hab₀ hab₁ hc Q ha hb
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have hm : 0 < m ∧ m<1 := by change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1; constructor <;> norm_num
  have hmU : a m∈U := hUa ⟨m,hm,rfl⟩
  have hVsub : U\range a ⊆ Kᶜ := by
    rintro z ⟨hzU,hza⟩ (hza'|hzb)
    · exact hza hza'
    · exact hbU hzb hzU
  have hmeet (i : Bool) : (U∩region Kᶜ ConnectedComponents.mk (l i)).Nonempty := by
    have hmi : a m∈closure (region Kᶜ ConnectedComponents.mk (l i)) := by
      show l i∈incident _ ConnectedComponents.mk (a m)
      rw [hl (a m) (Or.inl (mem_range_self m))]
      exact mem_range_self i
    exact (mem_closure_iff_nhds.mp hmi) U (hU.mem_nhds hmU)
  obtain ⟨x,hxU,hxK,hxl⟩ := hmeet false
  obtain ⟨y,hyU,hyK,hyl⟩ := hmeet true
  have hxV : x∈U\range a := ⟨hxU,fun h => hxK (Or.inl h)⟩
  have hyV : y∈U\range a := ⟨hyU,fun h => hyK (Or.inl h)⟩
  intro hconn
  obtain ⟨d,hd⟩ := label_on_connected ConnectedComponents.continuous_coe
    ⟨⟨x,hxV⟩,hconn⟩ hVsub
  have he : l false=l true := hxl.symm.trans ((hd hxV).2.trans ((hd hyV).2.symm.trans hyl))
  exact Bool.false_ne_true (l.injective he)
theorem tame_crosscut_components (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hUa : a '' Ioo (0:I) 1 ⊆ U) (hbU : range b⊆Uᶜ) :
    ∃ l : Bool ≃ ConnectedComponents (U\range a : Set ℂ),
      ∀ t : I, 0<t → t<1 → incident (U\range a) ConnectedComponents.mk (a t)=range l := by
  have hV : IsOpen (U\range a) := hU.sdiff a.compact_range.isClosed
  let _ : LocallyConnectedSpace (U\range a : Set ℂ) := hV.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (U\range a : Set ℂ)) := inferInstance
  have ha₀ : a 0∉U := hab₀ ▸ hbU (mem_range_self 0)
  have ha₁ : a 1∉U := hab₁ ▸ hbU (mem_range_self 1)
  obtain ⟨l,hls,hl⟩ := crosscut_labels_surjective a Q ha hU hconn hUa ha₀ ha₁
    ConnectedComponents.continuous_coe ConnectedComponents.surjective_coe
  have hne : l false≠l true := by
    intro he
    have hconst (s t : Bool) : l s=l t := by
      cases s <;> cases t
      · rfl
      · exact he
      · exact he.symm
      · rfl
    have hsub (d e : ConnectedComponents (U\range a : Set ℂ)) : d=e := by
      obtain ⟨s,rfl⟩ := hls d
      obtain ⟨t,rfl⟩ := hls e
      exact hconst s t
    have hcon : PreconnectedSpace (U\range a : Set ℂ) := by
      rw [preconnectedSpace_iff_connectedComponent]
      intro x
      apply eq_univ_of_forall
      intro y
      exact ConnectedComponents.coe_eq_coe'.mp (hsub _ _)
    exact crosscut_not_preconnected a b hab₀ hab₁ hc Q ha hb hU hUa hbU
      (isPreconnected_iff_preconnectedSpace.mpr hcon)
  have hli : Function.Injective l := by
    intro s t h
    cases s <;> cases t
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  exact ⟨Equiv.ofBijective l ⟨hli,hls⟩,hl⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.PositiveHalfAxis ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonPlanarCorner
open Set Topology Metric
public def positiveHalfAxis : Set (ℝ × ℝ) := {p | 0≤p.1 ∧ p.2=0}
lemma slit_box_connected {r : ℝ} (hr : 0<r) :
    IsConnected (CannonFaceIncidence.openBox r\positiveHalfAxis) := by
  let L : Set (ℝ × ℝ) := Ioo (-r) 0 ×ˢ Ioo (-r) r
  have hL : IsConnected L := (isConnected_Ioo (neg_neg_of_pos hr)).prod
    (isConnected_Ioo (by linarith : -r<r))
  have hm (b : Bool) : (L∩CannonFaceIncidence.halfBox r b).Nonempty := by
    cases b
    · refine ⟨(-r/2,-r/2),?_,?_⟩
      · change (-r< -r/2 ∧ -r/2<0) ∧ (-r< -r/2 ∧ -r/2<r)
        constructor <;> constructor <;> linarith
      · change (-r< -r/2 ∧ -r/2<r) ∧ (-r< -r/2 ∧ -r/2<0)
        constructor <;> constructor <;> linarith
    · refine ⟨(-r/2,r/2),?_,?_⟩
      · change (-r< -r/2 ∧ -r/2<0) ∧ (-r<r/2 ∧ r/2<r)
        constructor <;> constructor <;> linarith
      · change (-r< -r/2 ∧ -r/2<r) ∧ (0<r/2 ∧ r/2<r)
        constructor <;> constructor <;> linarith
  have he : CannonFaceIncidence.openBox r\positiveHalfAxis=
      (L∪CannonFaceIncidence.halfBox r false)∪CannonFaceIncidence.halfBox r true := by
    ext p
    simp only [CannonFaceIncidence.openBox,CannonFaceIncidence.halfBox,L,positiveHalfAxis,
      Bool.false_eq_true,↓reduceIte,mem_sdiff,mem_ofPred_eq,mem_prod,mem_Ioo,mem_union]
    constructor
    · rintro ⟨⟨hx,hy⟩,hn⟩
      by_cases hpx : p.1<0
      · exact Or.inl (Or.inl ⟨⟨hx.1,hpx⟩,hy⟩)
      · have hpy : p.2≠0 := fun h => hn ⟨le_of_not_gt hpx,h⟩
        rcases lt_or_gt_of_ne hpy with hp|hp
        · exact Or.inl (Or.inr ⟨hx,hy.1,hp⟩)
        · exact Or.inr ⟨hx,hp,hy.2⟩
    · rintro ((⟨hx,hy⟩|⟨hx,hy⟩)|⟨hx,hy⟩)
      · exact ⟨⟨⟨hx.1,hx.2.trans hr⟩,hy⟩,fun h => hx.2.not_ge h.1⟩
      · exact ⟨⟨hx,hy.1,hy.2.trans hr⟩,fun h => hy.2.ne h.2⟩
      · exact ⟨⟨hx,(neg_neg_of_pos hr).trans hy.1,hy.2⟩,fun h => hy.1.ne' h.2⟩
  rw [he]
  apply IsConnected.union _ (IsConnected.union (hm false) hL (CannonFaceIncidence.halfBox_connected hr false))
    (CannonFaceIncidence.halfBox_connected hr true)
  obtain ⟨p,hpL,hpT⟩ := hm true
  exact ⟨p,Or.inl hpL,hpT⟩
lemma straight_ray_chart (x u : ℂ) (hu : u≠0) :
    ∃ H : (ℝ × ℝ) ≃ₜ ℂ, H (0,0)=x ∧
      H '' positiveHalfAxis={z | ∃ s : ℝ, 0 ≤ s ∧ z=x+s•u} := by
  let H := (Complex.equivRealProdCLM.toHomeomorph.symm.trans (Homeomorph.mulLeft₀ u hu)).trans
    (Homeomorph.addLeft x)
  have ht (t : ℝ) : H (t,0)=x+t•u := by
    change x+u*Complex.equivRealProdCLM.symm (t,0)=x+t•u
    congr 1
    rw [Complex.real_smul]
    have he : Complex.equivRealProdCLM.symm (t,0)=(t:ℂ) := by apply Complex.ext <;> rfl
    rw [he,mul_comm]
  refine ⟨H,by simpa using ht 0,?_⟩
  ext z
  constructor
  · rintro ⟨⟨s,t⟩,⟨hs,ht₀⟩,rfl⟩
    change t=0 at ht₀
    subst t
    exact ⟨s,hs,ht s⟩
  · rintro ⟨s,hs,hz⟩
    exact ⟨(s,0),⟨hs,rfl⟩,(ht s).trans hz.symm⟩
end CannonPlanarCorner
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.TameInitialInterval ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonPlanarCorner
lemma tame_initial_interval (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃q∈Q, segment ℝ q.1 q.2) :
    ∃ q : I, 0<q ∧ a '' Icc 0 q=segment ℝ (a 0) (a q) := by
  classical
  obtain ⟨P,h₀,h₁,hP⟩ := finite_segment_arc_subdivision Q a ha
  let R := P.filter (0<·)
  have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h₁,zero_lt_one⟩⟩
  let q := R.min' hR
  have hq := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hcon : Consecutive P 0 q := by
    refine ⟨h₀,hq.1,hq.2,?_⟩
    intro z hz hz₀ hzq
    exact hzq.not_ge (Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz,hz₀⟩))
  have hh := hP ⟨(0,q),(mem_segments P 0 q).mpr hcon⟩
  rw [subdivArc_range_eq] at hh
  exact ⟨q,hq.2,hh⟩
theorem tame_tip_chart (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃q∈Q, segment ℝ q.1 q.2) :
    ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ a 0∈W ∧ H (0,0)=a 0 ∧
      ∀ z∈W, (z∈range a ↔ z∈H '' positiveHalfAxis) := by
  obtain ⟨q,hq,hseg⟩ := tame_initial_interval a Q ha
  let u := a q-a 0
  have hu : u≠0 := sub_ne_zero.mpr (a.injective.ne hq.ne')
  obtain ⟨H,hH₀,hH⟩ := straight_ray_chart (a 0) u hu
  let T := a '' Ici q
  have hT : IsClosed T := (isClosed_Ici.isCompact.image a.continuous).isClosed
  have hxT : a 0∉T := by
    rintro ⟨s,hs,he⟩
    have he' := a.injective he
    subst s
    exact hq.not_ge hs
  refine ⟨H,Tᶜ∩ball (a 0) ‖u‖,hT.isOpen_compl.inter isOpen_ball,
    ⟨hxT,mem_ball_self (norm_pos_iff.mpr hu)⟩,hH₀,?_⟩
  intro z hz
  rw [hH]
  change (z∈range a ↔ ∃ s : ℝ, 0 ≤ s ∧ z=a 0+s•u)
  rw [local_ray_segment le_rfl hz.2]
  have he : a 0+u=a q := by dsimp [u]; abel
  rw [he,←hseg]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s,⟨unitInterval.nonneg s,le_of_not_ge (fun hs => hz.1 ⟨s,hs,rfl⟩)⟩,rfl⟩
  · intro hz
    exact image_subset_range _ _ hz
theorem tame_tip_connected_neighborhood (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃q∈Q, segment ℝ q.1 q.2) {U : Set ℂ} (hU : IsOpen U) (hxU : a 0∈U) :
    ∃ W : Set ℂ, IsOpen W ∧ a 0∈W ∧ W⊆U ∧ IsConnected (W\range a) := by
  obtain ⟨H,W,hW,hxW,h₀,hflat⟩ := tame_tip_chart a Q ha
  have h₀WU : H (0,0)∈W∩U := h₀.symm ▸ ⟨hxW,hxU⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (((hW.inter hU).preimage H.continuous).mem_nhds h₀WU)
  let C := CannonFaceIncidence.openBox r
  let W' := H '' C
  have hsub : C⊆H ⁻¹' (W∩U) := by rw [show C=CannonFaceIncidence.openBox r from rfl,CannonFaceIncidence.openBox_eq_ball]; exact hball
  have hW'U : W'⊆W∩U := by rintro _ ⟨p,hp,rfl⟩; exact hsub hp
  refine ⟨W',H.isOpenMap C (by rw [show C=CannonFaceIncidence.openBox r from rfl,CannonFaceIncidence.openBox_eq_ball]; exact isOpen_ball),
    ⟨(0,0),by rw [show C=CannonFaceIncidence.openBox r from rfl,CannonFaceIncidence.openBox_eq_ball]; exact mem_ball_self hr,h₀⟩,
    fun z hz => (hW'U hz).2,?_⟩
  have he : W'\range a=H '' (C\positiveHalfAxis) := by
    ext z
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hpA⟩
      refine ⟨p,⟨hp,?_⟩,rfl⟩
      intro hpR
      exact hpA ((hflat (H p) (hsub hp).1).mpr ⟨p,hpR,rfl⟩)
    · rintro ⟨p,⟨hp,hpR⟩,rfl⟩
      refine ⟨⟨p,hp,rfl⟩,?_⟩
      intro hpA
      obtain ⟨q,hq,heq⟩ := (hflat (H p) (hsub hp).1).mp hpA
      exact hpR (H.injective heq ▸ hq)
  rw [he]
  exact (slit_box_connected hr).image H H.continuous.continuousOn
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
-- === MOD: OAI.Geometry.Cannon.PlaneTopology.RadialStable ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
theorem slit_discrete_labels_constant (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (ha₀ : a 0∈U) (hUa : a '' Ioo (0:I) 1⊆U) (ha₁ : a 1∉U)
    {π : (U\range a : Set ℂ) → D} (hπ : Continuous π) :
    ∃ d : D, ∀ z, π z=d := by
  obtain ⟨W,hW,h₀W,hWU,hWconn⟩ := tame_tip_connected_neighborhood a Q ha hU ha₀
  have hSV : W\range a⊆U\range a := sdiff_subset_sdiff_left hWU
  obtain ⟨d,hd⟩ := label_on_connected hπ hWconn hSV
  have hb (x : ℂ) (hx : x∈W) : incident (U\range a) π x⊆{d} := by
    apply incident_subset_of_patch hW _ hx
    intro y hy
    exact hd ⟨hy.1,hy.2.2⟩
  obtain ⟨l,hl⟩ := crosscut_incident_labels a Q ha hU hUa hπ
  have h₀cl : (0:I)∈closure (Ioo (0:I) 1) := by
    rw [closure_Ioo (by exact zero_ne_one)]
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨t,htW,ht⟩ := (mem_closure_iff_nhds.mp h₀cl) (a ⁻¹' W)
    ((hW.preimage a.continuous).mem_nhds h₀W)
  have hld (i : Bool) : l i=d := by
    apply hb (a t) htW
    rw [hl t ht.1 ht.2]
    exact mem_range_self i
  refine ⟨d,fun z => ?_⟩
  have hV : IsOpen (U\range a) := hU.sdiff a.compact_range.isClosed
  have hne : (U\(U\range a)).Nonempty := ⟨a 0,ha₀,fun h => h.2 (mem_range_self 0)⟩
  obtain ⟨x,⟨hxU,hxV⟩,hxe⟩ := region_boundary_hits_in_open hU hV sdiff_subset hconn hne hπ (π z)
    ⟨z,z.property,rfl⟩
  have hxa : x∈range a := by by_contra h; exact hxV ⟨hxU,h⟩
  obtain ⟨s,rfl⟩ := hxa
  by_cases hs₀ : s=0
  · subst s
    exact hb (a 0) h₀W hxe
  · have hs₁ : s≠1 := by intro he; subst s; exact ha₁ hxU
    rw [hl s (lt_of_le_of_ne (unitInterval.nonneg s) (fun h => hs₀ h.symm))
      (lt_of_le_of_ne (unitInterval.le_one s) hs₁)] at hxe
    obtain ⟨i,hi⟩ := hxe
    exact hi.symm.trans (hld i)
theorem tame_slit_connected (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃q∈Q, segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (ha₀ : a 0∈U) (hUa : a '' Ioo (0:I) 1⊆U) (ha₁ : a 1∉U) :
    IsConnected (U\range a) := by
  have hV : IsOpen (U\range a) := hU.sdiff a.compact_range.isClosed
  let _ : LocallyConnectedSpace (U\range a : Set ℂ) := hV.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (U\range a : Set ℂ)) := inferInstance
  obtain ⟨d,hd⟩ := slit_discrete_labels_constant a Q ha hU hconn ha₀ hUa ha₁
    ConnectedComponents.continuous_coe
  have hp : PreconnectedSpace (U\range a : Set ℂ) := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro x
    apply eq_univ_of_forall
    intro y
    exact ConnectedComponents.coe_eq_coe'.mp ((hd y).trans (hd x).symm)
  have hn : (U\range a).Nonempty := by
    obtain ⟨W,_,_,hWU,hWconn⟩ := tame_tip_connected_neighborhood a Q ha hU ha₀
    obtain ⟨x,hxW,hxa⟩ := hWconn.nonempty
    exact ⟨x,hWU hxW,hxa⟩
  exact ⟨hn,isPreconnected_iff_preconnectedSpace.mpr hp⟩
end CannonEmbeddedArc.Arc
namespace CannonPolygonal
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem polyJoined_of_preconnected_finite_segments (Q : Finset (E×E))
    (hK : IsPreconnected (⋃ q∈Q,segment ℝ q.1 q.2))
    {x y : E} (hx : x∈⋃ q∈Q,segment ℝ q.1 q.2)
    (hy : y∈⋃ q∈Q,segment ℝ q.1 q.2) :
    PolyJoined (⋃ q∈Q,segment ℝ q.1 q.2) x y := by
  classical
  let K := ⋃ q∈Q,segment ℝ q.1 q.2
  let V := ⋃ q∈Q.filter (fun q => PolyJoined K x q.1),segment ℝ q.1 q.2
  let W := ⋃ q∈Q.filter (fun q => ¬PolyJoined K x q.1),segment ℝ q.1 q.2
  have hseg (q : E×E) (hq : q∈Q) : segment ℝ q.1 q.2⊆K :=
    subset_iUnion₂_of_subset q hq Subset.rfl
  have hreach (q : E×E) (hq : q∈Q) {z : E} (hz : z∈segment ℝ q.1 q.2) :
      PolyJoined K x z ↔ PolyJoined K x q.1 := by
    constructor
    · intro h
      exact h.tail (((convex_segment q.1 q.2 : Convex ℝ _).segment_subset hz (left_mem_segment ..)).trans (hseg q hq))
    · intro h
      exact h.tail (((convex_segment q.1 q.2 : Convex ℝ _).segment_subset (left_mem_segment ..) hz).trans (hseg q hq))
  have hV (z : E) : z∈V ↔ z∈K ∧ PolyJoined K x z := by
    constructor
    · intro hz
      obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
      obtain ⟨hq,hqr⟩ := Finset.mem_filter.mp hq
      exact ⟨hseg q hq hzq,(hreach q hq hzq).mpr hqr⟩
    · rintro ⟨hz,hr⟩
      obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,(hreach q hq hzq).mp hr⟩,hzq⟩
  have hW (z : E) : z∈W ↔ z∈K ∧ ¬PolyJoined K x z := by
    constructor
    · intro hz
      obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
      obtain ⟨hq,hqr⟩ := Finset.mem_filter.mp hq
      exact ⟨hseg q hq hzq,fun h => hqr ((hreach q hq hzq).mp h)⟩
    · rintro ⟨hz,hr⟩
      obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,fun h => hr ((hreach q hq hzq).mpr h)⟩,hzq⟩
  have hcV : IsClosed V := isClosed_biUnion_finset fun q _ => by
    have hh := (isCompact_range (Path.segment q.1 q.2).continuous).isClosed
    simpa only [Path.range_segment] using hh
  have hcW : IsClosed W := isClosed_biUnion_finset fun q _ => by
    have hh := (isCompact_range (Path.segment q.1 q.2).continuous).isClosed
    simpa only [Path.range_segment] using hh
  by_contra hn
  have hcover : K⊆V∪W := by
    intro z hz
    by_cases hr : PolyJoined K x z
    · exact Or.inl ((hV z).mpr ⟨hz,hr⟩)
    · exact Or.inr ((hW z).mpr ⟨hz,hr⟩)
  obtain ⟨z,hzK,hzV,hzW⟩ := isPreconnected_closed_iff.mp hK V W hcV hcW hcover
    ⟨x,hx,(hV x).mpr ⟨hx,.refl⟩⟩ ⟨y,hy,(hW y).mpr ⟨hy,hn⟩⟩
  exact ((hW z).mp hzW).2 ((hV z).mp hzV).2
theorem preconnected_finite_segments_arc (Q : Finset (E×E))
    (hK : IsPreconnected (⋃ q∈Q,segment ℝ q.1 q.2))
    {x y : E} (hx : x∈⋃ q∈Q,segment ℝ q.1 q.2)
    (hy : y∈⋃ q∈Q,segment ℝ q.1 q.2) (hne : x≠y) :
    ∃ a : CannonEmbeddedArc.Arc E, a 0=x ∧ a 1=y ∧
      range a⊆⋃ q∈Q,segment ℝ q.1 q.2 ∧ FiniteSupport (range a) :=
  polyJoined_arc (polyJoined_of_preconnected_finite_segments Q hK hx hy) hne
end CannonPolygonal
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence
theorem connected_graph_crosscut (P Q : Finset (ℂ × ℂ))
    (hK : IsPreconnected (⋃ p∈P,segment ℝ p.1 p.2))
    (a : Arc ℂ) (ha : range a⊆⋃ q∈Q,segment ℝ q.1 q.2)
    (ha₀ : a 0∈⋃ p∈P,segment ℝ p.1 p.2)
    (ha₁ : a 1∈⋃ p∈P,segment ℝ p.1 p.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hUK : U⊆(⋃ p∈P,segment ℝ p.1 p.2)ᶜ)
    (hUa : a '' Ioo (0:I) 1⊆U) :
    ∃ l : Bool ≃ ConnectedComponents (U\range a : Set ℂ),
      ∀ t : I, 0<t → t<1 → incident (U\range a) ConnectedComponents.mk (a t)=range l := by
  classical
  obtain ⟨b,hb₀,hb₁,hbK,hbS⟩ := CannonPolygonal.preconnected_finite_segments_arc P hK ha₀ ha₁ a.endpoints_ne
  obtain ⟨R,hbR⟩ := hbS
  have hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
    intro s t he
    have hs : s=0 ∨ s=1 := by
      by_contra hn
      have hs₀ : s≠0 := fun h => hn (Or.inl h)
      have hs₁ : s≠1 := fun h => hn (Or.inr h)
      exact hUK (hUa ⟨s,⟨lt_of_le_of_ne (show (0:I) ≤ s from s.property.1) (Ne.symm hs₀),
        lt_of_le_of_ne (le_one s) hs₁⟩,rfl⟩) (he ▸ hbK (mem_range_self t))
    refine ⟨hs,?_⟩
    rcases hs with rfl|rfl
    · exact Or.inl (b.injective (he.symm.trans hb₀.symm))
    · exact Or.inr (b.injective (he.symm.trans hb₁.symm))
  have ha' : range a⊆⋃ q∈Q∪R,segment ℝ q.1 q.2 := by
    intro z hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp (ha hz)
    exact mem_iUnion₂.mpr ⟨q,Finset.mem_union_left R hq,hzq⟩
  have hb' : range b⊆⋃ q∈Q∪R,segment ℝ q.1 q.2 := by
    intro z hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp (hbR hz)
    exact mem_iUnion₂.mpr ⟨q,Finset.mem_union_right Q hq,hzq⟩
  exact tame_crosscut_components a b hb₀.symm hb₁.symm hc (Q∪R) ha' hb' hU hconn hUa
    (fun z hz hzU => hUK hzU (hbK hz))
end CannonEmbeddedArc.Arc
namespace CannonSegmentCones
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def RadialStable (K : Set E) (x : E) (ε : ℝ) : Prop :=
  ∀ y, dist y x < ε → ∀ t : ℝ, 0 < t → t ≤ 1 →
    (x + t • (y-x) ∈ K ↔ y ∈ K)
lemma radial_dist (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (x+t • (y-x)) x=t*dist y x := by
  simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
lemma radial_mem_ball {x y : E} {ε t : ℝ} (hy : dist y x < ε)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) : dist (x+t • (y-x)) x < ε := by
  rw [radial_dist x y ht]
  exact (mul_le_of_le_one_left dist_nonneg ht₁).trans_lt hy
lemma segment_split {a b x : E} (hx : x ∈ segment ℝ a b) :
    segment ℝ a b=segment ℝ x a ∪ segment ℝ x b := by
  apply Subset.antisymm
  · intro z hz
    by_cases hza : z=a
    · exact Or.inl (hza ▸ right_mem_segment ℝ x a)
    by_cases hzb : z=b
    · exact Or.inr (hzb ▸ right_mem_segment ℝ x b)
    have hzo := mem_openSegment_of_ne_left_right (Ne.symm hza) (Ne.symm hzb) hz
    have hxr : x ∈ range (AffineMap.lineMap a b : ℝ → E) := by
      rw [segment_eq_image_lineMap] at hx
      exact image_subset_range _ _ hx
    rcases openSegment_subset_union a b hxr hzo with he|ha|hb
    · exact Or.inl (he ▸ left_mem_segment ℝ x a)
    · exact Or.inl (segment_symm ℝ a x ▸ openSegment_subset_segment ℝ _ _ ha)
    · exact Or.inr (openSegment_subset_segment ℝ _ _ hb)
  · exact union_subset
      ((convex_segment (𝕜:=ℝ) a b).segment_subset hx (left_mem_segment ℝ a b))
      ((convex_segment (𝕜:=ℝ) a b).segment_subset hx (right_mem_segment ℝ a b))
lemma anchored_radial_stable (x a : E) :
    ∃ ε>0, RadialStable (segment ℝ x a) x ε := by
  by_cases ha : a=x
  · subst a
    refine ⟨1,zero_lt_one,?_⟩
    intro y hy t ht ht₁
    simp only [segment_same,mem_singleton_iff,add_eq_left]
    rw [smul_eq_zero]
    simp [ht.ne',sub_eq_zero]
  · refine ⟨‖a-x‖,norm_pos_iff.mpr (sub_ne_zero.mpr ha),?_⟩
    intro y hy t ht ht₁
    constructor
    · intro hz
      rw [segment_eq_image'] at hz ⊢
      obtain ⟨s,hs,he⟩ := hz
      have he' : s • (a-x)=t • (y-x) := by
        simpa only [add_right_inj] using he
      have hv : y-x=(s/t) • (a-x) := by
        calc
          y-x=t⁻¹ • (t • (y-x)) := by simp [smul_smul,ht.ne']
          _=t⁻¹ • (s • (a-x)) := by rw [he']
          _=(s/t) • (a-x) := by rw [smul_smul,div_eq_inv_mul]
      have hst₀ : 0 ≤ s/t := div_nonneg hs.1 ht.le
      have hst₁ : s/t ≤ 1 := by
        have hn := congrArg norm hv
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hst₀] at hn
        rw [dist_eq_norm] at hy
        have han : 0 < ‖a-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
        nlinarith
      refine ⟨s/t,⟨hst₀,hst₁⟩,?_⟩
      change x+(s/t) • (a-x)=y
      rw [←hv,add_sub_cancel]
    · intro hyseg
      have hz := (convex_segment (𝕜:=ℝ) x a) (left_mem_segment ℝ x a) hyseg
        (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
      convert hz using 1; module
lemma RadialStable.mono_radius {K : Set E} {x : E} {ε δ : ℝ}
    (h : RadialStable K x ε) (hδε : δ ≤ ε) : RadialStable K x δ :=
  fun y hy t ht ht₁ => h y (hy.trans_le hδε) t ht ht₁
lemma RadialStable.union {K L : Set E} {x : E} {ε δ : ℝ}
    (hK : RadialStable K x ε) (hL : RadialStable L x δ) :
    RadialStable (K∪L) x (min ε δ) := by
  intro y hy t ht ht₁
  simp only [mem_union]
  rw [hK y (hy.trans_le (min_le_left _ _)) t ht ht₁,
    hL y (hy.trans_le (min_le_right _ _)) t ht ht₁]
lemma segment_closed (a b : E) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed
lemma segment_radial_stable (a b x : E) :
    ∃ ε>0, RadialStable (segment ℝ a b) x ε := by
  by_cases hx : x∈segment ℝ a b
  · obtain ⟨ε,hε,hεK⟩ := anchored_radial_stable x a
    obtain ⟨δ,hδ,hδK⟩ := anchored_radial_stable x b
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    rw [segment_split hx]
    exact hεK.union hδK
  · obtain ⟨ε,hε,hεK⟩ := Metric.isOpen_iff.mp (segment_closed a b).isOpen_compl x hx
    refine ⟨ε,hε,?_⟩
    intro y hy t ht ht₁
    have hyK := hεK hy
    have hzK := hεK (radial_mem_ball hy ht.le ht₁)
    exact iff_of_false hzK hyK
theorem finite_segments_radial_stable (Q : Finset (E×E)) (x : E) :
    ∃ ε>0, RadialStable (⋃ q∈Q,segment ℝ q.1 q.2) x ε := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp [RadialStable]⟩
  | @insert q Q hq ih =>
    obtain ⟨ε,hε,hεK⟩ := segment_radial_stable q.1 q.2 x
    obtain ⟨δ,hδ,hδK⟩ := ih
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using hεK.union hδK
theorem component_radial_access (Q : Finset (E×E)) {x a : E}
    (hxK : x ∈ ⋃ q∈Q,segment ℝ q.1 q.2)
    (hx : x∈closure (connectedComponentIn (⋃ q∈Q,segment ℝ q.1 q.2)ᶜ a)) :
    ∃ y : E, y≠x ∧ ∀ t : ℝ, 0<t → t≤1 →
      x+t • (y-x)∈connectedComponentIn (⋃ q∈Q,segment ℝ q.1 q.2)ᶜ a := by
  let K : Set E := ⋃ q∈Q,segment ℝ q.1 q.2
  obtain ⟨ε,hε,hstable⟩ := finite_segments_radial_stable Q x
  obtain ⟨y,hyball,hy⟩ := (mem_closure_iff_nhds.mp hx)
    (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
  have hyK : y∉K := connectedComponentIn_subset _ _ hy
  have hyx : y≠x := fun h => hyK (h ▸ hxK)
  let S : Set E := (fun t : ℝ => x+t • (y-x)) '' Ioc 0 1
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ (by fun_prop)
  have hyS : y∈S := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp⟩
  have hSK : S⊆Kᶜ := by
    rintro z ⟨t,ht,rfl⟩ hz
    exact hyK ((hstable y hyball t ht.1 ht.2).mp hz)
  have hsub := hS.subset_connectedComponentIn hyS hSK
  rw [←connectedComponentIn_eq hy] at hsub
  refine ⟨y,hyx,fun t ht ht₁ => hsub ⟨t,⟨ht,ht₁⟩,rfl⟩⟩
end CannonSegmentCones
namespace CannonEmbeddedArc.Arc
open Set unitInterval CannonPolygonal CannonSegmentCones
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Finite ι]
theorem finite_graph_exact_segments (F : ι → Arc E)
    (Q : Finset (E×E)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2) :
    ∃ P : Finset (E×E), (⋃ i,range (F i))=⋃ p∈P,segment ℝ p.1 p.2 := by
  classical
  let _ := Fintype.ofFinite ι
  choose P hP₀ hP₁ hPs using fun i => finite_segment_arc_subdivision Q (F i) (hQ i)
  let R : Finset (E×E) := Finset.univ.biUnion fun i =>
    (segments (P i)).image (fun z => (F i z.1,F i z.2))
  refine ⟨R,?_⟩
  have he (i : ι) : range (F i)=⋃ z : segments (P i),
      segment ℝ (F i z.val.1) (F i z.val.2) := by
    rw [subdivision_cover (F i) (P i) (hP₀ i) (hP₁ i)]
    exact iUnion_congr fun z => hPs i z
  simp only [he]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hxi
    apply mem_iUnion₂.mpr
    refine ⟨(F i z.val.1,F i z.val.2),?_,hz⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
      Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩⟩
  · intro hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨z,hz⟩,hxp⟩⟩
lemma halfopen_radial_segment {U : Set E} {x y : E}
    (h : ∀ t : ℝ, 0<t → t≤1 → x+t • (y-x)∈U) :
    segment ℝ x y⊆insert x U := by
  rw [segment_eq_image']
  rintro z ⟨t,ht,rfl⟩
  rcases eq_or_lt_of_le ht.1 with he|he
  · simp [←he]
  · exact Or.inr (h t he ht.2)
theorem arc_to_accessible_point {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y z : E} (hx : x∉U) (hz : z∈U)
    (haccess : ∀ t : ℝ, 0<t → t≤1 → x+t • (y-x)∈U) :
    ∃ a : Arc E, a 0=x ∧ a 1=z ∧ (∀ t : I, t≠0 → a t∈U) ∧
      FiniteSupport (range a) := by
  have hy : y∈U := by simpa using haccess 1 zero_lt_one le_rfl
  have hj : PolyJoined (insert x U) x z := by
    have hxy : PolyJoined (insert x U) x y :=
      Relation.ReflTransGen.single (halfopen_radial_segment haccess)
    apply hxy.trans
    exact Relation.ReflTransGen.mono
      (r:=fun a b => segment ℝ a b⊆U) (p:=fun a b => segment ℝ a b⊆insert x U)
      (fun _ _ h => h.trans (subset_insert x U)) y z
      (polyJoined_of_open_preconnected hU hc hy hz)
  obtain ⟨a,ha₀,ha₁,haS,haF⟩ := polyJoined_arc hj (fun he => hx (he ▸ hz))
  refine ⟨a,ha₀,ha₁,?_,haF⟩
  intro t ht
  rcases haS (mem_range_self t) with h|h
  · exact (ht (a.injective (h.trans ha₀.symm))).elim
  · exact h
theorem tame_component_accessible (F : ι → Arc E)
    (Q : Finset (E×E)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {x z : E} (hx : x∈⋃ i,range (F i)) (hz : z∉⋃ i,range (F i))
    (hcl : x∈closure (connectedComponentIn (⋃ i,range (F i))ᶜ z)) :
    ∃ a : Arc E, a 0=x ∧ a 1=z ∧
      (∀ t : I, t≠0 → a t∈connectedComponentIn (⋃ i,range (F i))ᶜ z) ∧
      FiniteSupport (range a) := by
  obtain ⟨P,hP⟩ := finite_graph_exact_segments F Q hQ
  rw [hP] at hx hz hcl ⊢
  obtain ⟨y,hy,haccess⟩ := component_radial_access P hx hcl
  have hK : IsClosed (⋃ p∈P,segment ℝ p.1 p.2) :=
    isClosed_biUnion_finset (fun p hp => segment_closed p.1 p.2)
  have hxU : x∉connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ z := by
    intro hh
    exact (connectedComponentIn_subset _ _ hh) hx
  exact arc_to_accessible_point hK.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn hxU (mem_connectedComponentIn hz) haccess
end CannonEmbeddedArc.Arc
namespace CannonSegmentCones
open Set Metric Topology
lemma complex_segment_supporting_line (a b : ℂ) :
    ∃ f : ℂ →L[ℝ] ℝ, f≠0 ∧ segment ℝ a b⊆{x | f x=f a} := by
  let x₀ := Complex.reCLM
  let x₁ := Complex.imCLM
  by_cases hd : b.re=a.re
  · refine ⟨x₀,?_,?_⟩
    · intro h
      have hh := congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) h
      norm_num [x₀] at hh
    · exact ((convex_singleton (x₀ a)).linear_preimage x₀.toLinearMap).segment_subset rfl hd
  · let f := x₁-((b.im-a.im)/(b.re-a.re)) • x₀
    refine ⟨f,?_,?_⟩
    · intro h
      have hh := congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) h
      norm_num [f,x₀,x₁] at hh
    · have hab : f b=f a := by
        change b.im-((b.im-a.im)/(b.re-a.re))*b.re=a.im-((b.im-a.im)/(b.re-a.re))*a.re
        have hn := sub_ne_zero.mpr hd
        field_simp [hn]
        ring
      exact ((convex_singleton (f a)).linear_preimage f.toLinearMap).segment_subset rfl hab
lemma complex_finite_segments_compl_dense (Q : Finset (ℂ × ℂ)) :
    Dense ((⋃ q∈Q,segment ℝ q.1 q.2)ᶜ : Set ℂ) := by
  classical
  choose f hf hfs using fun q : Q => complex_segment_supporting_line q.val.1 q.val.2
  have hsurj (q : Q) : Function.Surjective (f q) := by
    obtain ⟨v,hv⟩ : ∃ v, f q v≠0 := by
      by_contra hn
      push Not at hn
      apply hf q
      ext v
      exact hn v
    intro y
    refine ⟨(y/f q v) • v,?_⟩
    simp only [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ y hv
  have hopen (q : Q) : IsOpen {x | f q x≠f q q.val.1} :=
    isOpen_compl_singleton.preimage (f q).continuous
  have hdense (q : Q) : Dense {x | f q x≠f q q.val.1} :=
    (dense_compl_singleton _).preimage ((f q).isOpenMap (hsurj q))
  have hd := dense_iInter_of_isOpen hopen hdense
  apply hd.mono
  intro z hz hzQ
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzQ
  exact (mem_iInter.mp hz ⟨q,hq⟩) (hfs ⟨q,hq⟩ hzq)
theorem refined_component_at_boundary (P Q : Finset (ℂ × ℂ))
    (hPQ : (⋃ p∈P,segment ℝ p.1 p.2)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {a x : ℂ} (ha : a∉⋃ p∈P,segment ℝ p.1 p.2)
    (hx : x∈closure (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)) :
    ∃ z∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a,
      z∉⋃ q∈Q,segment ℝ q.1 q.2 ∧
      x∈closure (connectedComponentIn (⋃ q∈Q,segment ℝ q.1 q.2)ᶜ z) ∧
      connectedComponentIn (⋃ q∈Q,segment ℝ q.1 q.2)ᶜ z⊆
        connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a := by
  let K := ⋃ p∈P,segment ℝ p.1 p.2
  let L := ⋃ q∈Q,segment ℝ q.1 q.2
  let U := connectedComponentIn Kᶜ a
  have hK : IsClosed K := isClosed_biUnion_finset (fun p _ => segment_closed p.1 p.2)
  have hU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  obtain ⟨ε,hε,hstable⟩ := finite_segments_radial_stable Q x
  have hne : (ball x ε∩U).Nonempty := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x hε)
  obtain ⟨z,⟨hzball,hzU⟩,hzL⟩ := (complex_finite_segments_compl_dense Q).inter_open_nonempty
    _ (isOpen_ball.inter hU) hne
  let S : Set ℂ := (fun t : ℝ => x+t • (z-x)) '' Ioc 0 1
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ (by fun_prop)
  have hzS : z∈S := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp⟩
  have hSL : S⊆Lᶜ := by
    rintro w ⟨t,ht,rfl⟩ hw
    exact hzL ((hstable z hzball t ht.1 ht.2).mp hw)
  have hSR : S⊆connectedComponentIn Lᶜ z := hS.subset_connectedComponentIn hzS hSL
  have hxS : x∈closure S := by
    have h₀ : (0:ℝ)∈closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩
    have hh := image_closure_subset_closure_image (s:=Ioc (0:ℝ) 1) (show Continuous (fun t : ℝ => x+t • (z-x)) by fun_prop)
    exact hh ⟨0,h₀,by simp⟩
  have hsub : connectedComponentIn Lᶜ z⊆U := by
    have hLK : Lᶜ⊆Kᶜ := compl_subset_compl.mpr hPQ
    have hconn : IsPreconnected (U ∪ connectedComponentIn Lᶜ z) :=
      IsPreconnected.union z hzU (mem_connectedComponentIn hzL)
        isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
    exact subset_union_right.trans (hconn.subset_connectedComponentIn
      (Or.inl (mem_connectedComponentIn ha))
      (union_subset (connectedComponentIn_subset _ _)
        ((connectedComponentIn_subset _ _).trans hLK)))
  exact ⟨z,hzU,hzL,closure_mono hSR hxS,hsub⟩
end CannonSegmentCones
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonPolygonal CannonSegmentCones
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem arc_between_accessible_points {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y a b : E} (hxy : x≠y)
    (hax : ∀ t : ℝ, 0<t → t≤1 → x+t • (a-x)∈U)
    (hby : ∀ t : ℝ, 0<t → t≤1 → y+t • (b-y)∈U) :
    ∃ c : Arc E, c 0=x ∧ c 1=y ∧ (∀ t : I, t≠0 → t≠1 → c t∈U) ∧
      FiniteSupport (range c) := by
  let V := insert x (insert y U)
  have ha : a∈U := by simpa using hax 1 zero_lt_one le_rfl
  have hb : b∈U := by simpa using hby 1 zero_lt_one le_rfl
  have hUV : U⊆V := (subset_insert y U).trans (subset_insert x _)
  have hxa : PolyJoined V x a := Relation.ReflTransGen.single
    ((halfopen_radial_segment hax).trans (insert_subset (mem_insert _ _) hUV))
  have hab : PolyJoined V a b := Relation.ReflTransGen.mono
    (r:=fun a b => segment ℝ a b⊆U) (p:=fun a b => segment ℝ a b⊆V)
    (fun _ _ h => h.trans hUV) a b (polyJoined_of_open_preconnected hU hc ha hb)
  have hby' : PolyJoined V b y := Relation.ReflTransGen.single (by
    rw [segment_symm]
    exact (halfopen_radial_segment hby).trans (insert_subset (by simp [V]) hUV))
  obtain ⟨c,hc₀,hc₁,hcV,hcS⟩ := polyJoined_arc (hxa.trans (hab.trans hby')) hxy
  refine ⟨c,hc₀,hc₁,?_,hcS⟩
  intro t ht₀ ht₁
  rcases hcV (mem_range_self t) with h|h|h
  · exact (ht₀ (c.injective (h.trans hc₀.symm))).elim
  · exact (ht₁ (c.injective (h.trans hc₁.symm))).elim
  · exact h
theorem finite_segment_component_crosscut (P : Finset (E×E))
    {x y z : E} (hx : x∈⋃ p∈P,segment ℝ p.1 p.2)
    (hy : y∈⋃ p∈P,segment ℝ p.1 p.2) (hxy : x≠y)
    (hxcl : x∈closure (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ z))
    (hycl : y∈closure (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ z)) :
    ∃ c : Arc E, c 0=x ∧ c 1=y ∧
      (∀ t : I, t≠0 → t≠1 → c t∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ z) ∧
      FiniteSupport (range c) := by
  obtain ⟨a,_,ha⟩ := component_radial_access P hx hxcl
  obtain ⟨b,_,hb⟩ := component_radial_access P hy hycl
  have hK : IsClosed (⋃ p∈P,segment ℝ p.1 p.2) :=
    isClosed_biUnion_finset (fun p _ => segment_closed p.1 p.2)
  exact arc_between_accessible_points hK.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn hxy ha hb
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.TameEdgeIncidenceOpen ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPlanarCorner CannonFaceIncidence
variable {ι D : Type*} [Finite ι] [TopologicalSpace D] [DiscreteTopology D]
lemma tame_edge_incidence_in_open (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U)
    {π : (U\(⋃ j,range (F j)) : Set ℂ) → D} (hπ : Continuous π)
    (i : ι) (hiU : F i '' Ioo (0:I) 1⊆U) {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ W : Set ℂ, IsOpen W ∧ F i t∈W ∧ ∃ l : Bool → D,
      ∀ x∈W∩(⋃ j,range (F j)), incident (U\(⋃ j,range (F j))) π x=range l := by
  obtain ⟨H,W,hW,htW,h₀,hflat⟩ := tame_graph_flat_chart F hF Q hQ i ht₀ ht₁
  have htU : F i t∈U := hiU ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  have hf : ∀ z∈W∩U, z∈U\(⋃ j,range (F j)) ↔ (H.symm z).2≠0 := by
    intro z hz
    have he : z∈(⋃ j,range (F j)) ↔ (H.symm z).2=0 := by
      rw [hflat z hz.1,H.image_eq_preimage_symm]
      rfl
    simp only [mem_sdiff,hz.2,true_and,he]
  obtain ⟨W',hW',h₀W',_,l,hl⟩ := flat_chart_incidence hπ H (hW.inter hU)
    (h₀.symm ▸ ⟨htW,htU⟩) hf
  exact ⟨W',hW',h₀ ▸ h₀W',l,fun x hx => hl x ⟨hx.1,fun h => h.2 hx.2⟩⟩
theorem tame_edge_labels_in_open (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U)
    {π : (U\(⋃ j,range (F j)) : Set ℂ) → D} (hπ : Continuous π)
    (i : ι) (hiU : F i '' Ioo (0:I) 1⊆U) :
    ∃ l : Bool → D, ∀ t : I, 0<t → t<1 →
      incident (U\(⋃ j,range (F j))) π (F i t)=range l := by
  let A := F i '' Ioo (0:I) 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image (F i) (F i).continuous.continuousOn
  have hloc : ∀ x∈A, ∃ W : Set ℂ, IsOpen W ∧ x∈W ∧
      ∀ y∈A∩W, incident _ π y=incident _ π x := by
    rintro x ⟨t,ht,rfl⟩
    obtain ⟨W,hW,htW,l,hl⟩ := tame_edge_incidence_in_open F hF Q hQ hU hπ i hiU ht.1 ht.2
    refine ⟨W,hW,htW,?_⟩
    rintro y ⟨⟨s,hs,hsy⟩,hyW⟩
    exact (hl y ⟨hyW,mem_iUnion.mpr ⟨i,⟨s,hsy⟩⟩⟩).trans
      (hl (F i t) ⟨htW,mem_iUnion.mpr ⟨i,mem_range_self t⟩⟩).symm
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have hm : 0 < m ∧ m<1 := by change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1; norm_num
  obtain ⟨W,hW,hmW,l,hl⟩ := tame_edge_incidence_in_open F hF Q hQ hU hπ i hiU hm.1 hm.2
  refine ⟨l,fun t ht₀ ht₁ => ?_⟩
  exact (incident_constant_on_preconnected hA hloc (F i t) ⟨t,⟨ht₀,ht₁⟩,rfl⟩
    (F i m) ⟨m,hm,rfl⟩).trans (hl (F i m) ⟨hmW,mem_iUnion.mpr ⟨i,mem_range_self m⟩⟩)
theorem tame_star_center_incident [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (x : ℂ) (hx : x∈U) (h₀ : ∀ i, F i 0=x) (h₁ : ∀ i, F i 1∉U)
    (hFU : ∀ i, F i '' Ioo (0:I) 1⊆U)
    {π : (U\(⋃ j,range (F j)) : Set ℂ) → D} (hπ : Continuous π)
    (d : D) (hd : (region (U\(⋃ j,range (F j))) π d).Nonempty) :
    d∈incident (U\(⋃ j,range (F j))) π x := by
  let K := ⋃ j,range (F j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed
  have hxK : x∈K := by obtain ⟨i⟩ := ‹Nonempty ι›; exact mem_iUnion.mpr ⟨i,⟨0,h₀ i⟩⟩
  have hne : (U\(U\K)).Nonempty := ⟨x,hx,fun hxV => hxV.2 hxK⟩
  obtain ⟨y,⟨hyU,hyV⟩,hyd⟩ := region_boundary_hits_in_open
    hU (hU.sdiff hK) sdiff_subset hconn hne hπ d hd
  by_cases hyx : y=x
  · subst y
    exact hyd
  have hyK : y∈K := by by_contra hn; exact hyV ⟨hyU,hn⟩
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hyK
  have ht₀ : t≠0 := fun ht => hyx (ht ▸ h₀ i)
  have ht₁ : t≠1 := fun h => h₁ i (h ▸ hyU)
  obtain ⟨l,hl⟩ := tame_edge_labels_in_open F hF Q hQ hU hπ i (hFU i)
  have hdR : d∈range l := by
    rw [←hl t (lt_of_le_of_ne (show (0:I) ≤ t from t.property.1) ht₀.symm)
      (lt_of_le_of_ne (le_one t) ht₁)]
    exact hyd
  have hclosed : IsClosed ((F i) ⁻¹' closure (region (U\K) π d)) :=
    isClosed_closure.preimage (F i).continuous
  have hs : Ioo (0:I) 1⊆(F i) ⁻¹' closure (region (U\K) π d) := by
    intro t ht
    show d∈incident (U\K) π (F i t)
    rw [hl t ht.1 ht.2]
    exact hdR
  have hz : (0:I)∈closure (Ioo (0:I) 1) := by
    rw [closure_Ioo (by exact zero_ne_one)]
    exact ⟨le_rfl,zero_le_one⟩
  have he := closure_minimal hs hclosed hz
  change x∈closure (region (U\K) π d)
  simpa only [mem_preimage,h₀ i] using he
end CannonEmbeddedArc.Arc
namespace CannonPolygonal
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma FiniteSupport.iUnion {ι : Type*} [Finite ι] {S : ι → Set E}
    (hS : ∀ i, FiniteSupport (S i)) : FiniteSupport (⋃ i,S i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose P hP using hS
  refine ⟨Finset.univ.biUnion P,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hP i hi)
  exact mem_iUnion₂.mpr ⟨p,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hp⟩,hxp⟩
end CannonPolygonal
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
lemma finite_segment_union (P Q : Finset (ℂ × ℂ)) :
    (⋃ p∈P∪Q,segment ℝ p.1 p.2)=(⋃ p∈P,segment ℝ p.1 p.2)∪(⋃ p∈Q,segment ℝ p.1 p.2) := by
  ext x
  simp only [mem_iUnion,Finset.mem_union,mem_union]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact hp.elim (fun h => Or.inl ⟨p,h,hx⟩) (fun h => Or.inr ⟨p,h,hx⟩)
  · rintro (⟨p,hp,hx⟩|⟨p,hp,hx⟩)
    · exact ⟨p,Or.inl hp,hx⟩
    · exact ⟨p,Or.inr hp,hx⟩
theorem extend_tame_star {ι : Type*} [Finite ι] [Nonempty ι]
    (P : Finset (ℂ × ℂ)) {a x y : ℂ}
    (ha : a∉⋃ p∈P,segment ℝ p.1 p.2)
    (hx : x∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hy : y∈⋃ p∈P,segment ℝ p.1 p.2)
    (hycl : y∈closure (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a))
    (F : ι → Arc ℂ) (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (hS : ∀ i,FiniteSupport (range (F i)))
    (h₀ : ∀ i,F i 0=x)
    (h₁ : ∀ i,F i 1∉connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hny : ∀ i,F i 1≠y)
    (hFU : ∀ i,F i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a) :
    ∃ c : Arc ℂ, c 0=x ∧ c 1=y ∧ FiniteSupport (range c) ∧
      (c '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a) ∧
      ∀ i,Compatible c (F i) := by
  classical
  let K := ⋃ p∈P,segment ℝ p.1 p.2
  let U := connectedComponentIn Kᶜ a
  let G := ⋃ i,range (F i)
  have hK : IsClosed K := isClosed_biUnion_finset fun p _ => segment_closed p.1 p.2
  have hU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hUK : U⊆Kᶜ := connectedComponentIn_subset _ _
  have hyU : y∉U := fun hh => hUK hh hy
  have hxy : x≠y := fun he => hyU (he ▸ hx)
  obtain ⟨Q,hQ⟩ := FiniteSupport.iUnion hS
  have hQi (i : ι) : range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2 :=
    fun z hz => hQ (mem_iUnion.mpr ⟨i,hz⟩)
  obtain ⟨R,hR⟩ := finite_graph_exact_segments F Q hQi
  let L := K∪G
  have hL : L=⋃ p∈P∪R,segment ℝ p.1 p.2 := by
    rw [finite_segment_union,←hR]
  have hKL : (⋃ p∈P,segment ℝ p.1 p.2)⊆⋃ p∈P∪R,segment ℝ p.1 p.2 := by
    rw [←hL]
    exact subset_union_left
  obtain ⟨z,hzU,hzL,hycl',hsubU⟩ := refined_component_at_boundary P (P∪R) hKL ha hycl
  rw [←hL] at hzL hycl' hsubU
  have hzG : z∉G := fun hh => hzL (Or.inr hh)
  let V := U\G
  have hV : IsOpen V := hU.sdiff (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed)
  have hzV : z∈V := ⟨hzU,hzG⟩
  have hVL : V⊆Lᶜ := by
    rintro w ⟨hwU,hwG⟩ (hwK|hwG')
    · exact hUK hwU hwK
    · exact hwG hwG'
  have hcomp : connectedComponentIn V z=connectedComponentIn Lᶜ z := by
    apply subset_antisymm (connectedComponentIn_mono z hVL)
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzL)
    intro w hw
    exact ⟨hsubU hw,fun hwG => connectedComponentIn_subset _ _ hw (Or.inr hwG)⟩
  let _ : LocallyConnectedSpace V := hV.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents V) := inferInstance
  have hxcl' := tame_star_center_incident F hF Q hQi hU isPreconnected_connectedComponentIn
    x hx h₀ h₁ hFU ConnectedComponents.continuous_coe
    (ConnectedComponents.mk (⟨z,hzV⟩ : V)) ⟨z,hzV,rfl⟩
  change x∈closure (region V ConnectedComponents.mk (ConnectedComponents.mk (⟨z,hzV⟩ : V))) at hxcl'
  rw [component_region_eq,hcomp] at hxcl'
  have hxG : x∈G := by
    let i : ι := Classical.choice inferInstance
    exact mem_iUnion.mpr ⟨i,0,h₀ i⟩
  have hxL : x∈L := Or.inr hxG
  have hyL : y∈L := Or.inl hy
  rw [hL] at hxL hyL hxcl' hycl'
  obtain ⟨c,hc₀,hc₁,hcU,hcS⟩ := finite_segment_component_crosscut (P∪R) hxL hyL hxy hxcl' hycl'
  have hcV (t : I) (ht₀ : t≠0) (ht₁ : t≠1) : c t∈V := by
    have hh := hcU t ht₀ ht₁
    rw [←hL,←hcomp] at hh
    exact connectedComponentIn_subset _ _ hh
  have hyG : y∉G := by
    intro hyG
    obtain ⟨i,t,he⟩ := mem_iUnion.mp hyG
    by_cases ht₀ : t=0
    · exact hxy ((h₀ i).symm.trans (ht₀ ▸ he))
    by_cases ht₁ : t=1
    · exact hny i (ht₁ ▸ he)
    exact hyU (he ▸ hFU i ⟨t,⟨lt_of_le_of_ne (show (0:I) ≤ t from t.property.1) (Ne.symm ht₀),
      lt_of_le_of_ne (le_one t) ht₁⟩,rfl⟩)
  have hinter (i : ι) (s t : I) (he : c s=F i t) : s=0 ∧ t=0 := by
    have hs : s=0 := by
      by_contra hs
      by_cases hs₁ : s=1
      · exact hyG (mem_iUnion.mpr ⟨i,t,he.symm.trans (hs₁ ▸ hc₁)⟩)
      · exact (hcV s hs hs₁).2 (mem_iUnion.mpr ⟨i,t,he.symm⟩)
    refine ⟨hs,(F i).injective ?_⟩
    exact he.symm.trans ((hs ▸ hc₀).trans (h₀ i).symm)
  refine ⟨c,hc₀,hc₁,hcS,?_,fun i => ?_⟩
  · rintro w ⟨t,ht,rfl⟩
    exact (hcV t ht.1.ne' ht.2.ne).1
  · refine ⟨fun s t he => ⟨Or.inl (hinter i s t he).1,Or.inl (hinter i s t he).2⟩,?_⟩
    rintro w ⟨⟨s,rfl⟩,t,he⟩ w' ⟨⟨s',rfl⟩,t',he'⟩
    rw [(hinter i s t he.symm).1,(hinter i s' t' he'.symm).1]
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
theorem finite_tame_star (P : Finset (ℂ × ℂ)) {a x : ℂ}
    (ha : a∉⋃ p∈P,segment ℝ p.1 p.2)
    (hx : x∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (B : Finset ℂ) (hB : ∀ y∈B,y∈(⋃ p∈P,segment ℝ p.1 p.2) ∩
      closure (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)) :
    ∃ F : B → Arc ℂ, Pairwise (fun i j => Compatible (F i) (F j)) ∧
      (∀ i,F i 0=x) ∧ (∀ i,F i 1=i.val) ∧
      (∀ i,FiniteSupport (range (F i))) ∧
      (∀ i,F i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a) := by
  classical
  let K := ⋃ p∈P,segment ℝ p.1 p.2
  let U := connectedComponentIn Kᶜ a
  have hK : IsClosed K := isClosed_biUnion_finset fun p _ => segment_closed p.1 p.2
  have hU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hUK : U⊆Kᶜ := connectedComponentIn_subset _ _
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨fun i => False.elim ((Finset.notMem_empty i.val) i.property),?_,?_,?_,?_,?_⟩ <;>
      intro i <;> exact ((Finset.notMem_empty i.val) i.property).elim
  | @insert y B hy ih =>
    obtain ⟨F,hF,h₀,h₁,hS,hFU⟩ := ih (fun z hz => hB z (Finset.mem_insert_of_mem hz))
    have hyK := (hB y (Finset.mem_insert_self _ _)).1
    have hycl := (hB y (Finset.mem_insert_self _ _)).2
    have hyU : y∉U := fun h => hUK h hyK
    have hF₁ (i : B) : F i 1∉U := by
      rw [h₁]
      exact fun h => hUK h (hB i.val (Finset.mem_insert_of_mem i.property)).1
    have hny (i : B) : F i 1≠y := by
      rw [h₁]
      exact fun h => hy (h ▸ i.property)
    obtain ⟨c,hc₀,hc₁,hcS,hcU,hcF⟩ : ∃ c : Arc ℂ, c 0=x ∧ c 1=y ∧
        FiniteSupport (range c) ∧ (c '' Ioo (0:I) 1⊆U) ∧ ∀ i,Compatible c (F i) := by
      by_cases hn : Nonempty B
      · let _ : Nonempty B := hn
        exact extend_tame_star P ha hx hyK hycl F hF hS h₀ hF₁ hny hFU
      · have hxy : x≠y := fun he => hyU (he ▸ hx)
        obtain ⟨b,_,hb⟩ := component_radial_access P hyK hycl
        obtain ⟨c,hc₀,hc₁,hcU,hcS⟩ := arc_between_accessible_points hU
          isPreconnected_connectedComponentIn hxy (a:=x)
          (fun t _ _ => by simpa only [sub_self,smul_zero,add_zero] using (show x∈U from hx)) hb
        refine ⟨c,hc₀,hc₁,hcS,?_,fun i => (hn ⟨i⟩).elim⟩
        rintro z ⟨t,ht,rfl⟩
        exact hcU t ht.1.ne' ht.2.ne
    let F' : ↥(insert y B : Finset ℂ) → Arc ℂ := fun i =>
      if h : i.val=y then c else F ⟨i.val,(Finset.mem_insert.mp i.property).resolve_left h⟩
    have hiold (i : (insert y B : Finset ℂ)) (h : i.val≠y) : i.val∈B :=
      (Finset.mem_insert.mp i.property).resolve_left h
    have hnew (i : (insert y B : Finset ℂ)) (h : i.val=y) : F' i=c := by simp [F',h]
    have hold (i : (insert y B : Finset ℂ)) (h : i.val≠y) : F' i=F ⟨i.val,hiold i h⟩ := by simp [F',h]
    refine ⟨F',?_,?_,?_,?_,?_⟩
    · intro i j hij
      by_cases hi : i.val=y
      · rw [hnew i hi]
        by_cases hj : j.val=y
        · exact (hij (Subtype.ext (hi.trans hj.symm))).elim
        · rw [hold j hj]
          exact hcF _
      · rw [hold i hi]
        by_cases hj : j.val=y
        · rw [hnew j hj]
          exact (hcF _).symm
        · rw [hold j hj]
          exact hF (fun h => hij (Subtype.ext (congrArg (fun b : B => b.val) h)))
    · intro i
      by_cases hi : i.val=y
      · rw [hnew i hi]; exact hc₀
      · rw [hold i hi]; exact h₀ _
    · intro i
      by_cases hi : i.val=y
      · rw [hnew i hi]; exact hc₁.trans hi.symm
      · rw [hold i hi]; exact h₁ _
    · intro i
      by_cases hi : i.val=y
      · rw [hnew i hi]; exact hcS
      · rw [hold i hi]; exact hS _
    · intro i
      by_cases hi : i.val=y
      · rw [hnew i hi]; exact hcU
      · rw [hold i hi]; exact hFU _
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPlanarCorner CannonFaceIncidence
variable {X : Type*} [TopologicalSpace X] [T2Space X]
theorem isolate_edge_interior_weak {ι : Type*} [Finite ι] (F : ι → Arc X)
    (hF : Pairwise (fun i j => ∀ s t : I, F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)))
    (i : ι) {p t q : I} (hpt : p<t) (htq : t<q) :
    ∃ W : Set X, IsOpen W ∧ F i t∈W ∧
      ∀ z∈W, (z∈⋃ j, range (F j) ↔ z∈F i '' Icc p q) := by
  classical
  let A : Set X := ⋃ j : {j // j≠i}, range (F j.val)
  let B : Set X := F i '' (Iic p∪Ici q)
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun j => (F j.val).compact_range.isClosed)
  have hB : IsClosed B :=
    ((isClosed_Iic.union isClosed_Ici).isCompact.image (F i).continuous).isClosed
  let W := (A∪B)ᶜ
  have ht₀ : t≠0 := ne_of_gt ((unitInterval.nonneg p).trans_lt hpt)
  have ht₁ : t≠1 := ne_of_lt (htq.trans_le (unitInterval.le_one q))
  have htA : F i t∉A := by
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    obtain ⟨s,hs⟩ := hj
    have hh := (hF j.property.symm) t s hs.symm
    exact hh.1.elim ht₀ ht₁
  have htB : F i t∉B := by
    rintro ⟨s,hs,hst⟩
    have he := (F i).injective hst
    subst s
    exact hs.elim hpt.not_ge htq.not_ge
  refine ⟨W,(hA.union hB).isOpen_compl,fun h => h.elim htA htB,?_⟩
  intro z hz
  constructor
  · intro hzF
    obtain ⟨j,s,hs⟩ := mem_iUnion.mp hzF
    by_cases hji : j=i
    · subst j
      refine ⟨s,?_,hs⟩
      have hsB : s∉Iic p∪Ici q := fun hsB => hz (Or.inr ⟨s,hsB,hs⟩)
      constructor
      · exact (lt_of_not_ge (fun h => hsB (Or.inl h))).le
      · exact (lt_of_not_ge (fun h => hsB (Or.inr h))).le
    · exact (hz (Or.inl (mem_iUnion.mpr ⟨⟨j,hji⟩,⟨s,hs⟩⟩))).elim
  · rintro ⟨s,_,rfl⟩
    exact mem_iUnion.mpr ⟨i,mem_range_self s⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPlanarCorner CannonFaceIncidence
theorem tame_graph_flat_chart_weak {ι : Type*} [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => ∀ s t : I, F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i) ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    (i : ι) {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ F i t∈W ∧
      H (0,0)=F i t ∧ ∀ z∈W,
        (z∈⋃ j, range (F j) ↔ z∈H '' horizontal) := by
  obtain ⟨p,q,hpt,htq,hleft,hright,hcorner⟩ := tame_interior_corner Q (F i) (hQ i) ht₀ ht₁
  obtain ⟨W,hW,htW,hiso⟩ := isolate_edge_interior_weak F hF i hpt htq
  let x := F i t
  let u := F i p-x
  let v := F i q-x
  have hu : u≠0 := sub_ne_zero.mpr ((F i).injective.ne hpt.ne)
  have hv : v≠0 := sub_ne_zero.mpr ((F i).injective.ne htq.ne.symm)
  let r := min ‖u‖ ‖v‖
  have hr : 0<r := lt_min (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  obtain ⟨H₀,hH₀,hHr⟩ := straighten_corner hcorner
  let H := H₀.trans (Homeomorph.addLeft x)
  refine ⟨H,W∩ball x r,hW.inter isOpen_ball,⟨htW,mem_ball_self hr⟩,?_,?_⟩
  · simp [H,hH₀,x]
  · intro z hz
    rw [hiso z hz.1]
    have he : Icc p q=Icc p t∪Icc t q := by
      ext s
      constructor
      · intro hs
        rcases le_total s t with hst|hts
        · exact Or.inl ⟨hs.1,hst⟩
        · exact Or.inr ⟨hts,hs.2⟩
      · rintro (hs|hs)
        · exact ⟨hs.1,hs.2.trans htq.le⟩
        · exact ⟨hpt.le.trans hs.1,hs.2⟩
    rw [he,image_union,hleft,hright]
    have hHimage : H '' horizontal=(fun w : ℂ => x+w) '' (ray u∪ray v) := by
      change ((fun w : ℂ => x+w) ∘ H₀) '' horizontal=_
      rw [image_comp,hHr]
    rw [hHimage,image_union,mem_union,mem_union]
    have hxU : x+u=F i p := by dsimp [u,x]; abel
    have hxV : x+v=F i q := by dsimp [v,x]; abel
    have hmem (w : ℂ) : z∈(fun b : ℂ => x+b) '' ray w ↔
        ∃ s : ℝ, 0 ≤ s ∧ z = x+s•w := by
      constructor
      · rintro ⟨b,⟨s,hs,hb⟩,hbe⟩
        exact ⟨s,hs,by rw [hb] at hbe; exact hbe.symm⟩
      · rintro ⟨s,hs,rfl⟩
        exact ⟨s•w,⟨s,hs,rfl⟩,rfl⟩
    rw [hmem u,hmem v,local_ray_segment (min_le_left _ _) hz.2,
      local_ray_segment (min_le_right _ _) hz.2,hxU,hxV]
    rw [segment_symm (𝕜:=ℝ) (x:=F i p) (y:=x)]
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPlanarCorner CannonFaceIncidence
variable {ι D : Type*} [Finite ι] [TopologicalSpace D] [DiscreteTopology D]
lemma tame_edge_incidence_in_open_weak (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => ∀ s t : I, F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U)
    {π : (U\(⋃ j,range (F j)) : Set ℂ) → D} (hπ : Continuous π)
    (i : ι) (hiU : F i '' Ioo (0:I) 1⊆U) {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ W : Set ℂ, IsOpen W ∧ F i t∈W ∧ ∃ l : Bool → D,
      ∀ x∈W∩(⋃ j,range (F j)), incident (U\(⋃ j,range (F j))) π x=range l := by
  obtain ⟨H,W,hW,htW,h₀,hflat⟩ := tame_graph_flat_chart_weak F hF Q hQ i ht₀ ht₁
  have htU : F i t∈U := hiU ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  have hf : ∀ z∈W∩U, z∈U\(⋃ j,range (F j)) ↔ (H.symm z).2≠0 := by
    intro z hz
    have he : z∈(⋃ j,range (F j)) ↔ (H.symm z).2=0 := by
      rw [hflat z hz.1,H.image_eq_preimage_symm]
      rfl
    simp only [mem_sdiff,hz.2,true_and,he]
  obtain ⟨W',hW',h₀W',_,l,hl⟩ := flat_chart_incidence hπ H (hW.inter hU)
    (h₀.symm ▸ ⟨htW,htU⟩) hf
  exact ⟨W',hW',h₀ ▸ h₀W',l,fun x hx => hl x ⟨hx.1,fun h => h.2 hx.2⟩⟩
theorem tame_edge_labels_in_open_weak (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => ∀ s t : I, F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U)
    {π : (U\(⋃ j,range (F j)) : Set ℂ) → D} (hπ : Continuous π)
    (i : ι) (hiU : F i '' Ioo (0:I) 1⊆U) :
    ∃ l : Bool → D, ∀ t : I, 0<t → t<1 →
      incident (U\(⋃ j,range (F j))) π (F i t)=range l := by
  let A := F i '' Ioo (0:I) 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image (F i) (F i).continuous.continuousOn
  have hloc : ∀ x∈A, ∃ W : Set ℂ, IsOpen W ∧ x∈W ∧
      ∀ y∈A∩W, incident _ π y=incident _ π x := by
    rintro x ⟨t,ht,rfl⟩
    obtain ⟨W,hW,htW,l,hl⟩ := tame_edge_incidence_in_open_weak F hF Q hQ hU hπ i hiU ht.1 ht.2
    refine ⟨W,hW,htW,?_⟩
    rintro y ⟨⟨s,hs,hsy⟩,hyW⟩
    exact (hl y ⟨hyW,mem_iUnion.mpr ⟨i,⟨s,hsy⟩⟩⟩).trans
      (hl (F i t) ⟨htW,mem_iUnion.mpr ⟨i,mem_range_self t⟩⟩).symm
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have hm : 0 < m ∧ m<1 := by change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1; norm_num
  obtain ⟨W,hW,hmW,l,hl⟩ := tame_edge_incidence_in_open_weak F hF Q hQ hU hπ i hiU hm.1 hm.2
  refine ⟨l,fun t ht₀ ht₁ => ?_⟩
  exact (incident_constant_on_preconnected hA hloc (F i t) ⟨t,⟨ht₀,ht₁⟩,rfl⟩
    (F i m) ⟨m,hm,rfl⟩).trans (hl (F i m) ⟨hmW,mem_iUnion.mpr ⟨i,mem_range_self m⟩⟩)
theorem tame_star_center_incident_weak [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => ∀ s t : I, F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (x : ℂ) (hx : x∈U) (h₀ : ∀ i, F i 0=x) (h₁ : ∀ i, F i 1∉U)
    (hFU : ∀ i, F i '' Ioo (0:I) 1⊆U)
    {π : (U\(⋃ j,range (F j)) : Set ℂ) → D} (hπ : Continuous π)
    (d : D) (hd : (region (U\(⋃ j,range (F j))) π d).Nonempty) :
    d∈incident (U\(⋃ j,range (F j))) π x := by
  let K := ⋃ j,range (F j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed
  have hxK : x∈K := by obtain ⟨i⟩ := ‹Nonempty ι›; exact mem_iUnion.mpr ⟨i,⟨0,h₀ i⟩⟩
  have hne : (U\(U\K)).Nonempty := ⟨x,hx,fun hxV => hxV.2 hxK⟩
  obtain ⟨y,⟨hyU,hyV⟩,hyd⟩ := region_boundary_hits_in_open
    hU (hU.sdiff hK) sdiff_subset hconn hne hπ d hd
  by_cases hyx : y=x
  · subst y
    exact hyd
  have hyK : y∈K := by by_contra hn; exact hyV ⟨hyU,hn⟩
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hyK
  have ht₀ : t≠0 := fun ht => hyx (ht ▸ h₀ i)
  have ht₁ : t≠1 := fun h => h₁ i (h ▸ hyU)
  obtain ⟨l,hl⟩ := tame_edge_labels_in_open_weak F hF Q hQ hU hπ i (hFU i)
  have hdR : d∈range l := by
    rw [←hl t (lt_of_le_of_ne (show (0:I) ≤ t from t.property.1) ht₀.symm)
      (lt_of_le_of_ne (le_one t) ht₁)]
    exact hyd
  have hclosed : IsClosed ((F i) ⁻¹' closure (region (U\K) π d)) :=
    isClosed_closure.preimage (F i).continuous
  have hs : Ioo (0:I) 1⊆(F i) ⁻¹' closure (region (U\K) π d) := by
    intro t ht
    show d∈incident (U\K) π (F i t)
    rw [hl t ht.1 ht.2]
    exact hdR
  have hz : (0:I)∈closure (Ioo (0:I) 1) := by
    rw [closure_Ioo (by exact zero_ne_one)]
    exact ⟨le_rfl,zero_le_one⟩
  have he := closure_minimal hs hclosed hz
  change x∈closure (region (U\K) π d)
  simpa only [mem_preimage,h₀ i] using he
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
theorem arc_with_terminal_germ {U C : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y w z : ℂ} (hxy : x≠y) (hy : y∉U)
    (hax : ∀ t : ℝ, 0<t → t≤1 → x+t • (w-x)∈U)
    (hby : ∀ t : ℝ, 0<t → t≤1 → y+t • (z-y)∈U∩C) :
    ∃ c : Arc ℂ, c 0=x ∧ c 1=y ∧ FiniteSupport (range c) ∧
      (∀ t : I,t≠0 → t≠1 → c t∈U) ∧
      ∃ ε : ℝ,0<ε ∧ range c∩ball y ε⊆insert y C := by
  have hz : z∈U := by simpa using (hby 1 zero_lt_one le_rfl).1
  have hzy : z≠y := fun h => hy (h ▸ hz)
  have hseg : segment ℝ y z⊆insert y (U∩C) := halfopen_radial_segment hby
  by_cases hxz : x=z
  · subst x
    let c := lineArc z y hzy
    refine ⟨c,by simp [c],by simp [c],?_,?_,1,zero_lt_one,?_⟩
    · rw [show range c=segment ℝ z y by exact lineArc_range ..]
      exact FiniteSupport.segment z y
    · intro t ht₀ ht₁
      have hm : c t∈segment ℝ y z := by rw [segment_symm,←lineArc_range z y hzy]; exact mem_range_self t
      rcases hseg hm with hm|hm
      · exact (ht₁ (c.injective (hm.trans (show c 1=y by simp [c]).symm))).elim
      · exact hm.1
    · intro q hq
      have hm : q∈segment ℝ y z := by
        have hh := hq.1
        rwa [show range c=segment ℝ z y by exact lineArc_range ..,segment_symm] at hh
      exact (hseg hm).imp id And.right
  obtain ⟨b,hb₀,hb₁,hbU,hbS⟩ := arc_between_accessible_points hU hc hxz hax
    (a:=w) (b:=z) (fun t _ _ => by simpa only [sub_self,smul_zero,add_zero] using hz)
  have hyb : y∉range b := by
    rintro ⟨t,ht⟩
    by_cases ht₀ : t=0
    · exact hxy (hb₀.symm.trans (ht₀ ▸ ht))
    by_cases ht₁ : t=1
    · exact hy ((ht₁ ▸ ht) ▸ hb₁.symm ▸ hz)
    exact hy (ht ▸ hbU t ht₀ ht₁)
  let d := lineArc z y hzy
  obtain ⟨c,hc₀,hc₁,hcr⟩ := extend_arc b d (by simpa [d] using hb₁) (by simpa [d] using hyb)
  have hc₀' : c 0=x := hc₀.trans hb₀
  have hc₁' : c 1=y := by simpa [d] using hc₁
  have hdr : range d=segment ℝ y z := by rw [lineArc_range,segment_symm]
  have hr : range b⊆insert x U := by
    rintro q ⟨t,rfl⟩
    by_cases ht₀ : t=0
    · exact Or.inl (ht₀ ▸ hb₀)
    by_cases ht₁ : t=1
    · exact Or.inr (ht₁ ▸ hb₁.symm ▸ hz)
    exact Or.inr (hbU t ht₀ ht₁)
  obtain ⟨ε,hε,havoid⟩ := Metric.isOpen_iff.mp b.compact_range.isClosed.isOpen_compl y hyb
  refine ⟨c,hc₀',hc₁',?_,?_,ε,hε,?_⟩
  · apply (hbS.union (FiniteSupport.segment y z)).mono
    simpa only [hdr] using hcr
  · intro t ht₀ ht₁
    rcases hcr (mem_range_self t) with hh|hh
    · rcases hr hh with hh|hh
      · exact (ht₀ (c.injective (hh.trans hc₀'.symm))).elim
      · exact hh
    · rw [hdr] at hh
      rcases hseg hh with hh|hh
      · exact (ht₁ (c.injective (hh.trans hc₁'.symm))).elim
      · exact hh.1
  · rintro q ⟨hq,hqball⟩
    rcases hcr hq with hh|hh
    · exact (havoid hqball hh).elim
    · rw [hdr] at hh
      exact (hseg hh).imp id And.right
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.HalfParam ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
theorem extend_star_in_sector {ι : Type*} [Finite ι]
    (P : Finset (ℂ × ℂ)) {a x y : ℂ}
    (hx : x∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hy : y∈⋃ p∈P,segment ℝ p.1 p.2)
    (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => ∀ s t : I,F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)))
    (hS : ∀ i,FiniteSupport (range (F i))) (h₀ : ∀ i,F i 0=x)
    (h₁ : ∀ i,F i 1∉connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hFU : ∀ i,F i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (C : Set ℂ) (hC : IsOpen C) (hyC : y∈closure C)
    (hCU : C⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hrad : ∀ z∈C,∀ t : ℝ,0<t → t≤1 → y+t • (z-y)∈C) :
    ∃ c : Arc ℂ, c 0=x ∧ c 1=y ∧ FiniteSupport (range c) ∧
      (c '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a) ∧
      (∀ i,∀ s t : I,c s=F i t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      ∃ ε : ℝ,0<ε ∧ range c∩ball y ε⊆insert y C := by
  classical
  let K := ⋃ p∈P,segment ℝ p.1 p.2
  let U := connectedComponentIn Kᶜ a
  let G := ⋃ i,range (F i)
  have hK : IsClosed K := isClosed_biUnion_finset fun p _ => segment_closed p.1 p.2
  have hU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hUK : U⊆Kᶜ := connectedComponentIn_subset _ _
  have hyU : y∉U := fun hh => hUK hh hy
  have hxy : x≠y := fun he => hyU (he ▸ hx)
  obtain ⟨Q,hQ⟩ := FiniteSupport.iUnion hS
  have hQi (i : ι) : range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2 :=
    fun z hz => hQ (mem_iUnion.mpr ⟨i,hz⟩)
  obtain ⟨R,hR⟩ := finite_graph_exact_segments F Q hQi
  let L := K∪G
  have hL : L=⋃ p∈P∪R,segment ℝ p.1 p.2 := by rw [finite_segment_union,←hR]
  have hLc : IsClosed L := by rw [hL]; exact isClosed_biUnion_finset fun p _ => segment_closed p.1 p.2
  obtain ⟨r,hr,hstable⟩ := finite_segments_radial_stable (P∪R) y
  have hne : (ball y r∩C).Nonempty := mem_closure_iff_nhds.mp hyC _ (ball_mem_nhds y hr)
  obtain ⟨z,⟨hzball,hzC⟩,hzL⟩ := (complex_finite_segments_compl_dense (P∪R)).inter_open_nonempty
    _ (isOpen_ball.inter hC) hne
  rw [←hL] at hzL
  have hzU : z∈U := hCU hzC
  let Z := connectedComponentIn Lᶜ z
  have hZU : Z⊆U := by
    have hs := connectedComponentIn_mono z (show Lᶜ⊆Kᶜ from compl_subset_compl.mpr subset_union_left)
    rwa [←connectedComponentIn_eq hzU] at hs
  have hzrad (t : ℝ) (ht : 0<t) (ht₁ : t≤1) : y+t • (z-y)∈Z∩C := by
    let T : Set ℂ := (fun t : ℝ => y+t • (z-y)) '' Ioc 0 1
    have hT : IsPreconnected T := isPreconnected_Ioc.image _ (by fun_prop)
    have hzT : z∈T := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp⟩
    have hTL : T⊆Lᶜ := by
      rintro b ⟨s,hs,rfl⟩ hb
      rw [hL] at hb
      exact hzL (hL ▸ (hstable z hzball s hs.1 hs.2).mp hb)
    exact ⟨hT.subset_connectedComponentIn hzT hTL ⟨t,⟨ht,ht₁⟩,rfl⟩,hrad z hzC t ht ht₁⟩
  let V := U\G
  have hV : IsOpen V := hU.sdiff (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed)
  have hzV : z∈V := ⟨hzU,fun h => hzL (Or.inr h)⟩
  have hVL : V⊆Lᶜ := by
    rintro b ⟨hbU,hbG⟩ (hbK|hbG')
    · exact hUK hbU hbK
    · exact hbG hbG'
  have hcomp : connectedComponentIn V z=Z := by
    apply subset_antisymm (connectedComponentIn_mono z hVL)
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzL)
    intro b hb
    exact ⟨hZU hb,fun hbG => connectedComponentIn_subset _ _ hb (Or.inr hbG)⟩
  have haccess : ∃ w : ℂ, ∀ t : ℝ,0<t → t≤1 → x+t • (w-x)∈Z := by
    by_cases hn : Nonempty ι
    · let _ : Nonempty ι := hn
      let _ : LocallyConnectedSpace V := hV.locallyConnectedSpace
      let _ : DiscreteTopology (ConnectedComponents V) := inferInstance
      have hxcl := tame_star_center_incident_weak F hF Q hQi hU isPreconnected_connectedComponentIn
        x hx h₀ h₁ hFU ConnectedComponents.continuous_coe
        (ConnectedComponents.mk (⟨z,hzV⟩ : V)) ⟨z,hzV,rfl⟩
      change x∈closure (region V ConnectedComponents.mk (ConnectedComponents.mk (⟨z,hzV⟩ : V))) at hxcl
      rw [component_region_eq,hcomp] at hxcl
      have hxG : x∈G := by
        obtain ⟨i⟩ := hn
        exact mem_iUnion.mpr ⟨i,0,h₀ i⟩
      have hxL : x∈⋃ p∈P∪R,segment ℝ p.1 p.2 := hL ▸ Or.inr hxG
      change x∈closure (connectedComponentIn Lᶜ z) at hxcl
      rw [hL] at hxcl
      obtain ⟨w,_,hw⟩ := component_radial_access (P∪R) hxL hxcl
      exact ⟨w,fun t ht ht₁ => by simpa only [←hL] using hw t ht ht₁⟩
    · have hGe : G=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨i,_⟩ := mem_iUnion.mp hb
        exact hn ⟨i⟩
      have hUL : U⊆Lᶜ := by simpa only [L,hGe,union_empty] using hUK
      have hxZ : x∈Z := isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU hUL hx
      exact ⟨x,fun t _ _ => by simpa only [sub_self,smul_zero,add_zero] using hxZ⟩
  obtain ⟨w,hw⟩ := haccess
  obtain ⟨c,hc₀,hc₁,hcS,hcZ,hce⟩ := arc_with_terminal_germ hLc.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn hxy (fun h => hyU (hZU h)) hw hzrad
  have hcV (t : I) (ht₀ : t≠0) (ht₁ : t≠1) : c t∈V := by
    have hh : c t∈Z := hcZ t ht₀ ht₁
    rw [←hcomp] at hh
    exact connectedComponentIn_subset _ _ hh
  refine ⟨c,hc₀,hc₁,hcS,?_,?_,hce⟩
  · rintro b ⟨t,ht,rfl⟩
    exact (hcV t ht.1.ne' ht.2.ne).1
  · intro i s t he
    have hs : s=0 ∨ s=1 := by
      by_contra hn
      exact (hcV s (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))).2
        (mem_iUnion.mpr ⟨i,t,he.symm⟩)
    refine ⟨hs,?_⟩
    rcases hs with rfl|rfl
    · exact Or.inl ((F i).injective (he.symm.trans (hc₀.trans (h₀ i).symm)))
    · by_contra hn
      have htU := hFU i ⟨t,⟨lt_of_le_of_ne (show (0:I) ≤ t from t.property.1)
        (fun h => hn (Or.inl h.symm)),lt_of_le_of_ne (le_one t) (fun h => hn (Or.inr h))⟩,rfl⟩
      exact hyU ((he.symm.trans hc₁) ▸ htU)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPolygonal
theorem finite_prescribed_star (P : Finset (ℂ × ℂ)) {a x : ℂ}
    (hx : x∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (n : ℕ) (y : Fin n → ℂ) (C : Fin n → Set ℂ)
    (hy : ∀ i,y i∈⋃ p∈P,segment ℝ p.1 p.2)
    (hC : ∀ i,IsOpen (C i)) (hyC : ∀ i,y i∈closure (C i))
    (hCU : ∀ i,C i⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hrad : ∀ i,∀ z∈C i,∀ t : ℝ,0<t → t≤1 → y i+t • (z-y i)∈C i) :
    ∃ F : Fin n → Arc ℂ,
      Pairwise (fun i j => ∀ s t : I,F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      (∀ i,F i 0=x) ∧ (∀ i,F i 1=y i) ∧ (∀ i,FiniteSupport (range (F i))) ∧
      (∀ i,F i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a) ∧
      ∀ i,∃ ε : ℝ,0<ε ∧ range (F i)∩ball (y i) ε⊆insert (y i) (C i) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,?_,?_,?_,?_,?_,?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨F,hF,h₀,h₁,hS,hFU,hgerm⟩ := ih (fun i => y i.succ) (fun i => C i.succ)
      (fun i => hy i.succ) (fun i => hC i.succ) (fun i => hyC i.succ)
      (fun i => hCU i.succ) (fun i => hrad i.succ)
    have h₁' (i : Fin n) : F i 1∉connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a := by
      intro h
      exact connectedComponentIn_subset _ _ h (h₁ i ▸ hy i.succ)
    obtain ⟨c,hc₀,hc₁,hcS,hcU,hcF,hce⟩ := extend_star_in_sector P hx (hy 0) F hF hS h₀ h₁'
      hFU (C 0) (hC 0) (hyC 0) (hCU 0) (hrad 0)
    let F' : Fin (n+1) → Arc ℂ := Fin.cases c F
    refine ⟨F',?_,?_,?_,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h rfl).elim
        · intro _ s t he
          exact hcF j s t he
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro _ s t he
          exact (hcF i t s he.symm).symm
        · intro h s t he
          exact hF (fun h' => h (congrArg Fin.succ h')) s t he
    · exact Fin.cases hc₀ h₀
    · exact Fin.cases hc₁ h₁
    · exact Fin.cases hcS hS
    · exact Fin.cases hcU hFU
    · exact Fin.cases hce hgerm
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval CannonPolygonal
variable {X : Type*} [TopologicalSpace X]
public def halfParam : I := ⟨1/2,by constructor <;> norm_num⟩
lemma zero_lt_halfParam : (0:I)<halfParam := by change (0:ℝ)<1/2; norm_num
lemma halfParam_lt_one : halfParam<(1:I) := by change (1/2:ℝ)<1; norm_num
public def bisect (a : Arc X) : Bool → Arc X
  | false => a.subarc 0 halfParam zero_lt_halfParam.ne
  | true => a.subarc halfParam 1 halfParam_lt_one.ne
public def bisectParam : Bool → I → I
  | false => Icc.convexComb 0 halfParam
  | true => Icc.convexComb halfParam 1
lemma bisect_apply (a : Arc X) (b : Bool) (t : I) : a.bisect b t=a (bisectParam b t) := by
  cases b <;> rfl
lemma bisect_param_endpoint (b : Bool) {t : I}
    (ht : bisectParam b t=0 ∨ bisectParam b t=1) : t=0 ∨ t=1 := by
  cases b
  · exact subarc_parameter_endpoint zero_lt_halfParam ht
  · exact subarc_parameter_endpoint halfParam_lt_one ht
lemma bisect_false_ne_one (t : I) : bisectParam false t≠1 := by
  exact ne_of_lt ((Icc.convexComb_le zero_lt_halfParam.le t).trans_lt halfParam_lt_one)
lemma bisect_true_ne_zero (t : I) : bisectParam true t≠0 := by
  exact ne_of_gt (zero_lt_halfParam.trans_le (Icc.le_convexComb halfParam_lt_one.le t))
lemma bisect_same_param {s t : I} (h : bisectParam false s=bisectParam true t) :
    s=1 ∧ t=0 := by
  have hf := Icc.convexComb_le zero_lt_halfParam.le s
  have ht := Icc.le_convexComb halfParam_lt_one.le t
  have he : bisectParam false s=halfParam := le_antisymm hf (h.symm ▸ ht)
  constructor
  · exact convexComb_injective zero_lt_halfParam (he.trans (Icc.convexComb_one _ _).symm)
  · exact convexComb_injective halfParam_lt_one ((h.symm.trans he).trans (Icc.convexComb_zero _ _).symm)
lemma bisect_compatible (a : Arc X) : Compatible (a.bisect false) (a.bisect true) := by
  constructor
  · intro s t he
    obtain ⟨hs,ht⟩ := bisect_same_param (a.injective he)
    exact ⟨Or.inr hs,Or.inl ht⟩
  · rintro z ⟨⟨s,rfl⟩,⟨t,ht⟩⟩ w ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    have hs := (bisect_same_param (a.injective ht.symm)).1
    have hu := (bisect_same_param (a.injective hv.symm)).1
    rw [hs,hu]
lemma bisect_range (a : Arc X) : (⋃ b,range (a.bisect b))=range a := by
  apply subset_antisymm
  · intro z hz
    obtain ⟨b,t,rfl⟩ := mem_iUnion.mp hz
    exact ⟨bisectParam b t,(bisect_apply a b t).symm⟩
  · rintro z ⟨t,rfl⟩
    by_cases ht : t≤halfParam
    · apply mem_iUnion.mpr
      refine ⟨false,sliceParam zero_lt_halfParam t ⟨nonneg t,ht⟩,?_⟩
      change a (Icc.convexComb 0 halfParam _) = a t
      congr 1
      apply Subtype.ext
      norm_num [Icc.coe_convexComb,sliceParam,halfParam]
    · apply mem_iUnion.mpr
      refine ⟨true,sliceParam halfParam_lt_one t ⟨(not_le.mp ht).le,le_one t⟩,?_⟩
      change a (Icc.convexComb halfParam 1 _) = a t
      congr 1
      apply Subtype.ext
      norm_num [Icc.coe_convexComb,sliceParam,halfParam]
      ring
lemma weak_compatible_bisect {a b : Arc X}
    (h : ∀ s t : I,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) (i j : Bool) :
    Compatible (a.bisect i) (b.bisect j) := by
  constructor
  · intro s t he
    rw [bisect_apply,bisect_apply] at he
    obtain ⟨hs,ht⟩ := h _ _ he
    exact ⟨bisect_param_endpoint i hs,bisect_param_endpoint j ht⟩
  · rintro z ⟨⟨s,rfl⟩,⟨t,ht⟩⟩ w ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    rw [bisect_apply,bisect_apply] at ht hv
    obtain ⟨hs,_⟩ := h _ _ ht.symm
    obtain ⟨hu,_⟩ := h _ _ hv.symm
    rw [bisect_apply,bisect_apply]
    cases i
    · exact congrArg a ((hs.resolve_right (bisect_false_ne_one s)).trans
        (hu.resolve_right (bisect_false_ne_one u)).symm)
    · exact congrArg a ((hs.resolve_left (bisect_true_ne_zero s)).trans
        (hu.resolve_left (bisect_true_ne_zero u)).symm)
theorem bisected_weak_family {ι : Type*} (F : ι → Arc X)
    (hF : Pairwise (fun i j => ∀ s t : I,F i s=F j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))) :
    Pairwise (fun p q : ι×Bool => Compatible ((F p.1).bisect p.2) ((F q.1).bisect q.2)) := by
  intro ⟨i,b⟩ ⟨j,c⟩ hne
  by_cases hij : i=j
  · subst j
    have hbc : b≠c := fun he => hne (he ▸ rfl)
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact bisect_compatible (F i)
    · exact (bisect_compatible (F i)).symm
    · exact (hbc rfl).elim
  · exact weak_compatible_bisect (hF hij) b c
lemma bisected_family_range {ι : Type*} (F : ι → Arc X) :
    (⋃ p : ι×Bool,range ((F p.1).bisect p.2))=⋃ i,range (F i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨i,b⟩,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,by rw [←bisect_range (F i)]; exact mem_iUnion.mpr ⟨b,hi⟩⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [←bisect_range (F i)] at hi
    obtain ⟨b,hb⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨(i,b),hb⟩
lemma finiteSupport_bisect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Arc E} (ha : FiniteSupport (range a)) (b : Bool) : FiniteSupport (range (a.bisect b)) := by
  obtain ⟨P,hP⟩ := ha
  refine ⟨P,?_⟩
  cases b
  · exact (subarc_range_subset a 0 halfParam zero_lt_halfParam.ne).trans hP
  · exact (subarc_range_subset a halfParam 1 halfParam_lt_one.ne).trans hP
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Metric Topology CannonPolygonal
lemma tame_initial_window (P : Finset (ℂ × ℂ)) (a : Arc ℂ)
    (hP : range a⊆⋃ p∈P,segment ℝ p.1 p.2) :
    ∃ q : I,0<q ∧ ∃ ε : ℝ,0<ε ∧ range a∩ball (a 0) ε⊆segment ℝ (a 0) (a q) := by
  classical
  obtain ⟨Q,hQ₀,hQ₁,hQ⟩ := finite_segment_arc_subdivision P a hP
  let R := Q.filter (fun t => (0:I)<t)
  have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨hQ₁,zero_lt_one⟩⟩
  let q := R.min' hR
  have hq := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hc : Consecutive Q 0 q := ⟨hQ₀,hq.1,hq.2,by
    intro t ht h₀ htq
    exact htq.not_ge (Finset.min'_le R t (Finset.mem_filter.mpr ⟨ht,h₀⟩))⟩
  have hseg := hQ ⟨(0,q),(mem_segments Q 0 q).mpr hc⟩
  rw [subdivArc_range_eq] at hseg
  have hcl : IsClosed (a '' Icc q (1:I)) := (isCompact_Icc.image a.continuous).isClosed
  have hnot : a 0∉a '' Icc q (1:I) := by
    rintro ⟨t,ht,he⟩
    exact hq.2.not_ge (a.injective he ▸ ht.1)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (a 0) hnot
  refine ⟨q,hq.2,ε,hε,?_⟩
  rintro z ⟨⟨t,rfl⟩,htε⟩
  rw [←hseg]
  refine ⟨t,⟨nonneg t,?_⟩,rfl⟩
  exact le_of_not_gt fun hqt => hball htε ⟨t,⟨hqt.le,le_one t⟩,rfl⟩
public def transverse (u : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (star u))
@[simp] lemma transverse_apply (u z : ℂ) : transverse u z=(star u*z).im := rfl
@[simp] lemma transverse_self (u : ℂ) : transverse u u=0 := by
  simp [transverse_apply,Complex.mul_im]
  ring
lemma transverse_surjective {u : ℂ} (hu : u≠0) : Function.Surjective (transverse u) := by
  intro r
  refine ⟨(star u)⁻¹*((r:ℂ)*Complex.I),?_⟩
  rw [transverse_apply,←mul_assoc,mul_inv_cancel₀ (star_ne_zero.mpr hu),one_mul]
  simp
lemma transverse_segment {x y z : ℂ} (hz : z∈segment ℝ x y) :
    transverse (y-x) (z-x)=0 := by
  rw [segment_eq_image'] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  simp only [add_sub_cancel_left,map_smul,transverse_self,smul_zero]
lemma tame_endpoint_transverse (P : Finset (ℂ × ℂ)) (a : Arc ℂ)
    (hP : range a⊆⋃ p∈P,segment ℝ p.1 p.2) {x : ℂ} (hx : x=a 0 ∨ x=a 1) :
    ∃ L : ℂ →L[ℝ] ℝ,Function.Surjective L ∧ ∃ ε : ℝ,0<ε ∧
      ∀ z∈range a∩ball x ε,L (z-x)=0 := by
  have hz (b : Arc ℂ) (hb : range b⊆⋃ p∈P,segment ℝ p.1 p.2) :
      ∃ L : ℂ →L[ℝ] ℝ,Function.Surjective L ∧ ∃ ε : ℝ,0<ε ∧
        ∀ z∈range b∩ball (b 0) ε,L (z-b 0)=0 := by
    obtain ⟨q,hq,ε,hε,hs⟩ := tame_initial_window P b hb
    refine ⟨transverse (b q-b 0),transverse_surjective (sub_ne_zero.mpr (b.injective.ne hq.ne')),
      ε,hε,fun z hz => transverse_segment (hs hz)⟩
  rcases hx with rfl|rfl
  · exact hz a hP
  · simpa only [reverse_range,reverse_zero] using hz a.reverse (by simpa only [reverse_range] using hP)
theorem tame_vertex_lines {ι : Type*} [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    {x : ℂ} (hx : Vertex F x) :
    ∃ L : {i // x∈range (F i)} → (ℂ →L[ℝ] ℝ),
      (∀ i,Function.Surjective (L i)) ∧ ∃ ε : ℝ,0<ε ∧
        ∀ z∈(⋃ i,range (F i))∩ball x ε,∃ i,L i (z-x)=0 := by
  classical
  have hend (i : {i // x∈range (F i)}) : x=F i.val 0 ∨ x=F i.val 1 := by
    obtain ⟨t,ht⟩ := i.property
    by_cases ht₀ : t=0
    · exact Or.inl (ht₀ ▸ ht.symm)
    by_cases ht₁ : t=1
    · exact Or.inr (ht₁ ▸ ht.symm)
    exact (interior_not_vertex F hF i.val
      (lt_of_le_of_ne (nonneg t) (Ne.symm ht₀))
      (lt_of_le_of_ne (le_one t) ht₁) (ht.symm ▸ hx)).elim
  choose L hL ε hε hline using fun i : {i // x∈range (F i)} =>
    tame_endpoint_transverse P (F i.val) (hP i.val) (hend i)
  let K := ⋃ i : {i // x∉range (F i)},range (F i.val)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => (F i.val).compact_range.isClosed
  have hxK : x∉K := by
    intro hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact i.property hi
  have hW : IsOpen (Kᶜ∩⋂ i,ball x (ε i)) :=
    hK.isOpen_compl.inter (isOpen_iInter_of_finite fun _ => isOpen_ball)
  have hxW : x∈Kᶜ∩⋂ i,ball x (ε i) := ⟨hxK,mem_iInter.mpr fun i => mem_ball_self (hε i)⟩
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW x hxW
  refine ⟨L,hL,δ,hδ,?_⟩
  rintro z ⟨hzF,hzδ⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzF
  have hxi : x∈range (F i) := by
    by_contra h
    exact (hδW hzδ).1 (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  exact ⟨⟨i,hxi⟩,hline ⟨i,hxi⟩ z ⟨hi,mem_iInter.mp (hδW hzδ).2 ⟨i,hxi⟩⟩⟩
end CannonEmbeddedArc.Arc
namespace CannonSectors
open Set Metric Topology CannonPolygonal CannonSegmentCones
variable {ι : Type*}
public def sector (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) (b : ι → Bool) : Set ℂ :=
  ball x r∩⋂ i,if b i then {z | 0<L i (z-x)} else {z | L i (z-x)<0}
lemma sector_open [Finite ι] (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) (b : ι → Bool) :
    IsOpen (sector L x r b) := by
  apply isOpen_ball.inter
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_lt continuous_const ((L i).continuous.comp (by fun_prop))
  · exact isOpen_lt ((L i).continuous.comp (by fun_prop)) continuous_const
lemma sector_convex [Finite ι] (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) (b : ι → Bool) :
    Convex ℝ (sector L x r b) := by
  apply (convex_ball x r).inter
  apply convex_iInter
  intro i
  have he (u v : ℂ) (α β : ℝ) (hαβ : α+β=1) :
      α • u+β • v-x=α • (u-x)+β • (v-x) := by
    rw [smul_sub,smul_sub]
    have hh : α • x+β • x=x := by rw [←add_smul,hαβ,one_smul]
    calc
      α • u+β • v-x=α • u+β • v-(α • x+β • x) := by rw [hh]
      _=α • u-α • x+(β • v-β • x) := by abel
  split
  · intro u hu v hv α β hα hβ hαβ
    change 0<L i (α • u+β • v-x)
    rw [he u v α β hαβ,map_add,map_smul,map_smul]
    exact (convex_Ioi (0:ℝ)) hu hv hα hβ hαβ
  · intro u hu v hv α β hα hβ hαβ
    change L i (α • u+β • v-x)<0
    rw [he u v α β hαβ,map_add,map_smul,map_smul]
    exact (convex_Iio (0:ℝ)) hu hv hα hβ hαβ
lemma sector_radial [Finite ι] (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) (b : ι → Bool)
    {z : ℂ} (hz : z∈sector L x r b) {t : ℝ} (ht : 0<t) (ht₁ : t≤1) :
    x+t • (z-x)∈sector L x r b := by
  refine ⟨radial_mem_ball hz.1 ht.le ht₁,mem_iInter.mpr fun i => ?_⟩
  have hi := mem_iInter.mp hz.2 i
  have he : x+t • (z-x)-x=t • (z-x) := by abel
  cases hb : b i <;> simp only [hb,Bool.false_eq_true,ite_false,ite_true,mem_ofPred_eq] at hi ⊢
  · simpa only [he,map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg ht hi
  · simpa only [he,map_smul,smul_eq_mul] using mul_pos ht hi
lemma radial_vertex_closure {C : Set ℂ} {x : ℂ} (hne : C.Nonempty)
    (hrad : ∀ z∈C,∀ t : ℝ,0<t → t≤1 → x+t • (z-x)∈C) : x∈closure C := by
  obtain ⟨z,hz⟩ := hne
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min (1/2:ℝ) (ε/(2*(dist z x+1)))
  have hd : 0<2*(dist z x+1) := by positivity
  have ht : 0<t := lt_min (by norm_num) (div_pos hε hd)
  have ht₁ : t≤1 := (min_le_left ..).trans (by norm_num)
  have htd : t*(2*(dist z x+1))≤ε := (le_div_iff₀ hd).mp (min_le_right ..)
  refine ⟨x+t • (z-x),hrad z hz t ht ht₁,?_⟩
  rw [dist_comm,radial_dist x z ht.le]
  nlinarith [dist_nonneg (x:=z) (y:=x)]
lemma sector_vertex_closure [Finite ι] (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) (b : ι → Bool)
    (hne : (sector L x r b).Nonempty) : x∈closure (sector L x r b) :=
  radial_vertex_closure hne fun _ hz _ ht ht₁ => sector_radial L x r b hz ht ht₁
lemma sector_in_complement [Finite ι] {K : Set ℂ} (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ)
    (hcover : ∀ z∈K∩ball x r,∃ i,L i (z-x)=0) (b : ι → Bool) :
    sector L x r b⊆Kᶜ := by
  rintro z ⟨hzr,hzL⟩ hzK
  obtain ⟨i,hi⟩ := hcover z ⟨hzK,hzr⟩
  have hs := mem_iInter.mp hzL i
  split at hs <;> simp_all <;> linarith
lemma transverse_complement_dense [Finite ι] (L : ι → ℂ →L[ℝ] ℝ)
    (hL : ∀ i,Function.Surjective (L i)) (x : ℂ) :
    Dense (⋂ i,{z | L i (z-x)≠0}) := by
  apply dense_iInter_of_isOpen
  · intro i
    exact isOpen_ne_fun ((L i).continuous.comp (by fun_prop)) continuous_const
  · intro i
    exact (dense_compl_singleton (0:ℝ)).preimage
      ((L i).isOpenMap (hL i) |>.comp (Homeomorph.addRight (-x)).isOpenMap)
lemma mem_some_sector [Finite ι] (L : ι → ℂ →L[ℝ] ℝ) (x : ℂ) (r : ℝ) {z : ℂ}
    (hzr : z∈ball x r) (hL : ∀ i,L i (z-x)≠0) :
    ∃ b : ι → Bool,z∈sector L x r b := by
  classical
  refine ⟨fun i => decide (0<L i (z-x)),hzr,mem_iInter.mpr fun i => ?_⟩
  by_cases hi : 0<L i (z-x)
  · simp only [hi,decide_true,ite_true,mem_ofPred_eq]
  · simpa only [hi,decide_false,Bool.false_eq_true,ite_false,mem_ofPred_eq] using
      lt_of_le_of_ne (le_of_not_gt hi) (hL i)
theorem face_contains_sector [Finite ι] {K : Set ℂ} (hK : IsClosed K)
    (L : ι → ℂ →L[ℝ] ℝ) (hL : ∀ i,Function.Surjective (L i))
    {x : ℂ} {r : ℝ} (hr : 0<r)
    (hcover : ∀ z∈K∩ball x r,∃ i,L i (z-x)=0)
    {a : ℂ} (hx : x∈closure (connectedComponentIn Kᶜ a)) :
    ∃ b : ι → Bool,(sector L x r b).Nonempty ∧
      sector L x r b⊆connectedComponentIn Kᶜ a ∧ x∈closure (sector L x r b) := by
  let U := connectedComponentIn Kᶜ a
  have hU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hmeet : (U∩ball x r).Nonempty := by
    obtain ⟨z,hzr,hzU⟩ := mem_closure_iff.mp hx (ball x r) isOpen_ball (mem_ball_self hr)
    exact ⟨z,hzU,hzr⟩
  obtain ⟨z,hz,hzd⟩ := (transverse_complement_dense L hL x).inter_open_nonempty
    (U∩ball x r) (hU.inter isOpen_ball) hmeet
  obtain ⟨b,hb⟩ := mem_some_sector L x r hz.2 (mem_iInter.mp hzd)
  have hC := sector_in_complement L x r hcover b
  have hCZ : sector L x r b⊆connectedComponentIn Kᶜ z :=
    (sector_convex L x r b).isPreconnected.subset_connectedComponentIn hb hC
  have he : connectedComponentIn Kᶜ z=U := (connectedComponentIn_eq hz.1).symm
  have hCU : sector L x r b⊆U := by simpa only [he] using hCZ
  exact ⟨b,⟨z,hb⟩,hCU,sector_vertex_closure L x r b ⟨z,hb⟩⟩
end CannonSectors
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.VertexLines ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set unitInterval Metric Topology CannonPolygonal CannonSectors
variable {ι : Type*} [Finite ι]
theorem finite_prescribed_star_type {J : Type*} [Finite J] (P : Finset (ℂ × ℂ)) {a x : ℂ}
    (hx : x∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (y : J → ℂ) (C : J → Set ℂ)
    (hy : ∀ i,y i∈⋃ p∈P,segment ℝ p.1 p.2)
    (hC : ∀ i,IsOpen (C i)) (hyC : ∀ i,y i∈closure (C i))
    (hCU : ∀ i,C i⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hrad : ∀ i,∀ z∈C i,∀ t : ℝ,0<t → t≤1 → y i+t • (z-y i)∈C i) :
    ∃ G : J → Arc ℂ,
      Pairwise (fun i j => ∀ s t : I,G i s=G j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      (∀ i,G i 0=x) ∧ (∀ i,G i 1=y i) ∧ (∀ i,FiniteSupport (range (G i))) ∧
      (∀ i,G i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a) ∧
      ∀ i,∃ ε : ℝ,0<ε ∧ range (G i)∩ball (y i) ε⊆insert (y i) (C i) := by
  classical
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  obtain ⟨G,hG,h₀,h₁,hS,hU,hgerm⟩ := finite_prescribed_star P hx (Fintype.card J)
    (fun i => y (e.symm i)) (fun i => C (e.symm i))
    (fun i => hy (e.symm i)) (fun i => hC (e.symm i)) (fun i => hyC (e.symm i))
    (fun i => hCU (e.symm i)) (fun i => hrad (e.symm i))
  refine ⟨fun i => G (e i),?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    exact hG (e.injective.ne hij)
  · exact fun i => h₀ (e i)
  · intro i
    simpa only [e.symm_apply_apply] using h₁ (e i)
  · exact fun i => hS (e i)
  · exact fun i => hU (e i)
  · intro i
    simpa only [e.symm_apply_apply] using hgerm (e i)
theorem graph_face_prescribed_fan {J : Type*} [Finite J]
    (F : ι → Arc ℂ) (P : Finset (ℂ × ℂ))
    (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2) {a x : ℂ}
    (hx : x∈connectedComponentIn (⋃ i,range (F i))ᶜ a)
    (y : J → ℂ) (C : J → Set ℂ)
    (hy : ∀ i,y i∈⋃ j,range (F j))
    (hC : ∀ i,IsOpen (C i)) (hyC : ∀ i,y i∈closure (C i))
    (hCU : ∀ i,C i⊆connectedComponentIn (⋃ j,range (F j))ᶜ a)
    (hrad : ∀ i,∀ z∈C i,∀ t : ℝ,0<t → t≤1 → y i+t • (z-y i)∈C i) :
    ∃ G : J → Arc ℂ,
      Pairwise (fun i j => ∀ s t : I,G i s=G j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      (∀ i,G i 0=x) ∧ (∀ i,G i 1=y i) ∧ (∀ i,FiniteSupport (range (G i))) ∧
      (∀ i,G i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ j,range (F j))ᶜ a) ∧
      ∀ i,∃ ε : ℝ,0<ε ∧ range (G i)∩ball (y i) ε⊆insert (y i) (C i) := by
  obtain ⟨Q,hQ⟩ := finite_graph_exact_segments F P hP
  rw [hQ] at hx hy hCU ⊢
  exact finite_prescribed_star_type Q hx y C hy hC hyC hCU hrad
public structure VertexLines (F : ι → Arc ℂ) (x : ℂ) where
  linear : {i // x∈range (F i)} → (ℂ →L[ℝ] ℝ)
  surjective : ∀ i,Function.Surjective (linear i)
  radius : ℝ
  positive : 0<radius
  cover : ∀ z∈(⋃ i,range (F i))∩ball x radius,∃ i,linear i (z-x)=0
theorem vertexLines_nonempty (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    {x : ℂ} (hx : Vertex F x) : Nonempty (VertexLines F x) := by
  obtain ⟨L,hL,r,hr,hcover⟩ := tame_vertex_lines F hF P hP hx
  exact ⟨⟨L,hL,r,hr,hcover⟩⟩
public def FaceGerm (F : ι → Arc ℂ) (V : Finset ℂ) (D : ∀ v : V,VertexLines F v.val) (U : Set ℂ) :=
  Σ v : V,{b : {i // v.val∈range (F i)} → Bool //
    (sector (D v).linear v.val (D v).radius b).Nonempty ∧
      sector (D v).linear v.val (D v).radius b⊆U}
public instance faceGerm_finite (F : ι → Arc ℂ) (V : Finset ℂ)
    (D : ∀ v : V,VertexLines F v.val) (U : Set ℂ) : Finite (FaceGerm F V D U) := by
  unfold FaceGerm
  infer_instance
public def FaceGerm.point {F : ι → Arc ℂ} {V : Finset ℂ} {D : ∀ v : V,VertexLines F v.val}
    {U : Set ℂ} (g : FaceGerm F V D U) : ℂ := g.1.val
public def FaceGerm.cone {F : ι → Arc ℂ} {V : Finset ℂ} {D : ∀ v : V,VertexLines F v.val}
    {U : Set ℂ} (g : FaceGerm F V D U) : Set ℂ := sector (D g.1).linear g.point (D g.1).radius g.2.val
lemma faceGerm_card (F : ι → Arc ℂ) (V : Finset ℂ)
    (D : ∀ v : V,VertexLines F v.val) (U : Set ℂ) {N : ℕ}
    (hN : ∀ v : V,Nat.card {i // v.val∈range (F i)}≤N) :
    Nat.card (FaceGerm F V D U)≤V.card*2^N := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (FaceGerm F V D U)
  change Nat.card (Σ v : V,{b : {i // v.val∈range (F i)} → Bool //
    (sector (D v).linear v.val (D v).radius b).Nonempty ∧
      sector (D v).linear v.val (D v).radius b⊆U})≤_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  calc
    _≤∑ v : V,2^N := by
      apply Finset.sum_le_sum
      intro v _
      calc
        _≤Fintype.card ({i // v.val∈range (F i)} → Bool) := Fintype.card_subtype_le _
        _=2^(Nat.card {i // v.val∈range (F i)}) := by simp [Nat.card_eq_fintype_card]
        _≤2^N := Nat.pow_le_pow_right (by omega) (hN v)
    _=V.card*2^N := by simp
lemma faceGerm_at_vertex (F : ι → Arc ℂ) (V : Finset ℂ)
    (D : ∀ v : V,VertexLines F v.val) {a : ℂ} (v : V)
    (hv : v.val∈closure (connectedComponentIn (⋃ i,range (F i))ᶜ a)) :
    ∃ g : FaceGerm F V D (connectedComponentIn (⋃ i,range (F i))ᶜ a),g.point=v.val := by
  obtain ⟨b,hb,hsub,_⟩ := face_contains_sector
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed)
    (D v).linear (D v).surjective (D v).positive (D v).cover hv
  exact ⟨⟨v,b,hb,hsub⟩,rfl⟩
theorem face_all_sector_fan (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    {a x : ℂ} (hx : x∈connectedComponentIn (⋃ i,range (F i))ᶜ a)
    (V : Finset ℂ) (hV : ∀ v∈V,Vertex F v)
    (hcl : ∀ v∈V,v∈closure (connectedComponentIn (⋃ i,range (F i))ᶜ a))
    {N : ℕ} (hN : ∀ v : V,Nat.card {i // v.val∈range (F i)}≤N) :
    ∃ D : ∀ v : V,VertexLines F v.val,
      ∃ G : FaceGerm F V D (connectedComponentIn (⋃ i,range (F i))ᶜ a) → Arc ℂ,
      Nat.card (FaceGerm F V D (connectedComponentIn (⋃ i,range (F i))ᶜ a))≤V.card*2^N ∧
      (∀ v : V,∃ g,G g 1=v.val) ∧
      Pairwise (fun i j => ∀ s t : I,G i s=G j t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      (∀ i,G i 0=x) ∧ (∀ i,G i 1=i.point) ∧ (∀ i,FiniteSupport (range (G i))) ∧
      (∀ i,G i '' Ioo (0:I) 1⊆connectedComponentIn (⋃ j,range (F j))ᶜ a) ∧
      ∀ i,∃ ε : ℝ,0<ε ∧ range (G i)∩ball i.point ε⊆insert i.point i.cone := by
  classical
  let D : ∀ v : V,VertexLines F v.val := fun v =>
    Classical.choice (vertexLines_nonempty F hF P hP (hV v.val v.property))
  let U := connectedComponentIn (⋃ i,range (F i))ᶜ a
  let J := FaceGerm F V D U
  have hpoint (g : J) : g.point∈⋃ i,range (F i) := by
    obtain ⟨i,hi⟩ := hV g.1.val g.1.property
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rcases hi with hi|hi
    · exact ⟨0,hi⟩
    · exact ⟨1,hi⟩
  obtain ⟨G,hG,h₀,h₁,hS,hGU,hgerm⟩ := graph_face_prescribed_fan F P hP hx
    (fun g : J => g.point) (fun g => g.cone) hpoint
    (fun g => sector_open (D g.1).linear g.point (D g.1).radius g.2.val) (fun g => sector_vertex_closure _ _ _ _ g.2.property.1)
    (fun g => g.2.property.2) (fun g _ hz _ ht ht₁ => sector_radial _ _ _ _ hz ht ht₁)
  refine ⟨D,G,faceGerm_card F V D U hN,?_,hG,h₀,h₁,hS,hGU,hgerm⟩
  intro v
  obtain ⟨g,hg⟩ := faceGerm_at_vertex F V D v (hcl v.val v.property)
  exact ⟨g,(h₁ g).trans hg⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology CannonFaceIncidence CannonPolygonal
variable {ι : Type*} [Finite ι]
omit [Finite ι] in
lemma vertex_mem_support (F : ι → Arc ℂ) {v : ℂ} (hv : Vertex F v) :
    v∈⋃ i,range (F i) := by
  obtain ⟨i,hi⟩ := hv
  exact mem_iUnion.mpr ⟨i,hi.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)⟩
omit [Finite ι] in
lemma vertex_parameter (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) (i : ι) {t : I}
    (ht : Vertex F (F i t)) : t=0 ∨ t=1 := by
  by_contra hn
  push Not at hn
  exact interior_not_vertex F hF i (lt_of_le_of_ne (nonneg t) hn.1.symm)
    (lt_of_le_of_ne (le_one t) hn.2) ht
public def Faces (F : ι → Arc ℂ) := ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)
public def face (F : ι → Arc ℂ) (d : Faces F) : Set ℂ :=
  region _ ConnectedComponents.mk d
public noncomputable def faceVertices (F : ι → Arc ℂ) (d : Faces F) : Finset ℂ :=
  ((finite_vertex_set F).inter_of_left (s:={x | Vertex F x}) (t:=closure (face F d))).toFinset
lemma mem_faceVertices (F : ι → Arc ℂ) (d : Faces F) (v : ℂ) :
    v∈faceVertices F d ↔ Vertex F v ∧ v∈closure (face F d) := by
  simp [faceVertices]
omit [Finite ι] in
lemma face_nonempty (F : ι → Arc ℂ) (d : Faces F) : (face F d).Nonempty :=
  (component_region_connected _ d).nonempty
lemma face_open (F : ι → Arc ℂ) (d : Faces F) : IsOpen (face F d) := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  exact region_isOpen (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl
    ConnectedComponents.continuous_coe d
lemma faces_finite [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2) :
    Finite (Faces F) := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  obtain ⟨f,hf⟩ := tame_face_labels_surjection F hF P hP
    ConnectedComponents.continuous_coe ConnectedComponents.surjective_coe
  exact Finite.of_surjective f hf
theorem face_vertex_fan (F : ι → Arc ℂ) (P : Finset (ℂ × ℂ))
    (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (d : Faces F) {x : ℂ} (hx : x∈face F d) :
    ∃ A : faceVertices F d → Arc ℂ,
      Pairwise (fun u v => Compatible (A u) (A v)) ∧
      (∀ v,A v 0=x) ∧ (∀ v,A v 1=v.val) ∧
      (∀ v,FiniteSupport (range (A v))) ∧
      (∀ v,A v '' Ioo (0:I) 1⊆face F d) := by
  obtain ⟨Q,hQ⟩ := finite_graph_exact_segments F P hP
  obtain ⟨a,ha⟩ := ConnectedComponents.surjective_coe d
  have hface : face F d=connectedComponentIn (⋃ p∈Q,segment ℝ p.1 p.2)ᶜ a.val := by
    unfold face
    rw [←ha,component_region_eq]
    exact congrArg (fun K : Set ℂ => connectedComponentIn Kᶜ a.val) hQ
  obtain ⟨A,hA,h₀,h₁,hS,hU⟩ := finite_tame_star Q
    (hQ ▸ (show a.val∉⋃ i,range (F i) from a.property)) (hface ▸ hx) (faceVertices F d) (by
      intro v hv
      obtain ⟨hv,hcl⟩ := (mem_faceVertices F d v).mp hv
      exact ⟨hQ ▸ vertex_mem_support F hv,hface ▸ hcl⟩)
  exact ⟨A,hA,h₀,h₁,hS,fun v => by simpa only [←hface] using hU v⟩
omit [Finite ι] in
lemma fan_parameter_in_face {F : ι → Arc ℂ} {d : Faces F} {a : Arc ℂ}
    (h₀ : a 0∈face F d) (hU : a '' Ioo (0:I) 1⊆face F d) {t : I} (ht : t≠1) :
    a t∈face F d := by
  by_cases h : t=0
  · simpa only [h] using h₀
  · exact hU ⟨t,⟨lt_of_le_of_ne (nonneg t) (Ne.symm h),lt_of_le_of_ne (le_one t) ht⟩,rfl⟩
omit [Finite ι] in
lemma old_fan_compatible (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) (i : ι)
    {d : Faces F} {a : Arc ℂ} (h₀ : a 0∈face F d)
    (h₁ : Vertex F (a 1)) (hU : a '' Ioo (0:I) 1⊆face F d) : Compatible (F i) a := by
  have hend {s t : I} (h : F i s=a t) : t=1 := by
    by_contra ht
    exact (fan_parameter_in_face h₀ hU ht).1 (mem_iUnion.mpr ⟨i,s,h⟩)
  constructor
  · intro s t h
    have ht := hend h
    refine ⟨vertex_parameter F hF i ?_,Or.inr ht⟩
    simpa only [h,ht] using h₁
  · rintro z ⟨⟨s,rfl⟩,⟨t,ht⟩⟩ w ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    rw [←ht,←hv,hend ht.symm,hend hv.symm]
omit [Finite ι] in
lemma different_face_fans_compatible {F : ι → Arc ℂ} {d e : Faces F} (hde : d≠e)
    {a b : Arc ℂ} (ha₀ : a 0∈face F d) (hb₀ : b 0∈face F e)
    (ha₁ : a 1∈⋃ i,range (F i)) (hb₁ : b 1∈⋃ i,range (F i))
    (haU : a '' Ioo (0:I) 1⊆face F d) (hbU : b '' Ioo (0:I) 1⊆face F e) :
    Compatible a b := by
  have hend {s t : I} (h : a s=b t) : s=1 ∧ t=1 := by
    by_cases hs : s=1
    · refine ⟨hs,?_⟩
      by_contra ht
      exact (fan_parameter_in_face hb₀ hbU ht).1 (by simpa only [←h,hs] using ha₁)
    · have has := fan_parameter_in_face ha₀ haU hs
      by_cases ht : t=1
      · exact (has.1 (by simpa only [h,ht] using hb₁)).elim
      · have hbt := fan_parameter_in_face hb₀ hbU ht
        exact (hde (has.2.symm.trans (by simpa only [h] using hbt.2))).elim
  constructor
  · intro s t h
    exact ⟨Or.inr (hend h).1,Or.inr (hend h).2⟩
  · rintro z ⟨⟨s,rfl⟩,⟨t,ht⟩⟩ w ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    rw [(hend ht.symm).1,(hend hv.symm).1]
theorem global_vertex_stellation (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2) :
    ∃ (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ),
      (∀ d,c d∈face F d) ∧
      Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)) ∧
      (∀ i,A i 0=c i.1) ∧ (∀ i,A i 1=i.2.val) ∧
      (∀ i,FiniteSupport (range (A i))) ∧
      (∀ i,A i '' Ioo (0:I) 1⊆face F i.1) := by
  classical
  choose c hc using face_nonempty F
  choose A hA h₀ h₁ hS hU using fun d => face_vertex_fan F P hP d (hc d)
  refine ⟨c,(fun i => A i.1 i.2),hc,?_,(fun i => h₀ i.1 i.2),
    (fun i => h₁ i.1 i.2),(fun i => hS i.1 i.2),(fun i => hU i.1 i.2)⟩
  intro i j hij
  rcases i with i|⟨d,v⟩ <;> rcases j with j|⟨e,w⟩
  · exact hF (fun h => hij (congrArg Sum.inl h))
  · exact old_fan_compatible F hF i (h₀ e w ▸ hc e)
      (h₁ e w ▸ ((mem_faceVertices F e w.val).mp w.property).1) (hU e w)
  · exact (old_fan_compatible F hF j (h₀ d v ▸ hc d)
      (h₁ d v ▸ ((mem_faceVertices F d v.val).mp v.property).1) (hU d v)).symm
  · by_cases hde : d=e
    · subst e
      exact hA d (fun he => hij (by cases he; rfl))
    · exact different_face_fans_compatible hde (h₀ d v ▸ hc d) (h₀ e w ▸ hc e)
        (h₁ d v ▸ vertex_mem_support F ((mem_faceVertices F d v.val).mp v.property).1)
        (h₁ e w ▸ vertex_mem_support F ((mem_faceVertices F e w.val).mp w.property).1)
        (hU d v) (hU e w)
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.LabelsConstant ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonClosedCover
open Set
variable {X D J : Type*} [TopologicalSpace X] [Finite J]
theorem labels_constant {S : Set X} (hS : IsPreconnected S) (C : J → Set X)
    (hC : ∀ j,IsClosed (C j)) (hcover : S⊆⋃ j,C j) (hne : ∀ j,(S∩C j).Nonempty)
    (l : J → D) (hcompat : ∀ x∈S,∀ i,x∈C i → ∀ j,x∈C j → l i=l j) :
    ∀ i j,l i=l j := by
  classical
  intro i j
  by_contra hij
  let A := ⋃ k∈{k | l k=l i},C k
  let B := ⋃ k∈{k | l k≠l i},C k
  have hA : IsClosed A := isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hC k
  have hB : IsClosed B := isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hC k
  have hAB : S⊆A∪B := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : l k=l i
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,h,hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,h,hk⟩)
  obtain ⟨u,hu,huC⟩ := hne i
  obtain ⟨v,hv,hvC⟩ := hne j
  obtain ⟨x,hx,hxa,hxb⟩ := isPreconnected_closed_iff.mp hS A B hA hB hAB
    ⟨u,hu,mem_iUnion₂.mpr ⟨i,rfl,huC⟩⟩
    ⟨v,hv,mem_iUnion₂.mpr ⟨j,Ne.symm hij,hvC⟩⟩
  obtain ⟨k,hk,hkx⟩ := mem_iUnion₂.mp hxa
  obtain ⟨m,hm,hmx⟩ := mem_iUnion₂.mp hxb
  exact hm ((hcompat x hx m hmx k hkx).trans hk)
end CannonClosedCover
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FaceClosuresCover ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology CannonPolygonal CannonFaceIncidence CannonSegmentCones
variable {ι : Type*}
lemma face_closures_cover [Finite ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2) :
    (⋃ d : Faces F,closure (face F d))=univ := by
  let _ : Finite (Faces F) := faces_finite F hF P hP
  have hd : Dense ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (complex_finite_segments_compl_dense P).mono (compl_subset_compl.mpr (iUnion_subset hP))
  have hh : closure ((⋃ i,range (F i))ᶜ : Set ℂ)⊆⋃ d : Faces F,closure (face F d) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
    intro x hx
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨x,hx⟩,subset_closure ⟨hx,rfl⟩⟩
  rw [hd.closure_eq] at hh
  exact eq_univ_of_univ_subset hh
lemma face_boundary_edges [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (d : Faces F) {z : ℂ} (hz : z∈closure (face F d)) (hzK : z∈⋃ i,range (F i)) :
    ∃ i,z∈range (F i) ∧ range (F i)⊆closure (face F d) := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have hh := tame_region_closure F hF P hP ConnectedComponents.continuous_coe d
  change z∈closure (region _ ConnectedComponents.mk d) at hz
  rw [hh] at hz
  rcases hz with hz|hz
  · exact (hz.1 hzK).elim
  · obtain ⟨i,hi,hiz⟩ := mem_iUnion₂.mp hz
    exact ⟨i,hiz,region_edge_in_closure F hF P hP ConnectedComponents.continuous_coe hi⟩
lemma faceVertices_nontrivial [Finite ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (d : Faces F) : (faceVertices F d : Set ℂ).Nontrivial := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  obtain ⟨i,t,ht₀,ht₁,ht⟩ := tame_face_hits_edge F hF ConnectedComponents.continuous_coe d (face_nonempty F d)
  have hcl := region_edge_in_closure F hF P hP ConnectedComponents.continuous_coe ⟨t,ht₀,ht₁,ht⟩
  exact ⟨F i 0,(mem_faceVertices F d _).mpr ⟨⟨i,Or.inl rfl⟩,hcl (mem_range_self 0)⟩,
    F i 1,(mem_faceVertices F d _).mpr ⟨⟨i,Or.inr rfl⟩,hcl (mem_range_self 1)⟩,(F i).endpoints_ne⟩
lemma arc_label_interval {X : Type*} [TopologicalSpace X] (a : Arc X)
    {S : Set X} {f : X → Bool} (hf : ContinuousOn f S) {u v : I}
    (huv : u≤v) (hS : ∀ t∈Icc u v,a t∈S) : f (a u)=f (a v) := by
  exact isPreconnected_Icc.constant (hf.comp a.continuous.continuousOn hS)
    (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
lemma arc_punctured_endpoint_label {X : Type*} [TopologicalSpace X] (a : Arc X)
    {S : Set X} (hS : range a⊆S) {q : X} {f : X → Bool} (hf : ContinuousOn f (S\{q}))
    {t : I} (ht : a t≠q) :
    ∃ e : I,(e=0 ∨ e=1) ∧ a e≠q ∧ f (a t)=f (a e) := by
  classical
  by_cases h : ∀ s∈Icc (0:I) t,a s≠q
  · exact ⟨0,Or.inl rfl,h _ ⟨le_rfl,nonneg t⟩,
      (arc_label_interval a hf (nonneg t) (fun s hs => ⟨hS (mem_range_self s),h s hs⟩)).symm⟩
  · push Not at h
    obtain ⟨s,hs,hsq⟩ := h
    have hst : s<t := lt_of_le_of_ne hs.2 (fun he => ht (he ▸ hsq))
    have hn : ∀ u∈Icc t (1:I),a u≠q := by
      intro u hu he
      have hus := a.injective (he.trans hsq.symm)
      exact (not_lt_of_ge hu.1) (hus.symm ▸ hst)
    exact ⟨1,Or.inr rfl,hn _ ⟨le_one t,le_rfl⟩,
      arc_label_interval a hf (le_one t) (fun s hs => ⟨hS (mem_range_self s),hn s hs⟩)⟩
lemma fan_to_center_label [Finite ι] {F : ι → Arc ℂ} {d : Faces F} {a : Arc ℂ}
    (h₀ : a 0∈face F d) (hU : a '' Ioo (0:I) 1⊆face F d)
    {S : Set ℂ} (hS : range a⊆S) {q : ℂ} (hq : q∈⋃ i,range (F i))
    {f : ℂ → Bool} (hf : ContinuousOn f (S\{q})) {t : I} (ht : a t≠q) :
    f (a t)=f (a 0) := by
  apply (arc_label_interval a hf (nonneg t) ?_).symm
  intro s hs
  refine ⟨hS (mem_range_self s),?_⟩
  intro hsq
  have hs₁ : s=1 := by
    by_contra hn
    exact (fan_parameter_in_face h₀ hU hn).1 (hsq ▸ hq)
  have ht₁ : t=1 := le_antisymm (le_one t) (hs₁ ▸ hs.2)
  exact ht (ht₁.symm ▸ hs₁ ▸ hsq)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology CannonPolygonal CannonFaceIncidence CannonSegmentCones
variable {ι : Type*} [Finite ι] [Nonempty ι]
theorem stellar_old_point_no_cut (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (c : Faces F → ℂ) (hc : ∀ d,c d∈face F d)
    (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (h₀ : ∀ i,A i 0=c i.1) (h₁ : ∀ i,A i 1=i.2.val)
    (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    {q : ℂ} (hq : q∈⋃ i,range (F i)) :
    IsPreconnected (((⋃ i,range (F i))∪(⋃ i,range (A i)))\{q}) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF P hP
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let K := ⋃ i,range (F i)
  let S := K∪⋃ i,range (A i)
  have hAS (i : Σ d : Faces F,faceVertices F d) : range (A i)⊆S :=
    fun z hz => Or.inr (mem_iUnion.mpr ⟨i,hz⟩)
  have hFS (i : ι) : range (F i)⊆S := fun z hz => Or.inl (mem_iUnion.mpr ⟨i,hz⟩)
  apply isPreconnected_of_forall_constant
  intro f hf x hx y hy
  have hnew (i : Σ d : Faces F,faceVertices F d) {t : I} (ht : A i t≠q) :
      f (A i t)=f (c i.1) := by
    have hh := fan_to_center_label (h₀ i ▸ hc i.1) (hU i) (hAS i) hq hf ht
    rwa [h₀ i] at hh
  have hold (d : Faces F) {z : ℂ} (hz : z∈closure (face F d)) (hzK : z∈K) (hzq : z≠q) :
      f z=f (c d) := by
    obtain ⟨i,⟨t,rfl⟩,hi⟩ := face_boundary_edges F hF P hP d hz hzK
    obtain ⟨e,he,heq,hlabel⟩ := arc_punctured_endpoint_label (F i) (hFS i) hf hzq
    have hv : F i e∈faceVertices F d := by
      apply (mem_faceVertices F d _).mpr
      refine ⟨⟨i,?_⟩,hi (mem_range_self e)⟩
      rcases he with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    let v : faceVertices F d := ⟨F i e,hv⟩
    have hh := hnew ⟨d,v⟩ (t:=1) (by simpa only [h₁] using heq)
    rw [h₁] at hh
    exact hlabel.trans hh
  have hcover : ∀ z : ℂ,∃ d : Faces F,z∈closure (face F d) := by
    intro z
    apply mem_iUnion.mp
    rw [face_closures_cover F hF P hP]
    exact mem_univ z
  have hlabels : ∀ d e : Faces F,f (c d)=f (c e) := by
    apply CannonClosedCover.labels_constant
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) q).isPreconnected
      (fun d => closure (face F d)) (fun _ => isClosed_closure)
      (fun z _ => mem_iUnion.mpr (hcover z))
      (fun d => ⟨c d,(fun he => (hc d).1 (he ▸ hq)),subset_closure (hc d)⟩) (fun d => f (c d))
    intro z hz d hzd e hze
    by_cases hzK : z∈K
    · exact (hold d hzd hzK hz).symm.trans (hold e hze hzK hz)
    · have hzd' := closure_region_inside
        (isClosed_iUnion_of_finite fun j => (F j).compact_range.isClosed).isOpen_compl
        ConnectedComponents.continuous_coe hzd hzK
      have hze' := closure_region_inside
        (isClosed_iUnion_of_finite fun j => (F j).compact_range.isClosed).isOpen_compl
        ConnectedComponents.continuous_coe hze hzK
      have hde : d=e := hzd'.2.symm.trans hze'.2
      rw [hde]
  have hpoint {z : ℂ} (hz : z∈S\{q}) : ∃ d : Faces F,f z=f (c d) := by
    rcases hz.1 with hzK|hzA
    · obtain ⟨d,hd⟩ := hcover z
      exact ⟨d,hold d hd hzK hz.2⟩
    · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hzA
      exact ⟨i.1,hnew i hz.2⟩
  obtain ⟨d,hd⟩ := hpoint hx
  obtain ⟨e,he⟩ := hpoint hy
  exact hd.trans ((hlabels d e).trans he.symm)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology CannonPolygonal CannonFaceIncidence CannonSegmentCones
variable {ι : Type*} [Finite ι] [Nonempty ι]
lemma face_spoke_avoiding (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hA : Pairwise (fun i j => Compatible (A i) (A j)))
    (h₀ : ∀ i,A i 0=c i.1) (h₁ : ∀ i,A i 1=i.2.val)
    (d : Faces F) {q : ℂ} (hq : q∉⋃ i,range (F i)) (hqc : c d≠q) :
    ∃ v : faceVertices F d,q∉range (A ⟨d,v⟩) := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := faceVertices_nontrivial F hF P hP d
  let v : faceVertices F d := ⟨x,hx⟩
  let w : faceVertices F d := ⟨y,hy⟩
  by_cases hv : q∈range (A ⟨d,v⟩)
  swap
  · exact ⟨v,hv⟩
  refine ⟨w,?_⟩
  rintro ⟨t,ht⟩
  obtain ⟨s,hs⟩ := hv
  have hvw : (⟨d,v⟩ : Σ d : Faces F,faceVertices F d)≠⟨d,w⟩ := by
    intro h
    have hh := Sigma.mk.inj_iff.mp h
    have : v=w := eq_of_heq hh.2
    exact hxy (congrArg Subtype.val this)
  obtain ⟨he,_⟩ := (hA hvw).1 s t (hs.trans ht.symm)
  rcases he with rfl|rfl
  · exact hqc ((h₀ _).symm.trans hs)
  · apply hq
    rw [←hs,h₁]
    exact vertex_mem_support F ((mem_faceVertices F d x).mp hx).1
theorem stellar_new_point_no_cut (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : IsPreconnected (⋃ i,range (F i)))
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hA : Pairwise (fun i j => Compatible (A i) (A j)))
    (h₀ : ∀ i,A i 0=c i.1) (h₁ : ∀ i,A i 1=i.2.val)
    {q : ℂ} (hq : q∉⋃ i,range (F i)) :
    IsPreconnected (((⋃ i,range (F i))∪(⋃ i,range (A i)))\{q}) := by
  classical
  let K := ⋃ i,range (F i)
  let S := K∪⋃ i,range (A i)
  have hKS : K⊆S\{q} := fun z hz => ⟨Or.inl hz,fun he => hq (he ▸ hz)⟩
  have hAS (i : Σ d : Faces F,faceVertices F d) : range (A i)⊆S :=
    fun z hz => Or.inr (mem_iUnion.mpr ⟨i,hz⟩)
  let i₀ : ι := Classical.choice inferInstance
  let b := F i₀ 0
  have hb : b∈K := mem_iUnion.mpr ⟨i₀,mem_range_self 0⟩
  apply isPreconnected_of_forall_constant
  intro f hf x hx y hy
  have hold {z : ℂ} (hz : z∈K) : f z=f b := hK.constant (hf.mono hKS) hz hb
  have hcenter {d : Faces F} (hdq : c d≠q) : f (c d)=f b := by
    obtain ⟨v,hv⟩ := face_spoke_avoiding F hF P hP c A hA h₀ h₁ d hq hdq
    have hsub : range (A ⟨d,v⟩)⊆S\{q} := fun z hz =>
      ⟨hAS _ hz,fun he => hv (he ▸ hz)⟩
    have hh := (isPreconnected_range (A ⟨d,v⟩).continuous).constant (hf.mono hsub)
      (mem_range_self (0:I)) (mem_range_self (1:I))
    rw [h₀,h₁] at hh
    exact hh.trans (hold (vertex_mem_support F ((mem_faceVertices F d v.val).mp v.property).1))
  have hpoint {z : ℂ} (hz : z∈S\{q}) : f z=f b := by
    rcases hz.1 with hzK|hzA
    · exact hold hzK
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hzA
    obtain ⟨e,he,heq,hlabel⟩ := arc_punctured_endpoint_label (A i) (hAS i) hf hz.2
    rcases he with rfl|rfl
    · rw [h₀] at heq hlabel
      exact hlabel.trans (hcenter heq)
    · rw [h₁] at hlabel
      exact hlabel.trans (hold (vertex_mem_support F ((mem_faceVertices F i.1 i.2.val).mp i.2.property).1))
  exact (hpoint hx).trans (hpoint hy).symm
theorem global_stellation_no_cut_points (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : IsPreconnected (⋃ i,range (F i))) :
    ∃ (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ),
      (∀ d,c d∈face F d) ∧
      Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)) ∧
      (∀ i,A i 0=c i.1) ∧ (∀ i,A i 1=i.2.val) ∧
      (∀ i,FiniteSupport (range (A i))) ∧
      (∀ i,A i '' Ioo (0:I) 1⊆face F i.1) ∧
      ∀ q : ℂ,IsPreconnected (((⋃ i,range (F i))∪(⋃ i,range (A i)))\{q}) := by
  obtain ⟨c,A,hc,hA,h₀,h₁,hS,hU⟩ := global_vertex_stellation F hF P hP
  refine ⟨c,A,hc,hA,h₀,h₁,hS,hU,?_⟩
  intro q
  by_cases hq : q∈⋃ i,range (F i)
  · exact stellar_old_point_no_cut F hF P hP c hc A h₀ h₁ hU hq
  · exact stellar_new_point_no_cut F hF P hP hK c A
      (fun _ _ hne => hA (fun h => hne (Sum.inr_injective h))) h₀ h₁ hq
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Finite ι]
theorem edge_interior_complement_preconnected (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) (e : ι)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) :
    IsPreconnected ((⋃ i : {i : ι // i≠e},range (F i.val))∪{F e 0,F e 1}) := by
  classical
  let R : Set ℂ := (⋃ i : {i : ι // i≠e},range (F i.val))∪{F e 0,F e 1}
  let m : I := ⟨1/2,by norm_num,by norm_num⟩
  have hm₀ : (0:I) < m := by change (0:ℝ)<1/2; norm_num
  have hm₁ : m < (1:I) := by change (1/2:ℝ)<1; norm_num
  let q := F e m
  let S : Set ℂ := (⋃ i,range (F i))\{q}
  have hR₀ : F e 0∈R := Or.inr (by simp)
  have hR₁ : F e 1∈R := Or.inr (by simp)
  have hRi (i : {i : ι // i≠e}) : range (F i.val)⊆R := fun z hz => Or.inl (mem_iUnion.mpr ⟨i,hz⟩)
  have hnot (i : {i : ι // i≠e}) : q∉range (F i.val) := by
    rintro ⟨t,ht⟩
    rcases ((hF i.property).1 t m ht).2 with h|h
    · exact hm₀.ne' h
    · exact hm₁.ne h
  have hRS : R⊆S := by
    rintro z (hz|hz)
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
      exact ⟨mem_iUnion.mpr ⟨i.val,hzi⟩,fun he => hnot i (he ▸ hzi)⟩
    · rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hz : z=F e 0 ∨ z=F e 1) with rfl|rfl
      · exact ⟨mem_iUnion.mpr ⟨e,mem_range_self 0⟩,fun he => hm₀.ne ((F e).injective he)⟩
      · exact ⟨mem_iUnion.mpr ⟨e,mem_range_self 1⟩,fun he => hm₁.ne ((F e).injective he).symm⟩
  apply isPreconnected_of_forall_constant
  intro f hf x hx y hy
  let C : ({i : ι // i≠e}⊕Bool) → Set ℂ := Sum.elim (fun i => range (F i.val))
    (fun b => if b then F e '' Icc m (1:I) else F e '' Icc (0:I) m)
  let l : ({i : ι // i≠e}⊕Bool) → Bool := Sum.elim (fun i => f (F i.val 0))
    (fun b => if b then f (F e 1) else f (F e 0))
  have hclosed : ∀ j,IsClosed (C j) := by
    rintro (i|b)
    · exact (F i.val).compact_range.isClosed
    · cases b <;> exact (isCompact_Icc.image (F e).continuous).isClosed
  have hcover : S⊆⋃ j,C j := by
    rintro z ⟨hz,hzq⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hz
    by_cases hi : i=e
    · subst i
      rcases le_total t m with ht|ht
      · exact mem_iUnion.mpr ⟨Sum.inr false,⟨t,⟨nonneg t,ht⟩,rfl⟩⟩
      · exact mem_iUnion.mpr ⟨Sum.inr true,⟨t,⟨ht,le_one t⟩,rfl⟩⟩
    · exact mem_iUnion.mpr ⟨Sum.inl ⟨i,hi⟩,mem_range_self t⟩
  have hne : ∀ j,(S∩C j).Nonempty := by
    rintro (i|b)
    · exact ⟨F i.val 0,hRS (hRi i (mem_range_self 0)),mem_range_self 0⟩
    · cases b
      · exact ⟨F e 0,hRS hR₀,⟨0,⟨le_rfl,hm₀.le⟩,rfl⟩⟩
      · exact ⟨F e 1,hRS hR₁,⟨1,⟨hm₁.le,le_rfl⟩,rfl⟩⟩
  have hlabel (i : {i : ι // i≠e}) {z : ℂ} (hz : z∈C (Sum.inl i)) :
      f z=l (Sum.inl i) :=
    (isPreconnected_range (F i.val).continuous).constant (hf.mono (hRi i)) hz (mem_range_self 0)
  have holdnew (i : {i : ι // i≠e}) (b : Bool) {z : ℂ}
      (hzi : z∈C (Sum.inl i)) (hzb : z∈C (Sum.inr b)) :
      l (Sum.inl i)=l (Sum.inr b) := by
    obtain ⟨s,rfl⟩ := hzi
    cases b
    · obtain ⟨t,ht,he⟩ := hzb
      have ht₀ : t=0 := ((hF i.property).1 s t he.symm).2.resolve_right
        (fun h => hm₁.not_ge (h ▸ ht.2))
      have hz : F i.val s=F e 0 := ht₀ ▸ he.symm
      exact (hlabel i (mem_range_self s)).symm.trans (congrArg f hz)
    · obtain ⟨t,ht,he⟩ := hzb
      have ht₁ : t=1 := ((hF i.property).1 s t he.symm).2.resolve_left
        (fun h => hm₀.not_ge (h ▸ ht.1))
      have hz : F i.val s=F e 1 := ht₁ ▸ he.symm
      exact (hlabel i (mem_range_self s)).symm.trans (congrArg f hz)
  have hall : ∀ i j,l i=l j := by
    apply CannonClosedCover.labels_constant (hK q) C hclosed hcover hne l
    intro z hz i hzi j hzj
    rcases i with i|b <;> rcases j with j|c
    · exact (hlabel i hzi).symm.trans (hlabel j hzj)
    · exact holdnew i c hzi hzj
    · exact (holdnew j b hzj hzi).symm
    · cases b <;> cases c
      · rfl
      · obtain ⟨s,hs,rfl⟩ := hzi
        obtain ⟨t,ht,he⟩ := hzj
        have hts := (F e).injective he
        have hsm : s=m := le_antisymm hs.2 (hts ▸ ht.1)
        exact (hz.2 (congrArg (F e) hsm)).elim
      · obtain ⟨s,hs,rfl⟩ := hzi
        obtain ⟨t,ht,he⟩ := hzj
        have hts := (F e).injective he
        have hsm : s=m := le_antisymm (hts ▸ ht.2) hs.1
        exact (hz.2 (congrArg (F e) hsm)).elim
      · rfl
  have hvalue {z : ℂ} (hz : z∈R) : f z=l (Sum.inr false) := by
    rcases hz with hz|hz
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
      exact (hlabel i hzi).trans (hall _ _)
    · rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hz : z=F e 0 ∨ z=F e 1) with rfl|rfl
      · rfl
      · exact hall (Sum.inr true) _
  exact (hvalue hx).trans (hvalue hy).symm
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Finite ι]
theorem edge_on_tame_cycle (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ q∈Q,segment ℝ q.1 q.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (e : ι) :
    ∃ b : Arc ℂ,b 0=F e 0 ∧ b 1=F e 1 ∧
      range b⊆⋃ i,range (F i) ∧ FiniteSupport (range b) ∧
      ∀ s t,F e s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  classical
  let R : Set ℂ := (⋃ i : {i : ι // i≠e},range (F i.val))∪{F e 0,F e 1}
  have hR : IsPreconnected R := edge_interior_complement_preconnected F hF e hK
  obtain ⟨P,hP⟩ := finite_graph_exact_segments (fun i : {i : ι // i≠e} => F i.val) Q (fun i => hQ i.val)
  let T := P∪{(F e 0,F e 0),(F e 1,F e 1)}
  have hT : R=⋃ p∈T,segment ℝ p.1 p.2 := by
    rw [finite_segment_union,←hP]
    apply congrArg (fun S : Set ℂ => (⋃ i : {i : ι // i≠e},range (F i.val))∪S)
    ext z
    constructor
    · intro hz
      rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hz : z=F e 0 ∨ z=F e 1) with rfl|rfl
      · exact mem_iUnion₂.mpr ⟨(F e 0,F e 0),Finset.mem_insert_self ..,left_mem_segment ..⟩
      · exact mem_iUnion₂.mpr ⟨(F e 1,F e 1),Finset.mem_insert_of_mem (Finset.mem_singleton_self _),left_mem_segment ..⟩
    · intro hz
      obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact Or.inl (by simpa only [segment_same,mem_singleton_iff] using hz)
      · have hp' := Finset.mem_singleton.mp hp
        subst p
        exact Or.inr (by simpa only [segment_same,mem_singleton_iff] using hz)
  obtain ⟨b,hb₀,hb₁,hbT,hbS⟩ := preconnected_finite_segments_arc T (hT ▸ hR)
    (hT ▸ (show F e 0∈R from Or.inr (by simp)))
    (hT ▸ (show F e 1∈R from Or.inr (by simp))) (F e).endpoints_ne
  have hbR : range b⊆R := by rwa [←hT] at hbT
  have hRK : R⊆⋃ i,range (F i) := by
    rintro z (hz|hz)
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i.val,hzi⟩
    · rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hz : z=F e 0 ∨ z=F e 1) with rfl|rfl
      · exact mem_iUnion.mpr ⟨e,mem_range_self 0⟩
      · exact mem_iUnion.mpr ⟨e,mem_range_self 1⟩
  refine ⟨b,hb₀,hb₁,hbR.trans hRK,hbS,?_⟩
  intro s t he
  have hs : s=0 ∨ s=1 := by
    have hbs : F e s∈R := he.symm ▸ hbR (mem_range_self t)
    rcases hbs with hbs|hbs
    · obtain ⟨i,u,hu⟩ := mem_iUnion.mp hbs
      exact ((hF i.property).1 u s hu).2
    · rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hbs : F e s=F e 0 ∨ F e s=F e 1) with h|h
      · exact Or.inl ((F e).injective h)
      · exact Or.inr ((F e).injective h)
  refine ⟨hs,?_⟩
  rcases hs with rfl|rfl
  · exact Or.inl (b.injective (he.symm.trans hb₀.symm))
  · exact Or.inr (b.injective (he.symm.trans hb₁.symm))
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.FlatChartBoundaryPatch ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonFaceIncidence
open Set Topology Metric
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
theorem flat_chart_boundary_patch {V W : Set X} {π : V → D} (hπ : Continuous π)
    (H : (ℝ × ℝ) ≃ₜ X) (hW : IsOpen W) (h₀ : H (0,0)∈W)
    (hflat : ∀ z∈W, z∈V ↔ (H.symm z).2≠0)
    {d : D} (hd : d∈incident V π (H (0,0))) :
    ∃ U B : Set X, IsOpen U ∧ H (0,0)∈U ∧ U⊆W ∧
      IsConnected B ∧ B⊆W∩region V π d ∧ U∩Vᶜ⊆closure B := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((hW.preimage H.continuous).mem_nhds h₀)
  let C := openBox r
  let U := H '' C
  have hCU : C⊆H ⁻¹' W := by rw [show C=openBox r from rfl,openBox_eq_ball]; exact hball
  have hUW : U⊆W := by rintro _ ⟨p,hp,rfl⟩; exact hCU hp
  have hU : IsOpen U := H.isOpenMap C (by rw [show C=openBox r from rfl,openBox_eq_ball]; exact isOpen_ball)
  have h₀U : H (0,0)∈U := ⟨(0,0),by rw [show C=openBox r from rfl,openBox_eq_ball]; exact mem_ball_self hr,rfl⟩
  let S : Bool → Set X := fun b => H '' halfBox r b
  have hSc (b : Bool) : IsConnected (S b) :=
    (halfBox_connected hr b).image H H.continuous.continuousOn
  have hcover : U∩V=⋃ b, S b := by
    ext x
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hpV⟩
      have hp₂ : p.2≠0 := by simpa using (hflat (H p) (hCU hp)).mp hpV
      rcases lt_or_gt_of_ne hp₂ with hl|hr'
      · exact mem_iUnion.mpr ⟨false,⟨p,⟨hp.1,hp.2.1,hl⟩,rfl⟩⟩
      · exact mem_iUnion.mpr ⟨true,⟨p,⟨hp.1,hr',hp.2.2⟩,rfl⟩⟩
    · intro hx
      obtain ⟨b,p,hp,rfl⟩ := mem_iUnion.mp hx
      have hpC : p∈C := by
        cases b
        · exact ⟨hp.1,hp.2.1,hp.2.2.trans hr⟩
        · exact ⟨hp.1,(neg_neg_of_pos hr).trans hp.2.1,hp.2.2⟩
      refine ⟨⟨p,hpC,rfl⟩,(hflat (H p) (hCU hpC)).mpr ?_⟩
      simp only [H.symm_apply_apply]
      cases b
      · exact hp.2.2.ne
      · exact hp.2.1.ne'
  have hclose (b : Bool) : U∩Vᶜ⊆closure (S b) := by
    rintro x ⟨⟨p,hp,hpx⟩,hxV⟩
    subst x
    have hp₂ : p.2=0 := by
      by_contra h
      apply hxV
      apply (hflat (H p) (hCU hp)).mpr
      simpa using h
    rw [show S b=H '' halfBox r b from rfl,←H.image_closure]
    exact ⟨p,halfBox_closure hr hp hp₂ b,rfl⟩
  obtain ⟨labels,hsub,hlabels⟩ := sector_incidence hU inter_subset_left hπ S hSc hcover hclose
  have hnv : H (0,0)∉V := by
    intro h
    have hh := (hflat _ h₀).mp h
    simp at hh
  have hh := hlabels (H (0,0)) ⟨h₀U,hnv⟩
  obtain ⟨b,hb⟩ := hh ▸ hd
  refine ⟨U,S b,hU,h₀U,hUW,hSc b,?_,hclose b⟩
  intro z hz
  refine ⟨hUW ?_,hb ▸ hsub b hz⟩
  exact (hcover.symm ▸ mem_iUnion_of_mem b hz).1
end CannonFaceIncidence
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.NoncutCycleFreeRegion ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
theorem noncut_cycle_free_region {K : Set ℂ}
    (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃ q∈Q,segment ℝ q.1 q.2)
    (hb : range b⊆⋃ q∈Q,segment ℝ q.1 q.2)
    (hK : IsConnected (K\{a 1}))
    (hCK : (range a∪range b)\{a 1}⊆Kᶜ) :
    ∃ d : ConnectedComponents ((range a∪range b)ᶜ : Set ℂ),
      (∀ z∈range a∪range b,d∈incident _ ConnectedComponents.mk z) ∧
      closure (region _ ConnectedComponents.mk d)\{a 1}⊆connectedComponentIn Kᶜ (a 0) := by
  let C : Set ℂ := range a∪range b
  have hC : IsClosed C := a.compact_range.isClosed.union b.compact_range.isClosed
  let _ : LocallyConnectedSpace (Cᶜ : Set ℂ) := hC.isOpen_compl.locallyConnectedSpace
  have hqC : a 1∈C := Or.inl (mem_range_self 1)
  obtain ⟨l,hl⟩ := tame_pair_jordan a b hab₀ hab₁ hc Q ha hb
  have hKC : K\{a 1}⊆Cᶜ := by
    intro z hz hzC
    exact hCK ⟨hzC,hz.2⟩ hz.1
  obtain ⟨d,hd⟩ := label_on_connected ConnectedComponents.continuous_coe hK hKC
  let i := l.symm d
  let e := l (!i)
  let R := region Cᶜ ConnectedComponents.mk e
  have hRconn : IsConnected R := component_region_connected _ _
  have hRi : R⊆Kᶜ := by
    intro z hz hzK
    have hzq : z≠a 1 := fun h => (region_subset _ _ _ hz) (h.symm ▸ hqC)
    obtain ⟨_,he⟩ := hd ⟨hzK,hzq⟩
    obtain ⟨_,he'⟩ := hz
    have hh : (!i)=i := l.injective (he'.symm.trans (he.trans (l.apply_symm_apply d).symm))
    cases i <;> simp at hh
  have hRcl : closure R=R∪C := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzC : z∈C
      · exact Or.inr hzC
      · exact Or.inl (closure_region_inside hC.isOpen_compl ConnectedComponents.continuous_coe hz hzC)
    · apply union_subset subset_closure
      intro z hz
      change e∈incident _ ConnectedComponents.mk z
      rw [hl z hz]
      exact mem_range_self (!i)
  have hRnoq : R⊆closure R\{a 1} := by
    intro z hz
    exact ⟨subset_closure hz,fun he => (region_subset _ _ _ hz) (he.symm ▸ hqC)⟩
  have hpre : IsPreconnected (closure R\{a 1}) :=
    hRconn.isPreconnected.subset_closure hRnoq sdiff_subset
  have hsub : closure R\{a 1}⊆Kᶜ := by
    rintro z ⟨hz,hzq⟩
    rw [hRcl] at hz
    exact hz.elim (fun h => hRi h) (fun h => hCK ⟨h,hzq⟩)
  have hxcl : a 0∈closure R\{a 1} := by
    rw [hRcl]
    exact ⟨Or.inr (Or.inl (mem_range_self 0)),a.endpoints_ne⟩
  refine ⟨e,?_,hpre.subset_connectedComponentIn hxcl hsub⟩
  intro z hz
  rw [hl z hz]
  exact mem_range_self (!i)
end CannonEmbeddedArc.Arc
namespace CannonSegmentCones
open Set Metric Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma local_component_radial {K : Set E} {q : E} {r : ℝ}
    (hstable : RadialStable K q r) {a z : E}
    (hz : z∈connectedComponentIn (ball q r\K) a) {t : ℝ} (ht : 0<t) (ht₁ : t≤1) :
    q+t • (z-q)∈connectedComponentIn (ball q r\K) a := by
  let S : Set E := (fun u : ℝ => q+u • (z-q)) '' Ioc 0 1
  have hzV := connectedComponentIn_subset (ball q r\K) a hz
  have hS : IsPreconnected S := isPreconnected_Ioc.image _ (by fun_prop)
  have hSV : S⊆ball q r\K := by
    rintro w ⟨u,hu,rfl⟩
    exact ⟨radial_mem_ball hzV.1 hu.1.le hu.2,fun h => hzV.2 ((hstable z hzV.1 u hu.1 hu.2).mp h)⟩
  have hzS : z∈S := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp⟩
  have hSC := hS.subset_connectedComponentIn hzS hSV
  have he := connectedComponentIn_eq hz
  rw [←he] at hSC
  exact hSC ⟨t,⟨ht,ht₁⟩,rfl⟩
end CannonSegmentCones
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPolygonal CannonFaceIncidence CannonSegmentCones
theorem noncut_radial_germs_join (P : Finset (ℂ × ℂ)) {q a x : ℂ}
    (hqK : q∈⋃ p∈P,segment ℝ p.1 p.2)
    (hK : IsConnected ((⋃ p∈P,segment ℝ p.1 p.2)\{q}))
    (hx : x∈connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (C : Fin 2 → Set ℂ) (hC : ∀ i,IsOpen (C i)) (hqC : ∀ i,q∈closure (C i))
    (hCU : ∀ i,C i⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a)
    (hrad : ∀ i,∀ z∈C i,∀ t : ℝ,0<t → t≤1 → q+t • (z-q)∈C i)
    {r : ℝ} (hr : 0<r) :
    ∃ B : Set ℂ,IsConnected B ∧
      B⊆connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a∩ball q r ∧
      ∀ i,(B∩C i).Nonempty := by
  classical
  let K : Set ℂ := ⋃ p∈P,segment ℝ p.1 p.2
  let U := connectedComponentIn Kᶜ a
  obtain ⟨F,hF,h₀,h₁,hS,hFU,hgerm⟩ := finite_prescribed_star P hx 2 (fun _ => q) C
    (fun _ => hqK) hC hqC hCU hrad
  let b := F 0
  let c := F 1
  have hbc₀ : b 0=c 0 := (h₀ 0).trans (h₀ 1).symm
  have hbc₁ : b 1=c 1 := (h₁ 0).trans (h₁ 1).symm
  have hbc : ∀ s t,b s=c t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := hF (by decide : (0:Fin 2)≠1)
  obtain ⟨Q,hQ⟩ := (hS 0).union (hS 1)
  have hbQ : range b⊆⋃ p∈Q,segment ℝ p.1 p.2 := fun z hz => hQ (Or.inl hz)
  have hcQ : range c⊆⋃ p∈Q,segment ℝ p.1 p.2 := fun z hz => hQ (Or.inr hz)
  have hFnot (i : Fin 2) {t : I} (ht : t≠1) : F i t∈U := by
    by_cases ht₀ : t=0
    · simpa only [ht₀,h₀] using hx
    · exact hFU i ⟨t,⟨lt_of_le_of_ne (nonneg t) (Ne.symm ht₀),
        lt_of_le_of_ne (le_one t) ht⟩,rfl⟩
  have hCK : (range b∪range c)\{b 1}⊆Kᶜ := by
    rintro z ⟨hz,hzq⟩
    rcases hz with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact connectedComponentIn_subset Kᶜ a (hFnot 0 (fun he => hzq (congrArg b he)))
    · exact connectedComponentIn_subset Kᶜ a (hFnot 1 (fun he => hzq ((congrArg c he).trans hbc₁.symm)))
  have hconn : IsConnected (K\{b 1}) := by simpa only [b,h₁] using hK
  obtain ⟨d,hd,hfree⟩ := noncut_cycle_free_region b c hbc₀ hbc₁ hbc Q hbQ hcQ hconn hCK
  have hBU : closure (region _ ConnectedComponents.mk d)\{q}⊆U := by
    have he : connectedComponentIn Kᶜ (b 0)=U := by
      rw [show b 0=x from h₀ 0]
      exact (connectedComponentIn_eq hx).symm
    simpa only [show b 1=q from h₁ 0,he] using hfree
  let L : Set ℂ := range b∪range c
  have hL : IsClosed L := b.compact_range.isClosed.union c.compact_range.isClosed
  let _ : LocallyConnectedSpace (Lᶜ : Set ℂ) := hL.isOpen_compl.locallyConnectedSpace
  obtain ⟨H,W,hW,hqW,hH,hflat⟩ := pair_flat_at_left b c hbc₀ hbc₁ hbc Q hbQ hcQ 1
  have hHq : H (0,0)=q := hH.trans (h₁ 0)
  have hqW' : q∈W∩ball q r := ⟨(h₁ 0) ▸ hqW,mem_ball_self hr⟩
  have hflat' : ∀ z∈W∩ball q r,z∈Lᶜ ↔ (H.symm z).2≠0 := by
    intro z hz
    rw [mem_compl_iff,hflat z hz.1]
    have hh : z∈H '' CannonPlanarCorner.horizontal ↔ (H.symm z).2=0 := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa only [H.symm_apply_apply,CannonPlanarCorner.horizontal,mem_ofPred_eq] using hy
      · intro hy
        exact ⟨H.symm z,hy,H.apply_symm_apply z⟩
    rw [hh]
  obtain ⟨V,B,hV,hqV,hVW,hB,hBW,hBcl⟩ := flat_chart_boundary_patch
    ConnectedComponents.continuous_coe H (hW.inter isOpen_ball) (hHq.symm ▸ hqW') hflat'
    (d:=d) (by rw [hHq]; exact hd q (Or.inl ⟨1,h₁ 0⟩))
  have hqV' : q∈V := hHq ▸ hqV
  have hBV : B⊆U∩ball q r := by
    intro z hz
    have hh := hBW hz
    refine ⟨hBU ⟨subset_closure hh.2,?_⟩,hh.1.2⟩
    intro he
    exact (region_subset _ _ _ hh.2) (he.symm ▸ Or.inl ⟨1,h₁ 0⟩)
  refine ⟨B,hB,hBV,?_⟩
  intro i
  obtain ⟨ε,hε,hεg⟩ := hgerm i
  let N := V∩ball q ε
  have hN : IsOpen N := hV.inter isOpen_ball
  have hqN : q∈N := ⟨hqV',mem_ball_self hε⟩
  obtain ⟨t,ht,htN⟩ := (dense_compl_singleton (1:I)).exists_mem_open
    ((F i).continuous.isOpen_preimage N hN) ⟨1,by change F i 1∈N; rw [h₁]; exact hqN⟩
  have htq : F i t≠q := fun he => ht ((F i).injective (he.trans (h₁ i).symm))
  have htC : F i t∈C i := (hεg ⟨mem_range_self t,htN.2⟩).resolve_left htq
  have htL : F i t∈L := by
    fin_cases i
    · exact Or.inl (mem_range_self t)
    · exact Or.inr (mem_range_self t)
  have htcl : F i t∈closure B := hBcl ⟨htN.1,by simpa only [compl_compl] using htL⟩
  obtain ⟨z,hzC,hzB⟩ := (mem_closure_iff_nhds.mp htcl) (C i) ((hC i).mem_nhds htC)
  exact ⟨z,hzB,hzC⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonPolygonal CannonFaceIncidence CannonSegmentCones
theorem noncut_face_ball_preconnected (P : Finset (ℂ × ℂ)) {q : ℂ}
    (hqK : q∈⋃ p∈P,segment ℝ p.1 p.2)
    (hK : IsConnected ((⋃ p∈P,segment ℝ p.1 p.2)\{q}))
    {r : ℝ} (hr : 0<r) (hstable : RadialStable (⋃ p∈P,segment ℝ p.1 p.2) q r) :
    ∀ a : ℂ,IsPreconnected
      (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a∩ball q r) := by
  classical
  let K : Set ℂ := ⋃ p∈P,segment ℝ p.1 p.2
  have hKclosed : IsClosed K := isClosed_biUnion_finset fun p _ => segment_closed p.1 p.2
  let V := ball q r\K
  have hV : IsOpen V := isOpen_ball.sdiff hKclosed
  intro a
  let U := connectedComponentIn Kᶜ a
  by_cases hne : (U∩ball q r).Nonempty
  · obtain ⟨x,hxU,hxr⟩ := hne
    have hxV : x∈V := ⟨hxr,connectedComponentIn_subset Kᶜ a hxU⟩
    have hsub {z : ℂ} (hz : z∈U∩ball q r) : connectedComponentIn V z⊆U∩ball q r := by
      have hzV : z∈V := ⟨hz.2,connectedComponentIn_subset Kᶜ a hz.1⟩
      have h := (isPreconnected_connectedComponentIn (F:=V) (x:=z)).subset_connectedComponentIn
        (mem_connectedComponentIn hzV) (fun w hw => (connectedComponentIn_subset V z hw).2)
      have he : U=connectedComponentIn Kᶜ z := connectedComponentIn_eq hz.1
      change connectedComponentIn V z⊆connectedComponentIn Kᶜ z at h
      rw [←he] at h
      exact fun w hw => ⟨h hw,(connectedComponentIn_subset V z hw).1⟩
    have heq : U∩ball q r=connectedComponentIn V x := by
      apply Subset.antisymm ?_ (hsub ⟨hxU,hxr⟩)
      intro y hy
      let Z : Fin 2 → ℂ := ![x,y]
      have hZ : ∀ i,Z i∈U∩ball q r := by
        intro i
        fin_cases i
        · exact ⟨hxU,hxr⟩
        · exact hy
      let C : Fin 2 → Set ℂ := fun i => connectedComponentIn V (Z i)
      have hZV (i : Fin 2) : Z i∈V := ⟨(hZ i).2,connectedComponentIn_subset Kᶜ a (hZ i).1⟩
      have hCopen (i : Fin 2) : IsOpen (C i) := hV.connectedComponentIn
      have hCrad (i : Fin 2) : ∀ z∈C i,∀ t : ℝ,0<t → t≤1 → q+t • (z-q)∈C i :=
        fun _ hz _ ht ht₁ => local_component_radial hstable hz ht ht₁
      have hCcl (i : Fin 2) : q∈closure (C i) := CannonSectors.radial_vertex_closure
        ⟨Z i,mem_connectedComponentIn (hZV i)⟩ (hCrad i)
      have hCU (i : Fin 2) : C i⊆U := (hsub (hZ i)).trans inter_subset_left
      obtain ⟨B,hB,hBV,hBC⟩ := noncut_radial_germs_join P hqK hK hxU C hCopen hCcl hCU hCrad hr
      obtain ⟨z,hzB,hzC⟩ := hBC 0
      have hBV' : B⊆V := fun w hw => ⟨(hBV hw).2,connectedComponentIn_subset Kᶜ a (hBV hw).1⟩
      have hBC₀ := hB.isPreconnected.subset_connectedComponentIn hzB hBV'
      have he₀ : C 0=connectedComponentIn V z := connectedComponentIn_eq hzC
      rw [←he₀] at hBC₀
      obtain ⟨w,hwB,hwC⟩ := hBC 1
      have he₁ : C 1=connectedComponentIn V w := connectedComponentIn_eq hwC
      have he₂ : C 0=connectedComponentIn V w := connectedComponentIn_eq (hBC₀ hwB)
      have hyC : y∈C 1 := mem_connectedComponentIn (hZV 1)
      rw [he₁,←he₂] at hyC
      exact hyC
    rw [heq]
    exact isPreconnected_connectedComponentIn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty
theorem noncut_locally_connected_faces (P : Finset (ℂ × ℂ)) {q : ℂ}
    (hqK : q∈⋃ p∈P,segment ℝ p.1 p.2)
    (hK : IsConnected ((⋃ p∈P,segment ℝ p.1 p.2)\{q})) :
    ∃ r>0,∀ s : ℝ,0<s → s≤r → ∀ a : ℂ,IsPreconnected
      (connectedComponentIn (⋃ p∈P,segment ℝ p.1 p.2)ᶜ a∩ball q s) := by
  obtain ⟨r,hr,hstable⟩ := finite_segments_radial_stable P q
  exact ⟨r,hr,fun _ hs hsr => noncut_face_ball_preconnected P hqK hK hs (hstable.mono_radius hsr)⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Spans ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonCircleBoundary
variable {ι : Type*} [Finite ι]
lemma tame_incident_segment (a : Arc ℂ) (P : Finset (ℂ × ℂ))
    (ha : range a⊆⋃ p∈P,segment ℝ p.1 p.2) {q : ℂ} (hq : q=a 0 ∨ q=a 1) :
    ∃ p : ℂ,p≠q ∧ segment ℝ q p⊆range a := by
  have first (a : Arc ℂ) (ha : range a⊆⋃ p∈P,segment ℝ p.1 p.2) :
      ∃ p : ℂ,p≠a 0 ∧ segment ℝ (a 0) p⊆range a := by
    obtain ⟨t,ht,he⟩ := tame_initial_interval a P ha
    exact ⟨a t,a.injective.ne ht.ne',he ▸ image_subset_range _ _⟩
  rcases hq with rfl|rfl
  · exact first a ha
  · simpa only [reverse_zero,reverse_range] using first a.reverse (by simpa only [reverse_range] using ha)
lemma radial_mem_segment {q p : ℂ} (hp : p≠q) {s : ℝ}
    (hs : 0 ≤ s) (hsp : s ≤ ‖p-q‖) :
    q+s • (radialDirection q ⟨p,hp⟩:ℂ)∈segment ℝ q p := by
  have hn : 0<‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  rw [segment_eq_image']
  refine ⟨s/‖p-q‖,⟨div_nonneg hs hn.le,(div_le_one hn).mpr hsp⟩,?_⟩
  simp only [radialDirection,smul_smul,div_eq_mul_inv]
theorem noncut_face_degree_two (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    {q : ℂ} (hq : Vertex F q)
    (hK : IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F)
    (e : Fin 3 → ι) (he : Function.Injective e)
    (heq : ∀ k,q∈range (F (e k)))
    (heface : ∀ k,e k∈regionEdges F ConnectedComponents.mk d) : False := by
  classical
  let K : Set ℂ := ⋃ i,range (F i)
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have hqK : q∈K := vertex_mem_support F hq
  have hep (k : Fin 3) : q=F (e k) 0 ∨ q=F (e k) 1 := by
    obtain ⟨t,ht⟩ := heq k
    have hh := vertex_parameter F hF (e k) (ht.symm ▸ hq)
    exact hh.elim (fun h => Or.inl (h ▸ ht.symm)) (fun h => Or.inr (h ▸ ht.symm))
  choose p hp hps using fun k => tame_incident_segment (F (e k)) P (hP (e k)) (hep k)
  let u : Fin 3 → UnitCircle := fun k => radialDirection q ⟨p k,hp k⟩
  have hn (k : Fin 3) : 0<‖p k-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp k))
  have hui : Function.Injective u := by
    intro i j hij
    by_contra hne
    let s := min ‖p i-q‖ ‖p j-q‖/2
    have hs : 0<s := half_pos (lt_min (hn i) (hn j))
    have hsi : s≤‖p i-q‖ := (half_le_self (le_of_lt (lt_min (hn i) (hn j)))).trans (min_le_left _ _)
    have hsj : s≤‖p j-q‖ := (half_le_self (le_of_lt (lt_min (hn i) (hn j)))).trans (min_le_right _ _)
    have hz₁ : q+s • (u i:ℂ)∈range (F (e i)) := hps i (radial_mem_segment (hp i) hs.le hsi)
    have hz₂ : q+s • (u i:ℂ)∈range (F (e j)) := by
      rw [hij]
      exact hps j (radial_mem_segment (hp j) hs.le hsj)
    exact radial_ne q (u i) hs ((hF (he.ne hne)).2 ⟨hz₁,hz₂⟩ ⟨heq i,heq j⟩)
  obtain ⟨Q,hQ⟩ := finite_graph_exact_segments F P hP
  have hKc : IsConnected (K\{q}) := by
    obtain ⟨z,hz,-,hzq⟩ := graph_no_isolated F hqK isOpen_univ (mem_univ _)
    exact ⟨⟨z,hz,hzq⟩,hK⟩
  have hqQ : q∈⋃ p∈Q,segment ℝ p.1 p.2 := by rw [←hQ]; exact hqK
  have hKQ : IsConnected ((⋃ p∈Q,segment ℝ p.1 p.2)\{q}) := by rw [←hQ]; exact hKc
  obtain ⟨R,hR,hlocal⟩ := noncut_locally_connected_faces Q hqQ hKQ
  let r := min R (min ‖p 0-q‖ (min ‖p 1-q‖ ‖p 2-q‖))
  have hr : 0<r := lt_min hR (lt_min (hn 0) (lt_min (hn 1) (hn 2)))
  have hrR : r≤R := min_le_left _ _
  have hrp (k : Fin 3) : r≤‖p k-q‖ := by
    have hh := min_le_right R (min ‖p 0-q‖ (min ‖p 1-q‖ ‖p 2-q‖))
    fin_cases k
    · exact hh.trans (min_le_left _ _)
    · exact hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  let U := face F d∩ball q r
  have hU : IsPreconnected U := by
    obtain ⟨a,ha⟩ := ConnectedComponents.surjective_coe d
    have hh := hlocal r hr hrR a.val
    rw [←hQ] at hh
    simpa only [U,face,←ha,component_region_eq] using hh
  have hUball : U⊆ball q r\{q} := by
    intro z hz
    exact ⟨hz.2,fun heq => hz.1.1 (heq ▸ hqK)⟩
  apply radial_face_degree_two hU hUball u ?_ ?_ hui
  · intro k s hs hsr hz
    exact hz.1.1 (mem_iUnion.mpr ⟨e k,hps k (radial_mem_segment (hp k) hs.le (hsr.le.trans (hrp k)))⟩)
  · intro k
    have hs : 0<r/2 := half_pos hr
    have hsr : r/2<r := half_lt_self hr
    let z := q+(r/2) • (u k:ℂ)
    have hzr : z∈ball q r := by
      have hu : ‖(u k:ℂ)‖=1 := mem_sphere_zero_iff_norm.mp (u k).property
      simpa only [z,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos hs,hu,mul_one] using hsr
    have hzcl : z∈closure (face F d) :=
      region_edge_in_closure F hF P hP ConnectedComponents.continuous_coe (heface k)
        (hps k (radial_mem_segment (hp k) hs.le (hsr.le.trans (hrp k))))
    refine ⟨r/2,hs,?_⟩
    change z∈closure (face F d∩ball q r)
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hzr,hzcl⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
variable {ι : Type*} [Finite ι]
lemma cycle_edge_otherpoint (a b : Arc ℂ) (h₀ : b 0=a 0) (h₁ : b 1=a 1)
    (hc : ∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    {q : ℂ} (hq : q=a 0 ∨ q=a 1) {W : Set ℂ} (hW : IsOpen W) (hqW : q∈W) :
    ∃ z∈range b,z∈W ∧ z∉range a := by
  have first (t : I) (ht : q=b t) (hqt : t∈closure (Ioo (0:I) 1)) :
      ∃ z∈range b,z∈W ∧ z∉range a := by
    obtain ⟨s,hsW,hs⟩ := (mem_closure_iff_nhds.mp hqt) (b ⁻¹' W)
      ((hW.preimage b.continuous).mem_nhds (show b t∈W from ht ▸ hqW))
    refine ⟨b s,mem_range_self s,hsW,?_⟩
    rintro ⟨u,hu⟩
    exact ((hc u s hu).2).elim hs.1.ne' hs.2.ne
  rcases hq with h|h
  · apply first 0 (h.trans h₀.symm)
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  · apply first 1 (h.trans h₁.symm)
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
theorem noncut_face_second_edge (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (d : Faces F) {q : ℂ} (hq : Vertex F q) {e : ι}
    (he : e∈regionEdges F ConnectedComponents.mk d) (heq : q∈range (F e)) :
    ∃ j : ι,j≠e ∧ j∈regionEdges F ConnectedComponents.mk d ∧ q∈range (F j) := by
  classical
  let K : Set ℂ := ⋃ i,range (F i)
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let E := regionEdges F ConnectedComponents.mk d
  let B : Set ℂ := ⋃ i∈E,range (F i)
  let T : Set ℂ := ⋃ i∈E\{e},range (F i)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun _ => (F i).compact_range.isClosed
  by_contra hn
  push Not at hn
  have hqT : q∉T := by
    intro hh
    obtain ⟨j,hj,hqj⟩ := mem_iUnion₂.mp hh
    exact hn j hj.2 hj.1 hqj
  have hep : q=F e 0 ∨ q=F e 1 := by
    obtain ⟨t,ht⟩ := heq
    have hh := vertex_parameter F hF e (ht.symm ▸ hq)
    exact hh.elim (fun h => Or.inl (h ▸ ht.symm)) (fun h => Or.inr (h ▸ ht.symm))
  have hw : ∃ W : Set ℂ,IsOpen W ∧ q∈W ∧ W⊆Tᶜ ∧ IsConnected (W\range (F e)) := by
    rcases hep with h|h
    · exact h.symm ▸ tame_tip_connected_neighborhood (F e) P (hP e) hT.isOpen_compl (h ▸ hqT)
    · have hh := tame_tip_connected_neighborhood (F e).reverse P
        (by simpa only [reverse_range] using hP e) hT.isOpen_compl
        (by simpa only [reverse_zero] using h ▸ hqT)
      simpa only [reverse_range,reverse_zero,←h] using hh
  obtain ⟨W,hW,hqW,hWT,hconn⟩ := hw
  have hB (z : ℂ) (hz : z∈W\range (F e)) : z∉B := by
    intro hh
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hh
    by_cases hie : i=e
    · exact hz.2 (hie ▸ hzi)
    · exact hWT hz.1 (mem_iUnion₂.mpr ⟨i,⟨hi,hie⟩,hzi⟩)
  have hcl : closure (face F d)=face F d∪B :=
    tame_region_closure F hF P hP ConnectedComponents.continuous_coe d
  have hcover : W\range (F e)⊆face F d∪(closure (face F d))ᶜ := by
    intro z hz
    by_cases hzu : z∈face F d
    · exact Or.inl hzu
    · refine Or.inr ?_
      rw [hcl]
      exact fun h => h.elim hzu (hB z hz)
  have hdis : Disjoint (face F d) (closure (face F d))ᶜ :=
    disjoint_left.mpr (fun _ hu hcl => hcl (subset_closure hu))
  have hh := hconn.isPreconnected.subset_or_subset (face_open F d) isClosed_closure.isOpen_compl hdis hcover
  have hqcl : q∈closure (face F d) := region_edge_in_closure F hF P hP
    ConnectedComponents.continuous_coe he heq
  obtain ⟨x,hxW,hxU⟩ := (mem_closure_iff_nhds.mp hqcl) W (hW.mem_nhds hqW)
  have hx : x∈W\range (F e) := ⟨hxW,fun h => hxU.1 (mem_iUnion.mpr ⟨e,h⟩)⟩
  obtain ⟨b,hb₀,hb₁,hbK,-,hbc⟩ := edge_on_tame_cycle F hF P hP hK e
  obtain ⟨z,hzb,hzW,hza⟩ := cycle_edge_otherpoint (F e) b hb₀ hb₁ hbc hep hW hqW
  rcases hh with hh|hh
  · exact (hh ⟨hzW,hza⟩).1 (hbK hzb)
  · exact hh hx (subset_closure hxU)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
variable {ι : Type*}
public def Spans (a : Arc ℂ) (x y : ℂ) : Prop :=
  (a 0=x ∧ a 1=y) ∨ (a 1=x ∧ a 0=y)
lemma Spans.symm {a : Arc ℂ} {x y : ℂ} (h : Spans a x y) : Spans a y x := by
  rcases h with h|h
  · exact Or.inr h.symm
  · exact Or.inl h.symm
lemma Spans.mem_left {a : Arc ℂ} {x y : ℂ} (h : Spans a x y) : x∈range a := by
  rcases h with h|h
  · exact ⟨0,h.1⟩
  · exact ⟨1,h.1⟩
lemma Spans.mem_right {a : Arc ℂ} {x y : ℂ} (h : Spans a x y) : y∈range a := h.symm.mem_left
lemma Spans.ne {a : Arc ℂ} {x y : ℂ} (h : Spans a x y) : x≠y := by
  rcases h with h|h
  · exact h.1 ▸ h.2 ▸ a.endpoints_ne
  · exact h.1 ▸ h.2 ▸ a.endpoints_ne.symm
lemma Spans.vertex_left [Finite ι] {F : ι → Arc ℂ} {i : ι} {x y : ℂ} (h : Spans (F i) x y) : Vertex F x :=
  ⟨i,h.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)⟩
lemma Spans.vertex_right [Finite ι] {F : ι → Arc ℂ} {i : ι} {x y : ℂ} (h : Spans (F i) x y) : Vertex F y :=
  h.symm.vertex_left
lemma Spans.other_unique {a : Arc ℂ} {x y z : ℂ} (h : Spans a x y) (h' : Spans a x z) : y=z := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact h.2.symm.trans h'.2
  · exact (a.endpoints_ne (h.1.trans h'.1.symm)).elim
  · exact (a.endpoints_ne (h'.1.trans h.1.symm)).elim
  · exact h.2.symm.trans h'.2
lemma spans_edge_unique [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {i j : ι} {x y : ℂ}
    (hi : Spans (F i) x y) (hj : Spans (F j) x y) : i=j := by
  by_contra hn
  exact hi.ne ((hF hn).2 ⟨hi.mem_left,hj.mem_left⟩ ⟨hi.mem_right,hj.mem_right⟩)
lemma vertex_spans [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {q : ℂ}
    (hq : Vertex F q) {i : ι} (hi : q∈range (F i)) : ∃ z,Spans (F i) q z := by
  obtain ⟨t,ht⟩ := hi
  rcases vertex_parameter F hF i (ht.symm ▸ hq) with h|h
  · exact ⟨F i 1,Or.inl ⟨h ▸ ht,rfl⟩⟩
  · exact ⟨F i 0,Or.inr ⟨h ▸ ht,rfl⟩⟩
public abbrev GraphVertices (F : ι → Arc ℂ) := {z : ℂ // Vertex F z}
public instance graphVertices_finite [Finite ι] (F : ι → Arc ℂ) : Finite (GraphVertices F) := (finite_vertex_set F).to_subtype
public def edgeGraph (F : ι → Arc ℂ) (E : Set ι) : SimpleGraph (GraphVertices F) where
  Adj x y := ∃ i∈E,Spans (F i) x.val y.val
  symm := by constructor; rintro x y ⟨i,hi,h⟩; exact ⟨i,hi,h.symm⟩
  loopless := by constructor; rintro x ⟨i,_hi,h⟩; exact h.ne rfl
lemma face_edge_eq [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    {q : ℂ} (hq : Vertex F q)
    (hK : IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F)
    {i j k : ι} (hij : i≠j)
    (hi : i∈regionEdges F ConnectedComponents.mk d) (hj : j∈regionEdges F ConnectedComponents.mk d)
    (hk : k∈regionEdges F ConnectedComponents.mk d)
    (hqi : q∈range (F i)) (hqj : q∈range (F j)) (hqk : q∈range (F k)) : k=i ∨ k=j := by
  by_contra hn
  push Not at hn
  let es : Fin 3 → ι := ![i,j,k]
  have hes : Function.Injective es := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [es]
  exact noncut_face_degree_two F hF P hP hq hK d es hes
    (by intro a; fin_cases a <;> assumption)
    (by intro a; fin_cases a <;> assumption)
theorem facial_graph_isCycles [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F) :
    (edgeGraph F (regionEdges F ConnectedComponents.mk d)).IsCycles := by
  intro x ⟨y,i,hi,hiy⟩
  obtain ⟨j,hji,hj,hqj⟩ := noncut_face_second_edge F hF P hP hK d x.property hi hiy.mem_left
  obtain ⟨z,hjz⟩ := vertex_spans F hF x.property hqj
  let z' : GraphVertices F := ⟨z,hjz.vertex_right⟩
  have hyz : y≠z' := by
    intro h
    exact hji (spans_edge_unique F hF (show Spans (F j) x.val y.val from (congrArg Subtype.val h).symm ▸ hjz) hiy)
  apply Set.ncard_eq_two.mpr
  refine ⟨y,z',hyz,?_⟩
  ext w
  constructor
  · rintro ⟨k,hk,hkw⟩
    rcases face_edge_eq F hF P hP x.property (hK x.val) d hji.symm hi hj hk
      hiy.mem_left hqj hkw.mem_left with h|h
    · subst k
      exact Or.inl (Subtype.ext (hkw.other_unique hiy))
    · subst k
      exact Or.inr (Subtype.ext (hkw.other_unique hjz))
  · rintro (rfl|rfl)
    · exact ⟨i,hi,hiy⟩
    · exact ⟨j,hj,hjz⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
variable {ι : Type*}
public def edgeStart (F : ι → Arc ℂ) (i : ι) : GraphVertices F := ⟨F i 0,i,Or.inl rfl⟩
public def edgeEnd (F : ι → Arc ℂ) (i : ι) : GraphVertices F := ⟨F i 1,i,Or.inr rfl⟩
public def edgeKey (F : ι → Arc ℂ) (i : ι) : Sym2 (GraphVertices F) := s(edgeStart F i,edgeEnd F i)
lemma edgeKey_eq [Finite ι] (F : ι → Arc ℂ) (i : ι) (x y : GraphVertices F) :
    edgeKey F i=s(x,y) ↔ Spans (F i) x.val y.val := by
  simp only [edgeKey,Sym2.eq_iff,Subtype.ext_iff,edgeStart,edgeEnd,Spans]
  tauto
lemma edgeKey_injective [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) : Function.Injective (edgeKey F) := by
  intro i j hij
  exact spans_edge_unique F hF (show Spans (F i) (F i 0) (F i 1) from Or.inl ⟨rfl,rfl⟩)
    ((edgeKey_eq F j (edgeStart F i) (edgeEnd F i)).mp hij.symm)
public def walkCarrier (F : ι → Arc ℂ) {E : Set ι} {x y : GraphVertices F}
    (w : (edgeGraph F E).Walk x y) : Set ℂ := {z | ∃ i,edgeKey F i∈w.edges ∧ z∈range (F i)}
lemma walkCarrier_cons [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    {x y z : GraphVertices F} (h : (edgeGraph F E).Adj x y) (w : (edgeGraph F E).Walk y z)
    {i : ι} (hi : Spans (F i) x.val y.val) : walkCarrier F (w.cons h)=range (F i)∪walkCarrier F w := by
  have hk := (edgeKey_eq F i x y).mpr hi
  ext p
  simp only [walkCarrier,mem_ofPred_eq,SimpleGraph.Walk.edges_cons,List.mem_cons,mem_union]
  constructor
  · rintro ⟨j,(hj|hj),hp⟩
    · have he := edgeKey_injective F hF (hj.trans hk.symm)
      exact Or.inl (he ▸ hp)
    · exact Or.inr ⟨j,hj,hp⟩
  · rintro (hp|⟨j,hj,hp⟩)
    · exact ⟨i,Or.inl hk,hp⟩
    · exact ⟨j,Or.inr hj,hp⟩
lemma walkCarrier_vertex [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    {x y q : GraphVertices F} {w : (edgeGraph F E).Walk x y} (hq : q.val∈walkCarrier F w) : q∈w.support := by
  obtain ⟨i,hi,t,ht⟩ := hq
  rcases vertex_parameter F hF i (ht.symm ▸ q.property) with h|h
  · have he : edgeStart F i=q := Subtype.ext ((congrArg (F i) h).symm.trans ht)
    exact he ▸ w.fst_mem_support_of_mem_edges hi
  · have he : edgeEnd F i=q := Subtype.ext ((congrArg (F i) h).symm.trans ht)
    exact he ▸ w.snd_mem_support_of_mem_edges hi
lemma oriented_arc {a : Arc ℂ} {x y : ℂ} (h : Spans a x y) :
    ∃ b : Arc ℂ,b 0=x ∧ b 1=y ∧ range b=range a := by
  rcases h with h|h
  · exact ⟨a,h.1,h.2,rfl⟩
  · exact ⟨a.reverse,by simpa using h.1,by simpa using h.2,a.reverse_range⟩
theorem simple_walk_arc [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    {x y : GraphVertices F} (w : (edgeGraph F E).Walk x y) (hw : w.IsPath) (hne : x≠y) :
    ∃ a : Arc ℂ,a 0=x.val ∧ a 1=y.val ∧ range a=walkCarrier F w := by
  induction w with
  | nil => exact (hne rfl).elim
  | @cons x v y h w ih =>
    have hed : ∃ i∈E,Spans (F i) x.val v.val := h
    obtain ⟨i,_hi,hix⟩ := hed
    obtain ⟨a,ha₀,ha₁,ha⟩ := oriented_arc hix
    have hw' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw
    by_cases hvy : v=y
    · subst y
      have hn : w.Nil := SimpleGraph.Walk.isPath_iff_nil.mp hw'.1
      cases hn
      refine ⟨a,ha₀,ha₁,?_⟩
      rw [walkCarrier_cons F hF _ _ hix,ha]
      simp [walkCarrier]
    · obtain ⟨b,hb₀,hb₁,hb⟩ := ih hw'.1 hvy
      have hmeet : ∀ s t,a s=b t → s=1 ∧ t=0 := by
        intro s t he
        have hbs : b t∈walkCarrier F w := hb ▸ mem_range_self t
        obtain ⟨j,hj,u,hju⟩ := hbs
        have hji : j≠i := by
          intro hji
          subst j
          have hk := (edgeKey_eq F i x v).mpr hix
          exact hw'.2 (w.fst_mem_support_of_mem_edges (hk ▸ hj))
        obtain ⟨r,hr⟩ := ha ▸ (mem_range_self s : a s∈range a)
        have hrj : F i r=F j u := hr.trans (he.trans hju.symm)
        have hre := ((hF hji.symm).1 r u hrj).1
        have hax : a s=x.val ∨ a s=v.val := by
          rcases hre with rfl|rfl <;> rcases hix with hix|hix
          · exact Or.inl (hr.symm.trans hix.1)
          · exact Or.inr (hr.symm.trans hix.2)
          · exact Or.inr (hr.symm.trans hix.2)
          · exact Or.inl (hr.symm.trans hix.1)
        have hav : a s=v.val := hax.resolve_left (by
          intro hx
          apply hw'.2
          apply walkCarrier_vertex F hF (q:=x)
          exact (he.symm.trans hx) ▸ (hb ▸ mem_range_self t))
        exact ⟨a.injective (hav.trans ha₁.symm),b.injective (he.symm.trans (hav.trans hb₀.symm))⟩
      let pa : Path x.val v.val := a.path.cast ha₀.symm ha₁.symm
      let pb : Path v.val y.val := b.path.cast hb₀.symm hb₁.symm
      let c : Arc ℂ := ⟨(pa.trans pb).toContinuousMap,
        trans_injective pa pb a.injective b.injective hmeet⟩
      refine ⟨c,(pa.trans pb).source,(pa.trans pb).target,?_⟩
      change range (pa.trans pb)=_
      rw [Path.trans_range,walkCarrier_cons F hF _ _ hix]
      exact congrArg₂ (·∪·) ha hb
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
variable {ι : Type*}
lemma walkCarrier_subset [Finite ι] (F : ι → Arc ℂ) {E : Set ι} {x y : GraphVertices F}
    (w : (edgeGraph F E).Walk x y) : walkCarrier F w⊆⋃ i,range (F i) := by
  rintro z ⟨i,-,hi⟩
  exact mem_iUnion.mpr ⟨i,hi⟩
lemma cycle_saturated {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsCycles)
    {x : V} (p : G.Walk x x) (hp : p.IsCycle) {v w : V}
    (hv : v∈p.support) (hvw : G.Adj v w) : s(v,w)∈p.edges := by
  have hn : (G.neighborSet v).Nonempty := ⟨w,hvw⟩
  have he : G.neighborSet v=p.toSubgraph.neighborSet v := by
    apply (Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset v) ?_ (Set.toFinite _)).symm
    rw [hG hn,hp.ncard_neighborSet_toSubgraph_eq_two hv]
  apply SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp
  exact (show w∈p.toSubgraph.neighborSet v from he ▸ hvw)
theorem simple_cycle_arcs [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    {x : GraphVertices F} (p : (edgeGraph F E).Walk x x) (hp : p.IsCycle) :
    ∃ a b : Arc ℂ,a 0=b 0 ∧ a 1=b 1 ∧
      (∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      range a∪range b=walkCarrier F p := by
  cases p with
  | nil => exact (hp.not_nil (by simp)).elim
  | @cons x v x h p =>
    have hed : ∃ i∈E,Spans (F i) x.val v.val := h
    obtain ⟨i,_hi,hix⟩ := hed
    obtain ⟨a,ha₀,ha₁,ha⟩ := oriented_arc hix
    have hp' := (p.cons_isCycle_iff h).mp hp
    obtain ⟨c,hc₀,hc₁,hc⟩ := simple_walk_arc F hF p hp'.1 h.ne.symm
    let b := c.reverse
    have hb₀ : b 0=x.val := by simpa only [b,reverse_zero] using hc₁
    have hb₁ : b 1=v.val := by simpa only [b,reverse_one] using hc₀
    have hb : range b=walkCarrier F p := c.reverse_range.trans hc
    refine ⟨a,b,ha₀.trans hb₀.symm,ha₁.trans hb₁.symm,?_,?_⟩
    · intro s t he
      obtain ⟨j,hj,u,hju⟩ := (show b t∈walkCarrier F p from hb ▸ mem_range_self t)
      have hji : j≠i := by
        intro hji
        subst j
        exact hp'.2 ((edgeKey_eq F i x v).mpr hix ▸ hj)
      obtain ⟨r,hr⟩ := ha ▸ (mem_range_self s : a s∈range a)
      have hre := ((hF hji.symm).1 r u (hr.trans (he.trans hju.symm))).1
      have hav : a s=x.val ∨ a s=v.val := by
        rcases hre with rfl|rfl <;> rcases hix with hix|hix
        · exact Or.inl (hr.symm.trans hix.1)
        · exact Or.inr (hr.symm.trans hix.2)
        · exact Or.inr (hr.symm.trans hix.2)
        · exact Or.inl (hr.symm.trans hix.1)
      rcases hav with hx|hv
      · exact ⟨Or.inl (a.injective (hx.trans ha₀.symm)),Or.inl (b.injective (he.symm.trans (hx.trans hb₀.symm)))⟩
      · exact ⟨Or.inr (a.injective (hv.trans ha₁.symm)),Or.inr (b.injective (he.symm.trans (hv.trans hb₁.symm)))⟩
    · rw [ha,hb,walkCarrier_cons F hF h p hix]
theorem cycle_edges_isolated [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    (hG : (edgeGraph F E).IsCycles) {x : GraphVertices F}
    (p : (edgeGraph F E).Walk x x) (hp : p.IsCycle) :
    Disjoint (walkCarrier F p) (⋃ i∈{i∈E | edgeKey F i∉p.edges},range (F i)) := by
  apply disjoint_left.mpr
  intro z hz hzi
  obtain ⟨i,⟨hi,hip⟩,s,his⟩ := mem_iUnion₂.mp hzi
  obtain ⟨j,hjp,t,hjt⟩ := hz
  have hij : i≠j := by intro h; exact hip (h ▸ hjp)
  have hends := ((hF hij).1 s t (his.trans hjt.symm)).1
  have hv : Vertex F z := by
    refine ⟨i,?_⟩
    rcases hends with rfl|rfl
    · exact Or.inl his
    · exact Or.inr his
  let v : GraphVertices F := ⟨z,hv⟩
  have hvp : v∈p.support := walkCarrier_vertex F hF ⟨j,hjp,t,hjt⟩
  obtain ⟨w,hw⟩ := vertex_spans F hF hv ⟨s,his⟩
  let w' : GraphVertices F := ⟨w,hw.vertex_right⟩
  have hed : (edgeGraph F E).Adj v w' := ⟨i,hi,hw⟩
  have hk := cycle_saturated hG p hp hvp hed
  exact hip ((edgeKey_eq F i v w').mpr hw ▸ hk)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal CannonSegmentCones
theorem pair_no_cut (a b : Arc ℂ) (h₀ : a 0=b 0) (h₁ : a 1=b 1)
    (hc : ∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) (q : ℂ) :
    IsConnected ((range a∪range b)\{q}) := by
  refine ⟨?_,?_⟩
  · by_cases h : a 0=q
    · exact ⟨a 1,Or.inl (mem_range_self 1),fun he => a.endpoints_ne (h.trans he.symm)⟩
    · exact ⟨a 0,Or.inl (mem_range_self 0),h⟩
  · apply isPreconnected_of_forall_constant
    intro f hf x hx y hy
    have hends (hs : a 0≠q) (ht : a 1≠q) : f (a 0)=f (a 1) := by
      by_cases hqa : q∈range a
      · have hqb : q∉range b := by
          obtain ⟨s,hsq⟩ := hqa
          rintro ⟨t,htq⟩
          rcases (hc s t (hsq.trans htq.symm)).1 with rfl|rfl
          · exact hs hsq
          · exact ht hsq
        rw [h₀,h₁]
        apply arc_label_interval b hf zero_le_one
        intro t ht
        exact ⟨Or.inr (mem_range_self t),fun h => hqb ⟨t,h⟩⟩
      · apply arc_label_interval a hf zero_le_one
        intro t ht
        exact ⟨Or.inl (mem_range_self t),fun h => hqa ⟨t,h⟩⟩
    have endpoint {z : ℂ} (hz : z∈(range a∪range b)\{q}) :
        ∃ w,w∈({a 0,a 1} : Set ℂ) ∧ w≠q ∧ f z=f w := by
      rcases hz.1 with ⟨t,rfl⟩|⟨t,rfl⟩
      · obtain ⟨e,he,heq,hf⟩ := arc_punctured_endpoint_label a (S:=range a∪range b) subset_union_left hf hz.2
        refine ⟨a e,?_,heq,hf⟩
        rcases he with rfl|rfl <;> simp
      · obtain ⟨e,he,heq,hf⟩ := arc_punctured_endpoint_label b (S:=range a∪range b) subset_union_right hf hz.2
        refine ⟨b e,?_,heq,hf⟩
        rcases he with rfl|rfl
        · simp [←h₀]
        · simp [←h₁]
    obtain ⟨u,hu,huq,hxu⟩ := endpoint hx
    obtain ⟨v,hv,hvq,hyv⟩ := endpoint hy
    rw [hxu,hyv]
    rcases hu with rfl|hu <;> rcases hv with rfl|hv
    · rfl
    · rw [mem_singleton_iff] at hv
      subst v
      exact hends huq hvq
    · rw [mem_singleton_iff] at hu
      subst u
      exact (hends hvq huq).symm
    · exact congrArg f (hu.trans hv.symm)
theorem pair_component_local_access (a b : Arc ℂ) (h₀ : a 0=b 0) (h₁ : a 1=b 1)
    (hc : ∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (P : Finset (ℂ × ℂ)) (ha : range a⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hb : range b⊆⋃ p∈P,segment ℝ p.1 p.2)
    {q : ℂ} (hq : q∈range a∪range b) :
    ∃ r>0,∀ s : ℝ,0<s → s≤r → ∀ x : ℂ,
      IsPreconnected (connectedComponentIn (range a∪range b)ᶜ x∩ball q s) := by
  obtain ⟨A,hA⟩ := finite_graph_exact_segments (fun _ : Unit => a) P (fun _ => ha)
  obtain ⟨B,hB⟩ := finite_graph_exact_segments (fun _ : Unit => b) P (fun _ => hb)
  simp only [iUnion_const] at hA hB
  have he : range a∪range b=⋃ p∈A∪B,segment ℝ p.1 p.2 := by
    rw [finite_segment_union,←hA,←hB]
  rw [he]
  exact noncut_locally_connected_faces (A∪B) (he ▸ hq) (he ▸ pair_no_cut a b h₀ h₁ hc q)
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.PairComponentClosure ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
lemma pair_component_closure (a b : Arc ℂ) (h₀ : a 0=b 0) (h₁ : a 1=b 1)
    (hc : ∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (P : Finset (ℂ × ℂ)) (ha : range a⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hb : range b⊆⋃ p∈P,segment ℝ p.1 p.2)
    {x : ℂ} (hx : x∉range a∪range b) :
    closure (connectedComponentIn (range a∪range b)ᶜ x)=
      connectedComponentIn (range a∪range b)ᶜ x∪(range a∪range b) := by
  let C := range a∪range b
  have hC : IsClosed C := a.compact_range.isClosed.union b.compact_range.isClosed
  let _ : LocallyConnectedSpace (Cᶜ : Set ℂ) := hC.isOpen_compl.locallyConnectedSpace
  let d : ConnectedComponents (Cᶜ : Set ℂ) := ConnectedComponents.mk ⟨x,hx⟩
  have he : region Cᶜ ConnectedComponents.mk d=connectedComponentIn Cᶜ x := component_region_eq _ ⟨x,hx⟩
  rw [←he]
  obtain ⟨l,hl⟩ := tame_pair_jordan a b h₀ h₁ hc P ha hb
  apply Subset.antisymm
  · intro z hz
    by_cases hzC : z∈C
    · exact Or.inr hzC
    · exact Or.inl (closure_region_inside hC.isOpen_compl ConnectedComponents.continuous_coe hz hzC)
  · apply union_subset subset_closure
    intro z hz
    show d∈incident Cᶜ ConnectedComponents.mk z
    rw [hl z hz]
    exact l.surjective d
theorem isolated_jordan_face {K T : Set ℂ} (hKclosed : IsClosed K) (hK : IsPreconnected K)
    (hT : IsClosed T) (a b : Arc ℂ) (h₀ : a 0=b 0) (h₁ : a 1=b 1)
    (hc : ∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (P : Finset (ℂ × ℂ)) (ha : range a⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hb : range b⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hCK : range a∪range b⊆K) (hCT : Disjoint (range a∪range b) T)
    {x : ℂ} (hx : x∉K)
    (hcl : closure (connectedComponentIn Kᶜ x)=connectedComponentIn Kᶜ x∪((range a∪range b)∪T)) :
    frontier (connectedComponentIn Kᶜ x)=range a∪range b ∧
      closure (connectedComponentIn Kᶜ x)=connectedComponentIn Kᶜ x∪(range a∪range b) := by
  let C := range a∪range b
  let U := connectedComponentIn Kᶜ x
  let R := connectedComponentIn Cᶜ x
  have hC : IsClosed C := a.compact_range.isClosed.union b.compact_range.isClosed
  have hxC : x∉C := fun h => hx (hCK h)
  have hUopen : IsOpen U := hKclosed.isOpen_compl.connectedComponentIn
  have hRopen : IsOpen R := hC.isOpen_compl.connectedComponentIn
  have hRconn : IsConnected R := isConnected_connectedComponentIn_iff.mpr hxC
  have hUsub : U⊆Kᶜ := connectedComponentIn_subset _ _
  have hRsub : R⊆Cᶜ := connectedComponentIn_subset _ _
  have hUR : U⊆R := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) (fun z hz => fun h => hUsub hz (hCK h))
  have hRcl : closure R=R∪C := pair_component_closure a b h₀ h₁ hc P ha hb hxC
  have hCcl : C⊆closure U := by intro q hq; rw [hcl]; exact Or.inr (Or.inl hq)
  have hfree (q : ℂ) (hq : q∈C) : q∉closure (K∩R) := by
    obtain ⟨r,hr,hloc⟩ := pair_component_local_access a b h₀ h₁ hc P ha hb hq
    have hqT : q∉T := disjoint_left.mp hCT hq
    obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp (hT.isOpen_compl.mem_nhds hqT)
    let s := min r δ
    have hs : 0<s := lt_min hr hδ
    have hconn : IsPreconnected (R∩ball q s) := hloc s hs (min_le_left ..) x
    have hball : ball q s⊆Tᶜ := (ball_subset_ball (min_le_right ..)).trans hδT
    have hcover : R∩ball q s⊆U∪(closure U)ᶜ := by
      intro z hz
      by_cases hzU : z∈U
      · exact Or.inl hzU
      · refine Or.inr ?_
        rw [hcl]
        exact fun h => h.elim hzU (fun h => h.elim (hRsub hz.1) (hball hz.2))
    have hdis : Disjoint U (closure U)ᶜ := disjoint_left.mpr (fun z hz hn => hn (subset_closure hz))
    obtain ⟨z,hzB,hzU⟩ := (mem_closure_iff_nhds.mp (hCcl hq)) (ball q s) (isOpen_ball.mem_nhds (mem_ball_self hs))
    have hsub : R∩ball q s⊆U := hconn.subset_left_of_subset_union hUopen isClosed_closure.isOpen_compl
      hdis hcover ⟨z,⟨hUR hzU,hzB⟩,hzU⟩
    intro hqKR
    obtain ⟨z,hzB,hzK,hzR⟩ := (mem_closure_iff_nhds.mp hqKR) (ball q s) (isOpen_ball.mem_nhds (mem_ball_self hs))
    exact hUsub (hsub ⟨hzR,hzB⟩) hzK
  have hKRclosed : IsClosed (K∩R) := by
    apply isClosed_of_closure_subset
    intro z hz
    have hzK : z∈K := hKclosed.closure_subset_iff.mpr inter_subset_left hz
    have hzclR : z∈closure R := closure_mono inter_subset_right hz
    rw [hRcl] at hzclR
    exact ⟨hzK,hzclR.resolve_right (fun hzC => hfree z hzC hz)⟩
  have hRfree : R⊆Kᶜ := by
    intro z hzR hzK
    have haC : a 0∈C := Or.inl (mem_range_self 0)
    obtain ⟨w,-,hwKR,hwR⟩ := (isPreconnected_closed_iff.mp hK) (K∩R) Rᶜ hKRclosed hRopen.isClosed_compl
      (by intro y hy; by_cases hyR : y∈R; exact Or.inl ⟨hy,hyR⟩; exact Or.inr hyR)
      ⟨z,hzK,hzK,hzR⟩ ⟨a 0,hCK haC,fun h => hRsub h haC⟩
    exact hwR hwKR.2
  have hRU : R⊆U := hRconn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hxC) hRfree
  have hUR' : U=R := Subset.antisymm hUR hRU
  have hcl' : closure U=U∪C := by rw [hUR',hRcl]
  refine ⟨?_,hcl'⟩
  rw [frontier,hUopen.interior_eq,hcl']
  ext z
  constructor
  · rintro ⟨h,hn⟩
    exact h.resolve_left hn
  · intro hz
    exact ⟨Or.inr hz,fun h => hUsub h (hCK hz)⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
variable {ι : Type*} [Finite ι]
lemma walk_edge_mem (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    {x y : GraphVertices F} (w : (edgeGraph F E).Walk x y) {i : ι} (hi : edgeKey F i∈w.edges) : i∈E := by
  have h := w.edges_subset_edgeSet hi
  change (edgeGraph F E).Adj (edgeStart F i) (edgeEnd F i) at h
  obtain ⟨j,hj,hji⟩ := h
  have he : j=i := spans_edge_unique F hF hji (Or.inl ⟨rfl,rfl⟩)
  exact he ▸ hj
lemma walkCarrier_edgeUnion (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {E : Set ι}
    {x y : GraphVertices F} (w : (edgeGraph F E).Walk x y) :
    walkCarrier F w⊆⋃ i∈E,range (F i) := by
  rintro z ⟨i,hi,hzi⟩
  exact mem_iUnion₂.mpr ⟨i,walk_edge_mem F hF w hi,hzi⟩
theorem facial_jordan_cycle [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F) :
    ∃ (v : GraphVertices F) (p : (edgeGraph F (regionEdges F ConnectedComponents.mk d)).Walk v v)
      (a b : Arc ℂ),p.IsCycle ∧ a 0=b 0 ∧ a 1=b 1 ∧
      (∀ s t,a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
      range a∪range b=walkCarrier F p ∧
      frontier (face F d)=range a∪range b ∧
      closure (face F d)=face F d∪(range a∪range b) := by
  classical
  let K := ⋃ i,range (F i)
  have hKclosed : IsClosed K := isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hKclosed.isOpen_compl.locallyConnectedSpace
  let E := regionEdges F ConnectedComponents.mk d
  let G := edgeGraph F E
  have hG : G.IsCycles := facial_graph_isCycles F hF P hP hK d
  obtain ⟨i,t,ht₀,ht₁,ht⟩ := tame_face_hits_edge F hF ConnectedComponents.continuous_coe d (face_nonempty F d)
  have hi : i∈E := ⟨t,ht₀,ht₁,ht⟩
  have hne : (G.neighborSet (edgeStart F i)).Nonempty := ⟨edgeEnd F i,i,hi,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨p,hp,-⟩ := hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c:=G.connectedComponentMk (edgeStart F i)) (show edgeStart F i∈(G.connectedComponentMk (edgeStart F i)).supp from rfl) hne
  obtain ⟨a,b,h₀,h₁,hc,hC⟩ := simple_cycle_arcs F hF p hp
  let T := ⋃ j∈{j∈E | edgeKey F j∉p.edges},range (F j)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (F j).compact_range.isClosed
  have hB : (⋃ j∈E,range (F j))=(range a∪range b)∪T := by
    rw [hC]
    apply Subset.antisymm
    · intro z hz
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hz
      by_cases hjp : edgeKey F j∈p.edges
      · exact Or.inl ⟨j,hjp,hzj⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨j,⟨hj,hjp⟩,hzj⟩)
    · apply union_subset (walkCarrier_edgeUnion F hF p)
      intro z hz
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨j,hj.1,hzj⟩
  have hCT : Disjoint (range a∪range b) T := hC ▸ cycle_edges_isolated F hF hG p hp
  have hCK : range a∪range b⊆K := hC ▸ walkCarrier_subset F p
  have hseg : (range a∪range b)⊆⋃ p∈P,segment ℝ p.1 p.2 := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCK hz)
    exact hP j hj
  obtain ⟨x,hxd⟩ := ConnectedComponents.surjective_coe d
  have hface : face F d=connectedComponentIn Kᶜ x.val := by
    change region Kᶜ ConnectedComponents.mk d=_
    rw [←hxd,component_region_eq]
  have hconn : IsPreconnected K := by
    have he : K\{x.val}=K := sdiff_singleton_eq_self x.property
    exact he ▸ hK x.val
  have hwhole := tame_region_closure F hF P hP ConnectedComponents.continuous_coe d
  rw [hB] at hwhole
  have hh := isolated_jordan_face hKclosed hconn hT a b h₀ h₁ hc P
    (subset_union_left.trans hseg) (subset_union_right.trans hseg) hCK hCT x.property (hface ▸ hwhole)
  rw [←hface] at hh
  exact ⟨edgeStart F i,p,a,b,hp,h₀,h₁,hc,hC,hh.1,hh.2⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence
variable {ι : Type*} [Finite ι]
lemma facial_boundary_preconnected [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F) :
    IsPreconnected (frontier (face F d)) := by
  obtain ⟨v,p,a,b,hp,h₀,h₁,hc,hC,hfront,hcl⟩ := facial_jordan_cycle F hF P hP hK d
  rw [hfront]
  exact IsPreconnected.union' ⟨a 0,mem_range_self 0,⟨0,h₀.symm⟩⟩
    (isPreconnected_range a.continuous) (isPreconnected_range b.continuous)
lemma third_facial_edge_impossible (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F)
    {i j k : ι} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : i∈regionEdges F ConnectedComponents.mk d)
    (hj : j∈regionEdges F ConnectedComponents.mk d)
    (hk : k∈regionEdges F ConnectedComponents.mk d)
    {q : ℂ} (hq : Vertex F q) (hqi : q∈range (F i))
    (hqj : q∈range (F j)) (hqk : q∈range (F k)) : False := by
  apply noncut_face_degree_two F hF P hP hq (hK q) d ![i,j,k]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro parameter; fin_cases parameter <;> assumption
  · intro parameter; fin_cases parameter <;> assumption
theorem triangle_whole_face [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F)
    (S : Finset ι) (hS : S.Nonempty)
    (hface : ∀ i∈S,i∈regionEdges F ConnectedComponents.mk d)
    (hsecond : ∀ i∈S,∀ t:I,t=0 ∨ t=1 → ∃ j∈S,j≠i ∧ F i t∈range (F j)) :
    frontier (face F d)=⋃ i∈S,range (F i) ∧
      closure (face F d)=face F d∪⋃ i∈S,range (F i) := by
  classical
  let K := ⋃ i,range (F i)
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let E := regionEdges F ConnectedComponents.mk d
  let C := ⋃ i∈S,range (F i)
  let T := ⋃ i∈E\(S : Set ι),range (F i)
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => (F i).compact_range.isClosed
  have hTc : IsClosed T := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => (F i).compact_range.isClosed
  have hCT : Disjoint C T := by
    apply disjoint_left.mpr
    intro q hqC hqT
    obtain ⟨i,hi,t,rfl⟩ := mem_iUnion₂.mp hqC
    obtain ⟨k,hk,u,huk⟩ := mem_iUnion₂.mp hqT
    have hki : k≠i := fun h => hk.2 (h ▸ hi)
    have ht := ((hF hki).1 u t huk).2
    obtain ⟨j,hj,hji,hqj⟩ := hsecond i hi t ht
    have hkj : k≠j := fun h => hk.2 (h ▸ hj)
    exact third_facial_edge_impossible F hF P hP hK d hji.symm hki.symm hkj.symm
      (hface i hi) (hface j hj) hk.1
      ⟨i,ht.elim (fun h => Or.inl (congrArg (F i) h).symm) (fun h => Or.inr (congrArg (F i) h).symm)⟩
      (mem_range_self t) hqj ⟨u,huk⟩
  have hcl : closure (face F d)=face F d∪(C∪T) := by
    have hh : closure (face F d)=face F d∪⋃ i∈E,range (F i) := tame_region_closure F hF P hP ConnectedComponents.continuous_coe d
    rw [hh]
    congr 1
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp h
      by_cases hiS : i∈S
      · exact Or.inl (mem_iUnion₂.mpr ⟨i,hiS,hzi⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨i,⟨hi,hiS⟩,hzi⟩)
    · rintro (h|h)
      · obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp h
        exact mem_iUnion₂.mpr ⟨i,hface i hi,hzi⟩
      · obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp h
        exact mem_iUnion₂.mpr ⟨i,hi.1,hzi⟩
  have hCK : C∪T⊆K := by
    rintro z (h|h) <;> obtain ⟨i,-,hzi⟩ := mem_iUnion₂.mp h <;> exact mem_iUnion.mpr ⟨i,hzi⟩
  have hfront : frontier (face F d)=C∪T := by
    rw [frontier,(face_open F d).interior_eq,hcl]
    ext z
    constructor
    · rintro ⟨h,hn⟩; exact h.resolve_left hn
    · intro h; exact ⟨Or.inr h,fun hz => hz.1 (hCK h)⟩
  have hBC : C∪T⊆C := by
    have hp := facial_boundary_preconnected F hF P hP hK d
    rw [hfront] at hp
    obtain ⟨i,hi⟩ := hS
    have hh := (isPreconnected_closed_iff.mp hp) C T hCc hTc Subset.rfl
      ⟨F i 0,Or.inl (mem_iUnion₂.mpr ⟨i,hi,mem_range_self 0⟩),mem_iUnion₂.mpr ⟨i,hi,mem_range_self 0⟩⟩
    intro z hz
    by_contra hn
    obtain ⟨y,-,hyC,hyT⟩ := hh ⟨z,hz,hz.resolve_left hn⟩
    exact disjoint_left.mp hCT hyC hyT
  have he : C∪T=C := Subset.antisymm hBC subset_union_left
  exact ⟨hfront.trans he,by simpa only [he] using hcl⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal
variable {ι κ : Type*} [Finite ι] [Finite κ]
theorem refined_face_new_edge (G : κ → Arc ℂ)
    (hG : Pairwise (fun i j => Compatible (G i) (G j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (G i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (d : Faces G) {K U : Set ℂ} (hUK : U⊆Kᶜ) (hVU : face G d⊆U)
    {q : ℂ} (hq : q∈closure (face G d))
    (hloc : ∃ r : ℝ,0<r ∧ ∀ s,0<s → s≤r → IsPreconnected (U∩ball q s))
    (hacc : q∈closure (U∩(⋃ i,range (G i)))) :
    ∃ j,j∈regionEdges G ConnectedComponents.mk d ∧ q∈range (G j) ∧ ¬range (G j)⊆K := by
  classical
  let L := ⋃ i,range (G i)
  let _ : LocallyConnectedSpace (Lᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (G i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let V := face G d
  let E := regionEdges G ConnectedComponents.mk d
  let T := ⋃ j∈{j∈E | q∉range (G j)},range (G j)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (G j).compact_range.isClosed
  have hqT : q∉T := by
    intro h
    obtain ⟨j,hj,hqj⟩ := mem_iUnion₂.mp h
    exact hj.2 hqj
  by_contra hn
  have hjK (j : κ) (hj : j∈E) (hqj : q∈range (G j)) : range (G j)⊆K := by
    by_contra hn'
    exact hn ⟨j,hj,hqj,hn'⟩
  obtain ⟨r,hr,hloc⟩ := hloc
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp (hT.isOpen_compl.mem_nhds hqT)
  let s := min r δ
  have hs : 0<s := lt_min hr hδ
  have hball : ball q s⊆Tᶜ := (ball_subset_ball (min_le_right ..)).trans hδT
  have hcl : closure V=V∪⋃ j∈E,range (G j) := tame_region_closure G hG P hP ConnectedComponents.continuous_coe d
  have hcover : U∩ball q s⊆V∪(closure V)ᶜ := by
    intro z hz
    by_cases hzV : z∈V
    · exact Or.inl hzV
    · refine Or.inr ?_
      rw [hcl]
      rintro (h|h)
      · exact hzV h
      · obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp h
        by_cases hqj : q∈range (G j)
        · exact hUK hz.1 (hjK j hj hqj hzj)
        · exact hball hz.2 (mem_iUnion₂.mpr ⟨j,⟨hj,hqj⟩,hzj⟩)
  obtain ⟨z,hzB,hzV⟩ := (mem_closure_iff_nhds.mp hq) (ball q s) (isOpen_ball.mem_nhds (mem_ball_self hs))
  have hUV : U∩ball q s⊆V := (hloc s hs (min_le_left ..)).subset_left_of_subset_union
    (face_open G d) isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ h hn => hn (subset_closure h)) hcover ⟨z,⟨hVU hzV,hzB⟩,hzV⟩
  obtain ⟨z,hzB,hzU,hzL⟩ := (mem_closure_iff_nhds.mp hacc) (ball q s) (isOpen_ball.mem_nhds (mem_ball_self hs))
  exact (hUV ⟨hzU,hzB⟩).1 hzL
lemma face_local_access (F : ι → Arc ℂ)
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    {q : ℂ} (hq : q∈⋃ i,range (F i))
    (hK : IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F) :
    ∃ r : ℝ,0<r ∧ ∀ s,0<s → s≤r → IsPreconnected (face F d∩ball q s) := by
  obtain ⟨Q,hQ⟩ := finite_graph_exact_segments F P hP
  have hconn : IsConnected ((⋃ i,range (F i))\{q}) := by
    obtain ⟨z,hz,-,hzq⟩ := graph_no_isolated F hq isOpen_univ (mem_univ _)
    exact ⟨⟨z,hz,hzq⟩,hK⟩
  rw [hQ] at hq hconn
  obtain ⟨r,hr,hloc⟩ := noncut_locally_connected_faces Q hq hconn
  refine ⟨r,hr,fun s hs hsr => ?_⟩
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe d
  have hh := hloc s hs hsr x.val
  rw [←hQ] at hh
  simpa only [face,←hx,component_region_eq] using hh
lemma arc_endpoint_closure_interior {X : Type*} [TopologicalSpace X] (a : Arc X) :
    a 1∈closure (a '' Ioo (0:I) 1) := by
  have h : (1:I)∈closure (Ioo (0:I) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  exact image_closure_subset_closure_image a.continuous ⟨1,h,rfl⟩
theorem spoke_forces_new_facial_edge (F : ι → Arc ℂ)
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (G : κ → Arc ℂ) (hG : Pairwise (fun i j => Compatible (G i) (G j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (G i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (d : Faces F) (e : Faces G) (hsub : face G e⊆face F d)
    (a : Arc ℂ) (ha : a '' Ioo (0:I) 1⊆face F d) (haG : range a⊆⋃ i,range (G i))
    (haK : a 1∈⋃ i,range (F i)) (hK : IsPreconnected ((⋃ i,range (F i))\{a 1}))
    (hq : a 1∈closure (face G e)) :
    ∃ j,j∈regionEdges G ConnectedComponents.mk e ∧ a 1∈range (G j) ∧
      ¬range (G j)⊆⋃ i,range (F i) := by
  apply refined_face_new_edge G hG Q hQ e (fun _ h => h.1) hsub hq (face_local_access F P hP haK hK d)
  apply closure_mono _ (arc_endpoint_closure_interior a)
  intro z hz
  exact ⟨ha hz,haG (image_subset_range _ _ hz)⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal
variable {ι κ : Type*}
lemma face_parent [Finite ι] [Finite κ] (F : ι → Arc ℂ) (G : κ → Arc ℂ)
    (hFG : (⋃ i,range (F i))⊆⋃ i,range (G i)) (e : Faces G) :
    ∃ d : Faces F,face G e⊆face F d := by
  obtain ⟨x,hx⟩ := face_nonempty G e
  have hxF : x∉⋃ i,range (F i) := fun h => hx.1 (hFG h)
  let d : Faces F := ConnectedComponents.mk ⟨x,hxF⟩
  refine ⟨d,?_⟩
  have hconn := (component_region_connected (⋃ i,range (G i))ᶜ e).isPreconnected
  have hsub : face G e⊆(⋃ i,range (F i))ᶜ := fun z hz h => hz.1 (hFG h)
  have hh := hconn.subset_connectedComponentIn hx hsub
  simpa only [face,d,component_region_eq] using hh
lemma same_face_of_mem_closure [Finite ι] (F : ι → Arc ℂ) {d e : Faces F} {z : ℂ}
    (hz : z∈face F d) (he : z∈closure (face F e)) : d=e := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have hh := closure_region_inside
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl
    ConnectedComponents.continuous_coe he hz.1
  exact hz.2.symm.trans hh.2
lemma stellar_spoke_parent [Finite ι] (F : ι → Arc ℂ) [Finite (Faces F)]
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (hG : Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    {d : Faces F} {e : Faces (Sum.elim F A)} (hsub : face (Sum.elim F A) e⊆face F d)
    {i : Σ d : Faces F,faceVertices F d}
    (hi : Sum.inr i∈regionEdges (Sum.elim F A) ConnectedComponents.mk e) : i.1=d := by
  let G := Sum.elim F A
  let _ : LocallyConnectedSpace ((⋃ j,range (G j))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun j => (G j).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have hcl := region_edge_in_closure G hG Q hQ ConnectedComponents.continuous_coe hi
  obtain ⟨parameter,_,hlt,_⟩ := hi
  have hpoint : A i parameter∈closure (face F d) :=
    closure_mono hsub (hcl (mem_range_self parameter))
  exact same_face_of_mem_closure F
    (fan_parameter_in_face (h₀ i ▸ hc i.1) (hU i) (ne_of_lt hlt)) hpoint
lemma stellar_old_endpoint [Finite ι] (F : ι → Arc ℂ)
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    {q : ℂ} (hq : q∈⋃ j,range (F j)) {i : Σ d : Faces F,faceVertices F d}
    (hi : q∈range (A i)) : q=i.2.val := by
  obtain ⟨t,ht⟩ := hi
  have ht1 : t=1 := by
    by_contra hn
    exact (fan_parameter_in_face (h₀ i ▸ hc i.1) (hU i) hn).1 (ht ▸ hq)
  exact ht.symm.trans (ht1 ▸ h₁ i)
theorem stellar_old_vertex_spoke_facial [Finite ι] (F : ι → Arc ℂ) [Finite (Faces F)]
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (hG : Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    {d : Faces F} {e : Faces (Sum.elim F A)} (hsub : face (Sum.elim F A) e⊆face F d)
    (v : faceVertices F d) (hv : v.val∈closure (face (Sum.elim F A) e)) :
    Sum.inr ⟨d,v⟩∈regionEdges (Sum.elim F A) ConnectedComponents.mk e := by
  have hvK := vertex_mem_support F ((mem_faceVertices F d v.val).mp v.property).1
  obtain ⟨j,hj,hvj,hjK⟩ := spoke_forces_new_facial_edge F P hP (Sum.elim F A) hG Q hQ d e hsub
    (A ⟨d,v⟩) (hU ⟨d,v⟩) (subset_iUnion (fun i => range (Sum.elim F A i : Arc ℂ)) (Sum.inr ⟨d,v⟩))
    (h₁ ⟨d,v⟩ ▸ hvK) (hK _) (h₁ ⟨d,v⟩ ▸ hv)
  rcases j with j|⟨d',v'⟩
  · exact (hjK (subset_iUnion (fun i => range (F i)) j)).elim
  · have hd' : d'=d := stellar_spoke_parent F c A hc h₀ hU hG Q hQ hsub hj
    subst d'
    have hv' : v'=v := Subtype.ext (by
      have hh := stellar_old_endpoint F c A hc h₀ h₁ hU hvK (show v.val∈range (A ⟨d,v'⟩) by simpa only [h₁,Sum.elim_inr] using hvj)
      exact hh.symm)
    simpa only [hv'] using hj
lemma stellar_face_old_edge [Finite ι] (F : ι → Arc ℂ) [Nonempty ι] [Finite (Faces F)]
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (hG : Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (Sum.elim F A i : Arc ℂ))\{q}))
    {d : Faces F} {e : Faces (Sum.elim F A)} (hsub : face (Sum.elim F A) e⊆face F d) :
    ∃ i : ι,Sum.inl i∈regionEdges (Sum.elim F A) ConnectedComponents.mk e := by
  let G := Sum.elim F A
  let _ : LocallyConnectedSpace ((⋃ i,range (G i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (G i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  obtain ⟨j,t,ht₀,ht₁,ht⟩ := tame_face_hits_edge G hG ConnectedComponents.continuous_coe e (face_nonempty G e)
  have hj : j∈regionEdges G ConnectedComponents.mk e := ⟨t,ht₀,ht₁,ht⟩
  rcases j with i|⟨d',v⟩
  · exact ⟨i,hj⟩
  · have hd : d'=d := stellar_spoke_parent F c A hc h₀ hU hG Q hQ hsub hj
    subst d'
    have hvK := vertex_mem_support F ((mem_faceVertices F d v.val).mp v.property).1
    have hvG : Vertex G v.val := ⟨Sum.inr ⟨d,v⟩,Or.inr (h₁ ⟨d,v⟩)⟩
    obtain ⟨k,hkj,hk,hvk⟩ := noncut_face_second_edge G hG Q hQ hK e hvG hj ⟨1,h₁ ⟨d,v⟩⟩
    rcases k with i|⟨d',w⟩
    · exact ⟨i,hk⟩
    · have hd : d'=d := stellar_spoke_parent F c A hc h₀ hU hG Q hQ hsub hk
      subst d'
      have hvw : v=w := Subtype.ext (stellar_old_endpoint F c A hc h₀ h₁ hU hvK hvk)
      exact (hkj (by rw [hvw])).elim
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Finite ι] [Nonempty ι]
theorem stellar_face_triangle (F : ι → Arc ℂ) [Finite (Faces F)]
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (hG : Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hGK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (Sum.elim F A i : Arc ℂ))\{q}))
    (e : Faces (Sum.elim F A)) :
    ∃ (d : Faces F) (i : ι) (v w : faceVertices F d),
      F i 0=v.val ∧ F i 1=w.val ∧ v≠w ∧
      face (Sum.elim F A) e⊆face F d ∧
      frontier (face (Sum.elim F A) e)=range (F i)∪range (A ⟨d,v⟩)∪range (A ⟨d,w⟩) ∧
      closure (face (Sum.elim F A) e)=face (Sum.elim F A) e∪
        (range (F i)∪range (A ⟨d,v⟩)∪range (A ⟨d,w⟩)) := by
  classical
  let G := Sum.elim F A
  let _ : LocallyConnectedSpace ((⋃ i,range (G i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (G i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have hFG : (⋃ i,range (F i))⊆⋃ i,range (G i) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
  obtain ⟨d,hsub⟩ := face_parent F G hFG e
  obtain ⟨i,hi⟩ := stellar_face_old_edge F c A hc h₀ h₁ hU hG Q hQ hGK hsub
  have hcl : range (F i)⊆closure (face G e) := region_edge_in_closure G hG Q hQ ConnectedComponents.continuous_coe hi
  have hv : F i 0∈faceVertices F d := (mem_faceVertices F d _).mpr
    ⟨⟨i,Or.inl rfl⟩,closure_mono hsub (hcl (mem_range_self 0))⟩
  have hw : F i 1∈faceVertices F d := (mem_faceVertices F d _).mpr
    ⟨⟨i,Or.inr rfl⟩,closure_mono hsub (hcl (mem_range_self 1))⟩
  let v : faceVertices F d := ⟨F i 0,hv⟩
  let w : faceVertices F d := ⟨F i 1,hw⟩
  have hvw : v≠w := fun h => (F i).endpoints_ne (congrArg Subtype.val h)
  have hvf := stellar_old_vertex_spoke_facial F P hP hK c A hc h₀ h₁ hU hG Q hQ hsub v (hcl (mem_range_self 0))
  have hwf := stellar_old_vertex_spoke_facial F P hP hK c A hc h₀ h₁ hU hG Q hQ hsub w (hcl (mem_range_self 1))
  let k : ι ⊕ (Σ d : Faces F,faceVertices F d) := Sum.inl i
  let j : ι ⊕ (Σ d : Faces F,faceVertices F d) := Sum.inr ⟨d,v⟩
  let l : ι ⊕ (Σ d : Faces F,faceVertices F d) := Sum.inr ⟨d,w⟩
  have hjl : j≠l := by
    intro he
    have hh : (⟨d,v⟩ : Σ d : Faces F,faceVertices F d)=⟨d,w⟩ := Sum.inr.inj he
    exact (F i).endpoints_ne (congrArg (fun z : Σ d : Faces F,faceVertices F d => z.2.val) hh)
  let S : Finset (ι ⊕ (Σ d : Faces F,faceVertices F d)) := {k,j,l}
  have hS : S.Nonempty := ⟨k,by simp [S]⟩
  have hSf : ∀ x∈S,x∈regionEdges G ConnectedComponents.mk e := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hi
    · exact hvf
    · exact hwf
  have hsecond : ∀ x∈S,∀ t:I,t=0 ∨ t=1 → ∃ y∈S,y≠x ∧ G x t∈range (G y) := by
    intro x hx t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> rcases ht with rfl|rfl
    · exact ⟨j,by simp [S],by simp [j,k],1,h₁ ⟨d,v⟩⟩
    · exact ⟨l,by simp [S],by simp [l,k],1,h₁ ⟨d,w⟩⟩
    · exact ⟨l,by simp [S],hjl.symm,0,(h₀ ⟨d,w⟩).trans (h₀ ⟨d,v⟩).symm⟩
    · exact ⟨k,by simp [S],by simp [j,k],0,(h₁ ⟨d,v⟩).symm⟩
    · exact ⟨j,by simp [S],hjl,0,(h₀ ⟨d,v⟩).trans (h₀ ⟨d,w⟩).symm⟩
    · exact ⟨k,by simp [S],by simp [l,k],1,(h₁ ⟨d,w⟩).symm⟩
  obtain ⟨hfront,hclosure⟩ := triangle_whole_face G hG Q hQ hGK e S hS hSf hsecond
  have hC : (⋃ x∈S,range (G x))=range (F i)∪range (A ⟨d,v⟩)∪range (A ⟨d,w⟩) := by
    simp [S,k,j,l,G,union_assoc]
  exact ⟨d,i,v,w,rfl,rfl,hvw,hsub,hfront.trans hC,by simpa only [hC] using hclosure⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Finite ι] [Nonempty ι]
theorem global_triangular_stellation (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) :
    ∃ (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ),
      (∀ d,c d∈face F d) ∧
      Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)) ∧
      (∀ i,A i 0=c i.1) ∧ (∀ i,A i 1=i.2.val) ∧
      (∀ i,FiniteSupport (range (A i))) ∧
      (∀ i,A i '' Ioo (0:I) 1⊆face F i.1) ∧
      (∀ q : ℂ,IsPreconnected ((⋃ i,range (Sum.elim F A i : Arc ℂ))\{q})) ∧
      ∀ e : Faces (Sum.elim F A),∃ (d : Faces F) (i : ι) (v w : faceVertices F d),
        F i 0=v.val ∧ F i 1=w.val ∧ v≠w ∧
        face (Sum.elim F A) e⊆face F d ∧
        frontier (face (Sum.elim F A) e)=range (F i)∪range (A ⟨d,v⟩)∪range (A ⟨d,w⟩) ∧
        closure (face (Sum.elim F A) e)=face (Sum.elim F A) e∪
          (range (F i)∪range (A ⟨d,v⟩)∪range (A ⟨d,w⟩)) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF P hP
  obtain ⟨z,hz⟩ := (complex_finite_segments_compl_dense P).nonempty
  have hzK : z∉⋃ i,range (F i) := fun h => hz (iUnion_subset hP h)
  have hconn : IsPreconnected (⋃ i,range (F i)) := by
    have he : (⋃ i,range (F i))\{z}=⋃ i,range (F i) := sdiff_singleton_eq_self hzK
    exact he ▸ hK z
  obtain ⟨c,A,hc,hG,h₀,h₁,hS,hU,hGK⟩ := global_stellation_no_cut_points F hF P hP hconn
  have hGK' : ∀ q : ℂ,IsPreconnected ((⋃ i,range (Sum.elim F A i : Arc ℂ))\{q}) := by
    intro q
    simpa only [iUnion_sum,Sum.elim_inl,Sum.elim_inr] using hGK q
  have hGS : ∀ i,FiniteSupport (range (Sum.elim F A i : Arc ℂ)) := by
    rintro (i|i)
    · exact ⟨P,hP i⟩
    · exact hS i
  obtain ⟨Q,hQ⟩ := FiniteSupport.iUnion hGS
  have hQ' : ∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2 := fun i =>
    (subset_iUnion (fun i => range (Sum.elim F A i : Arc ℂ)) i).trans hQ
  exact ⟨c,A,hc,hG,h₀,h₁,hS,hU,hGK',stellar_face_triangle F P hP hK c A hc h₀ h₁ hU hG Q hQ' hGK'⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FaceVerticesCard ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal
variable {ι : Type*} [Finite ι]
theorem face_vertices_card_le (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2) (d : Faces F) :
    Nat.card (faceVertices F d)≤2*Nat.card (regionEdges F ConnectedComponents.mk d) := by
  classical
  let K := ⋃ i,range (F i)
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let E := regionEdges F ConnectedComponents.mk d
  have hend (i : E) (b : Bool) : (if b then F i.val 1 else F i.val 0)∈faceVertices F d := by
    apply (mem_faceVertices F d _).mpr
    have hh := region_edge_in_closure F hF P hP ConnectedComponents.continuous_coe i.property
    cases b
    · exact ⟨⟨i.val,Or.inl rfl⟩,hh (mem_range_self 0)⟩
    · exact ⟨⟨i.val,Or.inr rfl⟩,hh (mem_range_self 1)⟩
  let f : E × Bool → faceVertices F d := fun p => ⟨_,hend p.1 p.2⟩
  have hsur : Function.Surjective f := by
    intro v
    obtain ⟨hv,hvcl⟩ := (mem_faceVertices F d v.val).mp v.property
    have hK := vertex_mem_support F hv
    have hcl : closure (face F d)=face F d∪⋃ i∈E,range (F i) := tame_region_closure F hF P hP ConnectedComponents.continuous_coe d
    rw [hcl] at hvcl
    have hh := hvcl.resolve_left (fun h => h.1 hK)
    obtain ⟨i,hi,t,ht⟩ := mem_iUnion₂.mp hh
    have ht' := vertex_parameter F hF i (ht ▸ hv)
    rcases ht' with rfl|rfl
    · exact ⟨(⟨i,hi⟩,false),Subtype.ext ht⟩
    · exact ⟨(⟨i,hi⟩,true),Subtype.ext ht⟩
  have hh := Nat.card_le_card_of_surjective f hsur
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool,mul_comm] using hh
lemma stellar_old_edge_parent (F : ι → Arc ℂ)
    (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    {d : Faces F} {e : Faces (Sum.elim F A)} (hsub : face (Sum.elim F A) e⊆face F d)
    {i : ι} (hi : Sum.inl i∈regionEdges (Sum.elim F A) ConnectedComponents.mk e) :
    i∈regionEdges F ConnectedComponents.mk d := by
  obtain ⟨t,ht₀,ht₁,ht⟩ := hi
  exact ⟨t,ht₀,ht₁,closure_mono hsub ht⟩
theorem stellar_face_edges_card_le (F : ι → Arc ℂ) [Finite (Faces F)]
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (hG : Pairwise (fun i j => Compatible (Sum.elim F A i) (Sum.elim F A j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    {d : Faces F} {e : Faces (Sum.elim F A)} (hsub : face (Sum.elim F A) e⊆face F d) :
    Nat.card (regionEdges (Sum.elim F A) ConnectedComponents.mk e)≤
      3*Nat.card (regionEdges F ConnectedComponents.mk d) := by
  classical
  let E := regionEdges F ConnectedComponents.mk d
  let E' := regionEdges (Sum.elim F A) ConnectedComponents.mk e
  let g : E ⊕ (faceVertices F d) → ι ⊕ (Σ d : Faces F,faceVertices F d) :=
    Sum.elim (fun i => Sum.inl i.val) (fun v => Sum.inr ⟨d,v⟩)
  have hsub' : E'⊆range g := by
    rintro (i|⟨d',v⟩) hi
    · exact ⟨Sum.inl ⟨i,stellar_old_edge_parent F A hsub hi⟩,rfl⟩
    · have hd : d'=d := stellar_spoke_parent F c A hc h₀ hU hG Q hQ hsub hi
      subst d'
      exact ⟨Sum.inr v,rfl⟩
  have h1 := Nat.card_mono (toFinite (range g)) hsub'
  have h2 : Nat.card (range g)≤Nat.card (E⊕(faceVertices F d)) :=
    Nat.card_le_card_of_surjective (fun x => (⟨g x,mem_range_self x⟩ : range g)) (by
      rintro ⟨y,⟨x,rfl⟩⟩; exact ⟨x,rfl⟩)
  have hv := face_vertices_card_le F hF P hP d
  rw [Nat.card_sum] at h2
  change Nat.card E'≤3*Nat.card E
  change Nat.card (faceVertices F d)≤2*Nat.card E at hv
  omega
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal
variable {ι X : Type*} [Finite ι] [Nonempty ι] [PseudoMetricSpace X]
omit [Nonempty ι] in
lemma stellar_spoke_closure (F : ι → Arc ℂ)
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (i : Σ d : Faces F,faceVertices F d) : range (A i)⊆closure (face F i.1) := by
  rintro z ⟨t,rfl⟩
  by_cases ht₀ : t=0
  · rw [ht₀,h₀]; exact subset_closure (hc i.1)
  by_cases ht₁ : t=1
  · rw [ht₁,h₁]; exact ((mem_faceVertices F i.1 i.2.val).mp i.2.property).2
  exact subset_closure (hU i ⟨t,⟨lt_of_le_of_ne (nonneg t) (Ne.symm ht₀),
    lt_of_le_of_ne (le_one t) ht₁⟩,rfl⟩)
theorem near_faces_card_le (F : ι → Arc ℂ) [Finite (Faces F)]
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (f : ℂ → X) (D : ℝ)
    (hdiam : ∀ d,∀ z∈closure (face F d),∀ w∈closure (face F d),dist (f z) (f w)≤D)
    (x : X) (R : ℝ) :
    Nat.card {d : Faces F | ∃ z∈closure (face F d),dist (f z) x<R}≤
      2*Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R+D} := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  choose labels hlabels using tame_edge_incident_labels F hF P hP ConnectedComponents.continuous_coe
  let H := {d : Faces F | ∃ z∈closure (face F d),dist (f z) x<R}
  let E := {i : ι | ∃ t:I,dist (f (F i t)) x<R+D}
  let g : E × Bool → Faces F := fun p => labels p.1.val p.2
  have hsub : H⊆range g := by
    rintro d ⟨z,hz,hzx⟩
    obtain ⟨i,t,ht₀,ht₁,ht⟩ := tame_face_hits_edge F hF ConnectedComponents.continuous_coe d (face_nonempty F d)
    have hi : i∈E := by
      refine ⟨t,?_⟩
      have hd := hdiam d (F i t) ht z hz
      have hh := dist_triangle (f (F i t)) (f z) x
      linarith
    have ht' : d∈range (labels i) := by rw [←hlabels i t ht₀ ht₁]; exact ht
    obtain ⟨b,hb⟩ := ht'
    exact ⟨(⟨i,hi⟩,b),hb⟩
  have h1 := Nat.card_mono (toFinite (range g)) hsub
  have h2 : Nat.card (range g)≤Nat.card (E × Bool) :=
    Nat.card_le_card_of_surjective (fun a => (⟨g a,mem_range_self a⟩ : range g)) (by
      rintro ⟨y,⟨a,rfl⟩⟩; exact ⟨a,rfl⟩)
  have hh := h1.trans h2
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool,mul_comm] using hh
theorem stellar_spokes_local_card (F : ι → Arc ℂ) [Finite (Faces F)]
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (B : ℕ) (hB : ∀ d,Nat.card (regionEdges F ConnectedComponents.mk d)≤B)
    (f : ℂ → X) (D : ℝ)
    (hdiam : ∀ d,∀ z∈closure (face F d),∀ w∈closure (face F d),dist (f z) (f w)≤D)
    (x : X) (R : ℝ) :
    Nat.card {i : Σ d : Faces F,faceVertices F d | ∃ t:I,dist (f (A i t)) x<R}≤
      4*B*Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R+D} := by
  classical
  let H := {d : Faces F | ∃ z∈closure (face F d),dist (f z) x<R}
  let E := {i : ι | ∃ t:I,dist (f (F i t)) x<R+D}
  let S := {i : Σ d : Faces F,faceVertices F d | ∃ t:I,dist (f (A i t)) x<R}
  have hparent (i : S) : i.val.1∈H := by
    obtain ⟨t,ht⟩ := i.property
    exact ⟨A i.val t,stellar_spoke_closure F c A hc h₀ h₁ hU i.val (mem_range_self t),ht⟩
  let g : S → (Σ d : H,faceVertices F d.val) := fun i => ⟨⟨i.val.1,hparent i⟩,i.val.2⟩
  have hg : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    exact congrArg (fun a : Σ d : H,faceVertices F d.val => (⟨a.1.val,a.2⟩ : Σ d : Faces F,faceVertices F d)) he
  let _ : Fintype H := Fintype.ofFinite H
  have hcount : Nat.card (Σ d : H,faceVertices F d.val)≤Nat.card H*(2*B) := by
    rw [Nat.card_sigma]
    calc
      _≤∑ _d : H,2*B := Finset.sum_le_sum (fun d _ =>
        (face_vertices_card_le F hF P hP d.val).trans (Nat.mul_le_mul_left 2 (hB d.val)))
      _=Nat.card H*(2*B) := by simp [Nat.card_eq_fintype_card]
  have hf := near_faces_card_le F hF P hP f D hdiam x R
  change Nat.card H≤2*Nat.card E at hf
  have hh := (Nat.card_le_card_of_injective g hg).trans hcount
  change Nat.card S≤4*B*Nat.card E
  exact hh.trans (by nlinarith)
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal
variable {ι X : Type*} [Finite ι] [Nonempty ι] [PseudoMetricSpace X]
theorem stellar_graph_local_card (F : ι → Arc ℂ) [Finite (Faces F)]
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (c : Faces F → ℂ) (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hc : ∀ d,c d∈face F d) (h₀ : ∀ i,A i 0=c i.1)
    (h₁ : ∀ i,A i 1=i.2.val) (hU : ∀ i,A i '' Ioo (0:I) 1⊆face F i.1)
    (B : ℕ) (hB : ∀ d,Nat.card (regionEdges F ConnectedComponents.mk d)≤B)
    (f : ℂ → X) (D : ℝ) (hD : 0≤D)
    (hdiam : ∀ d,∀ z∈closure (face F d),∀ w∈closure (face F d),dist (f z) (f w)≤D)
    (x : X) (R : ℝ) :
    Nat.card {i : ι ⊕ (Σ d : Faces F,faceVertices F d) | ∃ t:I,dist (f (Sum.elim F A i t)) x<R}≤
      (1+4*B)*Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R+D} := by
  let E := {i : ι | ∃ t:I,dist (f (F i t)) x<R+D}
  have hOld : Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R}≤Nat.card E := by
    apply Nat.card_mono (toFinite E)
    rintro i ⟨t,ht⟩
    exact ⟨t,lt_of_lt_of_le ht (le_add_of_nonneg_right hD)⟩
  have hNew := stellar_spokes_local_card F hF P hP c A hc h₀ h₁ hU B hB f D hdiam x R
  have he : Nat.card {i : ι ⊕ (Σ d : Faces F,faceVertices F d) | ∃ t:I,dist (f (Sum.elim F A i t)) x<R}=
      Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R}+
      Nat.card {i : Σ d : Faces F,faceVertices F d | ∃ t:I,dist (f (A i t)) x<R} :=
    (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum
  rw [he]
  change _≤(1+4*B)*Nat.card E
  change _≤4*B*Nat.card E at hNew
  nlinarith
omit [Nonempty ι] in
theorem vertices_local_card (F : ι → Arc ℂ) (f : ℂ → X) (x : X) (R : ℝ) :
    Nat.card {z : ℂ | Vertex F z ∧ dist (f z) x<R}≤
      2*Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R} := by
  classical
  let E := {i : ι | ∃ t:I,dist (f (F i t)) x<R}
  let g : E × Bool → ℂ := fun p => if p.2 then F p.1.val 1 else F p.1.val 0
  have hsub : {z : ℂ | Vertex F z ∧ dist (f z) x<R}⊆range g := by
    rintro z ⟨⟨i,hiz⟩,hz⟩
    rcases hiz with hiz|hiz
    · refine ⟨(⟨i,⟨0,by simpa only [hiz] using hz⟩⟩,false),?_⟩
      exact hiz
    · refine ⟨(⟨i,⟨1,by simpa only [hiz] using hz⟩⟩,true),?_⟩
      exact hiz
  have h1 := Nat.card_mono (toFinite (range g)) hsub
  have h2 : Nat.card (range g)≤Nat.card (E × Bool) :=
    Nat.card_le_card_of_surjective (fun a => (⟨g a,mem_range_self a⟩ : range g)) (by
      rintro ⟨y,⟨a,rfl⟩⟩; exact ⟨a,rfl⟩)
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool,mul_comm] using h1.trans h2
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval Topology Metric CannonFaceIncidence CannonPolygonal
universe u
variable {ι : Type u} [Finite ι] [Nonempty ι]
variable {X : Type*} [PseudoMetricSpace X]
omit [Nonempty ι] in
lemma support_subset_stellar (F : ι → Arc ℂ)
    (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ) :
    (⋃ i,range (F i))⊆⋃ i,range (Sum.elim F A i : Arc ℂ) := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
omit [Nonempty ι] in
lemma stellar_support_finite (F : ι → Arc ℂ) [Finite (Faces F)]
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ)
    (hA : ∀ i,FiniteSupport (range (A i))) :
    ∃ Q : Finset (ℂ × ℂ),∀ i,range (Sum.elim F A i : Arc ℂ)⊆⋃ p∈Q,segment ℝ p.1 p.2 := by
  have hS : ∀ i,FiniteSupport (range (Sum.elim F A i : Arc ℂ)) := by
    rintro (i|i)
    · exact ⟨P,hP i⟩
    · exact hA i
  obtain ⟨Q,hQ⟩ := FiniteSupport.iUnion hS
  exact ⟨Q,fun i => (subset_iUnion _ i).trans hQ⟩
omit [Nonempty ι] in
lemma stellar_faces_diam (F : ι → Arc ℂ) [Finite (Faces F)]
    (A : (Σ d : Faces F,faceVertices F d) → Arc ℂ) (f : ℂ → X) (D : ℝ)
    (hdiam : ∀ d,∀ z∈closure (face F d),∀ w∈closure (face F d),dist (f z) (f w)≤D) :
    ∀ e,∀ z∈closure (face (Sum.elim F A) e),∀ w∈closure (face (Sum.elim F A) e),dist (f z) (f w)≤D := by
  intro e z hz w hw
  obtain ⟨d,hd⟩ := face_parent F (Sum.elim F A) (support_subset_stellar F A) e
  exact hdiam d z (closure_mono hd hz) w (closure_mono hd hw)
theorem quantitative_triangular_refinement (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (P : Finset (ℂ × ℂ)) (hP : ∀ i,range (F i)⊆⋃ p∈P,segment ℝ p.1 p.2)
    (hconn : IsPreconnected (⋃ i,range (F i)))
    (f : ℂ → X) (D E : ℝ) (hD : 0≤D)
    (hdiam : ∀ d,∀ z∈closure (face F d),∀ w∈closure (face F d),dist (f z) (f w)≤D)
    (hEdge : ∀ i,∀ t s : I,dist (f (F i t)) (f (F i s))≤E)
    (B : ℕ) (hB : ∀ d,Nat.card (regionEdges F ConnectedComponents.mk d)≤B) :
    ∃ (κ : Type u) (H : κ → Arc ℂ), Finite κ ∧ Nonempty κ ∧
      Pairwise (fun i j => Compatible (H i) (H j)) ∧
      (∃ Q : Finset (ℂ × ℂ),∀ i,range (H i)⊆⋃ p∈Q,segment ℝ p.1 p.2) ∧
      (⋃ i,range (F i))⊆(⋃ i,range (H i)) ∧
      (∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q})) ∧
      (∀ i,∀ t s : I,dist (f (H i t)) (f (H i s))≤ max E D) ∧
      (∀ e,∀ z∈closure (face H e),∀ w∈closure (face H e),dist (f z) (f w)≤D) ∧
      (∀ x : X,∀ R : ℝ,
        Nat.card {i : κ | ∃ t:I,dist (f (H i t)) x<R}≤
          (1+12*B)*(1+4*B)*Nat.card {i : ι | ∃ t:I,dist (f (F i t)) x<R+2*D}) ∧
      (∀ e : Faces H,∃ i j k : κ,i≠j ∧ j≠k ∧ k≠i ∧
        frontier (face H e)=range (H i)∪range (H j)∪range (H k) ∧
        closure (face H e)=face H e∪(range (H i)∪range (H j)∪range (H k))) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF P hP
  obtain ⟨c,A,hc,hG,h₀,h₁,hS,hU,hGK⟩ := global_stellation_no_cut_points F hF P hP hconn
  let G := Sum.elim F A
  obtain ⟨Q,hQ⟩ := stellar_support_finite F P hP A hS
  have hGK' : ∀ q : ℂ,IsPreconnected ((⋃ i,range (G i))\{q}) := by
    intro q
    simpa only [G,iUnion_sum,Sum.elim_inl,Sum.elim_inr] using hGK q
  have hGdiam := stellar_faces_diam F A f D hdiam
  have hGB : ∀ d,Nat.card (regionEdges G ConnectedComponents.mk d)≤3*B := by
    intro e
    obtain ⟨d,hd⟩ := face_parent F G (support_subset_stellar F A) e
    exact (stellar_face_edges_card_le F hF P hP c A hc h₀ hU hG Q hQ hd).trans
      (Nat.mul_le_mul_left 3 (hB d))
  have hGE : ∀ i,∀ t s : I,dist (f (G i t)) (f (G i s))≤ max E D := by
    rintro (i|i) t s
    · exact (hEdge i t s).trans (le_max_left _ _)
    · exact (hdiam i.1 _ (stellar_spoke_closure F c A hc h₀ h₁ hU i (mem_range_self t))
        _ (stellar_spoke_closure F c A hc h₀ h₁ hU i (mem_range_self s))).trans (le_max_right _ _)
  let _ : Finite (Faces G) := faces_finite G hG Q hQ
  obtain ⟨c',A',hc',hH,h₀',h₁',hS',hU',hHK,hTri⟩ := global_triangular_stellation G hG Q hQ hGK'
  let H := Sum.elim G A'
  obtain ⟨Q',hQ'⟩ := stellar_support_finite G Q hQ A' hS'
  refine ⟨_,H,inferInstance,inferInstance,hH,⟨Q',hQ'⟩,
    (support_subset_stellar F A).trans (support_subset_stellar G A'),hHK,?_,
    stellar_faces_diam G A' f D hGdiam,?_,?_⟩
  · rintro (i|i) t s
    · exact hGE i t s
    · exact (hGdiam i.1 _ (stellar_spoke_closure G c' A' hc' h₀' h₁' hU' i (mem_range_self t))
        _ (stellar_spoke_closure G c' A' hc' h₀' h₁' hU' i (mem_range_self s))).trans (le_max_right _ _)
  · intro x R
    have h1 := stellar_graph_local_card G hG Q hQ c' A' hc' h₀' h₁' hU' (3*B) hGB f D hD hGdiam x R
    have h2 := stellar_graph_local_card F hF P hP c A hc h₀ h₁ hU B hB f D hD hdiam x (R+D)
    have hh := h1.trans (Nat.mul_le_mul_left (1+4*(3*B)) h2)
    have heR : R+D+D=R+2*D := by ring
    rw [heR] at hh
    have heB : 1+4*(3*B)=1+12*B := by omega
    rw [heB] at hh
    simpa only [Nat.mul_assoc] using hh
  · intro e
    obtain ⟨d,i,v,w,hiv,hiw,hvw,hsub,hfront,hcl⟩ := hTri e
    refine ⟨Sum.inl i,Sum.inr ⟨d,v⟩,Sum.inr ⟨d,w⟩,by simp,?_,by simp,hfront,hcl⟩
    intro he
    have hh := Sum.inr.inj he
    apply hvw
    apply Subtype.ext
    exact congrArg (fun a : Σ d : Faces G,faceVertices G d => a.2.val) hh
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Topology Metric
variable {X : Type*} [PseudoMetricSpace X]
lemma continuous_closure_diam (f : ℂ → X) (hf : Continuous f) (U : Set ℂ) (D : ℝ)
    (h : ∀ z∈U,∀ w∈U,dist (f z) (f w)≤D) :
    ∀ z∈closure U,∀ w∈closure U,dist (f z) (f w)≤D := by
  have hrow (z : ℂ) (hz : z∈U) : closure U⊆{w | dist (f z) (f w)≤D} :=
    closure_minimal (h z hz) (isClosed_le (continuous_const.dist hf) continuous_const)
  intro z hz w hw
  have hcol : closure U⊆{z | dist (f z) (f w)≤D} :=
    closure_minimal (fun z hz => hrow z hz hw) (isClosed_le (hf.dist continuous_const) continuous_const)
  exact hcol hz
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryUniformTriangularGraphs ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonRegularDisk CannonEmbeddedArc CannonEmbeddedArc.Arc
  CannonFaceIncidence CannonFaceLabels CannonPlaneLinear CannonIncidence CannonPolygonal
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_triangular_graphs (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ M L r₀ : ℝ, 1≤M ∧ 1≤L ∧ 0<r₀ ∧ ∃ N : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∀ p : Boundary D, p∉T →
      ∃ e : ℂ → Boundary D, IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ (κ : Type) (H : κ → Arc ℂ), Finite κ ∧ Nonempty κ ∧
        Pairwise (fun i j => Compatible (H i) (H j)) ∧
        (∃ Q : Finset (ℂ × ℂ),∀ i,range (H i)⊆⋃ q∈Q,segment ℝ q.1 q.2) ∧
        (T:Set (Boundary D))⊆e '' (⋃ i,range (H i)) ∧
        (∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q})) ∧
        (∀ i,∀ t s : I,dist (e (H i t)) (e (H i s))≤M*r) ∧
        (∀ d,∀ z∈closure (face H d),∀ w∈closure (face H d),dist (e z) (e w)≤L*r) ∧
        (∀ x : Boundary D,Nat.card {i : κ | ∃ t:I,dist (e (H i t)) x<2*M*r}≤N) ∧
        (∀ d : Faces H,∃ i j k : κ,i≠j ∧ j≠k ∧ k≠i ∧
          frontier (face H d)=range (H i)∪range (H j)∪range (H k) ∧
          closure (face H d)=face H d∪(range (H i)∪range (H j)∪range (H k))) := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨A,L,rG,hA,hL,hrG,K,J,hgraph⟩ := boundary_uniform_controlled_faces D hδ φ
  let M := max A L
  have hM : 1≤M := hA.trans (le_max_left _ _)
  let R := 2*M+2*L
  have hR : 0<R := by dsimp only [R]; linarith
  obtain ⟨Q₀,C,hQ₀,hC,hpoly⟩ := relative_polynomial_packing D hδ
  obtain ⟨B,hB⟩ := uniform_larger_trace Q₀ C R hpoly hC.le hR
  refine ⟨M,L,min rG (1/(R+1)),hM,hL,lt_min hrG (by positivity),
    (1+12*J)*(1+4*J)*(B*K),?_⟩
  intro r hr hrs T hsep hcover p hpT
  have hrG' : r≤rG := hrs.trans (min_le_left ..)
  have hrR : r≤1/(R+1) := hrs.trans (min_le_right ..)
  have hscale : (R+1)*r≤1 := by
    have hh := (le_div_iff₀ (by linarith : 0<R+1)).mp hrR
    nlinarith
  obtain ⟨e,he,heR,Q,n,hn,F,hF,hFd,hFt,hFJ,hconn,hTV,hFS,hfinite,hsmall,hstructure⟩ :=
    hgraph r hr hrG' T hsep hcover p hpT
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let V : Set (Boundary D) := ⋃ i,range (F i)
  have hrange (i : Fin n) : range (F i)⊆range e :=
    (subset_iUnion (fun j => range (F j)) i).trans (hFS.trans (image_subset_range ..))
  let Fc : Fin n → Arc ℂ := fun i => pullChart e he.isEmbedding (F i) (hrange i)
  have hmap (i : Fin n) (t : I) : e (Fc i t)=F i t := map_pullChart e he.isEmbedding (F i) (hrange i) t
  have hFc : Pairwise (fun i j => Compatible (Fc i) (Fc j)) :=
    fun _ _ hij => pullChart_compatible e he.isEmbedding _ _ _ _ (hF hij)
  have hFcQ (i : Fin n) : range (Fc i)⊆⋃ q∈Q,segment ℝ q.1 q.2 := by
    rintro z ⟨t,rfl⟩
    obtain ⟨w,hw,hew⟩ := hFS (mem_iUnion.mpr ⟨i,mem_range_self t⟩)
    exact he.injective (hew.trans (hmap i t).symm) ▸ hw
  have himage : e '' (⋃ i,range (Fc i))=V := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i,t,(hmap i t).symm⟩
    · intro hz
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hz
      exact ⟨Fc i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩,hmap i t⟩
  have hconnc : IsPreconnected (⋃ i,range (Fc i)) := by
    apply he.isEmbedding.isInducing.isPreconnected_image.mp
    rw [himage]
    exact hconn.isConnected.isPreconnected
  have hfcSmall (d : Faces Fc) :
      ∀ z∈closure (face Fc d),∀ w∈closure (face Fc d),dist (e z) (e w)≤L*r := by
    apply continuous_closure_diam e he.continuous
    have hc : IsPreconnected (e '' face Fc d) :=
      (CannonFaceIncidence.component_region_connected _ d).isPreconnected.image e he.continuous.continuousOn
    have hs : e '' face Fc d⊆Vᶜ := by
      rintro z ⟨w,hw,rfl⟩ hv
      rw [←himage] at hv
      obtain ⟨u,hu,heu⟩ := hv
      have heq := he.injective heu
      subst u
      exact (region_subset _ ConnectedComponents.mk d hw) hu
    intro z hz w hw
    exact (hsmall _ hc hs (e z) (mem_image_of_mem _ hz) (e w) (mem_image_of_mem _ hw)).le
  have hfcE (i : Fin n) (t s : I) : dist (e (Fc i t)) (e (Fc i s))≤A*r := by
    rw [hmap,hmap]
    exact (dist_le_diam_of_mem (F i).compact_range.isBounded (mem_range_self _) (mem_range_self _)).trans (hFd i)
  let _ : LocallyConnectedSpace ((⋃ i,range (Fc i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (Fc i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (Fc i))ᶜ : Set ℂ)) := inferInstance
  have hfcB (d : Faces Fc) : Nat.card (regionEdges Fc ConnectedComponents.mk d)≤J := by
    obtain ⟨x,hx⟩ := face_nonempty Fc d
    have hs : regionEdges Fc ConnectedComponents.mk d⊆
        {i | (range (F i)∩ball (e x) ((L+1)*r)).Nonempty} := by
      intro i hi
      refine ⟨F i 0,mem_range_self 0,?_⟩
      have hcl := region_edge_in_closure Fc hFc Q hFcQ ConnectedComponents.continuous_coe hi (mem_range_self (0:I))
      have hd := hfcSmall d (Fc i 0) hcl x (subset_closure hx)
      rw [hmap] at hd
      change dist (F i 0) (e x)<(L+1)*r
      nlinarith
    calc
      Nat.card (regionEdges Fc ConnectedComponents.mk d)≤
          Nat.card {i | (range (F i)∩ball (e x) ((L+1)*r)).Nonempty} :=
        Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
      _=intersectionCount F (ball (e x) ((L+1)*r)) := by
        simp [intersectionCount_eq_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
      _≤J := hFJ (e x)
  obtain ⟨κ,H,hκ,hκn,hH,hHQ,hFH,hHK,hHE,hHD,hHC,hTri⟩ :=
    quantitative_triangular_refinement Fc hFc Q hFcQ hconnc e (L*r) (A*r)
      (mul_nonneg (by linarith) hr.le) hfcSmall hfcE J hfcB
  let _ : Finite κ := hκ
  let _ : Nonempty κ := hκn
  refine ⟨e,he,heR,κ,H,hκ,hκn,hH,hHQ,?_,hHK,?_,hHD,?_,hTri⟩
  · apply hTV.trans
    change V⊆e '' (⋃ i,range (H i))
    rw [←himage]
    exact image_mono hFH
  · intro i t s
    have hm : max (A*r) (L*r)=M*r := by
      exact (max_mul_of_nonneg A L hr.le).symm
    exact hm ▸ hHE i t s
  · intro x
    have hlarge := hB r A hr hA hscale T hsep hcover (fun i => range (F i)) K
      (fun x => by simpa only [traceCard,intersectionCount_eq_card] using hFt x) x
    have hcount : Nat.card {i : Fin n | ∃ t:I,dist (e (Fc i t)) x<2*M*r+2*(L*r)}≤B*K := by
      have heq : 2*M*r+2*(L*r)=R*r := by dsimp only [R]; ring
      simp_rw [heq,hmap]
      have hp : {i : Fin n | ∃ t:I,dist (F i t) x<R*r}=
          {i : Fin n | (range (F i)∩ball x (R*r)).Nonempty} := by
        ext i
        constructor
        · rintro ⟨t,ht⟩
          exact ⟨F i t,mem_range_self t,ht⟩
        · rintro ⟨y,⟨t,rfl⟩,hy⟩
          exact ⟨t,hy⟩
      rw [hp]
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,traceCard,Set.mem_ofPred_eq] using hlarge
    exact (hHC x (2*M*r)).trans (Nat.mul_le_mul_left _ hcount)
end CannonRelease
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.Next ===
section
section
section
section
noncomputable section
namespace CannonCycleOrder
open Set SimpleGraph
public def next {n:ℕ} (hn:0<n) (i:Fin n) : Fin n :=
  if h:i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩
lemma next_surjective {n:ℕ} (hn:0<n) : Function.Surjective (next hn) := by
  intro i
  by_cases hi:i.val=0
  · refine ⟨⟨n-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [next]
    split_ifs with h <;> dsimp <;> omega
  · refine ⟨⟨i.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [next]
    split_ifs with h <;> dsimp <;> omega
lemma next_ne {n:ℕ} (hn:0<n) (hn2:2≤n) (i:Fin n) : next hn i≠i := by
  intro he
  have hh:=congrArg Fin.val he
  simp only [next] at hh
  split_ifs at hh <;> dsimp at hh <;> omega
lemma next_mod {n:ℕ} (hn:0<n) (i:Fin n) : (next hn i).val=(i.val+1)%n := by
  simp only [next]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · dsimp
    have he:i.val+1=n := by omega
    simp [he]
public def bipartite {E A:Type*} (R:E→A→Prop) : SimpleGraph (E⊕A) where
  Adj
    | .inl e,.inr a => R e a
    | .inr a,.inl e => R e a
    | _,_ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩
public def tag {E A:Type*} : E⊕A→ℕ | .inl _ => 0 | .inr _ => 1
lemma walk_tag {E A:Type*} {R:E→A→Prop} {e:E} {z:E⊕A}
    (p:(bipartite R).Walk (.inl e) z) : ∀ k≤p.length,tag (p.getVert k)=k%2 := by
  intro k
  induction k with
  | zero => intro _; simp [tag]
  | succ k ih =>
    intro hk
    have hr := ih (by omega)
    have ha := p.adj_getVert_succ (i:=k) (by omega)
    have hstep : tag (p.getVert (k+1))+tag (p.getVert k)=1 := by
      cases h0:p.getVert k <;> cases h1:p.getVert (k+1) <;>
        simp_all [bipartite,tag]
    rw [hr] at hstep
    omega
theorem exists_order {E A:Type*} [Finite E] [Finite A] (R:E→A→Prop)
    (hc:(bipartite R).IsCycles) (hp:(bipartite R).Preconnected)
    (hne:∃ e a,R e a) :
    ∃ n:ℕ,∃ hn:0<n,∃ e:Fin n≃E,∃ a:Fin n≃A,
      2≤n ∧ (∀ i,R (e i) (a i)) ∧ (∀ i,R (e (next hn i)) (a i)) := by
  classical
  obtain ⟨e₀,a₀,he₀⟩ := hne
  let G := bipartite R
  obtain ⟨p,hpc,hcover⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c:=G.connectedComponentMk (.inl e₀)) (by rfl)
    (show (G.neighborSet (.inl e₀)).Nonempty from ⟨.inr a₀,he₀⟩)
  have hsupp (z:E⊕A) : z∈p.support := by
    rw [←p.mem_verts_toSubgraph,hcover]
    change G.connectedComponentMk z=G.connectedComponentMk (.inl e₀)
    exact ConnectedComponent.sound (hp z (.inl e₀))
  have hpar := walk_tag p
  have heven : p.length%2=0 := by
    have hh := hpar p.length le_rfl
    simpa only [p.getVert_length,tag] using hh.symm
  let n := p.length/2
  have hlen : p.length=2*n := by omega
  have hn : 0<n := by have hh:=hpc.three_le_length; omega
  have hs (z:E⊕A) : ∃ k<p.length,p.getVert k=z := by
    obtain ⟨k,hk,hkl⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp z)
    by_cases h:k<p.length
    · exact ⟨k,h,hk⟩
    · have he:k=p.length := by omega
      exact ⟨0,by omega,by simpa [he] using hk⟩
  have exE (i:Fin n) : ∃ e:E,p.getVert (2*i.val)=.inl e := by
    have hh := hpar (2*i.val) (by omega)
    cases hv:p.getVert (2*i.val) with
    | inl e => exact ⟨e,rfl⟩
    | inr a => simp [hv,tag] at hh
  have exA (i:Fin n) : ∃ a:A,p.getVert (2*i.val+1)=.inr a := by
    have hh := hpar (2*i.val+1) (by omega)
    cases hv:p.getVert (2*i.val+1) with
    | inl e => simp [hv,tag] at hh
    | inr a => exact ⟨a,rfl⟩
  choose e he using exE
  choose a ha using exA
  have hein : Function.Injective e := by
    intro i j hij
    have hh := hpc.getVert_injOn' (by change 2*i.val≤p.length-1; omega)
      (by change 2*j.val≤p.length-1; omega) ((he i).trans ((congrArg Sum.inl hij).trans (he j).symm))
    apply Fin.ext; omega
  have hain : Function.Injective a := by
    intro i j hij
    have hh := hpc.getVert_injOn' (by change 2*i.val+1≤p.length-1; omega)
      (by change 2*j.val+1≤p.length-1; omega) ((ha i).trans ((congrArg Sum.inr hij).trans (ha j).symm))
    apply Fin.ext; omega
  have hesur : Function.Surjective e := by
    intro v
    obtain ⟨k,hk,hv⟩ := hs (.inl v)
    have hm := hpar k (by omega)
    simp only [hv,tag] at hm
    let i:Fin n := ⟨k/2,by omega⟩
    have heq:2*i.val=k := by dsimp [i]; omega
    exact ⟨i,Sum.inl.inj ((he i).symm.trans (by simpa only [heq] using hv))⟩
  have hasur : Function.Surjective a := by
    intro v
    obtain ⟨k,hk,hv⟩ := hs (.inr v)
    have hm := hpar k (by omega)
    simp only [hv,tag] at hm
    let i:Fin n := ⟨k/2,by omega⟩
    have heq:2*i.val+1=k := by dsimp [i]; omega
    exact ⟨i,Sum.inr.inj ((ha i).symm.trans (by simpa only [heq] using hv))⟩
  have hnext (i:Fin n) : p.getVert (2*i.val+2)=.inl (e (next hn i)) := by
    unfold next
    split_ifs with h
    · convert he ⟨i.val+1,h⟩ using 1
      congr 1
    · have hi:2*i.val+2=p.length := by omega
      rw [hi,p.getVert_length]
      simpa using (he ⟨0,hn⟩)
  refine ⟨n,hn,Equiv.ofBijective e ⟨hein,hesur⟩,Equiv.ofBijective a ⟨hain,hasur⟩,by have hh:=hpc.three_le_length; omega,?_,?_⟩
  · intro i
    have hh := p.adj_getVert_succ (i:=2*i.val) (by omega)
    rw [he i,ha i] at hh
    exact hh
  · intro i
    have hh := p.adj_getVert_succ (i:=2*i.val+1) (by omega)
    have heq:2*i.val+1+1=2*i.val+2 := by omega
    rw [heq,ha i,hnext i] at hh
    exact hh
end CannonCycleOrder
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.Steps ===
section
section
section
section
noncomputable section
namespace CannonCycleOrder
theorem eq_of_steps {n : ℕ} (hn : 0<n) {X : Type*} (z : Fin n → X)
    (hstep : ∀ i,z i=z (next hn i)) (i j : Fin n) : z i=z j := by
  have hc (k : ℕ) (hk : k<n) : z ⟨k,hk⟩=z ⟨0,hn⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hnx : next hn ⟨k,by omega⟩=(⟨k+1,hk⟩ : Fin n) := by
        simp only [next,dif_pos hk]
      have he : z (⟨k+1,hk⟩ : Fin n)=z ⟨k,by omega⟩ := by
        rw [←hnx]
        exact (hstep ⟨k,by omega⟩).symm
      exact he.trans (ih (by omega))
  exact (hc i.val i.isLt).trans (hc j.val j.isLt).symm
theorem eq_of_steps_except {n : ℕ} (hn : 0 < n) {X : Type*} (z : Fin n → X)
    (o : Fin n) (hstep : ∀ i,i≠o → next hn i≠o → z i=z (next hn i))
    {i j : Fin n} (hi : i≠o) (hj : j≠o) : z i=z j := by
  let rot (k : ℕ) : Fin n := ⟨(o.val+1+k)%n,Nat.mod_lt _ hn⟩
  have hrnext (k : ℕ) : rot (k+1)=next hn (rot k) := by
    apply Fin.ext
    rw [next_mod]
    dsimp [rot]
    rw [←Nat.add_assoc (o.val+1) k 1, Nat.add_mod (o.val+1+k) 1,
      Nat.add_mod ((o.val+1+k)%n) 1, Nat.mod_mod]
  have hrne (k : ℕ) (hk : k < n-1) : rot k≠o := by
    intro hh
    have he := congrArg Fin.val hh
    change (o.val+1+k)%n=o.val at he
    by_cases h : o.val+1+k < n
    · rw [Nat.mod_eq_of_lt h] at he; omega
    · have hb : o.val+1+k < 2*n := by omega
      have hm : (o.val+1+k)%n=o.val+1+k-n := Nat.mod_eq_sub_mod (by omega) |>.trans (Nat.mod_eq_of_lt (by omega))
      rw [hm] at he
      omega
  have hcover (i : Fin n) (hi : i≠o) : ∃ k,k < n-1 ∧ rot k=i := by
    have hne : i.val≠o.val := fun h=>hi (Fin.ext h)
    by_cases h : o.val < i.val
    · refine ⟨i.val-o.val-1,by omega,?_⟩
      apply Fin.ext
      change (o.val+1+(i.val-o.val-1))%n=i.val
      rw [show o.val+1+(i.val-o.val-1)=i.val by omega,Nat.mod_eq_of_lt i.isLt]
    · refine ⟨n-o.val-1+i.val,by omega,?_⟩
      apply Fin.ext
      change (o.val+1+(n-o.val-1+i.val))%n=i.val
      rw [show o.val+1+(n-o.val-1+i.val)=n+i.val by omega,Nat.add_mod]
      simp [Nat.mod_eq_of_lt i.isLt]
  have hconst (k : ℕ) (hk : k < n-1) : z (rot k)=z (rot 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hrnext]
      exact (hstep (rot k) (hrne k (by omega)) (by rw [←hrnext]; exact hrne (k+1) hk)).symm.trans (ih (by omega))
  obtain ⟨a,ha,hra⟩ := hcover i hi
  obtain ⟨b,hb,hrb⟩ := hcover j hj
  rw [←hra,←hrb]
  exact (hconst a ha).trans (hconst b hb).symm
end CannonCycleOrder
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.TrianglePoint ===
section
section
section
section
noncomputable section
namespace CannonPackingGeometry
open Set Metric
lemma half_cos_pos {a : ℝ} (ha : a∈Ioo (0:ℝ) Real.pi) : 0<Real.cos (a/2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,ha.1],by linarith [ha.2]⟩
theorem intrinsic_inradius_identity {a b c x y z q : ℝ}
    (ha : a∈Ioo (0:ℝ) Real.pi) (hb : b∈Ioo (0:ℝ) Real.pi)
    (hc : c∈Ioo (0:ℝ) Real.pi) (hsum : a+b+c=Real.pi)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (_hq : 0<q)
    (hax : Real.tan (a/2)=q/x) (hby : Real.tan (b/2)=q/y)
    (hcz : Real.tan (c/2)=q/z) : q^2*(x+y+z)=x*y*z := by
  have hca := half_cos_pos ha
  have hcb := half_cos_pos hb
  have hcc := half_cos_pos hc
  have hsa : Real.sin (a/2)=q/x*Real.cos (a/2) := by
    rw [Real.tan_eq_sin_div_cos] at hax
    exact (div_eq_iff hca.ne').mp hax
  have hsb : Real.sin (b/2)=q/y*Real.cos (b/2) := by
    rw [Real.tan_eq_sin_div_cos] at hby
    exact (div_eq_iff hcb.ne').mp hby
  have hsc : Real.sin (c/2)=q/z*Real.cos (c/2) := by
    rw [Real.tan_eq_sin_div_cos] at hcz
    exact (div_eq_iff hcc.ne').mp hcz
  have hangle : a/2+b/2+c/2=Real.pi/2 := by linarith
  have hzero : Real.cos (a/2+b/2+c/2)=0 := by rw [hangle,Real.cos_pi_div_two]
  rw [Real.cos_add,Real.cos_add,Real.sin_add,hsa,hsb,hsc] at hzero
  have hprod : Real.cos (a/2)*Real.cos (b/2)*Real.cos (c/2)≠0 := by positivity
  have hid : (1-q/y*(q/z)-q/x*(q/z)-q/x*(q/y))*
      (Real.cos (a/2)*Real.cos (b/2)*Real.cos (c/2))=0 := by nlinarith only [hzero]
  have he := (mul_eq_zero.mp hid).resolve_right hprod
  field_simp [hx.ne',hy.ne',hz.ne'] at he
  nlinarith only [he]
theorem intrinsic_cosine_law {a x y z q : ℝ}
    (ha : a∈Ioo (0:ℝ) Real.pi) (hx : 0<x) (_hy : 0<y) (_hz : 0<z)
    (hax : Real.tan (a/2)=q/x) (hid : q^2*(x+y+z)=x*y*z) :
    2*(x+y)*(x+z)*Real.cos a=(x+y)^2+(x+z)^2-(y+z)^2 := by
  have hca := half_cos_pos ha
  have hsa : Real.sin (a/2)=q/x*Real.cos (a/2) := by
    rw [Real.tan_eq_sin_div_cos] at hax
    exact (div_eq_iff hca.ne').mp hax
  have ht := Real.sin_sq_add_cos_sq (a/2)
  rw [hsa] at ht
  have ht' : (q^2+x^2)*Real.cos (a/2)^2=x^2 := by
    field_simp [hx.ne'] at ht
    nlinarith only [ht]
  have hc : Real.cos a=2*Real.cos (a/2)^2-1 := by
    convert Real.cos_two_mul (a/2) using 1
    congr 1
    ring
  rw [hc]
  have hdiv : (x+y)*(x+z)=(x+y+z)*(q^2+x^2)/x := by
    apply (eq_div_iff hx.ne').mpr
    nlinarith only [hid]
  rw [show 2*(x+y)*(x+z)=2*((x+y)*(x+z)) by ring,hdiv]
  field_simp [hx.ne']
  linear_combination 4*(x+y+z)*ht'-2*hid
public def trianglePoint (x z a : ℝ) : ℂ := ⟨(x+z)*Real.cos a,(x+z)*Real.sin a⟩
theorem intrinsic_triangle {a b c x y z q : ℝ}
    (ha : a∈Ioo (0:ℝ) Real.pi) (hb : b∈Ioo (0:ℝ) Real.pi)
    (hc : c∈Ioo (0:ℝ) Real.pi) (hsum : a+b+c=Real.pi)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hq : 0<q)
    (hax : Real.tan (a/2)=q/x) (hby : Real.tan (b/2)=q/y)
    (hcz : Real.tan (c/2)=q/z) :
    dist (0:ℂ) (x+y : ℂ)=x+y ∧
    dist (0:ℂ) (trianglePoint x z a)=x+z ∧
    dist (x+y : ℂ) (trianglePoint x z a)=y+z ∧
    0<(trianglePoint x z a).im := by
  have hid := intrinsic_inradius_identity ha hb hc hsum hx hy hz hq hax hby hcz
  have hcos := intrinsic_cosine_law ha hx hy hz hax hid
  have hsincos := Real.sin_sq_add_cos_sq a
  have hnorm : ‖trianglePoint x z a‖^2=(x+z)^2 := by
    rw [Complex.sq_norm]
    simp only [trianglePoint,Complex.normSq_apply]
    nlinarith only [hsincos]
  have hnorm' : ‖(x+y : ℂ)-trianglePoint x z a‖^2=(y+z)^2 := by
    rw [Complex.sq_norm]
    simp only [trianglePoint,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith only [hsincos,hcos]
  refine ⟨?_,?_,?_,?_⟩
  · rw [dist_zero_left,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos hx hy)]
  · rw [dist_zero_left]
    nlinarith [norm_nonneg (trianglePoint x z a)]
  · rw [dist_eq_norm]
    nlinarith [norm_nonneg ((x+y : ℂ)-trianglePoint x z a)]
  · exact mul_pos (add_pos hx hz) (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
public def cornerAngle {V A : Type*} (vertex : A × Fin 3 → V) (θ : A × Fin 3 → ℝ)
    (f : A) (v : V) : ℝ := by
  classical
  exact ∑ k : Fin 3, if vertex (f,k)=v then θ (f,k) else 0
lemma cornerAngle_at {V A : Type*} (vertex : A × Fin 3 → V) (θ : A × Fin 3 → ℝ)
    (hinj : ∀ f,Function.Injective (fun k=>vertex (f,k))) (f : A) (k : Fin 3) :
    cornerAngle vertex θ f (vertex (f,k))=θ (f,k) := by
  classical
  unfold cornerAngle
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    simp only [if_neg (fun h=>hjk (hinj f h))]
  · simp
lemma cornerAngle_zero {V A : Type*} (vertex : A × Fin 3 → V) (θ : A × Fin 3 → ℝ)
    (f : A) (v : V) (h : ¬∃ k,vertex (f,k)=v) : cornerAngle vertex θ f v=0 := by
  classical
  apply Finset.sum_eq_zero
  intro k hk
  exact if_neg (fun hk=>h ⟨k,hk⟩)
lemma sum_cornerAngle {V A : Type*} [Fintype A] [DecidableEq V] (vertex : A × Fin 3 → V)
    (θ : A × Fin 3 → ℝ) (v : V) :
    (∑ f,cornerAngle vertex θ f v)=∑ i : A × Fin 3,if vertex i=v then θ i else 0 := by
  classical
  simp only [cornerAngle,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : vertex (f,k)=v <;> simp [h]
theorem intrinsic_cosine_law_fin3 (θ r : Fin 3 → ℝ) (q : ℝ)
    (hθ : ∀ k,θ k∈Ioo (0:ℝ) Real.pi) (hs : ∑ k,θ k=Real.pi)
    (hr : ∀ k,0<r k) (hq : 0<q)
    (ht : ∀ k,Real.tan (θ k/2)=q/r k) {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    2*(r i+r j)*(r i+r k)*Real.cos (θ i)=
      (r i+r j)^2+(r i+r k)^2-(r j+r k)^2 := by
  have hs' : θ 0+θ 1+θ 2=Real.pi := by simpa only [Fin.sum_univ_three] using hs
  have hid := intrinsic_inradius_identity (hθ 0) (hθ 1) (hθ 2) hs'
    (hr 0) (hr 1) (hr 2) hq (ht 0) (ht 1) (ht 2)
  apply intrinsic_cosine_law (hθ i) (hr i) (hr j) (hr k) (ht i)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  all_goals nlinarith only [hid]
end CannonPackingGeometry
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.Demand ===
section
section
section
section
noncomputable section
namespace CannonTriangleCuts
open Finset
variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
public def demand (out : Finset V) (v : V) : ℕ := if v∈out then 1 else 6
omit [Fintype V] in
lemma demand_pos (out : Finset V) (v : V) : 0<demand out v := by
  unfold demand
  split_ifs <;> omega
omit [Fintype V] in
lemma demand_sum (out T : Finset V) :
    (∑ v∈T,demand out v)+5*(T.filter fun v=>v∈out).card=6*T.card := by
  have h (v : V) : demand out v+5*(if v∈out then 1 else 0)=6 := by
    unfold demand
    split_ifs <;> omega
  calc
    _=∑ v∈T,(demand out v+5*(if v∈out then 1 else 0)) := by
      rw [sum_add_distrib,←mul_sum]
      simp [Finset.filter_mem_eq_inter]
    _=6*T.card := by simp_rw [h]; simp [mul_comm]
theorem disk_demands (corners : F → Finset V) (out : F)
    (hout : (corners out).card=3)
    (hEuler : Fintype.card F+4=2*Fintype.card V)
    (hbound : ∀ T : Finset V,T≠Finset.univ →
      (∃ f,corners f⊆T) → (Finset.univ.filter fun f=>corners f⊆T).card+5≤2*T.card) :
    (∑ v,demand (corners out) v)=3*Fintype.card {f : F // f≠out} ∧
    ∀ S : Finset V,S.Nonempty → S≠Finset.univ →
      (∑ v∈S,demand (corners out) v)<
        3*(Finset.univ.filter fun f : {f : F // f≠out}=>∃ v∈S,v∈corners f.val).card := by
  classical
  let A := {f : F // f≠out}
  have hAc : Fintype.card A+1=Fintype.card F := by
    have he : Fintype.card A=(Finset.univ.erase out : Finset F).card :=
      Fintype.card_of_subtype _ (fun _=>by simp)
    rw [he,card_erase_add_one (mem_univ out),card_univ]
  have hsum := demand_sum (corners out) (Finset.univ : Finset V)
  have hfilter : (Finset.univ.filter fun v=>v∈corners out)=corners out := by ext v; simp
  rw [hfilter,hout,card_univ] at hsum
  have htotal : (∑ v,demand (corners out) v)=3*Fintype.card A := by omega
  refine ⟨htotal,?_⟩
  intro S hS hSp
  let T := Sᶜ
  let B : Finset F := Finset.univ.filter (fun f=>corners f⊆T)
  let B' : Finset A := Finset.univ.filter (fun f=>corners f.val⊆T)
  let N : Finset A := Finset.univ.filter (fun f=>∃ v∈S,v∈corners f.val)
  have hTp : T≠Finset.univ := by
    obtain ⟨v,hv⟩ := hS
    intro he
    have ht : v∈T := he ▸ mem_univ v
    exact (mem_compl.mp ht) hv
  have hT : T.Nonempty := by
    by_contra hn
    have he : T=∅ := not_nonempty_iff_eq_empty.mp hn
    apply hSp
    ext v
    simp only [mem_univ,iff_true]
    by_contra hv
    have ht : v∈T := mem_compl.mpr hv
    simp only [he,notMem_empty] at ht
  have hBN : B'.card+N.card=Fintype.card A := by
    have he : N=Finset.univ.filter (fun f : A=>¬corners f.val⊆T) := by
      ext f
      simp only [N,mem_filter,mem_univ,true_and,not_subset]
      constructor
      · rintro ⟨v,hvS,hvf⟩
        exact ⟨v,hvf,fun hvT=>(mem_compl.mp hvT) hvS⟩
      · rintro ⟨v,hvf,hvT⟩
        exact ⟨v,by simpa only [T,mem_compl,not_not] using hvT,hvf⟩
    rw [he]
    exact (card_filter_add_card_filter_not (s:=Finset.univ) (fun f : A=>corners f.val⊆T)).trans (card_univ)
  have himage : B'.image (fun f : A=>f.val)=B.erase out := by
    ext f
    simp only [mem_image,mem_filter,mem_univ,true_and,mem_erase,B',B]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨g.property,hg⟩
    · rintro ⟨hf,hB⟩
      exact ⟨⟨f,hf⟩,hB,rfl⟩
  have hBcard : B'.card=(B.erase out).card := by
    rw [←himage,card_image_of_injective _ Subtype.val_injective]
  have hsplit : (∑ v∈S,demand (corners out) v)+(∑ v∈T,demand (corners out) v)=
      ∑ v,demand (corners out) v := sum_add_sum_compl S _
  have hstrict : 3*B'.card<(∑ v∈T,demand (corners out) v) := by
    by_cases hb : B.Nonempty
    · obtain ⟨f,hf⟩ := hb
      have hpl := hbound T hTp ⟨f,(mem_filter.mp hf).2⟩
      change B.card+5≤2*T.card at hpl
      have hd := demand_sum (corners out) T
      by_cases ho : corners out⊆T
      · have hB : out∈B := mem_filter.mpr ⟨mem_univ _,ho⟩
        have hbc : B'.card+1=B.card := by rw [hBcard,card_erase_add_one hB]
        have hfi : T.filter (fun v=>v∈corners out)=corners out := by
          ext v
          simp only [mem_filter]
          exact ⟨fun h=>h.2,fun h=>⟨ho h,h⟩⟩
        rw [hfi,hout] at hd
        omega
      · have hB : out∉B := by simpa only [B,mem_filter,mem_univ,true_and] using ho
        have hbc : B'.card=B.card := by rw [hBcard,erase_eq_of_notMem hB]
        have hsmall : (T.filter fun v=>v∈corners out).card<3 := by
          rw [←hout]
          apply card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv=>(mem_filter.mp hv).2,?_⟩
          intro he
          apply ho
          intro v hv
          exact (mem_filter.mp (he.symm ▸ hv)).1
        omega
    · have hz : B=∅ := not_nonempty_iff_eq_empty.mp hb
      have hz' : B'.card=0 := by rw [hBcard,hz,erase_empty,card_empty]
      rw [hz',mul_zero]
      exact sum_pos (fun v _=>demand_pos _ v) hT
  change (∑ v∈S,demand (corners out) v)<3*N.card
  omega
end CannonTriangleCuts
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.AngleGradient ===
section
section
section
section
section
namespace CannonPackingGeometry
open Set Filter Topology MeasureTheory
noncomputable section
public def angleGradient (θ : ℝ) : ℝ := Real.log (Real.sin (θ/2)) - Real.log (Real.cos (θ/2))
public def angleEntropy (θ : ℝ) : ℝ :=
  2 * ((∫ x in (0:ℝ)..θ/2, Real.log (Real.sin x)) -
    (∫ x in (0:ℝ)..θ/2, Real.log (Real.cos x)))
lemma angleEntropy_continuous : Continuous angleEntropy := by
  have hs : Continuous (fun θ : ℝ => ∫ x in (0:ℝ)..θ, Real.log (Real.sin x)) :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_log_sin) 0
  have hc : Continuous (fun θ : ℝ => ∫ x in (0:ℝ)..θ, Real.log (Real.cos x)) :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_log_cos) 0
  exact continuous_const.mul ((hs.comp (by fun_prop)).sub (hc.comp (by fun_prop)))
lemma half_trig_pos {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    0 < Real.sin (θ/2) ∧ 0 < Real.cos (θ/2) := by
  rcases hθ with ⟨hθ0,hθπ⟩
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩⟩
lemma angleGradient_continuousAt {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    ContinuousAt angleGradient θ := by
  have hh := half_trig_pos hθ
  unfold angleGradient
  apply ContinuousAt.sub
  · apply ContinuousAt.log
    · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
    · exact hh.1.ne'
  · apply ContinuousAt.log
    · exact (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
    · exact hh.2.ne'
lemma angleEntropy_hasDerivAt {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    HasDerivAt angleEntropy (angleGradient θ) θ := by
  have hh := half_trig_pos hθ
  have hs := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (fun x => Real.log (Real.sin x)) volume 0 (θ/2) from intervalIntegrable_log_sin)
    ((Real.measurable_log.comp Real.continuous_sin.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    ((Real.continuousAt_log hh.1.ne').comp Real.continuous_sin.continuousAt)
  have hc := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (fun x => Real.log (Real.cos x)) volume 0 (θ/2) from intervalIntegrable_log_cos)
    ((Real.measurable_log.comp Real.continuous_cos.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    ((Real.continuousAt_log hh.2.ne').comp Real.continuous_cos.continuousAt)
  have hd := ((hs.comp θ ((hasDerivAt_id θ).div_const 2)).sub
    (hc.comp θ ((hasDerivAt_id θ).div_const 2))).const_mul 2
  have heq : 2 * (Real.log (Real.sin (θ/2))*(1/2) - Real.log (Real.cos (θ/2))*(1/2)) = angleGradient θ := by
    unfold angleGradient
    ring
  rw [heq] at hd
  exact hd
lemma angleGradient_zero_limit : Tendsto angleGradient (𝓝[>] (0:ℝ)) atBot := by
  have hs : Tendsto (fun θ : ℝ => Real.sin (θ/2)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Continuous (fun θ : ℝ => Real.sin (θ/2)) by fun_prop).continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < Real.pi from Real.pi_pos)] with θ hθ
      exact (half_trig_pos hθ).1
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hs
  have hc : Tendsto (fun θ : ℝ => -Real.log (Real.cos (θ/2))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : ContinuousAt (fun θ : ℝ => -Real.log (Real.cos (θ/2))) 0 := by
      apply ContinuousAt.neg
      apply ContinuousAt.log
      · fun_prop
      · norm_num
    simpa using hh.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  change Tendsto (fun x : ℝ => Real.log (Real.sin (x/2)) - Real.log (Real.cos (x/2))) _ _
  simpa only [sub_eq_add_neg,Function.comp_def] using hlog.atBot_add hc
lemma angleGradient_pi_sub (θ : ℝ) : angleGradient (Real.pi-θ) = -angleGradient θ := by
  unfold angleGradient
  have heq : (Real.pi-θ)/2=Real.pi/2-θ/2 := by ring
  rw [heq,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]
  ring
lemma angleGradient_pi_limit : Tendsto angleGradient (𝓝[<] Real.pi) atTop := by
  have ht : Tendsto (fun θ : ℝ => Real.pi-θ) (𝓝[<] Real.pi) (𝓝[>] (0:ℝ)) := by
    have hh := (show ContinuousWithinAt (fun θ : ℝ => Real.pi-θ) (Iio Real.pi) Real.pi from
      (continuous_const.sub continuous_id).continuousWithinAt).tendsto_nhdsWithin
      (show MapsTo (fun θ : ℝ => Real.pi-θ) (Iio Real.pi) (Ioi (0:ℝ)) by intro θ hθ; exact sub_pos.mpr (show θ < Real.pi from hθ))
    simpa using hh
  have hh := tendsto_neg_atBot_atTop.comp (angleGradient_zero_limit.comp ht)
  simpa only [Function.comp_def,angleGradient_pi_sub,neg_neg] using hh
end
end CannonPackingGeometry
namespace CannonPackingGeometry
open Set Filter Topology
noncomputable section
variable {I : Type*} [Fintype I]
public def angleMove (x s t : ℝ) : ℝ := x+t*(s-x)
lemma angleMove_interior {x s t : ℝ} (hx : x ∈ Icc (0:ℝ) Real.pi)
    (hs : s ∈ Ioo (0:ℝ) Real.pi) (ht : t ∈ Ioo (0:ℝ) 1) :
    angleMove x s t ∈ Ioo (0:ℝ) Real.pi := by
  rcases hx with ⟨hx0,hxπ⟩
  rcases hs with ⟨hs0,hsπ⟩
  rcases ht with ⟨ht0,ht1⟩
  unfold angleMove
  have h0 := mul_nonneg (sub_nonneg.mpr ht1.le) hx0
  have h1 := mul_pos ht0 hs0
  have h2 := mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hxπ)
  have h3 := mul_pos ht0 (sub_pos.mpr hsπ)
  constructor <;> nlinarith
lemma angleMove_hasDerivAt (x s t : ℝ) : HasDerivAt (angleMove x s) (s-x) t := by
  unfold angleMove
  simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (s-x)).const_add x
public def segmentGradient (x s : ℝ) (t : ℝ) := (s-x)*angleGradient (angleMove x s t)
lemma segmentGradient_boundary {x s : ℝ} (hs : s ∈ Ioo (0:ℝ) Real.pi)
    (hx : x=0 ∨ x=Real.pi) :
    Tendsto (segmentGradient x s) (𝓝[>] (0:ℝ)) atBot := by
  rcases hx with rfl | rfl
  · have ht : Tendsto (angleMove 0 s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa [angleMove] using (angleMove_hasDerivAt 0 s 0).continuousAt.tendsto.mono_left
          (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
        exact (angleMove_interior ⟨le_rfl,Real.pi_pos.le⟩ hs ht).1
    change Tendsto (fun t => (s-0)*angleGradient (angleMove 0 s t)) _ _
    simpa only [Function.comp_def] using
      (angleGradient_zero_limit.comp ht).const_mul_atBot (show 0 < s-0 by simpa using hs.1)
  · have ht : Tendsto (angleMove Real.pi s) (𝓝[>] (0:ℝ)) (𝓝[<] Real.pi) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa [angleMove] using (angleMove_hasDerivAt Real.pi s 0).continuousAt.tendsto.mono_left
          (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
        exact (angleMove_interior ⟨Real.pi_pos.le,le_rfl⟩ hs ht).2
    exact (angleGradient_pi_limit.comp ht).const_mul_atTop_of_neg (sub_neg.mpr hs.2)
lemma segmentGradient_bounded_above {x s : ℝ} (hx : x ∈ Icc (0:ℝ) Real.pi)
    (hs : s ∈ Ioo (0:ℝ) Real.pi) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), segmentGradient x s t ≤ C := by
  by_cases hb : x=0 ∨ x=Real.pi
  · exact ⟨0,(segmentGradient_boundary hs hb).eventually (eventually_le_atBot 0)⟩
  · have hi : x ∈ Ioo (0:ℝ) Real.pi :=
      ⟨lt_of_le_of_ne hx.1 (fun h => hb (Or.inl h.symm)),
       lt_of_le_of_ne hx.2 (fun h => hb (Or.inr h))⟩
    have h : ContinuousAt (segmentGradient x s) 0 := by
      apply ContinuousAt.const_mul
      have hh : ContinuousAt angleGradient (angleMove x s 0) := by
        simpa only [angleMove,zero_mul,add_zero] using angleGradient_continuousAt hi
      exact hh.comp (angleMove_hasDerivAt x s 0).continuousAt
    refine ⟨segmentGradient x s 0+1,?_⟩
    exact (h.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_le_nhds (by linarith))
lemma sum_tendsto_atBot_of_one {F : I → ℝ → ℝ} {l : Filter ℝ} (j : I)
    (hj : Tendsto (F j) l atBot) (hB : ∀ i, ∃ C : ℝ, ∀ᶠ t in l, F i t ≤ C) :
    Tendsto (fun t => ∑ i, F i t) l atBot := by
  classical
  choose C hC using hB
  apply tendsto_atBot.mpr
  intro b
  have hc : ∀ᶠ t in l, ∀ i, F i t ≤ C i := Filter.eventually_all.mpr hC
  filter_upwards [hc,hj.eventually (eventually_le_atBot (b-∑ i ∈ Finset.univ.erase j,C i))] with t hCt hjt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hh := Finset.sum_le_sum (s:=Finset.univ.erase j) (fun i _ => hCt i)
  linarith
lemma entropy_segment_hasDerivAt (x s : I → ℝ) {t : ℝ}
    (hx : ∀ i, x i ∈ Icc (0:ℝ) Real.pi) (hs : ∀ i, s i ∈ Ioo (0:ℝ) Real.pi)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => ∑ i, angleEntropy (angleMove (x i) (s i) u))
      (∑ i, segmentGradient (x i) (s i) t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  unfold segmentGradient
  convert! (angleEntropy_hasDerivAt (angleMove_interior (hx i) (hs i) ht)).comp t
      (angleMove_hasDerivAt (x i) (s i) t) using 1
  ring
theorem entropy_boundary_descent (x s : I → ℝ)
    (hx : ∀ i, x i ∈ Icc (0:ℝ) Real.pi) (hs : ∀ i, s i ∈ Ioo (0:ℝ) Real.pi)
    (hb : ∃ j, x j=0 ∨ x j=Real.pi) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      (∑ i, angleEntropy (angleMove (x i) (s i) t)) < ∑ i, angleEntropy (x i) := by
  obtain ⟨j,hj⟩ := hb
  have hg : Tendsto (fun t => ∑ i, segmentGradient (x i) (s i) t) (𝓝[>] (0:ℝ)) atBot :=
    sum_tendsto_atBot_of_one j (segmentGradient_boundary (hs j) hj)
      (fun i => segmentGradient_bounded_above (hx i) (hs i))
  have hn := hg.eventually (eventually_lt_atBot (0:ℝ))
  obtain ⟨ε,hε,hne⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let e : ℝ := min (ε/2) (1/2)
  have he : 0<e := lt_min (by positivity) (by norm_num)
  have heε : e<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he1 : e<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hanti : StrictAntiOn (fun t => ∑ i, angleEntropy (angleMove (x i) (s i) t)) (Icc 0 e) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · apply Continuous.continuousOn
      apply continuous_finsetSum
      intro i _
      exact angleEntropy_continuous.comp (by unfold angleMove; fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans he1⟩
      rw [(entropy_segment_hasDerivAt x s hx hs ht1).deriv]
      apply hne
      exact ⟨by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht.1]; exact ht.2.trans heε,ht.1⟩
  refine ⟨e,⟨he,he1⟩,?_⟩
  simpa [angleMove] using hanti (show (0:ℝ)∈Icc 0 e from ⟨le_rfl,he.le⟩)
    (show e∈Icc 0 e from ⟨he.le,le_rfl⟩) he
end
end CannonPackingGeometry
namespace CannonPackingGeometry
open Set Filter Topology
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]
public def angleSum (x : I → ℝ) : ℝ := ∑ i, angleEntropy (x i)
public def angleFeasible (L : J → (I → ℝ) →L[ℝ] ℝ) (b : J → ℝ) : Set (I → ℝ) :=
  {x | (∀ i, x i ∈ Icc (0:ℝ) Real.pi) ∧ ∀ j, L j x=b j}
lemma angleSum_continuous : Continuous (angleSum (I:=I)) := by
  apply continuous_finsetSum
  intro i _
  exact angleEntropy_continuous.comp (continuous_apply i)
omit [Fintype I] [Fintype J] in
lemma angleFeasible_compact (L : J → (I → ℝ) →L[ℝ] ℝ) (b : J → ℝ) :
    IsCompact (angleFeasible L b) := by
  have hc : IsClosed {x : I → ℝ | ∀ j, L j x=b j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun j => isClosed_eq (L j).continuous continuous_const)
  have heq : angleFeasible L b = (Set.univ.pi (fun _ : I => Icc (0:ℝ) Real.pi)) ∩
      {x | ∀ j, L j x=b j} := by
    ext x
    simp only [angleFeasible,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_pi,Set.mem_univ,true_implies]
  rw [heq]
  exact (isCompact_univ_pi (fun _ : I => isCompact_Icc)).inter_right hc
omit [Fintype J] in
theorem exists_interior_angle_minimizer (L : J → (I → ℝ) →L[ℝ] ℝ) (b : J → ℝ)
    (s : I → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) Real.pi) (hsL : ∀ j, L j s=b j) :
    ∃ x : I → ℝ, (∀ i, x i ∈ Ioo (0:ℝ) Real.pi) ∧ (∀ j, L j x=b j) ∧
      IsMinOn angleSum (angleFeasible L b) x := by
  have hsK : s ∈ angleFeasible L b := ⟨fun i => ⟨(hs i).1.le,(hs i).2.le⟩,hsL⟩
  obtain ⟨x,hxK,hmin⟩ := (angleFeasible_compact L b).exists_isMinOn ⟨s,hsK⟩ angleSum_continuous.continuousOn
  have hnob : ¬∃ i, x i=0 ∨ x i=Real.pi := by
    intro hb
    obtain ⟨t,ht,hdes⟩ := entropy_boundary_descent x s hxK.1 hs hb
    have hyK : (fun i => angleMove (x i) (s i) t) ∈ angleFeasible L b := by
      constructor
      · intro i
        exact ⟨(angleMove_interior (hxK.1 i) (hs i) ht).1.le,
          (angleMove_interior (hxK.1 i) (hs i) ht).2.le⟩
      · intro j
        change L j (x + t • (s-x))=b j
        rw [map_add,map_smul,map_sub,hxK.2 j,hsL j]
        simp
    exact (not_lt_of_ge (hmin hyK)) hdes
  refine ⟨x,fun i => ⟨?_,?_⟩,hxK.2,hmin⟩
  · exact lt_of_le_of_ne (hxK.1 i).1 (fun h => hnob ⟨i,Or.inl h.symm⟩)
  · exact lt_of_le_of_ne (hxK.1 i).2 (fun h => hnob ⟨i,Or.inr h⟩)
lemma angleSum_line_derivative (x v : I → ℝ) (hx : ∀ i, x i ∈ Ioo (0:ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ => angleSum (x+t • v)) (∑ i, angleGradient (x i)*v i) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have hinner : HasDerivAt (fun t : ℝ => x i+t*v i) (v i) 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
  have ho : HasDerivAt angleEntropy (angleGradient (x i)) (x i+0*v i) := by
    simpa only [zero_mul,add_zero] using angleEntropy_hasDerivAt (hx i)
  have hd := ho.comp 0 hinner
  exact hd
omit [Fintype J] in
lemma angle_minimizer_stationary (L : J → (I → ℝ) →L[ℝ] ℝ) (b : J → ℝ)
    (x : I → ℝ) (hx : ∀ i, x i ∈ Ioo (0:ℝ) Real.pi) (hxL : ∀ j, L j x=b j)
    (hmin : IsMinOn angleSum (angleFeasible L b) x)
    (v : I → ℝ) (hv : ∀ j, L j v=0) : ∑ i, angleGradient (x i)*v i=0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, x i+t*v i ∈ Ioo (0:ℝ) Real.pi := by
    apply Filter.eventually_all.mpr
    intro i
    have h : ContinuousAt (fun t : ℝ => x i+t*v i) 0 := by fun_prop
    have hh := h.tendsto.eventually (Ioo_mem_nhds (show 0<x i+0*v i by simpa using (hx i).1)
      (show x i+0*v i<Real.pi by simpa using (hx i).2))
    exact hh
  have hm : IsLocalMin (fun t : ℝ => angleSum (x+t • v)) 0 := by
    filter_upwards [he] with t ht
    simp only [zero_smul,add_zero]
    apply hmin
    constructor
    · intro i
      exact ⟨(ht i).1.le,(ht i).2.le⟩
    · intro j
      rw [map_add,map_smul,hxL j,hv j,smul_zero,add_zero]
  exact hm.hasDerivAt_eq_zero (angleSum_line_derivative x v hx)
end
end CannonPackingGeometry
namespace CannonPackingGeometry
open Set Filter Topology
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]
theorem exists_angle_multipliers [DecidableEq I] (L : J → (I → ℝ) →L[ℝ] ℝ) (b : J → ℝ)
    (s : I → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) Real.pi) (hsL : ∀ j, L j s=b j) :
    ∃ (x : I → ℝ) (c : J → ℝ), (∀ i, x i ∈ Ioo (0:ℝ) Real.pi) ∧ (∀ j, L j x=b j) ∧
      ∀ i, angleGradient (x i) = ∑ j, c j * L j (Pi.single i 1) := by
  classical
  obtain ⟨x,hx,hxL,hmin⟩ := exists_interior_angle_minimizer L b s hs hsL
  let K : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i, angleGradient (x i) • LinearMap.proj i
  have hK (v : I → ℝ) : K v=∑ i, angleGradient (x i)*v i := by
    simp only [K,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  have hker : (⨅ j, LinearMap.ker (L j).toLinearMap) ≤ LinearMap.ker K := by
    intro v hv
    change K v=0
    rw [hK]
    apply angle_minimizer_stationary L b x hx hxL hmin v
    intro j
    exact ((Submodule.mem_iInf _).mp hv j)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨x,c,hx,hxL,fun i => ?_⟩
  have he := LinearMap.congr_fun hc (Pi.single i (1:ℝ))
  rw [hK] at he
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul,
    Pi.single_apply,mul_ite,Finset.sum_ite_irrel,Finset.mem_univ,ite_true,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq] using he.symm
end
end CannonPackingGeometry
namespace CannonPackingGeometry
open Set
noncomputable section
variable {F V : Type*} [Fintype F] [Fintype V] [DecidableEq F] [DecidableEq V]
public def faceCornerSum (f : F) : ((F × Fin 3) → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin 3, ContinuousLinearMap.proj (f,k)
public def vertexCornerSum (vertex : F × Fin 3 → V) (v : V) : ((F × Fin 3) → ℝ) →L[ℝ] ℝ :=
  ∑ i : F × Fin 3, if vertex i=v then ContinuousLinearMap.proj i else 0
public def cornerConstraint (vertex : F × Fin 3 → V) :
    (F ⊕ V) → ((F × Fin 3) → ℝ) →L[ℝ] ℝ :=
  Sum.elim faceCornerSum (vertexCornerSum vertex)
omit [Fintype V] [DecidableEq F] in
lemma vertexCornerSum_apply (vertex : F × Fin 3 → V) (v : V) (θ : F × Fin 3 → ℝ) :
    vertexCornerSum vertex v θ=∑ i : F × Fin 3, if vertex i=v then θ i else 0 := by
  unfold vertexCornerSum
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl
omit [Fintype F] in
lemma faceCornerSum_single (f : F) (i : F × Fin 3) :
    faceCornerSum f (Pi.single i 1) = if f=i.1 then 1 else 0 := by
  classical
  rcases i with ⟨g,k⟩
  by_cases hfg : f=g
  · subst g
    simp [faceCornerSum,ContinuousLinearMap.proj_apply,
      Pi.single_apply,Prod.mk.injEq]
  · simp [faceCornerSum,ContinuousLinearMap.proj_apply,Prod.mk.injEq,hfg]
omit [Fintype V] in
lemma vertexCornerSum_single (vertex : F × Fin 3 → V) (v : V) (i : F × Fin 3) :
    vertexCornerSum vertex v (Pi.single i 1) = if vertex i=v then 1 else 0 := by
  classical
  simp only [vertexCornerSum,sum_apply]
  have he : ∀ j : F × Fin 3,
      (if vertex j=v then ContinuousLinearMap.proj j else (0 : ((F × Fin 3) → ℝ) →L[ℝ] ℝ)) (Pi.single i 1) =
      if j=i then (if vertex i=v then 1 else 0) else 0 := by
    intro j
    by_cases hji : j=i
    · subst j
      by_cases hv : vertex i=v <;> simp [hv]
    · by_cases hv : vertex j=v <;> simp [hv,hji]
  simp_rw [he]
  simp
lemma exp_angleGradient {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    Real.exp (angleGradient θ)=Real.tan (θ/2) := by
  have hh := half_trig_pos hθ
  rw [Real.tan_eq_sin_div_cos,angleGradient,← Real.log_div hh.1.ne' hh.2.ne']
  exact Real.exp_log (div_pos hh.1 hh.2)
theorem coherent_angles_give_radii (vertex : F × Fin 3 → V) (target : V → ℝ)
    (s : F × Fin 3 → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) Real.pi)
    (hsface : ∀ f, ∑ k : Fin 3, s (f,k)=Real.pi)
    (hsvertex : ∀ v, (∑ i : F × Fin 3, if vertex i=v then s i else 0)=target v) :
    ∃ (θ : F × Fin 3 → ℝ) (r : V → ℝ) (q : F → ℝ),
      (∀ i, θ i ∈ Ioo (0:ℝ) Real.pi) ∧
      (∀ f, ∑ k : Fin 3, θ (f,k)=Real.pi) ∧
      (∀ v, (∑ i : F × Fin 3, if vertex i=v then θ i else 0)=target v) ∧
      (∀ v, 0<r v) ∧ (∀ f, 0<q f) ∧
      ∀ i, Real.tan (θ i/2)=q i.1/r (vertex i) := by
  classical
  let L := cornerConstraint vertex
  let b : F ⊕ V → ℝ := Sum.elim (fun _ => Real.pi) target
  have hsL : ∀ j, L j s=b j := by
    intro j
    cases j with
    | inl f => simpa [L,b,cornerConstraint,faceCornerSum,sum_apply] using hsface f
    | inr v =>
      simpa only [L,b,cornerConstraint,Sum.elim_inr,vertexCornerSum_apply] using hsvertex v
  obtain ⟨θ,c,hθ,hθL,hgrad⟩ := exists_angle_multipliers L b s hs hsL
  refine ⟨θ,(fun v => Real.exp (-c (Sum.inr v))),(fun f => Real.exp (c (Sum.inl f))),
    hθ,?_,?_,fun _ => Real.exp_pos _,fun _ => Real.exp_pos _,?_⟩
  · intro f
    simpa [L,b,cornerConstraint,faceCornerSum,sum_apply] using hθL (Sum.inl f)
  · intro v
    simpa only [L,b,cornerConstraint,Sum.elim_inr,vertexCornerSum_apply] using hθL (Sum.inr v)
  · intro i
    have he : angleGradient (θ i)=c (Sum.inl i.1)+c (Sum.inr (vertex i)) := by
      rw [hgrad, Fintype.sum_sum_type]
      simp only [L,cornerConstraint,Sum.elim_inl,Sum.elim_inr,
        faceCornerSum_single,vertexCornerSum_single,mul_ite,mul_one,mul_zero]
      simp [eq_comm]
    rw [← exp_angleGradient (hθ i),he,← Real.exp_sub]
    congr 1
    ring
end
end CannonPackingGeometry
end
section
noncomputable section
namespace CannonPackingGeometry
open Finset Function
variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
public def neighborFaces (R : V → F → Prop) [DecidableRel R] (S : Finset V) : Finset F :=
  univ.filter (fun f => ∃ v∈S, R v f)
omit [DecidableEq F] in
theorem weighted_hall_equiv (R : V → F → Prop) [DecidableRel R]
    (d : V → ℕ) (c : F → ℕ)
    (hcut : ∀ S : Finset V, ∑ v∈S, d v ≤ ∑ f∈neighborFaces R S, c f)
    (htotal : ∑ v, d v = ∑ f, c f) :
    ∃ e : (Σ v, Fin (d v)) ≃ (Σ f, Fin (c f)), ∀ a, R a.1 (e a).1 := by
  classical
  let A := Σ v, Fin (d v)
  let B := Σ f, Fin (c f)
  have hh : ∀ S : Finset A,
      S.card ≤ (univ.filter (fun b : B => ∃ a∈S, R a.1 b.1)).card := by
    intro S
    let T : Finset V := S.image Sigma.fst
    have hS : S ⊆ T.sigma (fun v => (univ : Finset (Fin (d v)))) := by
      intro a ha
      exact mem_sigma.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,mem_univ _⟩
    have hN : (univ.filter (fun b : B => ∃ a∈S, R a.1 b.1)) =
        (neighborFaces R T).sigma (fun f => (univ : Finset (Fin (c f)))) := by
      ext b
      constructor
      · intro hb
        obtain ⟨a,ha,hR⟩ := (mem_filter.mp hb).2
        apply Finset.mem_sigma.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,a.1,mem_image.mpr ⟨a,ha,rfl⟩,hR⟩,
          mem_univ _⟩
      · intro hb
        have hb' := Finset.mem_sigma.mp hb
        obtain ⟨v,hv,hR⟩ := (mem_filter.mp hb'.1).2
        obtain ⟨a,ha,hav⟩ := mem_image.mp hv
        apply mem_filter.mpr
        exact ⟨mem_univ _,a,ha,hav.symm ▸ hR⟩
    calc
      S.card ≤ (T.sigma (fun v => (univ : Finset (Fin (d v))))).card := card_le_card hS
      _ = ∑ v∈T, d v := by simp [card_sigma]
      _ ≤ ∑ f∈neighborFaces R T, c f := hcut T
      _ = (univ.filter (fun b : B => ∃ a∈S, R a.1 b.1)).card := by rw [hN,card_sigma]; simp only [card_univ,Fintype.card_fin]
  obtain ⟨g,hg,hgR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (a : A) (b : B) => R a.1 b.1)).mp hh
  have hcard : Fintype.card A = Fintype.card B := by
    simpa [A,B,Fintype.card_sigma] using htotal
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩),hgR⟩
theorem integer_transport (R : V → F → Prop) [DecidableRel R]
    (d : V → ℕ) (c : F → ℕ)
    (hcut : ∀ S : Finset V, ∑ v∈S, d v ≤ ∑ f∈neighborFaces R S, c f)
    (htotal : ∑ v, d v = ∑ f, c f) :
    ∃ w : V → F → ℕ,
      (∀ v, ∑ f, w v f = d v) ∧ (∀ f, ∑ v, w v f = c f) ∧
      ∀ v f, ¬R v f → w v f=0 := by
  classical
  obtain ⟨e,he⟩ := weighted_hall_equiv R d c hcut htotal
  let A := Σ v, Fin (d v)
  let B := Σ f, Fin (c f)
  let w : V → F → ℕ := fun v f =>
    ∑ a : A, if a.1=v ∧ (e a).1=f then 1 else 0
  refine ⟨w,?_,?_,?_⟩
  · intro v
    dsimp only [w]
    rw [sum_comm]
    calc
      (∑ a : A, ∑ f, if a.1=v ∧ (e a).1=f then 1 else 0) =
          ∑ a : A, if a.1=v then 1 else 0 := by
        apply sum_congr rfl
        intro a _
        by_cases ha : a.1=v <;> simp [ha]
      _ = d v := by
        change (∑ a : (Σ v, Fin (d v)), if a.1=v then 1 else 0)=d v
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ x : V, if x=v then d x else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases h : x=v <;> simp [h]
          _ = d v := by simp
  · intro f
    dsimp only [w]
    rw [sum_comm]
    calc
      (∑ a : A, ∑ v, if a.1=v ∧ (e a).1=f then 1 else 0) =
          ∑ a : A, if (e a).1=f then 1 else 0 := by
        apply sum_congr rfl
        intro a _
        by_cases ha : (e a).1=f <;> simp [ha]
      _ = ∑ b : B, if b.1=f then 1 else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = c f := by
        change (∑ b : (Σ f, Fin (c f)), if b.1=f then 1 else 0)=c f
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ x : F, if x=f then c x else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases h : x=f <;> simp [h]
          _ = c f := by simp
  · intro v f hnot
    apply sum_eq_zero
    intro a _
    split_ifs with h
    · exact (hnot (h.1 ▸ h.2 ▸ he a)).elim
    · rfl
end CannonPackingGeometry
namespace CannonPackingGeometry
open Finset Function
variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
theorem positive_transport (R : V → F → Prop) [DecidableRel R]
    (d : V → ℕ) (c : F → ℕ) (hd : ∀ v, 0<d v) (hc : ∀ f, 0<c f)
    (hactive : ∀ f, ∃ v, R v f)
    (hcut : ∀ S : Finset V, S.Nonempty → S≠univ →
      (∑ v∈S, d v) < ∑ f∈neighborFaces R S, c f)
    (htotal : ∑ v, d v = ∑ f, c f) :
    ∃ w : V → F → ℝ,
      (∀ v f, R v f → 0<w v f) ∧ (∀ v f, ¬R v f → w v f=0) ∧
      (∀ v, ∑ f, w v f = d v) ∧ (∀ f, ∑ v, w v f = c f) := by
  classical
  let dv : V → ℕ := fun v => ∑ f, if R v f then 1 else 0
  let df : F → ℕ := fun f => ∑ v, if R v f then 1 else 0
  let E : ℕ := ∑ v, dv v
  let Q : ℕ := E+1
  have hQ : 0<Q := Nat.succ_pos _
  have hE : ∑ f, df f=E := by dsimp [E,dv,df]; rw [sum_comm]
  have hdv (v : V) : dv v ≤ Q*d v := by
    have hh : dv v≤E := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
    have hp : 1≤d v := hd v
    have hQE : E<Q := Nat.lt_succ_self _
    nlinarith
  have hdf (f : F) : df f ≤ Q*c f := by
    have hh : df f≤E := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ f)).trans_eq hE
    have hp : 1≤c f := hc f
    have hQE : E<Q := Nat.lt_succ_self _
    nlinarith
  let D : V → ℕ := fun v => Q*d v-dv v
  let C : F → ℕ := fun f => Q*c f-df f
  have hD (S : Finset V) : (∑ v∈S,D v)+(∑ v∈S,dv v)=Q*(∑ v∈S,d v) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun v _ => Nat.sub_add_cancel (hdv v))
  have hC (T : Finset F) : (∑ f∈T,C f)+(∑ f∈T,df f)=Q*(∑ f∈T,c f) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun f _ => Nat.sub_add_cancel (hdf f))
  have hfull : ∑ v,D v=∑ f,C f := by
    have hv := hD univ
    have hf := hC univ
    rw [hE,←htotal] at hf
    change (∑ v,D v)+E=Q*(∑ v,d v) at hv
    omega
  have hrescut (S : Finset V) : ∑ v∈S,D v ≤ ∑ f∈neighborFaces R S,C f := by
    by_cases hs : S=∅
    · subst S
      simp
    by_cases ht : S=univ
    · subst S
      have hn : neighborFaces R univ=univ := by
        ext f
        simp only [neighborFaces,mem_filter,mem_univ,true_and]
        exact iff_true_intro (by obtain ⟨v,hv⟩ := hactive f; exact ⟨v,hv⟩)
      rw [hn]
      exact hfull.le
    have hgap := hcut S (nonempty_iff_ne_empty.mpr hs) ht
    have hmul := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt hgap)
    simp only [Nat.succ_eq_add_one,mul_add,mul_one] at hmul
    have hv := hD S
    have hf := hC (neighborFaces R S)
    have hde : ∑ f∈neighborFaces R S, df f ≤ E := by
      rw [←hE]
      exact sum_le_sum_of_subset (subset_univ _)
    have hQE : E<Q := Nat.lt_succ_self _
    rw [←hv,←hf] at hmul
    omega
  obtain ⟨w,hwv,hwf,hwzero⟩ := integer_transport R D C hrescut hfull
  let p : V → F → ℕ := fun v f => w v f + if R v f then 1 else 0
  have hpv (v : V) : ∑ f,p v f=Q*d v := by
    simp only [p,sum_add_distrib,hwv]
    exact Nat.sub_add_cancel (hdv v)
  have hpf (f : F) : ∑ v,p v f=Q*c f := by
    simp only [p,sum_add_distrib,hwf]
    exact Nat.sub_add_cancel (hdf f)
  have hpzero (v : V) (f : F) (h : ¬R v f) : p v f=0 := by simp [p,h,hwzero v f h]
  refine ⟨fun v f => (p v f : ℝ)/(Q:ℝ),?_,?_,?_,?_⟩
  · intro v f hR
    apply div_pos
    · exact_mod_cast (show 0<p v f by simp [p,hR])
    · exact_mod_cast hQ
  · intro v f hR
    change (p v f : ℝ)/(Q:ℝ)=0
    rw [hpzero v f hR]
    simp
  · intro v
    rw [←sum_div,←Nat.cast_sum,hpv,Nat.cast_mul]
    exact mul_div_cancel_left₀ (d v : ℝ) (by exact_mod_cast hQ.ne')
  · intro f
    rw [←sum_div,←Nat.cast_sum,hpf,Nat.cast_mul]
    exact mul_div_cancel_left₀ (c f : ℝ) (by exact_mod_cast hQ.ne')
end CannonPackingGeometry
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.StrictCutsGiveAngles ===
section
section
section
section
section
noncomputable section
namespace CannonPackingGeometry
open Finset Set Function
variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
theorem strict_cuts_give_angles (vertex : F × Fin 3 → V)
    (hinj : ∀ f, Injective (fun k => vertex (f,k)))
    (d : V → ℕ) (hd : ∀ v, 0<d v)
    (hcut : ∀ S : Finset V, S.Nonempty → S≠Finset.univ →
      (∑ v∈S,d v) < 3 * (neighborFaces (fun v f => ∃ k, vertex (f,k)=v) S).card)
    (htotal : ∑ v,d v = 3 * Fintype.card F) :
    ∃ s : F × Fin 3 → ℝ, (∀ i, s i ∈ Ioo (0:ℝ) Real.pi) ∧
      (∀ f, ∑ k : Fin 3, s (f,k)=Real.pi) ∧
      ∀ v, (∑ i : F × Fin 3, if vertex i=v then s i else 0)=Real.pi/3*(d v:ℝ) := by
  classical
  let R : V → F → Prop := fun v f => ∃ k, vertex (f,k)=v
  obtain ⟨w,hwp,hwz,hwv,hwf⟩ := positive_transport R d (fun _ => 3) hd
    (fun _ => by norm_num) (fun f => ⟨vertex (f,0),0,rfl⟩)
    (by intro S hs ht; simpa [R,sum_const,smul_eq_mul,mul_comm] using hcut S hs ht)
    (by simpa [sum_const,smul_eq_mul,mul_comm] using htotal)
  have hface (f : F) : ∑ k : Fin 3, w (vertex (f,k)) f=3 := by
    calc
      _ = ∑ v, w v f := Fintype.sum_of_injective (fun k => vertex (f,k)) (hinj f)
        _ _ (fun v hv => hwz v f hv) (fun _ => rfl)
      _ = 3 := by simpa using hwf f
  have hpos (f : F) (k : Fin 3) : 0<w (vertex (f,k)) f := hwp _ _ ⟨k,rfl⟩
  have hlt (f : F) (k : Fin 3) : w (vertex (f,k)) f<3 := by
    have hh := hface f
    simp only [Fin.sum_univ_three] at hh
    have h0 := hpos f 0
    have h1 := hpos f 1
    have h2 := hpos f 2
    fin_cases k
    · change w (vertex (f,0)) f<3
      linarith
    · change w (vertex (f,1)) f<3
      linarith
    · change w (vertex (f,2)) f<3
      linarith
  have hvertex (v : V) (f : F) :
      ∑ k : Fin 3, (if vertex (f,k)=v then w (vertex (f,k)) f else 0)=w v f := by
    calc
      _ = ∑ u : V, if u=v then w u f else 0 := by
        apply Fintype.sum_of_injective (fun k => vertex (f,k)) (hinj f)
        · intro u hu
          by_cases huv : u=v
          · subst u
            simp [hwz v f hu]
          · simp [huv]
        · intro k
          rfl
      _ = w v f := by simp
  let s : F × Fin 3 → ℝ := fun i => Real.pi/3*w (vertex i) i.1
  refine ⟨s,?_,?_,?_⟩
  · rintro ⟨f,k⟩
    have hp : 0<Real.pi/3 := div_pos Real.pi_pos (by norm_num)
    constructor
    · exact mul_pos hp (hpos f k)
    · have hh := mul_lt_mul_of_pos_left (hlt f k) hp
      dsimp [s]
      nlinarith
  · intro f
    change (∑ k : Fin 3, Real.pi/3*w (vertex (f,k)) f)=Real.pi
    rw [←mul_sum,hface]
    ring
  · intro v
    have hi (i : F × Fin 3) :
        (if vertex i=v then s i else 0) = Real.pi/3*(if vertex i=v then w (vertex i) i.1 else 0) := by
      by_cases h : vertex i=v <;> simp [s,h]
    simp_rw [hi]
    rw [←mul_sum,Fintype.sum_prod_type]
    simp_rw [hvertex]
    rw [hwv]
end CannonPackingGeometry
end
end
namespace CannonPackingGeometry
open Set Function
variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
theorem strict_cuts_give_radii (vertex : F × Fin 3 → V)
    (hinj : ∀ f, Injective (fun k => vertex (f,k)))
    (d : V → ℕ) (hd : ∀ v, 0<d v)
    (hcut : ∀ S : Finset V, S.Nonempty → S≠Finset.univ →
      (∑ v∈S,d v) < 3 * (neighborFaces (fun v f => ∃ k, vertex (f,k)=v) S).card)
    (htotal : ∑ v,d v = 3 * Fintype.card F) :
    ∃ (θ : F × Fin 3 → ℝ) (r : V → ℝ) (q : F → ℝ),
      (∀ i, θ i ∈ Ioo (0:ℝ) Real.pi) ∧
      (∀ f, ∑ k : Fin 3, θ (f,k)=Real.pi) ∧
      (∀ v, (∑ i : F × Fin 3, if vertex i=v then θ i else 0)=Real.pi/3*(d v:ℝ)) ∧
      (∀ v, 0<r v) ∧ (∀ f, 0<q f) ∧
      ∀ i, Real.tan (θ i/2)=q i.1/r (vertex i) := by
  obtain ⟨s,hs,hsf,hsv⟩ := strict_cuts_give_angles vertex hinj d hd hcut htotal
  exact coherent_angles_give_radii vertex (fun v => Real.pi/3*(d v:ℝ)) s hs hsf hsv
end CannonPackingGeometry
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.HomeomorphComponents ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonFaceIncidence
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
public noncomputable def homeomorphComponents (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y :=
  Equiv.ofBijective e.continuous.connectedComponentsMap
    (e.isQuotientMap.isCoinducing.connectedComponentsMap_bijective (fun y => by
      have he : e ⁻¹' {y}={e.symm y} := by
        ext x
        exact ⟨fun h => by simpa using congrArg e.symm h, fun h => by
          change x=e.symm y at h
          rw [h]
          exact e.apply_symm_apply y⟩
      rw [he]
      exact isConnected_singleton))
public noncomputable def componentsDeletionEquiv (V : Set X) (S : Set X)
    [DiscreteTopology (ConnectedComponents V)] :
    ConnectedComponents (V\S : Set X) ≃
      Σ d : ConnectedComponents V, ConnectedComponents (region V ConnectedComponents.mk d\S : Set X) := by
  let U (d : ConnectedComponents V) : Set (V\S : Set X) :=
    {x | x.val∈region V ConnectedComponents.mk d}
  let π : (V\S : Set X) → ConnectedComponents V := fun x => ConnectedComponents.mk ⟨x.val,x.property.1⟩
  have hπ : Continuous π := ConnectedComponents.continuous_coe.comp (continuous_subtype_val.subtype_mk _)
  have hU (d : ConnectedComponents V) : U d=π ⁻¹' {d} := by
    ext x
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨x.property.1,h⟩
  have hcl (d : ConnectedComponents V) : IsClopen (U d) := by
    rw [hU]
    exact (isClopen_discrete {d}).preimage hπ
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro d e hde
    apply Set.disjoint_left.mpr
    intro x hd he
    exact hde (hd.2.symm.trans he.2)
  have hcover : ⋃ d,U d=univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨π x,x.property.1,rfl⟩
  let E (d : ConnectedComponents V) : U d ≃ₜ (region V ConnectedComponents.mk d\S : Set X) :=
    { toFun := fun z => ⟨z.val.val,z.property,z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,(region_subset _ _ d z.property.1),z.property.2⟩,z.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact (ConnectedComponents.equivOfIsClopen hcl hdis hcover).trans
    (Equiv.sigmaCongrRight fun d => homeomorphComponents (E d))
lemma region_disjoint_components (V : Set X) {d e : ConnectedComponents V} (hne : d≠e) :
    Disjoint (region V ConnectedComponents.mk d) (region V ConnectedComponents.mk e) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (hx.2.symm.trans hy.2)
lemma connected_components_card_one {U : Set X} (h : IsConnected U) :
    Nat.card (ConnectedComponents U)=1 := by
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp h
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
end CannonFaceIncidence
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.OtherComponentDeleteArc ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal
lemma other_component_delete_arc (K : Set ℂ) (a : Arc ℂ) (d : ConnectedComponents (Kᶜ : Set ℂ))
    (h₀ : a 0∈K ∨ a 0∈region Kᶜ ConnectedComponents.mk d)
    (h₁ : a 1∈K ∨ a 1∈region Kᶜ ConnectedComponents.mk d)
    (hU : a '' Ioo (0:I) 1⊆region Kᶜ ConnectedComponents.mk d)
    (e : ConnectedComponents (Kᶜ : Set ℂ)) (hed : e≠d) :
    region Kᶜ ConnectedComponents.mk e\range a=region Kᶜ ConnectedComponents.mk e := by
  apply sdiff_eq_left.mpr
  apply Set.disjoint_left.mpr
  rintro x hx ⟨t,rfl⟩
  have hn : a t∉region Kᶜ ConnectedComponents.mk d :=
    Set.disjoint_left.mp (region_disjoint_components Kᶜ hed) hx
  by_cases ht₀ : t=0
  · subst t
    exact h₀.elim hx.1 hn
  by_cases ht₁ : t=1
  · subst t
    exact h₁.elim hx.1 hn
  exact hn (hU ⟨t,⟨lt_of_le_of_ne (nonneg t) (Ne.symm ht₀),lt_of_le_of_ne (le_one t) ht₁⟩,rfl⟩)
theorem leaf_face_count (K : Set ℂ) (hK : IsClosed K)
    [Finite (ConnectedComponents (Kᶜ : Set ℂ))]
    (a : Arc ℂ) (Q : Finset (ℂ × ℂ)) (ha : range a⊆⋃q∈Q,segment ℝ q.1 q.2)
    (d : ConnectedComponents (Kᶜ : Set ℂ))
    (h₀ : a 0∈region Kᶜ ConnectedComponents.mk d) (h₁ : a 1∈K)
    (hU : a '' Ioo (0:I) 1⊆region Kᶜ ConnectedComponents.mk d) :
    Nat.card (ConnectedComponents ((K∪range a)ᶜ : Set ℂ))=
      Nat.card (ConnectedComponents (Kᶜ : Set ℂ)) := by
  classical
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hK.isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (Kᶜ : Set ℂ)) := inferInstance
  let _ := Fintype.ofFinite (ConnectedComponents (Kᶜ : Set ℂ))
  have hconn (e : ConnectedComponents (Kᶜ : Set ℂ)) :
      IsConnected (region Kᶜ ConnectedComponents.mk e\range a) := by
    by_cases hed : e=d
    · subst e
      exact tame_slit_connected a Q ha
        (region_isOpen hK.isOpen_compl ConnectedComponents.continuous_coe d)
        (component_region_connected Kᶜ d).isPreconnected h₀ hU (fun h => h.1 h₁)
    · rw [other_component_delete_arc K a d (Or.inr h₀) (Or.inl h₁) hU e hed]
      exact component_region_connected Kᶜ e
  let _ (e : ConnectedComponents (Kᶜ : Set ℂ)) : ConnectedSpace
      (region Kᶜ ConnectedComponents.mk e\range a : Set ℂ) := isConnected_iff_connectedSpace.mp (hconn e)
  have heq : (K∪range a)ᶜ=Kᶜ\range a := by ext z; simp
  rw [heq,Nat.card_congr (componentsDeletionEquiv Kᶜ (range a)),Nat.card_sigma]
  simp only [connected_components_card_one (hconn _),Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
theorem crosscut_face_count (P Q : Finset (ℂ × ℂ))
    (hK : IsPreconnected (⋃p∈P,segment ℝ p.1 p.2))
    [Finite (ConnectedComponents ((⋃p∈P,segment ℝ p.1 p.2)ᶜ : Set ℂ))]
    (a : Arc ℂ) (ha : range a⊆⋃q∈Q,segment ℝ q.1 q.2)
    (d : ConnectedComponents ((⋃p∈P,segment ℝ p.1 p.2)ᶜ : Set ℂ))
    (h₀ : a 0∈⋃p∈P,segment ℝ p.1 p.2) (h₁ : a 1∈⋃p∈P,segment ℝ p.1 p.2)
    (hU : a '' Ioo (0:I) 1⊆region _ ConnectedComponents.mk d) :
    Nat.card (ConnectedComponents (((⋃p∈P,segment ℝ p.1 p.2)∪range a)ᶜ : Set ℂ))=
      Nat.card (ConnectedComponents ((⋃p∈P,segment ℝ p.1 p.2)ᶜ : Set ℂ))+1 := by
  classical
  let K : Set ℂ := ⋃p∈P,segment ℝ p.1 p.2
  have hKc : IsClosed K := isClosed_biUnion_finset fun p _ => CannonSegmentCones.segment_closed p.1 p.2
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hKc.isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (Kᶜ : Set ℂ)) := inferInstance
  let _ := Fintype.ofFinite (ConnectedComponents (Kᶜ : Set ℂ))
  obtain ⟨l,hl⟩ := connected_graph_crosscut P Q hK a ha h₀ h₁
    (region_isOpen hKc.isOpen_compl ConnectedComponents.continuous_coe d)
    (component_region_connected Kᶜ d).isPreconnected (region_subset _ _ d) hU
  let _ : Finite (ConnectedComponents (region Kᶜ ConnectedComponents.mk d\range a : Set ℂ)) :=
    Finite.of_equiv Bool l
  have hcd : Nat.card (ConnectedComponents (region Kᶜ ConnectedComponents.mk d\range a : Set ℂ))=2 :=
    (Nat.card_congr l.symm).trans (by simp)
  have hother (e : ConnectedComponents (Kᶜ : Set ℂ)) (hed : e≠d) :
      IsConnected (region Kᶜ ConnectedComponents.mk e\range a) := by
    rw [other_component_delete_arc K a d (Or.inl h₀) (Or.inl h₁) hU e hed]
    exact component_region_connected Kᶜ e
  let _ (e : ConnectedComponents (Kᶜ : Set ℂ)) :
      Finite (ConnectedComponents (region Kᶜ ConnectedComponents.mk e\range a : Set ℂ)) := by
    by_cases he : e=d
    · subst e; infer_instance
    · let _ : ConnectedSpace (region Kᶜ ConnectedComponents.mk e\range a : Set ℂ) :=
        isConnected_iff_connectedSpace.mp (hother e he)
      infer_instance
  have heq : (K∪range a)ᶜ=Kᶜ\range a := by ext z; simp
  change Nat.card (ConnectedComponents ((K∪range a)ᶜ : Set ℂ))=Nat.card (ConnectedComponents (Kᶜ : Set ℂ))+1
  rw [heq,Nat.card_congr (componentsDeletionEquiv Kᶜ (range a)),Nat.card_sigma]
  have hcount (e : ConnectedComponents (Kᶜ : Set ℂ)) :
      Nat.card (ConnectedComponents (region Kᶜ ConnectedComponents.mk e\range a : Set ℂ))=1+if e=d then 1 else 0 := by
    by_cases he : e=d
    · subst e; simp [hcd]
    · simp [he,connected_components_card_one (hother e he)]
  simp_rw [hcount]
  simp [Finset.sum_add_distrib,Nat.card_eq_fintype_card]
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.Support ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
namespace CannonPlanarEuler
open Set Topology unitInterval CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence
variable {ι : Type*} [DecidableEq ι]
public def support (F : ι → Arc ℂ) (S : Finset ι) : Set ℂ := ⋃ i∈S,range (F i)
public def vertices (F : ι → Arc ℂ) (S : Finset ι) : Finset ℂ := by
  classical
  exact S.biUnion fun i => {F i 0,F i 1}
public def faces (F : ι → Arc ℂ) (S : Finset ι) : ℕ :=
  Nat.card (ConnectedComponents ((support F S)ᶜ : Set ℂ))
lemma support_insert (F : ι → Arc ℂ) (S : Finset ι) (i : ι) :
    support F (insert i S)=support F S∪range (F i) := by
  simp only [support,Finset.mem_insert,iUnion_iUnion_eq_or_left,union_comm]
lemma vertices_insert (F : ι → Arc ℂ) (S : Finset ι) (i : ι) :
    vertices F (insert i S)=insert (F i 0) (insert (F i 1) (vertices F S)) := by
  classical
  ext x
  simp only [vertices,Finset.biUnion_insert,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto
omit [DecidableEq ι] in
lemma support_closed (F : ι → Arc ℂ) (S : Finset ι) : IsClosed (support F S) :=
  isClosed_biUnion_finset fun i _ => (F i).compact_range.isClosed
omit [DecidableEq ι] in
lemma mem_vertices (F : ι → Arc ℂ) (S : Finset ι) (x : ℂ) :
    x∈vertices F S ↔ ∃ i∈S,F i 0=x ∨ F i 1=x := by
  classical
  simp [vertices,eq_comm]
omit [DecidableEq ι] in
lemma vertices_subset (F : ι → Arc ℂ) (S : Finset ι) : (vertices F S:Set ℂ)⊆support F S := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := (mem_vertices F S x).mp hx
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)⟩⟩
omit [DecidableEq ι] in
lemma support_subtype (F : ι → Arc ℂ) (S : Finset ι) :
    support F S=⋃i:S,range (F i.val) := by ext x; simp [support]
omit [DecidableEq ι] in
lemma support_tame (F : ι → Arc ℂ) (S : Finset ι) (Q : Finset (ℂ × ℂ))
    (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2) :
    ∃ P : Finset (ℂ × ℂ),support F S=⋃p∈P,segment ℝ p.1 p.2 := by
  rw [support_subtype]
  exact finite_graph_exact_segments (fun i:S => F i.val) Q (fun i => hQ i.val)
omit [DecidableEq ι] in
lemma faces_finite (F : ι → Arc ℂ) (S : Finset ι) (hS : S.Nonempty)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2) :
    Finite (ConnectedComponents ((support F S)ᶜ : Set ℂ)) := by
  let _ : Nonempty S := hS.to_subtype
  rw [support_subtype]
  exact CannonEmbeddedArc.Arc.faces_finite (fun i:S => F i.val)
    (fun _ _ h => hF (fun he => h (Subtype.ext he))) Q (fun i => hQ i.val)
omit [DecidableEq ι] in
lemma edge_interior_avoids (F : ι → Arc ℂ) (S : Finset ι)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {i : ι} (hi : i∉S) :
    F i '' Ioo (0:I) 1⊆(support F S)ᶜ := by
  rintro x ⟨t,ht,rfl⟩ hx
  simp only [support,mem_iUnion] at hx
  obtain ⟨j,hj,s,hs⟩ := hx
  have hij : i≠j := fun h => hi (h ▸ hj)
  rcases (hF hij).1 t s hs.symm |>.1 with he|he
  · exact ht.1.ne' he
  · exact ht.2.ne he
omit [DecidableEq ι] in
lemma edge_end_mem_support (F : ι → Arc ℂ) (S : Finset ι)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {i : ι} (hi : i∉S) (t : I) :
    F i t∈support F S ↔ F i t∈vertices F S := by
  constructor
  · intro h
    simp only [support,mem_iUnion] at h
    obtain ⟨j,hj,s,hs⟩ := h
    refine (mem_vertices F S (F i t)).mpr ⟨j,hj,?_⟩
    rcases (hF (show i≠j from fun h => hi (h ▸ hj))).1 t s hs.symm |>.2 with he|he
    · exact Or.inl (he ▸ hs)
    · exact Or.inr (he ▸ hs)
  · exact fun h => vertices_subset F S h
omit [DecidableEq ι] in
lemma edge_face (F : ι → Arc ℂ) (S : Finset ι)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) {i : ι} (hi : i∉S) :
    ∃ d : ConnectedComponents ((support F S)ᶜ : Set ℂ),
      F i '' Ioo (0:I) 1⊆region _ ConnectedComponents.mk d ∧
      ∀ t:I, F i t∉support F S → F i t∈region _ ConnectedComponents.mk d := by
  let _ : LocallyConnectedSpace ((support F S)ᶜ : Set ℂ) :=
    (support_closed F S).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((support F S)ᶜ : Set ℂ)) := inferInstance
  have hc : IsConnected (F i '' Ioo (0:I) 1) :=
    (isConnected_Ioo (show (0:I)<1 from zero_lt_one)).image _ (F i).continuous.continuousOn
  obtain ⟨d,hd⟩ := label_on_connected ConnectedComponents.continuous_coe hc (edge_interior_avoids F S hF hi)
  have hcl : range (F i)⊆closure (region _ ConnectedComponents.mk d) :=
    range_in_closed_of_interior (F i) isClosed_closure (fun t ht₀ ht₁ => subset_closure (hd ⟨t,⟨ht₀,ht₁⟩,rfl⟩))
  refine ⟨d,hd,fun t ht => ?_⟩
  exact closure_region_inside (support_closed F S).isOpen_compl ConnectedComponents.continuous_coe
    (hcl (mem_range_self t)) ht
lemma single_arc_faces (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (hQ : range a⊆⋃q∈Q,segment ℝ q.1 q.2) :
    Nat.card (ConnectedComponents ((range a)ᶜ : Set ℂ))=1 := by
  have hconn : IsPreconnected ({a 1}ᶜ : Set ℂ) := by
    convert CannonPlanarNeighborhood.open_preconnected_remove_point isOpen_univ isPreconnected_univ (a 1) using 1
    ext x
    simp only [mem_compl_iff,mem_singleton_iff,mem_sdiff,mem_univ,true_and]
  have ha₀ : a 0∈({a 1}ᶜ : Set ℂ) := fun h => zero_ne_one (a.injective h)
  have hUa : a '' Ioo (0:I) 1⊆({a 1}ᶜ : Set ℂ) := by
    rintro x ⟨t,ht,rfl⟩ h
    exact ht.2.ne (a.injective h)
  have hc := tame_slit_connected a Q hQ isClosed_singleton.isOpen_compl hconn ha₀ hUa (by simp)
  have heq : ({a 1}ᶜ : Set ℂ)\range a=(range a)ᶜ := by
    ext z
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun he => h (he ▸ mem_range_self 1),h⟩
  rw [heq] at hc
  exact connected_components_card_one hc
lemma attached_edge_euler (F : ι → Arc ℂ) (S : Finset ι) (hS : S.Nonempty)
    (hconn : IsPreconnected (support F S))
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    {i : ι} (hi : i∉S) (hattach : (support F S∩range (F i)).Nonempty) :
    faces F (insert i S)+(vertices F (insert i S)).card=
      faces F S+(vertices F S).card+1 := by
  classical
  let _ := faces_finite F S hS hF Q hQ
  obtain ⟨d,hd,hdend⟩ := edge_face F S hF hi
  have hdist : F i 0≠F i 1 := fun h => zero_ne_one ((F i).injective h)
  have hatt : F i 0∈support F S ∨ F i 1∈support F S := by
    obtain ⟨x,hx,t,rfl⟩ := hattach
    by_cases ht₀ : t=0
    · exact Or.inl (ht₀ ▸ hx)
    by_cases ht₁ : t=1
    · exact Or.inr (ht₁ ▸ hx)
    exact (edge_interior_avoids F S hF hi ⟨t,⟨lt_of_le_of_ne (nonneg t) (Ne.symm ht₀),
      lt_of_le_of_ne (le_one t) ht₁⟩,rfl⟩ hx).elim
  by_cases h₀ : F i 0∈support F S
  · have hv₀ := (edge_end_mem_support F S hF hi 0).mp h₀
    by_cases h₁ : F i 1∈support F S
    · have hv₁ := (edge_end_mem_support F S hF hi 1).mp h₁
      obtain ⟨P,hP⟩ := support_tame F S Q hQ
      have hf : faces F (insert i S)=faces F S+1 := by
        unfold faces
        rw [support_insert]
        have aux : ∀ d : ConnectedComponents ((support F S)ᶜ : Set ℂ),
            F i '' Ioo (0:I) 1⊆region _ ConnectedComponents.mk d →
            F i 0∈support F S → F i 1∈support F S →
            Nat.card (ConnectedComponents ((support F S∪range (F i))ᶜ : Set ℂ))=
              Nat.card (ConnectedComponents ((support F S)ᶜ : Set ℂ))+1 := by
          rw [hP]
          let _ : Finite (ConnectedComponents ((⋃p∈P,segment ℝ p.1 p.2)ᶜ : Set ℂ)) := by
            rw [←hP]
            exact faces_finite F S hS hF Q hQ
          intro e he he₀ he₁
          exact crosscut_face_count P Q (hP ▸ hconn) (F i) (hQ i) e he₀ he₁ he
        exact aux d hd h₀ h₁
      rw [hf,vertices_insert,Finset.insert_eq_of_mem hv₁,Finset.insert_eq_of_mem hv₀]
      omega
    · have hv₁ : F i 1∉vertices F S := fun h => h₁ (vertices_subset F S h)
      have hf : faces F (insert i S)=faces F S := by
        unfold faces
        rw [support_insert,←reverse_range (F i)]
        apply leaf_face_count (support F S) (support_closed F S) (F i).reverse Q
          (by simpa only [reverse_range] using hQ i) d
        · simpa only [reverse_zero] using hdend 1 h₁
        · simpa only [reverse_one] using h₀
        · rintro x ⟨t,ht,rfl⟩
          apply hd
          refine ⟨unitInterval.symm t,⟨?_,?_⟩,rfl⟩
          · change (0:ℝ)<1-(t:ℝ)
            have hh : (t:ℝ)<1 := ht.2
            linarith
          · change 1-(t:ℝ)<(1:ℝ)
            have hh : (0:ℝ)<t := ht.1
            linarith
      rw [hf,vertices_insert,Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hv₀),Finset.card_insert_of_notMem hv₁]
      omega
  · have h₁ := hatt.resolve_left h₀
    have hv₀ : F i 0∉vertices F S := fun h => h₀ (vertices_subset F S h)
    have hv₁ := (edge_end_mem_support F S hF hi 1).mp h₁
    have hf : faces F (insert i S)=faces F S := by
      unfold faces
      rw [support_insert]
      exact leaf_face_count _ (support_closed F S) (F i) Q (hQ i) d (hdend 0 h₀) h₁ hd
    rw [hf,vertices_insert,Finset.insert_eq_of_mem hv₁,Finset.card_insert_of_notMem hv₀]
    omega
omit [DecidableEq ι] in
lemma mem_support (F : ι → Arc ℂ) (S : Finset ι) (x : ℂ) :
    x∈support F S ↔ ∃ i∈S, x∈range (F i) := by simp only [support,mem_iUnion,exists_prop]
omit [DecidableEq ι] in
lemma support_mono (F : ι → Arc ℂ) {S T : Finset ι} (h : S⊆T) : support F S⊆support F T := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := (mem_support F S x).mp hx
  exact (mem_support F T x).mpr ⟨i,h hi,hx⟩
omit [DecidableEq ι] in
lemma support_nonempty (F : ι → Arc ℂ) (S : Finset ι) (hS : S.Nonempty) : (support F S).Nonempty := by
  obtain ⟨i,hi⟩ := hS
  exact ⟨F i 0,(mem_support ..).mpr ⟨i,hi,mem_range_self 0⟩⟩
lemma exists_attached_edge [Fintype ι] (F : ι → Arc ℂ) (S : Finset ι)
    (hconn : IsPreconnected (support F Finset.univ)) (hS : S.Nonempty) (hSne : S≠Finset.univ) :
    ∃ i∉S, (support F S∩range (F i)).Nonempty := by
  classical
  have hT : (Finset.univ\S).Nonempty := Finset.sdiff_nonempty.mpr (by simpa only [Finset.univ_subset_iff] using hSne)
  have hcover : support F Finset.univ⊆support F S∪support F (Finset.univ\S) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := (mem_support F _ x).mp hx
    by_cases h : i∈S
    · exact Or.inl ((mem_support F S x).mpr ⟨i,h,hi⟩)
    · exact Or.inr ((mem_support F _ x).mpr ⟨i,by simp [h],hi⟩)
  obtain ⟨u,hu⟩ := support_nonempty F S hS
  obtain ⟨v,hv⟩ := support_nonempty F (Finset.univ\S) hT
  obtain ⟨x,_,hxS,hxT⟩ := isPreconnected_closed_iff.mp hconn
    (support F S) (support F (Finset.univ\S)) (support_closed F S) (support_closed F _)
    hcover ⟨u,support_mono F (Finset.subset_univ S) hu,hu⟩
      ⟨v,support_mono F (Finset.subset_univ _) hv,hv⟩
  obtain ⟨i,hi,hix⟩ := (mem_support F _ x).mp hxT
  exact ⟨i,(Finset.mem_sdiff.mp hi).2,x,hxS,hix⟩
theorem planar_euler [Fintype ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hconn : IsPreconnected (support F Finset.univ)) :
    faces F Finset.univ+(vertices F Finset.univ).card=Fintype.card ι+2 := by
  classical
  let good : Finset ι → Prop := fun S => S.Nonempty ∧ IsPreconnected (support F S) ∧
    faces F S+(vertices F S).card=S.card+2
  let A : Finset (Finset ι) := Finset.univ.powerset.filter good
  have hA (S : Finset ι) : S∈A ↔ good S := by simp [A]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hsupp : support F {i}=range (F i) := by
    simp only [support,Finset.mem_singleton,iUnion_iUnion_eq_left]
  have hv : (vertices F {i}).card=2 := by
    have hn : F i 0≠F i 1 := fun h => zero_ne_one ((F i).injective h)
    simp [vertices,hn]
  have hf : faces F {i}=1 := by
    unfold faces
    rw [hsupp]
    exact single_arc_faces (F i) Q (hQ i)
  have hg : good {i} := ⟨Finset.singleton_nonempty _,hsupp ▸ isPreconnected_range (F i).continuous,by simp [hf,hv]⟩
  obtain ⟨S,hSA,hmax⟩ := A.exists_max_image Finset.card ⟨{i},(hA {i}).mpr hg⟩
  obtain ⟨hSne,hSC,hSE⟩ := (hA S).mp hSA
  have hSuniv : S=Finset.univ := by
    by_contra hn
    obtain ⟨j,hj,hjS⟩ := exists_attached_edge F S hconn hSne hn
    have hnew : good (insert j S) := by
      refine ⟨Finset.insert_nonempty ..,?_,?_⟩
      · rw [support_insert]
        exact hSC.union' hjS (isPreconnected_range (F j).continuous)
      · rw [attached_edge_euler F S hSne hSC hF Q hQ hj hjS,hSE,Finset.card_insert_of_notMem hj]
    have hm := hmax (insert j S) ((hA _).mpr hnew)
    rw [Finset.card_insert_of_notMem hj] at hm
    omega
  subst S
  simpa only [Finset.card_univ] using hSE
end CannonPlanarEuler
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FreeArcDeleteConnected ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal
theorem free_arc_delete_connected (a : Arc ℂ) (Q : Finset (ℂ × ℂ))
    (ha : range a⊆⋃q∈Q,segment ℝ q.1 q.2)
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    (h₀ : a 0∈U) (hI : a '' Ioo (0:I) 1⊆U) : IsConnected (U\range a) := by
  have hc := CannonPlanarNeighborhood.open_preconnected_remove_point hU hconn (a 1)
  have h := tame_slit_connected a Q ha (hU.sdiff isClosed_singleton) hc
    (show a 0∈U\{a 1} from ⟨h₀,a.endpoints_ne⟩)
    (show a '' Ioo (0:I) 1⊆U\{a 1} from by
      rintro x ⟨t,ht,rfl⟩
      exact ⟨hI ⟨t,ht,rfl⟩,fun he => ht.2.ne (a.injective he)⟩)
    (fun h => h.2 rfl)
  have he : (U\{a 1})\range a=U\range a := by
    ext x
    simp only [mem_sdiff,mem_singleton_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hx => h.2 ⟨1,hx.symm⟩⟩,h.2⟩⟩
  rwa [he] at h
lemma compatible_pair_complement (a b : Arc ℂ) (hab : Compatible a b)
    (Q : Finset (ℂ × ℂ)) (ha : range a⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hb : range b⊆⋃q∈Q,segment ℝ q.1 q.2) : IsConnected ((range a∪range b)ᶜ : Set ℂ) := by
  have hac : IsConnected ((range a)ᶜ : Set ℂ) := by
    simpa only [sdiff_eq_compl_inter,inter_univ] using free_arc_delete_connected a Q ha isOpen_univ isPreconnected_univ (mem_univ _) (subset_univ _)
  have hI : b '' Ioo (0:I) 1⊆(range a)ᶜ := by
    rintro x ⟨t,ht,rfl⟩ ⟨s,hs⟩
    exact ((hab.1 s t hs).2).elim (fun h => ht.1.ne' h) (fun h => ht.2.ne h)
  have hf : b 0∉range a ∨ b 1∉range a := by
    by_contra hn
    push Not at hn
    exact b.endpoints_ne (hab.2 ⟨hn.1,mem_range_self 0⟩ ⟨hn.2,mem_range_self 1⟩)
  rcases hf with h₀|h₁
  · have h := free_arc_delete_connected b Q hb a.compact_range.isClosed.isOpen_compl hac.isPreconnected h₀ hI
    simpa only [compl_union,sdiff_eq_compl_inter,inter_comm] using h
  · have hI' : b.reverse '' Ioo (0:I) 1⊆(range a)ᶜ := by
      rintro x ⟨t,ht,rfl⟩
      apply hI
      refine ⟨unitInterval.symm t,⟨?_,?_⟩,rfl⟩
      · simpa only [unitInterval.symm_one] using (unitInterval.symm_lt_symm.mpr ht.2)
      · simpa only [unitInterval.symm_zero] using (unitInterval.symm_lt_symm.mpr ht.1)
    have h := free_arc_delete_connected b.reverse Q (by simpa only [reverse_range] using hb)
      a.compact_range.isClosed.isOpen_compl hac.isPreconnected (by rw [reverse_zero]; exact h₁) hI'
    simpa only [reverse_range,compl_union,sdiff_eq_compl_inter,inter_comm] using h
variable {ι : Type*} [Finite ι]
omit [Finite ι] in
lemma at_most_two_edges_complement (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (S : Finset ι) (hS : S.card≤2) : IsPreconnected ((⋃i∈S,range (F i))ᶜ : Set ℂ) := by
  classical
  rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with h|h|h
  · have he := Finset.card_eq_zero.mp h
    subst S
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty,compl_empty] using
      (isPreconnected_univ : IsPreconnected (univ : Set ℂ))
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    simpa only [Finset.mem_singleton,iUnion_iUnion_eq_left,sdiff_eq_compl_inter,inter_univ] using
      (free_arc_delete_connected (F i) Q (hQ i) isOpen_univ isPreconnected_univ
        (mem_univ _) (subset_univ _)).isPreconnected
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.mem_insert,Finset.mem_singleton,iUnion_iUnion_eq_or_left,iUnion_iUnion_eq_left] using
      (compatible_pair_complement (F i) (F j) (hF hij) Q (hQ i) (hQ j)).isPreconnected
theorem face_edges_card_three (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hcard : 3≤Nat.card ι) (d : Faces F) : 3≤Nat.card (regionEdges F ConnectedComponents.mk d) := by
  classical
  let _ := Fintype.ofFinite ι
  let K := ⋃ i,range (F i)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hK.isOpen_compl.locallyConnectedSpace
  let S : Finset ι := (regionEdges F ConnectedComponents.mk d).toFinite.toFinset
  have hS (i : ι) : i∈S ↔ i∈regionEdges F ConnectedComponents.mk d := by simp [S]
  have hSc : S.card=Nat.card (regionEdges F ConnectedComponents.mk d) := by
    rw [Nat.card_eq_fintype_card]
    exact Set.Finite.card_toFinset _
  by_contra hn
  have hsmall : S.card≤2 := by omega
  have hnot : ∃ i,i∉S := by
    by_contra hh
    push Not at hh
    have hall : S=Finset.univ := Finset.eq_univ_of_forall hh
    rw [hall,Finset.card_univ] at hsmall
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  obtain ⟨i,hi⟩ := hnot
  let T := ⋃ j∈S,range (F j)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (F j).compact_range.isClosed
  have hTK : T⊆K := by rintro x hx; obtain ⟨j,_,hx⟩ := mem_iUnion₂.mp hx; exact mem_iUnion.mpr ⟨j,hx⟩
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht : t≠0 ∧ t≠1 := by constructor <;> intro h <;> have he := congrArg Subtype.val h <;> norm_num [t] at he
  have hne : (K\T).Nonempty := by
    refine ⟨F i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩,?_⟩
    intro hh
    obtain ⟨j,hj,u,hu⟩ := mem_iUnion₂.mp hh
    have hij : i≠j := fun h => hi (h ▸ hj)
    exact ((hF hij).1 t u hu.symm).1.elim ht.1 ht.2
  obtain ⟨x,hxK,hxT,hx⟩ := region_boundary_hits hK hT hTK
    (at_most_two_edges_complement F hF Q hQ S hsmall) hne
    ConnectedComponents.continuous_coe d (face_nonempty F d)
  have hcl := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d
  change x∈closure (region (⋃ j,range (F j))ᶜ ConnectedComponents.mk d) at hx
  rw [hcl] at hx
  rcases hx with hx|hx
  · exact hx.1 hxK
  · apply hxT
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j,(hS j).mpr hj,hx⟩
lemma face_finite [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2) : Finite (Faces F) := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  obtain ⟨f,hf⟩ := tame_face_labels_surjection F hF Q hQ
    ConnectedComponents.continuous_coe ConnectedComponents.surjective_coe
  exact Finite.of_surjective f hf
theorem total_face_incidence_le (F : ι → Arc ℂ) [Fintype ι] [Fintype (Faces F)]
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2) :
    (∑ d : Faces F,Nat.card (regionEdges F ConnectedComponents.mk d))≤2*Nat.card ι := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let R (i : ι) := {d : Faces F | i∈regionEdges F ConnectedComponents.mk d}
  have hR (i : ι) : Nat.card (R i)≤2 := by
    obtain ⟨labels,hl⟩ := tame_edge_incident_labels F hF Q hQ ConnectedComponents.continuous_coe i
    have hs : R i⊆range labels := by
      rintro d ⟨t,ht₀,ht₁,hd⟩
      rw [hl t ht₀ ht₁] at hd
      exact hd
    have h1 := Nat.card_mono (toFinite (range labels)) hs
    have h2 : Nat.card (range labels)≤Nat.card Bool :=
      Nat.card_le_card_of_surjective (fun b => (⟨labels b,mem_range_self b⟩ : range labels)) (by
        rintro ⟨d,⟨b,rfl⟩⟩; exact ⟨b,rfl⟩)
    exact h1.trans (by simpa using h2)
  let e : (Σ d : Faces F,regionEdges F ConnectedComponents.mk d) ≃ Σ i : ι,R i :=
    { toFun := fun ⟨d,i⟩ => ⟨i.val,⟨d,i.property⟩⟩
      invFun := fun ⟨i,d⟩ => ⟨d.val,⟨i,d.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _=Nat.card (Σ d : Faces F,regionEdges F ConnectedComponents.mk d) := (Nat.card_sigma).symm
    _=Nat.card (Σ i : ι,R i) := Nat.card_congr e
    _=∑ i : ι,Nat.card (R i) := Nat.card_sigma
    _≤∑ _ : ι,2 := Finset.sum_le_sum (fun i _ => hR i)
    _=2*Nat.card ι := by simp [Nat.card_eq_fintype_card,mul_comm]
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.TamePairJordanRegions ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
theorem tame_pair_jordan_regions (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q∈Q, segment ℝ q.1 q.2) :
    ∃ R : Bool → Set ℂ,
      (∀ i, IsOpen (R i) ∧ IsConnected (R i) ∧
        closure (R i)=R i ∪ (range a∪range b) ∧ frontier (R i)=range a∪range b) ∧
      Disjoint (R false) (R true) ∧ R false∪R true=(range a∪range b)ᶜ := by
  let K : Set ℂ := range a∪range b
  have hK : IsClosed K := a.compact_range.isClosed.union b.compact_range.isClosed
  let _ : LocallyConnectedSpace (Kᶜ : Set ℂ) := hK.isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (Kᶜ : Set ℂ)) := inferInstance
  obtain ⟨l,hl⟩ := tame_pair_jordan a b hab₀ hab₁ hc Q ha hb
  let R := fun i => region Kᶜ ConnectedComponents.mk (l i)
  have hRsub (i) : R i⊆Kᶜ := region_subset _ _ _
  have hRclose (i) : closure (R i)=R i∪K := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxK : x∈K
      · exact Or.inr hxK
      · exact Or.inl (closure_region_inside hK.isOpen_compl ConnectedComponents.continuous_coe hx hxK)
    · apply union_subset subset_closure
      intro x hx
      show l i∈incident _ ConnectedComponents.mk x
      rw [hl x hx]
      exact mem_range_self i
  refine ⟨R,fun i => ⟨region_isOpen hK.isOpen_compl ConnectedComponents.continuous_coe _,
    component_region_connected _ _,hRclose i,?_⟩,
    component_regions_disjoint _ (l.injective.ne (by decide)),?_⟩
  · rw [frontier, (region_isOpen hK.isOpen_compl ConnectedComponents.continuous_coe (l i)).interior_eq,
      hRclose i]
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hx,hn⟩
      exact hx.resolve_left hn
    · intro hx
      exact ⟨Or.inr hx,fun h => hRsub i h hx⟩
  · apply Subset.antisymm (union_subset (hRsub false) (hRsub true))
    intro x hx
    obtain ⟨i,hi⟩ := l.surjective (ConnectedComponents.mk ⟨x,hx⟩)
    cases i
    · exact Or.inl ⟨hx,hi.symm⟩
    · exact Or.inr ⟨hx,hi.symm⟩
theorem connected_obstacle_jordan_side {K : Set ℂ} (hK : IsConnected K) (hKclosed : IsClosed K)
    (a b : Arc ℂ) (hab₀ : a 0=b 0) (hab₁ : a 1=b 1)
    (hc : ∀ s t, a s=b t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1))
    (Q : Finset (ℂ × ℂ))
    (ha : range a ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    (hb : range b ⊆ ⋃ q∈Q, segment ℝ q.1 q.2)
    (hCK : range a∪range b ⊆ Kᶜ) :
    ∃ R : Set ℂ, IsOpen R ∧ IsConnected R ∧ frontier R=range a∪range b ∧
      closure R=R∪(range a∪range b) ∧
      closure R ⊆ connectedComponentIn Kᶜ (a 0) := by
  let C : Set ℂ := range a∪range b
  have hC : IsClosed C := a.compact_range.isClosed.union b.compact_range.isClosed
  let _ : LocallyConnectedSpace (Cᶜ : Set ℂ) := hC.isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents (Cᶜ : Set ℂ)) := inferInstance
  obtain ⟨l,hl⟩ := tame_pair_jordan a b hab₀ hab₁ hc Q ha hb
  have hKC : closure K⊆Cᶜ := by
    rw [hKclosed.closure_eq]
    intro point hpoint hpointC
    exact hCK hpointC hpoint
  obtain ⟨d,hd⟩ := label_on_connected ConnectedComponents.continuous_coe hK.closure hKC
  let i := l.symm d
  let R := region Cᶜ ConnectedComponents.mk (l (!i))
  have hRopen : IsOpen R := region_isOpen hC.isOpen_compl ConnectedComponents.continuous_coe _
  have hRconn : IsConnected R := component_region_connected _ _
  have hRi : R⊆Kᶜ := by
    intro x hx hxK
    obtain ⟨_,he⟩ := hd (subset_closure hxK)
    obtain ⟨_,he'⟩ := hx
    have hh : (!i)=i := l.injective (he'.symm.trans (he.trans (l.apply_symm_apply d).symm))
    cases i <;> simp at hh
  have hRcl : closure R=R∪C := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxC : x∈C
      · exact Or.inr hxC
      · exact Or.inl (closure_region_inside hC.isOpen_compl ConnectedComponents.continuous_coe hx hxC)
    · apply union_subset subset_closure
      intro x hx
      show l (!i)∈incident _ ConnectedComponents.mk x
      rw [hl x hx]
      exact mem_range_self _
  have hclsub : closure R⊆Kᶜ := by rw [hRcl]; exact union_subset hRi hCK
  have hxcl : a 0∈closure R := by rw [hRcl]; exact Or.inr (Or.inl (mem_range_self 0))
  refine ⟨R,hRopen,hRconn,?_,hRcl,
    hRconn.isPreconnected.closure.subset_connectedComponentIn hxcl hclsub⟩
  rw [frontier,hRopen.interior_eq,hRcl]
  ext x
  simp only [mem_sdiff,mem_union]
  constructor
  · rintro ⟨hx,hn⟩
    exact hx.resolve_left hn
  · intro hx
    exact ⟨Or.inr hx,fun h => (region_subset _ _ _ h) hx⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.NoncutEdgeTwoFaces ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem noncut_edge_two_faces (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (e : ι) :
    ∃ d₀ d₁ : Faces F,d₀≠d₁ ∧ e∈regionEdges F ConnectedComponents.mk d₀ ∧
      e∈regionEdges F ConnectedComponents.mk d₁ := by
  classical
  let K := ⋃ i,range (F i)
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  obtain ⟨b,hb₀,hb₁,hbK,⟨P,hP⟩,hab⟩ := edge_on_tame_cycle F hF Q hQ hK e
  have ha' : range (F e)⊆⋃q∈Q∪P,segment ℝ q.1 q.2 := by
    intro z hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp (hQ e hz)
    exact mem_iUnion₂.mpr ⟨q,Finset.mem_union_left P hq,hzq⟩
  have hb' : range b⊆⋃q∈Q∪P,segment ℝ q.1 q.2 := by
    intro z hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp (hP hz)
    exact mem_iUnion₂.mpr ⟨q,Finset.mem_union_right Q hq,hzq⟩
  obtain ⟨R,hR,hdis,hcov⟩ := tame_pair_jordan_regions (F e) b hb₀.symm hb₁.symm hab (Q∪P) ha' hb'
  have hsub (d : Faces F) : face F d⊆R false ∨ face F d⊆R true := by
    apply (component_region_connected Kᶜ d).isPreconnected.subset_or_subset (hR false).1 (hR true).1 hdis
    rw [hcov]
    intro z hz hh
    exact hz.1 (hh.elim (fun h=>mem_iUnion.mpr ⟨e,h⟩) (fun h=>hbK h))
  have hkey (i : Bool) {z : ℂ} (hz : z∈R i) (hzK : z∉K) :
      face F (ConnectedComponents.mk ⟨z,hzK⟩)⊆R i := by
    have hzF : z∈face F (ConnectedComponents.mk ⟨z,hzK⟩) := ⟨hzK,rfl⟩
    rcases hsub (ConnectedComponents.mk ⟨z,hzK⟩) with hh|hh
    · cases i
      · exact hh
      · exact False.elim (disjoint_left.mp hdis (hh hzF) hz)
    · cases i
      · exact False.elim (disjoint_left.mp hdis hz (hh hzF))
      · exact hh
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht₀ : (0:I)<t := by change (0:ℝ)<1/2; norm_num
  have ht₁ : t<(1:I) := by change (1/2:ℝ)<1; norm_num
  have hfind (i : Bool) : ∃ d : Faces F,face F d⊆R i ∧ F e t∈closure (face F d) := by
    let B : Set (Faces F) := {d | face F d⊆R i}
    let T := ⋃ d∈B,closure (face F d)
    have hT : IsClosed T := isClosed_iUnion_of_finite fun d=>isClosed_iUnion_of_finite fun _=>isClosed_closure
    have hd : Dense (Kᶜ : Set ℂ) :=
      (complex_finite_segments_compl_dense Q).mono (compl_subset_compl.mpr (iUnion_subset hQ))
    have hinc : R i∩Kᶜ⊆T := by
      intro z hz
      exact mem_iUnion₂.mpr ⟨ConnectedComponents.mk ⟨z,hz.2⟩,hkey i hz.1 hz.2,subset_closure ⟨hz.2,rfl⟩⟩
    have hRT : R i⊆T := by
      intro z hz
      exact closure_minimal hinc hT ((hR i).1.inter_closure ⟨hz,hd z⟩)
    have hx : F e t∈closure (R i) := by
      rw [(hR i).2.2.1]
      exact Or.inr (Or.inl (mem_range_self t))
    obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp (closure_minimal hRT hT hx)
    exact ⟨d,hd,hx⟩
  obtain ⟨d₀,hd₀,hx₀⟩ := hfind false
  obtain ⟨d₁,hd₁,hx₁⟩ := hfind true
  refine ⟨d₀,d₁,?_,⟨t,ht₀,ht₁,hx₀⟩,⟨t,ht₀,ht₁,hx₁⟩⟩
  intro he
  obtain ⟨z,hz⟩ := face_nonempty F d₀
  exact disjoint_left.mp hdis (hd₀ hz) (hd₁ (he ▸ hz))
theorem noncut_total_face_incidence (F : ι → Arc ℂ) [Fintype (Faces F)]
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) :
    (∑ d : Faces F,Nat.card (regionEdges F ConnectedComponents.mk d))=2*Nat.card ι := by
  classical
  let R (i : ι) := {d : Faces F | i∈regionEdges F ConnectedComponents.mk d}
  have hR (i : ι) : 2≤Nat.card (R i) := by
    obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i
    have hn : (R i).Nontrivial := ⟨a,ha,b,hb,hab⟩
    exact (Set.one_lt_ncard (Set.toFinite _)).mpr hn
  let e : (Σ d : Faces F,regionEdges F ConnectedComponents.mk d) ≃ Σ i : ι,R i :=
    { toFun := fun ⟨d,i⟩ => ⟨i.val,⟨d,i.property⟩⟩
      invFun := fun ⟨i,d⟩ => ⟨d.val,⟨i,d.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Nat.le_antisymm (total_face_incidence_le F hF Q hQ)
  calc
    _=∑ _ : ι,2 := by simp [Nat.card_eq_fintype_card,mul_comm]
    _≤∑ i : ι,Nat.card (R i) := Finset.sum_le_sum (fun i _=>hR i)
    _=Nat.card (Σ i : ι,R i) := (Nat.card_sigma).symm
    _=Nat.card (Σ d : Faces F,regionEdges F ConnectedComponents.mk d) := (Nat.card_congr e).symm
    _=_ := Nat.card_sigma
omit [Nonempty ι] in
theorem triangle_region_edges (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (d : Faces F) (i j k : ι)
    (hcl : closure (face F d)=face F d∪(range (F i)∪range (F j)∪range (F k))) :
    regionEdges F ConnectedComponents.mk d={i,j,k} := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht₀ : (0:I)<t := by change (0:ℝ)<1/2; norm_num
  have ht₁ : t<(1:I) := by change (1/2:ℝ)<1; norm_num
  have huniq (a b : ι) (h : F a t∈range (F b)) : a=b := by
    by_contra hab
    obtain ⟨s,hs⟩ := h
    exact ((hF hab).1 t s hs.symm).1.elim ht₀.ne' ht₁.ne
  ext a
  constructor
  · intro ha
    have hx := region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe ha (mem_range_self t)
    change F a t∈closure (face F d) at hx
    rw [hcl] at hx
    rcases hx with hx|hx
    · exact False.elim (hx.1 (mem_iUnion.mpr ⟨a,mem_range_self t⟩))
    · rcases hx with (hx|hx)|hx
      · exact Or.inl (huniq a i hx)
      · exact Or.inr (Or.inl (huniq a j hx))
      · exact Or.inr (Or.inr (huniq a k hx))
  · rintro (rfl|rfl|rfl) <;> refine ⟨t,ht₀,ht₁,?_⟩ <;>
      change _∈closure (face F d) <;> rw [hcl]
    · exact Or.inr (Or.inl (Or.inl (mem_range_self t)))
    · exact Or.inr (Or.inl (Or.inr (mem_range_self t)))
    · exact Or.inr (Or.inr (mem_range_self t))
omit [Nonempty ι] in
theorem noncut_facial_vertices_edges (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (d : Faces F) :
    (faceVertices F d).card=Nat.card (regionEdges F ConnectedComponents.mk d) := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let E := regionEdges F ConnectedComponents.mk d
  let V := faceVertices F d
  let C (q : V) : Set E := {e | q.val∈range (F e.val)}
  let B (e : E) : Set V := {q | q.val∈range (F e.val)}
  have hC (q : V) : Nat.card (C q)=2 := by
    have hq := (mem_faceVertices F d q.val).mp q.property
    have hq' := hq.2
    have hcl := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d
    change closure (face F d)=face F d∪⋃ e∈E,range (F e) at hcl
    rw [hcl] at hq'
    have hs : q.val∈⋃ e∈E,range (F e) := hq'.resolve_left (fun hh=>hh.1 (vertex_mem_support F hq.1))
    obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp hs
    obtain ⟨j,hji,hj,hqj⟩ := noncut_face_second_edge F hF Q hQ hK d hq.1 hi hqi
    let i' : E := ⟨i,hi⟩
    let j' : E := ⟨j,hj⟩
    change (C q).ncard=2
    apply Set.ncard_eq_two.mpr
    refine ⟨i',j',fun he=>hji (congrArg Subtype.val he).symm,?_⟩
    ext k
    constructor
    · intro hk
      rcases face_edge_eq F hF Q hQ hq.1 (hK q.val) d hji.symm hi hj k.property hqi hqj hk with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl|rfl)
      · exact hqi
      · exact hqj
  have hB (e : E) : Nat.card (B e)=2 := by
    have hend (t : I) (ht : t=0 ∨ t=1) : F e.val t∈V := by
      apply (mem_faceVertices F d _).mpr
      refine ⟨⟨e.val,?_⟩,region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe e.property (mem_range_self t)⟩
      rcases ht with rfl|rfl <;> simp
    let a : V := ⟨F e.val 0,hend 0 (Or.inl rfl)⟩
    let b : V := ⟨F e.val 1,hend 1 (Or.inr rfl)⟩
    change (B e).ncard=2
    apply Set.ncard_eq_two.mpr
    refine ⟨a,b,fun he=>(F e.val).endpoints_ne (congrArg Subtype.val he),?_⟩
    ext q
    constructor
    · rintro ⟨t,ht⟩
      have hv := (mem_faceVertices F d q.val).mp q.property |>.1
      rcases vertex_parameter F hF e.val (ht.symm ▸ hv) with h|h
      · subst t
        exact Or.inl (Subtype.ext ht.symm)
      · subst t
        exact Or.inr (Subtype.ext ht.symm)
    · rintro (rfl|rfl)
      · exact mem_range_self 0
      · exact mem_range_self 1
  let e : (Σ q : V,C q) ≃ Σ i : E,B i :=
    { toFun := fun ⟨q,i⟩=>⟨i.val,⟨q,i.property⟩⟩
      invFun := fun ⟨i,q⟩=>⟨q.val,⟨i,q.property⟩⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  have hh := Nat.card_congr e
  rw [Nat.card_sigma,Nat.card_sigma] at hh
  simp only [hC,hB,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  simp only [Fintype.card_coe] at hh
  have heq : V.card=Fintype.card E := by omega
  simpa only [V,E,Nat.card_eq_fintype_card] using heq
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.TriangularCounts ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace CannonPlanarEuler
open Set Topology unitInterval CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem triangular_counts (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (htri : ∀ d : Faces F,∃ i j k : ι,i≠j ∧ j≠k ∧ k≠i ∧
      closure (face F d)=face F d∪(range (F i)∪range (F j)∪range (F k))) :
    (∀ d : Faces F,(faceVertices F d).card=3) ∧
      Nat.card (Faces F)+4=2*(vertices F Finset.univ).card ∧
      Nat.card ι+6=3*(vertices F Finset.univ).card := by
  classical
  let _ : Finite (Faces F) := CannonEmbeddedArc.Arc.faces_finite F hF Q hQ
  let _ := Fintype.ofFinite (Faces F)
  have hthree (d : Faces F) : Nat.card (regionEdges F ConnectedComponents.mk d)=3 := by
    obtain ⟨i,j,k,hij,hjk,hki,hcl⟩ := htri d
    rw [triangle_region_edges F hF Q hQ d i j k hcl,Nat.card_coe_set_eq]
    have hnotMem : i∉({j,k} : Set ι) := by
      rintro (heq|heq)
      · exact hij heq
      · exact hki heq.symm
    rw [Set.ncard_insert_of_notMem hnotMem,Set.ncard_pair hjk]
  have hI := noncut_total_face_incidence F hF Q hQ hK
  simp only [hthree,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] at hI
  obtain ⟨z,hz⟩ := (complex_finite_segments_compl_dense Q).nonempty
  have hzK : z∉⋃ i,range (F i) := fun h=>hz (iUnion_subset hQ h)
  have hconn : IsPreconnected (support F Finset.univ) := by
    have hh := hK z
    rw [sdiff_singleton_eq_self hzK] at hh
    simpa only [support,Finset.mem_univ,iUnion_true] using hh
  have hEuler := planar_euler F hF Q hQ hconn
  have hfaces : faces F Finset.univ=Nat.card (Faces F) := by
    unfold faces support Faces
    have he : (⋃ i∈(Finset.univ : Finset ι),range (F i))=⋃ i,range (F i) := by simp
    rw [he]
  rw [hfaces,Nat.card_eq_fintype_card] at hEuler
  refine ⟨fun d=>(noncut_facial_vertices_edges F hF Q hQ hK d).trans (hthree d),?_,?_⟩ <;>
    rw [Nat.card_eq_fintype_card] <;> omega
end CannonPlanarEuler
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.OrientedArea ===
section
section
section
section
noncomputable section
namespace CannonPackingGeometry
open ComplexConjugate
public def orientedArea (a b c : ℂ) : ℝ := (conj (b-a)*(c-a)).im
theorem normalize_edge (a b : ℂ) (hab : a≠b) :
    ∃ e : ℂ≃ᵢℂ,e a=0 ∧ e b=(dist a b : ℂ) ∧
      ∀ z,(e z).im=orientedArea a b z/dist a b := by
  let L := dist a b
  have hL : 0<L := dist_pos.mpr hab
  let u : ℂ := conj (b-a)/(L:ℂ)
  have hu : ‖u‖=1 := by
    rw [show u=conj (b-a)/(L:ℂ) from rfl,norm_div,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hL]
    have hn : ‖b-a‖=L := by exact (dist_eq_norm b a).symm.trans (dist_comm b a)
    rw [hn,div_self hL.ne']
  let U : Circle := ⟨u,by simpa [Submonoid.unitSphere] using hu⟩
  let e : ℂ≃ᵢℂ := (IsometryEquiv.vaddConst a).symm.trans (rotation U).toIsometryEquiv
  have he (z:ℂ) : e z=u*(z-a) := rfl
  refine ⟨e,?_,?_,?_⟩
  · rw [he,sub_self,mul_zero]
  · rw [he]
    have hn : (Complex.normSq (b-a) : ℂ)=(L:ℂ)^2 := by
      rw [Complex.normSq_eq_norm_sq]
      have : ‖b-a‖=L := by exact (dist_eq_norm b a).symm.trans (dist_comm b a)
      rw [this,Complex.ofReal_pow]
    dsimp [u]
    rw [div_mul_eq_mul_div,←Complex.normSq_eq_conj_mul_self,hn]
    have hLc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    change (L:ℂ)^2/(L:ℂ)=(L:ℂ)
    field_simp
  · intro z
    rw [he]
    change (conj (b-a)/(L:ℂ)*(z-a)).im=_
    rw [div_mul_eq_mul_div,Complex.div_ofReal_im]
    rfl
theorem normalized_two_distances {L : ℝ} (hL : 0<L) {z w : ℂ}
    (h0 : ‖z‖=‖w‖) (h1 : dist (L:ℂ) z=dist (L:ℂ) w) :
    z=w ∨ z=conj w := by
  have hs0 := congrArg (fun t:ℝ=>t^2) h0
  have hs1 := congrArg (fun t:ℝ=>t^2) h1
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at hs0 hs1
  have hre : z.re=w.re := by nlinarith
  have him : z.im=w.im ∨ z.im= -w.im := by
    have hh : z.im*z.im=w.im*w.im := by nlinarith
    exact mul_self_eq_mul_self_iff.mp hh
  rcases him with h|h
  · exact Or.inl (Complex.ext hre h)
  · exact Or.inr (Complex.ext hre (by simpa using h))
theorem congruent_triangle_isometry (a b c A B C : ℂ) (hab : a≠b)
    (hAB : dist a b=dist A B) (hAC : dist a c=dist A C)
    (hBC : dist b c=dist B C) :
    ∃ e : ℂ≃ᵢℂ,e a=A ∧ e b=B ∧ e c=C := by
  have hAB' : A≠B := by intro h; rw [h,dist_self] at hAB; exact hab (dist_eq_zero.mp hAB)
  obtain ⟨e,hea,heb,-⟩ := normalize_edge a b hab
  obtain ⟨f,hfA,hfB,-⟩ := normalize_edge A B hAB'
  have hz0 : ‖e c‖=‖f C‖ := by
    have h := (e.dist_eq a c).trans (hAC.trans (f.dist_eq A C).symm)
    simpa [hea,hfA] using h
  have hz1 : dist (dist a b : ℂ) (e c)=dist (dist a b : ℂ) (f C) := by
    have h := (e.dist_eq b c).trans (hBC.trans (f.dist_eq B C).symm)
    simpa [heb,hfB,←hAB] using h
  rcases normalized_two_distances (dist_pos.mpr hab) hz0 hz1 with h|h
  · refine ⟨e.trans f.symm,?_,?_,?_⟩
    · apply f.injective; simpa [IsometryEquiv.trans_apply,hea] using hfA.symm
    · apply f.injective; simp [IsometryEquiv.trans_apply,heb,hfB,hAB]
    · apply f.injective; simpa [IsometryEquiv.trans_apply] using h
  · refine ⟨(e.trans Complex.conjLIE.toIsometryEquiv).trans f.symm,?_,?_,?_⟩
    · apply f.injective; simpa [IsometryEquiv.trans_apply,hea] using hfA.symm
    · apply f.injective; simp [IsometryEquiv.trans_apply,heb,hfB,hAB]
    · apply f.injective; simp [IsometryEquiv.trans_apply,h]
theorem point_unique_of_three_distances (a b c x y : ℂ)
    (harea : orientedArea a b c≠0)
    (ha : dist a x=dist a y) (hb : dist b x=dist b y) (hc : dist c x=dist c y) : x=y := by
  have hab : a≠b := by rintro rfl; exact harea (by simp [orientedArea])
  obtain ⟨e,hea,heb,he⟩ := normalize_edge a b hab
  have hz0 : ‖e x‖=‖e y‖ := by
    simpa [hea] using (e.dist_eq a x).trans (ha.trans (e.dist_eq a y).symm)
  have hz1 : dist (dist a b : ℂ) (e x)=dist (dist a b : ℂ) (e y) := by
    simpa [heb] using (e.dist_eq b x).trans (hb.trans (e.dist_eq b y).symm)
  rcases normalized_two_distances (dist_pos.mpr hab) hz0 hz1 with h|h
  · exact e.injective h
  have hcd : dist (e c) (e x)=dist (e c) (e y) :=
    (e.dist_eq c x).trans (hc.trans (e.dist_eq c y).symm)
  have hyim : (e y).im=0 := by
    have hn := congrArg (fun t:ℝ=>t^2) hcd
    rw [h] at hn
    simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im] at hn
    have hci : (e c).im≠0 := by rw [he]; exact div_ne_zero harea (dist_pos.mpr hab).ne'
    have hm : (e c).im*(e y).im=0 := by nlinarith
    exact (mul_eq_zero.mp hm).resolve_left hci
  apply e.injective
  rw [h]
  exact Complex.ext (by simp) (by simp [hyim])
 theorem triangle_isometry_unique {a b c : ℂ} (harea : orientedArea a b c≠0)
    {e f : ℂ≃ᵢℂ} (ha : e a=f a) (hb : e b=f b) (hc : e c=f c) : e=f := by
  ext z
  apply e.symm.injective
  apply point_unique_of_three_distances a b c _ _ harea
  · calc
      dist a (e.symm (e z)) = dist (e a) (e z) := by rw [e.symm_apply_apply]; exact (e.dist_eq a z).symm
      _ = dist (f a) (f z) := (e.dist_eq a z).trans (f.dist_eq a z).symm
      _ = dist a (e.symm (f z)) := by rw [←ha,←e.symm.dist_eq]; simp
  · calc
      dist b (e.symm (e z)) = dist (e b) (e z) := by rw [e.symm_apply_apply]; exact (e.dist_eq b z).symm
      _ = dist (f b) (f z) := (e.dist_eq b z).trans (f.dist_eq b z).symm
      _ = dist b (e.symm (f z)) := by rw [←hb,←e.symm.dist_eq]; simp
  · calc
      dist c (e.symm (e z)) = dist (e c) (e z) := by rw [e.symm_apply_apply]; exact (e.dist_eq c z).symm
      _ = dist (f c) (f z) := (e.dist_eq c z).trans (f.dist_eq c z).symm
      _ = dist c (e.symm (f z)) := by rw [←hc,←e.symm.dist_eq]; simp
@[simp] lemma orientedArea_translate (t a b c : ℂ) :
    orientedArea (a+t) (b+t) (c+t)=orientedArea a b c := by
  simp [orientedArea]
lemma orientedArea_rotate (u:Circle) (a b c:ℂ) :
    orientedArea ((u:ℂ)*a) ((u:ℂ)*b) ((u:ℂ)*c)=orientedArea a b c := by
  unfold orientedArea
  rw [←mul_sub,←mul_sub,map_mul]
  have he : conj (u:ℂ)*conj (b-a)*((u:ℂ)*(c-a))=
      (conj (u:ℂ)*(u:ℂ))*(conj (b-a)*(c-a)) := by ring
  rw [he,←Complex.normSq_eq_conj_mul_self,Circle.normSq_coe,Complex.ofReal_one,one_mul]
@[simp] lemma orientedArea_conj (a b c:ℂ) :
    orientedArea (conj a) (conj b) (conj c)= -orientedArea a b c := by
  simp only [orientedArea,←map_sub,Complex.conj_conj,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
theorem isometry_orientedArea_product (e:ℂ≃ᵢℂ) (a b c d:ℂ) :
    orientedArea (e a) (e b) (e c)*orientedArea (e a) (e b) (e d)=
      orientedArea a b c*orientedArea a b d := by
  obtain ⟨u,hu|hu⟩ := linear_isometry_complex e.toRealLinearIsometryEquiv
  · have he (z:ℂ) : e z=(u:ℂ)*z+e 0 := by
      have hh := congrArg (fun f:ℂ≃ₗᵢ[ℝ]ℂ=>f z) hu
      change e z-e 0=(u:ℂ)*z at hh
      exact eq_add_of_sub_eq hh
    rw [he a,he b,he c,he d]
    simp only [orientedArea_translate,orientedArea_rotate]
  · have he (z:ℂ) : e z=(u:ℂ)*conj z+e 0 := by
      have hh := congrArg (fun f:ℂ≃ₗᵢ[ℝ]ℂ=>f z) hu
      simp only [e.toRealLinearIsometryEquiv_apply,LinearIsometryEquiv.trans_apply,
        Complex.conjLIE_apply,rotation_apply] at hh
      exact eq_add_of_sub_eq hh
    rw [he a,he b,he c,he d]
    simp only [orientedArea_translate,orientedArea_rotate,orientedArea_conj,neg_mul_neg]
theorem point_unique_of_two_distances_and_side (a b x y : ℂ) (hab:a≠b) (t:ℝ)
    (ha:dist a x=dist a y) (hb:dist b x=dist b y)
    (hx:orientedArea a b x*t<0) (hy:orientedArea a b y*t<0) : x=y := by
  obtain ⟨e,hea,heb,he⟩ := normalize_edge a b hab
  have hz0 : ‖e x‖=‖e y‖ := by
    simpa [hea] using (e.dist_eq a x).trans (ha.trans (e.dist_eq a y).symm)
  have hz1 : dist (dist a b : ℂ) (e x)=dist (dist a b : ℂ) (e y) := by
    simpa [heb] using (e.dist_eq b x).trans (hb.trans (e.dist_eq b y).symm)
  rcases normalized_two_distances (dist_pos.mpr hab) hz0 hz1 with h|h
  · exact e.injective h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im,he] at him
  have harea : orientedArea a b x= -orientedArea a b y := by
    have hL : dist a b≠0 := (dist_pos.mpr hab).ne'
    field_simp [hL] at him
    linarith
  rw [harea,neg_mul] at hx
  linarith
theorem folded_edge_isometry (a b c A B C : ℂ) (hab:a≠b)
    (hd:dist a b=dist A B) (hs:orientedArea a b c≠0) (hS:orientedArea A B C≠0) :
    ∃! e : ℂ≃ᵢℂ,e a=A ∧ e b=B ∧ orientedArea A B (e c)*orientedArea A B C<0 := by
  have hAB : A≠B := by intro h; rw [h,dist_self] at hd; exact hab (dist_eq_zero.mp hd)
  obtain ⟨n,hna,hnb,hn⟩ := normalize_edge a b hab
  obtain ⟨m,hmA,hmB,hm⟩ := normalize_edge A B hAB
  have hc : (n c).im≠0 := by rw [hn]; exact div_ne_zero hs (dist_pos.mpr hab).ne'
  have hprod : (n c).im*orientedArea A B C≠0 := mul_ne_zero hc hS
  have exist : ∃ e : ℂ≃ᵢℂ,e a=A ∧ e b=B ∧
      orientedArea A B (e c)*orientedArea A B C<0 := by
    by_cases hp : (n c).im*orientedArea A B C<0
    · let e := n.trans m.symm
      have hc' : orientedArea A B (e c)=dist A B*(n c).im := by
        have hh := hm (e c)
        have he : m (e c)=n c := by simp [e]
        rw [he] at hh
        exact (div_eq_iff (dist_pos.mpr hAB).ne').mp hh.symm |>.trans (mul_comm ..)
      refine ⟨e,?_,?_,?_⟩
      · apply m.injective; simp [e,hna,hmA]
      · apply m.injective; simp [e,hnb,hmB,hd]
      · rw [hc',mul_assoc]
        exact mul_neg_of_pos_of_neg (dist_pos.mpr hAB) hp
    · let e := (n.trans Complex.conjLIE.toIsometryEquiv).trans m.symm
      have hc' : orientedArea A B (e c)= -(dist A B*(n c).im) := by
        have hh := hm (e c)
        have he : m (e c)=conj (n c) := by simp [e]
        rw [he,Complex.conj_im] at hh
        have hh' := (div_eq_iff (dist_pos.mpr hAB).ne').mp hh.symm
        rw [hh']; ring
      refine ⟨e,?_,?_,?_⟩
      · apply m.injective; simp [e,hna,hmA]
      · apply m.injective; simp [e,hnb,hmB,hd]
      · rw [hc',neg_mul,mul_assoc]
        exact neg_neg_of_pos (mul_pos (dist_pos.mpr hAB) (lt_of_le_of_ne (le_of_not_gt hp) hprod.symm))
  obtain ⟨e,hea,heb,hec⟩ := exist
  refine ⟨e,⟨hea,heb,hec⟩,?_⟩
  rintro f ⟨hfa,hfb,hfc⟩
  apply triangle_isometry_unique hs (hfa.trans hea.symm) (hfb.trans heb.symm)
  apply point_unique_of_two_distances_and_side A B (f c) (e c) hAB (orientedArea A B C)
  · calc dist A (f c) = dist a c := by rw [←hfa]; exact f.dist_eq a c
         _ = dist A (e c) := by rw [←hea]; exact (e.dist_eq a c).symm
  · calc dist B (f c) = dist b c := by rw [←hfb]; exact f.dist_eq b c
         _ = dist B (e c) := by rw [←heb]; exact (e.dist_eq b c).symm
  · exact hfc
  · exact hec
lemma orientedArea_swap (a b c:ℂ) : orientedArea a b c= -orientedArea a c b := by
  simp only [orientedArea,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
theorem folded_frames_compatible {a b c A B C P Q:ℂ}
    (hab:a≠b) (hd:dist a b=dist A B)
    (hs:orientedArea a b c≠0) (hS:orientedArea A B C≠0)
    (K e f:ℂ≃ᵢℂ) (hKa:K a=A) (hKb:K b=B)
    (hKc:orientedArea A B (K c)*orientedArea A B C<0)
    (hea:e a=P) (heb:e b=Q) (hfA:f A=P) (hfB:f B=Q)
    (hop:orientedArea P Q (e c)*orientedArea P Q (f C)<0) : K*e.symm=f.symm := by
  obtain ⟨g,hg,huniq⟩ := folded_edge_isometry a b c A B C hab hd hs hS
  have hK : K=g := huniq K ⟨hKa,hKb,hKc⟩
  have he : e.trans f.symm=g := by
    apply huniq
    refine ⟨?_,?_,?_⟩
    · apply f.injective; simp [hea,hfA]
    · apply f.injective; simp [heb,hfB]
    · have h := isometry_orientedArea_product f A B ((e.trans f.symm) c) C
      simp only [hfA,hfB,IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply] at h
      change orientedArea A B (f.symm (e c))*orientedArea A B C<0
      rw [←h]
      exact hop
  rw [hK,←he]
  ext z
  simp [IsometryEquiv.mul_apply]
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set ComplexConjugate
theorem positive_radii_triangle (x y z:ℝ) (hx:0<x) (hy:0<y) (hz:0<z) :
    ∃ c:Fin 3→ℂ,(∀ i j,i≠j → dist (c i) (c j)=(![x,y,z] i)+(![x,y,z] j)) ∧
      orientedArea (c 0) (c 1) (c 2)≠0 := by
  let L:=x+y
  let U:=((x+y)^2+(x+z)^2-(y+z)^2)/(2*(x+y))
  let W:=2*Real.sqrt (x*y*z*(x+y+z))/(x+y)
  have hL : 0<L := add_pos hx hy
  have hprod : 0<x*y*z*(x+y+z) := by positivity
  have hW : 0<W := by dsimp [W]; positivity
  have hsq : U^2+W^2=(x+z)^2 := by
    dsimp [U,W]
    simp only [div_pow,mul_pow,Real.sq_sqrt hprod.le]
    field_simp [(add_pos hx hy).ne']
    ring
  have hsq' : (L-U)^2+W^2=(y+z)^2 := by
    have hu : 2*L*U=L^2+(x+z)^2-(y+z)^2 := by
      dsimp [L,U]
      field_simp [(add_pos hx hy).ne']
    nlinarith only [hsq,hu]
  let c:Fin 3→ℂ := ![0,(L:ℂ),⟨U,W⟩]
  have h01:dist (c 0) (c 1)=x+y := by
    change dist (0:ℂ) (L:ℂ)=L
    rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  have h02:dist (c 0) (c 2)=x+z := by
    have hh:‖c 2‖^2=(x+z)^2 := by
      rw [Complex.sq_norm]
      simpa [c,Complex.normSq_apply,pow_two] using hsq
    simp only [c,Matrix.cons_val_zero,Matrix.cons_val_two,dist_zero_left]
    change ‖(⟨U,W⟩:ℂ)‖=x+z
    change ‖(⟨U,W⟩:ℂ)‖^2=(x+z)^2 at hh
    nlinarith [norm_nonneg (⟨U,W⟩:ℂ)]
  have h12:dist (c 1) (c 2)=y+z := by
    have hh:dist (c 1) (c 2)^2=(y+z)^2 := by
      rw [dist_eq_norm,Complex.sq_norm]
      simpa [c,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,L,pow_two] using hsq'
    nlinarith [dist_nonneg (x:=c 1) (y:=c 2)]
  refine ⟨c,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm,add_comm]
    all_goals rw [dist_comm]; exact h01
  · have he:orientedArea (c 0) (c 1) (c 2)=L*W := by
      simp [c,orientedArea,Complex.mul_im,Complex.conj_ofReal]
    rw [he]
    exact (mul_pos hL hW).ne'
lemma orientedArea_ne_zero_of_strict {a b c:ℂ}
    (h1:dist a b<dist a c+dist b c)
    (h2:dist a c<dist a b+dist b c)
    (h3:dist b c<dist a b+dist a c) : orientedArea a b c≠0 := by
  have hab:a≠b := by intro h; simp only [h,dist_self,zero_add] at h2; exact lt_irrefl _ h2
  obtain ⟨e,hea,heb,he⟩ := normalize_edge a b hab
  intro hz
  have him:(e c).im=0 := by rw [he,hz,zero_div]
  have hec:e c=((e c).re:ℂ) := by apply Complex.ext <;> simp [him]
  have h0:dist a c=|(e c).re| := by
    rw [←e.dist_eq,hea,hec,dist_zero_left,Complex.norm_real,Real.norm_eq_abs]
    simp only [Complex.ofReal_re]
  have hL:dist b c=|dist a b-(e c).re| := by
    rw [←e.dist_eq,heb,hec,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simp only [Complex.ofReal_re]
  rw [h0,hL] at h1 h2 h3
  by_cases hc:0≤(e c).re
  · rw [abs_of_nonneg hc] at h1 h2 h3
    by_cases hl:0≤dist a b-(e c).re
    · rw [abs_of_nonneg hl] at h1; linarith
    · rw [abs_of_neg (lt_of_not_ge hl)] at h2; linarith
  · rw [abs_of_neg (lt_of_not_ge hc),abs_of_nonneg (by linarith [dist_nonneg (x:=a) (y:=b)])] at h3
    linarith
lemma triangle_third_unique {V:Type*} [DecidableEq V] {S:Finset V}
    (hS:S.card=3) {u v:V} (hu:u∈S) (hv:v∈S) (huv:u≠v) :
    ∃ w∈S,w≠u ∧ w≠v ∧ ∀ z∈S,z≠u → z≠v → z=w := by
  have hsub:({u,v}:Finset V)⊆S := by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
  have hcard:(S\{u,v}).card=1 := by rw [Finset.card_sdiff_of_subset hsub,hS]; simp [huv]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hcard
  have hw':w∈S\{u,v} := by rw [hw]; simp
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at hw'
  refine ⟨w,hw'.1,hw'.2.1,hw'.2.2,?_⟩
  intro z hz hzu hzv
  have hh:z∈S\{u,v} := by simp [hz,hzu,hzv]
  simpa only [hw,Finset.mem_singleton] using hh
theorem triangle_chart {V:Type*} [DecidableEq V] (S:Finset V) (hS:S.card=3)
    (r:V→ℝ) (hr:∀v,0<r v) :
    ∃ c:V→ℂ,∀ u∈S,∀ v∈S,u≠v → dist (c u) (c v)=r u+r v := by
  classical
  let en:Fin 3≃S := (Finset.equivFinOfCardEq hS).symm
  obtain ⟨z,hz,-⟩ := positive_radii_triangle (r (en 0)) (r (en 1)) (r (en 2)) (hr _) (hr _) (hr _)
  let c:V→ℂ := fun v=>if h:v∈S then z (en.symm ⟨v,h⟩) else 0
  have hval (i:Fin 3): ![r (en 0),r (en 1),r (en 2)] i=r (en i) := by fin_cases i <;> rfl
  refine ⟨c,fun u hu v hv huv=>?_⟩
  dsimp [c]
  rw [dif_pos hu,dif_pos hv,hz]
  · rw [hval,hval]; simp
  · intro hh
    have he:=congrArg (fun k=>(en k).val) hh
    exact huv (by simpa using he)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set ComplexConjugate
lemma orientedArea_swap_edge (a b c:ℂ) : orientedArea b a c= -orientedArea a b c := by
  simp only [orientedArea,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring
lemma chart_area_ne_zero {V:Type*} [DecidableEq V] {S:Finset V} {r:V→ℝ}
    (hr:∀v,0<r v) {c:V→ℂ}
    (hc:∀u∈S,∀v∈S,u≠v → dist (c u) (c v)=r u+r v)
    {u v w:V} (hu:u∈S) (hv:v∈S) (hw:w∈S) (huv:u≠v) (huw:u≠w) (hvw:v≠w) :
    orientedArea (c u) (c v) (c w)≠0 := by
  apply orientedArea_ne_zero_of_strict <;> rw [hc _ hu _ hv huv,hc _ hu _ hw huw,hc _ hv _ hw hvw]
  · linarith [hr w]
  · linarith [hr v]
  · linarith [hr u]
public def Folds {V:Type*} (K:ℂ≃ᵢℂ) (c d:V→ℂ) (S T:Set V) (u v:V) : Prop :=
  K (c u)=d u ∧ K (c v)=d v ∧
    ∀ w∈S,w≠u → w≠v → ∀ z∈T,z≠u → z≠v →
      orientedArea (d u) (d v) (K (c w))*orientedArea (d u) (d v) (d z)<0
lemma Folds.swap {V:Type*} {K:ℂ≃ᵢℂ} {c d:V→ℂ} {S T:Set V} {u v:V}
    (h:Folds K c d S T u v) : Folds K c d S T v u := by
  refine ⟨h.2.1,h.1,fun w hw hwv hwu z hz hzv hzu=>?_⟩
  simp only [orientedArea_swap_edge (d u) (d v),neg_mul_neg]
  exact h.2.2 w hw hwu hwv z hz hzu hzv
lemma Folds.symm {V:Type*} {K:ℂ≃ᵢℂ} {c d:V→ℂ} {S T:Set V} {u v:V}
    (h:Folds K c d S T u v) : Folds K.symm d c T S u v := by
  refine ⟨?_,?_,fun z hz hzu hzv w hw hwu hwv=>?_⟩
  · exact K.symm_apply_eq.mpr h.1.symm
  · exact K.symm_apply_eq.mpr h.2.1.symm
  · have hh := isometry_orientedArea_product K (c u) (c v) (K.symm (d z)) (c w)
    rw [h.1,h.2.1,K.apply_symm_apply] at hh
    rw [←hh,mul_comm]
    exact h.2.2 w hw hwu hwv z hz hzu hzv
theorem exists_fold {V:Type*} [DecidableEq V] {S T:Finset V}
    (hS:S.card=3) (hT:T.card=3) {r:V→ℝ} (hr:∀v,0<r v)
    {c d:V→ℂ} (hc:∀u∈S,∀v∈S,u≠v → dist (c u) (c v)=r u+r v)
    (hd:∀u∈T,∀v∈T,u≠v → dist (d u) (d v)=r u+r v)
    {u v:V} (hu:u∈S) (hv:v∈S) (hU:u∈T) (hV:v∈T) (huv:u≠v) :
    ∃! K:ℂ≃ᵢℂ,Folds K c d S T u v := by
  obtain ⟨w,hw,hwu,hwv,hwuniq⟩ := triangle_third_unique hS hu hv huv
  obtain ⟨z,hz,hzu,hzv,hzuniq⟩ := triangle_third_unique hT hU hV huv
  have hcu:c u≠c v := by
    intro he
    have hh := hc u hu v hv huv
    rw [he,dist_self] at hh
    linarith [hr u,hr v]
  have hlen:dist (c u) (c v)=dist (d u) (d v) := (hc _ hu _ hv huv).trans (hd _ hU _ hV huv).symm
  have hcw:=chart_area_ne_zero hr hc hu hv hw huv hwu.symm hwv.symm
  have hdz:=chart_area_ne_zero hr hd hU hV hz huv hzu.symm hzv.symm
  obtain ⟨K,hK,huniq⟩ := folded_edge_isometry (c u) (c v) (c w) (d u) (d v) (d z) hcu hlen hcw hdz
  refine ⟨K,⟨hK.1,hK.2.1,?_⟩,?_⟩
  · intro w' hw' hw'u hw'v z' hz' hz'u hz'v
    rw [hwuniq w' hw' hw'u hw'v,hzuniq z' hz' hz'u hz'v]
    exact hK.2.2
  · intro J hJ
    exact huniq J ⟨hJ.1,hJ.2.1,hJ.2.2 w hw hwu hwv z hz hzu hzv⟩
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set ComplexConjugate
public def fanRay (L α:ℕ→ℝ) (k:ℕ) : ℂ := (L k:ℂ)*(Circle.exp (∑ j∈Finset.range k,α j):ℂ)
lemma rotate_polar_dist (x y t a:ℝ) :
    dist ((x:ℂ)*(Circle.exp t:ℂ)) ((y:ℂ)*(Circle.exp (t+a):ℂ))=
      dist (x:ℂ) ((y:ℂ)*(Circle.exp a:ℂ)) := by
  rw [Circle.exp_add,Circle.coe_mul]
  convert (rotation (Circle.exp t)).dist_map (x:ℂ) ((y:ℂ)*(Circle.exp a:ℂ)) using 1
  simp only [rotation_apply]
  congr 1 <;> ring
lemma polar_distance_sq (x y a:ℝ) :
    dist (x:ℂ) ((y:ℂ)*(Circle.exp a:ℂ))^2=x^2+y^2-2*x*y*Real.cos a := by
  rw [dist_eq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
  nlinarith only [Real.sin_sq_add_cos_sq a]
lemma polar_orientedArea (x y a:ℝ) :
    orientedArea 0 (x:ℂ) ((y:ℂ)*(Circle.exp a:ℂ))=x*y*Real.sin a := by
  simp only [orientedArea,sub_zero,Complex.conj_ofReal,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
  ring
lemma rotated_polar_orientedArea (x y t a:ℝ) :
    orientedArea 0 ((x:ℂ)*(Circle.exp t:ℂ)) ((y:ℂ)*(Circle.exp (t+a):ℂ))=
      x*y*Real.sin a := by
  rw [Circle.exp_add,Circle.coe_mul]
  have h := orientedArea_rotate (Circle.exp t) 0 (x:ℂ) ((y:ℂ)*(Circle.exp a:ℂ))
  rw [mul_zero,polar_orientedArea] at h
  convert h using 1
  congr 1 <;> ring
@[simp] lemma fanRay_zero (L α:ℕ→ℝ) : fanRay L α 0=(L 0:ℂ) := by
  simp [fanRay]
lemma fanRay_norm {L α:ℕ→ℝ} {k:ℕ} (hk:0≤L k) : ‖fanRay L α k‖=L k := by
  rw [fanRay,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk,mul_one]
lemma fanRay_dist_sq (L α:ℕ→ℝ) (k:ℕ) :
    dist (fanRay L α k) (fanRay L α (k+1))^2=
      (L k)^2+(L (k+1))^2-2*L k*L (k+1)*Real.cos (α k) := by
  simp only [fanRay,Finset.sum_range_succ]
  rw [rotate_polar_dist,polar_distance_sq]
lemma fanRay_orientedArea (L α:ℕ→ℝ) (k:ℕ) :
    orientedArea 0 (fanRay L α k) (fanRay L α (k+1))=L k*L (k+1)*Real.sin (α k) := by
  simp only [fanRay,Finset.sum_range_succ]
  rw [rotated_polar_orientedArea]
theorem closed_euclidean_fan (n:ℕ) (L α d:ℕ→ℝ)
    (hL:∀ k≤n,0<L k) (hd:∀ k<n,0<d k)
    (hα:∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hs:∑ k∈Finset.range n,α k=2*Real.pi) (hp:L n=L 0)
    (hcos:∀ k<n,2*L k*L (k+1)*Real.cos (α k)=(L k)^2+(L (k+1))^2-(d k)^2) :
    fanRay L α n=fanRay L α 0 ∧
    (∀ k≤n,dist (0:ℂ) (fanRay L α k)=L k) ∧
    ∀ k<n,dist (fanRay L α k) (fanRay L α (k+1))=d k ∧
      0<orientedArea 0 (fanRay L α k) (fanRay L α (k+1)) := by
  refine ⟨?_,?_,?_⟩
  · simp [fanRay,hs,hp,Circle.exp_two_pi]
  · intro k hk; rw [dist_zero_left]; exact fanRay_norm (hL k hk).le
  · intro k hk
    constructor
    · have he := fanRay_dist_sq L α k
      rw [hcos k hk] at he
      nlinarith [dist_nonneg (x:=fanRay L α k) (y:=fanRay L α (k+1)),hd k hk]
    · rw [fanRay_orientedArea]
      exact mul_pos (mul_pos (hL k (by omega)) (hL (k+1) (by omega)))
        (Real.sin_pos_of_pos_of_lt_pi (hα k hk).1 (hα k hk).2)
theorem fan_triangle_frames (n:ℕ) (L α d:ℕ→ℝ)
    (hL:∀ k≤n,0<L k) (hd:∀ k<n,0<d k)
    (hα:∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hs:∑ k∈Finset.range n,α k=2*Real.pi) (hp:L n=L 0)
    (hcos:∀ k<n,2*L k*L (k+1)*Real.cos (α k)=(L k)^2+(L (k+1))^2-(d k)^2)
    (A B C:Fin n→ℂ)
    (hAB:∀ i,dist (A i) (B i)=L i.val)
    (hAC:∀ i,dist (A i) (C i)=L (i.val+1))
    (hBC:∀ i,dist (B i) (C i)=d i.val) :
    ∃ e:Fin n→(ℂ≃ᵢℂ),∀ i,e i (A i)=0 ∧ e i (B i)=fanRay L α i.val ∧
      e i (C i)=fanRay L α (i.val+1) := by
  classical
  obtain ⟨_,hR,hD⟩ := closed_euclidean_fan n L α d hL hd hα hs hp hcos
  have h (i:Fin n) : ∃ e:ℂ≃ᵢℂ,e (A i)=0 ∧ e (B i)=fanRay L α i.val ∧
      e (C i)=fanRay L α (i.val+1) := by
    apply congruent_triangle_isometry
    · intro he
      have hh := hAB i
      rw [he,dist_self] at hh
      exact (hL i.val (by omega)).ne' hh.symm
    · exact (hAB i).trans (hR _ (by omega)).symm
    · exact (hAC i).trans (hR _ (by omega)).symm
    · exact (hBC i).trans (hD _ i.isLt).1.symm
  choose e he using h
  exact ⟨e,he⟩
public def fanSucc {n:ℕ} (hn:0<n) (i:Fin n) : Fin n :=
  if h:i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩
lemma fanRay_succ {n:ℕ} (hn:0<n) (L α:ℕ→ℝ)
    (hclose:fanRay L α n=fanRay L α 0) (i:Fin n) :
    fanRay L α (i.val+1)=fanRay L α (fanSucc hn i).val := by
  unfold fanSucc
  split_ifs with h
  · rfl
  · have he : i.val+1=n := by omega
    simpa only [he] using hclose
theorem cyclic_folded_frames (n:ℕ) (hn:0<n) (L α d:ℕ→ℝ)
    (hL:∀ k≤n,0<L k) (hd:∀ k<n,0<d k)
    (hα:∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hs:∑ k∈Finset.range n,α k=2*Real.pi) (hp:L n=L 0)
    (hcos:∀ k<n,2*L k*L (k+1)*Real.cos (α k)=(L k)^2+(L (k+1))^2-(d k)^2)
    (A B C:Fin n→ℂ)
    (hAB:∀ i,dist (A i) (B i)=L i.val)
    (hAC:∀ i,dist (A i) (C i)=L (i.val+1))
    (hBC:∀ i,dist (B i) (C i)=d i.val)
    (K:Fin n→(ℂ≃ᵢℂ))
    (hKA:∀ i,K i (A i)=A (fanSucc hn i))
    (hKC:∀ i,K i (C i)=B (fanSucc hn i))
    (hKB:∀ i,orientedArea (A (fanSucc hn i)) (B (fanSucc hn i)) (K i (B i))*
      orientedArea (A (fanSucc hn i)) (B (fanSucc hn i)) (C (fanSucc hn i))<0) :
    ∃ t:Fin n→(ℂ≃ᵢℂ),∀ i,K i*t i=t (fanSucc hn i) := by
  obtain ⟨hclose,hR,hD⟩ := closed_euclidean_fan n L α d hL hd hα hs hp hcos
  obtain ⟨e,he⟩ := fan_triangle_frames n L α d hL hd hα hs hp hcos A B C hAB hAC hBC
  have harea (i:Fin n) : orientedArea (A i) (B i) (C i)≠0 := by
    have hh := isometry_orientedArea_product (e i) (A i) (B i) (C i) (C i)
    rw [(he i).1,(he i).2.1,(he i).2.2] at hh
    intro hz
    rw [hz,mul_zero] at hh
    exact mul_ne_zero (hD i.val i.isLt).2.ne' (hD i.val i.isLt).2.ne' hh
  refine ⟨fun i=>(e i).symm,fun i=>?_⟩
  let j := fanSucc hn i
  have hray : fanRay L α (i.val+1)=fanRay L α j.val := fanRay_succ hn L α hclose i
  apply folded_frames_compatible (a:=A i) (b:=C i) (c:=B i)
    (A:=A j) (B:=B j) (C:=C j) (P:=0) (Q:=fanRay L α j.val)
    (e:=e i) (f:=e j)
  · intro hh
    have hh' := hAC i
    rw [hh,dist_self] at hh'
    exact (hL (i.val+1) (by omega)).ne' hh'.symm
  · calc dist (A i) (C i) = dist ((e i) (A i)) ((e i) (C i)) :=
          ((e i).dist_eq _ _).symm
         _ = dist ((e j) (A j)) ((e j) (B j)) := by
          rw [(he i).1,(he i).2.2,(he j).1,(he j).2.1,hray]
         _ = dist (A j) (B j) := (e j).dist_eq _ _
  · rw [orientedArea_swap]
    exact neg_ne_zero.mpr (harea i)
  · exact harea j
  · exact hKA i
  · exact hKC i
  · exact hKB i
  · exact (he i).1
  · exact (he i).2.2.trans hray
  · exact (he j).1
  · exact (he j).2.1
  · rw [(he i).2.1,(he j).2.2,←hray,orientedArea_swap 0 (fanRay L α (i.val+1))]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hD i.val i.isLt).2)
      (by rw [hray]; exact (hD j.val j.isLt).2)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem finite_cyclic_folded_frames {n:ℕ} (hn:0<n) (L α d:Fin n→ℝ)
    (hL:∀ i,0<L i) (hd:∀ i,0<d i) (hα:∀ i,α i∈Ioo (0:ℝ) Real.pi)
    (hs:∑ i,α i=2*Real.pi)
    (hcos:∀ i,2*L i*L (CannonCycleOrder.next hn i)*Real.cos (α i)=
      (L i)^2+(L (CannonCycleOrder.next hn i))^2-(d i)^2)
    (A B C:Fin n→ℂ)
    (hAB:∀ i,dist (A i) (B i)=L i)
    (hAC:∀ i,dist (A i) (C i)=L (CannonCycleOrder.next hn i))
    (hBC:∀ i,dist (B i) (C i)=d i)
    (K:Fin n→(ℂ≃ᵢℂ))
    (hKA:∀ i,K i (A i)=A (CannonCycleOrder.next hn i))
    (hKC:∀ i,K i (C i)=B (CannonCycleOrder.next hn i))
    (hKB:∀ i,orientedArea (A (CannonCycleOrder.next hn i)) (B (CannonCycleOrder.next hn i)) (K i (B i))*
      orientedArea (A (CannonCycleOrder.next hn i)) (B (CannonCycleOrder.next hn i)) (C (CannonCycleOrder.next hn i))<0) :
    ∃ t:Fin n→(ℂ≃ᵢℂ),∀ i,K i*t i=t (CannonCycleOrder.next hn i) := by
  let atN (k:ℕ):Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  have hat (i:Fin n):atN i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hat' (i:Fin n):atN (i.val+1)=CannonCycleOrder.next hn i :=
    Fin.ext (CannonCycleOrder.next_mod hn i).symm
  have htotal:∑ k∈Finset.range n,α (atN k)=2*Real.pi := by
    rw [Finset.sum_range]
    simpa only [hat] using hs
  apply cyclic_folded_frames n hn (L∘atN) (α∘atN) (d∘atN)
    (fun k hk=>hL (atN k)) (fun k hk=>hd (atN k)) (fun k hk=>hα (atN k)) htotal
    (by simp [atN]) ?_ A B C ?_ ?_ ?_ K hKA hKC hKB
  · intro k hk
    have hh := hcos ⟨k,hk⟩
    have h0:=hat ⟨k,hk⟩
    have h1:=hat' ⟨k,hk⟩
    simpa only [Function.comp_def,h0,h1] using hh
  · intro i; simpa only [Function.comp_def,hat] using hAB i
  · intro i; simpa only [Function.comp_def,hat'] using hAC i
  · intro i; simpa only [Function.comp_def,hat] using hBC i
end CannonPackingGeometry
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.ConnectedPlanarBounds ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
namespace CannonPlanarEuler
open Set Topology unitInterval CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem connected_planar_bounds (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hconn : IsPreconnected (support F Finset.univ)) (hcard : 3≤Nat.card ι) :
    Fintype.card ι+6≤3*(vertices F Finset.univ).card ∧
      faces F Finset.univ+4≤2*(vertices F Finset.univ).card := by
  let _ : Finite (Faces F) := face_finite F hF Q hQ
  let _ := Fintype.ofFinite (Faces F)
  have h3 : 3*Nat.card (Faces F)≤2*Nat.card ι := by
    calc
      _=∑ _ : Faces F,3 := by simp [Nat.card_eq_fintype_card,mul_comm]
      _≤∑ d : Faces F,Nat.card (regionEdges F ConnectedComponents.mk d) :=
        Finset.sum_le_sum (fun d _ => face_edges_card_three F hF Q hQ hcard d)
      _≤_ := total_face_incidence_le F hF Q hQ
  have hEuler := planar_euler F hF Q hQ hconn
  have hfaces : faces F Finset.univ=Nat.card (Faces F) := by
    unfold faces support Faces
    have he : (⋃ i ∈ (Finset.univ : Finset ι),range (F i))=⋃ i,range (F i) := by simp
    rw [he]
  rw [←hfaces,Nat.card_eq_fintype_card] at h3
  omega
end CannonPlanarEuler
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FaceVerticesCardThree ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem face_vertices_card_three (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hcard : 3≤Nat.card ι) (d : Faces F) : 3≤(faceVertices F d).card := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have h3 := face_edges_card_three F hF Q hQ hcard d
  obtain ⟨x,hx,y,hy,hxy⟩ := faceVertices_nontrivial F hF Q hQ d
  have h2 : 2≤(faceVertices F d).card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  by_contra hn
  have heq : (faceVertices F d).card=2 := by omega
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp heq
  have hend (i : ι) (hi : i∈regionEdges F ConnectedComponents.mk d) (t : I) (ht : t=0 ∨ t=1) :
      F i t=a ∨ F i t=b := by
    have hv : F i t∈faceVertices F d := (mem_faceVertices F d _).mpr ⟨⟨i,by rcases ht with rfl|rfl <;> simp⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi (mem_range_self t)⟩
    simpa only [heq,Finset.mem_insert,Finset.mem_singleton] using hv
  have hpair (i : ι) (hi : i∈regionEdges F ConnectedComponents.mk d) : a∈range (F i) ∧ b∈range (F i) := by
    have h₀ := hend i hi 0 (Or.inl rfl)
    have h₁ := hend i hi 1 (Or.inr rfl)
    rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁
    · exact False.elim ((F i).endpoints_ne (h₀.trans h₁.symm))
    · exact ⟨⟨0,h₀⟩,⟨1,h₁⟩⟩
    · exact ⟨⟨1,h₁⟩,⟨0,h₀⟩⟩
    · exact False.elim ((F i).endpoints_ne (h₀.trans h₁.symm))
  have hs : (regionEdges F ConnectedComponents.mk d).Subsingleton := by
    intro i hi j hj
    by_contra hij
    exact hab ((hF hij).2 ⟨(hpair i hi).1,(hpair j hj).1⟩ ⟨(hpair i hi).2,(hpair j hj).2⟩)
  have hsmall : Nat.card (regionEdges F ConnectedComponents.mk d)≤1 := by
    let _ : Subsingleton (regionEdges F ConnectedComponents.mk d) := hs.coe_sort
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  omega
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.PlanarBounds ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
noncomputable section
namespace CannonPlanarEuler
open Set Topology unitInterval CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence CannonPolygonal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [DecidableEq ι] in
theorem planar_bounds (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hcard : 3≤Nat.card ι) :
    Fintype.card ι+6≤3*(vertices F Finset.univ).card ∧
      Nat.card (Faces F)+4≤2*(vertices F Finset.univ).card := by
  classical
  let _ : Finite (Faces F) := CannonEmbeddedArc.Arc.faces_finite F hF Q hQ
  let _ := Fintype.ofFinite (Faces F)
  obtain ⟨c,A,hc,hA,h₀,h₁,hAS,hU⟩ := global_vertex_stellation F hF Q hQ
  let κ := ι ⊕ (Σ d : Faces F,faceVertices F d)
  let H : κ → Arc ℂ := Sum.elim F A
  have hHS : ∀ k,FiniteSupport (range (H k)) := by
    intro k
    rcases k with i|i
    · exact ⟨Q,hQ i⟩
    · exact hAS i
  obtain ⟨P,hP⟩ := FiniteSupport.iUnion hHS
  have hHP (k : κ) : range (H k)⊆⋃ q∈P,segment ℝ q.1 q.2 :=
    (subset_iUnion (fun k => range (H k)) k).trans hP
  have hsupp : support H Finset.univ=(⋃ i,range (F i))∪⋃ i,range (A i) := by
    simp [support,H,κ,iUnion_sum]
  let i₀ : ι := Classical.choice inferInstance
  have hsingle : range (F i₀)⊆support H Finset.univ := by
    rw [hsupp]
    exact (subset_iUnion (fun i=>range (F i)) i₀).trans subset_union_left
  have hconn : IsPreconnected (support H Finset.univ) := by
    have hh := stellar_old_point_no_cut F hF Q hQ c hc A h₀ h₁ hU
      (mem_iUnion.mpr ⟨i₀,mem_range_self (0:I)⟩)
    rw [←hsupp] at hh
    have hx : ((support H Finset.univ\{F i₀ 0})∩range (F i₀)).Nonempty :=
      ⟨F i₀ 1,⟨hsingle (mem_range_self 1),fun he => (F i₀).endpoints_ne he.symm⟩,mem_range_self 1⟩
    have hu := hh.union' hx (isPreconnected_range (F i₀).continuous)
    have he : (support H Finset.univ\{F i₀ 0})∪range (F i₀)=support H Finset.univ := by
      ext z
      constructor
      · exact fun h => h.elim (fun h=>h.1) (fun h=>hsingle h)
      · intro hz
        by_cases he : z=F i₀ 0
        · exact Or.inr (he ▸ mem_range_self 0)
        · exact Or.inl ⟨hz,he⟩
    rwa [he] at hu
  have hE : Fintype.card κ=Fintype.card ι+∑ d : Faces F,(faceVertices F d).card := by
    simp only [κ,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe]
  have hI : 3*Fintype.card (Faces F)≤∑ d : Faces F,(faceVertices F d).card := by
    calc
      _=∑ _ : Faces F,3 := by simp [mul_comm]
      _≤_ := Finset.sum_le_sum fun d _ => face_vertices_card_three F hF Q hQ hcard d
  have hV : (vertices H Finset.univ).card≤(vertices F Finset.univ).card+Fintype.card (Faces F) := by
    have hs : vertices H Finset.univ⊆vertices F Finset.univ∪Finset.univ.image c := by
      intro z hz
      obtain ⟨k,_,hk⟩ := (mem_vertices H Finset.univ z).mp hz
      rcases k with i|i
      · exact Finset.mem_union_left _ ((mem_vertices F Finset.univ z).mpr ⟨i,Finset.mem_univ _,hk⟩)
      · rcases hk with hk|hk
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨i.1,Finset.mem_univ _,(h₀ i).symm.trans hk⟩
        · apply Finset.mem_union_left
          have hv := ((mem_faceVertices F i.1 i.2.val).mp i.2.property).1
          obtain ⟨j,hj⟩ := hv
          exact (mem_vertices F Finset.univ z).mpr ⟨j,Finset.mem_univ _,by
            change A i 1=z at hk
            rw [h₁] at hk
            exact hj.imp (fun h=>h.trans hk) (fun h=>h.trans hk)⟩
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left ((Finset.card_image_le).trans_eq (Finset.card_univ)) _))
  have hH3 : 3≤Nat.card κ := by rw [Nat.card_eq_fintype_card,hE]; rw [Nat.card_eq_fintype_card] at hcard; omega
  have hB := (connected_planar_bounds H hA P hHP hconn hH3).1
  have hEB : Fintype.card ι+6≤3*(vertices F Finset.univ).card := by omega
  refine ⟨hEB,?_⟩
  have h3 : 3*Nat.card (Faces F)≤2*Nat.card ι := by
    calc
      _=∑ _ : Faces F,3 := by simp [Nat.card_eq_fintype_card,mul_comm]
      _≤∑ d : Faces F,Nat.card (regionEdges F ConnectedComponents.mk d) :=
        Finset.sum_le_sum (fun d _ => face_edges_card_three F hF Q hQ hcard d)
      _≤_ := total_face_incidence_le F hF Q hQ
  simp only [Nat.card_eq_fintype_card] at h3 ⊢
  omega
end CannonPlanarEuler
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.RetainedFacesSurplus ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology
noncomputable section
open Set Topology unitInterval
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem retained_faces_surplus (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (S : Finset ι) (hS : S.Nonempty) (hproper : S≠Finset.univ) :
    Nat.card {d : Faces F | regionEdges F ConnectedComponents.mk d⊆(S:Set ι)}+1≤
      Nat.card (Faces (fun i : S=> F i.val)) := by
  classical
  let K := ⋃ i,range (F i)
  let H : S → Arc ℂ := fun i=>F i.val
  let L := ⋃ i,range (H i)
  have hLK : L⊆K := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i.val,hi⟩
  have hLproper : (K\L).Nonempty := by
    have hn : ∃ i,i∉S := by
      by_contra hh
      push Not at hh
      exact hproper (Finset.eq_univ_of_forall hh)
    obtain ⟨i,hi⟩ := hn
    let t : I := ⟨1/2,by constructor <;> norm_num⟩
    have ht : t≠0 ∧ t≠1 := by constructor <;> intro h <;> have he := congrArg Subtype.val h <;> norm_num [t] at he
    refine ⟨F i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩,?_⟩
    intro hh
    obtain ⟨j,s,hs⟩ := mem_iUnion.mp hh
    have hij : i≠j.val := fun he=>hi (he ▸ j.property)
    exact ((hF hij).1 t s hs.symm).1.elim ht.1 ht.2
  let _ : Nonempty S := hS.to_subtype
  let _ : Finite (Faces H) := faces_finite H
    (fun i j hij=>hF (fun he=>hij (Subtype.ext he))) Q (fun i=>hQ i.val)
  let B := {d : Faces F | regionEdges F ConnectedComponents.mk d⊆(S:Set ι)}
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  have hcl (d : B) : IsClopen ((Subtype.val : (Lᶜ : Set ℂ) → ℂ) ⁻¹' face F d.val) := by
    constructor
    · have he : (Subtype.val : (Lᶜ : Set ℂ) → ℂ) ⁻¹' face F d.val=
          (Subtype.val : (Lᶜ : Set ℂ) → ℂ) ⁻¹' closure (face F d.val) := by
        ext z
        constructor
        · intro hz
          exact subset_closure hz
        · intro hz
          have _ : LocallyConnectedSpace (Kᶜ : Set ℂ) :=
            (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
          have hh := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d.val
          change z.val∈closure (region Kᶜ ConnectedComponents.mk d.val) at hz
          rw [hh] at hz
          rcases hz with hz|hz
          · exact hz
          · obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
            exact False.elim (z.property (mem_iUnion.mpr ⟨⟨i,d.property hi⟩,hzi⟩))
      rw [he]
      exact isClosed_closure.preimage continuous_subtype_val
    · exact (face_open F d.val).preimage continuous_subtype_val
  choose a ha using fun d : B=>face_nonempty F d.val
  let p (d : B) : (Lᶜ : Set ℂ) := ⟨a d,fun hL=>(ha d).1 (hLK hL)⟩
  obtain ⟨x,hxK,hxL⟩ := hLproper
  let f : Option B → Faces H := fun o=> match o with
    | none => ConnectedComponents.mk ⟨x,hxL⟩
    | some d => ConnectedComponents.mk (p d)
  have hkey (d : B) (y : (Lᶜ : Set ℂ)) (he : ConnectedComponents.mk y=ConnectedComponents.mk (p d)) : y.val∈face F d.val := by
    exact (hcl d).connectedComponent_subset (ha d) (ConnectedComponents.coe_eq_coe'.mp he)
  have hinj : Function.Injective f := by
    intro u v he
    rcases u with _|d <;> rcases v with _|e
    · rfl
    · have hh := hkey e ⟨x,hxL⟩ he
      exact False.elim (hh.1 hxK)
    · have hh := hkey d ⟨x,hxL⟩ he.symm
      exact False.elim (hh.1 hxK)
    · have hh := hkey e (p d) he
      have hde : d=e := Subtype.ext ((ha d).2.symm.trans hh.2)
      exact congrArg some hde
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite (Faces H)
  have hb := Nat.card_le_card_of_injective f hinj
  change Nat.card B + 1 ≤ Nat.card (Faces H)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using hb
end CannonEmbeddedArc.Arc
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.GraphPreconnected ===
section
section
section
section
noncomputable section
namespace CannonClosedCover
open Set
variable {X ι : Type*} [TopologicalSpace X] [Finite ι]
theorem graph_preconnected (G : SimpleGraph ι) (C : ι → Set X)
    (hclosed : ∀ i,IsClosed (C i))
    (hconn : IsPreconnected (⋃ i,C i)) (hne : ∀ i,(C i).Nonempty)
    (hadj : ∀ i j,i≠j → (C i∩C j).Nonempty → G.Adj i j) : G.Preconnected := by
  classical
  intro a b
  by_contra hb
  let U : Set X := ⋃ i : {i : ι | G.Reachable a i},C i.val
  let V : Set X := ⋃ i : {i : ι | ¬G.Reachable a i},C i.val
  have hU : IsClosed U := isClosed_iUnion_of_finite fun i=>hclosed i.val
  have hV : IsClosed V := isClosed_iUnion_of_finite fun i=>hclosed i.val
  have hsub : (⋃ i,C i)⊆U∪V := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases h : G.Reachable a i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  obtain ⟨x,hx⟩ := hne a
  obtain ⟨y,hy⟩ := hne b
  obtain ⟨z,hz,hzU,hzV⟩ := isPreconnected_closed_iff.mp hconn U V hU hV hsub
    ⟨x,mem_iUnion.mpr ⟨a,hx⟩,mem_iUnion.mpr ⟨⟨a,.rfl⟩,hx⟩⟩
    ⟨y,mem_iUnion.mpr ⟨b,hy⟩,mem_iUnion.mpr ⟨⟨b,hb⟩,hy⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzU
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzV
  have hneij : i.val≠j.val := fun h=>j.property (h ▸ i.property)
  exact j.property (i.property.trans (hadj _ _ hneij ⟨z,hi,hj⟩).reachable)
end CannonClosedCover
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.FiniteClosedLocal ===
section
section
section
section
noncomputable section
namespace CannonVertexLinks
open Set Metric Topology
lemma finite_closed_local {J X : Type*} [Finite J] [MetricSpace X]
    (C : J → Set X) (hC : ∀ j,IsClosed (C j)) (q : X) :
    ∃ r>0,∀ z∈ball q r,∀ j,z∈C j → q∈C j := by
  classical
  let U := ⋃ j : {j : J | q∉C j},C j.val
  have hU : IsClosed U := isClosed_iUnion_of_finite fun j=>hC j.val
  have hq : q∈Uᶜ := by
    rintro ⟨S,⟨j,rfl⟩,hq⟩
    exact j.property hq
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU.isOpen_compl q hq
  refine ⟨r,hr,?_⟩
  intro z hz j hj
  by_contra hn
  exact hsub hz (mem_iUnion.mpr ⟨⟨j,hn⟩,hj⟩)
lemma finite_pos_lower {J : Type*} [Finite J] (f : J → ℝ) (hf : ∀ j,0<f j) :
    ∃ r>0,∀ j,r<f j := by
  have ho : IsOpen (⋂j,Iio (f j)) := isOpen_iInter_of_finite fun _=>isOpen_Iio
  have hzero : (0:ℝ)∈⋂j,Iio (f j) := mem_iInter.mpr hf
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho 0 hzero
  refine ⟨ε/2,half_pos hε,mem_iInter.mp (hsub ?_)⟩
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
  linarith
end CannonVertexLinks
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.InteriorUnion ===
section
section
section
section
noncomputable section
namespace CannonFacialStars
open Set Topology
variable {X D V : Type*} [TopologicalSpace X] [Finite D]
theorem interior_union_at (C : D → Set X) (hC : ∀ d,IsClosed (C d))
    (hcover : ∀ x,∃ d,x∈C d) (S : Set D) {x : X}
    (hx : ∀ d,x∈C d → d∈S) : x∈interior (⋃ d∈S,C d) := by
  let B := ⋃ d∈Sᶜ,C d
  have hB : IsClosed B := isClosed_iUnion_of_finite fun d =>
    isClosed_iUnion_of_finite fun _ => hC d
  have hxB : x∈Bᶜ := by
    intro hxB
    obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp hxB
    exact hd (hx d hxd)
  apply mem_interior.mpr
  refine ⟨Bᶜ,?_,hB.isOpen_compl,hxB⟩
  intro y hy
  obtain ⟨d,hd⟩ := hcover y
  have hdS : d∈S := by
    by_contra hh
    exact hy (mem_iUnion₂.mpr ⟨d,hh,hd⟩)
  exact mem_iUnion₂.mpr ⟨d,hdS,hd⟩
end CannonFacialStars
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FacialStar ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [DecidableEq ι] in
lemma facial_closures_cover (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2) :
    ∀ x : ℂ,∃ d : Faces F,x∈closure (face F d) := by
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  have hd : Dense ((⋃ i,range (F i))ᶜ : Set ℂ) := (complex_finite_segments_compl_dense Q).mono (by
    intro x hx hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact hx (hQ i hi))
  have hC : IsClosed (⋃ d : Faces F,closure (face F d)) :=
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsub : (⋃ i,range (F i))ᶜ⊆⋃ d : Faces F,closure (face F d) := by
    intro x hx
    refine mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨x,hx⟩,subset_closure ?_⟩
    exact ⟨hx,rfl⟩
  intro x
  exact mem_iUnion.mp ((closure_minimal hsub hC) (hd x))
omit [DecidableEq ι] [Nonempty ι] in
theorem common_vertex_at (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) (x : ℂ) :
    ∃ v∈vertices F Finset.univ,∀ d : Faces F,x∈closure (face F d) → v∈faceVertices F d := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  by_cases hxv : Vertex F x
  · refine ⟨x,?_,fun d hd=>(mem_faceVertices F d x).mpr ⟨hxv,hd⟩⟩
    obtain ⟨i,hi⟩ := hxv
    exact (mem_vertices F Finset.univ x).mpr ⟨i,Finset.mem_univ _,hi⟩
  by_cases hxK : x∈⋃ i,range (F i)
  · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hxK
    have ht₀ : 0<t := by
      apply lt_of_le_of_ne (nonneg t)
      intro he
      exact hxv ⟨i,Or.inl (congrArg (F i) (show (0:I)=t from Subtype.ext he))⟩
    have ht₁ : t<1 := by
      apply lt_of_le_of_ne (le_one t)
      intro he
      exact hxv ⟨i,Or.inr (congrArg (F i) (show (1:I)=t from Subtype.ext he.symm))⟩
    refine ⟨F i 0,(mem_vertices F Finset.univ (F i 0)).mpr ⟨i,Finset.mem_univ _,Or.inl rfl⟩,?_⟩
    intro d hd
    apply (mem_faceVertices F d _).mpr
    refine ⟨⟨i,Or.inl rfl⟩,?_⟩
    exact region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe
      (show i∈regionEdges F ConnectedComponents.mk d from ⟨t,ht₀,ht₁,hd⟩) (mem_range_self 0)
  · let d := ConnectedComponents.mk (⟨x,hxK⟩ : ((⋃ i,range (F i))ᶜ : Set ℂ))
    obtain ⟨v,hv⟩ := hcorner d
    have hvV := ((mem_faceVertices F d v).mp hv).1
    obtain ⟨i,hi⟩ := hvV
    refine ⟨v,(mem_vertices F Finset.univ v).mpr ⟨i,Finset.mem_univ _,hi⟩,?_⟩
    intro c hxc
    have hcl := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe c
    change closure (face F c)=face F c∪_ at hcl
    rw [hcl] at hxc
    have hxface : x∈face F c := by
      rcases hxc with h|h
      · exact h
      · obtain ⟨j,-,hj⟩ := mem_iUnion₂.mp h
        exact (hxK (mem_iUnion.mpr ⟨j,hj⟩)).elim
    have hc : c=d := hxface.2.symm
    exact hc.symm ▸ hv
public def facialStar (F : ι → Arc ℂ) (v : ℂ) : Set ℂ :=
  ⋃ d : Faces F,⋃ (_ : v∈faceVertices F d),closure (face F d)
omit [DecidableEq ι] [Nonempty ι] in
lemma facialStar_closed (F : ι → Arc ℂ) [Finite (Faces F)] (v : ℂ) :
    IsClosed (facialStar F v) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
omit [DecidableEq ι] in
theorem facialStar_interiors_cover (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) :
    ∀ x : ℂ,∃ v∈vertices F Finset.univ,x∈interior (facialStar F v) := by
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  intro x
  obtain ⟨v,hv,hvd⟩ := common_vertex_at F hF Q hQ hcorner x
  exact ⟨v,hv,CannonFacialStars.interior_union_at _ (fun _=>isClosed_closure)
    (facial_closures_cover F hF Q hQ) {d | v∈faceVertices F d} hvd⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end
end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m24 : Prop := ∀ (t : unitInterval), (OAI.CannonWinding.lowerSemi t).im ≤ 0
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m24
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
