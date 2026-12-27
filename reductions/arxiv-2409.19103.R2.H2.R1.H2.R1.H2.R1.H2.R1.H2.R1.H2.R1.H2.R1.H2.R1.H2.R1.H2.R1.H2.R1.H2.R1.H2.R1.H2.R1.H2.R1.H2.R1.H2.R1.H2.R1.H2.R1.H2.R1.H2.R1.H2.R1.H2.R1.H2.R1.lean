import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Geometry.Cannon.PlaneTopology.IncidentFaces ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPlanarEuler CannonVertexLinks
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public abbrev IncidentFaces (F : ι → Arc ℂ) (q : ℂ) := {d : Faces F | q∈closure (face F d)}
public abbrev IncidentEdges (F : ι → Arc ℂ) (q : ℂ) := {i : ι | q∈range (F i)}
public def vertexFaceGraph (F : ι → Arc ℂ) (q : ℂ) : SimpleGraph (IncidentFaces F q) where
  Adj d c := d≠c ∧ ∃ i : ι,q∈range (F i) ∧
    i∈regionEdges F ConnectedComponents.mk d.val ∧
    i∈regionEdges F ConnectedComponents.mk c.val
  symm := ⟨by rintro d c ⟨hne,i,hi,hd,hc⟩; exact ⟨hne.symm,i,hi,hc,hd⟩⟩
  loopless := ⟨fun d h=>h.1 rfl⟩
omit [DecidableEq ι] [Nonempty ι] in
theorem vertexFaceGraph_preconnected [DecidableEq ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    {q : ℂ} (hq : Vertex F q) : (vertexFaceGraph F q).Preconnected := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨rF,hrF,hnearF⟩ := finite_closed_local (fun d : Faces F=>closure (face F d))
    (fun _=>isClosed_closure) q
  obtain ⟨rE,hrE,hnearE⟩ := finite_closed_local (fun i=>range (F i))
    (fun i=>(F i).compact_range.isClosed) q
  obtain ⟨rV,hrV,hnearV⟩ := finite_closed_local
    (fun v : (vertices F Finset.univ : Set ℂ)=>({v.val}:Set ℂ)) (fun _=>isClosed_singleton) q
  choose w hw using face_nonempty F
  have hqw (d : Faces F) : 0<dist (w d) q := by
    apply dist_pos.mpr
    intro h
    exact (hw d).1 (h.symm ▸ vertex_mem_support F hq)
  obtain ⟨rW,hrW,hfar⟩ := finite_pos_lower (fun d=>dist (w d) q) hqw
  let r := min (min rF rE) (min rV rW)/2
  have hr : 0<r := half_pos (lt_min (lt_min hrF hrE) (lt_min hrV hrW))
  have hsmall : r<rF ∧ r<rE ∧ r<rV ∧ r<rW := by
    have ht : r < min (min rF rE) (min rV rW) := half_lt_self (lt_min (lt_min hrF hrE) (lt_min hrV hrW))
    exact ⟨ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let C (d : IncidentFaces F q) : Set ℂ := sphere q r∩closure (face F d.val)
  have hcover : (⋃d,C d)=sphere q r := by
    apply Subset.antisymm
    · exact iUnion_subset fun _=>inter_subset_left
    · intro z hz
      obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ z
      have hqd := hnearF z (show z∈ball q rF from by rw [mem_ball,(mem_sphere.mp hz)]; exact hsmall.1) d hd
      exact mem_iUnion.mpr ⟨⟨d,hqd⟩,hz,hd⟩
  have hne (d : IncidentFaces F q) : (C d).Nonempty := by
    obtain ⟨z,hz,hzdist⟩ := Metric.mem_closure_iff.mp d.property r hr
    have hc : IsPreconnected (face F d.val) := (component_region_connected _ d.val).isPreconnected
    obtain ⟨y,hy,hyd⟩ := hc.intermediate_value hz (hw d.val)
      (continuous_id.dist continuous_const).continuousOn
      (show r∈Icc (dist z q) (dist (w d.val) q) from
        ⟨by rw [dist_comm]; exact hzdist.le,(hsmall.2.2.2.trans (hfar d.val)).le⟩)
    exact ⟨y,mem_sphere.mpr hyd,subset_closure hy⟩
  refine CannonClosedCover.graph_preconnected (vertexFaceGraph F q) C
    (fun _=>isClosed_sphere.inter isClosed_closure) ?_ hne ?_
  · rw [hcover]
    exact (isConnected_sphere (E:=ℂ) (by rw [Complex.rank_real_complex]; norm_num) q hr.le).isPreconnected
  intro d c hdc ⟨z,hzd,hzc⟩
  have hzq : z≠q := by intro h; have he := mem_sphere.mp hzd.1; rw [h,dist_self] at he; linarith
  have hzV : ¬Vertex F z := by
    intro hz
    obtain ⟨i,hi⟩ := hz
    have hv : z∈vertices F Finset.univ := (mem_vertices F Finset.univ z).mpr ⟨i,Finset.mem_univ _,hi⟩
    have hqz := hnearV z (by rw [mem_ball,mem_sphere.mp hzd.1]; exact hsmall.2.2.1) ⟨z,hv⟩ rfl
    exact hzq hqz.symm
  have hzK : z∈⋃i,range (F i) := by
    by_contra hn
    have get (a : Faces F) (ha : z∈closure (face F a)) : z∈face F a := by
      change z∈closure (region ((⋃ i,range (F i))ᶜ) ConnectedComponents.mk a) at ha
      rw [tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe a] at ha
      rcases ha with h|h
      · exact h
      · obtain ⟨i,-,hi⟩ := mem_iUnion₂.mp h
        exact (hn (mem_iUnion.mpr ⟨i,hi⟩)).elim
    have hd := get d.val hzd.2
    have hc := get c.val hzc.2
    exact hdc (Subtype.ext (hd.2.symm.trans hc.2))
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hzK
  have ht₀ : 0<t := by
    apply lt_of_le_of_ne (nonneg t)
    intro he
    exact hzV ⟨i,Or.inl (congrArg (F i) (show (0:I)=t from Subtype.ext he))⟩
  have ht₁ : t<1 := by
    apply lt_of_le_of_ne (le_one t)
    intro he
    exact hzV ⟨i,Or.inr (congrArg (F i) (show (1:I)=t from Subtype.ext he.symm))⟩
  refine ⟨hdc,i,?_,⟨t,ht₀,ht₁,hzd.2⟩,⟨t,ht₀,ht₁,hzc.2⟩⟩
  exact hnearE (F i t) (by rw [mem_ball,mem_sphere.mp hzd.1]; exact hsmall.2.1) i (mem_range_self t)
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public def vertexLink (F : ι → Arc ℂ) (q : ℂ) : SimpleGraph (IncidentEdges F q ⊕ IncidentFaces F q) where
  Adj
    | .inl i,.inr d => i.val∈regionEdges F ConnectedComponents.mk d.val
    | .inr d,.inl i => i.val∈regionEdges F ConnectedComponents.mk d.val
    | _,_ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩
omit [DecidableEq ι] [Nonempty ι] in
lemma edge_face_unique_two [DecidableEq ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (i : ι) {a b c : Faces F} (hab : a≠b)
    (ha : i∈regionEdges F ConnectedComponents.mk a)
    (hb : i∈regionEdges F ConnectedComponents.mk b)
    (hc : i∈regionEdges F ConnectedComponents.mk c) : c=a ∨ c=b := by
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨labels,hlabels⟩ := tame_edge_incident_labels F hF Q hQ ConnectedComponents.continuous_coe i
  have get (d : Faces F) (hd : i∈regionEdges F ConnectedComponents.mk d) : ∃ b,labels b=d := by
    obtain ⟨t,ht₀,ht₁,ht⟩ := hd
    have : d∈incident _ ConnectedComponents.mk (F i t) := ht
    rwa [hlabels t ht₀ ht₁] at this
  obtain ⟨u,hu⟩ := get a ha
  obtain ⟨v,hv⟩ := get b hb
  obtain ⟨w,hw⟩ := get c hc
  cases u <;> cases v <;> cases w <;> simp_all
theorem vertexLink_isCycles (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    {q : ℂ} (hq : Vertex F q) : (vertexLink F q).IsCycles := by
  classical
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  intro x hx
  cases x with
  | inl i =>
    obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i.val
    let a' : IncidentFaces F q := ⟨a,region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe ha i.property⟩
    let b' : IncidentFaces F q := ⟨b,region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hb i.property⟩
    apply Set.ncard_eq_two.mpr
    refine ⟨Sum.inr a',Sum.inr b',?_,?_⟩
    · intro h; exact hab (congrArg Subtype.val (Sum.inr.inj h))
    · ext z
      cases z with
      | inl j => simp [vertexLink]
      | inr d =>
        change (i.val∈regionEdges F ConnectedComponents.mk d.val) ↔ _
        constructor
        · intro hd
          rcases edge_face_unique_two F hF Q hQ i.val hab ha hb hd with h|h
          · exact Or.inl (congrArg Sum.inr (Subtype.ext h))
          · exact Or.inr (congrArg Sum.inr (Subtype.ext h))
        · rintro (h|h)
          · have hd : d=a' := Sum.inr.inj h
            exact hd.symm ▸ ha
          · have hd : d=b' := Sum.inr.inj h
            exact hd.symm ▸ hb
  | inr d =>
    obtain ⟨z,hz⟩ := hx
    cases z with
    | inr c => exact hz.elim
    | inl i =>
      obtain ⟨j,hji,hj,hqj⟩ := noncut_face_second_edge F hF Q hQ hK d.val hq hz i.property
      let j' : IncidentEdges F q := ⟨j,hqj⟩
      apply Set.ncard_eq_two.mpr
      refine ⟨Sum.inl i,Sum.inl j',?_,?_⟩
      · intro h; exact hji (congrArg Subtype.val (Sum.inl.inj h)).symm
      · ext z
        cases z with
        | inr c => simp [vertexLink]
        | inl k =>
          change (k.val∈regionEdges F ConnectedComponents.mk d.val) ↔ _
          constructor
          · intro hk
            rcases face_edge_eq F hF Q hQ hq (hK q) d.val hji.symm hz hj hk i.property hqj k.property with h|h
            · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
            · exact Or.inr (congrArg Sum.inl (Subtype.ext h))
          · rintro (h|h)
            · have hk : k=i := Sum.inl.inj h
              exact hk.symm ▸ hz
            · have hk : k=j' := Sum.inl.inj h
              exact hk.symm ▸ hj
theorem vertexLink_preconnected (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    {q : ℂ} (hq : Vertex F q) : (vertexLink F q).Preconnected := by
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hins (a b : IncidentFaces F q) : (vertexLink F q).Reachable (.inr a) (.inr b) := by
    obtain ⟨p⟩ := vertexFaceGraph_preconnected F hF Q hQ hq a b
    induction p with
    | nil => exact .rfl
    | @cons a b c h p ih =>
      obtain ⟨-,i,hi,ha,hb⟩ := h
      exact ((show (vertexLink F q).Adj (.inr a) (.inl ⟨i,hi⟩) from ha).reachable.trans
        (show (vertexLink F q).Adj (.inl ⟨i,hi⟩) (.inr b) from hb).reachable).trans ih
  have hface (x : IncidentEdges F q ⊕ IncidentFaces F q) :
      ∃ a : IncidentFaces F q,(vertexLink F q).Reachable x (.inr a) := by
    cases x with
    | inr a => exact ⟨a,.rfl⟩
    | inl i =>
      obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i.val
      let a' : IncidentFaces F q := ⟨a,region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe ha i.property⟩
      exact ⟨a',(show (vertexLink F q).Adj (.inl i) (.inr a') from ha).reachable⟩
  intro x y
  obtain ⟨a,ha⟩ := hface x
  obtain ⟨b,hb⟩ := hface y
  exact (ha.trans (hins a b)).trans hb.symm
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.VertexLinkOrder ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem vertexLink_order (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    {q : ℂ} (hq : Vertex F q) :
    ∃ n:ℕ,∃ hn:0<n,∃ e:Fin n≃IncidentEdges F q,∃ a:Fin n≃IncidentFaces F q,
      2≤n ∧ (∀ i,(e i).val∈regionEdges F ConnectedComponents.mk (a i).val) ∧
      (∀ i,(e (CannonCycleOrder.next hn i)).val∈regionEdges F ConnectedComponents.mk (a i).val) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hgraph : CannonCycleOrder.bipartite
      (fun (e : IncidentEdges F q) (a : IncidentFaces F q)=>e.val∈regionEdges F ConnectedComponents.mk a.val)=vertexLink F q := by
    ext x y; cases x <;> cases y <;> rfl
  apply CannonCycleOrder.exists_order
    (fun (e : IncidentEdges F q) (a : IncidentFaces F q)=>e.val∈regionEdges F ConnectedComponents.mk a.val)
    (by rw [hgraph]; exact vertexLink_isCycles F hF Q hQ hK hq)
    (by rw [hgraph]; exact vertexLink_preconnected F hF Q hQ hK hq)
  obtain ⟨i,hi⟩ := hq
  have hqi : q∈range (F i) := hi.elim (fun h=>h ▸ ⟨0,rfl⟩) (fun h=>h ▸ ⟨1,rfl⟩)
  obtain ⟨face,_,_,hface,_⟩ := noncut_edge_two_faces F hF Q hQ hK i
  have hqa := region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hface hqi
  exact ⟨⟨i,hqi⟩,⟨face,hqa⟩,hface⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.MetricStarFlat ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPlanarEuler CannonPackingGeometry
variable {ι  :  Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem metric_star_flat (F  :  ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (aa bb : ι → Faces F) (hab : ∀i,aa i≠bb i)
    (haa : ∀i,i∈regionEdges F ConnectedComponents.mk (aa i))
    (hbb : ∀i,i∈regionEdges F ConnectedComponents.mk (bb i))
    (r : ℂ → ℝ) (hr : ∀q,0<r q) (c : Faces F → ℂ → ℂ)
    (hc : ∀d,∀u∈faceVertices F d,∀v∈faceVertices F d,u≠v  →  dist (c d u) (c d v)=r u+r v)
    (K : ι → (ℂ ≃ᵢ ℂ))
    (hfold : ∀j,Folds (K j) (c (aa j)) (c (bb j)) (faceVertices F (aa j)) (faceVertices F (bb j)) (F j 0) (F j 1))
    {q : ℂ} (hq : Vertex F q) [Fintype (IncidentFaces F q)]
    (α : IncidentFaces F q → ℝ) (hα : ∀d,α d∈Ioo (0 : ℝ) Real.pi)
    (hs : ∑d,α d=2*Real.pi)
    (hcos : ∀d : IncidentFaces F q,∀u∈faceVertices F d.val,∀v∈faceVertices F d.val,
      q≠u  →  q≠v  →  u≠v  →
      2*(r q+r u)*(r q+r v)*Real.cos (α d)=(r q+r u)^2+(r q+r v)^2-(r u+r v)^2)  :
    ∃ t : Faces F → (ℂ ≃ᵢ ℂ),∀j,q∈range (F j)  →  K j*t (aa j)=t (bb j) := by
  classical
  let _  :  LocallyConnectedSpace ((⋃ i,range (F i))ᶜ  :  Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _  :  DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ  :  Set ℂ)) := inferInstance
  obtain ⟨n,hn,e,a,hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let nx:=CannonCycleOrder.next hn
  have hnxi (i : Fin n) : nx i≠i := CannonCycleOrder.next_ne hn hn2 i
  have exist_w (i : Fin n) : ∃w,Spans (F (e i).val) q w := vertex_spans F hF hq (e i).property
  choose w hw using exist_w
  have hwinj : Function.Injective w := by
    intro i j hij
    have hh:=spans_edge_unique F hF (hw i) (hij ▸ hw j)
    exact e.injective (Subtype.ext hh)
  have hww (i : Fin n) : w i≠w (nx i) := fun hh=>hnxi i (hwinj hh).symm
  have hm (i : Fin n) : q∈faceVertices F (a i).val ∧ w i∈faceVertices F (a i).val ∧ w (nx i)∈faceVertices F (a i).val := by
    refine ⟨(mem_faceVertices F _ _).mpr ⟨hq,(a i).property⟩,?_,?_⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw i).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hei i) (hw i).mem_right⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw (nx i)).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hen i) (hw (nx i)).mem_right⟩
  have hget (i : Fin n)  :  ∃J : ℂ ≃ᵢ ℂ,
      Folds J (c (a i).val) (c (a (nx i)).val)
        (faceVertices F (a i).val) (faceVertices F (a (nx i)).val) q (w (nx i)) ∧
      ((J=K (e (nx i)).val ∧ aa (e (nx i)).val=(a i).val ∧ bb (e (nx i)).val=(a (nx i)).val) ∨
       (J=(K (e (nx i)).val).symm ∧ bb (e (nx i)).val=(a i).val ∧ aa (e (nx i)).val=(a (nx i)).val)) := by
    let j := (e (nx i)).val
    have haf  :  (a i).val≠(a (nx i)).val := fun hh=>hnxi i (a.injective (Subtype.ext hh)).symm
    have hpa := edge_face_unique_two F hF Q hQ j haf (hen i) (hei (nx i)) (haa j)
    have hpb := edge_face_unique_two F hF Q hQ j haf (hen i) (hei (nx i)) (hbb j)
    have hfo  :  Folds (K j) (c (aa j)) (c (bb j)) (faceVertices F (aa j)) (faceVertices F (bb j)) q (w (nx i)) := by
      have hsp : Spans (F j) q (w (nx i)) := hw (nx i)
      rcases hsp with ⟨h0,h1⟩|⟨h1,h0⟩
      · simpa only [←h0,←h1] using hfold j
      · simpa only [←h0,←h1] using (hfold j).swap
    rcases hpa with hpa|hpa <;> rcases hpb with hpb|hpb
    · exact ((hab j) (hpa.trans hpb.symm)).elim
    · exact ⟨K j,by simpa only [hpa,hpb] using hfo,Or.inl ⟨rfl,hpa,hpb⟩⟩
    · exact ⟨(K j).symm,by simpa only [hpa,hpb] using hfo.symm,Or.inr ⟨rfl,hpb,hpa⟩⟩
    · exact ((hab j) (hpa.trans hpb.symm)).elim
  choose J hJ hpair using hget
  obtain ⟨t,ht⟩ := finite_cyclic_folded_frames hn
    (fun i=>r q+r (w i)) (fun i=>α (a i)) (fun i=>r (w i)+r (w (nx i)))
    (fun i=>add_pos (hr _) (hr _)) (fun i=>add_pos (hr _) (hr _)) (fun i=>hα (a i))
    ((a.sum_comp α).trans hs)
    (fun i=>hcos (a i) _ (hm i).2.1 _ (hm i).2.2 (hw i).ne (hw (nx i)).ne (hww i))
    (fun i=>c (a i).val q) (fun i=>c (a i).val (w i)) (fun i=>c (a i).val (w (nx i)))
    (fun i=>hc _ _ (hm i).1 _ (hm i).2.1 (hw i).ne)
    (fun i=>hc _ _ (hm i).1 _ (hm i).2.2 (hw (nx i)).ne)
    (fun i=>hc _ _ (hm i).2.1 _ (hm i).2.2 (hww i)) J
    (fun i=>(hJ i).1) (fun i=>(hJ i).2.1)
    (fun i=>(hJ i).2.2 _ (hm i).2.1 (hw i).ne.symm (hww i) _
      (hm (nx i)).2.2 (hw (nx (nx i))).ne.symm (hww (nx i)).symm)
  let T : Faces F → (ℂ ≃ᵢ ℂ) := fun d=>if h : q∈closure (face F d) then t (a.symm ⟨d,h⟩) else 1
  have hT (i : Fin n) : T (a i).val=t i := by
    dsimp only [T]
    have hp : q∈closure (face F (a i).val) := (a i).property
    rw [dif_pos hp]
    simp
  refine ⟨T,fun j hj=>?_⟩
  obtain ⟨i,hi⟩ := CannonCycleOrder.next_surjective hn (e.symm ⟨j,hj⟩)
  have hei'  :  (e (nx i)).val=j := by
    change (e (CannonCycleOrder.next hn i)).val=j
    rw [hi]; simp
  have hti := ht i
  rcases hpair i with ⟨hJ,hA,hB⟩|⟨hJ,hB,hA⟩
  · rw [hei'] at hJ hA hB
    rw [hA,hB,hT,hT]
    simpa only [hJ] using hti
  · rw [hei'] at hJ hA hB
    rw [hA,hB,hT,hT]
    have hh:=congrArg (fun z=>(K j)*z) hti
    rw [hJ] at hh
    change K j * t (nx i) = _
    have hc : K j * (K j).symm = 1 := by ext z; exact (K j).apply_symm_apply z
    simpa only [←mul_assoc,hc,one_mul] using hh.symm
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
lemma facial_vertex_has_edge (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (d : Faces F) {q : ℂ} (hq : q∈faceVertices F d) :
    ∃ i∈regionEdges F ConnectedComponents.mk d,F i 0=q ∨ F i 1=q := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  have hq' := (mem_faceVertices F d q).mp hq
  have hcl := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d
  change closure (face F d)=face F d∪⋃ e∈regionEdges F ConnectedComponents.mk d,range (F e) at hcl
  have hx := hq'.2
  rw [hcl] at hx
  have hs := hx.resolve_left (fun hh=>hh.1 (vertex_mem_support F hq'.1))
  obtain ⟨i,hi,t,ht⟩ := mem_iUnion₂.mp hs
  refine ⟨i,hi,?_⟩
  rcases vertex_parameter F hF i (ht.symm ▸ hq'.1) with h|h
  · exact Or.inl (h ▸ ht)
  · exact Or.inr (h ▸ ht)
omit [Nonempty ι] in
lemma facial_edge_ends (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (d : Faces F) {i : ι} (hi : i∈regionEdges F ConnectedComponents.mk d) :
    F i 0∈faceVertices F d ∧ F i 1∈faceVertices F d := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i => (F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  constructor
  · exact (mem_faceVertices F d _).mpr ⟨⟨i,Or.inl rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi (mem_range_self 0)⟩
  · exact (mem_faceVertices F d _).mpr ⟨⟨i,Or.inr rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi (mem_range_self 1)⟩
theorem proper_facial_bound (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hthree : ∀ d : Faces F,3≤Nat.card (regionEdges F ConnectedComponents.mk d))
    (T : Finset ℂ) (hproper : ¬vertices F Finset.univ⊆T)
    (hB : ∃ d : Faces F,faceVertices F d⊆T) :
    Nat.card {d : Faces F | faceVertices F d⊆T}+5≤2*T.card := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i=>F i 0∈T ∧ F i 1∈T)
  have heq (d : Faces F) : regionEdges F ConnectedComponents.mk d⊆(S:Set ι) ↔ faceVertices F d⊆T := by
    constructor
    · intro hs q hq
      obtain ⟨i,hi,h⟩ := facial_vertex_has_edge F hF Q hQ d hq
      have ht := (Finset.mem_filter.mp (hs hi)).2
      exact h.elim (fun h=>h ▸ ht.1) (fun h=>h ▸ ht.2)
    · intro ht i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨ht (facial_edge_ends F hF Q hQ d hi).1,ht (facial_edge_ends F hF Q hQ d hi).2⟩⟩
  obtain ⟨d,hd⟩ := hB
  have hS3 : 3≤S.card := by
    have hh := Nat.card_mono (Set.toFinite (S:Set ι)) ((heq d).mpr hd)
    simpa only [Nat.card_coe_set_eq,Set.ncard_coe_finset] using (hthree d).trans hh
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSp : S≠Finset.univ := by
    intro he
    apply hproper
    intro q hq
    obtain ⟨i,_,hq⟩ := (mem_vertices F Finset.univ q).mp hq
    have hi : i∈S := he ▸ Finset.mem_univ i
    have ht := (Finset.mem_filter.mp hi).2
    exact hq.elim (fun h=>h ▸ ht.1) (fun h=>h ▸ ht.2)
  let _ : Nonempty S := hS.to_subtype
  let H : S → Arc ℂ := fun i=>F i.val
  have hHV : vertices H Finset.univ⊆T := by
    intro q hq
    obtain ⟨i,_,hq⟩ := (mem_vertices H Finset.univ q).mp hq
    have ht := (Finset.mem_filter.mp i.property).2
    exact hq.elim (fun h=>h ▸ ht.1) (fun h=>h ▸ ht.2)
  have hV := Finset.card_le_card hHV
  have hp := (planar_bounds H (fun _ _ hn=>hF (fun he=>hn (Subtype.ext he))) Q
    (fun i=>hQ i.val) (by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hS3)).2
  have hr := retained_faces_surplus F hF Q hQ S hS hSp
  have hset : {d : Faces F | regionEdges F ConnectedComponents.mk d⊆(S:Set ι)}=
      {d : Faces F | faceVertices F d⊆T} := Set.ext heq
  rw [hset] at hr
  change Nat.card {d : Faces F | faceVertices F d⊆T}+1≤Nat.card (Faces H) at hr
  omega
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.IntrinsicCircleData ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem triangular_graph_radii (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (htri : ∀ d : Faces F,∃ i j k : ι,i≠j ∧ j≠k ∧ k≠i ∧
      closure (face F d)=face F d∪(range (F i)∪range (F j)∪range (F k)))
    (out : Faces F) :
    let _ : Finite (Faces F) := faces_finite F hF Q hQ
    let _ := Fintype.ofFinite (Faces F)
    let _ := Classical.decEq (Faces F)
    let V := vertices F Finset.univ
    let A := {d : Faces F // d≠out}
    ∃ vertex : A × Fin 3 → V,
      (∀ f,Function.Injective (fun k=>vertex (f,k))) ∧
      (∀ f,range (fun k=>(vertex (f,k)).val)=(faceVertices F f.val : Set ℂ)) ∧
      ∃ θ : A × Fin 3 → ℝ, ∃ r : V → ℝ,∃ q : A → ℝ,
        (∀ i,θ i∈Ioo (0:ℝ) Real.pi) ∧
        (∀ f,∑ k:Fin 3,θ (f,k)=Real.pi) ∧
        (∀ v,(∑ i : A×Fin 3,if vertex i=v then θ i else 0)=
          if v.val∈faceVertices F out then Real.pi/3 else 2*Real.pi) ∧
        (∀ v,0<r v) ∧ (∀ f,0<q f) ∧
        ∀ i,Real.tan (θ i/2)=q i.1/r (vertex i) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ := Fintype.ofFinite (Faces F)
  dsimp only
  let V := vertices F Finset.univ
  let A := {d : Faces F // d≠out}
  let corners : Faces F → Finset V := fun d=>Finset.univ.filter (fun v=>v.val∈faceVertices F d)
  have himage (d : Faces F) : (corners d).image (fun v:V=>v.val)=faceVertices F d := by
    ext z
    simp only [Finset.mem_image,corners,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hz
      have hv : z∈V := by
        obtain ⟨i,hi⟩ := ((mem_faceVertices F d z).mp hz).1
        exact (mem_vertices F Finset.univ z).mpr ⟨i,Finset.mem_univ _,hi⟩
      exact ⟨⟨z,hv⟩,hz,rfl⟩
  obtain ⟨hcorner,hEuler,_⟩ := CannonPlanarEuler.triangular_counts F hF Q hQ hK htri
  have hthree (d : Faces F) : (corners d).card=3 := by
    rw [←hcorner d,←himage d,Finset.card_image_of_injective _ Subtype.val_injective]
  have hregion (d : Faces F) : 3≤Nat.card (regionEdges F ConnectedComponents.mk d) := by
    rw [←noncut_facial_vertices_edges F hF Q hQ hK d,hcorner d]
  have hbounds (T : Finset V) (hT : T≠Finset.univ) (hB : ∃ d,corners d⊆T) :
      (Finset.univ.filter fun d=>corners d⊆T).card+5≤2*T.card := by
    let U := T.image (fun v:V=>v.val)
    have heq (d : Faces F) : corners d⊆T ↔ faceVertices F d⊆U := by
      rw [←himage d]
      exact (Finset.image_subset_image_iff Subtype.val_injective).symm
    have hproper : ¬vertices F Finset.univ⊆U := by
      intro hh
      apply hT
      apply Finset.eq_univ_of_forall
      intro v
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp (hh v.property)
      have : w=v := Subtype.ext he
      exact this ▸ hw
    have hb : ∃ d,faceVertices F d⊆U := by
      obtain ⟨d,hd⟩ := hB
      exact ⟨d,(heq d).mp hd⟩
    have hp := proper_facial_bound F hF Q hQ hregion U hproper hb
    have hn : Nat.card {d : Faces F | faceVertices F d⊆U}=
        (Finset.univ.filter fun d=>corners d⊆T).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun d=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and,heq,Set.mem_ofPred_eq])
    rw [hn,Finset.card_image_of_injective _ Subtype.val_injective] at hp
    exact hp
  have hE : Fintype.card (Faces F)+4=2*Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hEuler
  obtain ⟨htotal,hcut⟩ := CannonTriangleCuts.disk_demands corners out (hthree out) hE hbounds
  let en (d : Faces F) : Fin 3 ≃ corners d := (Finset.equivFinOfCardEq (hthree d)).symm
  let vertex : A×Fin 3 → V := fun i=>(en i.1.val i.2).val
  have hinj (f:A) : Function.Injective (fun k=>vertex (f,k)) :=
    Subtype.val_injective.comp (en f.val).injective
  have hmem (f:A) (v:V) : (∃ k,vertex (f,k)=v) ↔ v.val∈faceVertices F f.val := by
    constructor
    · rintro ⟨k,rfl⟩
      exact (Finset.mem_filter.mp (en f.val k).property).2
    · intro hv
      have hh : v∈corners f.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
      obtain ⟨k,hk⟩ := (en f.val).surjective ⟨v,hh⟩
      exact ⟨k,congrArg Subtype.val hk⟩
  have hcut' (S : Finset V) (hs:S.Nonempty) (hsp:S≠Finset.univ) :
      (∑ v∈S,CannonTriangleCuts.demand (corners out) v)<
      3*(CannonPackingGeometry.neighborFaces (fun v f=>∃ k,vertex (f,k)=v) S).card := by
    convert hcut S hs hsp using 2
    congr 1
    ext f
    simp only [CannonPackingGeometry.neighborFaces,Finset.mem_filter,Finset.mem_univ,true_and,hmem,corners]
  obtain ⟨θ,r,q,hθ,hθf,hθv,hr,hq,htan⟩ := CannonPackingGeometry.strict_cuts_give_radii
    vertex hinj (CannonTriangleCuts.demand (corners out))
    (CannonTriangleCuts.demand_pos _) hcut' htotal
  refine ⟨vertex,hinj,?_,θ,r,q,hθ,hθf,?_,hr,hq,htan⟩
  · intro f
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      exact (hmem f _).mp ⟨k,rfl⟩
    · intro hz
      have hv : z∈V := by
        obtain ⟨i,hi⟩ := ((mem_faceVertices F f.val z).mp hz).1
        exact (mem_vertices F Finset.univ z).mpr ⟨i,Finset.mem_univ _,hi⟩
      obtain ⟨k,hk⟩ := (hmem f ⟨z,hv⟩).mpr hz
      exact ⟨k,congrArg Subtype.val hk⟩
  · intro v
    rw [hθv]
    simp only [CannonTriangleCuts.demand,corners,Finset.mem_filter,Finset.mem_univ,true_and]
    split_ifs <;> norm_num
    ring
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def HasIntrinsicCircleData (F : ι → Arc ℂ) [Fintype (Faces F)] (out : Faces F) : Prop := by
  classical
  exact
   let V := vertices F Finset.univ
   let A := {d : Faces F // d≠out}
   ∃ vertex : A×Fin 3 → V,
    (∀ f,Function.Injective (fun k=>vertex (f,k))) ∧
    (∀ f,range (fun k=>(vertex (f,k)).val)=(faceVertices F f.val : Set ℂ)) ∧
    ∃ θ : A×Fin 3 → ℝ,∃ r : V → ℝ,∃ q : A → ℝ,
      (∀ i,θ i∈Ioo (0:ℝ) Real.pi) ∧
      (∀ f,∑ k:Fin 3,θ (f,k)=Real.pi) ∧
      (∀ v,(∑ i : A×Fin 3,if vertex i=v then θ i else 0)=
        if v.val∈faceVertices F out then Real.pi/3 else 2*Real.pi) ∧
      (∀ v,0<r v) ∧ (∀ f,0<q f) ∧
      ∀ i,Real.tan (θ i/2)=q i.1/r (vertex i)
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.EdgesConfinedCore ===
section
section
section
section
noncomputable section
namespace CannonForest
open Set
theorem edges_confined_to_core {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (S : Set V) (hS : (G.induce S).Preconnected)
    (hother : ∀ x∉S,∀ y,G.Adj x y → ∃ z,G.Adj x z ∧ z≠y) :
    ∀ x y,G.Adj x y → x∈S ∧ y∈S := by
  classical
  let R : SimpleGraph V := {
    Adj := fun x y=>G.Adj x y ∧ ¬(x∈S ∧ y∈S)
    symm := ⟨fun x y h=>⟨h.1.symm,fun hh=>h.2 hh.symm⟩⟩
    loopless := ⟨fun x h=>h.1.ne rfl⟩ }
  have hRG : R≤G := fun _ _ h=>h.1
  have acR := hG.anti hRG
  have unique_core {x y:V} (hx:x∈S) (hy:y∈S) (hxy:R.Reachable x y) : x=y := by
    by_contra hn
    obtain ⟨p,hp⟩ := hxy.exists_isPath
    obtain ⟨q,hq⟩ := (hS ⟨x,hx⟩ ⟨y,hy⟩).exists_isPath
    let f : G.induce S →g G := ⟨Subtype.val,fun h=>h⟩
    have he : p.mapLe hRG=q.map f := Subtype.mk.inj
      (hG.subsingleton_path x y |>.elim ⟨_,hp.mapLe hRG⟩ ⟨_,hq.map Subtype.val_injective⟩)
    have hs : ∀ z∈p.support,z∈S := by
      intro z hz
      have hz' : z∈(p.mapLe hRG).support := by simpa using hz
      rw [he,SimpleGraph.Walk.support_map] at hz'
      obtain ⟨w,-,rfl⟩ := List.mem_map.mp hz'
      exact w.property
    have hpne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hn
    exact (p.adj_snd hpne).2 ⟨hx,hs _ (List.mem_of_mem_tail (p.snd_mem_tail_support hpne))⟩
  have hempty : R=⊥ := by
    ext x y
    constructor
    · intro hxy
      let c := R.connectedComponentMk x
      let a : c.supp := ⟨x,rfl⟩
      let b : c.supp := ⟨y,SimpleGraph.ConnectedComponent.sound hxy.reachable.symm⟩
      have hab : a≠b := fun h=>hxy.ne (congrArg Subtype.val h)
      let _ : Nontrivial c.supp := ⟨⟨a,b,hab⟩⟩
      let _ : Fintype c.supp := Fintype.ofFinite c.supp
      obtain ⟨u,v,huv,hu,hv⟩ := (acR.isTree_connectedComponent c).exists_ne_and_degree_eq_one
      have leaves (z : c.supp) (hz : c.toSimpleGraph.degree z=1) : z.val∈S := by
        by_contra hn
        obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hz
        have hwG : G.Adj z.val w.val := hRG hw
        obtain ⟨t,ht,htw⟩ := hother z.val hn w.val hwG
        have htR : R.Adj z.val t := ⟨ht,fun h=>hn h.1⟩
        let t' : c.supp := ⟨t,c.mem_supp_of_adj_mem_supp z.property htR⟩
        have hadj : c.toSimpleGraph.Adj z t' := htR
        exact htw (congrArg Subtype.val (hunique _ hadj))
      have huvR : R.Reachable u.val v.val :=
        SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)
      exact huv (Subtype.ext (unique_core (leaves u hu) (leaves v hv) huvR))
    · exact False.elim
  intro x y hxy
  by_contra hn
  have h : R.Adj x y := ⟨hxy,hn⟩
  rw [hempty] at h
  exact h
end CannonForest
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.EdgeGraph ===
section
section
section
section
noncomputable section
namespace CannonForest
open Set
theorem empty_of_no_leaves {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic)
    (hother : ∀ x y,G.Adj x y → ∃ z,G.Adj x z ∧ z≠y) : G=⊥ := by
  classical
  ext x y
  constructor
  · intro hxy
    let c := G.connectedComponentMk x
    let a : c.supp := ⟨x,rfl⟩
    let b : c.supp := ⟨y,SimpleGraph.ConnectedComponent.sound hxy.reachable.symm⟩
    have hab : a≠b := fun h=>hxy.ne (congrArg Subtype.val h)
    let _ : Nontrivial c.supp := ⟨⟨a,b,hab⟩⟩
    let _ : Fintype c.supp := Fintype.ofFinite c.supp
    obtain ⟨v,hv⟩ := (hG.isTree_connectedComponent c).exists_vert_degree_one_of_nontrivial
    obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    have hval : G.Adj v.val w.val := hw
    obtain ⟨z,hz,hzw⟩ := hother v.val w.val hval
    have hzc : z∈c.supp := c.mem_supp_of_adj_mem_supp v.property hz
    let z' : c.supp := ⟨z,hzc⟩
    have hvz : c.toSimpleGraph.Adj v z' := hz
    exact (hzw (congrArg Subtype.val (hunique _ hvz))).elim
  · exact False.elim
end CannonForest
end
end
section
noncomputable section
namespace CannonGraphGauge
open Set
variable {V E D : Type*} [Fintype E] [Group D]
public def edgeGraph (a b : E→V) (hneq:∀i,a i≠b i) (S:Set E) : SimpleGraph V where
  Adj x y := ∃ i∈S,(a i=x ∧ b i=y) ∨ (a i=y ∧ b i=x)
  symm := ⟨by
    rintro x y ⟨i,hi,h|h⟩
    · exact ⟨i,hi,Or.inr h⟩
    · exact ⟨i,hi,Or.inl h⟩⟩
  loopless := ⟨by rintro x ⟨i,hi,h|h⟩ <;> exact hneq i (h.1.trans h.2.symm)⟩
public def goodEdges (a b:E→V) (K:E→D) (v:V→D) : Finset E := by
  classical
  exact Finset.univ.filter fun i=>K i*v (a i)=v (b i)
@[simp] lemma mem_goodEdges (a b:E→V) (K:E→D) (v:V→D) (i:E) :
    i∈goodEdges a b K v ↔ K i*v (a i)=v (b i) := by
  classical
  simp [goodEdges]
theorem exists_connected_good (a b:E→V) (hneq:∀i,a i≠b i) (K:E→D)
    (hconn:(edgeGraph a b hneq univ).Preconnected) :
    ∃ v:V→D,(edgeGraph a b hneq (goodEdges a b K v : Set E)).Preconnected := by
  classical
  let S : Finset (Finset E) := Finset.univ.filter fun A=>∃ v:V→D,goodEdges a b K v=A
  have hS : S.Nonempty := ⟨goodEdges a b K (fun _=>1),by simp [S]⟩
  obtain ⟨A,hAS,hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp hAS).2
  have hmaxv (w:V→D) : (goodEdges a b K w).card≤(goodEdges a b K v).card :=
    hmax _ (by simp [S])
  let H := edgeGraph a b hneq (goodEdges a b K v : Set E)
  have hreach (i:E) : H.Reachable (a i) (b i) := by
    by_contra hn
    let C (x:V) : Prop := H.Reachable (a i) x
    let γ := (K i*v (a i))⁻¹*v (b i)
    let w (x:V) : D := if C x then v x*γ else v x
    have hpres : goodEdges a b K v⊆goodEdges a b K w := by
      intro j hj
      have hadj : H.Adj (a j) (b j) := ⟨j,hj,Or.inl ⟨rfl,rfl⟩⟩
      have hc : C (a j)↔C (b j) :=
        ⟨fun h=>h.trans hadj.reachable,fun h=>h.trans hadj.reachable.symm⟩
      apply (mem_goodEdges ..).mpr
      have he := (mem_goodEdges a b K v j).mp hj
      by_cases ha : C (a j)
      · simp only [w,if_pos ha,if_pos (hc.mp ha),←mul_assoc,he]
      · simp only [w,if_neg ha,if_neg (mt hc.mpr ha),he]
    have hiw : i∈goodEdges a b K w := by
      apply (mem_goodEdges ..).mpr
      have hai : C (a i) := .rfl
      have hbi : ¬C (b i) := hn
      simp [w,hai,hbi,γ,←mul_assoc]
    have hiv : i∉goodEdges a b K v := by
      intro hi
      exact hn (show H.Adj (a i) (b i) from ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩).reachable
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hpres,fun he=>hiv (he ▸ hiw)⟩)
    exact (not_lt_of_ge (hmaxv w)) hlt
  refine ⟨v,?_⟩
  intro x y
  obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => exact .rfl
  | @cons x y z h p ih =>
    obtain ⟨i,-,h|h⟩ := h
    · exact (h.1 ▸ h.2 ▸ hreach i).trans ih
    · exact (h.2 ▸ h.1 ▸ (hreach i).symm).trans ih
theorem exists_connected_good_restrict (a b:E→V) (hneq:∀i,a i≠b i) (K:E→D)
    (R:Set E) (hconn:(edgeGraph a b hneq R).Preconnected) :
    ∃ v:V→D,(edgeGraph a b hneq (R∩(goodEdges a b K v : Set E))).Preconnected := by
  classical
  let I := {i // i∈R}
  let _ : Fintype I := Fintype.ofFinite I
  let a' : I→V := fun i=>a i.val
  let b' : I→V := fun i=>b i.val
  have hab' : ∀ i:I,a' i≠b' i := fun i=>hneq i.val
  have heq0 : edgeGraph a' b' hab' univ=edgeGraph a b hneq R := by
    ext x y
    constructor
    · rintro ⟨i,-,h⟩; exact ⟨i.val,i.property,h⟩
    · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,mem_univ _,h⟩
  obtain ⟨v,hv⟩ := exists_connected_good a' b' hab' (fun i=>K i.val) (heq0 ▸ hconn)
  refine ⟨v,?_⟩
  have heq : edgeGraph a' b' hab' (goodEdges a' b' (fun i=>K i.val) v : Set I)=
      edgeGraph a b hneq (R∩(goodEdges a b K v : Set E)) := by
    ext x y
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨i.val,⟨i.property,by simpa [a',b'] using hi⟩,h⟩
    · rintro ⟨i,⟨hi,hg⟩,h⟩
      exact ⟨⟨i,hi⟩,by simpa [a',b'] using hg,h⟩
  rwa [heq] at hv
theorem label_equal_of_other_edges {W Z : Type*} [Finite W] (G:SimpleGraph W)
    (hG:G.IsCycles) {a b:W} (hab:G.Adj a b) (f:W→Z)
    (hother:∀x y,G.Adj x y → s(x,y)≠s(a,b) → f x=f y) : f a=f b := by
  obtain ⟨p⟩ := hG.reachable_deleteEdges hab
  have hw {x y:W} (p:(G.deleteEdges {s(a,b)}).Walk x y) : f x=f y := by
    induction p with
    | nil => rfl
    | @cons x y z h p ih =>
      have hx : G.Adj x y ∧ s(x,y)∉({s(a,b)}:Set (Sym2 W)) := SimpleGraph.deleteEdges_adj.mp h
      exact (hother x y hx.1 (by simpa using hx.2)).trans ih
  exact hw p
end CannonGraphGauge
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.GraphReachableCover ===
section
section
section
section
noncomputable section
namespace CannonClosedCover
open Set
variable {X ι : Type*} [TopologicalSpace X] [Finite ι]
theorem graph_reachable_cover (G : SimpleGraph ι) (C : ι → Set X)
    (hclosed : ∀ i,IsClosed (C i))
    (hconn : IsPreconnected (⋃ i,C i)) (hne : ∀ i,(C i).Nonempty)
    (hadj : ∀ i j,(C i∩C j).Nonempty → G.Reachable i j) : G.Preconnected := by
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
  obtain ⟨z,-,hzU,hzV⟩ := isPreconnected_closed_iff.mp hconn U V hU hV hsub
    ⟨x,mem_iUnion.mpr ⟨a,hx⟩,mem_iUnion.mpr ⟨⟨a,.rfl⟩,hx⟩⟩
    ⟨y,mem_iUnion.mpr ⟨b,hy⟩,mem_iUnion.mpr ⟨⟨b,hb⟩,hy⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hzU
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzV
  exact j.property (i.property.trans (hadj _ _ ⟨z,hi,hj⟩))
omit [Finite ι] in
theorem union_preconnected (G : SimpleGraph ι) (hG : G.Preconnected)
    (C : ι → Set X) (hc : ∀ i,IsPreconnected (C i)) (hne : ∀ i,(C i).Nonempty)
    (hadj : ∀ i j,G.Adj i j → (C i∩C j).Nonempty) : IsPreconnected (⋃ i,C i) := by
  classical
  choose z hz using hne
  apply isPreconnected_of_forall_constant
  intro f hf x hx y hy
  have hconst (i : ι) {x y : X} (hx:x∈C i) (hy:y∈C i) : f x=f y :=
    (hc i).constant (hf.mono (subset_iUnion C i)) hx hy
  have hstep (i j:ι) (hij:G.Adj i j) : f (z i)=f (z j) := by
    obtain ⟨w,hwi,hwj⟩ := hadj i j hij
    exact (hconst i (hz i) hwi).trans (hconst j hwj (hz j))
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  have hwalk {a b:ι} (p:G.Walk a b) : f (z a)=f (z b) := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (hstep _ _ h).trans ih
  obtain ⟨p⟩ := hG i j
  exact (hconst i hi (hz i)).trans ((hwalk p).trans (hconst j (hz j) hj))
end CannonClosedCover
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.DualGraph ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public def dualGraph (F : ι → Arc ℂ) (E : Set ι) : SimpleGraph (Faces F) where
  Adj a b := a≠b ∧ ∃ i∈E,i∈regionEdges F ConnectedComponents.mk a ∧
    i∈regionEdges F ConnectedComponents.mk b
  symm := ⟨by rintro a b ⟨hab,i,hi,ha,hb⟩; exact ⟨hab.symm,i,hi,hb,ha⟩⟩
  loopless := ⟨fun a h=>h.1 rfl⟩
theorem dualGraph_preconnected (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2) :
    (dualGraph F univ).Preconnected := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hcov : (⋃ d:Faces F,closure (face F d))=univ :=
    eq_univ_of_forall fun x=>mem_iUnion.mpr (facial_closures_cover F hF Q hQ x)
  apply CannonClosedCover.graph_reachable_cover (dualGraph F univ) (fun d=>closure (face F d))
    (fun _=>isClosed_closure) (by rw [hcov]; exact isPreconnected_univ)
    (fun d=>(face_nonempty F d).mono subset_closure)
  rintro a b ⟨z,hza,hzb⟩
  by_cases heq : a=b
  · subst b; exact .rfl
  by_cases hzV : Vertex F z
  · obtain ⟨p⟩ := vertexFaceGraph_preconnected F hF Q hQ hzV
      (⟨a,hza⟩ : IncidentFaces F z) ⟨b,hzb⟩
    have hmap {u v : IncidentFaces F z} (p : (vertexFaceGraph F z).Walk u v) :
        (dualGraph F univ).Reachable u.val v.val := by
      induction p with
      | nil => exact .rfl
      | @cons u v w h p ih =>
        obtain ⟨huv,i,hi,hu,hv⟩ := h
        have hh : (dualGraph F univ).Adj u.val v.val :=
          ⟨fun h=>huv (Subtype.ext h),i,mem_univ _,hu,hv⟩
        exact hh.reachable.trans ih
    exact hmap p
  have hzK : z∈⋃i,range (F i) := by
    by_contra hn
    have get (d:Faces F) (hd:z∈closure (face F d)) : z∈face F d := by
      change z∈closure (region ((⋃i,range (F i))ᶜ) ConnectedComponents.mk d) at hd
      rw [tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d] at hd
      rcases hd with h|h
      · exact h
      · obtain ⟨i,-,hi⟩ := mem_iUnion₂.mp h
        exact (hn (mem_iUnion.mpr ⟨i,hi⟩)).elim
    exact heq ((get a hza).2.symm.trans (get b hzb).2)
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hzK
  have ht₀ : 0<t := by
    apply lt_of_le_of_ne (nonneg t)
    intro he
    exact hzV ⟨i,Or.inl (congrArg (F i) (show (0:I)=t from Subtype.ext he))⟩
  have ht₁ : t<1 := by
    apply lt_of_le_of_ne (le_one t)
    intro he
    exact hzV ⟨i,Or.inr (congrArg (F i) (show (1:I)=t from Subtype.ext he.symm))⟩
  exact (show (dualGraph F univ).Adj a b from
    ⟨heq,i,mem_univ _,⟨t,ht₀,ht₁,hza⟩,⟨t,ht₀,ht₁,hzb⟩⟩).reachable
omit [DecidableEq ι] [Nonempty ι] in
theorem complement_preconnected_of_dual [DecidableEq ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (E : Set ι) (hdual : (dualGraph F E).Preconnected) :
    IsPreconnected ((⋃ i∈Eᶜ,range (F i))ᶜ : Set ℂ) := by
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  let X : Set ℂ := (⋃ i∈Eᶜ,range (F i))ᶜ
  let C (d:Faces F) := closure (face F d)∩X
  have hface (d:Faces F) : face F d⊆C d := by
    intro z hz
    refine ⟨subset_closure hz,?_⟩
    intro hh
    obtain ⟨i,-,hi⟩ := mem_iUnion₂.mp hh
    exact hz.1 (mem_iUnion.mpr ⟨i,hi⟩)
  have hcover : (⋃d,C d)=X := by
    apply Subset.antisymm (iUnion_subset fun _=>inter_subset_right)
    intro z hz
    obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ z
    exact mem_iUnion.mpr ⟨d,hd,hz⟩
  change IsPreconnected X
  rw [←hcover]
  apply CannonClosedCover.union_preconnected (dualGraph F E) hdual C
    (fun d=>(component_region_connected _ d).isPreconnected.subset_closure (hface d) inter_subset_left)
    (fun d=>(face_nonempty F d).mono (hface d))
  rintro a b ⟨hab,i,hi,ha,hb⟩
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht₀ : 0<t := by change (0:ℝ)<1/2; norm_num
  have ht₁ : t<1 := by change (1/2:ℝ)<1; norm_num
  have hzX : F i t∈X := by
    intro hh
    obtain ⟨j,hj,s,hs⟩ := mem_iUnion₂.mp hh
    have hij : i≠j := fun h=>hj (h ▸ hi)
    rcases ((hF hij).1 t s hs.symm).1 with h|h
    · exact (ne_of_gt ht₀) h
    · exact (ne_of_lt ht₁) h
  exact ⟨F i t,⟨region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe ha (mem_range_self t),hzX⟩,
    region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hb (mem_range_self t),hzX⟩
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPolygonal CannonSegmentCones
variable {ι : Type*} [Finite ι]
theorem nonseparating_isAcyclic (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (E : Set ι) (hC : IsPreconnected ((⋃ i∈E,range (F i))ᶜ : Set ℂ)) :
    (edgeGraph F E).IsAcyclic := by
  intro x p hp
  obtain ⟨a,b,h₀,h₁,hint,he⟩ := simple_cycle_arcs F hF p hp
  have hs : range a∪range b⊆⋃ i∈E,range (F i) := by
    rw [he]; exact walkCarrier_edgeUnion F hF p
  have hK : (⋃ i∈E,range (F i))⊆⋃ q∈Q,segment ℝ q.1 q.2 :=
    iUnion₂_subset fun i _=>hQ i
  have hd : Dense ((⋃ i∈E,range (F i))ᶜ : Set ℂ) :=
    (complex_finite_segments_compl_dense Q).mono (compl_subset_compl.mpr hK)
  have hc : IsPreconnected ((range a∪range b)ᶜ : Set ℂ) :=
    hC.subset_closure (compl_subset_compl.mpr hs) (fun z _=>hd z)
  obtain ⟨l,hl⟩ := tame_pair_jordan a b h₀ h₁ hint Q
    (subset_union_left.trans (hs.trans hK)) (subset_union_right.trans (hs.trans hK))
  let _ : PreconnectedSpace ((range a∪range b)ᶜ : Set ℂ) :=
    isPreconnected_iff_preconnectedSpace.mp hc
  have hh : l true=l false := Subsingleton.elim _ _
  exact Bool.noConfusion (l.injective hh)
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.DualGraphGaugeGraph ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence
variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group D]
lemma dualGraph_eq_gaugeGraph (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i)) (E : Set ι) :
    dualGraph F E=CannonGraphGauge.edgeGraph a b hab E := by
  ext x y
  constructor
  · rintro ⟨hxy,i,hi,hx,hy⟩
    refine ⟨i,hi,?_⟩
    rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hx with hx|hx <;>
      rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hy with hy|hy
    · exact (hxy (hx.trans hy.symm)).elim
    · exact Or.inl ⟨hx.symm,hy.symm⟩
    · exact Or.inr ⟨hy.symm,hx.symm⟩
    · exact (hxy (hx.trans hy.symm)).elim
  · rintro ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨hab i,i,hi,ha i,hb i⟩
    · exact ⟨(hab i).symm,i,hi,hb i,ha i⟩
lemma no_single_bad_transition (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i))
    (K : ι→D) (v t : Faces F→D) {q : ℂ} (hq : Vertex F q)
    (hlocal : ∀ j,q∈range (F j) → K j*t (a j)=t (b j))
    (i : ι) (hi : q∈range (F i))
    (hother : ∀ j,q∈range (F j) → j≠i → K j*v (a j)=v (b j)) :
    K i*v (a i)=v (b i) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  let f (d : Faces F) := (t d)⁻¹*v d
  let w : IncidentEdges F q ⊕ IncidentFaces F q → D :=
    Sum.elim (fun j=>f (a j.val)) (fun d=>f d.val)
  let i' : IncidentEdges F q := ⟨i,hi⟩
  let b' : IncidentFaces F q := ⟨b i,region_edge_in_closure F hF Q hQ
    ConnectedComponents.continuous_coe (hb i) hi⟩
  have good (j : ι) (hj : q∈range (F j)) (hji : j≠i) : f (a j)=f (b j) := by
    simp only [f,←hlocal j hj,←hother j hj hji,mul_inv_rev]
    group
  have step (j : IncidentEdges F q) (d : IncidentFaces F q)
      (hd : j.val∈regionEdges F ConnectedComponents.mk d.val)
      (hne : s(Sum.inl j,Sum.inr d)≠s(Sum.inl i',Sum.inr b')) :
      w (.inl j)=w (.inr d) := by
    change f (a j.val)=f d.val
    rcases edge_face_unique_two F hF Q hQ j.val (hab j.val) (ha j.val) (hb j.val) hd with h|h
    · rw [h]
    · rw [h]
      apply good _ j.property
      intro he
      apply hne
      have hj : j=i' := Subtype.ext he
      have hd : d=b' := Subtype.ext (h.trans (congrArg b he))
      rw [hj,hd]
  have he := CannonGraphGauge.label_equal_of_other_edges (vertexLink F q)
    (vertexLink_isCycles F hF Q hQ hK hq)
    (show (vertexLink F q).Adj (.inl i') (.inr b') from hb i) w (by
      intro x y h hne
      cases x with
      | inl j =>
        cases y with
        | inl k => exact h.elim
        | inr d => exact step j d h hne
      | inr d =>
        cases y with
        | inr c => exact h.elim
        | inl j =>
          apply (step j d h ?_).symm
          intro he
          exact hne (Sym2.eq_swap.trans he))
  change (t (a i))⁻¹*v (a i)=(t (b i))⁻¹*v (b i) at he
  have he' := congrArg (fun z=>t (b i)*z) he
  rw [←hlocal i hi] at he'
  group at he'
  exact he'
theorem planar_local_gauge_integrates (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i))
    (K : ι→D)
    (hflat : ∀ q,Vertex F q → ∃ t : Faces F→D,
      ∀ j,q∈range (F j) → K j*t (a j)=t (b j)) :
    ∃ v : Faces F→D,∀ i,K i*v (a i)=v (b i) := by
  classical
  have hconn : (CannonGraphGauge.edgeGraph a b hab univ).Preconnected := by
    rw [←dualGraph_eq_gaugeGraph F hF Q hQ a b hab ha hb]
    exact dualGraph_preconnected F hF Q hQ
  obtain ⟨v,hv⟩ := CannonGraphGauge.exists_connected_good a b hab K hconn
  let E : Set ι := (CannonGraphGauge.goodEdges a b K v : Set ι)
  have hd : (dualGraph F E).Preconnected := by
    rw [dualGraph_eq_gaugeGraph F hF Q hQ a b hab ha hb]
    exact hv
  have hac := nonseparating_isAcyclic F hF Q hQ Eᶜ
    (complement_preconnected_of_dual F hF Q hQ E hd)
  have hempty : edgeGraph F Eᶜ=⊥ := by
    apply CannonForest.empty_of_no_leaves _ hac
    rintro x y ⟨i,hi,hiy⟩
    by_contra hn
    push Not at hn
    obtain ⟨t,ht⟩ := hflat x.val x.property
    have he : K i*v (a i)=v (b i) := no_single_bad_transition F hF Q hQ hK a b hab ha hb
      K v t x.property ht i hiy.mem_left (by
        intro j hj hji
        by_contra hbad
        obtain ⟨z,hjz⟩ := vertex_spans F hF x.property hj
        let z' : GraphVertices F := ⟨z,hjz.vertex_right⟩
        have hAdj : (edgeGraph F Eᶜ).Adj x z' := ⟨j,by simpa [E] using hbad,hjz⟩
        have hzy := congrArg Subtype.val (hn z' hAdj)
        exact hji (spans_edge_unique F hF (hzy ▸ hjz) hiy))
    exact hi (by simpa [E] using he)
  refine ⟨v,fun i=>?_⟩
  by_contra hn
  let x : GraphVertices F := ⟨F i 0,⟨i,Or.inl rfl⟩⟩
  let y : GraphVertices F := ⟨F i 1,⟨i,Or.inr rfl⟩⟩
  have h : (edgeGraph F Eᶜ).Adj x y := ⟨i,by simpa [E] using hn,Or.inl ⟨rfl,rfl⟩⟩
  rw [hempty] at h
  exact h
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.NoSingleFaceDiscordance ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence
variable {ι D Z : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group D]
lemma no_single_face_discordance (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i))
    (f : Faces F→Z) {q : ℂ} (hq : Vertex F q)
    (i : ι) (hi : q∈range (F i))
    (hother : ∀ j,q∈range (F j) → j≠i → f (a j)=f (b j)) : f (a i)=f (b i) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  let w : IncidentEdges F q ⊕ IncidentFaces F q → Z :=
    Sum.elim (fun j=>f (a j.val)) (fun d=>f d.val)
  let i' : IncidentEdges F q := ⟨i,hi⟩
  let b' : IncidentFaces F q := ⟨b i,region_edge_in_closure F hF Q hQ
    ConnectedComponents.continuous_coe (hb i) hi⟩
  have step (j : IncidentEdges F q) (d : IncidentFaces F q)
      (hd : j.val∈regionEdges F ConnectedComponents.mk d.val)
      (hne : s(Sum.inl j,Sum.inr d)≠s(Sum.inl i',Sum.inr b')) :
      w (.inl j)=w (.inr d) := by
    change f (a j.val)=f d.val
    rcases edge_face_unique_two F hF Q hQ j.val (hab j.val) (ha j.val) (hb j.val) hd with h|h
    · rw [h]
    · rw [h]
      apply hother _ j.property
      intro he
      apply hne
      have hj : j=i' := Subtype.ext he
      have hd : d=b' := Subtype.ext (h.trans (congrArg b he))
      rw [hj,hd]
  exact CannonGraphGauge.label_equal_of_other_edges (vertexLink F q)
    (vertexLink_isCycles F hF Q hQ hK hq)
    (show (vertexLink F q).Adj (.inl i') (.inr b') from hb i) w (by
      intro x y h hne
      cases x with
      | inl j =>
        cases y with
        | inl k => exact h.elim
        | inr d => exact step j d h hne
      | inr d =>
        cases y with
        | inr c => exact h.elim
        | inl j =>
          apply (step j d h ?_).symm
          intro he
          exact hne (Sym2.eq_swap.trans he))
theorem dual_preconnected_delete_forest (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i))
    (T : Set ι) (hT : (edgeGraph F T).IsAcyclic) :
    (dualGraph F Tᶜ).Preconnected := by
  classical
  let H := dualGraph F Tᶜ
  let f := H.connectedComponentMk
  let B : Set ι := {i | f (a i)≠f (b i)}
  have hBT : B⊆T := by
    intro i hi
    by_contra hn
    exact hi (SimpleGraph.ConnectedComponent.sound
      (show H.Adj (a i) (b i) from ⟨hab i,i,hn,ha i,hb i⟩).reachable)
  have hBG : edgeGraph F B≤edgeGraph F T := by
    rintro x y ⟨i,hi,h⟩; exact ⟨i,hBT hi,h⟩
  have hempty : edgeGraph F B=⊥ := by
    apply CannonForest.empty_of_no_leaves _ (hT.anti hBG)
    rintro x y ⟨i,hi,hiy⟩
    by_contra hn
    push Not at hn
    apply hi
    exact no_single_face_discordance F hF Q hQ hK a b hab ha hb f x.property i
      hiy.mem_left (by
        intro j hj hji
        by_contra hbad
        obtain ⟨z,hjz⟩ := vertex_spans F hF x.property hj
        let z' : GraphVertices F := ⟨z,hjz.vertex_right⟩
        have hAdj : (edgeGraph F B).Adj x z' := ⟨j,hbad,hjz⟩
        have hzy := congrArg Subtype.val (hn z' hAdj)
        exact hji (spans_edge_unique F hF (hzy ▸ hjz) hiy))
  have he (i:ι) : f (a i)=f (b i) := by
    by_contra hn
    let x : GraphVertices F := ⟨F i 0,⟨i,Or.inl rfl⟩⟩
    let y : GraphVertices F := ⟨F i 1,⟨i,Or.inr rfl⟩⟩
    have h : (edgeGraph F B).Adj x y := ⟨i,hn,Or.inl ⟨rfl,rfl⟩⟩
    rw [hempty] at h
    exact h
  intro x y
  have hc : (CannonGraphGauge.edgeGraph a b hab univ).Preconnected := by
    rw [←dualGraph_eq_gaugeGraph F hF Q hQ a b hab ha hb]
    exact dualGraph_preconnected F hF Q hQ
  obtain ⟨p⟩ := hc x y
  apply SimpleGraph.ConnectedComponent.exact
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    obtain ⟨i,-,h|h⟩ := h
    · exact (h.1 ▸ h.2 ▸ he i).trans ih
    · exact (h.2 ▸ h.1 ▸ (he i).symm).trans ih
theorem planar_disk_gauge_integrates (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i))
    (T : Set ι) (hT : (edgeGraph F T).IsAcyclic)
    (S : Set (GraphVertices F)) (hS : ((edgeGraph F T).induce S).Preconnected)
    (hTS : ∀ x y,(edgeGraph F T).Adj x y → x∈S ∧ y∈S)
    (K : ι→D)
    (hflat : ∀ q:GraphVertices F,q∉S → ∃ t : Faces F→D,
      ∀ j,q.val∈range (F j) → K j*t (a j)=t (b j)) :
    ∃ v : Faces F→D,∀ i,
      ((⟨F i 0,⟨i,Or.inl rfl⟩⟩:GraphVertices F)∉S ∨
       (⟨F i 1,⟨i,Or.inr rfl⟩⟩:GraphVertices F)∉S) → K i*v (a i)=v (b i) := by
  classical
  have hconn : (CannonGraphGauge.edgeGraph a b hab Tᶜ).Preconnected := by
    rw [←dualGraph_eq_gaugeGraph F hF Q hQ a b hab ha hb]
    exact dual_preconnected_delete_forest F hF Q hQ hK a b hab ha hb T hT
  obtain ⟨v,hv⟩ := CannonGraphGauge.exists_connected_good_restrict a b hab K Tᶜ hconn
  let E : Set ι := Tᶜ∩(CannonGraphGauge.goodEdges a b K v : Set ι)
  have hd : (dualGraph F E).Preconnected := by
    rw [dualGraph_eq_gaugeGraph F hF Q hQ a b hab ha hb]
    exact hv
  have hac := nonseparating_isAcyclic F hF Q hQ Eᶜ
    (complement_preconnected_of_dual F hF Q hQ E hd)
  have hTB : edgeGraph F T≤edgeGraph F Eᶜ := by
    rintro x y ⟨i,hi,h⟩
    exact ⟨i,fun he=>he.1 hi,h⟩
  have hconnS : ((edgeGraph F Eᶜ).induce S).Preconnected := by
    apply hS.mono
    exact fun _ _ h=>hTB h
  have hconfine := CannonForest.edges_confined_to_core (edgeGraph F Eᶜ) hac S hconnS (by
    rintro x hx y ⟨i,hi,hiy⟩
    by_contra hn
    push Not at hn
    obtain ⟨t,ht⟩ := hflat x hx
    have he : K i*v (a i)=v (b i) := no_single_bad_transition F hF Q hQ hK a b hab ha hb
      K v t x.property ht i hiy.mem_left (by
        intro j hj hji
        by_contra hbad
        obtain ⟨z,hjz⟩ := vertex_spans F hF x.property hj
        let z' : GraphVertices F := ⟨z,hjz.vertex_right⟩
        have hjB : j∈Eᶜ := fun h=>hbad ((CannonGraphGauge.mem_goodEdges ..).mp h.2)
        have hAdj : (edgeGraph F Eᶜ).Adj x z' := ⟨j,hjB,hjz⟩
        have hzy := congrArg Subtype.val (hn z' hAdj)
        exact hji (spans_edge_unique F hF (hzy ▸ hjz) hiy))
    have hinT : i∉T := by
      intro hiT
      have hAdj : (edgeGraph F T).Adj x y := ⟨i,hiT,hiy⟩
      exact hx (hTS x y hAdj).1
    exact hi ⟨hinT,(CannonGraphGauge.mem_goodEdges ..).mpr he⟩)
  refine ⟨v,fun i hi=>?_⟩
  by_contra hn
  let x : GraphVertices F := ⟨F i 0,⟨i,Or.inl rfl⟩⟩
  let y : GraphVertices F := ⟨F i 1,⟨i,Or.inr rfl⟩⟩
  have hB : i∈Eᶜ := fun h=>hn ((CannonGraphGauge.mem_goodEdges ..).mp h.2)
  have h := hconfine x y ⟨i,hB,Or.inl ⟨rfl,rfl⟩⟩
  exact hi.elim (fun hn=>hn h.1) (fun hn=>hn h.2)
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence
variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group D]
lemma Spans.endpoints_eq {a:Arc ℂ} {x y u v:ℂ} (h:Spans a x y) (h':Spans a u v) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rcases h' with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨hu.symm.trans hx,hv.symm.trans hy⟩
  · exact Or.inr ⟨hu.symm.trans hy,hv.symm.trans hx⟩
  · exact Or.inr ⟨hu.symm.trans hy,hv.symm.trans hx⟩
  · exact Or.inl ⟨hu.symm.trans hx,hv.symm.trans hy⟩
omit [DecidableEq ι] [Nonempty ι] in
theorem triangular_face_scaffold [DecidableEq ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (out:Faces F) (hthree:(faceVertices F out).card=3) :
    let S : Set (GraphVertices F) := {x | x.val∈faceVertices F out}
    ∃ T:Set ι,(edgeGraph F T).IsAcyclic ∧ ((edgeGraph F T).induce S).Preconnected ∧
      (∀ x y,(edgeGraph F T).Adj x y → x∈S ∧ y∈S) ∧
      ∀ i,F i 0∈faceVertices F out → F i 1∈faceVertices F out →
        i∈regionEdges F ConnectedComponents.mk out := by
  classical
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  let S : Set (GraphVertices F) := {x | x.val∈faceVertices F out}
  dsimp only
  have hE : (regionEdges F ConnectedComponents.mk out).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have hn := noncut_facial_vertices_edges F hF Q hQ hK out
    rw [hthree] at hn
    change Nat.card (regionEdges F ConnectedComponents.mk out)≠0
    omega
  obtain ⟨i,hi⟩ := hE
  let x : GraphVertices F := ⟨F i 0,⟨i,Or.inl rfl⟩⟩
  let y : GraphVertices F := ⟨F i 1,⟨i,Or.inr rfl⟩⟩
  have hixy : Spans (F i) x.val y.val := Or.inl ⟨rfl,rfl⟩
  obtain ⟨j,hji,hj,hxj⟩ := noncut_face_second_edge F hF Q hQ hK out x.property hi hixy.mem_left
  obtain ⟨z₀,hjxz⟩ := vertex_spans F hF x.property hxj
  let z : GraphVertices F := ⟨z₀,hjxz.vertex_right⟩
  have hxy : x≠y := fun h=>hixy.ne (congrArg Subtype.val h)
  have hxz : x≠z := fun h=>hjxz.ne (congrArg Subtype.val h)
  have hyz : y≠z := by
    intro h
    exact hji (spans_edge_unique F hF (show Spans (F j) x.val y.val from
      (congrArg Subtype.val h).symm ▸ hjxz) hixy)
  have memS {a:ι} (ha:a∈regionEdges F ConnectedComponents.mk out) {v:GraphVertices F}
      (hv:v.val∈range (F a)) : v∈S :=
    (mem_faceVertices F out v.val).mpr ⟨v.property,region_edge_in_closure F hF Q hQ
      ConnectedComponents.continuous_coe ha hv⟩
  have hxS : x∈S := memS hi hixy.mem_left
  have hyS : y∈S := memS hi hixy.mem_right
  have hzS : z∈S := memS hj hjxz.mem_right
  have hfin : faceVertices F out={x.val,y.val,z.val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    · rw [hthree]
      have hxy' : x.val≠y.val := fun h=>hxy (Subtype.ext h)
      have hxz' : x.val≠z.val := fun h=>hxz (Subtype.ext h)
      have hyz' : y.val≠z.val := fun h=>hyz (Subtype.ext h)
      simp [hxy',hxz',hyz']
  have hS : S={x,y,z} := by
    ext v
    simp only [S,mem_ofPred_eq,hfin,Finset.mem_insert,Finset.mem_singleton,
      mem_insert_iff,mem_singleton_iff,Subtype.val_inj]
  let T : Set ι := {i,j}
  have hTend {u v:GraphVertices F} (h:(edgeGraph F T).Adj u v) :
      (u=x ∧ (v=y ∨ v=z)) ∨ (v=x ∧ (u=y ∨ u=z)) := by
    obtain ⟨k,hk,hksp⟩ := h
    rcases hk with rfl|rfl
    · rcases hixy.endpoints_eq hksp with h|h
      · exact Or.inl ⟨Subtype.ext h.1,Or.inl (Subtype.ext h.2)⟩
      · exact Or.inr ⟨Subtype.ext h.2,Or.inl (Subtype.ext h.1)⟩
    · rcases hjxz.endpoints_eq hksp with h|h
      · exact Or.inl ⟨Subtype.ext h.1,Or.inr (Subtype.ext h.2)⟩
      · exact Or.inr ⟨Subtype.ext h.2,Or.inr (Subtype.ext h.1)⟩
  have hTstar : edgeGraph F T≤SimpleGraph.starGraph x := by
    intro u v h
    apply SimpleGraph.starGraph_adj.mpr
    exact ⟨h.ne,(hTend h).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)⟩
  refine ⟨T,(SimpleGraph.isAcyclic_starGraph x).anti hTstar,?_,?_,?_⟩
  · have reach (v:S) : ((edgeGraph F T).induce S).Reachable ⟨x,hxS⟩ v := by
      have hv : v.val∈({x,y,z}:Set (GraphVertices F)) := by simpa only [hS] using v.property
      rcases hv with hv|hv|hv
      · have he : v=⟨x,hxS⟩ := Subtype.ext hv
        rw [he]
      · have he : v=⟨y,hyS⟩ := Subtype.ext hv
        rw [he]
        exact (show ((edgeGraph F T).induce S).Adj ⟨x,hxS⟩ ⟨y,hyS⟩ from
          ⟨i,Or.inl rfl,hixy⟩).reachable
      · have he : v=⟨z,hzS⟩ := Subtype.ext hv
        rw [he]
        exact (show ((edgeGraph F T).induce S).Adj ⟨x,hxS⟩ ⟨z,hzS⟩ from
          ⟨j,Or.inr rfl,hjxz⟩).reachable
    exact fun u v=>(reach u).symm.trans (reach v)
  · intro u v h
    rcases hTend h with ⟨rfl,hv⟩|⟨rfl,hu⟩
    · exact ⟨hxS,hv.elim (fun h=>h ▸ hyS) (fun h=>h ▸ hzS)⟩
    · exact ⟨hu.elim (fun h=>h ▸ hyS) (fun h=>h ▸ hzS),hxS⟩
  · intro k hk₀ hk₁
    let u : GraphVertices F := ⟨F k 0,⟨k,Or.inl rfl⟩⟩
    let v : GraphVertices F := ⟨F k 1,⟨k,Or.inr rfl⟩⟩
    have huv : u≠v := fun he=>(F k).endpoints_ne (congrArg Subtype.val he)
    have huS : u∈S := hk₀
    have hvS : v∈S := hk₁
    let G := edgeGraph F (regionEdges F ConnectedComponents.mk out)
    have every_neighbor {p:GraphVertices F} (hp:p∈S) :
        ∃ w,G.Adj p w := by
      rw [hS] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨y,i,hi,hixy⟩
      · exact ⟨x,i,hi,hixy.symm⟩
      · exact ⟨x,j,hj,hjxz.symm⟩
    obtain ⟨w,hw⟩ := every_neighbor huS
    obtain ⟨a,b,hab,heq⟩ := Set.ncard_eq_two.mp
      (facial_graph_isCycles F hF Q hQ hK out (show (G.neighborSet u).Nonempty from ⟨w,hw⟩))
    have ha : G.Adj u a := by
      change a∈G.neighborSet u
      rw [heq]
      exact Or.inl rfl
    have hb : G.Adj u b := by
      change b∈G.neighborSet u
      rw [heq]
      exact Or.inr rfl
    have haS : a∈S := by obtain ⟨e,he,hsp⟩ := ha; exact memS he hsp.mem_right
    have hbS : b∈S := by obtain ⟨e,he,hsp⟩ := hb; exact memS he hsp.mem_right
    have hvab : v=a ∨ v=b := by
      by_contra hn
      push Not at hn
      have hsCard : S.ncard=3 := by rw [hS]; simp [hxy,hxz,hyz]
      have hsu : ({u,v,a,b}:Set (GraphVertices F))⊆S := by
        intro p hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption
      have hc := Set.ncard_le_ncard hsu (Set.toFinite S)
      have hua : u≠a := ha.ne
      have hub : u≠b := hb.ne
      have hc4 : ({u,v,a,b}:Set (GraphVertices F)).ncard=4 := by
        simp [huv,hua,hub,hn.1,hn.2,hab]
      rw [hc4,hsCard] at hc
      omega
    have hvG : G.Adj u v := hvab.elim (fun h=>h ▸ ha) (fun h=>h ▸ hb)
    obtain ⟨e,he,hsp⟩ := hvG
    have hek := spans_edge_unique F hF hsp (show Spans (F k) u.val v.val from Or.inl ⟨rfl,rfl⟩)
    exact hek ▸ he
theorem triangular_disk_gauge_integrates (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (out:Faces F) (hthree:(faceVertices F out).card=3)
    (a b : ι → Faces F) (hab : ∀ i,a i≠b i)
    (ha : ∀ i,i∈regionEdges F ConnectedComponents.mk (a i))
    (hb : ∀ i,i∈regionEdges F ConnectedComponents.mk (b i))
    (K : ι→D)
    (hflat : ∀ q,Vertex F q → q∉faceVertices F out → ∃ t : Faces F→D,
      ∀ j,q∈range (F j) → K j*t (a j)=t (b j)) :
    ∃ v : Faces F→D,∀ i,a i≠out → b i≠out → K i*v (a i)=v (b i) := by
  classical
  obtain ⟨T,hTa,hTc,hTS,hchord⟩ := triangular_face_scaffold F hF Q hQ hK out hthree
  obtain ⟨v,hv⟩ := planar_disk_gauge_integrates F hF Q hQ hK a b hab ha hb T hTa
    {x | x.val∈faceVertices F out} hTc hTS K (fun q hq=>hflat q q.property hq)
  refine ⟨v,fun i hai hbi=>hv i ?_⟩
  by_contra hn
  push Not at hn
  have hi := hchord i hn.1 hn.2
  rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hi with h|h
  · exact hai h.symm
  · exact hbi h.symm
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.DevelopedFaces ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [DecidableEq ι] [Nonempty ι] in
theorem intrinsic_metric_angles (F : ι → Arc ℂ) [Fintype (Faces F)]
    (out : Faces F) (hdata : HasIntrinsicCircleData F out) :
    ∃ r : ℂ → ℝ,∃ α : Faces F → ℂ → ℝ,
      (∀ q,0<r q) ∧
      (∀ d,d≠out → ∀ q∈faceVertices F d,α d q∈Ioo (0:ℝ) Real.pi) ∧
      (∀ q,Vertex F q → (∑ d,α d q)=if q∈faceVertices F out then Real.pi/3 else 2*Real.pi) ∧
      (∀ d q,q∉faceVertices F d → α d q=0) ∧ (∀ q,α out q=0) ∧
      (∀ d,d≠out → ∀ u∈faceVertices F d,∀ v∈faceVertices F d,∀ w∈faceVertices F d,
        u≠v → u≠w → v≠w →
        2*(r u+r v)*(r u+r w)*Real.cos (α d u)=(r u+r v)^2+(r u+r w)^2-(r v+r w)^2) := by
  classical
  obtain ⟨vertex,hinj,hR,θ,r,q,hθ,hθf,hθv,hr,hq,htan⟩ := hdata
  let V := vertices F Finset.univ
  let A := {d : Faces F // d≠out}
  let vtx : A × Fin 3 → ℂ := fun i=>(vertex i).val
  have hvinj (f:A) : Function.Injective (fun k=>vtx (f,k)) := Subtype.val_injective.comp (hinj f)
  have hm (f:A) (v:ℂ) : (∃ k,vtx (f,k)=v) ↔ v∈faceVertices F f.val := by
    change v∈range (fun k=>(vertex (f,k)).val) ↔ _
    rw [hR f]
    rfl
  let rad : ℂ → ℝ := fun v=>if h:v∈V then r ⟨v,h⟩ else 1
  have hrad (v:V) : rad v.val=r v := by simp [rad,v.property]
  let α : Faces F → ℂ → ℝ := fun d v=>if h:d≠out then cornerAngle vtx θ ⟨d,h⟩ v else 0
  have hα (f:A) (v:ℂ) : α f.val v=cornerAngle vtx θ f v := by simp [α,f.property]
  have hαat (f:A) (k:Fin 3) : α f.val (vtx (f,k))=θ (f,k) := by
    rw [hα,cornerAngle_at vtx θ hvinj]
  refine ⟨rad,α,?_,?_,?_,?_,?_,?_⟩
  · intro v
    dsimp [rad]
    split_ifs
    · exact hr _
    · norm_num
  · intro d hd v hv
    obtain ⟨k,hk⟩ := (hm ⟨d,hd⟩ v).mpr hv
    rw [←hk,hαat ⟨d,hd⟩ k]
    exact hθ _
  · intro v hv
    have hvV : v∈V := by
      obtain ⟨i,hi⟩ := hv
      exact (mem_vertices F Finset.univ v).mpr ⟨i,Finset.mem_univ _,hi⟩
    have he : (∑ d,α d v)=∑ f:A,cornerAngle vtx θ f v := by
      have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>d≠out) (fun d=>α d v)
      have hz : (∑ d : {d : Faces F // ¬d≠out},α d.val v)=0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have he : d.val=out := not_ne_iff.mp d.property
        simp [he,α]
      rw [hz,add_zero] at hh
      rw [←hh]
      exact Finset.sum_congr rfl (fun f hf=>hα f v)
    rw [he,sum_cornerAngle]
    have hh := hθv ⟨v,hvV⟩
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i hi
    have he : (vertex i).val=v ↔ vertex i=⟨v,hvV⟩ := ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
    simp only [vtx,he]
  · intro d v hv
    by_cases hd : d≠out
    · rw [hα ⟨d,hd⟩]
      exact cornerAngle_zero vtx θ ⟨d,hd⟩ v (fun h=>hv ((hm ⟨d,hd⟩ v).mp h))
    · simp [α,hd]
  · intro v; simp [α]
  · intro d hd u hu v hv w hw huv huw hvw
    let f:A := ⟨d,hd⟩
    obtain ⟨i,hi⟩ := (hm f u).mpr hu
    obtain ⟨j,hj⟩ := (hm f v).mpr hv
    obtain ⟨k,hk⟩ := (hm f w).mpr hw
    have hij:i≠j := fun h=>huv (hi.symm.trans (h ▸ hj))
    have hik:i≠k := fun h=>huw (hi.symm.trans (h ▸ hk))
    have hjk:j≠k := fun h=>hvw (hj.symm.trans (h ▸ hk))
    rw [←hi,←hj,←hk,hαat f i]
    simp only [vtx,hrad]
    exact intrinsic_cosine_law_fin3 (fun k=>θ (f,k)) (fun k=>r (vertex (f,k))) (q f)
      (fun k=>hθ (f,k)) (hθf f) (fun k=>hr _) (hq f) (fun k=>htan (f,k)) hij hik hjk
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public structure DevelopedFaces (F : ι → Arc ℂ) [Fintype (Faces F)] (out : Faces F) where
  radius : ℂ → ℝ
  radius_pos : ∀ q,0<radius q
  chart : Faces F → ℂ → ℂ
  lengths : ∀ d,∀ u∈faceVertices F d,∀ v∈faceVertices F d,u≠v →
    dist (chart d u) (chart d v)=radius u+radius v
  angle : Faces F → ℂ → ℝ
  angle_pos : ∀ d,d≠out → ∀ q∈faceVertices F d,angle d q∈Ioo (0:ℝ) Real.pi
  angle_sum : ∀ q,Vertex F q → (∑ d,angle d q)=if q∈faceVertices F out then Real.pi/3 else 2*Real.pi
  angle_zero : ∀ d q,q∉faceVertices F d → angle d q=0
  angle_out : ∀ q,angle out q=0
  cosine : ∀ d,d≠out → ∀ u∈faceVertices F d,∀ v∈faceVertices F d,∀ w∈faceVertices F d,
    u≠v → u≠w → v≠w →
    2*(radius u+radius v)*(radius u+radius w)*Real.cos (angle d u)=
      (radius u+radius v)^2+(radius u+radius w)^2-(radius v+radius w)^2
  edge_agree : ∀ i d e,d≠out → e≠out →
    i∈regionEdges F ConnectedComponents.mk d → i∈regionEdges F ConnectedComponents.mk e →
    chart d (F i 0)=chart e (F i 0) ∧ chart d (F i 1)=chart e (F i 1)
  opposite : ∀ i d e,d≠e → d≠out → e≠out →
    i∈regionEdges F ConnectedComponents.mk d → i∈regionEdges F ConnectedComponents.mk e →
    ∀ u∈faceVertices F d,u≠F i 0 → u≠F i 1 →
    ∀ v∈faceVertices F e,v≠F i 0 → v≠F i 1 →
    orientedArea (chart e (F i 0)) (chart e (F i 1)) (chart d u)*
      orientedArea (chart e (F i 0)) (chart e (F i 1)) (chart e v)<0
theorem intrinsic_developed_faces (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    [Fintype (Faces F)] (out : Faces F) (hthree : ∀ d,(faceVertices F d).card=3)
    (hdata : HasIntrinsicCircleData F out) : Nonempty (DevelopedFaces F out) := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨r,α,hr,hα,hαsum,hαzero,hαout,hcos⟩ := intrinsic_metric_angles F out hdata
  have exchart (d : Faces F) := triangle_chart (faceVertices F d) (hthree d) r hr
  choose c hc using exchart
  have exedge (i : ι) := noncut_edge_two_faces F hF Q hQ hK i
  choose a b hab ha hb using exedge
  have ends (i : ι) (d : Faces F) (hi : i∈regionEdges F ConnectedComponents.mk d) :
      F i 0∈faceVertices F d ∧ F i 1∈faceVertices F d := by
    exact ⟨(mem_faceVertices F _ _).mpr ⟨⟨i,Or.inl rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨0,rfl⟩⟩,
      (mem_faceVertices F _ _).mpr ⟨⟨i,Or.inr rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨1,rfl⟩⟩⟩
  have exfold (i : ι) := (exists_fold (hthree (a i)) (hthree (b i)) hr (hc (a i)) (hc (b i))
    (ends i _ (ha i)).1 (ends i _ (ha i)).2 (ends i _ (hb i)).1 (ends i _ (hb i)).2 (F i).endpoints_ne).exists
  choose K hfold using exfold
  have hflat (q : ℂ) (hq : Vertex F q) (hqo : q∉faceVertices F out) :
      ∃ t : Faces F → (ℂ ≃ᵢ ℂ),∀ j,q∈range (F j) → K j*t (a j)=t (b j) := by
    have hinner (d : IncidentFaces F q) : d.val≠out := by
      intro hd
      exact hqo ((mem_faceVertices F _ _).mpr ⟨hq,hd ▸ d.property⟩)
    have hmem (d : IncidentFaces F q) : q∈faceVertices F d.val := (mem_faceVertices F _ _).mpr ⟨hq,d.property⟩
    have hsum : (∑ d : IncidentFaces F q,α d.val q)=2*Real.pi := by
      have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>q∈closure (face F d)) (fun d=>α d q)
      have hz : (∑ d : {d : Faces F // ¬q∈closure (face F d)},α d.val q)=0 := by
        apply Finset.sum_eq_zero
        intro d hd
        exact hαzero _ _ (fun h=>d.property ((mem_faceVertices F _ _).mp h).2)
      rw [hz,add_zero,hαsum q hq,if_neg hqo] at hh
      exact hh
    exact metric_star_flat F hF Q hQ hK a b hab ha hb r hr c hc K hfold hq
      (fun d=>α d.val q) (fun d=>hα d.val (hinner d) q (hmem d)) hsum
      (fun d u hu v hv hqu hqv huv=>hcos d.val (hinner d) q (hmem d) u hu v hv hqu hqv huv)
  obtain ⟨t,ht⟩ := triangular_disk_gauge_integrates F hF Q hQ hK out (hthree out) a b hab ha hb K hflat
  let z : Faces F → ℂ → ℂ := fun d u=>(t d).symm (c d u)
  have htrans (i : ι) (hai : a i≠out) (hbi : b i≠out) (u : ℂ) :
      (t (b i)).symm (K i (c (a i) u))=z (a i) u := by
    have h := congrArg (fun e : ℂ ≃ᵢ ℂ=>e ((t (a i)).symm (c (a i) u))) (ht i hai hbi)
    have h' : K i (c (a i) u)=t (b i) (z (a i) u) := by simpa [z] using h
    exact (t (b i)).symm_apply_eq.mpr h'
  have hagree (i : ι) (hai : a i≠out) (hbi : b i≠out) :
      z (a i) (F i 0)=z (b i) (F i 0) ∧ z (a i) (F i 1)=z (b i) (F i 1) := by
    constructor
    · rw [←htrans i hai hbi,(hfold i).1]
    · rw [←htrans i hai hbi,(hfold i).2.1]
  have hopp (i : ι) (hai : a i≠out) (hbi : b i≠out) :
      Folds (1 : ℂ ≃ᵢ ℂ) (z (a i)) (z (b i)) (faceVertices F (a i)) (faceVertices F (b i)) (F i 0) (F i 1) := by
    refine ⟨(hagree i hai hbi).1,(hagree i hai hbi).2,?_⟩
    intro u hu hu0 hu1 v hv hv0 hv1
    have hh := isometry_orientedArea_product (t (b i)).symm
      (c (b i) (F i 0)) (c (b i) (F i 1)) (K i (c (a i) u)) (c (b i) v)
    rw [htrans i hai hbi] at hh
    change orientedArea (z (b i) (F i 0)) (z (b i) (F i 1)) (z (a i) u)*
      orientedArea (z (b i) (F i 0)) (z (b i) (F i 1)) (z (b i) v)<0
    rw [hh]
    exact (hfold i).2.2 u hu hu0 hu1 v hv hv0 hv1
  refine ⟨{
    radius := r
    radius_pos := hr
    chart := z
    lengths := ?_
    angle := α
    angle_pos := hα
    angle_sum := hαsum
    angle_zero := hαzero
    angle_out := hαout
    cosine := hcos
    edge_agree := ?_
    opposite := ?_ }⟩
  · intro d u hu v hv huv
    simpa only [z,IsometryEquiv.dist_eq] using hc d u hu v hv huv
  · intro i d e hd he hdi hei
    rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hdi with rfl|rfl <;>
      rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hei with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact hagree i hd he
    · exact ⟨(hagree i he hd).1.symm,(hagree i he hd).2.symm⟩
    · exact ⟨rfl,rfl⟩
  · intro i d e hde hd he hdi hei
    rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hdi with rfl|rfl <;>
      rcases edge_face_unique_two F hF Q hQ i (hab i) (ha i) (hb i) hei with rfl|rfl
    · exact (hde rfl).elim
    · exact (hopp i hd he).2.2
    · exact (hopp i he hd).symm.2.2
    · exact (hde rfl).elim
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Crossing ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem DevelopedFaces.vertex_agree (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    [Fintype (Faces F)] {out : Faces F} (B : DevelopedFaces F out)
    {q : ℂ} (hq : Vertex F q) {d e : Faces F} (hd : d≠out) (he : e≠out)
    (hqd : q∈faceVertices F d) (hqe : q∈faceVertices F e) : B.chart d q=B.chart e q := by
  classical
  obtain ⟨n,hn,edge,a,_hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let nx := CannonCycleOrder.next hn
  let z : Fin n → ℂ := fun i=>B.chart (a i).val q
  have hstep (i : Fin n) (hi : (a i).val≠out) (hj : (a (nx i)).val≠out) : z i=z (nx i) := by
    have h := B.edge_agree (edge (nx i)).val _ _ hi hj (hen i) (hei (nx i))
    obtain ⟨w,hw⟩ := vertex_spans F hF hq (edge (nx i)).property
    rcases hw with ⟨h0,_h1⟩|⟨h1,_h0⟩
    · simpa only [z,h0] using h.1
    · simpa only [z,h1] using h.2
  let i : Fin n := a.symm ⟨d,((mem_faceVertices F _ _).mp hqd).2⟩
  let j : Fin n := a.symm ⟨e,((mem_faceVertices F _ _).mp hqe).2⟩
  have hi : (a i).val=d := by simp [i]
  have hj : (a j).val=e := by simp [j]
  have hzi : z i=B.chart d q := by dsimp only [z]; rw [hi]
  have hzj : z j=B.chart e q := by dsimp only [z]; rw [hj]
  rw [←hzi,←hzj]
  by_cases ho : ∃ o:Fin n,(a o).val=out
  · obtain ⟨o,ho⟩ := ho
    apply CannonCycleOrder.eq_of_steps_except hn z o
    · intro k hko hnko
      apply hstep k
      · intro hk
        exact hko (a.injective (Subtype.ext (hk.trans ho.symm)))
      · intro hk
        exact hnko (a.injective (Subtype.ext (hk.trans ho.symm)))
    · intro hh; exact hd (hi.symm.trans (hh ▸ ho))
    · intro hh; exact he (hj.symm.trans (hh ▸ ho))
  · exact CannonCycleOrder.eq_of_steps hn z (fun k=>hstep k (fun h=>ho ⟨k,h⟩) (fun h=>ho ⟨nx k,h⟩)) i j
theorem DevelopedFaces.global_centers (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    [Fintype (Faces F)] {out : Faces F} (B : DevelopedFaces F out) :
    ∃ z : ℂ → ℂ,∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have incident (v : GraphVertices F) : ∃ d:Faces F,d≠out ∧ v.val∈faceVertices F d := by
    obtain ⟨i,hi⟩ := v.property
    have hv : v.val∈range (F i) := hi.elim (fun h=>h ▸ ⟨0,rfl⟩) (fun h=>h ▸ ⟨1,rfl⟩)
    obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i
    have mem (d : Faces F) (hd : i∈regionEdges F ConnectedComponents.mk d) : v.val∈faceVertices F d :=
      (mem_faceVertices F _ _).mpr ⟨v.property,region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hd hv⟩
    by_cases hao : a=out
    · exact ⟨b,fun h=>hab (hao.trans h.symm),mem b hb⟩
    · exact ⟨a,hao,mem a ha⟩
  choose d hd hmem using incident
  let z : ℂ → ℂ := fun q=>if h:Vertex F q then B.chart (d ⟨q,h⟩) q else 0
  refine ⟨z,fun e he q hq=>?_⟩
  have hqv := ((mem_faceVertices F _ _).mp hq).1
  dsimp only [z]
  rw [dif_pos hqv]
  exact B.vertex_agree F hF Q hQ hK hqv (hd _) he (hmem _) hq
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [DecidableEq ι] [Nonempty ι] in
theorem triangular_face_cycle (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (d : Faces F) (hthree : (faceVertices F d).card=3) :
    ∃ x y z : ℂ, ∃ i j k : ι,
      x≠y ∧ x≠z ∧ y≠z ∧ faceVertices F d={x,y,z} ∧
      i∈regionEdges F ConnectedComponents.mk d ∧
      j∈regionEdges F ConnectedComponents.mk d ∧
      k∈regionEdges F ConnectedComponents.mk d ∧
      Spans (F i) x y ∧ Spans (F j) y z ∧ Spans (F k) z x := by
  classical
  let _ : LocallyConnectedSpace ((⋃i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃i,range (F i))ᶜ : Set ℂ)) := inferInstance
  let S : Set (GraphVertices F) := {x | x.val∈faceVertices F d}
  have hE : (regionEdges F ConnectedComponents.mk d).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have hn := noncut_facial_vertices_edges F hF Q hQ hK d
    rw [hthree] at hn
    change Nat.card (regionEdges F ConnectedComponents.mk d)≠0
    omega
  obtain ⟨i,hi⟩ := hE
  let x : GraphVertices F := ⟨F i 0,⟨i,Or.inl rfl⟩⟩
  let y : GraphVertices F := ⟨F i 1,⟨i,Or.inr rfl⟩⟩
  have hixy : Spans (F i) x.val y.val := Or.inl ⟨rfl,rfl⟩
  obtain ⟨j,hji,hj,hxj⟩ := noncut_face_second_edge F hF Q hQ hK d x.property hi hixy.mem_left
  obtain ⟨z₀,hjxz⟩ := vertex_spans F hF x.property hxj
  let z : GraphVertices F := ⟨z₀,hjxz.vertex_right⟩
  have hxy : x≠y := fun h=>hixy.ne (congrArg Subtype.val h)
  have hxz : x≠z := fun h=>hjxz.ne (congrArg Subtype.val h)
  have hyz : y≠z := by
    intro h
    exact hji (spans_edge_unique F hF (show Spans (F j) x.val y.val from
      (congrArg Subtype.val h).symm ▸ hjxz) hixy)
  have memS {a:ι} (ha:a∈regionEdges F ConnectedComponents.mk d) {v:GraphVertices F}
      (hv:v.val∈range (F a)) : v∈S :=
    (mem_faceVertices F d v.val).mpr ⟨v.property,region_edge_in_closure F hF Q hQ
      ConnectedComponents.continuous_coe ha hv⟩
  have hxS : x∈S := memS hi hixy.mem_left
  have hyS : y∈S := memS hi hixy.mem_right
  have hzS : z∈S := memS hj hjxz.mem_right
  have hfin : faceVertices F d={x.val,y.val,z.val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    · rw [hthree]
      have hxy' : x.val≠y.val := fun h=>hxy (Subtype.ext h)
      have hxz' : x.val≠z.val := fun h=>hxz (Subtype.ext h)
      have hyz' : y.val≠z.val := fun h=>hyz (Subtype.ext h)
      simp [hxy',hxz',hyz']
  obtain ⟨k,hki,hk,hyk⟩ := noncut_face_second_edge F hF Q hQ hK d y.property hi hixy.mem_right
  obtain ⟨w,hkyw⟩ := vertex_spans F hF y.property hyk
  have hw : w∈faceVertices F d := memS hk (v:=⟨w,hkyw.vertex_right⟩) hkyw.mem_right
  have hwy : w≠y.val := hkyw.ne.symm
  have hwx : w≠x.val := by
    intro he
    subst w
    exact hki (spans_edge_unique F hF hkyw hixy.symm)
  have hwz : w=z.val := by
    rw [hfin] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    exact hw.elim (fun h=>(hwx h).elim) (fun h=>h.elim (fun h=>(hwy h).elim) id)
  refine ⟨x.val,y.val,z.val,i,k,j,hixy.ne,hjxz.ne,?_,hfin,hi,hk,hj,hixy,?_,hjxz.symm⟩
  · exact fun he=>hyz (Subtype.ext he)
  · exact hwz ▸ hkyw
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem DevelopedFaces.global_metric_centers (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    [Fintype (Faces F)] {out : Faces F} (B : DevelopedFaces F out) :
    ∃ z : ℂ → ℂ,
      (∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) ∧
      (∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1)) ∧
      (∀ d,d≠out → ∀ u∈faceVertices F d,∀ v∈faceVertices F d,∀ w∈faceVertices F d,
        u≠v → u≠w → v≠w → orientedArea (z u) (z v) (z w)≠0) ∧
      (∀ i d e,d≠e → d≠out → e≠out →
        i∈regionEdges F ConnectedComponents.mk d → i∈regionEdges F ConnectedComponents.mk e →
        ∀ u∈faceVertices F d,u≠F i 0 → u≠F i 1 →
        ∀ v∈faceVertices F e,v≠F i 0 → v≠F i 1 →
        orientedArea (z (F i 0)) (z (F i 1)) (z u)*
          orientedArea (z (F i 0)) (z (F i 1)) (z v)<0) := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨z,hz⟩ := B.global_centers F hF Q hQ hK
  have ends (i : ι) (d : Faces F) (hi : i∈regionEdges F ConnectedComponents.mk d) :
      F i 0∈faceVertices F d ∧ F i 1∈faceVertices F d := by
    exact ⟨(mem_faceVertices F _ _).mpr ⟨⟨i,Or.inl rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨0,rfl⟩⟩,
      (mem_faceVertices F _ _).mpr ⟨⟨i,Or.inr rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨1,rfl⟩⟩⟩
  have len (d : Faces F) (hd : d≠out) {u v : ℂ}
      (hu : u∈faceVertices F d) (hv : v∈faceVertices F d) (huv : u≠v) :
      dist (z u) (z v)=B.radius u+B.radius v := by
    rw [hz d hd u hu,hz d hd v hv]
    exact B.lengths d u hu v hv huv
  refine ⟨z,hz,?_,?_,?_⟩
  · intro i
    obtain ⟨d,e,hde,hd,he⟩ := noncut_edge_two_faces F hF Q hQ hK i
    by_cases hdo : d=out
    · exact len e (fun h=>hde (hdo.trans h.symm)) (ends i e he).1 (ends i e he).2 (F i).endpoints_ne
    · exact len d hdo (ends i d hd).1 (ends i d hd).2 (F i).endpoints_ne
  · intro d hd u hu v hv w hw huv huw hvw
    apply orientedArea_ne_zero_of_strict
    all_goals rw [len d hd hu hv huv,len d hd hu hw huw,len d hd hv hw hvw]
    all_goals linarith [B.radius_pos u,B.radius_pos v,B.radius_pos w]
  · intro i d e hde hd he hid hie u hu hu0 hu1 v hv hv0 hv1
    have H := B.opposite i d e hde hd he hid hie u hu hu0 hu1 v hv hv0 hv1
    rw [←hz e he _ (ends i e hie).1,←hz e he _ (ends i e hie).2,
      ←hz d hd u hu,←hz e he v hv] at H
    exact H
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonTriangleWinding
open Set
open scoped Classical
public def crossing (y z A : ℝ) : ℤ :=
  if y<0 ∧ 0<z ∧ 0<A then 1 else if z<0 ∧ 0<y ∧ A<0 then -1 else 0
lemma crossing_neg (y z A : ℝ) : crossing z y (-A)= -crossing y z A := by
  unfold crossing
  simp only [neg_pos,neg_lt_zero]
  have hdis : ¬((y<0 ∧ 0<z ∧ 0<A) ∧ (z<0 ∧ 0<y ∧ A<0)) := by
    rintro ⟨h,k⟩
    exact lt_asymm h.1 k.2.1
  by_cases h : y<0 ∧ 0<z ∧ 0<A
  · have k : ¬(z<0 ∧ 0<y ∧ A<0) := fun k=>hdis ⟨h,k⟩
    simp only [if_pos h,if_neg k]
  · by_cases k : z<0 ∧ 0<y ∧ A<0 <;> simp only [h,k,and_self,ite_false,ite_true,neg_zero,neg_neg]
lemma positive_triangle_degree {y z w A B C : ℝ}
    (hy : y≠0) (hz : z≠0) (hw : w≠0) (hA : A≠0) (hB : B≠0) (hC : C≠0)
    (hp : 0<A+B+C) (hr : y*B+z*C+w*A=0) :
    crossing y z A+crossing z w B+crossing w y C=
      if 0<A ∧ 0<B ∧ 0<C then 1 else 0 := by
  rcases lt_or_gt_of_ne hy with hy|hy <;>
    rcases lt_or_gt_of_ne hz with hz|hz <;>
    rcases lt_or_gt_of_ne hw with hw|hw <;>
    rcases lt_or_gt_of_ne hA with hA|hA <;>
    rcases lt_or_gt_of_ne hB with hB|hB <;>
    rcases lt_or_gt_of_ne hC with hC|hC <;>
    (have hy' := lt_asymm hy
     have hz' := lt_asymm hz
     have hw' := lt_asymm hw
     have hA' := lt_asymm hA
     have hB' := lt_asymm hB
     have hC' := lt_asymm hC
     simp only [crossing,hy,hz,hw,hA,hB,hC,hy',hz',hw',hA',hB',hC',
       and_self,and_true,and_false,ite_true,ite_false]
     norm_num)
  all_goals
    first
    | have h1 := mul_pos hy hB
    | have h1 := mul_pos_of_neg_of_neg hy hB
    | have h1 := mul_neg_of_neg_of_pos hy hB
    | have h1 := mul_neg_of_pos_of_neg hy hB
    first
    | have h2 := mul_pos hz hC
    | have h2 := mul_pos_of_neg_of_neg hz hC
    | have h2 := mul_neg_of_neg_of_pos hz hC
    | have h2 := mul_neg_of_pos_of_neg hz hC
    first
    | have h3 := mul_pos hw hA
    | have h3 := mul_pos_of_neg_of_neg hw hA
    | have h3 := mul_neg_of_neg_of_pos hw hA
    | have h3 := mul_neg_of_pos_of_neg hw hA
    linarith
public def area (a b c : ℂ) : ℝ :=
  (b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re)
lemma area_swap (a b p : ℂ) : area b a p= -area a b p := by
  unfold area
  ring
lemma area_cyclic (a b c : ℂ) : area b c a=area a b c := by
  unfold area
  ring
lemma area_sum (a b c p : ℂ) : area a b p+area b c p+area c a p=area a b c := by
  unfold area
  ring
lemma area_relation (a b c p : ℂ) :
    (a.im-p.im)*area b c p+(b.im-p.im)*area c a p+(c.im-p.im)*area a b p=0 := by
  unfold area
  ring
public def edgeIndex (p a b : ℂ) : ℤ := crossing (a.im-p.im) (b.im-p.im) (area a b p)
lemma edgeIndex_swap (p a b : ℂ) : edgeIndex p b a= -edgeIndex p a b := by
  unfold edgeIndex
  rw [area_swap,crossing_neg]
public def Inside (a b c p : ℂ) : Prop := 0<area a b p ∧ 0<area b c p ∧ 0<area c a p
public def Generic (a b c p : ℂ) : Prop :=
  a.im≠p.im ∧ b.im≠p.im ∧ c.im≠p.im ∧ area a b p≠0 ∧ area b c p≠0 ∧ area c a p≠0
lemma triangle_index {a b c p : ℂ} (harea : 0<area a b c) (hgen : Generic a b c p) :
    edgeIndex p a b+edgeIndex p b c+edgeIndex p c a=if Inside a b c p then 1 else 0 := by
  have ht := positive_triangle_degree (sub_ne_zero.mpr hgen.1) (sub_ne_zero.mpr hgen.2.1)
    (sub_ne_zero.mpr hgen.2.2.1) hgen.2.2.2.1 hgen.2.2.2.2.1 hgen.2.2.2.2.2
    (by rw [area_sum]; exact harea) (area_relation a b c p)
  by_cases h : Inside a b c p
  · rw [if_pos h]
    change 0<area a b p ∧ 0<area b c p ∧ 0<area c a p at h
    rw [if_pos h] at ht
    exact ht
  · rw [if_neg h]
    change ¬(0<area a b p ∧ 0<area b c p ∧ 0<area c a p) at h
    rw [if_neg h] at ht
    exact ht
lemma inside_open (a b c : ℂ) : IsOpen {p | Inside a b c p} := by
  have H (a b : ℂ) : Continuous (area a b) := by unfold area; fun_prop
  exact (isOpen_lt continuous_const (H a b)).inter
    ((isOpen_lt continuous_const (H b c)).inter (isOpen_lt continuous_const (H c a)))
theorem generic_unique {D : Type*} [Fintype D] (a b c : D → ℂ) (u v w p : ℂ)
    (hpos : ∀ d,0<area (a d) (b d) (c d)) (ho : 0<area u v w)
    (hgen : ∀ d,Generic (a d) (b d) (c d) p) (hgo : Generic u v w p)
    (hchain : ∀ f : ℂ → ℂ → ℤ,(∀ x y,f y x= -f x y) →
      (∑ d : D,(f (a d) (b d)+f (b d) (c d)+f (c d) (a d)))=f u v+f v w+f w u)
    {d e : D} (hd : Inside (a d) (b d) (c d) p) (he : Inside (a e) (b e) (c e) p) : d=e := by
  classical
  have ht := hchain (edgeIndex p) (edgeIndex_swap p)
  simp only [triangle_index (hpos _) (hgen _),triangle_index ho hgo] at ht
  by_contra hde
  have hb : (2:ℤ)≤∑ i,if Inside (a i) (b i) (c i) p then (1:ℤ) else 0 := by
    calc
      (2:ℤ)=∑ i∈({d,e}:Finset D),if Inside (a i) (b i) (c i) p then (1:ℤ) else 0 := by
        rw [Finset.sum_pair hde]
        simp only [hd,he,ite_true]
        norm_num
      _ ≤ ∑ i,if Inside (a i) (b i) (c i) p then (1:ℤ) else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i hi hi'
        split_ifs <;> norm_num
  rw [ht] at hb
  split_ifs at hb <;> norm_num at hb
end CannonTriangleWinding
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
public structure FacialCycle (F : ι → Arc ℂ) (d : Faces F) where
  a : ℂ
  b : ℂ
  c : ℂ
  e : ι
  f : ι
  g : ι
  ab : a≠b
  ac : a≠c
  bc : b≠c
  vertices : faceVertices F d={a,b,c}
  mem_e : e∈regionEdges F ConnectedComponents.mk d
  mem_f : f∈regionEdges F ConnectedComponents.mk d
  mem_g : g∈regionEdges F ConnectedComponents.mk d
  spans_e : Spans (F e) a b
  spans_f : Spans (F f) b c
  spans_g : Spans (F g) c a
omit [DecidableEq ι] [Nonempty ι] in
lemma facialCycle_exists (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (d : Faces F) (hthree : (faceVertices F d).card=3) : Nonempty (FacialCycle F d) := by
  obtain ⟨a,b,c,e,f,g,hab,hac,hbc,hV,he,hf,hg,hse,hsf,hsg⟩ := triangular_face_cycle F hF Q hQ hK d hthree
  exact ⟨⟨a,b,c,e,f,g,hab,hac,hbc,hV,he,hf,hg,hse,hsf,hsg⟩⟩
variable {F : ι → Arc ℂ} {d : Faces F}
public def FacialCycle.reverse (C : FacialCycle F d) : FacialCycle F d where
  a := C.a
  b := C.c
  c := C.b
  e := C.g
  f := C.f
  g := C.e
  ab := C.ac
  ac := C.ab
  bc := C.bc.symm
  vertices := by
    classical
    rw [C.vertices,Finset.pair_comm C.b C.c]
  mem_e := C.mem_g
  mem_f := C.mem_f
  mem_g := C.mem_e
  spans_e := C.spans_g.symm
  spans_f := C.spans_f.symm
  spans_g := C.spans_e.symm
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.mem_a (C : FacialCycle F d) : C.a∈faceVertices F d := by rw [C.vertices]; simp
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.mem_b (C : FacialCycle F d) : C.b∈faceVertices F d := by rw [C.vertices]; simp
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.mem_c (C : FacialCycle F d) : C.c∈faceVertices F d := by rw [C.vertices]; simp
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.edge_ne (C : FacialCycle F d) : C.e≠C.f ∧ C.e≠C.g ∧ C.f≠C.g := by
  have H := C.spans_e
  constructor
  · intro he
    rw [he] at H
    exact C.ac (H.symm.other_unique C.spans_f)
  constructor
  · intro he
    rw [he] at H
    exact C.bc (H.other_unique C.spans_g.symm)
  · intro he
    have H' := C.spans_f
    rw [he] at H'
    exact C.ab (C.spans_g.other_unique H'.symm)
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.edges (C : FacialCycle F d)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) :
    regionEdges F ConnectedComponents.mk d={C.e,C.f,C.g} := by
  classical
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro i hi
    rcases hi with rfl|rfl|rfl
    · exact C.mem_e
    · exact C.mem_f
    · exact C.mem_g
  · have hcard := noncut_facial_vertices_edges F hF Q hQ hK d
    have hv : (faceVertices F d).card=3 := by rw [C.vertices]; simp [C.ab,C.ac,C.bc]
    rw [hv] at hcard
    change Nat.card (regionEdges F ConnectedComponents.mk d)≤_
    rw [←hcard]
    simp [C.edge_ne.1,C.edge_ne.2.1,C.edge_ne.2.2]
  · exact Set.toFinite _
lemma area_eq_orientedArea (a b c : ℂ) : CannonTriangleWinding.area a b c=orientedArea a b c := by
  simp only [CannonTriangleWinding.area,orientedArea,Complex.mul_im,Complex.conj_re,
    Complex.sub_re,Complex.conj_im,Complex.sub_im]
  ring
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.orient (C : FacialCycle F d) (z : ℂ → ℂ)
    (hne : orientedArea (z C.a) (z C.b) (z C.c)≠0) :
    ∃ C' : FacialCycle F d,0<CannonTriangleWinding.area (z C'.a) (z C'.b) (z C'.c) := by
  rw [←area_eq_orientedArea] at hne
  by_cases hp : 0<CannonTriangleWinding.area (z C.a) (z C.b) (z C.c)
  · exact ⟨C,hp⟩
  · refine ⟨C.reverse,?_⟩
    change 0<CannonTriangleWinding.area (z C.a) (z C.c) (z C.b)
    rw [area_eq_orientedArea,←neg_neg (orientedArea (z C.a) (z C.c) (z C.b)),←orientedArea_swap,
      ←area_eq_orientedArea]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne)
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} {d : Faces F}
public def FacialCycle.flux {R : Type*} [Zero R] (C : FacialCycle F d) (f : ℂ → ℂ → R) (i : ι) : R :=
  if i=C.e then f C.a C.b else if i=C.f then f C.b C.c else if i=C.g then f C.c C.a else 0
omit [Nonempty ι] in
lemma FacialCycle.sum_flux {R : Type*} [AddCommMonoid R] (C : FacialCycle F d) (f : ℂ → ℂ → R) :
    ∑ i,C.flux f i=f C.a C.b+f C.b C.c+f C.c C.a := by
  classical
  have heq (i : ι) : C.flux f i=(if i=C.e then f C.a C.b else 0)+
      (if i=C.f then f C.b C.c else 0)+(if i=C.g then f C.c C.a else 0) := by
    by_cases he : i=C.e
    · subst i; simp [flux,C.edge_ne.1,C.edge_ne.2.1]
    by_cases hf : i=C.f
    · subst i; simp [flux,he,C.edge_ne.2.2]
    by_cases hg : i=C.g
    · subst i; simp [flux,he,hf]
    · simp [flux,he,hf,hg]
  simp only [heq,Finset.sum_add_distrib]
  simp
omit [Nonempty ι] in
lemma FacialCycle.flux_nonmem {R : Type*} [Zero R] (C : FacialCycle F d) (f : ℂ → ℂ → R)
    {i : ι} (hi : i∉regionEdges F ConnectedComponents.mk d) : C.flux f i=0 := by
  have he : i≠C.e := fun h=>hi (h ▸ C.mem_e)
  have hf : i≠C.f := fun h=>hi (h ▸ C.mem_f)
  have hg : i≠C.g := fun h=>hi (h ▸ C.mem_g)
  simp [flux,he,hf,hg]
omit [Nonempty ι] in
lemma FacialCycle.edge_data (C : FacialCycle F d)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (z : ℂ → ℂ)
    (hp : 0<CannonTriangleWinding.area (z C.a) (z C.b) (z C.c))
    {i : ι} (hi : i∈regionEdges F ConnectedComponents.mk d) :
    ∃ a b c : ℂ, Spans (F i) a b ∧ c∈faceVertices F d ∧ c≠a ∧ c≠b ∧
      0<CannonTriangleWinding.area (z a) (z b) (z c) ∧
      ∀ (R : Type*) [Zero R] (f : ℂ → ℂ → R),C.flux f i=f a b := by
  rw [C.edges hF Q hQ hK] at hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨C.a,C.b,C.c,C.spans_e,C.mem_c,C.ac.symm,C.bc.symm,hp,?_⟩
    intro R inst f; simp [flux]
  · refine ⟨C.b,C.c,C.a,C.spans_f,C.mem_a,C.ab,C.ac,?_,?_⟩
    · rwa [CannonTriangleWinding.area_cyclic]
    · intro R inst f; simp [flux,C.edge_ne.1.symm]
  · refine ⟨C.c,C.a,C.b,C.spans_g,C.mem_b,C.bc,C.ab.symm,?_,?_⟩
    · rwa [CannonTriangleWinding.area_cyclic,CannonTriangleWinding.area_cyclic]
    · intro R inst f; simp [flux,C.edge_ne.2.1.symm,C.edge_ne.2.2.symm]
lemma folded_side_reversed {a : Arc ℂ} {u v w x y t : ℂ} (z : ℂ → ℂ)
    (h1 : Spans a u v) (h2 : Spans a x y)
    (hp : 0<CannonTriangleWinding.area (z u) (z v) (z w))
    (hq : 0<CannonTriangleWinding.area (z x) (z y) (z t))
    (hop : orientedArea (z (a 0)) (z (a 1)) (z w)*orientedArea (z (a 0)) (z (a 1)) (z t)<0) :
    x=v ∧ y=u := by
  simp only [←area_eq_orientedArea] at hop
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · have hx : x=u := h2.1.symm.trans h1.1
    have hy : y=v := h2.2.symm.trans h1.2
    rw [h1.1,h1.2] at hop
    rw [hx,hy] at hq
    exact (not_lt_of_gt (mul_pos hp hq) hop).elim
  · exact ⟨h2.1.symm.trans h1.2,h2.2.symm.trans h1.1⟩
  · exact ⟨h2.1.symm.trans h1.2,h2.2.symm.trans h1.1⟩
  · have hx : x=u := h2.1.symm.trans h1.1
    have hy : y=v := h2.2.symm.trans h1.2
    rw [h1.2,h1.1,CannonTriangleWinding.area_swap (z u) (z v) (z w),
      CannonTriangleWinding.area_swap (z u) (z v) (z t),neg_mul_neg] at hop
    rw [hx,hy] at hq
    exact (not_lt_of_gt (mul_pos hp hq) hop).elim
omit [Nonempty ι] in
lemma FacialCycle.flux_cancel {R : Type*} [AddCommGroup R]
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    {e : Faces F} (C : FacialCycle F d) (E : FacialCycle F e)
    (z : ℂ → ℂ) (hC : 0<CannonTriangleWinding.area (z C.a) (z C.b) (z C.c))
    (hE : 0<CannonTriangleWinding.area (z E.a) (z E.b) (z E.c))
    (f : ℂ → ℂ → R) (hf : ∀ x y,f y x= -f x y) {i : ι}
    (hi : i∈regionEdges F ConnectedComponents.mk d) (hj : i∈regionEdges F ConnectedComponents.mk e)
    (hop : ∀ u∈faceVertices F d,u≠F i 0 → u≠F i 1 →
      ∀ v∈faceVertices F e,v≠F i 0 → v≠F i 1 →
      orientedArea (z (F i 0)) (z (F i 1)) (z u)*
        orientedArea (z (F i 0)) (z (F i 1)) (z v)<0) : C.flux f i+E.flux f i=0 := by
  obtain ⟨a,b,c,hsp,hc,hca,hcb,hp,hval⟩ := C.edge_data hF Q hQ hK z hC hi
  obtain ⟨u,v,w,hsp',hw,hwu,hwv,hp',hval'⟩ := E.edge_data hF Q hQ hK z hE hj
  have avoid {q a b:ℂ} (hsp:Spans (F i) a b) (ha:q≠a) (hb:q≠b) : q≠F i 0 ∧ q≠F i 1 := by
    rcases hsp with h|h
    · simpa only [h.1,h.2] using And.intro ha hb
    · simpa only [h.1,h.2] using And.intro hb ha
  have hd := folded_side_reversed z hsp hsp' hp hp'
    (hop c hc (avoid hsp hca hcb).1 (avoid hsp hca hcb).2
      w hw (avoid hsp' hwu hwv).1 (avoid hsp' hwu hwv).2)
  rw [hval R f,hval' R f,hd.1,hd.2,hf a b,add_neg_cancel]
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.Det ===
section
section
section
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem cyclic_folded_frames_positions (n:ℕ) (hn:0<n) (L α d:ℕ→ℝ)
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
    ∃ e:Fin n→(ℂ≃ᵢℂ),
      (∀ i,e i (A i)=0 ∧ e i (B i)=fanRay L α i.val ∧ e i (C i)=fanRay L α (i.val+1)) ∧
      ∀ i,K i*(e i).symm=(e (fanSucc hn i)).symm := by
  obtain ⟨hclose,hR,hD⟩ := closed_euclidean_fan n L α d hL hd hα hs hp hcos
  obtain ⟨e,he⟩ := fan_triangle_frames n L α d hL hd hα hs hp hcos A B C hAB hAC hBC
  have harea (i:Fin n) : orientedArea (A i) (B i) (C i)≠0 := by
    have hh := isometry_orientedArea_product (e i) (A i) (B i) (C i) (C i)
    rw [(he i).1,(he i).2.1,(he i).2.2] at hh
    intro hz
    rw [hz,mul_zero] at hh
    exact mul_ne_zero (hD i.val i.isLt).2.ne' (hD i.val i.isLt).2.ne' hh
  refine ⟨e,he,fun i=>?_⟩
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
theorem cyclic_fan_global_frame (n : ℕ) (hn : 0<n) (L α d : ℕ → ℝ)
    (hL : ∀ k≤n,0<L k) (hd : ∀ k<n,0<d k)
    (hα : ∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hs : ∑ k∈Finset.range n,α k=2*Real.pi) (hp : L n=L 0)
    (hcos : ∀ k<n,2*L k*L (k+1)*Real.cos (α k)=(L k)^2+(L (k+1))^2-(d k)^2)
    (A : ℂ) (B : Fin n → ℂ)
    (hAB : ∀ i,dist A (B i)=L i.val)
    (hBC : ∀ i,dist (B i) (B (fanSucc hn i))=d i.val)
    (hLnext : ∀ i,L (i.val+1)=L (fanSucc hn i).val)
    (hop : ∀ i, orientedArea A (B (fanSucc hn i)) (B i)*
      orientedArea A (B (fanSucc hn i)) (B (fanSucc hn (fanSucc hn i)))<0) :
    ∃ e : ℂ≃ᵢℂ,e A=0 ∧ ∀ i,e (B i)=fanRay L α i.val := by
  obtain ⟨e,he,hstep⟩ := cyclic_folded_frames_positions n hn L α d hL hd hα hs hp hcos
    (fun _=>A) B (fun i=>B (fanSucc hn i)) hAB
    (fun i=>(hAB (fanSucc hn i)).trans (hLnext i).symm) hBC
    (fun _=>1) (fun _=>rfl) (fun _=>rfl) hop
  have heq (i j : Fin n) : e i=e j := by
    have H := CannonCycleOrder.eq_of_steps hn (fun i=>(e i).symm)
      (fun i=>by simpa only [one_mul,fanSucc,CannonCycleOrder.next] using hstep i) i j
    exact congrArg IsometryEquiv.symm H
  let i : Fin n := ⟨0,hn⟩
  refine ⟨e i,(he i).1,?_⟩
  intro j
  rw [heq i j]
  exact (he j).2.1
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
lemma sum_range_partition (a : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht : 0≤t) (hn : t<∑ i∈Finset.range n,a i) :
    ∃ k,k<n ∧ (∑ i∈Finset.range k,a i)≤t ∧ t<∑ i∈Finset.range (k+1),a i := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty] at hn; exact (not_lt_of_ge ht hn).elim
  | succ n ih =>
    by_cases h : t<∑ i∈Finset.range n,a i
    · obtain ⟨k,hk,hlo,hhi⟩ := ih h
      exact ⟨k,by omega,hlo,hhi⟩
    · exact ⟨n,by omega,le_of_not_gt h,hn⟩
lemma polar_nonnegative_arg (p : ℂ) :
    ∃ t : ℝ,0≤t ∧ t<2*Real.pi ∧ p=(‖p‖:ℂ)*(Circle.exp t:ℂ) := by
  have hpi := Real.pi_pos
  by_cases h : Complex.arg p<0
  · refine ⟨Complex.arg p+2*Real.pi,by linarith [Complex.neg_pi_lt_arg p],by linarith,?_⟩
    rw [Circle.exp_add,Circle.exp_two_pi,mul_one]
    simpa only [Circle.coe_exp] using (Complex.norm_mul_exp_arg_mul_I p).symm
  · refine ⟨Complex.arg p,le_of_not_gt h,by linarith [Complex.arg_le_pi p],?_⟩
    simpa only [Circle.coe_exp] using (Complex.norm_mul_exp_arg_mul_I p).symm
theorem closed_fan_cones_cover (n : ℕ) (L α : ℕ → ℝ)
    (hL : ∀ k≤n,0<L k) (hα : ∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hs : ∑ k∈Finset.range n,α k=2*Real.pi) (p : ℂ) :
    ∃ k,k<n ∧ 0≤orientedArea 0 (fanRay L α k) p ∧
      0≤orientedArea 0 p (fanRay L α (k+1)) := by
  obtain ⟨t,ht,hthi,hp⟩ := polar_nonnegative_arg p
  obtain ⟨k,hk,hlo,hhi⟩ := sum_range_partition α n ht (by rwa [hs])
  let s := ∑ j∈Finset.range k,α j
  have hnext : (∑ j∈Finset.range (k+1),α j)=s+α k := Finset.sum_range_succ α k
  rw [hnext] at hhi
  have hleft : t-s∈Icc (0:ℝ) Real.pi := ⟨sub_nonneg.mpr hlo,by dsimp [s] at *; linarith [(hα k hk).2]⟩
  have hright : s+α k-t∈Icc (0:ℝ) Real.pi := ⟨by linarith,by linarith [(hα k hk).2]⟩
  refine ⟨k,hk,?_,?_⟩
  · rw [hp]
    change 0≤orientedArea 0 ((L k:ℂ)*(Circle.exp s:ℂ)) ((‖p‖:ℂ)*(Circle.exp t:ℂ))
    rw [show t=s+(t-s) by ring,rotated_polar_orientedArea]
    exact mul_nonneg (mul_nonneg (hL k (by omega)).le (norm_nonneg p))
      (Real.sin_nonneg_of_nonneg_of_le_pi hleft.1 hleft.2)
  · rw [hp]
    change 0≤orientedArea 0 ((‖p‖:ℂ)*(Circle.exp t:ℂ))
      ((L (k+1):ℂ)*(Circle.exp (∑ j∈Finset.range (k+1),α j):ℂ))
    rw [hnext,show s+α k=t+(s+α k-t) by ring,rotated_polar_orientedArea]
    exact mul_nonneg (mul_nonneg (norm_nonneg p) (hL (k+1) (by omega)).le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hright.1 hright.2)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonTangentWedges
open Set
public def det (a b c : ℂ) : ℝ := (b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re)
lemma barycentric {a b c p : ℂ} (hd : det a b c≠0) :
    p=a+(det c a p/det a b c) • (b-a)+(det a b p/det a b c) • (c-a) := by
  apply Complex.ext
  all_goals simp only [Complex.add_re,Complex.smul_re,Complex.sub_re,Complex.add_im,Complex.smul_im,Complex.sub_im,smul_eq_mul]
  all_goals field_simp
  all_goals dsimp [det]; ring
lemma combination_norm_sq (b c : ℂ) (u v : ℝ) :
    ‖u • b+v • c‖^2=u^2*‖b‖^2+v^2*‖c‖^2+u*v*(‖b‖^2+‖c‖^2-‖b-c‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im,smul_eq_mul]
  ring
theorem wedge_ball_opposite_positive {a b c p : ℂ} {r s t : ℝ}
    (hr : 0<r) (hs : 0<s) (ht : 0<t) (hab : dist a b=r+s)
    (hac : dist a c=r+t) (hbc : dist b c=s+t) (hD : 0<det a b c)
    (hp : dist a p<r) (h1 : 0≤det a b p) (h2 : 0≤det c a p) :
    0<det b c p := by
  let u := det c a p/det a b c
  let v := det a b p/det a b c
  have hu : 0≤u := div_nonneg h2 hD.le
  have hv : 0≤v := div_nonneg h1 hD.le
  have hp' : p-a=u • (b-a)+v • (c-a) := by
    have H := barycentric (p:=p) hD.ne'
    change p=a+u • (b-a)+v • (c-a) at H
    rw [H]; abel
  have hn := combination_norm_sq (b-a) (c-a) u v
  rw [←hp',←dist_eq_norm b a,←dist_eq_norm c a,
    show b-a-(c-a)=b-c by abel,←dist_eq_norm b c,
    dist_comm b a,dist_comm c a,hab,hac,hbc,←dist_eq_norm p a,dist_comm p a] at hn
  have heq : dist a p^2=r^2*(u+v)^2+2*r*(u+v)*(u*s+v*t)+(u*s-v*t)^2 := by
    rw [hn]; ring
  by_contra h
  have hsum : det a b p+det b c p+det c a p=det a b c := by dsimp [det]; ring
  have huv : 1≤u+v := by
    dsimp [u,v]
    rw [←add_div]
    apply (le_div_iff₀ hD).mpr
    linarith [le_of_not_gt h]
  have hsq : (1:ℝ)≤(u+v)^2 := by nlinarith
  have hterm := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
  have hpos : 0≤2*r*(u+v)*(u*s+v*t) := by positivity
  have hrem := sq_nonneg (u*s-v*t)
  have hdist := dist_nonneg (x:=a) (y:=p)
  nlinarith
end CannonTangentWedges
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
lemma orientedArea_eq_det (a b c : ℂ) : orientedArea a b c=CannonTangentWedges.det a b c := by
  simp only [orientedArea,CannonTangentWedges.det,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  ring
lemma orientedArea_cyclic (a b c : ℂ) : orientedArea b c a=orientedArea a b c := by
  simp only [orientedArea_eq_det,CannonTangentWedges.det]; ring
lemma orientedArea_swap_first (a b c : ℂ) : orientedArea b a c= -orientedArea a b c := by
  simp only [orientedArea_eq_det,CannonTangentWedges.det]; ring
lemma winding_area_eq (a b c : ℂ) : CannonTriangleWinding.area a b c=orientedArea a b c := by
  rw [orientedArea_eq_det]; rfl
public def TriInterior (a b c p : ℂ) : Prop :=
  0<orientedArea a b p*orientedArea a b c ∧
  0<orientedArea b c p*orientedArea b c a ∧
  0<orientedArea c a p*orientedArea c a b
lemma TriInterior.isometry (e : ℂ≃ᵢℂ) (a b c p : ℂ) :
    TriInterior (e a) (e b) (e c) (e p) ↔ TriInterior a b c p := by
  simp only [TriInterior,isometry_orientedArea_product]
lemma TriInterior.of_positive {a b c p : ℂ} (hD : 0<orientedArea a b c)
    (h1 : 0<orientedArea a b p) (h2 : 0<orientedArea b c p) (h3 : 0<orientedArea c a p) :
    TriInterior a b c p := by
  exact ⟨mul_pos h1 hD,mul_pos h2 (by rwa [orientedArea_cyclic]),
    mul_pos h3 (by rwa [orientedArea_cyclic,orientedArea_cyclic])⟩
lemma TriInterior.inside {a b c p : ℂ} (hD : 0<CannonTriangleWinding.area a b c)
    (h : TriInterior a b c p) : CannonTriangleWinding.Inside a b c p := by
  simp only [winding_area_eq] at hD
  change 0<CannonTriangleWinding.area a b p ∧ 0<CannonTriangleWinding.area b c p ∧ 0<CannonTriangleWinding.area c a p
  simp only [winding_area_eq]
  exact ⟨pos_of_mul_pos_left h.1 hD.le,
    pos_of_mul_pos_left h.2.1 (by rw [orientedArea_cyclic]; exact hD.le),
    pos_of_mul_pos_left h.2.2 (by rw [orientedArea_cyclic,orientedArea_cyclic]; exact hD.le)⟩
lemma TriInterior.edge_positive {a b c p x y z : ℂ} (h : TriInterior a b c p)
    (hx : x∈({a,b,c}:Finset ℂ)) (hy : y∈({a,b,c}:Finset ℂ)) (hz : z∈({a,b,c}:Finset ℂ))
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : 0<orientedArea x y p*orientedArea x y z := by
  classical
  have hrev (a b c : ℂ) : orientedArea b a p*orientedArea b a c=orientedArea a b p*orientedArea a b c := by
    rw [orientedArea_swap_first a b p,orientedArea_swap_first a b c,neg_mul_neg]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy hz
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  all_goals first
    | exact (hxy rfl).elim
    | exact (hxz rfl).elim
    | exact (hyz rfl).elim
    | exact h.1
    | exact h.2.1
    | exact h.2.2
    | rw [hrev]; exact h.1
    | rw [hrev]; exact h.2.1
    | rw [hrev]; exact h.2.2
lemma TriInterior.of_vertices {a b c p x y z : ℂ} (h : TriInterior a b c p)
    (hx : x∈({a,b,c}:Finset ℂ)) (hy : y∈({a,b,c}:Finset ℂ)) (hz : z∈({a,b,c}:Finset ℂ))
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : TriInterior x y z p :=
  ⟨h.edge_positive hx hy hz hxy hxz hyz,
    h.edge_positive hy hz hx hyz hxy.symm hxz.symm,
    h.edge_positive hz hx hy hxz.symm hyz.symm hxy⟩
lemma isometry_area_ne_zero (e : ℂ≃ᵢℂ) {a b c : ℂ} (h : orientedArea a b c≠0) :
    orientedArea (e a) (e b) (e c)≠0 := by
  intro hh
  have H := isometry_orientedArea_product e a b c c
  rw [hh,zero_mul] at H
  exact mul_ne_zero h h H.symm
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem finite_star_ball_cover {n : ℕ} (hn : 0<n) (r : ℝ) (s α : Fin n → ℝ)
    (hr : 0<r) (hs : ∀ i,0<s i) (hα : ∀ i,α i∈Ioo (0:ℝ) Real.pi)
    (hsum : ∑ i,α i=2*Real.pi)
    (hcos : ∀ i,2*(r+s i)*(r+s (CannonCycleOrder.next hn i))*Real.cos (α i)=
      (r+s i)^2+(r+s (CannonCycleOrder.next hn i))^2-(s i+s (CannonCycleOrder.next hn i))^2)
    (A : ℂ) (B : Fin n → ℂ)
    (hAB : ∀ i,dist A (B i)=r+s i)
    (hBC : ∀ i,dist (B i) (B (CannonCycleOrder.next hn i))=s i+s (CannonCycleOrder.next hn i))
    (hop : ∀ i,orientedArea A (B (CannonCycleOrder.next hn i)) (B i)*
      orientedArea A (B (CannonCycleOrder.next hn i)) (B (CannonCycleOrder.next hn (CannonCycleOrder.next hn i)))<0)
    {p : ℂ} (hp : dist A p<r) (hgen : ∀ i,orientedArea A (B i) p≠0) :
    ∃ i,TriInterior A (B i) (B (CannonCycleOrder.next hn i)) p := by
  let nx:=CannonCycleOrder.next hn
  let atN (k:ℕ):Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  have hat (i:Fin n):atN i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hat' (i:Fin n):atN (i.val+1)=nx i := Fin.ext (CannonCycleOrder.next_mod hn i).symm
  let L : ℕ → ℝ := fun k=>r+s (atN k)
  let al : ℕ → ℝ := fun k=>α (atN k)
  let d : ℕ → ℝ := fun k=>s (atN k)+s (nx (atN k))
  have hL (k : ℕ) (hk : k≤n) : 0<L k := add_pos hr (hs _)
  have hd (k : ℕ) (hk : k<n) : 0<d k := add_pos (hs _) (hs _)
  have hal (k : ℕ) (hk : k<n) : al k∈Ioo (0:ℝ) Real.pi := hα _
  have htotal : ∑ k∈Finset.range n,al k=2*Real.pi := by
    rw [Finset.sum_range]
    simpa only [al,hat] using hsum
  have hperiod : L n=L 0 := by simp [L,atN]
  have hcosN (k : ℕ) (hk : k<n) :
      2*L k*L (k+1)*Real.cos (al k)=(L k)^2+(L (k+1))^2-(d k)^2 := by
    have h0:=hat ⟨k,hk⟩
    have h1:=hat' ⟨k,hk⟩
    simpa only [L,al,d,h0,h1] using hcos ⟨k,hk⟩
  obtain ⟨e,heA,heB⟩ := cyclic_fan_global_frame n hn L al d hL hd hal htotal hperiod hcosN A B
    (fun i=>by simpa only [L,hat] using hAB i)
    (fun i=>by simpa only [d,hat,nx,fanSucc,CannonCycleOrder.next] using hBC i)
    (fun i=>by simp only [L,hat',hat]; rfl) hop
  obtain ⟨hclose,hR,hD⟩:=closed_euclidean_fan n L al d hL hd hal htotal hperiod hcosN
  obtain ⟨k,hk,h1,h2⟩:=closed_fan_cones_cover n L al hL hal htotal (e p)
  let i : Fin n:=⟨k,hk⟩
  have hnext : fanRay L al (k+1)=e (B (nx i)) := by
    rw [heB]
    exact fanRay_succ hn L al hclose i
  have hcur : fanRay L al k=e (B i) := (heB i).symm
  have ha : 0<orientedArea 0 (e (B i)) (e p) := by
    rw [hcur] at h1
    exact lt_of_le_of_ne h1 (by simpa only [heA] using (isometry_area_ne_zero e (hgen i)).symm)
  have hb : 0<orientedArea (e (B (nx i))) 0 (e p) := by
    rw [hnext,orientedArea_swap,neg_nonneg] at h2
    have hh : orientedArea 0 (e (B (nx i))) (e p)≠0 := by
      simpa only [heA] using isometry_area_ne_zero e (hgen (nx i))
    rw [orientedArea_cyclic,orientedArea_cyclic,orientedArea_swap]
    exact neg_pos.mpr (lt_of_le_of_ne h2 hh)
  have hD' : 0<orientedArea 0 (e (B i)) (e (B (nx i))) := by
    rw [←hcur,←hnext]; exact (hD k hk).2
  have hc : 0<orientedArea (e (B i)) (e (B (nx i))) (e p) := by
    rw [orientedArea_eq_det]
    apply CannonTangentWedges.wedge_ball_opposite_positive (a:=0) hr (hs i) (hs (nx i))
    · rw [←heA,e.dist_eq]; exact hAB i
    · rw [←heA,e.dist_eq]; exact hAB (nx i)
    · rw [e.dist_eq]; exact hBC i
    · rwa [←orientedArea_eq_det]
    · rwa [←heA,e.dist_eq]
    · rw [←orientedArea_eq_det]; exact ha.le
    · rw [←orientedArea_eq_det]; exact hb.le
  refine ⟨i,?_⟩
  apply (TriInterior.isometry e A (B i) (B (nx i)) p).mp
  rw [heA]
  exact TriInterior.of_positive hD' ha hc hb
end CannonPackingGeometry
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.OpenEuclideanFan ===
section
section
section
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem open_euclidean_fan (n : ℕ) (L α d : ℕ → ℝ)
    (hL : ∀ k≤n,0<L k) (hd : ∀ k<n,0<d k)
    (hα : ∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hcos : ∀ k<n,2*L k*L (k+1)*Real.cos (α k)=(L k)^2+(L (k+1))^2-(d k)^2) :
    (∀ k≤n,dist (0:ℂ) (fanRay L α k)=L k) ∧
    ∀ k<n,dist (fanRay L α k) (fanRay L α (k+1))=d k ∧
      0<orientedArea 0 (fanRay L α k) (fanRay L α (k+1)) := by
  constructor
  · intro k hk; rw [dist_zero_left]; exact fanRay_norm (hL k hk).le
  · intro k hk
    constructor
    · have he := fanRay_dist_sq L α k
      rw [hcos k hk] at he
      nlinarith [dist_nonneg (x:=fanRay L α k) (y:=fanRay L α (k+1)),hd k hk]
    · rw [fanRay_orientedArea]
      exact mul_pos (mul_pos (hL k (by omega)) (hL (k+1) (by omega)))
        (Real.sin_pos_of_pos_of_lt_pi (hα k hk).1 (hα k hk).2)
theorem open_fan_global_frame (n : ℕ) (hn : 0<n) (L α d : ℕ → ℝ)
    (hL : ∀ k≤n,0<L k) (hd : ∀ k<n,0<d k)
    (hα : ∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hcos : ∀ k<n,2*L k*L (k+1)*Real.cos (α k)=(L k)^2+(L (k+1))^2-(d k)^2)
    (A : ℂ) (B : ℕ → ℂ)
    (hAB : ∀ k≤n,dist A (B k)=L k)
    (hBC : ∀ k<n,dist (B k) (B (k+1))=d k)
    (hop : ∀ k,k+1<n → orientedArea A (B (k+1)) (B k)*
      orientedArea A (B (k+1)) (B (k+2))<0) :
    ∃ e : ℂ≃ᵢℂ,e A=0 ∧ ∀ k≤n,e (B k)=fanRay L α k := by
  obtain ⟨hR,hD⟩:=open_euclidean_fan n L α d hL hd hα hcos
  obtain ⟨e,heA,he0,he1⟩:=congruent_triangle_isometry A (B 0) (B 1) 0 (fanRay L α 0) (fanRay L α 1)
    (by intro H; have HH:=hAB 0 (by omega); rw [H,dist_self] at HH; exact (hL 0 (by omega)).ne' HH.symm)
    ((hAB 0 (by omega)).trans (hR 0 (by omega)).symm)
    ((hAB 1 (by omega)).trans (hR 1 (by omega)).symm)
    ((hBC 0 hn).trans (hD 0 hn).1.symm)
  refine ⟨e,heA,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h0 : k=0
    · subst k; exact he0
    by_cases h1 : k=1
    · subst k; exact he1
    obtain ⟨j,rfl⟩ : ∃ j,k=j+2 := ⟨k-2,by omega⟩
    have Hj:=ih j (by omega) (by omega)
    have Hj1:=ih (j+1) (by omega) (by omega)
    have hneg : orientedArea 0 (fanRay L α (j+1)) (fanRay L α j)<0 := by
      rw [orientedArea_swap]
      exact neg_neg_of_pos (hD j (by omega)).2
    apply point_unique_of_two_distances_and_side 0 (fanRay L α (j+1)) (e (B (j+2))) (fanRay L α (j+2))
      (by intro H; have HH:=hR (j+1) (by omega); rw [←H,dist_self] at HH; exact (hL _ (by omega)).ne' HH.symm)
      (orientedArea 0 (fanRay L α (j+1)) (fanRay L α j))
    · calc
        dist 0 (e (B (j+2))) = dist A (B (j+2)) := by rw [←heA,e.dist_eq]
        _ = L (j+2) := hAB _ hk
        _ = dist 0 (fanRay L α (j+2)) := (hR _ hk).symm
    · calc
        dist (fanRay L α (j+1)) (e (B (j+2))) = dist (B (j+1)) (B (j+2)) := by rw [←Hj1,e.dist_eq]
        _ = d (j+1) := hBC _ (by omega)
        _ = dist (fanRay L α (j+1)) (fanRay L α (j+2)) := (hD (j+1) (by omega)).1.symm
    · have H := isometry_orientedArea_product e A (B (j+1)) (B (j+2)) (B j)
      rw [heA,Hj1,Hj] at H
      rw [H,mul_comm]
      exact hop j (by omega)
    · exact mul_neg_of_pos_of_neg (hD (j+1) (by omega)).2 hneg
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem open_fan_cones_cover (n : ℕ) (L α : ℕ → ℝ)
    (hL : ∀ k≤n,0<L k) (hα : ∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hs : (∑ k∈Finset.range n,α k)∈Ioo (0:ℝ) Real.pi) (p : ℂ)
    (hp0 : 0<orientedArea 0 (fanRay L α 0) p)
    (hpn : 0<orientedArea 0 p (fanRay L α n)) :
    ∃ k,k<n ∧ 0≤orientedArea 0 (fanRay L α k) p ∧
      0≤orientedArea 0 p (fanRay L α (k+1)) := by
  obtain ⟨t,ht,hthi,hp⟩ := polar_nonnegative_arg p
  let s := ∑ k∈Finset.range n,α k
  have hsin : 0<Real.sin t := by
    rw [hp,fanRay_zero,polar_orientedArea] at hp0
    exact pos_of_mul_pos_right hp0 (mul_nonneg (hL 0 (by omega)).le (norm_nonneg p))
  have htpi : t<Real.pi := by
    by_contra h
    have hh : Real.sin (t-Real.pi)≥0 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hh
    linarith
  have hsin' : 0<Real.sin (s-t) := by
    rw [hp] at hpn
    change 0<orientedArea 0 ((‖p‖:ℂ)*(Circle.exp t:ℂ)) ((L n:ℂ)*(Circle.exp s:ℂ)) at hpn
    rw [show s=t+(s-t) by ring,rotated_polar_orientedArea] at hpn
    exact pos_of_mul_pos_right hpn (mul_nonneg (norm_nonneg p) (hL n le_rfl).le)
  have hts : t<s := by
    by_contra h
    have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le (show s-t≤0 by linarith)
      (show -Real.pi ≤ s-t by dsimp [s]; linarith [hs.1])
    exact (not_lt_of_ge hh) hsin'
  obtain ⟨k,hk,hlo,hhi⟩:=sum_range_partition α n ht hts
  let u := ∑ j∈Finset.range k,α j
  have hnext : (∑ j∈Finset.range (k+1),α j)=u+α k := Finset.sum_range_succ α k
  rw [hnext] at hhi
  have hleft : t-u∈Icc (0:ℝ) Real.pi :=
    ⟨sub_nonneg.mpr hlo, by linarith [(hα k hk).2]⟩
  have hright : u+α k-t∈Icc (0:ℝ) Real.pi := ⟨by linarith,by linarith [(hα k hk).2]⟩
  refine ⟨k,hk,?_,?_⟩
  · rw [hp]
    change 0≤orientedArea 0 ((L k:ℂ)*(Circle.exp u:ℂ)) ((‖p‖:ℂ)*(Circle.exp t:ℂ))
    rw [show t=u+(t-u) by ring,rotated_polar_orientedArea]
    exact mul_nonneg (mul_nonneg (hL k (by omega)).le (norm_nonneg p))
      (Real.sin_nonneg_of_nonneg_of_le_pi hleft.1 hleft.2)
  · rw [hp]
    change 0≤orientedArea 0 ((‖p‖:ℂ)*(Circle.exp t:ℂ))
      ((L (k+1):ℂ)*(Circle.exp (∑ j∈Finset.range (k+1),α j):ℂ))
    rw [hnext,show u+α k=t+(u+α k-t) by ring,rotated_polar_orientedArea]
    exact mul_nonneg (mul_nonneg (norm_nonneg p) (hL (k+1) (by omega)).le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hright.1 hright.2)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem open_star_ball_cover (n : ℕ) (hn : 0<n) (r : ℝ) (s α : ℕ → ℝ)
    (hr : 0<r) (hs : ∀ k≤n,0<s k) (hα : ∀ k<n,α k∈Ioo (0:ℝ) Real.pi)
    (hsum : (∑ k∈Finset.range n,α k)∈Ioo (0:ℝ) Real.pi)
    (hcos : ∀ k<n,2*(r+s k)*(r+s (k+1))*Real.cos (α k)=
      (r+s k)^2+(r+s (k+1))^2-(s k+s (k+1))^2)
    (A : ℂ) (B : ℕ → ℂ)
    (hAB : ∀ k≤n,dist A (B k)=r+s k)
    (hBC : ∀ k<n,dist (B k) (B (k+1))=s k+s (k+1))
    (hop : ∀ k,k+1<n → orientedArea A (B (k+1)) (B k)*
      orientedArea A (B (k+1)) (B (k+2))<0)
    {p : ℂ} (hp : dist A p<r) (houter : TriInterior A (B 0) (B n) p)
    (hgen : ∀ k≤n,orientedArea A (B k) p≠0) :
    ∃ k,k<n ∧ TriInterior A (B k) (B (k+1)) p := by
  let L := fun k=>r+s k
  let d := fun k=>s k+s (k+1)
  have hL (k : ℕ) (hk : k≤n) : 0<L k := add_pos hr (hs k hk)
  have hd (k : ℕ) (hk : k<n) : 0<d k := add_pos (hs _ (by omega)) (hs _ (by omega))
  obtain ⟨e,heA,heB⟩:=open_fan_global_frame n hn L α d hL hd hα hcos A B hAB hBC hop
  obtain ⟨hR,hD⟩:=open_euclidean_fan n L α d hL hd hα hcos
  have hpos : 0<orientedArea 0 (fanRay L α 0) (fanRay L α n) := by
    rw [fanRay_zero]
    change 0<orientedArea 0 (L 0:ℂ)
      ((L n:ℂ)*(Circle.exp (∑ k∈Finset.range n,α k):ℂ))
    rw [polar_orientedArea]
    exact mul_pos (mul_pos (hL _ (by omega)) (hL _ le_rfl))
      (Real.sin_pos_of_pos_of_lt_pi hsum.1 hsum.2)
  have H:= (TriInterior.isometry e A (B 0) (B n) p).mpr houter
  rw [heA,heB 0 (by omega),heB n le_rfl] at H
  have hp0 : 0<orientedArea 0 (fanRay L α 0) (e p) := pos_of_mul_pos_left H.1 hpos.le
  have hpn : 0<orientedArea 0 (e p) (fanRay L α n) := by
    have hp1 := pos_of_mul_pos_left H.2.2 (by rw [orientedArea_cyclic,orientedArea_cyclic]; exact hpos.le)
    rw [orientedArea_cyclic,orientedArea_cyclic] at hp1; exact hp1
  obtain ⟨k,hk,h1,h2⟩:=open_fan_cones_cover n L α hL hα hsum (e p) hp0 hpn
  have hcur := heB k (by omega)
  have hnext := heB (k+1) (by omega)
  have ha : 0<orientedArea 0 (e (B k)) (e p) := by
    rw [←hcur] at h1
    exact lt_of_le_of_ne h1 (by simpa only [heA] using (isometry_area_ne_zero e (hgen k (by omega))).symm)
  have hb : 0<orientedArea (e (B (k+1))) 0 (e p) := by
    rw [←hnext,orientedArea_swap,neg_nonneg] at h2
    have hh : orientedArea 0 (e (B (k+1))) (e p)≠0 := by
      simpa only [heA] using isometry_area_ne_zero e (hgen _ (by omega))
    rw [orientedArea_cyclic,orientedArea_cyclic,orientedArea_swap]
    exact neg_pos.mpr (lt_of_le_of_ne h2 hh)
  have hD' : 0<orientedArea 0 (e (B k)) (e (B (k+1))) := by
    rw [hcur,hnext]; exact (hD k hk).2
  have hc : 0<orientedArea (e (B k)) (e (B (k+1))) (e p) := by
    rw [orientedArea_eq_det]
    apply CannonTangentWedges.wedge_ball_opposite_positive (a:=0) hr (hs k (by omega)) (hs (k+1) (by omega))
    · rw [←heA,e.dist_eq]; exact hAB k (by omega)
    · rw [←heA,e.dist_eq]; exact hAB (k+1) (by omega)
    · rw [e.dist_eq]; exact hBC k hk
    · rwa [←orientedArea_eq_det]
    · rwa [←heA,e.dist_eq]
    · rw [←orientedArea_eq_det]; exact ha.le
    · rw [←orientedArea_eq_det]; exact hb.le
  refine ⟨k,hk,?_⟩
  apply (TriInterior.isometry e A (B k) (B (k+1)) p).mp
  rw [heA]
  exact TriInterior.of_positive hD' ha hc hb
end CannonPackingGeometry
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.CutOrder ===
section
section
section
section
noncomputable section
namespace CannonCycleOrder
public def cutOrder {n : ℕ} (hn : 0<n) (o : Fin n) (k : ℕ) : Fin n :=
  ⟨(o.val+1+k)%n,Nat.mod_lt _ hn⟩
lemma cutOrder_next {n : ℕ} (hn : 0<n) (o : Fin n) (k : ℕ) :
    cutOrder hn o (k+1)=next hn (cutOrder hn o k) := by
  apply Fin.ext
  rw [next_mod]
  dsimp [cutOrder]
  rw [←Nat.add_assoc (o.val+1) k 1,Nat.add_mod (o.val+1+k) 1,
    Nat.add_mod ((o.val+1+k)%n) 1,Nat.mod_mod]
lemma cutOrder_last {n : ℕ} (hn : 0<n) (o : Fin n) : cutOrder hn o (n-1)=o := by
  apply Fin.ext
  change (o.val+1+(n-1))%n=o.val
  rw [show o.val+1+(n-1)=n+o.val by omega,Nat.add_mod]
  simp [Nat.mod_eq_of_lt o.isLt]
lemma cutOrder_first {n : ℕ} (hn : 0<n) (o : Fin n) : cutOrder hn o 0=next hn o := by
  apply Fin.ext
  rw [next_mod]
  simp [cutOrder]
lemma cutOrder_ne {n : ℕ} (hn : 0<n) (o : Fin n) {k : ℕ} (hk : k<n-1) :
    cutOrder hn o k≠o := by
  intro hh
  have he := congrArg Fin.val hh
  change (o.val+1+k)%n=o.val at he
  by_cases h : o.val+1+k<n
  · rw [Nat.mod_eq_of_lt h] at he; omega
  · have hm : (o.val+1+k)%n=o.val+1+k-n := Nat.mod_eq_sub_mod (by omega) |>.trans (Nat.mod_eq_of_lt (by omega))
    rw [hm] at he; omega
lemma cutOrder_inj {n : ℕ} (hn : 0<n) (o : Fin n) {k l : ℕ} (hk : k<n) (hl : l<n)
    (he : cutOrder hn o k=cutOrder hn o l) : k=l := by
  have hh := congrArg Fin.val he
  change (o.val+1+k)%n=(o.val+1+l)%n at hh
  have hm (j : ℕ) (hj : j<n) (hh : n≤o.val+1+j) :
      (o.val+1+j)%n=o.val+1+j-n := Nat.mod_eq_sub_mod hh |>.trans (Nat.mod_eq_of_lt (by omega))
  by_cases h1 : o.val+1+k<n <;> by_cases h2 : o.val+1+l<n
  · rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hh; omega
  · rw [Nat.mod_eq_of_lt h1,hm l hl (by omega)] at hh; omega
  · rw [hm k hk (by omega),Nat.mod_eq_of_lt h2] at hh; omega
  · rw [hm k hk (by omega),hm l hl (by omega)] at hh; omega
lemma cutOrder_cover {n : ℕ} (hn : 0<n) (o i : Fin n) (hi : i≠o) :
    ∃ k,k<n-1 ∧ cutOrder hn o k=i := by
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
lemma sum_cutOrder {n : ℕ} (hn : 0<n) (o : Fin n) (f : Fin n → ℝ) (ho : f o=0) :
    ∑ k∈Finset.range (n-1),f (cutOrder hn o k)=∑ i,f i := by
  classical
  have he : (∑ k∈Finset.range (n-1),f (cutOrder hn o k))=∑ i∈Finset.univ.erase o,f i := by
    apply Finset.sum_bij (fun k _=>cutOrder hn o k)
    · intro k hk; exact Finset.mem_erase.mpr ⟨cutOrder_ne hn o (Finset.mem_range.mp hk),Finset.mem_univ _⟩
    · intro k hk l hl he
      exact cutOrder_inj hn o (by have := Finset.mem_range.mp hk; omega) (by have := Finset.mem_range.mp hl; omega) he
    · intro i hi
      obtain ⟨k,hk,he⟩:=cutOrder_cover hn o i (Finset.mem_erase.mp hi).1
      exact ⟨k,Finset.mem_range.mpr hk,he⟩
    · intro k hk; rfl
  rw [he]
  have hh:=Finset.sum_erase_add Finset.univ f (Finset.mem_univ o)
  rw [ho,add_zero] at hh
  exact hh
end CannonCycleOrder
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.Cycle ===
section
section
section
section
noncomputable section
namespace CannonTriangleBoundary
open Finset
public def cycle {V R : Type*} [Add R] (f : V → V → R) (a b c : V) := f a b+f b c+f c a
public def signed {R : Type*} [Neg R] (b : Bool) (x : R) := if b then x else -x
lemma triangle_boundary_signs {D V : Type*} [Fintype D]
    (a b c : D → V) {u v w : V} (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (s t r : Bool)
    (h : ∀ f : V → V → ℤ,(∀ x y,f y x= -f x y) →
      (∑ d,cycle f (a d) (b d) (c d))=signed s (f u v)+signed t (f v w)+signed r (f w u)) :
    s=t ∧ s=r := by
  classical
  let fu : V → V → ℤ := fun x y=>(if x=u then 1 else 0)-(if y=u then 1 else 0)
  let fv : V → V → ℤ := fun x y=>(if x=v then 1 else 0)-(if y=v then 1 else 0)
  have H1 := h fu (by intro x y; dsimp [fu]; ring)
  have H2 := h fv (by intro x y; dsimp [fv]; ring)
  have hzero (g : V → ℤ) (x y z : V) : cycle (fun p q=>g p-g q) x y z=0 := by unfold cycle; ring
  simp only [fu,hzero,Finset.sum_const_zero] at H1
  simp only [fv,hzero,Finset.sum_const_zero] at H2
  cases s <;> cases t <;> cases r <;>
    simp [signed,huv,Ne.symm huv,Ne.symm huw,Ne.symm hvw] at H1 H2
  all_goals exact ⟨rfl,rfl⟩
end CannonTriangleBoundary
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.InnerFlux ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
public def innerFlux {R : Type*} [AddCommMonoid R]
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val) (f : ℂ → ℂ → R) (i : ι) : R :=
  ∑ d,(C d).flux f i
omit [Nonempty ι] in
lemma innerFlux_sum {R : Type*} [AddCommMonoid R]
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val) (f : ℂ → ℂ → R) :
    (∑ i,innerFlux C f i)=∑ d,CannonTriangleBoundary.cycle f (C d).a (C d).b (C d).c := by
  unfold innerFlux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  exact (C d).sum_flux f
omit [DecidableEq ι] [Fintype (Faces F)] in
lemma boundary_edge_other
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    {i : ι} (hi : i∈regionEdges F ConnectedComponents.mk out) :
    ∃ d : Faces F,d≠out ∧ i∈regionEdges F ConnectedComponents.mk d := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i
  rcases edge_face_unique_two F hF Q hQ i hab ha hb hi with ho|ho
  · exact ⟨b,fun h=>hab (ho.symm.trans h.symm),hb⟩
  · exact ⟨a,fun h=>hab (h.trans ho),ha⟩
lemma innerFlux_boundary {R : Type*} [AddCommMonoid R]
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val)
    (f : ℂ → ℂ → R) {i : ι} {d : Faces F} (hd : d≠out)
    (hi : i∈regionEdges F ConnectedComponents.mk out)
    (hdi : i∈regionEdges F ConnectedComponents.mk d) :
    innerFlux C f i=(C ⟨d,hd⟩).flux f i := by
  classical
  unfold innerFlux
  apply Finset.sum_eq_single (⟨d,hd⟩ : {d : Faces F // d≠out})
  · intro e he hed
    apply (C e).flux_nonmem f
    intro hie
    rcases edge_face_unique_two F hF Q hQ i hd hdi hi hie with h|h
    · exact hed (Subtype.ext h)
    · exact e.property h
  · simp
lemma innerFlux_interior {R : Type*} [AddCommGroup R]
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val)
    (z : ℂ → ℂ) (hpos : ∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c))
    (hop : ∀ i (d e : {d : Faces F // d≠out}),d≠e →
      i∈regionEdges F ConnectedComponents.mk d.val → i∈regionEdges F ConnectedComponents.mk e.val →
      ∀ u∈faceVertices F d.val,u≠F i 0 → u≠F i 1 →
      ∀ v∈faceVertices F e.val,v≠F i 0 → v≠F i 1 →
      orientedArea (z (F i 0)) (z (F i 1)) (z u)*
        orientedArea (z (F i 0)) (z (F i 1)) (z v)<0)
    (f : ℂ → ℂ → R) (hf : ∀ x y,f y x= -f x y)
    {i : ι} (hi : i∉regionEdges F ConnectedComponents.mk out) : innerFlux C f i=0 := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i
  have hao : a≠out := fun h=>hi (h ▸ ha)
  have hbo : b≠out := fun h=>hi (h ▸ hb)
  let da : {d : Faces F // d≠out} := ⟨a,hao⟩
  let db : {d : Faces F // d≠out} := ⟨b,hbo⟩
  have hdd : da≠db := fun h=>hab (congrArg Subtype.val h)
  have heq : (∑ d∈({da,db}:Finset {d : Faces F // d≠out}),(C d).flux f i)=innerFlux C f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro d hd hd'
    apply (C d).flux_nonmem f
    intro hie
    rcases edge_face_unique_two F hF Q hQ i hab ha hb hie with h|h
    · exact hd' (by simp only [Finset.mem_insert,Finset.mem_singleton]; exact Or.inl (Subtype.ext h))
    · exact hd' (by simp only [Finset.mem_insert,Finset.mem_singleton]; exact Or.inr (Subtype.ext h))
  rw [←heq,Finset.sum_pair hdd]
  exact (C da).flux_cancel hF Q hQ hK (C db) z (hpos da) (hpos db) f hf ha hb (hop i da db hdd ha hb)
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry CannonTriangleBoundary
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
lemma boundary_flux_signed
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val)
    (z : ℂ → ℂ) (hpos : ∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c))
    {i : ι} (hi : i∈regionEdges F ConnectedComponents.mk out)
    {a b : ℂ} (hab : Spans (F i) a b) :
    ∃ s : Bool,∀ (R : Type) [AddCommGroup R] (f : ℂ → ℂ → R),
      (∀ x y,f y x= -f x y) → innerFlux C f i=signed s (f a b) := by
  obtain ⟨d,hd,hdi⟩ := boundary_edge_other hF Q hQ hK hi
  obtain ⟨u,v,w,hsp,hw,hwu,hwv,hp,hval⟩ := (C ⟨d,hd⟩).edge_data hF Q hQ hK z (hpos _) hdi
  rcases hab.endpoints_eq hsp with h|h
  · refine ⟨true,?_⟩
    intro R inst f hf
    rw [innerFlux_boundary hF Q hQ C f hd hi hdi,hval R f,h.1,h.2]
    rfl
  · refine ⟨false,?_⟩
    intro R inst f hf
    rw [innerFlux_boundary hF Q hQ C f hd hi hdi,hval R f,h.1,h.2,hf a b]
    rfl
omit [DecidableEq ι] [Nonempty ι] in
lemma sum_three_support {R : Type*} [AddCommMonoid R] (f : ι → R)
    {e g h : ι} (heg : e≠g) (heh : e≠h) (hgh : g≠h)
    (hz : ∀ i,i≠e → i≠g → i≠h → f i=0) : ∑ i,f i=f e+f g+f h := by
  classical
  have H : (∑ i∈({e,g,h}:Finset ι),f i)=∑ i,f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    exact hz i hn.1 hn.2.1 hn.2.2
  rw [←H]
  simp [heg,heh,hgh,add_assoc]
theorem positive_facial_chain
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val) (O : FacialCycle F out)
    (z : ℂ → ℂ) (hpos : ∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c))
    (hop : ∀ i (d e : {d : Faces F // d≠out}),d≠e →
      i∈regionEdges F ConnectedComponents.mk d.val → i∈regionEdges F ConnectedComponents.mk e.val →
      ∀ u∈faceVertices F d.val,u≠F i 0 → u≠F i 1 →
      ∀ v∈faceVertices F e.val,v≠F i 0 → v≠F i 1 →
      orientedArea (z (F i 0)) (z (F i 1)) (z u)*
        orientedArea (z (F i 0)) (z (F i 1)) (z v)<0) :
    ∃ O' : FacialCycle F out,∀ (R : Type) [AddCommGroup R] (f : ℂ → ℂ → R),
      (∀ x y,f y x= -f x y) →
      (∑ d,cycle f (C d).a (C d).b (C d).c)=cycle f O'.a O'.b O'.c := by
  classical
  obtain ⟨s,hs⟩ := boundary_flux_signed hF Q hQ hK C z hpos O.mem_e O.spans_e
  obtain ⟨t,ht⟩ := boundary_flux_signed hF Q hQ hK C z hpos O.mem_f O.spans_f
  obtain ⟨r,hr⟩ := boundary_flux_signed hF Q hQ hK C z hpos O.mem_g O.spans_g
  have H (R : Type) [AddCommGroup R] (f : ℂ → ℂ → R) (hf : ∀ x y,f y x= -f x y) :
      (∑ d,cycle f (C d).a (C d).b (C d).c)=
        signed s (f O.a O.b)+signed t (f O.b O.c)+signed r (f O.c O.a) := by
    rw [←innerFlux_sum C f]
    have hz (i : ι) (he : i≠O.e) (hf' : i≠O.f) (hg : i≠O.g) : innerFlux C f i=0 := by
      apply innerFlux_interior hF Q hQ hK C z hpos hop f hf
      rw [O.edges hF Q hQ hK]
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] using And.intro he ⟨hf',hg⟩
    rw [sum_three_support (innerFlux C f) O.edge_ne.1 O.edge_ne.2.1 O.edge_ne.2.2 hz,
      hs R f hf,ht R f hf,hr R f hf]
  obtain ⟨hst,hsr⟩ := triangle_boundary_signs (fun d=>(C d).a) (fun d=>(C d).b) (fun d=>(C d).c)
    O.ab O.ac O.bc s t r (H ℤ)
  subst t; subst r
  cases s with
  | true =>
    refine ⟨O,?_⟩
    intro R inst f hf
    simpa only [signed,ite_true,cycle] using H R f hf
  | false =>
    refine ⟨O.reverse,?_⟩
    intro R inst f hf
    have HH := H R f hf
    simp only [signed] at HH
    rw [HH]
    change -f O.a O.b+ -f O.b O.c+ -f O.c O.a=f O.a O.c+f O.c O.b+f O.b O.a
    rw [hf O.c O.a,hf O.b O.c,hf O.a O.b]
    abel
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonTriangleWinding
open Set Topology
lemma dense_ne_of_openMap {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hf : IsOpenMap f) (t : ℝ) : Dense {x | f x≠t} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨y,hy,ht⟩ := (dense_compl_singleton t).inter_open_nonempty (f '' U)
    (hf U hU) (hne.image f)
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨x,hx,ht⟩
lemma area_openMap {a b : ℂ} (hab : a≠b) : IsOpenMap (area a b) := by
  let L : ℂ →L[ℝ] ℝ := (b.re-a.re) • Complex.imCLM-(b.im-a.im) • Complex.reCLM
  have hL (p : ℂ) : L p=(b.re-a.re)*p.im-(b.im-a.im)*p.re := rfl
  have hsurj : Function.Surjective L := by
    intro t
    by_cases h : b.re-a.re=0
    · have h' : b.im-a.im≠0 := by
        intro hh
        exact hab (Complex.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp hh).symm)
      refine ⟨⟨-t/(b.im-a.im),0⟩,?_⟩
      rw [hL]
      simp only [h,zero_mul,zero_sub]
      field_simp
    · refine ⟨⟨0,t/(b.re-a.re)⟩,?_⟩
      rw [hL]
      simp only [mul_zero,sub_zero]
      exact mul_div_cancel₀ _ h
  have ho : IsOpenMap (fun p : ℂ=>p-a) := isOpenMap_sub_right a
  exact (L.isOpenMap hsurj).comp ho
lemma generic_dense_open (a b c : ℂ) (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    Dense {p | Generic a b c p} ∧ IsOpen {p | Generic a b c p} := by
  have hd (x : ℂ) : Dense {p : ℂ | x.im≠p.im} := by
    simpa only [ne_comm] using dense_ne_of_openMap Complex.im Complex.isOpenMap_im x.im
  have he (x y : ℂ) (hxy : x≠y) : Dense {p | area x y p≠0} :=
    dense_ne_of_openMap (area x y) (area_openMap hxy) 0
  have ho (x : ℂ) : IsOpen {p : ℂ | x.im≠p.im} := isOpen_ne_fun continuous_const Complex.continuous_im
  have hp (x y : ℂ) : IsOpen {p | area x y p≠0} := by
    apply isOpen_ne_fun _ continuous_const
    unfold area
    fun_prop
  have Hr := ((he a b hab).inter_of_isOpen_right
    ((he b c hbc).inter_of_isOpen_right (he c a hca) (hp c a)) ((hp b c).inter (hp c a)))
  have HrO := (hp a b).inter ((hp b c).inter (hp c a))
  have Hq := (hd c).inter_of_isOpen_right Hr HrO
  have HqO := (ho c).inter HrO
  have HH := (hd b).inter_of_isOpen_right Hq HqO
  have HHO := (ho b).inter HqO
  exact ⟨(hd a).inter_of_isOpen_right HH HHO,(ho a).inter HHO⟩
lemma area_pos_distinct {a b c : ℂ} (h : 0<area a b c) : a≠b ∧ b≠c ∧ c≠a := by
  constructor
  · intro he; subst b; simp [area] at h
  constructor
  · intro he; subst c; have : area a b b=0 := by unfold area; ring
    rw [this] at h; exact lt_irrefl _ h
  · intro he; subst c; simp [area] at h
theorem triangle_interiors_disjoint {D : Type*} [Fintype D]
    (a b c : D → ℂ) (u v w : ℂ)
    (hpos : ∀ d,0<area (a d) (b d) (c d)) (ho : 0<area u v w)
    (hchain : ∀ f : ℂ → ℂ → ℤ,(∀ x y,f y x= -f x y) →
      (∑ d : D,(f (a d) (b d)+f (b d) (c d)+f (c d) (a d)))=f u v+f v w+f w u) :
    Pairwise fun d e=>Disjoint {p | Inside (a d) (b d) (c d) p}
      {p | Inside (a e) (b e) (c e) p} := by
  have hg (d : D) := generic_dense_open (a d) (b d) (c d)
    (area_pos_distinct (hpos d)).1 (area_pos_distinct (hpos d)).2.1 (area_pos_distinct (hpos d)).2.2
  have hgO := generic_dense_open u v w (area_pos_distinct ho).1
    (area_pos_distinct ho).2.1 (area_pos_distinct ho).2.2
  have hG : Dense ((⋂ d : D,{p | Generic (a d) (b d) (c d) p})∩{p | Generic u v w p}) :=
    (dense_iInter_of_isOpen (fun d=>(hg d).2) (fun d=>(hg d).1)).inter_of_isOpen_right hgO.1 hgO.2
  intro d e hde
  apply Set.disjoint_left.mpr
  intro p hp hp'
  let U := {p | Inside (a d) (b d) (c d) p}∩{p | Inside (a e) (b e) (c e) p}
  obtain ⟨q,hqU,hqG⟩ := hG.inter_open_nonempty U
    ((inside_open _ _ _).inter (inside_open _ _ _)) ⟨p,hp,hp'⟩
  exact hde (generic_unique a b c u v w q hpos ho (fun i=>mem_iInter.mp hqG.1 i)
    hqG.2 hchain hqU.1 hqU.2)
end CannonTriangleWinding
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry CannonTriangleBoundary
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
omit [DecidableEq ι] in
lemma positive_outer_of_chain
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val) (O : FacialCycle F out)
    (z : ℂ → ℂ) (hpos : ∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c))
    (hchain : ∀ (R : Type) [AddCommGroup R] (f : ℂ → ℂ → R),
      (∀ x y,f y x= -f x y) →
      (∑ d,cycle f (C d).a (C d).b (C d).c)=cycle f O.a O.b O.c) :
    0<CannonTriangleWinding.area (z O.a) (z O.b) (z O.c) := by
  classical
  obtain ⟨d,hd,hdi⟩ := boundary_edge_other hF Q hQ hK O.mem_e
  let _ : Nonempty {d : Faces F // d≠out} := ⟨⟨d,hd⟩⟩
  let f : ℂ → ℂ → ℝ := fun x y=>(z x).re*(z y).im-(z x).im*(z y).re
  have hf (x y : ℂ) : f y x= -f x y := by dsimp [f]; ring
  have heq (a b c : ℂ) : cycle f a b c=CannonTriangleWinding.area (z a) (z b) (z c) := by
    dsimp [cycle,f,CannonTriangleWinding.area]; ring
  have H := hchain ℝ f hf
  simp only [heq] at H
  rw [←H]
  exact Finset.sum_pos (fun d hd=>hpos d) Finset.univ_nonempty
theorem DevelopedFaces.univalent_triangles (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (hthree : ∀ d,(faceVertices F d).card=3) :
    ∃ z : ℂ → ℂ,∃ C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val,
      ∃ O : FacialCycle F out,
      (∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) ∧
      (∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1)) ∧
      (∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c)) ∧
      0<CannonTriangleWinding.area (z O.a) (z O.b) (z O.c) ∧
      (∀ (R : Type) [AddCommGroup R] (f : ℂ → ℂ → R),
        (∀ x y,f y x= -f x y) →
        (∑ d,cycle (fun x y=>f (z x) (z y)) (C d).a (C d).b (C d).c)=
          cycle f (z O.a) (z O.b) (z O.c)) ∧
      Pairwise (fun d e=>Disjoint
        {p | CannonTriangleWinding.Inside (z (C d).a) (z (C d).b) (z (C d).c) p}
        {p | CannonTriangleWinding.Inside (z (C e).a) (z (C e).b) (z (C e).c) p}) := by
  classical
  obtain ⟨z,hz,hlen,hne,hop⟩ := B.global_metric_centers F hF Q hQ hK
  have exC (d : {d : Faces F // d≠out}) : ∃ C : FacialCycle F d.val,
      0<CannonTriangleWinding.area (z C.a) (z C.b) (z C.c) := by
    obtain ⟨C⟩ := facialCycle_exists F hF Q hQ hK d.val (hthree d.val)
    exact C.orient z (hne d.val d.property C.a C.mem_a C.b C.mem_b C.c C.mem_c C.ab C.ac C.bc)
  choose C hpos using exC
  obtain ⟨O⟩ := facialCycle_exists F hF Q hQ hK out (hthree out)
  obtain ⟨O,hchain⟩ := positive_facial_chain hF Q hQ hK C O z hpos (by
    intro i d e hde hi hj
    exact hop i d.val e.val (fun h=>hde (Subtype.ext h)) d.property e.property hi hj)
  have ho := positive_outer_of_chain hF Q hQ hK C O z hpos hchain
  have H (R : Type) [AddCommGroup R] (f : ℂ → ℂ → R) (hf : ∀ x y,f y x= -f x y) :=
    hchain R (fun x y=>f (z x) (z y)) (fun x y=>hf (z x) (z y))
  refine ⟨z,C,O,hz,hlen,hpos,ho,H,?_⟩
  exact CannonTriangleWinding.triangle_interiors_disjoint (fun d=>z (C d).a) (fun d=>z (C d).b)
      (fun d=>z (C d).c) (z O.a) (z O.b) (z O.c) hpos ho (H ℤ)
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.InteriorBallCover ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
theorem DevelopedFaces.interior_ball_cover (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    {q : ℂ} (hq : Vertex F q) (hqo : q∉faceVertices F out)
    {p : ℂ} (hp : dist (z q) p<B.radius q)
    (hgen : ∀ i,orientedArea (z (F i 0)) (z (F i 1)) p≠0) :
    ∃ d : Faces F,d≠out ∧ ∃ u v : ℂ,
      q∈faceVertices F d ∧ u∈faceVertices F d ∧ v∈faceVertices F d ∧
      q≠u ∧ q≠v ∧ u≠v ∧ TriInterior (z q) (z u) (z v) p := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hinner (d : IncidentFaces F q) : d.val≠out := by
    intro hd
    exact hqo ((mem_faceVertices F _ _).mpr ⟨hq,hd ▸ d.property⟩)
  have hmem (d : IncidentFaces F q) : q∈faceVertices F d.val := (mem_faceVertices F _ _).mpr ⟨hq,d.property⟩
  have hsum : (∑ d : IncidentFaces F q,B.angle d.val q)=2*Real.pi := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>q∈closure (face F d)) (fun d=>B.angle d q)
    have hzz : (∑ d : {d : Faces F // ¬q∈closure (face F d)},B.angle d.val q)=0 := by
      apply Finset.sum_eq_zero
      intro d hd
      exact B.angle_zero _ _ (fun h=>d.property ((mem_faceVertices F _ _).mp h).2)
    rw [hzz,add_zero,B.angle_sum q hq,if_neg hqo] at hh
    exact hh
  obtain ⟨n,hn,e,a,hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let nx:=CannonCycleOrder.next hn
  have hnxi (i : Fin n) : nx i≠i := CannonCycleOrder.next_ne hn hn2 i
  have exist_w (i : Fin n) : ∃w,Spans (F (e i).val) q w := vertex_spans F hF hq (e i).property
  choose w hw using exist_w
  have hwinj : Function.Injective w := by
    intro i j hij
    have hh:=spans_edge_unique F hF (hw i) (hij ▸ hw j)
    exact e.injective (Subtype.ext hh)
  have hww (i : Fin n) : w i≠w (nx i) := fun hh=>hnxi i (hwinj hh).symm
  have hm (i : Fin n) : q∈faceVertices F (a i).val ∧ w i∈faceVertices F (a i).val ∧ w (nx i)∈faceVertices F (a i).val := by
    refine ⟨hmem (a i),?_,?_⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw i).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hei i) (hw i).mem_right⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw (nx i)).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hen i) (hw (nx i)).mem_right⟩
  have len (d : IncidentFaces F q) {u v : ℂ}
      (hu : u∈faceVertices F d.val) (hv : v∈faceVertices F d.val) (huv : u≠v) :
      dist (z u) (z v)=B.radius u+B.radius v := by
    rw [hz d.val (hinner d) u hu,hz d.val (hinner d) v hv]
    exact B.lengths d.val u hu v hv huv
  have hop (i : Fin n) : orientedArea (z q) (z (w (nx i))) (z (w i))*
      orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i))))<0 := by
    let j := (e (nx i)).val
    have had : (a i).val≠(a (nx i)).val := fun hh=>hnxi i (a.injective (Subtype.ext hh)).symm
    have hq0 : q∈faceVertices F (a (nx i)).val := (hm (nx i)).1
    have hw0 : w (nx i)∈faceVertices F (a (nx i)).val := (hm (nx i)).2.1
    have hsp : Spans (F j) q (w (nx i)) := hw (nx i)
    rcases hsp with ⟨he0,he1⟩|⟨he0,he1⟩
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner _) (hinner _) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he0]; exact (hw i).ne.symm) (by rw [he1]; exact hww i)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
        (by rw [he1]; exact (hww (nx i)).symm)
      rw [he0,he1,←hz _ (hinner _) _ hq0,←hz _ (hinner _) _ hw0,
        ←hz _ (hinner _) _ (hm i).2.1,←hz _ (hinner _) _ (hm (nx i)).2.2] at H
      exact H
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner _) (hinner _) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he1]; exact hww i) (by rw [he0]; exact (hw i).ne.symm)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he1]; exact (hww (nx i)).symm)
        (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
      rw [he0,he1,←hz _ (hinner _) _ hq0,←hz _ (hinner _) _ hw0,
        ←hz _ (hinner _) _ (hm i).2.1,←hz _ (hinner _) _ (hm (nx i)).2.2] at H
      have hs : orientedArea (z (w (nx i))) (z q) (z (w i))*
          orientedArea (z (w (nx i))) (z q) (z (w (nx (nx i))))=
          orientedArea (z q) (z (w (nx i))) (z (w i))*
          orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i)))) := by
        rw [orientedArea_swap_first (z (w (nx i))) (z q) (z (w i)),
          orientedArea_swap_first (z (w (nx i))) (z q) (z (w (nx (nx i)))),neg_mul_neg]
      rw [hs] at H
      exact H
  have hgp (i : Fin n) : orientedArea (z q) (z (w i)) p≠0 := by
    have H := hgen (e i).val
    rcases hw i with ⟨h0,h1⟩|⟨h1,h0⟩
    · simpa only [h0,h1] using H
    · rw [h0,h1,orientedArea_swap_first] at H
      exact neg_ne_zero.mp H
  obtain ⟨i,hi⟩ := finite_star_ball_cover hn (B.radius q) (fun i=>B.radius (w i))
    (fun i=>B.angle (a i).val q) (B.radius_pos q) (fun i=>B.radius_pos _)
    (fun i=>B.angle_pos _ (hinner _) q (hm i).1)
    ((a.sum_comp (fun d=>B.angle d.val q)).trans hsum)
    (fun i=>B.cosine _ (hinner _) q (hm i).1 _ (hm i).2.1 _ (hm i).2.2
      (hw i).ne (hw (nx i)).ne (hww i)) (z q) (fun i=>z (w i))
    (fun i=>len (a i) (hm i).1 (hm i).2.1 (hw i).ne)
    (fun i=>len (a i) (hm i).2.1 (hm i).2.2 (hww i)) hop hp hgp
  exact ⟨(a i).val,hinner _,w i,w (nx i),(hm i).1,(hm i).2.1,(hm i).2.2,
    (hw i).ne,(hw (nx i)).ne,hww i,hi⟩
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonTriangleWinding
open Set Topology
open scoped Classical
lemma generic_union_iff {D : Type*} [Fintype D] (a b c : D → ℂ) (u v w p : ℂ)
    (hpos : ∀ d,0<area (a d) (b d) (c d)) (ho : 0<area u v w)
    (hg : ∀ d,Generic (a d) (b d) (c d) p) (hgo : Generic u v w p)
    (hc : ∀ f : ℂ → ℂ → ℤ,(∀ x y,f y x= -f x y) →
      (∑ d : D,(f (a d) (b d)+f (b d) (c d)+f (c d) (a d)))=f u v+f v w+f w u) :
    (∃ d,Inside (a d) (b d) (c d) p) ↔ Inside u v w p := by
  classical
  have H := hc (edgeIndex p) (edgeIndex_swap p)
  simp only [triangle_index (hpos _) (hg _),triangle_index ho hgo] at H
  constructor
  · rintro ⟨d,hd⟩
    have hl : (1:ℤ)≤∑ i,if Inside (a i) (b i) (c i) p then (1:ℤ) else 0 := by
      have hh := Finset.single_le_sum (f:=fun i=>if Inside (a i) (b i) (c i) p then (1:ℤ) else 0)
        (fun i hi=>by split_ifs <;> norm_num) (Finset.mem_univ d)
      simpa only [if_pos hd] using hh
    rw [H] at hl
    by_contra hn
    simp only [if_neg hn] at hl
    norm_num at hl
  · intro hp
    by_contra hn
    push Not at hn
    simp only [if_neg (hn _),Finset.sum_const_zero,if_pos hp] at H
    norm_num at H
lemma closure_eq_of_dense_inter_eq {X : Type*} [TopologicalSpace X]
    {G U V : Set X} (hG : Dense G) (hU : IsOpen U) (hV : IsOpen V) (hUV : G∩U=G∩V) :
    closure U=closure V := by
  apply le_antisymm
  · apply closure_minimal ?_ isClosed_closure
    exact (hG.open_subset_closure_inter hU).trans (by rw [Set.inter_comm U G,hUV]; exact closure_mono inter_subset_right)
  · apply closure_minimal ?_ isClosed_closure
    exact (hG.open_subset_closure_inter hV).trans (by rw [Set.inter_comm V G,←hUV]; exact closure_mono inter_subset_right)
theorem triangle_closures_fill {D : Type*} [Fintype D] (a b c : D → ℂ) (u v w : ℂ)
    (hpos : ∀ d,0<area (a d) (b d) (c d)) (ho : 0<area u v w)
    (hchain : ∀ f : ℂ → ℂ → ℤ,(∀ x y,f y x= -f x y) →
      (∑ d : D,(f (a d) (b d)+f (b d) (c d)+f (c d) (a d)))=f u v+f v w+f w u) :
    (⋃ d,closure {p | Inside (a d) (b d) (c d) p})=closure {p | Inside u v w p} := by
  have hg (d : D) := generic_dense_open (a d) (b d) (c d)
    (area_pos_distinct (hpos d)).1 (area_pos_distinct (hpos d)).2.1 (area_pos_distinct (hpos d)).2.2
  have hgO := generic_dense_open u v w (area_pos_distinct ho).1
    (area_pos_distinct ho).2.1 (area_pos_distinct ho).2.2
  let G := (⋂ d : D,{p | Generic (a d) (b d) (c d) p})∩{p | Generic u v w p}
  have hG : Dense G :=
    (dense_iInter_of_isOpen (fun d=>(hg d).2) (fun d=>(hg d).1)).inter_of_isOpen_right hgO.1 hgO.2
  rw [←closure_iUnion_of_finite]
  apply closure_eq_of_dense_inter_eq hG (isOpen_iUnion fun d=>inside_open _ _ _) (inside_open _ _ _)
  ext p
  change (p∈G ∧ p∈⋃ d,{p | Inside (a d) (b d) (c d) p}) ↔ p∈G ∧ Inside u v w p
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
  apply and_congr_right
  intro hp
  exact generic_union_iff a b c u v w p hpos ho (fun d=>mem_iInter.mp hp.1 d) hp.2 hchain
end CannonTriangleWinding
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma FacialCycle.inside_of_interior {d : Faces F} (C : FacialCycle F d) (z : ℂ → ℂ)
    (hpos : 0<CannonTriangleWinding.area (z C.a) (z C.b) (z C.c))
    {q u v p : ℂ} (hq : q∈faceVertices F d) (hu : u∈faceVertices F d) (hv : v∈faceVertices F d)
    (hqu : q≠u) (hqv : q≠v) (huv : u≠v)
    (h : TriInterior (z q) (z u) (z v) p) :
    CannonTriangleWinding.Inside (z C.a) (z C.b) (z C.c) p := by
  classical
  have hV : faceVertices F d={q,u,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · rw [C.vertices]
      simp [C.ab,C.ac,C.bc,hqu,hqv,huv]
  have mem {x : ℂ} (hx : x∈faceVertices F d) : z x∈({z q,z u,z v}:Finset ℂ) := by
    rw [hV] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl <;> simp
  have hd := CannonTriangleWinding.area_pos_distinct hpos
  exact (h.of_vertices (mem C.mem_a) (mem C.mem_b) (mem C.mem_c) hd.1 hd.2.2.symm hd.2.1).inside hpos
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma developed_edges_generic_dense (z : ℂ → ℂ) (r : ℂ → ℝ) (hr : ∀ q,0<r q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1)) :
    Dense (⋂ i : ι,{p | orientedArea (z (F i 0)) (z (F i 1)) p≠0}) := by
  have hne (i : ι) : z (F i 0)≠z (F i 1) := by
    intro h
    have H:=hlen i
    rw [h,dist_self] at H
    linarith [hr (F i 0),hr (F i 1)]
  have hd (i : ι) : Dense {p | orientedArea (z (F i 0)) (z (F i 1)) p≠0} := by
    simp only [←winding_area_eq]
    exact CannonTriangleWinding.dense_ne_of_openMap _ (CannonTriangleWinding.area_openMap (hne i)) 0
  have ho (i : ι) : IsOpen {p | orientedArea (z (F i 0)) (z (F i 1)) p≠0} := by
    apply isOpen_ne_fun _ continuous_const
    unfold orientedArea
    fun_prop
  exact dense_iInter_of_isOpen ho hd
theorem DevelopedFaces.interior_disks_disjoint (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1))
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val)
    (hpos : ∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c))
    (hdis : Pairwise (fun d e=>Disjoint
      {p | CannonTriangleWinding.Inside (z (C d).a) (z (C d).b) (z (C d).c) p}
      {p | CannonTriangleWinding.Inside (z (C e).a) (z (C e).b) (z (C e).c) p}))
    {q v : ℂ} (hq : Vertex F q) (hv : Vertex F v)
    (hqo : q∉faceVertices F out) (hvo : v∉faceVertices F out) (hqv : q≠v) :
    Disjoint (ball (z q) (B.radius q)) (ball (z v) (B.radius v)) := by
  classical
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have hd := developed_edges_generic_dense z B.radius B.radius_pos hlen
  obtain ⟨p,hp,hg⟩ := hd.inter_open_nonempty
    (ball (z q) (B.radius q)∩ball (z v) (B.radius v))
    (isOpen_ball.inter isOpen_ball) ⟨p,hp,hp'⟩
  have hgp : ∀ i,orientedArea (z (F i 0)) (z (F i 1)) p≠0 := mem_iInter.mp hg
  have hpq : dist (z q) p<B.radius q := by simpa only [mem_ball,dist_comm] using hp.1
  have hpv : dist (z v) p<B.radius v := by simpa only [mem_ball,dist_comm] using hp.2
  obtain ⟨d,hd,u,w,hqd,hud,hwd,hqu,hqw,huw,H⟩ := B.interior_ball_cover hF Q hQ hK z hz hq hqo hpq hgp
  obtain ⟨e,he,u',w',hve,hue,hwe,hvu,hvw,hu'w',H'⟩ := B.interior_ball_cover hF Q hQ hK z hz hv hvo hpv hgp
  have HP := (C ⟨d,hd⟩).inside_of_interior z (hpos _) hqd hud hwd hqu hqw huw H
  have HP' := (C ⟨e,he⟩).inside_of_interior z (hpos _) hve hue hwe hvu hvw hu'w' H'
  have hde : d=e := by
    by_contra hne
    exact Set.disjoint_left.mp (@hdis ⟨d,hd⟩ ⟨e,he⟩ (fun hh=>hne (congrArg Subtype.val hh))) HP HP'
  subst e
  have hlenqv : dist (z q) (z v)=B.radius q+B.radius v := by
    rw [hz d hd q hqd,hz d hd v hve]
    exact B.lengths d q hqd v hve hqv
  have ht := dist_triangle (z q) p (z v)
  rw [dist_comm p (z v),hlenqv] at ht
  linarith
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.BoundaryBallCover ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
theorem DevelopedFaces.boundary_ball_cover (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1))
    {q : ℂ} (hq : Vertex F q) (hqo : q∈faceVertices F out)
    {p : ℂ} (hp : dist (z q) p<B.radius q)
    (houter : ∀ u∈faceVertices F out,∀ v∈faceVertices F out,
      q≠u → q≠v → u≠v → TriInterior (z q) (z u) (z v) p)
    (hgen : ∀ i,orientedArea (z (F i 0)) (z (F i 1)) p≠0) :
    ∃ d : Faces F,d≠out ∧ ∃ u v : ℂ,
      q∈faceVertices F d ∧ u∈faceVertices F d ∧ v∈faceVertices F d ∧
      q≠u ∧ q≠v ∧ u≠v ∧ TriInterior (z q) (z u) (z v) p := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hmem (d : IncidentFaces F q) : q∈faceVertices F d.val := (mem_faceVertices F _ _).mpr ⟨hq,d.property⟩
  have hsum : (∑ d : IncidentFaces F q,B.angle d.val q)=Real.pi/3 := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>q∈closure (face F d)) (fun d=>B.angle d q)
    have hzz : (∑ d : {d : Faces F // ¬q∈closure (face F d)},B.angle d.val q)=0 := by
      apply Finset.sum_eq_zero
      intro faceIndex _
      exact B.angle_zero _ _ (fun membership=>faceIndex.property ((mem_faceVertices F _ _).mp membership).2)
    rw [hzz,add_zero,B.angle_sum q hq,if_pos hqo] at hh
    exact hh
  obtain ⟨n,hn,e,a,hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let o : Fin n := a.symm ⟨out,((mem_faceVertices F _ _).mp hqo).2⟩
  have ho : (a o).val=out := by simp [o]
  have hinner (i : Fin n) (hi : i≠o) : (a i).val≠out := by
    intro H
    exact hi (a.injective (Subtype.ext (H.trans ho.symm)))
  let nx:=CannonCycleOrder.next hn
  have hnxi (i : Fin n) : nx i≠i := CannonCycleOrder.next_ne hn hn2 i
  have exist_w (i : Fin n) : ∃w,Spans (F (e i).val) q w := vertex_spans F hF hq (e i).property
  choose w hw using exist_w
  have hwinj : Function.Injective w := by
    intro i j hij
    have hh:=spans_edge_unique F hF (hw i) (hij ▸ hw j)
    exact e.injective (Subtype.ext hh)
  have hww (i : Fin n) : w i≠w (nx i) := fun hh=>hnxi i (hwinj hh).symm
  have hm (i : Fin n) : q∈faceVertices F (a i).val ∧ w i∈faceVertices F (a i).val ∧ w (nx i)∈faceVertices F (a i).val := by
    refine ⟨hmem (a i),?_,?_⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw i).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hei i) (hw i).mem_right⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw (nx i)).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hen i) (hw (nx i)).mem_right⟩
  have hop (i : Fin n) (hi : i≠o) (hni : nx i≠o) : orientedArea (z q) (z (w (nx i))) (z (w i))*
      orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i))))<0 := by
    let j := (e (nx i)).val
    have had : (a i).val≠(a (nx i)).val := fun hh=>hnxi i (a.injective (Subtype.ext hh)).symm
    have hq0 : q∈faceVertices F (a (nx i)).val := (hm (nx i)).1
    have hw0 : w (nx i)∈faceVertices F (a (nx i)).val := (hm (nx i)).2.1
    have hsp : Spans (F j) q (w (nx i)) := hw (nx i)
    rcases hsp with ⟨he0,he1⟩|⟨he0,he1⟩
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner i hi) (hinner (nx i) hni) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he0]; exact (hw i).ne.symm) (by rw [he1]; exact hww i)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
        (by rw [he1]; exact (hww (nx i)).symm)
      rw [he0,he1,←hz _ (hinner (nx i) hni) _ hq0,←hz _ (hinner (nx i) hni) _ hw0,
        ←hz _ (hinner i hi) _ (hm i).2.1,←hz _ (hinner (nx i) hni) _ (hm (nx i)).2.2] at H
      exact H
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner i hi) (hinner (nx i) hni) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he1]; exact hww i) (by rw [he0]; exact (hw i).ne.symm)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he1]; exact (hww (nx i)).symm)
        (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
      rw [he0,he1,←hz _ (hinner (nx i) hni) _ hq0,←hz _ (hinner (nx i) hni) _ hw0,
        ←hz _ (hinner i hi) _ (hm i).2.1,←hz _ (hinner (nx i) hni) _ (hm (nx i)).2.2] at H
      have hs : orientedArea (z (w (nx i))) (z q) (z (w i))*
          orientedArea (z (w (nx i))) (z q) (z (w (nx (nx i))))=
          orientedArea (z q) (z (w (nx i))) (z (w i))*
          orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i)))) := by
        rw [orientedArea_swap_first (z (w (nx i))) (z q) (z (w i)),
          orientedArea_swap_first (z (w (nx i))) (z q) (z (w (nx (nx i)))),neg_mul_neg]
      rw [hs] at H
      exact H
  have hgp (i : Fin n) : orientedArea (z q) (z (w i)) p≠0 := by
    have H := hgen (e i).val
    rcases hw i with ⟨h0,h1⟩|⟨h1,h0⟩
    · simpa only [h0,h1] using H
    · rw [h0,h1,orientedArea_swap_first] at H
      exact neg_ne_zero.mp H
  let rot := CannonCycleOrder.cutOrder hn o
  have hrnext (k : ℕ) : rot (k+1)=nx (rot k) := CannonCycleOrder.cutOrder_next hn o k
  have hrne (k : ℕ) (hk : k<n-1) : rot k≠o := CannonCycleOrder.cutOrder_ne hn o hk
  have hr0 : rot 0=nx o := CannonCycleOrder.cutOrder_first hn o
  have hrn : rot (n-1)=o := CannonCycleOrder.cutOrder_last hn o
  have hab (i : Fin n) : dist (z q) (z (w i))=B.radius q+B.radius (w i) := by
    have H:=hlen (e i).val
    rcases hw i with ⟨h0,h1⟩|⟨h0,h1⟩
    · simpa only [h0,h1] using H
    · simpa only [h0,h1,dist_comm,add_comm] using H
  have hbc (i : Fin n) (hi : i≠o) :
      dist (z (w i)) (z (w (nx i)))=B.radius (w i)+B.radius (w (nx i)) := by
    rw [hz _ (hinner i hi) _ (hm i).2.1,hz _ (hinner i hi) _ (hm i).2.2]
    exact B.lengths _ _ (hm i).2.1 _ (hm i).2.2 (hww i)
  have ht : ∑ k∈Finset.range (n-1),B.angle (a (rot k)).val q=Real.pi/3 := by
    rw [CannonCycleOrder.sum_cutOrder hn o (fun i=>B.angle (a i).val q) (by rw [ho]; exact B.angle_out q)]
    exact (a.sum_comp (fun d=>B.angle d.val q)).trans hsum
  have hOut : TriInterior (z q) (z (w (rot 0))) (z (w (rot (n-1)))) p := by
    rw [hr0,hrn]
    apply houter _ (by rw [←ho]; exact (hm o).2.2) _ (by rw [←ho]; exact (hm o).2.1)
      (hw (nx o)).ne (hw o).ne (hww o).symm
  obtain ⟨k,hk,H⟩:=open_star_ball_cover (n-1) (by omega) (B.radius q)
    (fun k=>B.radius (w (rot k))) (fun k=>B.angle (a (rot k)).val q)
    (B.radius_pos q) (fun index _=>B.radius_pos (w (rot index))) (fun k hk=>B.angle_pos _ (hinner _ (hrne k hk)) q (hm _).1)
    (by rw [ht]; exact ⟨by positivity,by linarith [Real.pi_pos]⟩)
    (fun k hk=>by
      rw [hrnext]
      exact B.cosine _ (hinner _ (hrne k hk)) q (hm _).1 _ (hm _).2.1 _ (hm _).2.2
        (hw _).ne (hw _).ne (hww _))
    (z q) (fun k=>z (w (rot k))) (fun index _=>hab (rot index))
    (fun k hk=>by rw [hrnext]; exact hbc _ (hrne k hk))
    (fun k hk=>by
      have hstep : rot (k+2)=nx (nx (rot k)) := by rw [show k+2=(k+1)+1 by omega,hrnext,hrnext]
      rw [hstep,hrnext]
      exact hop _ (hrne k (by omega)) (by rw [←hrnext]; exact hrne (k+1) hk)) hp hOut (fun index _=>hgp (rot index))
  rw [hrnext] at H
  exact ⟨(a (rot k)).val,hinner _ (hrne k hk),w (rot k),w (nx (rot k)),
    (hm _).1,(hm _).2.1,(hm _).2.2,(hw _).ne,(hw _).ne,hww _,H⟩
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι]
variable {F : ι → Arc ℂ} {d : Faces F}
lemma FacialCycle.pair_edge (C : FacialCycle F d) {u v : ℂ}
    (hu : u∈faceVertices F d) (hv : v∈faceVertices F d) (huv : u≠v) :
    ∃ i,Spans (F i) u v := by
  rw [C.vertices] at hu hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  all_goals first
    | exact (huv rfl).elim
    | exact ⟨C.e,C.spans_e⟩
    | exact ⟨C.e,C.spans_e.symm⟩
    | exact ⟨C.f,C.spans_f⟩
    | exact ⟨C.f,C.spans_f.symm⟩
    | exact ⟨C.g,C.spans_g⟩
    | exact ⟨C.g,C.spans_g.symm⟩
omit [Fintype ι] in
lemma Spans.developed_length {i : ι} {u v : ℂ} (h : Spans (F i) u v)
    (z : ℂ → ℂ) (r : ℂ → ℝ)
    (hlen : dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1)) :
    dist (z u) (z v)=r u+r v := by
  rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
  · simpa only [h0,h1] using hlen
  · simpa only [h0,h1,dist_comm,add_comm] using hlen
lemma FacialCycle.developed_length (C : FacialCycle F d) {u v : ℂ}
    (hu : u∈faceVertices F d) (hv : v∈faceVertices F d) (huv : u≠v)
    (z : ℂ → ℂ) (r : ℂ → ℝ)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1)) :
    dist (z u) (z v)=r u+r v := by
  obtain ⟨i,hi⟩:=C.pair_edge hu hv huv
  exact hi.developed_length z r (hlen i)
lemma FacialCycle.interior_of_inside (C : FacialCycle F d) (z : ℂ → ℂ)
    (r : ℂ → ℝ) (hr : ∀ q,0<r q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1))
    (hpos : 0<CannonTriangleWinding.area (z C.a) (z C.b) (z C.c))
    {q u v p : ℂ} (hq : q∈faceVertices F d) (hu : u∈faceVertices F d) (hv : v∈faceVertices F d)
    (hqu : q≠u) (hqv : q≠v) (huv : u≠v)
    (h : CannonTriangleWinding.Inside (z C.a) (z C.b) (z C.c) p) :
    TriInterior (z q) (z u) (z v) p := by
  classical
  have htri : TriInterior (z C.a) (z C.b) (z C.c) p := by
    apply TriInterior.of_positive
    · rwa [←winding_area_eq]
    · rw [←winding_area_eq]; exact h.1
    · rw [←winding_area_eq]; exact h.2.1
    · rw [←winding_area_eq]; exact h.2.2
  have mem {x : ℂ} (hx : x∈faceVertices F d) : z x∈({z C.a,z C.b,z C.c}:Finset ℂ) := by
    rw [C.vertices] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl <;> simp
  have ne {x y : ℂ} (hx : x∈faceVertices F d) (hy : y∈faceVertices F d) (hxy : x≠y) : z x≠z y := by
    intro H
    have HH:=C.developed_length hx hy hxy z r hlen
    rw [H,dist_self] at HH
    linarith [hr x,hr y]
  exact htri.of_vertices (mem hq) (mem hu) (mem hv) (ne hq hu hqu) (ne hq hv hqv) (ne hu hv huv)
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry CannonTriangleBoundary
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
theorem DevelopedFaces.disk_disjoint_of_interior (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1))
    (C : ∀ d : {d : Faces F // d≠out},FacialCycle F d.val) (O : FacialCycle F out)
    (hpos : ∀ d,0<CannonTriangleWinding.area (z (C d).a) (z (C d).b) (z (C d).c))
    (ho : 0<CannonTriangleWinding.area (z O.a) (z O.b) (z O.c))
    (hchain : ∀ f : ℂ → ℂ → ℤ,(∀ x y,f y x= -f x y) →
      (∑ d,cycle (fun x y=>f (z x) (z y)) (C d).a (C d).b (C d).c)=
        cycle f (z O.a) (z O.b) (z O.c))
    (hdis : Pairwise (fun d e=>Disjoint
      {p | CannonTriangleWinding.Inside (z (C d).a) (z (C d).b) (z (C d).c) p}
      {p | CannonTriangleWinding.Inside (z (C e).a) (z (C e).b) (z (C e).c) p}))
    {q v : ℂ} (hq : Vertex F q) (hv : Vertex F v)
    (hqo : q∉faceVertices F out) (hqv : q≠v) :
    Disjoint (ball (z q) (B.radius q)) (ball (z v) (B.radius v)) := by
  classical
  by_cases hvo : v∈faceVertices F out
  swap
  · exact B.interior_disks_disjoint hF Q hQ hK z hz hlen C hpos hdis hq hv hqo hvo hqv
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have hd := developed_edges_generic_dense z B.radius B.radius_pos hlen
  have hg (d : {d : Faces F // d≠out}) := CannonTriangleWinding.generic_dense_open
    (z (C d).a) (z (C d).b) (z (C d).c)
    (CannonTriangleWinding.area_pos_distinct (hpos d)).1
    (CannonTriangleWinding.area_pos_distinct (hpos d)).2.1
    (CannonTriangleWinding.area_pos_distinct (hpos d)).2.2
  have hgo := CannonTriangleWinding.generic_dense_open (z O.a) (z O.b) (z O.c)
    (CannonTriangleWinding.area_pos_distinct ho).1
    (CannonTriangleWinding.area_pos_distinct ho).2.1
    (CannonTriangleWinding.area_pos_distinct ho).2.2
  have hD := dense_iInter_of_isOpen (fun d=>(hg d).2) (fun d=>(hg d).1)
  have hAll:= (hd.inter_of_isOpen_right hD (isOpen_iInter_of_finite fun d=>(hg d).2)).inter_of_isOpen_right hgo.1 hgo.2
  obtain ⟨p,hp,hg⟩:=hAll.inter_open_nonempty
    (ball (z q) (B.radius q)∩ball (z v) (B.radius v))
    (isOpen_ball.inter isOpen_ball) ⟨p,hp,hp'⟩
  have hgp : ∀ i,orientedArea (z (F i 0)) (z (F i 1)) p≠0 := mem_iInter.mp hg.1.1
  have hpq : dist (z q) p<B.radius q := by simpa only [mem_ball,dist_comm] using hp.1
  have hpv : dist (z v) p<B.radius v := by simpa only [mem_ball,dist_comm] using hp.2
  obtain ⟨d,hd,u,w,hqd,hud,hwd,hqu,hqw,huw,H⟩:=B.interior_ball_cover hF Q hQ hK z hz hq hqo hpq hgp
  have HP:=(C ⟨d,hd⟩).inside_of_interior z (hpos _) hqd hud hwd hqu hqw huw H
  have HO : CannonTriangleWinding.Inside (z O.a) (z O.b) (z O.c) p := by
    apply (CannonTriangleWinding.generic_union_iff
      (fun d=>z (C d).a) (fun d=>z (C d).b) (fun d=>z (C d).c)
      (z O.a) (z O.b) (z O.c) p hpos ho (mem_iInter.mp hg.1.2) hg.2 hchain).mp
    exact ⟨⟨d,hd⟩,HP⟩
  obtain ⟨e,he,u',w',hve,hue,hwe,hvu,hvw,hu'w',H'⟩:=B.boundary_ball_cover hF Q hQ hK z hz hlen hv hvo hpv
    (fun u hu w hw hvu hvw huw=>O.interior_of_inside z B.radius B.radius_pos hlen ho hvo hu hw hvu hvw huw HO) hgp
  have HP':=(C ⟨e,he⟩).inside_of_interior z (hpos _) hve hue hwe hvu hvw hu'w' H'
  have hde : d=e := by
    by_contra hne
    exact Set.disjoint_left.mp (@hdis ⟨d,hd⟩ ⟨e,he⟩ (fun hh=>hne (congrArg Subtype.val hh))) HP HP'
  subst e
  have hlenqv : dist (z q) (z v)=B.radius q+B.radius v := by
    rw [hz d hd q hqd,hz d hd v hve]
    exact B.lengths d q hqd v hve hqv
  have ht := dist_triangle (z q) p (z v)
  rw [dist_comm p (z v),hlenqv] at ht
  linarith
theorem DevelopedFaces.circle_packing (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (hthree : ∀ d,(faceVertices F d).card=3) :
    ∃ z : ℂ → ℂ,
      (∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) ∧
      (∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1)) ∧
      ∀ q,Vertex F q → ∀ v,Vertex F v → q≠v →
        B.radius q+B.radius v≤dist (z q) (z v) := by
  obtain ⟨z,C,O,hz,hlen,hpos,ho,hchain,hdis⟩:=B.univalent_triangles hF Q hQ hK hthree
  refine ⟨z,hz,hlen,?_⟩
  intro q hq v hv hqv
  by_cases hqo : q∈faceVertices F out
  · by_cases hvo : v∈faceVertices F out
    · exact (O.developed_length hqo hvo hqv z B.radius hlen).ge
    · have H:=B.disk_disjoint_of_interior hF Q hQ hK z hz hlen C O hpos ho
        (hchain ℤ) hdis hv hq hvo hqv.symm
      have HH:=(disjoint_ball_ball_iff (B.radius_pos v) (B.radius_pos q)).mp H
      simpa only [add_comm,dist_comm] using HH
  · have H:=B.disk_disjoint_of_interior hF Q hQ hK z hz hlen C O hpos ho
      (hchain ℤ) hdis hq hv hqo hqv
    exact (disjoint_ball_ball_iff (B.radius_pos q) (B.radius_pos v)).mp H
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryUniformCirclePacking ===
section
section
section
section
noncomputable section
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_circle_packing (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ M L r₀ : ℝ,1≤M ∧ 1≤L ∧ 0<r₀ ∧ ∃ N : ℕ,
    ∀ r : ℝ,0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T,∀ y∈T,x≠y → r≤dist x y) →
      (∀ x : Boundary D,∃ y∈T,dist x y≤r) →
      ∀ p : Boundary D,p∉T →
      ∃ e : ℂ → Boundary D,IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ) (H : κ → Arc ℂ),
        Pairwise (fun i j=>Compatible (H i) (H j)) ∧
        ∃ Q : Finset (ℂ × ℂ),(∀ i,range (H i)⊆⋃q∈Q,segment ℝ q.1 q.2) ∧
        (T:Set (Boundary D))⊆e '' (⋃ i,range (H i)) ∧
        (∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q})) ∧
        (∀ i,∀ t s : I,dist (e (H i t)) (e (H i s))≤M*r) ∧
        (∀ d,∀ z∈closure (face H d),∀ w∈closure (face H d),dist (e z) (e w)≤L*r) ∧
        (∀ x : Boundary D,Nat.card {i : κ | ∃ t:I,dist (e (H i t)) x<2*M*r}≤N) ∧
        (∀ v : ℂ,Nat.card {i : κ | v∈range (H i)}≤N) ∧
        (∀ d : Faces H,(faceVertices H d).card=3) ∧
        ∃ _ : Fintype (Faces H),∀ out : Faces H,
          ∃ B : DevelopedFaces H out, ∃ z : ℂ → ℂ,
            (∀ d,d≠out → ∀ q∈faceVertices H d,z q=B.chart d q) ∧
            (∀ i,dist (z (H i 0)) (z (H i 1))=B.radius (H i 0)+B.radius (H i 1)) ∧
            (∀ u,Vertex H u → ∀ v,Vertex H v → u≠v →
              B.radius u+B.radius v≤dist (z u) (z v)) := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨M,L,r₀,hM,hL,hr₀,N,hgraph⟩ := boundary_uniform_triangular_graphs D hδ φ
  refine ⟨M,L,r₀,hM,hL,hr₀,N,?_⟩
  intro r hr hrs T hsep hcover p hp
  obtain ⟨e,he,heR,κ,H,hκ,hκn,hH,⟨Q,hQ⟩,hT,hK,hE,hD,hN,htri⟩ :=
    hgraph r hr hrs T hsep hcover p hp
  let _ : Finite κ := hκ
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Nonempty κ := hκn
  have htri' (d : Faces H) : ∃ i j k : κ,i≠j ∧ j≠k ∧ k≠i ∧
      closure (face H d)=face H d∪(range (H i)∪range (H j)∪range (H k)) := by
    obtain ⟨i,j,k,hij,hjk,hki,-,hc⟩ := htri d
    exact ⟨i,j,k,hij,hjk,hki,hc⟩
  let _ : Finite (Faces H) := faces_finite H hH Q hQ
  let _ : Fintype (Faces H) := Fintype.ofFinite (Faces H)
  refine ⟨e,he,heR,κ,inferInstance,Classical.decEq κ,hκn,H,hH,Q,hQ,hT,hK,hE,hD,hN,?_,?_,inferInstance,?_⟩
  · intro v
    apply (Nat.card_le_card_of_injective (β:={i : κ | ∃ t:I,dist (e (H i t)) (e v)<2*M*r})
      (fun (i : {i : κ | v∈range (H i)})=>⟨i.val,?_⟩) (fun a b h=>Subtype.ext (congrArg (fun z : {i : κ | ∃ t:I,dist (e (H i t)) (e v)<2*M*r}=>z.val) h))).trans (hN (e v))
    obtain ⟨t,ht⟩ := i.property
    refine ⟨t,?_⟩
    rw [ht,dist_self]
    positivity
  · exact (CannonPlanarEuler.triangular_counts H hH Q hQ hK htri').1
  · intro out
    have hdata : HasIntrinsicCircleData H out := triangular_graph_radii H hH Q hQ hK htri' out
    obtain ⟨B⟩ := intrinsic_developed_faces H hH Q hQ hK out
      (CannonPlanarEuler.triangular_counts H hH Q hQ hK htri').1 hdata
    exact ⟨B,B.circle_packing hH Q hQ hK (CannonPlanarEuler.triangular_counts H hH Q hQ hK htri').1⟩
end CannonRelease
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ClosedCoverReflTrans ===
section
section
section
section
noncomputable section
namespace CannonFiniteCarrier
open Set Topology Relation
lemma closed_cover_reflTransGen {Y ι : Type*} [TopologicalSpace Y] [Finite ι]
    (K : ι → Set Y) (hK : ∀ i,IsClosed (K i)) (S : Set Y)
    (hS : IsPreconnected S) (hcover : S⊆⋃i,K i)
    (i j : ι) (hi : (S∩K i).Nonempty) (hj : (S∩K j).Nonempty) :
    ReflTransGen (fun a b=> (S∩K a∩K b).Nonempty) i j := by
  classical
  by_contra hij
  let R := fun a b=> (S∩K a∩K b).Nonempty
  let T : Set ι := {k | ReflTransGen R i k}
  let U : Set Y := ⋃ k∈T,K k
  let V : Set Y := ⋃ k∈Tᶜ,K k
  have hsplit : (⋃ k,K k)=U∪V := iSup_split K (·∈T)
  have hcU : IsClosed U := isClosed_iUnion_of_finite fun k=>isClosed_iUnion_of_finite fun _=>hK k
  have hcV : IsClosed V := isClosed_iUnion_of_finite fun k=>isClosed_iUnion_of_finite fun _=>hK k
  have hiT : i∈T := ReflTransGen.refl
  obtain ⟨a,haS,hai⟩:=hi
  obtain ⟨b,hbS,hbj⟩:=hj
  have haU : (S∩U).Nonempty := ⟨a,haS,mem_iUnion₂_of_mem hiT hai⟩
  have hbV : (S∩V).Nonempty := ⟨b,hbS,mem_iUnion₂_of_mem hij hbj⟩
  obtain ⟨x,hxS,hxU,hxV⟩:=isPreconnected_closed_iff.mp hS U V hcU hcV
    (hcover.trans hsplit.le) haU hbV
  obtain ⟨k,hk,hxk⟩:=mem_iUnion₂.mp hxU
  obtain ⟨l,hl,hxl⟩:=mem_iUnion₂.mp hxV
  exact hl (hk.tail ⟨x,⟨hxS,hxk⟩,hxl⟩)
theorem connected_carrier {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] (A : ι → Set X) (K : ι → Set Y)
    (hA : ∀ i,IsPreconnected (A i)) (hK : ∀ i,IsClosed (K i))
    (S : Set Y) (hS : IsPreconnected S) (hcover : S⊆⋃i,K i)
    (hmeet : ∀ i j,(S∩K i∩K j).Nonempty → (A i∩A j).Nonempty) :
    IsPreconnected (⋃ (i : {i : ι // (S∩K i).Nonempty}),A i.val) := by
  classical
  apply IsPreconnected.iUnion_of_reflTransGen (s:=fun i : {i : ι // (S∩K i).Nonempty}=>A i.val) (fun i=>hA i.val)
  intro i j
  have hreach := closed_cover_reflTransGen (fun i : {i : ι // (S∩K i).Nonempty}=>K i.val)
    (fun i=>hK i.val) S hS (by
      intro y hy
      obtain ⟨k,hk⟩:=mem_iUnion.mp (hcover hy)
      exact mem_iUnion.mpr ⟨⟨k,⟨y,hy,hk⟩⟩,hk⟩) i j i.property j.property
  exact ReflTransGen.mono (r:=fun a b : {i : ι // (S∩K i).Nonempty}=>(S∩K a.val∩K b.val).Nonempty)
    (fun a b hab=>hmeet a.val b.val hab) i j hreach
lemma preimage_subset_carrier {X Y ι : Type*} (A : ι → Set X) (K : ι → Set Y)
    (f : X → Y) (hcover : ∀ x,∃ i,x∈A i) (hf : ∀ i,MapsTo f (A i) (K i)) (S : Set Y) :
    f ⁻¹' S⊆⋃(i : {i : ι // (S∩K i).Nonempty}),A i.val := by
  intro x hx
  obtain ⟨i,hi⟩:=hcover x
  exact mem_iUnion.mpr ⟨⟨i,⟨f x,hx,hf i hi⟩⟩,hi⟩
lemma path_in_open_enlargement {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {A U : Set X} (hA : IsPreconnected A)
    (hU : IsOpen U) (hAU : A⊆U) {x y : X} (hx : x∈A) (hy : y∈A) :
    ∃ γ : Path x y,∀ t,γ t∈U := by
  have hsub := hA.subset_connectedComponentIn hx hAU
  have hc : IsConnected (connectedComponentIn U x) :=
    isConnected_connectedComponentIn_iff.mpr (hAU hx)
  have hp := hU.connectedComponentIn.isConnected_iff_isPathConnected.mp hc
  have hj := hp.joinedIn x (hsub hx) y (hsub hy)
  exact ⟨hj.somePath,fun t=>connectedComponentIn_subset U x (hj.somePath_mem t)⟩
end CannonFiniteCarrier
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.GraphEdgeValueCompatible ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology unitInterval
variable {ι : Type*} [Finite ι]
omit [Finite ι] in
lemma graph_edge_value_compatible (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j)) (z : ℂ → ℂ)
    {i j : ι} {s t : I} (hh : F i s=F j t) :
    Path.segment (z (F i 0)) (z (F i 1)) s =
      Path.segment (z (F j 0)) (z (F j 1)) t := by
  by_cases hij : i=j
  · subst j
    exact congrArg (Path.segment (z (F i 0)) (z (F i 1))) ((F i).injective hh)
  · obtain ⟨hs,ht⟩ := (hF hij).1 s t hh
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
    · exact (Path.source _).trans ((congrArg z hh).trans (Path.source _).symm)
    · exact (Path.source _).trans ((congrArg z hh).trans (Path.target _).symm)
    · exact (Path.target _).trans ((congrArg z hh).trans (Path.source _).symm)
    · exact (Path.target _).trans ((congrArg z hh).trans (Path.target _).symm)
theorem compact_quotient_descent {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [CompactSpace A] [T2Space B]
    (q : A → B) (hq : Function.Surjective q) (hqc : Continuous q)
    (b : A → C) (hb : Continuous b) (he : ∀ x y,q x=q y → b x=b y) :
    ∃ g : ContinuousMap B C,∀ x,g (q x)=b x := by
  let g : B → C := fun x=>b (Function.surjInv hq x)
  have hgb (a : A) : g (q a)=b a := he _ _ (Function.surjInv_eq hq (q a))
  have hquot : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hq hqc
  refine ⟨⟨g,hquot.continuous_iff.mpr ?_⟩,hgb⟩
  have heq : g ∘ q=b := funext hgb
  rw [heq]
  exact hb
theorem realize_graph (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j)) (z : ℂ → ℂ) :
    ∃ g : C((⋃ i,range (F i) : Set ℂ),ℂ),
      ∀ i t,g ⟨F i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩⟩=
        Path.segment (z (F i 0)) (z (F i 1)) t := by
  classical
  let S : Set ℂ := ⋃ i,range (F i)
  let q : (Σ _ : ι,I) → S := fun p=>⟨F p.1 p.2,mem_iUnion.mpr ⟨p.1,mem_range_self p.2⟩⟩
  have hq : Function.Surjective q := by
    rintro ⟨x,hx⟩
    obtain ⟨i,t,ht⟩:=mem_iUnion.mp hx
    exact ⟨⟨i,t⟩,Subtype.ext ht⟩
  have hqc : Continuous q := by
    apply Continuous.subtype_mk
    exact continuous_sigma_iff.mpr (fun i=>(F i).continuous)
  let b : (Σ _ : ι,I) → ℂ := fun p=>Path.segment (z (F p.1 0)) (z (F p.1 1)) p.2
  have hb : Continuous b := by
    apply continuous_sigma_iff.mpr
    intro i
    exact (Path.segment (z (F i 0)) (z (F i 1))).continuous
  have hbq : ∀ p r,q p=q r → b p=b r := by
    rintro ⟨i,s⟩ ⟨j,t⟩ he
    have hh : F i s=F j t := congrArg Subtype.val he
    change Path.segment (z (F i 0)) (z (F i 1)) s =
      Path.segment (z (F j 0)) (z (F j 1)) t
    exact graph_edge_value_compatible F hF z hh
  obtain ⟨g,hg⟩:=compact_quotient_descent q hq hqc b hb hbq
  exact ⟨g,fun i t=>hg ⟨i,t⟩⟩
theorem extend_graph (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j)) (z : ℂ → ℂ) :
    ∃ g : C(ℂ,ℂ),∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t := by
  obtain ⟨f,hf⟩:=realize_graph F hF z
  have hK : IsClosed (⋃ i,range (F i) : Set ℂ) :=
    isClosed_iUnion_of_finite (fun i=>(F i).compact_range.isClosed)
  let fr : C((⋃ i,range (F i) : Set ℂ),ℝ) := ⟨fun x=>(f x).re,Complex.continuous_re.comp f.continuous⟩
  let fi : C((⋃ i,range (F i) : Set ℂ),ℝ) := ⟨fun x=>(f x).im,Complex.continuous_im.comp f.continuous⟩
  obtain ⟨gr,hgr⟩:=fr.exists_extension' hK.isClosedEmbedding_subtypeVal
  obtain ⟨gi,hgi⟩:=fi.exists_extension' hK.isClosedEmbedding_subtypeVal
  refine ⟨⟨fun x=>⟨gr x,gi x⟩,by
    exact Complex.equivRealProdCLM.symm.continuous.comp (gr.continuous.prodMk gi.continuous)⟩,?_⟩
  intro i t
  have hr := congrFun hgr ⟨F i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩⟩
  have hi := congrFun hgi ⟨F i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩⟩
  apply Complex.ext
  · exact hr.trans (congrArg Complex.re (hf i t))
  · exact hi.trans (congrArg Complex.im (hf i t))
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.Retraction ===
section
section
section
section
noncomputable section
namespace CannonConvexRetraction
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem exists_retraction (K : Set E) (hne : K.Nonempty) (hc : IsClosed K)
    (hconv : Convex ℝ K) :
    ∃ P : E → E,LipschitzWith 1 P ∧ (∀ x,P x∈K) ∧ ∀ x∈K,P x=x := by
  have hex (x : E) := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hconv x
  choose P hP hmin using hex
  have hinner (x w : E) (hw : w∈K) : ⟪x-P x,w-P x⟫_ℝ≤0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hP x)).mp (hmin x) w hw
  have hdist (x y : E) : dist (P x) (P y)≤dist x y := by
    have hx := hinner x (P y) (hP y)
    have hy := hinner y (P x) (hP x)
    have hh : ‖P x-P y‖^2≤⟪x-y,P x-P y⟫_ℝ := by
      rw [←real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right] at hx hy ⊢
      have hs := real_inner_comm (P x) (P y)
      linarith
    have hcs := real_inner_le_norm (x-y) (P x-P y)
    rw [dist_eq_norm,dist_eq_norm]
    by_cases hz : ‖P x-P y‖=0
    · rw [hz]; exact norm_nonneg _
    · have hp : 0<‖P x-P y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  refine ⟨P,LipschitzWith.of_dist_le_mul (by simpa using hdist),hP,?_⟩
  intro x hx
  have H := hinner x x hx
  rw [real_inner_self_eq_norm_sq] at H
  have hzero : ‖x-P x‖=0 := by nlinarith [norm_nonneg (x-P x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
end CannonConvexRetraction
end
end
section
noncomputable section
namespace CannonFiniteClosedGluing
open Set
variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite D]
theorem exists_gluing (C : D → Set X) (hC : ∀ d,IsClosed (C d))
    (hcover : ∀ x,∃ d,x∈C d) (f : D → ContinuousMap X Y)
    (hcompat : ∀ d e x,x∈C d → x∈C e → f d x=f e x) :
    ∃ g : ContinuousMap X Y,∀ d x,x∈C d → g x=f d x := by
  choose ind hind using hcover
  let g : X → Y := fun x=>f (ind x) x
  have heq (d : D) (x : X) (hx : x∈C d) : g x=f d x :=
    hcompat (ind x) d x (hind x) hx
  have hcont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro S hS
    have hpre : g ⁻¹' S=⋃ d,C d∩(f d) ⁻¹' S := by
      ext x
      simp only [mem_preimage,mem_iUnion,mem_inter_iff]
      constructor
      · intro hx
        exact ⟨ind x,hind x,hx⟩
      · rintro ⟨d,hd,hx⟩
        rwa [heq d x hd]
    rw [hpre]
    exact isClosed_iUnion_of_finite fun d=>(hC d).inter (hS.preimage (f d).continuous)
  exact ⟨⟨g,hcont⟩,heq⟩
end CannonFiniteClosedGluing
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FaceHull ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
variable {ι : Type*} [Fintype ι]
public def faceHull (F : ι → Arc ℂ) (z : ℂ → ℂ) (d : Faces F) : Set ℂ :=
  convexHull ℝ (z '' (faceVertices F d : Set ℂ))
lemma graph_extension_hull [DecidableEq ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (z : ℂ → ℂ) (g : C(ℂ,ℂ))
    (hg : ∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t)
    (d : Faces F) {x : ℂ} (hx : x∈closure (face F d)) (hgraph : x∈⋃i,range (F i)) :
    g x∈faceHull F z d := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hcl := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d
  change closure (face F d)=face F d∪_ at hcl
  rw [hcl] at hx
  have hxE : x∈⋃i∈regionEdges F ConnectedComponents.mk d,range (F i) := by
    rcases hx with hx|hx
    · exact (hx.1 hgraph).elim
    · exact hx
  obtain ⟨i,hi,t,rfl⟩ := mem_iUnion₂.mp hxE
  have ends : F i 0∈faceVertices F d ∧ F i 1∈faceVertices F d := by
    exact ⟨(mem_faceVertices F _ _).mpr ⟨⟨i,Or.inl rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨0,rfl⟩⟩,
      (mem_faceVertices F _ _).mpr ⟨⟨i,Or.inr rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨1,rfl⟩⟩⟩
  rw [hg]
  have h0 : z (F i 0)∈faceHull F z d :=
    subset_convexHull ℝ (z '' (faceVertices F d : Set ℂ)) ⟨F i 0,ends.1,rfl⟩
  have h1 : z (F i 1)∈faceHull F z d :=
    subset_convexHull ℝ (z '' (faceVertices F d : Set ℂ)) ⟨F i 1,ends.2,rfl⟩
  exact (convex_convexHull ℝ (z '' (faceVertices F d : Set ℂ))).segment_subset h0 h1
    (by rw [←Path.range_segment]; exact mem_range_self t)
theorem exists_facewise_convex_realization [DecidableEq ι] [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) (z : ℂ → ℂ) :
    ∃ g : C(ℂ,ℂ),
      (∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t) ∧
      ∀ d : Faces F,MapsTo g (closure (face F d)) (faceHull F z d) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  obtain ⟨g,hg⟩:=extend_graph F hF z
  have hnon (d : Faces F) : (faceHull F z d).Nonempty :=
    ((hcorner d).to_set.image z).mono (subset_convexHull ℝ _)
  have hclosed (d : Faces F) : IsClosed (faceHull F z d) :=
    (((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ).isClosed
  have hproj (d : Faces F) := CannonConvexRetraction.exists_retraction
    (faceHull F z d) (hnon d) (hclosed d) (convex_convexHull ℝ _)
  choose P hLip hP hfix using hproj
  let f (d : Faces F) : C(ℂ,ℂ) := ⟨fun x=>P d (g x),(hLip d).continuous.comp g.continuous⟩
  have hf (d : Faces F) (x : ℂ) (hx : x∈closure (face F d)) (hxK : x∈⋃i,range (F i)) :
      f d x=g x := hfix d (g x) (graph_extension_hull F hF Q hQ z g hg d hx hxK)
  obtain ⟨f₀,hf₀⟩:=CannonFiniteClosedGluing.exists_gluing
    (fun d : Faces F=>closure (face F d)) (fun _=>isClosed_closure)
    (facial_closures_cover F hF Q hQ) f (by
      intro d e x hxd hxe
      by_cases hde : d=e
      · rw [hde]
      have hxK : x∈⋃i,range (F i) := by
        by_contra hxK
        let c : Faces F := ConnectedComponents.mk ⟨x,hxK⟩
        have hc : x∈face F c := ⟨hxK,rfl⟩
        exact hde ((same_face_of_mem_closure F hc hxd).symm.trans (same_face_of_mem_closure F hc hxe))
      exact (hf d x hxd hxK).trans (hf e x hxe hxK).symm)
  refine ⟨f₀,?_,?_⟩
  · intro i t
    obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ (F i t)
    exact (hf₀ d _ hd).trans ((hf d _ hd (mem_iUnion.mpr ⟨i,mem_range_self t⟩)).trans (hg i t))
  · intro d x hx
    rw [hf₀ d x hx]
    exact hP d (g x)
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Uniformization.LocalCompactSurjection ===
section
section
section
section
noncomputable section
namespace CannonLocalRealization
open Set Metric Topology
theorem exists_local_compact_surjection (K U : Set ℂ) (hK : IsCompact K)
    (hU : IsOpen U) (hn : U.Nonempty) (g : C(ℂ,ℂ)) :
    ∃ f : C(ℂ,ℂ),EqOn f g Uᶜ ∧
      ∃ W : Set ℂ,IsCompact W ∧ W⊆U ∧ K⊆f '' W := by
  obtain ⟨x₀,hx₀⟩:=hn
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨R,hR,hbound⟩:=hK.isBounded.exists_pos_norm_le
  let s : ℝ := r/(2*R)
  have hs : 0<s := by dsimp [s]; positivity
  have hsR : s*R=r/2 := by dsimp [s]; field_simp
  let E : ℂ → ℂ := fun y=>x₀+s • y
  have he : Continuous E := continuous_const.add (continuous_id.const_smul s)
  have hEU : E '' K⊆U := by
    rintro _ ⟨y,hy,rfl⟩
    apply hball
    rw [mem_ball,dist_eq_norm]
    change ‖x₀+s • y-x₀‖<r
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hbound y hy) hs.le).trans_lt (by rw [hsR]; linarith)
  obtain ⟨ψ,hψ,_,hψU,_⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen (hK.image he) hU hEU
  let A : ℂ → ℂ := fun x=>(s⁻¹:ℝ) • (x-x₀)
  have hA : Continuous A := (continuous_id.sub continuous_const).const_smul (s⁻¹ : ℝ)
  let f : C(ℂ,ℂ) := ⟨fun x=>(ψ x) • A x + (1-ψ x) • g x,
    (ψ.continuous.smul hA).add ((continuous_const.sub ψ.continuous).smul g.continuous)⟩
  refine ⟨f,?_,?_⟩
  · intro x hx
    have hz : ψ x=0 := by
      by_contra hn
      exact hx (hψU (subset_closure hn))
    change (ψ x) • A x + (1-ψ x) • g x=g x
    simp [hz]
  · refine ⟨E '' K,hK.image he,hEU,?_⟩
    intro y hy
    refine ⟨E y,mem_image_of_mem E hy,?_⟩
    have h1 : ψ (E y)=1 := hψ (mem_image_of_mem E hy)
    change (ψ (E y)) • A (E y) + (1-ψ (E y)) • g (E y)=y
    simp only [h1,one_smul,sub_self,zero_smul,add_zero]
    change (s⁻¹:ℝ) • (x₀+s • y-x₀)=y
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
theorem exists_local_surjection (K U : Set ℂ) (hK : IsCompact K)
    (hU : IsOpen U) (hn : U.Nonempty) (g : C(ℂ,ℂ)) :
    ∃ f : C(ℂ,ℂ),EqOn f g Uᶜ ∧ K⊆f '' U := by
  obtain ⟨f,hf,W,_,hWU,hW⟩:=exists_local_compact_surjection K U hK hU hn g
  exact ⟨f,hf,hW.trans (image_mono hWU)⟩
end CannonLocalRealization
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FacewiseCompactSurjectiveRealization ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_facewise_compact_surjective_realization (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) (z : ℂ → ℂ) :
    ∃ g : C(ℂ,ℂ),
      (∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t) ∧
      ∀ d : Faces F,MapsTo g (closure (face F d)) (faceHull F z d) ∧
        ∃ W : Set ℂ,IsCompact W ∧ W⊆face F d ∧ faceHull F z d⊆g '' W := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  obtain ⟨g,hg⟩:=extend_graph F hF z
  have hnon (d : Faces F) : (faceHull F z d).Nonempty :=
    ((hcorner d).to_set.image z).mono (subset_convexHull ℝ _)
  have hclosed (d : Faces F) : IsClosed (faceHull F z d) :=
    (((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ).isClosed
  have hproj (d : Faces F) := CannonConvexRetraction.exists_retraction
    (faceHull F z d) (hnon d) (hclosed d) (convex_convexHull ℝ _)
  choose P hLip hP hfix using hproj
  have hlocal (d : Faces F) := CannonLocalRealization.exists_local_compact_surjection
    (faceHull F z d) (face F d) (((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ)
    (face_open F d) (face_nonempty F d) g
  choose gd hgd W hW hWU honto using hlocal
  let f (d : Faces F) : C(ℂ,ℂ) := ⟨fun x=>P d (gd d x),(hLip d).continuous.comp (gd d).continuous⟩
  have hf (d : Faces F) (x : ℂ) (hx : x∈closure (face F d)) (hxK : x∈⋃i,range (F i)) :
      f d x=g x := by
    have hnot : x∈(face F d)ᶜ := fun H=>H.1 hxK
    change P d (gd d x)=g x
    rw [hgd d hnot]
    exact hfix d (g x) (graph_extension_hull F hF Q hQ z g hg d hx hxK)
  obtain ⟨f₀,hf₀⟩:=CannonFiniteClosedGluing.exists_gluing
    (fun d : Faces F=>closure (face F d)) (fun _=>isClosed_closure)
    (facial_closures_cover F hF Q hQ) f (by
      intro d e x hxd hxe
      by_cases hde : d=e
      · rw [hde]
      have hxK : x∈⋃i,range (F i) := by
        by_contra hxK
        let c : Faces F := ConnectedComponents.mk ⟨x,hxK⟩
        have hc : x∈face F c := ⟨hxK,rfl⟩
        exact hde ((same_face_of_mem_closure F hc hxd).symm.trans (same_face_of_mem_closure F hc hxe))
      exact (hf d x hxd hxK).trans (hf e x hxe hxK).symm)
  refine ⟨f₀,?_,?_⟩
  · intro i t
    obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ (F i t)
    exact (hf₀ d _ hd).trans ((hf d _ hd (mem_iUnion.mpr ⟨i,mem_range_self t⟩)).trans (hg i t))
  · intro d
    constructor
    · intro x hx
      rw [hf₀ d x hx]
      exact hP d (gd d x)
    · refine ⟨W d,hW d,hWU d,?_⟩
      intro y hy
      obtain ⟨x,hx,hxy⟩:=honto d hy
      refine ⟨x,hx,?_⟩
      rw [hf₀ d x (subset_closure (hWU d hx))]
      change P d (gd d x)=y
      rw [hxy]
      exact hfix d y hy
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.ExteriorConnected ===
section
section
section
section
noncomputable section
namespace CannonPlaneExterior
open Set Metric Topology
lemma exterior_connected {R : ℝ} (hR : 0≤R) :
    IsConnected {z : ℂ | R<‖z‖} := by
  have hs := isConnected_sphere (E:=ℂ) (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ)
    (by norm_num : 0≤(1:ℝ))
  have ht : IsConnected (Ioi R) := isConnected_Ioi
  have hc := (hs.prod ht).image (fun p : ℂ×ℝ => p.2 • p.1) (by fun_prop)
  have he : (fun p : ℂ×ℝ => p.2 • p.1) '' (sphere (0:ℂ) 1 ×ˢ Ioi R)=
      {z : ℂ | R<‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
      have hu' : ‖u‖=1 := by simpa [mem_sphere,dist_zero_right] using hu
      change R<‖t • u‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hR.trans ht.le),hu',mul_one]
      exact ht
    · intro hz
      have hn : 0<‖z‖ := hR.trans_lt hz
      refine ⟨(‖z‖⁻¹ • z,‖z‖),⟨?_,hz⟩,?_⟩
      · simp [hn.ne']
      · simp [hn.ne']
  rwa [he] at hc
end CannonPlaneExterior
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.CompactifiedFace ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence CannonPlanarEuler
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem outer_face_compact_others (F : ι → Arc ℂ) :
    ∃ out : Faces F,∀ d : Faces F,d≠out → IsCompact (closure (face F d)) := by
  have hK : IsCompact (⋃ i,range (F i)) := isCompact_iUnion fun i=>(F i).compact_range
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_ball_lt 0 (0:ℂ)
  let E := {z : ℂ | R<‖z‖}
  have hE := CannonPlaneExterior.exterior_connected hR.le
  have hEK : E⊆(⋃ i,range (F i))ᶜ := by
    intro z hz hKz
    have hb := hKR hKz
    rw [mem_ball,dist_zero_right] at hb
    exact (lt_asymm hz hb)
  obtain ⟨x,hx⟩ := hE.nonempty
  let out : Faces F := ConnectedComponents.mk ⟨x,hEK hx⟩
  have hEf : E⊆face F out := by
    change E⊆region _ ConnectedComponents.mk _
    rw [component_region_eq]
    exact hE.isPreconnected.subset_connectedComponentIn hx hEK
  refine ⟨out,?_⟩
  intro d hd
  have hsub : face F d⊆closedBall (0:ℂ) R := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra hh
    have ho := hEf (lt_of_not_ge hh)
    exact hd (hz.2.symm.trans ho.2)
  exact (isCompact_closedBall (0:ℂ) R).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)
variable {X : Type*} [TopologicalSpace X] [T2Space X]
public def compactifiedFace (F : ι → Arc ℂ) (e : ℂ → X) (d : Faces F) : Set X :=
  closure (e '' face F d)
theorem compactified_face_interiors_cover [DecidableEq ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j=>Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃q∈Q,segment ℝ q.1 q.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty)
    (e : ℂ → X) (he : IsOpenEmbedding e) (p : X) (heR : range e={p}ᶜ)
    (hdense : DenseRange e) :
    (∀ x : X,∃ d : Faces F,x∈compactifiedFace F e d) ∧
    ∀ x : X,∃ v∈vertices F Finset.univ,
      x∈interior (⋃ d : Faces F,⋃ (_ : v∈faceVertices F d),compactifiedFace F e d) := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  have hcover : ∀ x : X,∃ d : Faces F,x∈compactifiedFace F e d := by
    have hclosed : IsClosed (⋃ d : Faces F,compactifiedFace F e d) :=
      isClosed_iUnion_of_finite fun _=>isClosed_closure
    have hsub : range e⊆⋃d : Faces F,compactifiedFace F e d := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ z
      exact mem_iUnion.mpr ⟨d,image_closure_subset_closure_image he.continuous ⟨z,hd,rfl⟩⟩
    intro x
    exact mem_iUnion.mp ((closure_minimal hsub hclosed) (hdense x))
  refine ⟨hcover,?_⟩
  obtain ⟨out,hout⟩ := outer_face_compact_others F
  have hp (d : Faces F) (hd : p∈compactifiedFace F e d) : d=out := by
    by_contra hn
    have hsub : compactifiedFace F e d⊆e '' closure (face F d) :=
      closure_minimal (image_mono subset_closure) (((hout d hn).image he.continuous).isClosed)
    have hpr : p∈range e := image_subset_range e _ (hsub hd)
    rw [heR] at hpr
    exact hpr (mem_singleton p)
  intro x
  by_cases hxp : x=p
  · subst x
    obtain ⟨v,hv⟩ := hcorner out
    have hvV := ((mem_faceVertices F out v).mp hv).1
    obtain ⟨i,hi⟩ := hvV
    refine ⟨v,(mem_vertices F Finset.univ v).mpr ⟨i,Finset.mem_univ _,hi⟩,?_⟩
    apply CannonFacialStars.interior_union_at _ (fun _=>isClosed_closure) hcover
    intro d hd
    exact (hp d hd).symm ▸ hv
  · have hxr : x∈range e := by rw [heR]; exact hxp
    obtain ⟨z,rfl⟩ := hxr
    obtain ⟨v,hv,hvd⟩ := common_vertex_at F hF Q hQ hcorner z
    refine ⟨v,hv,?_⟩
    apply CannonFacialStars.interior_union_at _ (fun _=>isClosed_closure) hcover
    intro d hd
    apply hvd d
    rw [he.isEmbedding.closure_eq_preimage_closure_image]
    exact hd
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_eventually_constant_facewise_realization (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) (z : ℂ → ℂ)
    (out : Faces F) (hout : ∀ d : Faces F,d≠out → IsCompact (closure (face F d)))
    (q : ℂ) (hq : q∈faceHull F z out) :
    ∃ g : C(ℂ,ℂ),∃ K : Set ℂ,IsCompact K ∧
      (∀ x,x∉K → g x=q) ∧
      (∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t) ∧
      ∀ d : Faces F,MapsTo g (closure (face F d)) (faceHull F z d) ∧ faceHull F z d⊆g '' face F d := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  obtain ⟨g,hg,hgD⟩:=exists_facewise_compact_surjective_realization F hF Q hQ hcorner z
  choose W hW hWU honto using fun d=>(hgD d).2
  let A : Set ℂ := (⋃ i,range (F i)) ∪ (⋃ d : Faces F,W d) ∪
    (⋃ d : {d : Faces F // d≠out},closure (face F d.val))
  have hA : IsCompact A := ((isCompact_iUnion fun i=>(F i).compact_range).union
    (isCompact_iUnion hW)).union (isCompact_iUnion fun d=>hout d.val d.property)
  obtain ⟨ψ,hψ,hψK,_,hψV⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen hA isOpen_univ (subset_univ _)
  let f : C(ℂ,ℂ) := ⟨fun x=>(ψ x) • g x+(1-ψ x) • q,
    (ψ.continuous.smul g.continuous).add ((continuous_const.sub ψ.continuous).smul continuous_const)⟩
  have hfA {x : ℂ} (hx : x∈A) : f x=g x := by
    change (ψ x) • g x+(1-ψ x) • q=g x
    simp [hψ hx]
  refine ⟨f,tsupport ψ,hψK,?_,?_,?_⟩
  · intro x hx
    have hz : ψ x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    change (ψ x) • g x+(1-ψ x) • q=q
    simp [hz]
  · intro i t
    exact (hfA (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_range_self t⟩)))).trans (hg i t)
  · intro d
    constructor
    · intro x hx
      by_cases hd : d=out
      · subst d
        exact (convex_convexHull ℝ _) ((hgD out).1 hx) hq (hψV x).1
          (sub_nonneg.mpr (hψV x).2) (by ring)
      · rw [hfA (Or.inr (mem_iUnion.mpr ⟨⟨d,hd⟩,hx⟩))]
        exact (hgD d).1 hx
    · intro y hy
      obtain ⟨x,hx,hxy⟩:=honto d hy
      exact ⟨x,hWU d hx,(hfA (Or.inl (Or.inr (mem_iUnion.mpr ⟨d,hx⟩)))).trans hxy⟩
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.ClosedInside ===
section
section
section
section
noncomputable section
namespace CannonTriangleWinding
open Set Metric Topology
lemma area_combo (a b x y : ℂ) (s t : ℝ) (hst : s+t=1) :
    area a b (s • x+t • y)=s*area a b x+t*area a b y := by
  have ht : t=1-s := by linarith
  subst t
  simp only [area,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring
public def ClosedInside (a b c p : ℂ) : Prop := 0≤area a b p ∧ 0≤area b c p ∧ 0≤area c a p
lemma closedInside_convex (a b c : ℂ) : Convex ℝ {p | ClosedInside a b c p} := by
  intro x hx y hy s t hs ht hst
  change 0≤area a b (s • x+t • y) ∧ 0≤area b c (s • x+t • y) ∧ 0≤area c a (s • x+t • y)
  rw [area_combo _ _ _ _ _ _ hst,area_combo _ _ _ _ _ _ hst,area_combo _ _ _ _ _ _ hst]
  exact ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1),
    add_nonneg (mul_nonneg hs hx.2.1) (mul_nonneg ht hy.2.1),
    add_nonneg (mul_nonneg hs hx.2.2) (mul_nonneg ht hy.2.2)⟩
lemma area_barycentric (a b c p : ℂ) (h : area a b c≠0) :
    (area b c p/area a b c) • a+(area c a p/area a b c) • b+(area a b p/area a b c) • c=p := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  · field_simp
    simp only [area]
    ring
  · field_simp
    simp only [area]
    ring
lemma convexHull_eq_closedInside {a b c : ℂ} (h : 0<area a b c) :
    convexHull ℝ ({a,b,c}:Set ℂ)={p | ClosedInside a b c p} := by
  apply Subset.antisymm
  · apply convexHull_min _ (closedInside_convex a b c)
    have az (x y : ℂ) : area x y x=0 := by simp [area]
    have bz (x y : ℂ) : area x y y=0 := by unfold area; ring
    have ha : ClosedInside a b c a := ⟨by rw [az],by rw [area_cyclic]; exact h.le,by rw [bz]⟩
    have hb : ClosedInside a b c b := ⟨by rw [bz],by rw [az],by rw [area_cyclic,area_cyclic]; exact h.le⟩
    have hc : ClosedInside a b c c := ⟨h.le,by rw [bz],by rw [az]⟩
    rintro p (rfl|rfl|rfl) <;> assumption
  · intro p hp
    let w : Fin 3 → ℝ := ![area b c p/area a b c,area c a p/area a b c,area a b p/area a b c]
    let v : Fin 3 → ℂ := ![a,b,c]
    apply mem_convexHull_of_exists_fintype w v
    · intro i
      fin_cases i
      · exact div_nonneg hp.2.1 h.le
      · exact div_nonneg hp.2.2 h.le
      · exact div_nonneg hp.1 h.le
    · simp only [w,Fin.sum_univ_three]
      change area b c p/area a b c+area c a p/area a b c+area a b p/area a b c=1
      rw [←add_div,←add_div]
      have hs := area_sum a b c p
      convert div_self h.ne' using 1
      congr 1
      linarith
    · intro i
      fin_cases i <;> simp [v]
    · simp only [w,v,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      exact area_barycentric a b c p h.ne'
lemma convexHull_interior_nonempty {a b c : ℂ} (h : 0<area a b c) :
    (interior (convexHull ℝ ({a,b,c}:Set ℂ))).Nonempty := by
  have hsub : {p | Inside a b c p}⊆convexHull ℝ ({a,b,c}:Set ℂ) := by
    rw [convexHull_eq_closedInside h]
    exact fun p hp=>⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
  have hmean (x y z : ℂ) : area x y ((3:ℝ)⁻¹ • (x+y+z))=area x y z/3 := by
    simp only [area,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hcent : Inside a b c ((3:ℝ)⁻¹ • (a+b+c)) := by
    constructor
    · rw [hmean]; positivity
    constructor
    · have he : a+b+c=b+c+a := by ring
      rw [he,hmean,area_cyclic]
      positivity
    · have he : a+b+c=c+a+b := by ring
      rw [he,hmean,area_cyclic,area_cyclic]
      positivity
  exact ⟨_,(interior_mono hsub) (by rw [(inside_open a b c).interior_eq]; exact hcent)⟩
lemma area_isOpenMap {a b c : ℂ} (h : 0<area a b c) : IsOpenMap (area a b) := by
  let L : ℂ →L[ℝ] ℝ := (b.re-a.re) • Complex.imCLM-(b.im-a.im) • Complex.reCLM
  have hL : Function.Surjective L := by
    intro y
    refine ⟨(y / area a b c) • (c-a),?_⟩
    rw [map_smul]
    have he : L (c-a)=area a b c := by simp [L,area]
    rw [he,smul_eq_mul,div_mul_cancel₀ _ h.ne']
  have he : area a b=fun p=>L (p-a) := by
    funext p
    simp [L,area]
  rw [he]
  exact (L.isOpenMap hL).comp (Homeomorph.subRight a).isOpenMap
lemma area_continuous (a b : ℂ) : Continuous (area a b) := by
  unfold area
  fun_prop
lemma convexHull_interior {a b c : ℂ} (h : 0<area a b c) :
    interior (convexHull ℝ ({a,b,c}:Set ℂ))={p | Inside a b c p} := by
  have h1 := (area_isOpenMap h).preimage_interior_eq_interior_preimage (area_continuous a b) (Ici 0)
  have hb : 0<area b c a := by simpa only [area_cyclic] using h
  have hc : 0<area c a b := by simpa only [area_cyclic] using h
  have h2 := (area_isOpenMap hb).preimage_interior_eq_interior_preimage (area_continuous b c) (Ici 0)
  have h3 := (area_isOpenMap hc).preimage_interior_eq_interior_preimage (area_continuous c a) (Ici 0)
  rw [interior_Ici] at h1 h2 h3
  rw [convexHull_eq_closedInside h]
  change interior ((area a b ⁻¹' Ici 0)∩((area b c ⁻¹' Ici 0)∩(area c a ⁻¹' Ici 0)))=_
  rw [interior_inter,interior_inter,←h1,←h2,←h3]
  ext p
  simp only [mem_inter_iff,mem_preimage,mem_Ioi,mem_ofPred_eq,Inside]
lemma convexHull_closure_inside {a b c : ℂ} (h : 0<area a b c) :
    closure {p | Inside a b c p}=convexHull ℝ ({a,b,c}:Set ℂ) := by
  rw [←convexHull_interior h]
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior (convexHull_interior_nonempty h)]
  have hc : IsClosed (convexHull ℝ ({a,b,c}:Set ℂ)) := by
    rw [convexHull_eq_closedInside h]
    exact (isClosed_le continuous_const (area_continuous a b)).inter
      ((isClosed_le continuous_const (area_continuous b c)).inter
        (isClosed_le continuous_const (area_continuous c a)))
  exact hc.closure_eq
lemma segment_subset_frontier {a b c : ℂ} (h : 0<area a b c) :
    segment ℝ a b⊆frontier (convexHull ℝ ({a,b,c}:Set ℂ)) := by
  intro p hp
  change p∈closure (convexHull ℝ ({a,b,c}:Set ℂ)) ∧ p∉interior (convexHull ℝ ({a,b,c}:Set ℂ))
  refine ⟨subset_closure ((convex_convexHull ℝ ({a,b,c}:Set ℂ)).segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp),?_⟩
  rw [convexHull_interior h]
  obtain ⟨s,t,hs,ht,hst,rfl⟩:=hp
  change ¬ Inside a b c (s • a+t • b)
  have hz : area a b (s • a+t • b)=0 := by
    rw [area_combo _ _ _ _ _ _ hst]
    unfold area
    ring
  exact fun hh=>by have := hh.1; rw [hz] at this; linarith
lemma vertices_segment_frontier {a b c x y : ℂ} (h : 0<area a b c)
    (hx : x∈({a,b,c}:Set ℂ)) (hy : y∈({a,b,c}:Set ℂ)) :
    segment ℝ x y⊆frontier (convexHull ℝ ({a,b,c}:Set ℂ)) := by
  intro p hp
  change p∈closure (convexHull ℝ ({a,b,c}:Set ℂ)) ∧ p∉interior (convexHull ℝ ({a,b,c}:Set ℂ))
  refine ⟨subset_closure ((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy) hp),?_⟩
  rw [convexHull_interior h]
  obtain ⟨s,t,hs,ht,hst,rfl⟩:=hp
  have hz : area a b (s • x+t • y)=0 ∨ area b c (s • x+t • y)=0 ∨ area c a (s • x+t • y)=0 := by
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      simp only [area_combo _ _ _ _ _ _ hst] <;> unfold area <;> ring_nf <;> tauto
  intro hh
  rcases hz with hz|hz|hz
  · have := hh.1; rw [hz] at this; linarith
  · have := hh.2.1; rw [hz] at this; linarith
  · have := hh.2.2; rw [hz] at this; linarith
end CannonTriangleWinding
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence CannonTriangleWinding
open scoped OnePoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} {d : Faces F}
omit [DecidableEq ι] [Nonempty ι] in
lemma FacialCycle.hull_eq (C : FacialCycle F d) (z : ℂ → ℂ) :
    faceHull F z d=convexHull ℝ ({z C.a,z C.b,z C.c}:Set ℂ) := by
  unfold faceHull
  rw [C.vertices]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton]
omit [DecidableEq ι] [Nonempty ι] in
lemma graph_extension_frontier (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (z : ℂ → ℂ) (g : C(ℂ,ℂ))
    (hg : ∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t)
    (d : Faces F) (C : FacialCycle F d) (hp : 0<area (z C.a) (z C.b) (z C.c))
    {x : ℂ} (hx : x∈closure (face F d)) (hxK : x∈⋃i,range (F i)) :
    g x∈frontier (faceHull F z d) := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hcl := tame_region_closure F hF Q hQ ConnectedComponents.continuous_coe d
  change closure (face F d)=face F d∪_ at hcl
  rw [hcl] at hx
  have hxE : x∈⋃i∈regionEdges F ConnectedComponents.mk d,range (F i) := by
    rcases hx with hx|hx
    · exact (hx.1 hxK).elim
    · exact hx
  obtain ⟨i,hi,t,rfl⟩ := mem_iUnion₂.mp hxE
  have hend (e : I) (he : e=0 ∨ e=1) : F i e∈faceVertices F d := by
    apply (mem_faceVertices F _ _).mpr
    exact ⟨⟨i,by rcases he with rfl|rfl; exact Or.inl rfl; exact Or.inr rfl⟩,
      region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hi ⟨e,rfl⟩⟩
  have h0 : z (F i 0)∈({z C.a,z C.b,z C.c}:Set ℂ) := by
    have := hend 0 (Or.inl rfl)
    rw [C.vertices] at this
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with h|h|h <;> simp [h]
  have h1 : z (F i 1)∈({z C.a,z C.b,z C.c}:Set ℂ) := by
    have := hend 1 (Or.inr rfl)
    rw [C.vertices] at this
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with h|h|h <;> simp [h]
  rw [hg,C.hull_eq]
  exact vertices_segment_frontier hp h0 h1 (by rw [←Path.range_segment]; exact mem_range_self t)
theorem exists_spherical_facewise_realization (F : ι → Arc ℂ) [Fintype (Faces F)]
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) (z : ℂ → ℂ)
    (out : Faces F) (hout : ∀ d : Faces F,d≠out → IsCompact (closure (face F d)))
    (O : FacialCycle F out) (ho : 0<area (z O.a) (z O.b) (z O.c))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out) :
    ∃ J : OnePoint ℂ≃ₜOnePoint ℂ,
      (∀ x∈frontier (faceHull F z out),J (x:OnePoint ℂ)=(x:OnePoint ℂ)) ∧
      J '' ((↑) '' faceHull F z out : Set (OnePoint ℂ))=
        (((↑) '' interior (faceHull F z out) : Set (OnePoint ℂ)))ᶜ ∧
      ∃ f : C(OnePoint ℂ,OnePoint ℂ),Function.Surjective f ∧
        (∀ d : Faces F,d≠out → MapsTo (fun x : ℂ=>f (x:OnePoint ℂ))
          (closure (face F d)) ((↑) '' faceHull F z d)) ∧
        MapsTo (fun x : ℂ=>f (x:OnePoint ℂ)) (closure (face F out))
          (J '' ((↑) '' faceHull F z out : Set (OnePoint ℂ))) ∧
        (∀ i t,f ((F i t:ℂ):OnePoint ℂ)=((Path.segment (z (F i 0)) (z (F i 1)) t:ℂ):OnePoint ℂ)) := by
  classical
  let S := OnePoint ℂ
  have hK : IsCompact (faceHull F z out) := ((faceVertices F out).finite_toSet.image z).isCompact_convexHull ℝ
  have hi : (interior (faceHull F z out)).Nonempty := by rw [O.hull_eq]; exact convexHull_interior_nonempty ho
  obtain ⟨J,hfix,hreflect⟩ := CannonSphereReflection.exists_convex_reflection (faceHull F z out) hK
    (convex_convexHull ℝ _) hi
  let q := z O.a
  have hq : q∈faceHull F z out := subset_convexHull ℝ _ ⟨O.a,O.mem_a,rfl⟩
  obtain ⟨g,K,hKc,hgK,hg,hgD⟩:=exists_eventually_constant_facewise_realization F hF Q hQ hcorner z out hout q hq
  let fD (d : Faces F) : C(ℂ,S) := if d=out then
    ⟨fun x=>J ((g x:ℂ):S),J.continuous.comp (OnePoint.continuous_coe.comp g.continuous)⟩ else
    ⟨fun x=>(g x:ℂ),OnePoint.continuous_coe.comp g.continuous⟩
  have hgraph (d : Faces F) (x : ℂ) (hxd : x∈closure (face F d)) (hxK : x∈⋃i,range (F i)) :
      fD d x=((g x:ℂ):S) := by
    dsimp [fD]
    split_ifs with hd
    · subst d
      exact hfix _ (graph_extension_frontier F hF Q hQ z g hg out O ho hxd hxK)
    · rfl
  obtain ⟨f,hf⟩ := CannonFiniteClosedGluing.exists_gluing
    (fun d : Faces F=>closure (face F d)) (fun _=>isClosed_closure)
    (facial_closures_cover F hF Q hQ) fD (by
      intro d e x hxd hxe
      by_cases hde : d=e
      · rw [hde]
      have hxK : x∈⋃i,range (F i) := by
        by_contra hxK
        let c : Faces F := ConnectedComponents.mk ⟨x,hxK⟩
        have hc : x∈face F c := ⟨hxK,rfl⟩
        exact hde ((same_face_of_mem_closure F hc hxd).symm.trans (same_face_of_mem_closure F hc hxe))
      exact (hgraph d x hxd hxK).trans (hgraph e x hxe hxK).symm)
  let L : Set ℂ := K∪⋃ d : {d : Faces F // d≠out},closure (face F d.val)
  have hL : IsCompact L := hKc.union (isCompact_iUnion fun d=>hout d.val d.property)
  have hfL (x : ℂ) (hx : x∉L) : f x=J (q:S) := by
    obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ x
    have he : d=out := by
      by_contra hn
      exact hx (Or.inr (mem_iUnion.mpr ⟨⟨d,hn⟩,hd⟩))
    subst d
    rw [hf out x hd]
    simp only [fD,if_pos rfl,ContinuousMap.coe_mk,hgK x (fun h=>hx (Or.inl h))]
  let fS : S → S := OnePoint.rec (J (q:S)) f
  have hfS : Continuous fS := by
    rw [OnePoint.continuous_iff]
    constructor
    · apply Filter.Tendsto.congr' (f₁:=fun _ : ℂ=>J (q:S)) ?_ tendsto_const_nhds
      exact Filter.hasBasis_coclosedCompact.mem_iff.mpr ⟨L,⟨hL.isClosed,hL⟩,fun x hx=>(hfL x hx).symm⟩
    · exact f.continuous
  refine ⟨J,hfix,hreflect,⟨fS,hfS⟩,?_,?_,?_,?_⟩
  · intro y
    by_cases hy : y∈((↑) '' interior (faceHull F z out) : Set S)
    · obtain ⟨v,hv,rfl⟩:=hy
      have hvK := interior_subset hv
      rw [←hfill] at hvK
      obtain ⟨d,hd⟩:=mem_iUnion.mp hvK
      obtain ⟨x,hx,hgx⟩:=(hgD d.val).2 hd
      refine ⟨(x:S),?_⟩
      change f x=(v:S)
      rw [hf d.val x (subset_closure hx)]
      simp only [fD,if_neg d.property,ContinuousMap.coe_mk,hgx]
    · have hyJ : y∈J '' ((↑) '' faceHull F z out : Set S) := by rw [hreflect]; exact hy
      obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩:=hyJ
      obtain ⟨x,hx,hgx⟩:=(hgD out).2 hv
      refine ⟨(x:S),?_⟩
      change f x=J (v:S)
      rw [hf out x (subset_closure hx)]
      simp only [fD,if_pos rfl,ContinuousMap.coe_mk,hgx]
  · intro d hd x hx
    change f x∈_
    rw [hf d x hx]
    simp only [fD,if_neg hd,ContinuousMap.coe_mk]
    exact mem_image_of_mem _ ((hgD d).1 hx)
  · intro x hx
    change f x∈_
    rw [hf out x hx]
    simp only [fD,if_pos rfl,ContinuousMap.coe_mk]
    exact mem_image_of_mem J (mem_image_of_mem _ ((hgD out).1 hx))
  · intro i t
    obtain ⟨d,hd⟩:=facial_closures_cover F hF Q hQ (F i t)
    change f (F i t)=_
    rw [hf d _ hd,hgraph d _ hd (mem_iUnion.mpr ⟨i,mem_range_self t⟩),hg]
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding
open scoped OnePoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
theorem DevelopedFaces.spherical_realization (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃i,range (F i))\{q}))
    (hthree : ∀ d,(faceVertices F d).card=3)
    (hout : ∀ d : Faces F,d≠out → IsCompact (closure (face F d))) :
    ∃ z : ℂ → ℂ,
      (∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) ∧
      (∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1)) ∧
      (∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → B.radius u+B.radius v≤dist (z u) (z v)) ∧
      ∃ J : OnePoint ℂ≃ₜOnePoint ℂ,
        (∀ x∈frontier (faceHull F z out),J (x:OnePoint ℂ)=(x:OnePoint ℂ)) ∧
        J '' ((↑) '' faceHull F z out : Set (OnePoint ℂ))=
          (((↑) '' interior (faceHull F z out) : Set (OnePoint ℂ)))ᶜ ∧
        ∃ f : C(OnePoint ℂ,OnePoint ℂ),Function.Surjective f ∧
          (∀ d : Faces F,d≠out → MapsTo (fun x : ℂ=>f (x:OnePoint ℂ))
            (closure (face F d)) ((↑) '' faceHull F z d)) ∧
          MapsTo (fun x : ℂ=>f (x:OnePoint ℂ)) (closure (face F out))
            (J '' ((↑) '' faceHull F z out : Set (OnePoint ℂ))) ∧
          (∀ i t,f ((F i t:ℂ):OnePoint ℂ)=((Path.segment (z (F i 0)) (z (F i 1)) t:ℂ):OnePoint ℂ)) := by
  classical
  obtain ⟨z,C,O,hz,hlen,hpos,ho,hchain,hdis⟩:=B.univalent_triangles hF Q hQ hK hthree
  have hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out := by
    have H:=triangle_closures_fill (fun d=>z (C d).a) (fun d=>z (C d).b) (fun d=>z (C d).c)
      (z O.a) (z O.b) (z O.c) hpos ho (hchain ℤ)
    simp only [convexHull_closure_inside (hpos _),convexHull_closure_inside ho] at H
    simp_rw [(C _).hull_eq,O.hull_eq]
    exact H
  have hcorner (d : Faces F) : (faceVertices F d).Nonempty := Finset.card_pos.mp (by rw [hthree]; norm_num)
  refine ⟨z,hz,hlen,?_,exists_spherical_facewise_realization F hF Q hQ hcorner z out hout O ho hfill⟩
  intro q hq v hv hqv
  by_cases hqo : q∈faceVertices F out
  · by_cases hvo : v∈faceVertices F out
    · exact (O.developed_length hqo hvo hqv z B.radius hlen).ge
    · have H:=B.disk_disjoint_of_interior hF Q hQ hK z hz hlen C O hpos ho
        (hchain ℤ) hdis hv hq hvo hqv.symm
      have HH:=(disjoint_ball_ball_iff (B.radius_pos v) (B.radius_pos q)).mp H
      simpa only [add_comm,dist_comm] using HH
  · have H:=B.disk_disjoint_of_interior hF Q hQ hK z hz hlen C O hpos ho
      (hchain ℤ) hdis hq hv hqo hqv
    exact (disjoint_ball_ball_iff (B.radius_pos q) (B.radius_pos v)).mp H
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Topology Metric unitInterval CannonFaceIncidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem exists_facewise_surjective_realization (F : ι → Arc ℂ)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hcorner : ∀ d : Faces F,(faceVertices F d).Nonempty) (z : ℂ → ℂ) :
    ∃ g : C(ℂ,ℂ),
      (∀ i t,g (F i t)=Path.segment (z (F i 0)) (z (F i 1)) t) ∧
      ∀ d : Faces F,MapsTo g (closure (face F d)) (faceHull F z d) ∧
        faceHull F z d⊆g '' face F d := by
  classical
  let _ : Finite (Faces F) := faces_finite F hF Q hQ
  obtain ⟨g,hg⟩:=extend_graph F hF z
  have hnon (d : Faces F) : (faceHull F z d).Nonempty :=
    ((hcorner d).to_set.image z).mono (subset_convexHull ℝ _)
  have hclosed (d : Faces F) : IsClosed (faceHull F z d) :=
    (((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ).isClosed
  have hproj (d : Faces F) := CannonConvexRetraction.exists_retraction
    (faceHull F z d) (hnon d) (hclosed d) (convex_convexHull ℝ _)
  choose P hLip hP hfix using hproj
  have hlocal (d : Faces F) := CannonLocalRealization.exists_local_surjection
    (faceHull F z d) (face F d) (((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ)
    (face_open F d) (face_nonempty F d) g
  choose gd hgd honto using hlocal
  let f (d : Faces F) : C(ℂ,ℂ) := ⟨fun x=>P d (gd d x),(hLip d).continuous.comp (gd d).continuous⟩
  have hf (d : Faces F) (x : ℂ) (hx : x∈closure (face F d)) (hxK : x∈⋃i,range (F i)) :
      f d x=g x := by
    have hnot : x∈(face F d)ᶜ := fun H=>H.1 hxK
    change P d (gd d x)=g x
    rw [hgd d hnot]
    exact hfix d (g x) (graph_extension_hull F hF Q hQ z g hg d hx hxK)
  obtain ⟨f₀,hf₀⟩:=CannonFiniteClosedGluing.exists_gluing
    (fun d : Faces F=>closure (face F d)) (fun _=>isClosed_closure)
    (facial_closures_cover F hF Q hQ) f (by
      intro d e x hxd hxe
      by_cases hde : d=e
      · rw [hde]
      have hxK : x∈⋃i,range (F i) := by
        by_contra hxK
        let c : Faces F := ConnectedComponents.mk ⟨x,hxK⟩
        have hc : x∈face F c := ⟨hxK,rfl⟩
        exact hde ((same_face_of_mem_closure F hc hxd).symm.trans (same_face_of_mem_closure F hc hxe))
      exact (hf d x hxd hxK).trans (hf e x hxe hxK).symm)
  refine ⟨f₀,?_,?_⟩
  · intro i t
    obtain ⟨d,hd⟩ := facial_closures_cover F hF Q hQ (F i t)
    exact (hf₀ d _ hd).trans ((hf d _ hd (mem_iUnion.mpr ⟨i,mem_range_self t⟩)).trans (hg i t))
  · intro d
    constructor
    · intro x hx
      rw [hf₀ d x hx]
      exact hP d (gd d x)
    · intro y hy
      obtain ⟨x,hx,hxy⟩:=honto d hy
      refine ⟨x,hx,?_⟩
      rw [hf₀ d x (subset_closure hx)]
      change P d (gd d x)=y
      rw [hxy]
      exact hfix d y hy
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {d : Faces F}
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma FacialCycle.hull_radius_bound (C : FacialCycle F d) (z : ℂ → ℂ) (ρ : ℂ → ℝ)
    (hρ : ∀ v,0<ρ v) (c : ℝ) (hc : 0<c)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=ρ (F i 0)+ρ (F i 1))
    (hring : ∀ i u v,Spans (F i) u v → c*ρ u≤ρ v ∧ c*ρ v≤ρ u)
    {v : ℂ} (hv : v∈faceVertices F d) :
    faceHull F z d⊆closedBall (z v) ((1+c⁻¹)*ρ v) := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨w,hw,rfl⟩
  rw [mem_closedBall]
  by_cases hwv : w=v
  · subst w
    simp only [dist_self]
    exact mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hc.le)) (hρ v).le
  · obtain ⟨i,hi⟩:=C.pair_edge hw hv hwv
    rw [hi.developed_length z ρ (hlen i)]
    have hr : ρ w≤c⁻¹*ρ v := by
      have hh := (hring i w v hi).1
      exact (le_div_iff₀ hc).mpr (by nlinarith) |>.trans_eq (by rw [div_eq_mul_inv,mul_comm])
    nlinarith
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma facial_star_image_bound (z : ℂ → ℂ) (ρ : ℂ → ℝ) (hρ : ∀ v,0<ρ v)
    (c : ℝ) (hc : 0<c) (C : ∀ d : Faces F,FacialCycle F d)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=ρ (F i 0)+ρ (F i 1))
    (hring : ∀ i u v,Spans (F i) u v → c*ρ u≤ρ v ∧ c*ρ v≤ρ u)
    (g : C(ℂ,ℂ)) (hg : ∀ d : Faces F,MapsTo g (closure (face F d)) (faceHull F z d))
    (v : ℂ) : MapsTo g (⋃ d∈{d : Faces F | v∈faceVertices F d},closure (face F d))
      (closedBall (z v) ((1+c⁻¹)*ρ v)) := by
  intro x hx
  obtain ⟨d,hd,hx⟩:=mem_iUnion₂.mp hx
  exact (C d).hull_radius_bound z ρ hρ c hc hlen hring hd (hg d hx)
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.NoTripleClosedBalls ===
section
section
section
section
noncomputable section
namespace CannonTangentSegments
open Set Metric
theorem no_triple_closedBalls {u v w x : ℂ} {a b c : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (huv : a+b≤dist u v) (huw : a+c≤dist u w) (hvw : b+c≤dist v w)
    (hxu : dist u x≤a) (hxv : dist v x≤b) (hxw : dist w x≤c) : False := by
  have hvu:=dist_triangle u x v
  have hwu:=dist_triangle u x w
  have hwv:=dist_triangle v x w
  rw [dist_comm x v] at hvu
  rw [dist_comm x w] at hwu hwv
  have exu : dist u x=a := by linarith
  have exv : dist v x=b := by linarith
  have exw : dist w x=c := by linarith
  have Huv : x∈segment ℝ u v := mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp (by rw [dist_comm x v]; linarith))
  have Huw : x∈segment ℝ u w := mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp (by rw [dist_comm x w]; linarith))
  have Hvw : x∈segment ℝ v w := mem_segment_iff_wbtw.mpr
    (dist_add_dist_eq_iff.mp (by rw [dist_comm x w]; linarith))
  have hxu0 : x-u≠0 := sub_ne_zero.mpr (by intro h; subst x; simp at exu; linarith)
  have hxw0 : w-x≠0 := sub_ne_zero.mpr (by intro h; subst w; simp at exw; linarith)
  have hxv0 : v-x≠0 := sub_ne_zero.mpr (by intro h; subst v; simp at exv; linarith)
  have hr := (sameRay_of_mem_segment Huv).symm.trans (sameRay_of_mem_segment Huw)
    (fun h=>(hxu0 h).elim)
  have hn := hr.trans (sameRay_of_mem_segment Hvw).symm (fun h=>(hxw0 h).elim)
  have hn' : SameRay ℝ (v-x) (-(v-x)) := by simpa only [neg_sub] using hn
  exact hxv0 (eq_zero_of_sameRay_self_neg hn')
theorem center_not_mem_edge {u v w : ℂ} {a b c : ℝ}
    (hc : 0<c) (huv : dist u v=a+b)
    (huw : a+c≤dist u w) (hvw : b+c≤dist v w) : w∉segment ℝ u v := by
  intro hw
  have H : dist u w+dist w v=dist u v := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hw)
  rw [huv,dist_comm w v] at H
  linarith
theorem disjoint_edges {u v w z : ℂ} {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (huv : dist u v=a+b) (hwz : dist w z=c+d)
    (huw : a+c≤dist u w) (huz : a+d≤dist u z)
    (hvw : b+c≤dist v w) (hvz : b+d≤dist v z) :
    Disjoint (segment ℝ u v) (segment ℝ w z) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have H : dist u x+dist x v=dist u v := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hx)
  have K : dist w x+dist x z=dist w z := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hy)
  rw [huv,dist_comm x v] at H
  rw [hwz,dist_comm x z] at K
  have het (p q s : ℂ) (r t : ℝ) (hp : dist p s≤r) (hq : dist q s≤t)
      (hpq : r+t≤dist p q) : dist p s=r := by
    have hh:=dist_triangle p s q
    rw [dist_comm s q] at hh
    linarith
  by_cases hxu : dist u x≤a
  · by_cases hxw : dist w x≤c
    · have exu:=het u w x a c hxu hxw huw
      have hxv : dist v x≤b := by linarith
      exact no_triple_closedBalls ha hb hc huv.ge huw hvw hxu hxv hxw
    · have hxz : dist z x≤d := by linarith
      have exu:=het u z x a d hxu hxz huz
      have hxv : dist v x≤b := by linarith
      exact no_triple_closedBalls ha hb hd huv.ge huz hvz hxu hxv hxz
  · have hxv : dist v x≤b := by linarith
    by_cases hxw : dist w x≤c
    · have exv:=het v w x b c hxv hxw hvw
      have hxu : dist u x≤a := by linarith
      exact no_triple_closedBalls ha hb hc huv.ge huw hvw hxu hxv hxw
    · have hxz : dist z x≤d := by linarith
      have exv:=het v z x b d hxv hxz hvz
      have hxu : dist u x≤a := by linarith
      exact no_triple_closedBalls ha hb hd huv.ge huz hvz hxu hxv hxz
theorem edge_inter_common_endpoint {u v w : ℂ} {a b c : ℝ}
    (hb : 0<b) (hc : 0<c) (huv : dist u v=a+b) (huw : dist u w=a+c)
    (hvw : b+c≤dist v w) : segment ℝ u v ∩ segment ℝ u w={u} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hy⟩
    have : x=u := by
      by_contra hxu
      have hx0 : x-u≠0 := sub_ne_zero.mpr hxu
      have Hv : SameRay ℝ (x-u) (v-u) := by
        simpa only [sub_add_sub_cancel'] using SameRay.rfl.add_right (sameRay_of_mem_segment hx)
      have Hw : SameRay ℝ (x-u) (w-u) := by
        simpa only [sub_add_sub_cancel'] using SameRay.rfl.add_right (sameRay_of_mem_segment hy)
      have Hr := Hv.symm.trans Hw (fun h=>(hx0 h).elim)
      have H:=Hr.norm_sub
      rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
        dist_comm v u,dist_comm w u,huv,huw] at H
      have habs : |a+b-(a+c)|<b+c := by rw [abs_lt]; constructor <;> linarith
      linarith
    exact this
  · rintro x rfl
    exact ⟨left_mem_segment ℝ x v,left_mem_segment ℝ x w⟩
end CannonTangentSegments
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.ClosedInsideSegment ===
section
section
section
section
noncomputable section
namespace CannonTriangleWinding
open Set Metric Topology
lemma closedInside_zero_segment {a b c p : ℂ} (h : 0<area a b c)
    (hp : ClosedInside a b c p) (hz : area a b p=0) : p∈segment ℝ a b := by
  refine ⟨area b c p/area a b c,area c a p/area a b c,
    div_nonneg hp.2.1 h.le,div_nonneg hp.2.2 h.le,?_,?_⟩
  · rw [←add_div]
    have hs:=area_sum a b c p
    have he : area b c p+area c a p=area a b c := by linarith
    rw [he,div_self h.ne']
  · have H:=area_barycentric a b c p h.ne'
    simpa only [hz,zero_div,zero_smul,add_zero] using H
lemma frontier_hull_segments {a b c : ℂ} (h : 0<area a b c) :
    frontier (convexHull ℝ ({a,b,c}:Set ℂ))⊆
      segment ℝ a b∪segment ℝ b c∪segment ℝ c a := by
  intro p hp
  have hclosed : IsClosed (convexHull ℝ ({a,b,c}:Set ℂ)) :=
    (Set.toFinite ({a,b,c}:Set ℂ)).isCompact_convexHull ℝ |>.isClosed
  have hin : ClosedInside a b c p := by
    have H:=hclosed.closure_eq ▸ hp.1
    rw [convexHull_eq_closedInside h] at H
    exact H
  have hout : ¬ Inside a b c p := by
    simpa only [convexHull_interior h,mem_ofPred_eq] using hp.2
  have hz : area a b p=0 ∨ area b c p=0 ∨ area c a p=0 := by
    by_contra H
    push Not at H
    exact hout ⟨lt_of_le_of_ne hin.1 (Ne.symm H.1),
      lt_of_le_of_ne hin.2.1 (Ne.symm H.2.1),lt_of_le_of_ne hin.2.2 (Ne.symm H.2.2)⟩
  rcases hz with hz|hz|hz
  · exact Or.inl (Or.inl (closedInside_zero_segment h hin hz))
  · exact Or.inl (Or.inr (closedInside_zero_segment (by rwa [area_cyclic])
      ⟨hin.2.1,hin.2.2,hin.1⟩ hz))
  · exact Or.inr (closedInside_zero_segment (by rwa [area_cyclic,area_cyclic])
      ⟨hin.2.2,hin.1,hin.2.1⟩ hz)
lemma hull_inter_frontier {a b c u v w p : ℂ}
    (h : 0<area a b c) (hk : 0<area u v w)
    (hdis : Disjoint (interior (convexHull ℝ ({a,b,c}:Set ℂ)))
      (interior (convexHull ℝ ({u,v,w}:Set ℂ))))
    (hp : p∈convexHull ℝ ({a,b,c}:Set ℂ))
    (hq : p∈convexHull ℝ ({u,v,w}:Set ℂ)) :
    p∈frontier (convexHull ℝ ({a,b,c}:Set ℂ)) ∧
      p∈frontier (convexHull ℝ ({u,v,w}:Set ℂ)) := by
  have hc1 : closure (interior (convexHull ℝ ({a,b,c}:Set ℂ)))=convexHull ℝ ({a,b,c}:Set ℂ) := by
    rw [convexHull_interior h,convexHull_closure_inside h]
  have hc2 : closure (interior (convexHull ℝ ({u,v,w}:Set ℂ)))=convexHull ℝ ({u,v,w}:Set ℂ) := by
    rw [convexHull_interior hk,convexHull_closure_inside hk]
  have ha : p∉interior (convexHull ℝ ({a,b,c}:Set ℂ)) := by
    have H:=hdis.symm.closure_left isOpen_interior
    rw [hc2] at H
    exact fun hh=>Set.disjoint_left.mp H hq hh
  have hb : p∉interior (convexHull ℝ ({u,v,w}:Set ℂ)) := by
    have H:=hdis.closure_left isOpen_interior
    rw [hc1] at H
    exact fun hh=>Set.disjoint_left.mp H hp hh
  exact ⟨⟨subset_closure hp,ha⟩,⟨subset_closure hq,hb⟩⟩
end CannonTriangleWinding
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {d e : Faces F}
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma FacialCycle.frontier_edges (C : FacialCycle F d) (z : ℂ → ℂ)
    (hpos : 0<area (z C.a) (z C.b) (z C.c)) {p : ℂ}
    (hp : p∈frontier (faceHull F z d)) :
    ∃ u∈faceVertices F d,∃ v∈faceVertices F d,u≠v ∧ p∈segment ℝ (z u) (z v) := by
  rw [C.hull_eq] at hp
  rcases frontier_hull_segments hpos hp with (hp|hp)|hp
  · exact ⟨C.a,C.mem_a,C.b,C.mem_b,C.ab,hp⟩
  · exact ⟨C.b,C.mem_b,C.c,C.mem_c,C.bc,hp⟩
  · exact ⟨C.c,C.mem_c,C.a,C.mem_a,C.ac.symm,hp⟩
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma FacialCycle.common_vertex_of_frontier_inter (C : FacialCycle F d) (E : FacialCycle F e)
    (z : ℂ → ℂ) (r : ℂ → ℝ) (hr : ∀ v,0<r v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1))
    (hdis : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → r u+r v≤dist (z u) (z v))
    (hC : 0<area (z C.a) (z C.b) (z C.c))
    (hE : 0<area (z E.a) (z E.b) (z E.c))
    (hp : (frontier (faceHull F z d)∩frontier (faceHull F z e)).Nonempty) :
    ∃ v,v∈faceVertices F d ∧ v∈faceVertices F e := by
  classical
  by_contra hn
  have hne (u : ℂ) (hu : u∈faceVertices F d) (v : ℂ) (hv : v∈faceVertices F e) : u≠v := by
    intro H
    subst v
    exact hn ⟨u,hu,hv⟩
  obtain ⟨p,hpd,hpe⟩:=hp
  obtain ⟨u,hu,v,hv,huv,hp⟩:=C.frontier_edges z hC hpd
  obtain ⟨w,hw,t,ht,hwt,hq⟩:=E.frontier_edges z hE hpe
  have hvV {d : Faces F} {v : ℂ} (hv : v∈faceVertices F d) : Vertex F v :=
    ((mem_faceVertices F d v).mp hv).1
  have H:=CannonTangentSegments.disjoint_edges (hr u) (hr v) (hr w) (hr t)
    (C.developed_length hu hv huv z r hlen) (E.developed_length hw ht hwt z r hlen)
    (hdis u (hvV hu) w (hvV hw) (hne u hu w hw))
    (hdis u (hvV hu) t (hvV ht) (hne u hu t ht))
    (hdis v (hvV hv) w (hvV hw) (hne v hv w hw))
    (hdis v (hvV hv) t (hvV ht) (hne v hv t ht))
  exact Set.disjoint_left.mp H hp hq
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma FacialCycle.common_vertex_of_hull_inter (C : FacialCycle F d) (E : FacialCycle F e)
    (z : ℂ → ℂ) (r : ℂ → ℝ) (hr : ∀ v,0<r v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1))
    (hdis : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → r u+r v≤dist (z u) (z v))
    (hC : 0<area (z C.a) (z C.b) (z C.c))
    (hE : 0<area (z E.a) (z E.b) (z E.c))
    (hI : Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hp : (faceHull F z d∩faceHull F z e).Nonempty) :
    ∃ v,v∈faceVertices F d ∧ v∈faceVertices F e := by
  apply C.common_vertex_of_frontier_inter E z r hr hlen hdis hC hE
  obtain ⟨p,hpd,hpe⟩:=hp
  refine ⟨p,?_⟩
  simp only [C.hull_eq,E.hull_eq] at hI hpd hpe ⊢
  exact hull_inter_frontier hC hE hI hpd hpe
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
omit [DecidableEq ι] [Fintype (Faces F)] in
lemma vertex_inner_face
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    {v : ℂ} (hvV : Vertex F v) : ∃ d:Faces F,d≠out ∧ v∈faceVertices F d := by
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  obtain ⟨i,hi⟩ := hvV
  have hv : v∈range (F i) := hi.elim (fun h=>h ▸ ⟨0,rfl⟩) (fun h=>h ▸ ⟨1,rfl⟩)
  obtain ⟨a,b,hab,ha,hb⟩ := noncut_edge_two_faces F hF Q hQ hK i
  have mem (d : Faces F) (hd : i∈regionEdges F ConnectedComponents.mk d) : v∈faceVertices F d :=
    (mem_faceVertices F _ _).mpr ⟨⟨i,hi⟩,region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe hd hv⟩
  by_cases hao : a=out
  · exact ⟨b,fun h=>hab (hao.trans h.symm),mem b hb⟩
  · exact ⟨a,hao,mem a ha⟩
theorem DevelopedFaces.hull_geometry (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (hthree : ∀ d,(faceVertices F d).card=3)
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) :
    (∀ d : Faces F,∃ C : FacialCycle F d,0<area (z C.a) (z C.b) (z C.c)) ∧
    (∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e))) ∧
    (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out := by
  classical
  obtain ⟨w,C,O,hw,hlen,hpos,ho,hchain,hdis⟩:=B.univalent_triangles hF Q hQ hK hthree
  have heq (v : ℂ) (hv : Vertex F v) : z v=w v := by
    obtain ⟨d,hd,hm⟩:=vertex_inner_face hF Q hQ hK hv
    exact (hz d hd v hm).trans (hw d hd v hm).symm
  have heqV (d : Faces F) (v : ℂ) (hv : v∈faceVertices F d) : z v=w v:=
    heq v ((mem_faceVertices F d v).mp hv).1
  have hhull (d : Faces F) : faceHull F z d=faceHull F w d := by
    unfold faceHull
    congr 1
    exact Set.image_congr (fun x hx=>heqV d x hx)
  have hcycle (d : Faces F) (C : FacialCycle F d) :
      area (z C.a) (z C.b) (z C.c)=area (w C.a) (w C.b) (w C.c) := by
    rw [heqV d C.a C.mem_a,heqV d C.b C.mem_b,heqV d C.c C.mem_c]
  refine ⟨?_,?_,?_⟩
  · intro d
    by_cases hd : d=out
    · subst d
      exact ⟨O,by rw [hcycle]; exact ho⟩
    · exact ⟨C ⟨d,hd⟩,by rw [hcycle]; exact hpos ⟨d,hd⟩⟩
  · intro d e hd he hde
    rw [hhull,hhull,(C ⟨d,hd⟩).hull_eq,(C ⟨e,he⟩).hull_eq,
      convexHull_interior (hpos ⟨d,hd⟩),convexHull_interior (hpos ⟨e,he⟩)]
    exact hdis (show (⟨d,hd⟩:{d : Faces F // d≠out})≠⟨e,he⟩ from fun h=>hde (congrArg Subtype.val h))
  · simp_rw [hhull]
    have H:=triangle_closures_fill (fun d=>w (C d).a) (fun d=>w (C d).b) (fun d=>w (C d).c)
      (w O.a) (w O.b) (w O.c) hpos ho (hchain ℤ)
    simp only [convexHull_closure_inside (hpos _),convexHull_closure_inside ho] at H
    simp_rw [(C _).hull_eq,O.hull_eq]
    exact H
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence
variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace X] [TopologicalSpace Y]
omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma compactifiedFace_mapsTo (F : ι → Arc ℂ) (e : ℂ → X) (f : C(X,Y))
    (d : Faces F) (U : Set Y) (hU : IsClosed U)
    (hf : MapsTo (f ∘ e) (closure (face F d)) U) :
    MapsTo f (compactifiedFace F e d) U := by
  apply Set.MapsTo.closure_left (hc:=f.continuous) (ht:=hU)
  rintro _ ⟨x,hx,rfl⟩
  exact hf (subset_closure hx)
omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma compactifiedFace_dist_bound {X : Type*} [PseudoMetricSpace X]
    (F : ι → Arc ℂ) (e : ℂ → X) (d : Faces F) (R : ℝ)
    (hR : ∀ z∈closure (face F d),∀ w∈closure (face F d),dist (e z) (e w)≤R) :
    ∀ x∈compactifiedFace F e d,∀ y∈compactifiedFace F e d,dist x y≤R := by
  intro x hx y hy
  have H : dist x y∈closure (Iic R) :=
    map_mem_closure₂ continuous_dist hx hy (by
      rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
      exact hR z (subset_closure hz) w (subset_closure hw))
  simpa only [closure_Iic,mem_Iic] using H
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.SphereTile ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding
open scoped OnePoint
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
public def sphereTile (F : ι → Arc ℂ) (z : ℂ → ℂ) (out d : Faces F) : Set (OnePoint ℂ) :=
  if d=out then ((↑) '' interior (faceHull F z out))ᶜ else (↑) '' faceHull F z d
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma sphereTile_closed (z : ℂ → ℂ) (out d : Faces F) : IsClosed (sphereTile F z out d) := by
  classical
  unfold sphereTile
  split_ifs
  · exact (OnePoint.isOpenMap_coe _ isOpen_interior).isClosed_compl
  · exact ((((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ).image OnePoint.continuous_coe).isClosed
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma sphereTile_cover (z : ℂ → ℂ)
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out) :
    ∀ p : OnePoint ℂ,∃ d : Faces F,p∈sphereTile F z out d := by
  classical
  intro p
  by_cases hp : p∈((↑) '' interior (faceHull F z out):Set (OnePoint ℂ))
  · obtain ⟨q,hq,rfl⟩:=hp
    have hq':=interior_subset hq
    rw [←hfill] at hq'
    obtain ⟨d,hd⟩:=mem_iUnion.mp hq'
    exact ⟨d.val,by simp only [sphereTile,if_neg d.property]; exact ⟨q,hd,rfl⟩⟩
  · exact ⟨out,by simpa [sphereTile] using hp⟩
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
theorem sphereTile_inter_common_vertex (z : ℂ → ℂ) (ρ : ℂ → ℝ) (hρ : ∀ v,0<ρ v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=ρ (F i 0)+ρ (F i 1))
    (hdis : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → ρ u+ρ v≤dist (z u) (z v))
    (hcycles : ∀ d : Faces F,∃ C : FacialCycle F d,0<area (z C.a) (z C.b) (z C.c))
    (hI : ∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out)
    (d e : Faces F) (hmeet : (sphereTile F z out d∩sphereTile F z out e).Nonempty) :
    ∃ v,v∈faceVertices F d ∧ v∈faceVertices F e := by
  classical
  by_cases hde : d=e
  · subst e
    obtain ⟨C,hC⟩:=hcycles d
    exact ⟨C.a,C.mem_a,C.mem_a⟩
  have outer (d : Faces F) (hd : d≠out)
      (hm : (sphereTile F z out d∩sphereTile F z out out).Nonempty) :
      ∃ v,v∈faceVertices F d ∧ v∈faceVertices F out := by
    obtain ⟨p,hpd,hpo⟩:=hm
    simp only [sphereTile,if_neg hd] at hpd
    obtain ⟨q,hq,rfl⟩:=hpd
    simp only [sphereTile] at hpo
    have hqo : q∉interior (faceHull F z out) := by
      intro h
      apply hpo
      exact ⟨q,h,rfl⟩
    have hsub : faceHull F z d⊆faceHull F z out := by
      rw [←hfill]
      exact subset_iUnion (fun d : {d : Faces F // d≠out}=>faceHull F z d.val) ⟨d,hd⟩
    obtain ⟨C,hC⟩:=hcycles d
    obtain ⟨O,hO⟩:=hcycles out
    apply C.common_vertex_of_frontier_inter O z ρ hρ hlen hdis hC hO
    refine ⟨q,⟨subset_closure hq,fun hi=>hqo (interior_mono hsub hi)⟩,
      subset_closure (hsub hq),hqo⟩
  by_cases hd : d=out
  · subst d
    obtain ⟨v,hve,hvo⟩:=outer e (Ne.symm hde) (by simpa only [inter_comm] using hmeet)
    exact ⟨v,hvo,hve⟩
  by_cases he : e=out
  · subst e
    exact outer d hd hmeet
  obtain ⟨C,hC⟩:=hcycles d
  obtain ⟨E,hE⟩:=hcycles e
  apply C.common_vertex_of_hull_inter E z ρ hρ hlen hdis hC hE (hI d e hd he hde)
  obtain ⟨p,hpd,hpe⟩:=hmeet
  simp only [sphereTile,if_neg hd,if_neg he] at hpd hpe
  obtain ⟨q,hq,rfl⟩:=hpd
  obtain ⟨w,hw,hew⟩:=hpe
  have hew' : w=q:=OnePoint.coe_injective hew
  subst w
  exact ⟨q,hq,hw⟩
variable {X : Type*} [TopologicalSpace X] [T2Space X]
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] [T2Space X] in
lemma compactifiedFace_vertex (e : ℂ → X) (he : Continuous e)
    {d : Faces F} {v : ℂ} (hv : v∈faceVertices F d) : e v∈compactifiedFace F e d :=
  image_closure_subset_closure_image he ⟨v,((mem_faceVertices F d v).mp hv).2,rfl⟩
omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] [T2Space X] in
lemma compactifiedFace_preconnected (e : ℂ → X) (he : Continuous e) (d : Faces F) :
    IsPreconnected (compactifiedFace F e d) :=
  ((component_region_connected _ d).isPreconnected.image e he.continuousOn).closure
omit [DecidableEq ι] [Nonempty ι] [T2Space X] in
theorem sphere_carrier_preconnected (e : ℂ → X) (he : Continuous e)
    (z : ℂ → ℂ) (ρ : ℂ → ℝ) (hρ : ∀ v,0<ρ v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=ρ (F i 0)+ρ (F i 1))
    (hdis : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → ρ u+ρ v≤dist (z u) (z v))
    (hcycles : ∀ d : Faces F,∃ C : FacialCycle F d,0<area (z C.a) (z C.b) (z C.c))
    (hI : ∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out)
    (S : Set (OnePoint ℂ)) (hS : IsPreconnected S) :
    IsPreconnected (⋃ (d : {d : Faces F // (S∩sphereTile F z out d).Nonempty}),
      compactifiedFace F e d.val) := by
  apply CannonFiniteCarrier.connected_carrier _ _ (compactifiedFace_preconnected e he)
    (sphereTile_closed z out) S hS
  · intro y hy
    exact mem_iUnion.mpr (sphereTile_cover z hfill y)
  · intro d k hdk
    obtain ⟨v,hvd,hvk⟩:=sphereTile_inter_common_vertex z ρ hρ hlen hdis hcycles hI hfill d k
      (by obtain ⟨x,⟨_,hx⟩,hk⟩:=hdk; exact ⟨x,hx,hk⟩)
    exact ⟨e v,compactifiedFace_vertex e he hvd,compactifiedFace_vertex e he hvk⟩
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
theorem sphere_realization_fiber_bound {X : Type*} [PseudoMetricSpace X]
    (e : ℂ → X) (he : Continuous e) (f : X → OnePoint ℂ)
    (hcover : ∀ x,∃ d : Faces F,x∈compactifiedFace F e d)
    (z : ℂ → ℂ) (ρ : ℂ → ℝ) (hρ : ∀ v,0<ρ v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=ρ (F i 0)+ρ (F i 1))
    (hdis : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → ρ u+ρ v≤dist (z u) (z v))
    (hcycles : ∀ d : Faces F,∃ C : FacialCycle F d,0<area (z C.a) (z C.b) (z C.c))
    (hI : ∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out)
    (hf : ∀ d,MapsTo f (compactifiedFace F e d) (sphereTile F z out d))
    (R : ℝ) (hR : ∀ d,∀ x∈compactifiedFace F e d,∀ y∈compactifiedFace F e d,dist x y≤R)
    (x y : X) (hxy : f x=f y) : dist x y≤2*R := by
  obtain ⟨d,hd⟩:=hcover x
  obtain ⟨k,hk⟩:=hcover y
  obtain ⟨v,hvd,hvk⟩:=sphereTile_inter_common_vertex z ρ hρ hlen hdis hcycles hI hfill d k
    ⟨f x,hf d hd,hxy.symm ▸ hf k hk⟩
  have hvd' := image_closure_subset_closure_image he ⟨v,((mem_faceVertices F d v).mp hvd).2,rfl⟩
  have hvk' := image_closure_subset_closure_image he ⟨v,((mem_faceVertices F k v).mp hvk).2,rfl⟩
  calc dist x y ≤ dist x (e v)+dist (e v) y := dist_triangle _ _ _
       _ ≤ R+R := add_le_add (hR d x hd (e v) hvd') (hR k (e v) hvk' y hk)
       _ = 2*R := by ring
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonMobius
open Set Topology
open scoped OnePoint
@[simp] lemma inv_inv_apply (p : Sphere) : inv (inv p)=p := inv_involutive p
lemma inv_scalar_differentiable :
    DifferentiableOn ℂ (fun z : ℂ => coordinate (inv (z:Sphere))) {z | inv (z:Sphere) ≠ ∞} := by
  intro z hz
  have hn : z ≠ 0 := by intro hh; subst z; exact hz inv_zero
  simpa only [coordinate_inv_coe] using (differentiableAt_inv hn).differentiableWithinAt
lemma isAnalytic_one : IsAnalytic 1 := by
  intro s t
  cases s <;> cases t
  · change DifferentiableOn ℂ (fun z : ℂ => z) _
    exact differentiable_id.differentiableOn
  · exact inv_scalar_differentiable
  · exact inv_scalar_differentiable
  · change DifferentiableOn ℂ (fun z : ℂ => coordinate (inv (inv (z:Sphere)))) _
    simp_rw [inv_inv_apply,coordinate_coe]
    exact differentiable_id.differentiableOn
lemma isAnalytic_inversion : IsAnalytic inversion := by
  intro s t
  cases s <;> cases t
  · exact inv_scalar_differentiable
  · change DifferentiableOn ℂ (fun z : ℂ => coordinate (inv (inv (z:Sphere)))) _
    simp_rw [inv_inv_apply,coordinate_coe]
    exact differentiable_id.differentiableOn
  · change DifferentiableOn ℂ (fun z : ℂ => coordinate (inv (inv (z:Sphere)))) _
    simp_rw [inv_inv_apply,coordinate_coe]
    exact differentiable_id.differentiableOn
  · change DifferentiableOn ℂ (fun z : ℂ => coordinate (inv (inv (inv (z:Sphere)))))
      {z | inv (inv (inv (z:Sphere))) ≠ ∞}
    simpa only [inv_inv_apply] using inv_scalar_differentiable
public def affinePlane (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := a*z+b
  invFun z := (z-b)/a
  left_inv z := by simp [ha]
  right_inv z := by field_simp; ring
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := (continuous_id.sub continuous_const).div_const a
public def affine (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere := (affinePlane a b ha).onePointCongr
@[simp] lemma affine_infty (a b : ℂ) (ha : a ≠ 0) : affine a b ha ∞=∞ := rfl
@[simp] lemma affine_coe (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affine a b ha (z:Sphere)=(a*z+b:ℂ) := rfl
lemma affine_symm (a b : ℂ) (ha : a ≠ 0) :
    (affine a b ha).symm=affine a⁻¹ (-b/a) (inv_ne_zero ha) := by
  apply Homeomorph.ext
  intro p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (((z-b)/a:ℂ):Sphere)=((a⁻¹*z+(-b/a):ℂ):Sphere)
    congr 1
    ring
lemma inChart_affine_tt (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    inChart true true (affine a b ha) z=z/(a+b*z) := by
  change coordinate (inv (affine a b ha (inv (z:Sphere))))=_
  by_cases hz : z=0
  · subst z
    rw [inv_zero,affine_infty,inv_infty,coordinate_coe]
    simp
  · rw [inv_coe hz,affine_coe,coordinate_inv_coe]
    have he : a*z⁻¹+b=(a+b*z)/z := by field_simp
    rw [he,inv_div]
lemma isAnalytic_affine (a b : ℂ) (ha : a ≠ 0) : IsAnalytic (affine a b ha) := by
  intro s t
  cases s <;> cases t
  · change DifferentiableOn ℂ (fun z : ℂ => a*z+b) _
    exact ((differentiable_const a).mul differentiable_id |>.add_const b).differentiableOn
  · intro z hz
    change inv ((a*z+b:ℂ):Sphere) ≠ ∞ at hz
    have hn : a*z+b ≠ 0 := by
      intro hh
      rw [hh,inv_zero] at hz
      exact hz rfl
    change DifferentiableWithinAt ℂ (fun z : ℂ => coordinate (inv ((a*z+b:ℂ):Sphere))) _ z
    simp_rw [coordinate_inv_coe]
    exact (((differentiable_const a).mul differentiable_id |>.add_const b) z).inv hn |>.differentiableWithinAt
  · intro z hz
    have hn : z ≠ 0 := by
      intro hh
      subst z
      change affine a b ha (inv ((0:ℂ):Sphere)) ≠ ∞ at hz
      rw [inv_zero,affine_infty] at hz
      exact hz rfl
    have hd : DifferentiableAt ℂ (fun z : ℂ => a*z⁻¹+b) z :=
      ((differentiableAt_const a).mul (differentiableAt_inv hn)).add_const b
    apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds hn] with w hw
    change coordinate (affine a b ha (inv (w:Sphere)))=a*w⁻¹+b
    rw [inv_coe hw,affine_coe,coordinate_coe]
  · intro z hz
    have hn : a+b*z ≠ 0 := by
      intro hh
      by_cases hz0 : z=0
      · exact ha (by simpa [hz0] using hh)
      · have he : a*z⁻¹+b=0 := by
          have he' : a*z⁻¹+b=(a+b*z)/z := by field_simp
          rw [he',hh,zero_div]
        change inv (affine a b ha (inv (z:Sphere))) ≠ ∞ at hz
        rw [inv_coe hz0,affine_coe,he,inv_zero] at hz
        exact hz rfl
    have hd : DifferentiableAt ℂ (fun z : ℂ => z/(a+b*z)) z :=
      differentiableAt_id.div ((differentiableAt_const a).add
        ((differentiableAt_const b).mul differentiableAt_id)) hn
    rw [show inChart true true (affine a b ha)=(fun z : ℂ => z/(a+b*z)) from funext (inChart_affine_tt a b ha)]
    exact hd.differentiableWithinAt
public def biholomorphic : Subgroup (Sphere ≃ₜ Sphere) where
  carrier := {f | IsAnalytic f ∧ IsAnalytic f.symm}
  one_mem' := ⟨isAnalytic_one,isAnalytic_one⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨isAnalytic_mul hf.1 hg.1,isAnalytic_mul hg.2 hf.2⟩
  inv_mem' := by intro f hf; exact ⟨hf.2,hf.1⟩
lemma affine_biholomorphic (a b : ℂ) (ha : a ≠ 0) : affine a b ha ∈ biholomorphic := by
  refine ⟨isAnalytic_affine a b ha,?_⟩
  rw [affine_symm]
  exact isAnalytic_affine _ _ _
lemma inversion_biholomorphic : inversion ∈ biholomorphic :=
  ⟨isAnalytic_inversion,isAnalytic_inversion⟩
end CannonMobius
namespace CannonMobius
open Set Filter Topology
open scoped OnePoint
public def std (i : Fin 3) : Sphere := ![∞,((0:ℂ):Sphere),((1:ℂ):Sphere)] i
lemma std_injective : Function.Injective std := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [std]
public abbrev Triple := {t : Fin 3 → Sphere // Function.Injective t}
public def standard : Triple := ⟨std,std_injective⟩
public def tripleMap (f : Sphere ≃ₜ Sphere) (t : Triple) : Triple := ⟨f ∘ t.val,f.injective.comp t.property⟩
lemma continuous_tripleMap (f : Sphere ≃ₜ Sphere) : Continuous (tripleMap f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact f.continuous.comp ((continuous_apply i).comp continuous_subtype_val)
public def tripleHomeomorph (f : Sphere ≃ₜ Sphere) : Triple ≃ₜ Triple where
  toFun := tripleMap f
  invFun := tripleMap f.symm
  left_inv t := by apply Subtype.ext; funext i; exact f.symm_apply_apply _
  right_inv t := by apply Subtype.ext; funext i; exact f.apply_symm_apply _
  continuous_toFun := continuous_tripleMap f
  continuous_invFun := continuous_tripleMap f.symm
@[simp] lemma tripleMap_mul (f g : Sphere ≃ₜ Sphere) (t : Triple) :
    tripleMap (f*g) t=tripleMap f (tripleMap g t) := rfl
lemma exists_finite_normalizer (t : Triple) (ht : ∀ i, t.val i ≠ ∞) :
    ∃ f : Sphere ≃ₜ Sphere, f ∈ biholomorphic ∧ tripleMap f standard=t := by
  let p : Fin 3 → ℂ := fun i => coordinate (t.val i)
  have hp (i : Fin 3) : (p i:Sphere)=t.val i := coe_coordinate (ht i)
  have hinj : Function.Injective p := by
    intro i j h
    apply t.property
    rw [← hp i,← hp j,h]
  have h10 : p 1-p 0 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (1:Fin 3) ≠ 0) (hinj h))
  have h20 : p 2-p 0 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (2:Fin 3) ≠ 0) (hinj h))
  let b := (p 1-p 0)⁻¹
  let a := (p 2-p 0)⁻¹-b
  have ha : a ≠ 0 := by
    intro h
    have he : (p 2-p 0)⁻¹=(p 1-p 0)⁻¹ := sub_eq_zero.mp h
    have he' := inv_injective he
    exact (by decide : (2:Fin 3) ≠ 1) (hinj (sub_left_injective he'))
  refine ⟨affine 1 (p 0) one_ne_zero*inversion*affine a b ha,
    biholomorphic.mul_mem (biholomorphic.mul_mem (affine_biholomorphic _ _ _) inversion_biholomorphic)
      (affine_biholomorphic _ _ _),?_⟩
  apply Subtype.ext
  funext i
  fin_cases i
  · change affine 1 (p 0) one_ne_zero (inv ∞)=t.val 0
    rw [inv_infty,affine_coe]
    simpa using hp 0
  · change affine 1 (p 0) one_ne_zero (inv (affine a b ha (0:ℂ)))=t.val 1
    rw [affine_coe]
    simp only [mul_zero,zero_add]
    rw [inv_coe (inv_ne_zero h10),affine_coe]
    simpa [b] using hp 1
  · change affine 1 (p 0) one_ne_zero (inv (affine a b ha (1:ℂ)))=t.val 2
    rw [affine_coe]
    have he : a*1+b=(p 2-p 0)⁻¹ := by dsimp [a]; ring
    rw [he,inv_coe (inv_ne_zero h20),affine_coe]
    simpa using hp 2
lemma exists_pole_avoiding (t : Triple) : ∃ p : ℂ, ∀ i, t.val i ≠ (p:Sphere) := by
  obtain ⟨p,hp⟩ := (Set.finite_range (fun i : Fin 3 => coordinate (t.val i))).exists_notMem
  refine ⟨p,?_⟩
  intro i hi
  apply hp
  refine ⟨i,?_⟩
  change coordinate (t.val i)=p
  rw [hi,coordinate_coe]
lemma exists_triple_normalizer (t : Triple) :
    ∃ f : Sphere ≃ₜ Sphere, f ∈ biholomorphic ∧ tripleMap f standard=t := by
  obtain ⟨p,hp⟩ := exists_pole_avoiding t
  let N : Sphere ≃ₜ Sphere := inversion*affine 1 (-p) one_ne_zero
  have hN : N ∈ biholomorphic := biholomorphic.mul_mem inversion_biholomorphic
    (affine_biholomorphic _ _ _)
  have hNp : N (p:Sphere)=∞ := by
    change inv (affine 1 (-p) one_ne_zero p)=∞
    rw [affine_coe]
    simp only [one_mul,add_neg_cancel,inv_zero]
  have hfin (i : Fin 3) : (tripleMap N t).val i ≠ ∞ :=
    fun he => hp i (N.injective (he.trans hNp.symm))
  obtain ⟨f,hf,he⟩ := exists_finite_normalizer (tripleMap N t) hfin
  refine ⟨N⁻¹*f,biholomorphic.mul_mem (biholomorphic.inv_mem hN) hf,?_⟩
  rw [tripleMap_mul,he]
  apply Subtype.ext
  funext i
  exact N.symm_apply_apply _
end CannonMobius
end
end
section
noncomputable section
namespace CannonMobius
open Set Metric Topology
open scoped OnePoint
lemma sphere_locallyPathConnected : LocallyPathConnectedSpace Sphere := by
  let f : ℂ ⊕ ℂ → Sphere := Sum.elim ((↑):ℂ → Sphere) (inversion ∘ ((↑):ℂ → Sphere))
  have hc : Continuous f := OnePoint.continuous_coe.sumElim
    (inversion.continuous.comp OnePoint.continuous_coe)
  have ho : IsOpenMap f := OnePoint.isOpenMap_coe.sumElim
    (inversion.isOpenMap.comp OnePoint.isOpenMap_coe)
  have hs : Function.Surjective f := by
    intro p
    induction p using OnePoint.rec with
    | infty => exact ⟨Sum.inr 0,inv_zero⟩
    | coe z => exact ⟨Sum.inl z,rfl⟩
  exact (ho.isQuotientMap hc hs).locallyPathConnectedSpace
theorem normalize_finite_realization {X : Type*} [PseudoMetricSpace X]
    (f : C(X,Sphere)) (hf : Function.Surjective f) (R : ℝ)
    (hsmall : ∀ x y,f x=f y → dist x y≤R)
    (a : Fin 3 → X) (ha : ∀ i j,i≠j → R<dist (a i) (a j)) :
    ∃ N : Sphere ≃ₜ Sphere,N∈biholomorphic ∧
      ∃ g : C(X,Sphere),(∀ x,g x=N (f x)) ∧ Function.Surjective g ∧
        (∀ i,g (a i)=std i) ∧ (∀ x y,g x=g y → dist x y≤R) := by
  have hinj : Function.Injective (fun i=>f (a i)) := by
    intro i j hij
    by_contra hn
    exact (not_le_of_gt (ha i j hn)) (hsmall _ _ hij)
  let t : Triple := ⟨fun i=>f (a i),hinj⟩
  obtain ⟨M,hM,hMt⟩ := exists_triple_normalizer t
  let g : C(X,Sphere) := ⟨M.symm ∘ f,M.symm.continuous.comp f.continuous⟩
  refine ⟨M.symm,biholomorphic.inv_mem hM,g,(fun _=>rfl),M.symm.surjective.comp hf,?_,?_⟩
  · intro i
    have H : M (std i)=f (a i) := congrArg (fun t : Triple=>t.val i) hMt
    change M.symm (f (a i))=std i
    rw [←H,M.symm_apply_apply]
  · intro x y hxy
    exact hsmall x y (M.symm.injective hxy)
theorem normalized_carrier {X ι : Type*} [TopologicalSpace X]
    (A : ι → Set X) (K : ι → Set Sphere)
    (hc : ∀ S : Set Sphere,IsPreconnected S →
      IsPreconnected (⋃ (i : {i : ι // (S∩K i).Nonempty}),A i.val))
    (N : Sphere ≃ₜ Sphere) (S : Set Sphere) (hS : IsPreconnected S) :
    IsPreconnected (⋃ (i : {i : ι // (S∩N '' K i).Nonempty}),A i.val) := by
  have he (i : ι) : (S∩N '' K i).Nonempty ↔ (N ⁻¹' S∩K i).Nonempty := by
    constructor
    · rintro ⟨_,hs,⟨x,hx,rfl⟩⟩
      exact ⟨x,hs,hx⟩
    · rintro ⟨x,hx,hk⟩
      exact ⟨N x,hx,⟨x,hk,rfl⟩⟩
  have hpre : IsPreconnected (N ⁻¹' S) := by
    rw [←Homeomorph.image_symm]
    exact hS.image N.symm N.symm.continuous.continuousOn
  have hu : (⋃ (i : {i : ι // (S∩N '' K i).Nonempty}),A i.val)=
      (⋃ (i : {i : ι // (N ⁻¹' S∩K i).Nonempty}),A i.val) := by
    ext x
    simp only [mem_iUnion,Subtype.exists]
    constructor <;> rintro ⟨i,hi,hx⟩
    · exact ⟨i,(he i).mp hi,hx⟩
    · exact ⟨i,(he i).mpr hi,hx⟩
  rw [hu]
  exact hc _ hpre
end CannonMobius
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.VertexNearCard ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric unitInterval
open scoped Classical
variable {X ι : Type*} [MetricSpace X] [Fintype ι]
lemma vertex_near_card_le (H : ι → Arc ℂ) (e : ℂ → X) (x : X) (R : ℝ) :
    Nat.card {v : ℂ | Vertex H v ∧ dist (e v) x<R} ≤
      2*Nat.card {i : ι | ∃ t:I,dist (e (H i t)) x<R} := by
  classical
  let J := {i : ι // ∃ t:I,dist (e (H i t)) x<R}
  let f : J × Bool → ℂ:=fun j=>if j.2 then H j.1.val 0 else H j.1.val 1
  have hsub : {v : ℂ | Vertex H v ∧ dist (e v) x<R}⊆range f := by
    rintro v ⟨⟨i,hi|hi⟩,hv⟩
    · refine ⟨(⟨i,⟨0,hi.symm ▸ hv⟩⟩,true),?_⟩
      simpa only [f,ite_true] using hi
    · refine ⟨(⟨i,⟨1,hi.symm ▸ hv⟩⟩,false),?_⟩
      simpa only [f,Bool.false_eq_true,ite_false] using hi
  have h1:=Nat.card_mono (finite_range f) hsub
  have h2 : Nat.card (range f)≤Nat.card (J × Bool) :=
    Nat.card_le_card_of_surjective (fun j=>(⟨f j,mem_range_self j⟩:range f)) (by
      rintro ⟨w,⟨j,rfl⟩⟩; exact ⟨j,rfl⟩)
  calc
    _ ≤ Nat.card (range f) := h1
    _ ≤ Nat.card (J × Bool) := h2
    _ = _ := by
      rw [Nat.card_prod]
      change Nat.card J*Nat.card Bool=2*Nat.card J
      have hb : Nat.card Bool=2 := by norm_num
      rw [hb,Nat.mul_comm]
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.UniformOriginalChargingCounts ===
section
section
section
section
noncomputable section
namespace CannonCarrierCharging
open Set Metric unitInterval CannonEmbeddedArc CannonEmbeddedArc.Arc CannonIncidence
open scoped Classical
variable {X : Type*} [MetricSpace X]
theorem uniform_original_charging_counts (Q : ℕ) (C L : ℝ)
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C) (hL : 1≤L)
    (N : ℕ) :
    ∃ kr kc : ℕ, ∀ (r M : ℝ),0<r → 1≤M → (L+4)*r≤1 →
      ∀ T : Finset X,(∀ x∈T,∀ y∈T,x≠y → r≤dist x y) →
      (∀ x : X,∃ y∈T,dist x y≤r) →
      ∀ {ι : Type*} [Fintype ι],∀ H : ι → Arc ℂ,∀ e : ℂ → X,
      (∀ x : X,Nat.card {i : ι | ∃ t:I,dist (e (H i t)) x<2*M*r}≤N) →
      (∀ x : X,(T.filter (fun y=>dist x y<(L+3)*r)).card≤kr) ∧
      (∀ x : X,Nat.card {v : ℂ | Vertex H v ∧ dist (e v) x<(L+3)*r}≤kc) := by
  classical
  obtain ⟨kr,hkr⟩:=CannonPacking.exists_overlap_bound Q C (L+3) 1 hpack hC (by linarith) zero_lt_one
  obtain ⟨B,hB⟩:=CannonIncidence.uniform_larger_trace Q C (L+3) hpack hC (by linarith)
  refine ⟨kr,2*(B*N),?_⟩
  intro r M hr hM hscale T hsep hcov ι _ H e hN
  constructor
  · intro x
    apply (Finset.card_le_card (show T.filter (fun y=>dist x y<(L+3)*r)⊆
      T.filter (fun y=>dist x y≤(L+3)*r) from fun y hy=>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.le⟩)).trans
    apply hkr id T x r hr
    · rw [max_eq_left (by linarith : (1:ℝ)≤L+3)]
      nlinarith
    · simpa only [id_eq,one_mul] using hsep
  · intro x
    have htrace (center : X) (radius : ℝ) :
        traceCard (fun i=>range (fun t:I=>e (H i t))) (ball center radius)=
          Nat.card {i : ι | ∃ t:I,dist (e (H i t)) center<radius} := by
      have heq : {i : ι | (range (fun t:I=>e (H i t))∩ball center radius).Nonempty}=
          {i : ι | ∃ t:I,dist (e (H i t)) center<radius} := by
        ext index
        constructor
        · rintro ⟨point,⟨parameter,rfl⟩,hpoint⟩
          exact ⟨parameter,hpoint⟩
        · rintro ⟨parameter,hparameter⟩
          exact ⟨e (H index parameter),mem_range_self parameter,hparameter⟩
      simp only [traceCard,←heq,Nat.card_eq_fintype_card,Fintype.card_subtype,Set.mem_ofPred_eq]
    have hb:=hB r M hr hM (by linarith) T hsep hcov (fun i=>range (fun t:I=>e (H i t))) N
      (by
        intro center
        rw [htrace]
        exact hN center) x
    have hb' : Nat.card {i : ι | ∃ t:I,dist (e (H i t)) x<(L+3)*r}≤B*N := by
      simpa only [htrace] using hb
    exact (vertex_near_card_le H e x ((L+3)*r)).trans (Nat.mul_le_mul_left 2 hb')
end CannonCarrierCharging
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.PetalAngle ===
section
section
section
section
namespace CannonPackingGeometry
open Set Metric
noncomputable section
public def petalAngle (s t : ℝ) : ℝ := 2 * Real.arcsin (Real.sqrt (s*t))
@[simp] lemma petalAngle_zero_left (t : ℝ) : petalAngle 0 t = 0 := by
  simp [petalAngle]
@[simp] lemma petalAngle_zero_right (t : ℝ) : petalAngle t 0 = 0 := by
  simp [petalAngle]
lemma petalAngle_continuous : Continuous (fun p : ℝ × ℝ => petalAngle p.1 p.2) := by
  unfold petalAngle
  fun_prop
public def RingData (n : ℕ) (t α : ℕ → ℝ) : Prop :=
  (∀ i, t i ∈ Icc (0:ℝ) 1) ∧
  (∀ i, α i ∈ Icc (0:ℝ) (2*Real.pi)) ∧
  α 0 = 0 ∧ α n = 2*Real.pi ∧ t n = t 0 ∧
  (∀ i, i < n → α (i+1) = α i + petalAngle (t i) (t (i+1))) ∧
  (∀ i, i < n → ∀ j, j < n → i ≠ j →
    Real.cos (α i - α j) ≤ 1-2*t i*t j)
lemma interval_constant (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → f (k+1) = f k) : f b = f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (h b hab (Nat.lt_succ_self b)).trans (ih (fun k hk hk' => h k hk (by omega)))
theorem RingData.first_pos {n : ℕ} {t α : ℕ → ℝ} (h : RingData n t α) : 0 < t 0 := by
  classical
  rcases h with ⟨ht,hα,hzero,hend,htend,hstep,hdisj⟩
  by_contra! hnpos
  have htzero : t 0 = 0 := le_antisymm hnpos (ht 0).1
  have hn : 0 < n := by
    by_contra! hh
    have : n=0 := by omega
    subst n
    linarith [Real.pi_pos]
  have hpos : ∃ i ∈ Finset.range n, 0 < t i := by
    by_contra! hh
    have hall : ∀ i < n, t i = 0 := by
      intro i hi
      exact le_antisymm (hh i (Finset.mem_range.mpr hi)) (ht i).1
    have heq := interval_constant α (Nat.zero_le n) (fun k _ hk => by
      simpa [hall k hk] using hstep k hk)
    linarith [Real.pi_pos]
  let S := (Finset.range n).filter (fun i => 0 < t i)
  have hSne : S.Nonempty := by
    obtain ⟨i,hi,hpi⟩ := hpos
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hpi⟩⟩
  let m := S.min' hSne
  let M := S.max' hSne
  have hm : m ∈ S := Finset.min'_mem S hSne
  have hM : M ∈ S := Finset.max'_mem S hSne
  have hmpos : 0 < t m := (Finset.mem_filter.mp hm).2
  have hMpos : 0 < t M := (Finset.mem_filter.mp hM).2
  have hmn : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hMn : M < n := Finset.mem_range.mp (Finset.mem_filter.mp hM).1
  have hbefore : ∀ i, i < m → t i = 0 := by
    intro i hi
    have hin : i < n := hi.trans hmn
    by_contra hne
    have hp : 0 < t i := lt_of_le_of_ne (ht i).1 (Ne.symm hne)
    have hh : m ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,hp⟩)
    omega
  have hafter : ∀ i, M < i → i ≤ n → t i = 0 := by
    intro i hi hin
    by_cases heq : i=n
    · simpa [heq,htend] using htzero
    · have hil : i < n := lt_of_le_of_ne hin heq
      by_contra hne
      have hp : 0 < t i := lt_of_le_of_ne (ht i).1 (Ne.symm hne)
      have hh : i ≤ M := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil,hp⟩)
      omega
  have hmangle : α m = 0 := by
    have hh := interval_constant α (Nat.zero_le m) (fun k _ hk => by
      simpa [hbefore k hk] using hstep k (hk.trans hmn))
    exact hh.trans hzero
  have hMangle : α M = 2*Real.pi := by
    have hh := interval_constant α hMn.le (fun k hk hkn => by
      simpa [hafter (k+1) (by omega) (by omega)] using hstep k hkn)
    exact hh.symm.trans hend
  by_cases heq : m=M
  · rw [heq,hMangle] at hmangle
    linarith [Real.pi_pos]
  · have hh := hdisj m hmn M hMn heq
    rw [hmangle,hMangle] at hh
    norm_num [Real.cos_two_pi] at hh
    nlinarith [mul_pos hmpos hMpos]
lemma ringData_closed (n : ℕ) : IsClosed {p : (ℕ → ℝ) × (ℕ → ℝ) | RingData n p.1 p.2} := by
  unfold RingData
  simp only [ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
  · simpa only [ofPred_forall,Set.preimage] using isClosed_iInter (fun i : ℕ =>
      isClosed_Icc.preimage (show Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i) by fun_prop))
  · simpa only [ofPred_forall,Set.preimage] using isClosed_iInter (fun i : ℕ =>
      isClosed_Icc.preimage (show Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.2 i) by fun_prop))
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
      isClosed_eq (by fun_prop) (by unfold petalAngle; fun_prop)))
  · simp only [ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
      isClosed_iInter (fun j => isClosed_iInter (fun _ =>
      isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))))))
lemma ringData_compact (n : ℕ) : IsCompact {p : (ℕ → ℝ) × (ℕ → ℝ) | RingData n p.1 p.2} := by
  have ht : IsCompact (pi univ (fun _ : ℕ => Icc (0:ℝ) 1)) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hα : IsCompact (pi univ (fun _ : ℕ => Icc (0:ℝ) (2*Real.pi))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (ht.prod hα).of_isClosed_subset (ringData_closed n)
  intro p hp
  exact ⟨by simpa only [mem_pi,mem_univ,true_implies] using hp.1,
    by simpa only [mem_pi,mem_univ,true_implies] using hp.2.1⟩
theorem exists_ring_constant (n : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ t α : ℕ → ℝ, RingData n t α → c ≤ t 0 := by
  classical
  let K := {p : (ℕ → ℝ) × (ℕ → ℝ) | RingData n p.1 p.2}
  by_cases hK : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := (ringData_compact n).exists_isMinOn hK
      (show ContinuousOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0) K from
        (by fun_prop : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0)).continuousOn)
    exact ⟨p.1 0,RingData.first_pos hp,fun t α h => hmin (show (t,α) ∈ K from h)⟩
  · exact ⟨1,zero_lt_one,fun t α h => (hK ⟨(t,α),h⟩).elim⟩
end
end CannonPackingGeometry
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
lemma RingData.pos {n : ℕ} {t α : ℕ → ℝ} (h : RingData n t α) {i : ℕ} (hi : i<n) : 0<t i := by
  classical
  have hfirst := h.first_pos
  rcases h with ⟨ht,hα,hzero,hend,htend,hstep,hdisj⟩
  by_contra! hnpos
  have hti : t i=0 := le_antisymm hnpos (ht i).1
  have hi0 : 0 < i := by
    by_contra! hh
    have heq : i=0 := by omega
    subst i
    linarith
  let S := (Finset.range i).filter (fun j=>0<t j)
  have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0,hfirst⟩⟩
  let m := S.max' hS
  have hm : m∈S := Finset.max'_mem S hS
  have hmi : m < i := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hmp : 0<t m := (Finset.mem_filter.mp hm).2
  let T := (Finset.Icc (i+1) n).filter (fun j=>0<t j)
  have hT : T.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by rwa [htend]⟩⟩
  let M := T.min' hT
  have hM : M∈T := Finset.min'_mem T hT
  have hiM : i < M := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1; omega
  have hMn : M≤n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).2
  have hMp : 0<t M := (Finset.mem_filter.mp hM).2
  have hnull : ∀ k,m < k → k < M → t k=0 := by
    intro k hmk hkM
    by_cases hki : k=i
    · simpa only [hki] using hti
    by_contra hk
    have hkp : 0<t k := lt_of_le_of_ne (ht k).1 (Ne.symm hk)
    by_cases hki' : k < i
    · have H := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki',hkp⟩)
      change k ≤ m at H
      omega
    · have H := Finset.min'_le T k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hkp⟩)
      change M ≤ k at H
      omega
  have ham : α M=α m := interval_constant α (by omega) (fun k hmk hkM=>by
    by_cases hkm : k=m
    · have H:=hstep k (by omega)
      have hz : t (k+1)=0 := hnull (k+1) (by omega) (by omega)
      simpa only [hz,petalAngle_zero_right,add_zero] using H
    · simpa only [hnull k (by omega) hkM,petalAngle_zero_left,add_zero] using hstep k (by omega))
  by_cases hMn' : M<n
  · have H := hdisj m (by omega) M hMn' (by omega)
    rw [ham,sub_self,Real.cos_zero] at H
    nlinarith [mul_pos hmp hMp]
  · have hMeq : M=n := by omega
    have ham' : α m=2*Real.pi := ham.symm.trans (hMeq ▸ hend)
    by_cases hm0 : m=0
    · rw [hm0,hzero] at ham'; linarith [Real.pi_pos]
    · have H := hdisj m (by omega) 0 (by omega) hm0
      rw [ham',hzero,sub_zero,Real.cos_two_pi] at H
      nlinarith [mul_pos hmp hfirst]
theorem exists_bounded_ring_constant (N : ℕ) : ∃ c : ℝ,0<c ∧ c≤1 ∧
    ∀ n≤N,∀ t α : ℕ → ℝ,RingData n t α → ∀ i<n,c≤t i := by
  classical
  have hex (n : Fin (N+1)) (i : Fin n.val) : ∃ c : ℝ,0<c ∧
      ∀ t α : ℕ → ℝ,RingData n.val t α → c≤t i.val := by
    let K := {p : (ℕ → ℝ) × (ℕ → ℝ) | RingData n.val p.1 p.2}
    by_cases hK : K.Nonempty
    · obtain ⟨p,hp,hmin⟩ := (ringData_compact n.val).exists_isMinOn hK
        (show ContinuousOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i.val) K from (by fun_prop : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i.val)).continuousOn)
      exact ⟨p.1 i.val,RingData.pos hp i.isLt,fun t α h=>hmin (show (t,α)∈K from h)⟩
    · exact ⟨1,zero_lt_one,fun t α h=>(hK ⟨(t,α),h⟩).elim⟩
  choose c hc using hex
  let S := Finset.univ.image (fun p : (n : Fin (N+1)) × Fin n.val=>c p.1 p.2)
  let T := insert 1 S
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hT,?_,Finset.min'_le T 1 (Finset.mem_insert_self _ _),?_⟩
  · have hmem:=Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hmem with h|h
    · rw [h]; exact zero_lt_one
    · obtain ⟨p,-,hp⟩:=Finset.mem_image.mp h
      rw [←hp]; exact (hc p.1 p.2).1
  · intro n hn t α h i hi
    exact (Finset.min'_le T (c ⟨n,by omega⟩ ⟨i,hi⟩)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨⟨n,by omega⟩,⟨i,hi⟩⟩,Finset.mem_univ _,rfl⟩))).trans
        ((hc ⟨n,by omega⟩ ⟨i,hi⟩).2 t α h)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
lemma radius_fraction_mem {r s : ℝ} (hr : 0<r) (hs : 0<s) : s/(r+s)∈Ioo (0:ℝ) 1 :=
  ⟨div_pos hs (add_pos hr hs),(div_lt_one (add_pos hr hs)).mpr (by linarith)⟩
lemma tangent_petal_angle {r s t a : ℝ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) Real.pi)
    (hc : 2*(r+s)*(r+t)*Real.cos a=(r+s)^2+(r+t)^2-(s+t)^2) :
    a=petalAngle (s/(r+s)) (t/(r+t)) := by
  let u:=s/(r+s)
  let v:=t/(r+t)
  have hu : u∈Ioo (0:ℝ) 1 := radius_fraction_mem hr hs
  have hv : v∈Ioo (0:ℝ) 1 := radius_fraction_mem hr ht
  have huv : u*v∈Ioo (0:ℝ) 1 := ⟨mul_pos hu.1 hv.1,lt_trans (mul_lt_mul_of_pos_left hv.2 hu.1) (by simpa using hu.2)⟩
  have hsq : Real.sqrt (u*v)∈Ioo (0:ℝ) 1 := ⟨Real.sqrt_pos.mpr huv.1,(Real.sqrt_lt huv.1.le (by norm_num)).mpr (by nlinarith [huv.2])⟩
  have has : 0<Real.arcsin (Real.sqrt (u*v)) := Real.arcsin_pos.mpr hsq.1
  have hat : Real.arcsin (Real.sqrt (u*v))<Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hsq.2
  apply Real.injOn_cos ⟨ha.1.le,ha.2.le⟩ (show petalAngle u v∈Icc (0:ℝ) Real.pi from ⟨by dsimp [petalAngle]; linarith,by dsimp [petalAngle]; linarith⟩)
  change Real.cos a=Real.cos (2*Real.arcsin (Real.sqrt (u*v)))
  rw [Real.cos_two_mul_eq_one_sub,Real.sin_arcsin (by linarith [hsq.1]) hsq.2.le,Real.sq_sqrt huv.1.le]
  dsimp [u,v]
  field_simp
  nlinarith
lemma fanRay_dist_sq_pair (L α : ℕ → ℝ) (i j : ℕ) :
    dist (fanRay L α i) (fanRay L α j)^2=(L i)^2+(L j)^2-
      2*L i*L j*Real.cos ((∑ k∈Finset.range i,α k)-(∑ k∈Finset.range j,α k)) := by
  have H:=rotate_polar_dist (L i) (L j) (∑ k∈Finset.range i,α k)
    ((∑ k∈Finset.range j,α k)-(∑ k∈Finset.range i,α k))
  simp only [add_sub_cancel] at H
  change dist ((L i:ℂ)*(Circle.exp (∑ k∈Finset.range i,α k):ℂ))
    ((L j:ℂ)*(Circle.exp (∑ k∈Finset.range j,α k):ℂ))^2=_
  rw [H,polar_distance_sq]
  congr 2
  have hh:=Real.cos_neg ((∑ k∈Finset.range i,α k)-(∑ k∈Finset.range j,α k))
  rw [neg_sub] at hh
  exact hh
lemma tangent_nonoverlap_cosine {r s t a D : ℝ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hD : s+t≤D)
    (hc : D^2=(r+s)^2+(r+t)^2-2*(r+s)*(r+t)*Real.cos a) :
    Real.cos a≤1-2*(s/(r+s))*(t/(r+t)) := by
  have hp : 0<(r+s)*(r+t) := mul_pos (add_pos hr hs) (add_pos hr ht)
  apply (mul_le_mul_iff_of_pos_right hp).mp
  have he : (1-2*(s/(r+s))*(t/(r+t)))*((r+s)*(r+t))=(r+s)*(r+t)-2*s*t := by
    field_simp
  rw [he]
  have hsquare : (s+t)^2≤D^2 := sq_le_sq₀ (by positivity) (by linarith) |>.mpr hD
  nlinarith only [hc,hsquare]
theorem actual_fan_ringData {n : ℕ} (hn : 0<n) (r : ℝ) (s α : Fin n → ℝ)
    (hr : 0<r) (hs : ∀ i,0<s i) (hα : ∀ i,α i∈Ioo (0:ℝ) Real.pi)
    (hsum : ∑ i,α i=2*Real.pi)
    (hcos : ∀ i,2*(r+s i)*(r+s (CannonCycleOrder.next hn i))*Real.cos (α i)=
      (r+s i)^2+(r+s (CannonCycleOrder.next hn i))^2-(s i+s (CannonCycleOrder.next hn i))^2)
    (A : ℂ) (B : Fin n → ℂ)
    (hAB : ∀ i,dist A (B i)=r+s i)
    (hBC : ∀ i,dist (B i) (B (CannonCycleOrder.next hn i))=s i+s (CannonCycleOrder.next hn i))
    (hop : ∀ i,orientedArea A (B (CannonCycleOrder.next hn i)) (B i)*
      orientedArea A (B (CannonCycleOrder.next hn i)) (B (CannonCycleOrder.next hn (CannonCycleOrder.next hn i)))<0)
    (hdis : ∀ i j : Fin n,i≠j → s i+s j≤dist (B i) (B j)) :
    ∃ t β : ℕ → ℝ,RingData n t β ∧ ∀ i : Fin n,t i.val=s i/(r+s i) := by
  let nx:=CannonCycleOrder.next hn
  let atN (k:ℕ):Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  have hat (i:Fin n):atN i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hat' (i:Fin n):atN (i.val+1)=nx i := Fin.ext (CannonCycleOrder.next_mod hn i).symm
  let L : ℕ → ℝ := fun k=>r+s (atN k)
  let al : ℕ → ℝ := fun k=>α (atN k)
  let d : ℕ → ℝ := fun k=>s (atN k)+s (nx (atN k))
  have hL (k : ℕ) (_ : k≤n) : 0<L k := add_pos hr (hs _)
  have hd (k : ℕ) (_ : k<n) : 0<d k := add_pos (hs _) (hs _)
  have hal (k : ℕ) (_ : k<n) : al k∈Ioo (0:ℝ) Real.pi := hα _
  have htotal : ∑ k∈Finset.range n,al k=2*Real.pi := by
    rw [Finset.sum_range]
    simpa only [al,hat] using hsum
  have hperiod : L n=L 0 := by simp [L,atN]
  have hcosN (k : ℕ) (hk : k<n) :
      2*L k*L (k+1)*Real.cos (al k)=(L k)^2+(L (k+1))^2-(d k)^2 := by
    have h0:=hat ⟨k,hk⟩
    have h1:=hat' ⟨k,hk⟩
    simp only at h0 h1
    simpa only [L,al,d,h0,h1] using hcos ⟨k,hk⟩
  obtain ⟨e,heA,heB⟩ := cyclic_fan_global_frame n hn L al d hL hd hal htotal hperiod hcosN A B
    (fun i=>by simpa only [L,hat] using hAB i)
    (fun i=>by simpa only [d,hat,nx,fanSucc,CannonCycleOrder.next] using hBC i)
    (fun i=>by simp only [L,hat',hat]; rfl) hop
  let t : ℕ → ℝ := fun k=>s (atN k)/(r+s (atN k))
  let β : ℕ → ℝ := fun k=>∑ j∈Finset.range (min k n),al j
  have halp (j : ℕ) : 0≤al j := (hα (atN j)).1.le
  have hb (k : ℕ) : β k∈Icc (0:ℝ) (2*Real.pi) := by
    refine ⟨Finset.sum_nonneg (fun j _=>halp j),?_⟩
    rw [←htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right k n)) (fun j _ _=>halp j)
  refine ⟨t,β,⟨fun k=>⟨(radius_fraction_mem hr (hs _)).1.le,(radius_fraction_mem hr (hs _)).2.le⟩,
    hb,by simp [β],by simpa [β] using htotal,by simp [t,atN],?_,?_⟩,fun i=>by simp only [t,hat]⟩
  · intro k hk
    dsimp [β]
    rw [min_eq_left (show k+1≤n by omega),min_eq_left hk.le,Finset.sum_range_succ]
    congr 1
    have heq := tangent_petal_angle hr (hs (atN k)) (hs (nx (atN k))) (hα (atN k)) (hcos (atN k))
    have hc : atN (k+1)=nx (atN k) := by
      simpa only [hat (⟨k,hk⟩:Fin n)] using hat' (⟨k,hk⟩:Fin n)
    simpa only [al,t,hc] using heq
  · intro i hi j hj hij
    have hneq : (⟨i,hi⟩:Fin n)≠⟨j,hj⟩ := fun hh=>hij (congrArg Fin.val hh)
    have hD := hdis ⟨i,hi⟩ ⟨j,hj⟩ hneq
    have hsq := fanRay_dist_sq_pair L al i j
    rw [←heB ⟨i,hi⟩,←heB ⟨j,hj⟩,e.dist_eq] at hsq
    have H := tangent_nonoverlap_cosine hr (hs ⟨i,hi⟩) (hs ⟨j,hj⟩) hD
      (by simpa only [L,hat (⟨i,hi⟩:Fin n),hat (⟨j,hj⟩:Fin n)] using hsq)
    simpa only [β,t,min_eq_left hi.le,min_eq_left hj.le,hat (⟨i,hi⟩:Fin n),hat (⟨j,hj⟩:Fin n)] using H
end CannonPackingGeometry
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.SectorRingData ===
section
section
section
section
noncomputable section
namespace CannonPackingGeometry
open Set
public def SectorRingData (n : ℕ) (t α : ℕ → ℝ) : Prop :=
  (∀ i,t i∈Icc (0:ℝ) 1) ∧ (∀ i,α i∈Icc (0:ℝ) Real.pi) ∧
  t 0=1/2 ∧ t n=1/2 ∧ α 0=0 ∧ α n=Real.pi/3 ∧
  (∀ i,i<n → α (i+1)=α i+petalAngle (t i) (t (i+1))) ∧
  ∀ i,i≤n → ∀ j,j≤n → i≠j → Real.cos (α i-α j)≤1-2*t i*t j
lemma SectorRingData.pos {n : ℕ} {t α : ℕ → ℝ} (h : SectorRingData n t α)
    {i : ℕ} (hi : i≤n) : 0<t i := by
  classical
  rcases h with ⟨ht,_hα,ht0,htn,_hzero,_hend,hstep,hdisj⟩
  by_contra! hnpos
  have hti : t i=0 := le_antisymm hnpos (ht i).1
  have hfirst : 0<t 0 := by rw [ht0]; norm_num
  have hlast : 0<t n := by rw [htn]; norm_num
  have hi0 : 0 < i := by
    by_contra! hh
    have heq : i=0 := by omega
    subst i
    linarith
  have hin : i<n := by
    by_contra! hh
    have heq : i=n := by omega
    subst i
    linarith
  let S := (Finset.range i).filter (fun j=>0<t j)
  have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0,hfirst⟩⟩
  let m := S.max' hS
  have hm : m∈S := Finset.max'_mem S hS
  have hmi : m < i := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hmp : 0<t m := (Finset.mem_filter.mp hm).2
  let T := (Finset.Icc (i+1) n).filter (fun j=>0<t j)
  have hT : T.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hlast⟩⟩
  let M := T.min' hT
  have hM : M∈T := Finset.min'_mem T hT
  have hiM : i < M := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1; omega
  have hMn : M≤n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).2
  have hMp : 0<t M := (Finset.mem_filter.mp hM).2
  have hnull : ∀ k,m < k → k < M → t k=0 := by
    intro k hmk hkM
    by_cases hki : k=i
    · simpa only [hki] using hti
    by_contra hk
    have hkp : 0<t k := lt_of_le_of_ne (ht k).1 (Ne.symm hk)
    by_cases hki' : k < i
    · have H := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki',hkp⟩)
      change k ≤ m at H
      omega
    · have H := Finset.min'_le T k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hkp⟩)
      change M ≤ k at H
      omega
  have ham : α M=α m := interval_constant α (by omega) (fun k hmk hkM=>by
    by_cases hkm : k=m
    · have H:=hstep k (by omega)
      have hz : t (k+1)=0 := hnull (k+1) (by omega) (by omega)
      simpa only [hz,petalAngle_zero_right,add_zero] using H
    · simpa only [hnull k (by omega) hkM,petalAngle_zero_left,add_zero] using hstep k (by omega))
  have H := hdisj m (by omega) M hMn (by omega)
  rw [ham,sub_self,Real.cos_zero] at H
  nlinarith [mul_pos hmp hMp]
lemma sectorRingData_closed (n : ℕ) :
    IsClosed {p : (ℕ → ℝ) × (ℕ → ℝ) | SectorRingData n p.1 p.2} := by
  unfold SectorRingData
  simp only [ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))))
  · simpa only [ofPred_forall,Set.preimage] using isClosed_iInter (fun i : ℕ =>
      isClosed_Icc.preimage (show Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i) by fun_prop))
  · simpa only [ofPred_forall,Set.preimage] using isClosed_iInter (fun i : ℕ =>
      isClosed_Icc.preimage (show Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.2 i) by fun_prop))
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _hi =>
      isClosed_eq (by fun_prop) (by unfold petalAngle; fun_prop)))
  · simp only [ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _hi =>
      isClosed_iInter (fun j => isClosed_iInter (fun _hj =>
      isClosed_iInter (fun _hij => isClosed_le (by fun_prop) (by fun_prop))))))
lemma sectorRingData_compact (n : ℕ) :
    IsCompact {p : (ℕ → ℝ) × (ℕ → ℝ) | SectorRingData n p.1 p.2} := by
  have ht : IsCompact (pi univ (fun _ : ℕ => Icc (0:ℝ) 1)) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hα : IsCompact (pi univ (fun _ : ℕ => Icc (0:ℝ) Real.pi)) := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (ht.prod hα).of_isClosed_subset (sectorRingData_closed n)
  intro p hp
  exact ⟨by simpa only [mem_pi,mem_univ,true_implies] using hp.1,
    by simpa only [mem_pi,mem_univ,true_implies] using hp.2.1⟩
theorem exists_bounded_sector_constant (N : ℕ) : ∃ c : ℝ,0<c ∧ c≤1 ∧
    ∀ n≤N,∀ t α : ℕ → ℝ,SectorRingData n t α → ∀ i≤n,c≤t i := by
  classical
  have hex (n : Fin (N+1)) (i : Fin (n.val+1)) : ∃ c : ℝ,0<c ∧
      ∀ t α : ℕ → ℝ,SectorRingData n.val t α → c≤t i.val := by
    let K := {p : (ℕ → ℝ) × (ℕ → ℝ) | SectorRingData n.val p.1 p.2}
    by_cases hK : K.Nonempty
    · obtain ⟨p,hp,hmin⟩ := (sectorRingData_compact n.val).exists_isMinOn hK
        (show ContinuousOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i.val) K from (by fun_prop : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i.val)).continuousOn)
      exact ⟨p.1 i.val,SectorRingData.pos hp (by omega),fun t α h=>hmin (show (t,α)∈K from h)⟩
    · exact ⟨1,zero_lt_one,fun t α h=>(hK ⟨(t,α),h⟩).elim⟩
  choose c hc using hex
  let S := Finset.univ.image (fun p : (n : Fin (N+1)) × Fin (n.val+1)=>c p.1 p.2)
  let T := insert 1 S
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hT,?_,Finset.min'_le T 1 (Finset.mem_insert_self _ _),?_⟩
  · have hmem:=Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hmem with h|h
    · rw [h]; exact zero_lt_one
    · obtain ⟨p,-,hp⟩:=Finset.mem_image.mp h
      rw [←hp]; exact (hc p.1 p.2).1
  · intro n hn t α h i hi
    let nn : Fin (N+1) := ⟨n,by omega⟩
    let ii : Fin (nn.val+1) := ⟨i,by change i<n+1; omega⟩
    exact (Finset.min'_le T (c nn ii)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨nn,ii⟩,Finset.mem_univ _,rfl⟩))).trans
        ((hc nn ii).2 t α h)
end CannonPackingGeometry
end
end
section
noncomputable section
namespace CannonPackingGeometry
open Set
theorem actual_open_fan_sectorData {n : ℕ} (hn : 0<n) (r : ℝ) (s α : ℕ → ℝ)
    (hr : 0<r) (hs : ∀ i,0<s i) (hα : ∀ i,i<n → α i∈Ioo (0:ℝ) Real.pi)
    (hsum : ∑ i∈Finset.range n,α i=Real.pi/3) (hs0 : s 0=r) (hsn : s n=r)
    (hcos : ∀ i,i<n →2*(r+s i)*(r+s (i+1))*Real.cos (α i)=
      (r+s i)^2+(r+s (i+1))^2-(s i+s (i+1))^2)
    (A : ℂ) (B : ℕ → ℂ)
    (hAB : ∀ i,i≤n →dist A (B i)=r+s i)
    (hBC : ∀ i,i<n →dist (B i) (B (i+1))=s i+s (i+1))
    (hop : ∀ i,i+1<n → orientedArea A (B (i+1)) (B i)*
      orientedArea A (B (i+1)) (B (i+2))<0)
    (hdis : ∀ i,i≤n →∀ j,j≤n →i≠j →s i+s j≤dist (B i) (B j)) :
    ∃ t β : ℕ → ℝ,SectorRingData n t β ∧ ∀ i≤n,t i=s i/(r+s i) := by
  let L : ℕ → ℝ := fun k=>r+s k
  let d : ℕ → ℝ := fun k=>s k+s (k+1)
  obtain ⟨e,_heA,heB⟩ := open_fan_global_frame n hn L α d
    (fun k _hk=>add_pos hr (hs _)) (fun k _hk=>add_pos (hs _) (hs _)) hα hcos A B hAB hBC hop
  let t : ℕ → ℝ := fun k=>s (min k n)/(r+s (min k n))
  let β : ℕ → ℝ := fun k=>∑ j∈Finset.range (min k n),α j
  have hb (k : ℕ) : β k∈Icc (0:ℝ) Real.pi := by
    have hsmall : min k n≤n := min_le_right _ _
    have hle : β k≤Real.pi/3 := by
      rw [←hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsmall)
        (fun j hj _=>(hα j (Finset.mem_range.mp hj)).1.le)
    refine ⟨Finset.sum_nonneg (fun j hj=>(hα j (lt_of_lt_of_le (Finset.mem_range.mp hj) hsmall)).1.le),?_⟩
    linarith [Real.pi_pos]
  refine ⟨t,β,⟨fun k=>⟨(radius_fraction_mem hr (hs _)).1.le,(radius_fraction_mem hr (hs _)).2.le⟩,
    hb,?_,?_,by simp [β],by simpa [β] using hsum,?_,?_⟩,fun i hi=>by simp only [t,min_eq_left hi]⟩
  · simp only [t,zero_min,hs0]
    field_simp
    ring
  · simp only [t,min_self,hsn]
    field_simp
    ring
  · intro k hk
    dsimp [β]
    rw [min_eq_left (show k+1≤n by omega),min_eq_left hk.le,Finset.sum_range_succ]
    congr 1
    simpa only [t,min_eq_left hk.le,min_eq_left (show k+1≤n by omega)] using
      tangent_petal_angle hr (hs k) (hs (k+1)) (hα k hk) (hcos k hk)
  · intro i hi j hj hij
    have hsq := fanRay_dist_sq_pair L α i j
    rw [←heB i hi,←heB j hj,e.dist_eq] at hsq
    have H := tangent_nonoverlap_cosine hr (hs i) (hs j) (hdis i hi j hj hij) hsq
    simpa only [β,t,min_eq_left hi,min_eq_left hj] using H
end CannonPackingGeometry
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.InteriorRadiusControl ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
theorem DevelopedFaces.interior_radius_control (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hpack : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v →
      B.radius u+B.radius v≤dist (z u) (z v))
    (N : ℕ) (c : ℝ) (hc : 0<c)
    (hring : ∀ n≤N,∀ t α : ℕ → ℝ,RingData n t α → ∀ i<n,c≤t i)
    {q v : ℂ} {j : ι} (hq : Vertex F q) (hqo : q∉faceVertices F out)
    (hdegree : Nat.card (IncidentEdges F q)≤N) (hv : Spans (F j) q v) :
    c*B.radius q≤B.radius v := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hinner (d : IncidentFaces F q) : d.val≠out := by
    intro hd
    exact hqo ((mem_faceVertices F _ _).mpr ⟨hq,hd ▸ d.property⟩)
  have hmem (d : IncidentFaces F q) : q∈faceVertices F d.val := (mem_faceVertices F _ _).mpr ⟨hq,d.property⟩
  have hsum : (∑ d : IncidentFaces F q,B.angle d.val q)=2*Real.pi := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>q∈closure (face F d)) (fun d=>B.angle d q)
    have hzz : (∑ d : {d : Faces F // ¬q∈closure (face F d)},B.angle d.val q)=0 := by
      apply Finset.sum_eq_zero
      intro d hd
      exact B.angle_zero _ _ (fun h=>d.property ((mem_faceVertices F _ _).mp h).2)
    rw [hzz,add_zero,B.angle_sum q hq,if_neg hqo] at hh
    exact hh
  obtain ⟨n,hn,e,a,hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let nx:=CannonCycleOrder.next hn
  have hnxi (i : Fin n) : nx i≠i := CannonCycleOrder.next_ne hn hn2 i
  have exist_w (i : Fin n) : ∃w,Spans (F (e i).val) q w := vertex_spans F hF hq (e i).property
  choose w hw using exist_w
  have hwinj : Function.Injective w := by
    intro i j hij
    have hh:=spans_edge_unique F hF (hw i) (hij ▸ hw j)
    exact e.injective (Subtype.ext hh)
  have hww (i : Fin n) : w i≠w (nx i) := fun hh=>hnxi i (hwinj hh).symm
  have hm (i : Fin n) : q∈faceVertices F (a i).val ∧ w i∈faceVertices F (a i).val ∧ w (nx i)∈faceVertices F (a i).val := by
    refine ⟨hmem (a i),?_,?_⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw i).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hei i) (hw i).mem_right⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw (nx i)).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hen i) (hw (nx i)).mem_right⟩
  have len (d : IncidentFaces F q) {u v : ℂ}
      (hu : u∈faceVertices F d.val) (hv : v∈faceVertices F d.val) (huv : u≠v) :
      dist (z u) (z v)=B.radius u+B.radius v := by
    rw [hz d.val (hinner d) u hu,hz d.val (hinner d) v hv]
    exact B.lengths d.val u hu v hv huv
  have hop (i : Fin n) : orientedArea (z q) (z (w (nx i))) (z (w i))*
      orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i))))<0 := by
    let j := (e (nx i)).val
    have had : (a i).val≠(a (nx i)).val := fun hh=>hnxi i (a.injective (Subtype.ext hh)).symm
    have hq0 : q∈faceVertices F (a (nx i)).val := (hm (nx i)).1
    have hw0 : w (nx i)∈faceVertices F (a (nx i)).val := (hm (nx i)).2.1
    have hsp : Spans (F j) q (w (nx i)) := hw (nx i)
    rcases hsp with ⟨he0,he1⟩|⟨he0,he1⟩
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner _) (hinner _) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he0]; exact (hw i).ne.symm) (by rw [he1]; exact hww i)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
        (by rw [he1]; exact (hww (nx i)).symm)
      rw [he0,he1,←hz _ (hinner _) _ hq0,←hz _ (hinner _) _ hw0,
        ←hz _ (hinner _) _ (hm i).2.1,←hz _ (hinner _) _ (hm (nx i)).2.2] at H
      exact H
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner _) (hinner _) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he1]; exact hww i) (by rw [he0]; exact (hw i).ne.symm)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he1]; exact (hww (nx i)).symm)
        (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
      rw [he0,he1,←hz _ (hinner _) _ hq0,←hz _ (hinner _) _ hw0,
        ←hz _ (hinner _) _ (hm i).2.1,←hz _ (hinner _) _ (hm (nx i)).2.2] at H
      have hs : orientedArea (z (w (nx i))) (z q) (z (w i))*
          orientedArea (z (w (nx i))) (z q) (z (w (nx (nx i))))=
          orientedArea (z q) (z (w (nx i))) (z (w i))*
          orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i)))) := by
        rw [orientedArea_swap_first (z (w (nx i))) (z q) (z (w i)),
          orientedArea_swap_first (z (w (nx i))) (z q) (z (w (nx (nx i)))),neg_mul_neg]
      rw [hs] at H
      exact H
  obtain ⟨t,β,hdata,hfrac⟩ := actual_fan_ringData hn (B.radius q) (fun i=>B.radius (w i))
    (fun i=>B.angle (a i).val q) (B.radius_pos q) (fun i=>B.radius_pos _)
    (fun i=>B.angle_pos _ (hinner _) q (hm i).1)
    ((a.sum_comp (fun d=>B.angle d.val q)).trans hsum)
    (fun i=>B.cosine _ (hinner _) q (hm i).1 _ (hm i).2.1 _ (hm i).2.2
      (hw i).ne (hw (nx i)).ne (hww i)) (z q) (fun i=>z (w i))
    (fun i=>len (a i) (hm i).1 (hm i).2.1 (hw i).ne)
    (fun i=>len (a i) (hm i).2.1 (hm i).2.2 (hww i)) hop
    (fun i j hij=>hpack _ (hw i).vertex_right _ (hw j).vertex_right (fun hh=>hij (hwinj hh)))
  have hnN : n≤N := by
    have he := Nat.card_congr e
    rw [Nat.card_fin] at he
    omega
  let k : Fin n := e.symm ⟨j,hv.mem_left⟩
  have heq : (e k).val=j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hv.mem_left⟩)
  have hwv : w k=v := (heq ▸ hw k).other_unique hv
  have H := hring n hnN t β hdata k.val k.isLt
  rw [hfrac k,hwv] at H
  have H' := (le_div_iff₀ (add_pos (B.radius_pos q) (B.radius_pos v))).mp H
  nlinarith [mul_pos hc (B.radius_pos v)]
theorem exists_interior_radius_constant (N : ℕ) : ∃ c : ℝ,0<c ∧ c≤1 ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (F : ι → Arc ℂ) [Fintype (Faces F)] (out : Faces F) (B : DevelopedFaces F out),
      Pairwise (fun i j=>Compatible (F i) (F j)) →
      ∀ Q : Finset (ℂ × ℂ),(∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2) →
      (∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) →
      ∀ z : ℂ → ℂ,(∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) →
      (∀ u,Vertex F u → ∀ v,Vertex F v → u≠v →B.radius u+B.radius v≤dist (z u) (z v)) →
      ∀ q v j,Vertex F q → q∉faceVertices F out → Nat.card (IncidentEdges F q)≤N →
        Spans (F j) q v → c*B.radius q≤B.radius v := by
  obtain ⟨c,hc,hc1,hring⟩ := exists_bounded_ring_constant N
  refine ⟨c,hc,hc1,?_⟩
  intro ι _ _ _ F _ out B hF Q hQ hK z hz hpack q v j hq hqo hdeg hv
  exact B.interior_radius_control hF Q hQ hK z hz hpack N c hc hring hq hqo hdeg hv
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
theorem DevelopedFaces.boundary_corner_equation (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1))
    (O : FacialCycle F out) {q : ℂ} (hq : Vertex F q) (hqo : q∈faceVertices F out) :
    ∃ u v : ℂ,u∈faceVertices F out ∧ v∈faceVertices F out ∧ q≠u ∧ q≠v ∧ u≠v ∧
      (B.radius q)^2+B.radius q*(B.radius u+B.radius v)=3*B.radius u*B.radius v := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hmem (d : IncidentFaces F q) : q∈faceVertices F d.val := (mem_faceVertices F _ _).mpr ⟨hq,d.property⟩
  have hsum : (∑ d : IncidentFaces F q,B.angle d.val q)=Real.pi/3 := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>q∈closure (face F d)) (fun d=>B.angle d q)
    have hzz : (∑ d : {d : Faces F // ¬q∈closure (face F d)},B.angle d.val q)=0 := by
      apply Finset.sum_eq_zero
      intro d hd
      exact B.angle_zero _ _ (fun h=>d.property ((mem_faceVertices F _ _).mp h).2)
    rw [hzz,add_zero,B.angle_sum q hq,if_pos hqo] at hh
    exact hh
  obtain ⟨n,hn,e,a,hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let o : Fin n := a.symm ⟨out,((mem_faceVertices F _ _).mp hqo).2⟩
  have ho : (a o).val=out := by simp [o]
  have hinner (i : Fin n) (hi : i≠o) : (a i).val≠out := by
    intro H
    exact hi (a.injective (Subtype.ext (H.trans ho.symm)))
  let nx:=CannonCycleOrder.next hn
  have hnxi (i : Fin n) : nx i≠i := CannonCycleOrder.next_ne hn hn2 i
  have exist_w (i : Fin n) : ∃w,Spans (F (e i).val) q w := vertex_spans F hF hq (e i).property
  choose w hw using exist_w
  have hwinj : Function.Injective w := by
    intro i j hij
    have hh:=spans_edge_unique F hF (hw i) (hij ▸ hw j)
    exact e.injective (Subtype.ext hh)
  have hww (i : Fin n) : w i≠w (nx i) := fun hh=>hnxi i (hwinj hh).symm
  have hm (i : Fin n) : q∈faceVertices F (a i).val ∧ w i∈faceVertices F (a i).val ∧ w (nx i)∈faceVertices F (a i).val := by
    refine ⟨hmem (a i),?_,?_⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw i).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hei i) (hw i).mem_right⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw (nx i)).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hen i) (hw (nx i)).mem_right⟩
  have hop (i : Fin n) (hi : i≠o) (hni : nx i≠o) : orientedArea (z q) (z (w (nx i))) (z (w i))*
      orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i))))<0 := by
    let j := (e (nx i)).val
    have had : (a i).val≠(a (nx i)).val := fun hh=>hnxi i (a.injective (Subtype.ext hh)).symm
    have hq0 : q∈faceVertices F (a (nx i)).val := (hm (nx i)).1
    have hw0 : w (nx i)∈faceVertices F (a (nx i)).val := (hm (nx i)).2.1
    have hsp : Spans (F j) q (w (nx i)) := hw (nx i)
    rcases hsp with ⟨he0,he1⟩|⟨he0,he1⟩
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner i hi) (hinner (nx i) hni) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he0]; exact (hw i).ne.symm) (by rw [he1]; exact hww i)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
        (by rw [he1]; exact (hww (nx i)).symm)
      rw [he0,he1,←hz _ (hinner (nx i) hni) _ hq0,←hz _ (hinner (nx i) hni) _ hw0,
        ←hz _ (hinner i hi) _ (hm i).2.1,←hz _ (hinner (nx i) hni) _ (hm (nx i)).2.2] at H
      exact H
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner i hi) (hinner (nx i) hni) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he1]; exact hww i) (by rw [he0]; exact (hw i).ne.symm)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he1]; exact (hww (nx i)).symm)
        (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
      rw [he0,he1,←hz _ (hinner (nx i) hni) _ hq0,←hz _ (hinner (nx i) hni) _ hw0,
        ←hz _ (hinner i hi) _ (hm i).2.1,←hz _ (hinner (nx i) hni) _ (hm (nx i)).2.2] at H
      have hs : orientedArea (z (w (nx i))) (z q) (z (w i))*
          orientedArea (z (w (nx i))) (z q) (z (w (nx (nx i))))=
          orientedArea (z q) (z (w (nx i))) (z (w i))*
          orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i)))) := by
        rw [orientedArea_swap_first (z (w (nx i))) (z q) (z (w i)),
          orientedArea_swap_first (z (w (nx i))) (z q) (z (w (nx (nx i)))),neg_mul_neg]
      rw [hs] at H
      exact H
  let rot := CannonCycleOrder.cutOrder hn o
  have hrnext (k : ℕ) : rot (k+1)=nx (rot k) := CannonCycleOrder.cutOrder_next hn o k
  have hrne (k : ℕ) (hk : k<n-1) : rot k≠o := CannonCycleOrder.cutOrder_ne hn o hk
  have hr0 : rot 0=nx o := CannonCycleOrder.cutOrder_first hn o
  have hrn : rot (n-1)=o := CannonCycleOrder.cutOrder_last hn o
  have hab (i : Fin n) : dist (z q) (z (w i))=B.radius q+B.radius (w i) := by
    have H:=hlen (e i).val
    rcases hw i with ⟨h0,h1⟩|⟨h0,h1⟩
    · simpa only [h0,h1] using H
    · simpa only [h0,h1,dist_comm,add_comm] using H
  have hbc (i : Fin n) (hi : i≠o) :
      dist (z (w i)) (z (w (nx i)))=B.radius (w i)+B.radius (w (nx i)) := by
    rw [hz _ (hinner i hi) _ (hm i).2.1,hz _ (hinner i hi) _ (hm i).2.2]
    exact B.lengths _ _ (hm i).2.1 _ (hm i).2.2 (hww i)
  have ht : ∑ k∈Finset.range (n-1),B.angle (a (rot k)).val q=Real.pi/3 := by
    rw [CannonCycleOrder.sum_cutOrder hn o (fun i=>B.angle (a i).val q) (by rw [ho]; exact B.angle_out q)]
    exact (a.sum_comp (fun d=>B.angle d.val q)).trans hsum
  let L : ℕ → ℝ := fun k=>B.radius q+B.radius (w (rot k))
  let α : ℕ → ℝ := fun k=>B.angle (a (rot k)).val q
  let dd : ℕ → ℝ := fun k=>B.radius (w (rot k))+B.radius (w (rot (k+1)))
  obtain ⟨E,hEq,hEw⟩:=open_fan_global_frame (n-1) (by omega) L α dd
    (fun k hk=>add_pos (B.radius_pos _) (B.radius_pos _))
    (fun k hk=>add_pos (B.radius_pos _) (B.radius_pos _))
    (fun k hk=>B.angle_pos _ (hinner _ (hrne k hk)) q (hm _).1)
    (fun k hk=>by
      dsimp [L,α,dd]
      rw [hrnext]
      exact B.cosine _ (hinner _ (hrne k hk)) q (hm _).1 _ (hm _).2.1 _ (hm _).2.2
        (hw _).ne (hw _).ne (hww _))
    (z q) (fun k=>z (w (rot k))) (fun k hk=>hab _)
    (fun k hk=>by dsimp [dd]; rw [hrnext]; exact hbc _ (hrne k hk))
    (fun k hk=>by
      have hstep : rot (k+2)=nx (nx (rot k)) := by rw [show k+2=(k+1)+1 by omega,hrnext,hrnext]
      rw [hstep,hrnext]
      exact hop _ (hrne k (by omega)) (by rw [←hrnext]; exact hrne (k+1) hk))
  have hu : w (rot 0)∈faceVertices F out := by rw [hr0,←ho]; exact (hm o).2.2
  have hv : w (rot (n-1))∈faceVertices F out := by rw [hrn,←ho]; exact (hm o).2.1
  have huv : w (rot 0)≠w (rot (n-1)) := by rw [hr0,hrn]; exact (hww o).symm
  refine ⟨w (rot 0),w (rot (n-1)),hu,hv,(hw _).ne,(hw _).ne,huv,?_⟩
  have hd := O.developed_length hu hv huv z B.radius hlen
  have H:=fanRay_dist_sq_pair L α 0 (n-1)
  rw [←hEw 0 (by omega),←hEw (n-1) le_rfl,E.dist_eq,hd] at H
  have htotal : ∑ k∈Finset.range (n-1),α k=Real.pi/3 := ht
  simp only [Finset.range_zero,Finset.sum_empty,htotal,zero_sub,Real.cos_neg,Real.cos_pi_div_three] at H
  dsimp [L] at H
  nlinarith only [H]
theorem DevelopedFaces.outer_radius_eq (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1))
    (O : FacialCycle F out) :
    ∀ u∈faceVertices F out,∀ v∈faceVertices F out,B.radius u=B.radius v := by
  classical
  have hn : (faceVertices F out).Nonempty := by rw [O.vertices]; simp
  obtain ⟨q,hq,hmax⟩ := (faceVertices F out).exists_max_image B.radius hn
  obtain ⟨u,v,hu,hv,hqu,hqv,huv,H⟩ := B.boundary_corner_equation hF Q hQ hK z hz hlen O
    ((mem_faceVertices F _ _).mp hq).1 hq
  have hsu : B.radius u≤B.radius q := hmax u hu
  have hsv : B.radius v≤B.radius q := hmax v hv
  have hsquare : B.radius u*B.radius v≤(B.radius q)^2 := by
    simpa only [pow_two] using mul_le_mul hsu hsv (B.radius_pos v).le (B.radius_pos q).le
  have hru : B.radius q=B.radius u := by
    have hmul := mul_le_mul_of_nonneg_left hsv (B.radius_pos u).le
    have htemp : B.radius q*B.radius v≤B.radius u*B.radius v := by nlinarith only [H,hsquare,hmul]
    exact le_antisymm ((mul_le_mul_iff_of_pos_right (B.radius_pos v)).mp htemp) hsu
  have hrv : B.radius q=B.radius v := by
    rw [←hru] at H
    have htemp : B.radius q*(B.radius q-B.radius v)=0 := by nlinarith only [H]
    exact sub_eq_zero.mp ((mul_eq_zero.mp htemp).resolve_left (B.radius_pos q).ne')
  have hcard : (faceVertices F out).card=3 := by
    rw [O.vertices]
    simp [O.ab,O.bc,O.ac]
  have hsub : ({q,u,v}:Finset ℂ)⊆faceVertices F out := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have heq : ({q,u,v}:Finset ℂ)=faceVertices F out := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard]
    simp [hqu,hqv,huv])
  have hall : ∀ x∈faceVertices F out,B.radius x=B.radius q := by
    intro x hx
    rw [←heq] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rfl
    · exact hru.symm
    · exact hrv.symm
  exact fun u hu v hv=>(hall u hu).trans (hall v hv).symm
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.BoundaryRadiusControl ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval CannonFaceIncidence CannonPackingGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)] {out : Faces F}
open scoped Classical
theorem DevelopedFaces.boundary_radius_control (B : DevelopedFaces F out)
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (hz : ∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1))
    (hpack : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v →
      B.radius u+B.radius v≤dist (z u) (z v))
    (O : FacialCycle F out)
    (N : ℕ) (c : ℝ) (hc : 0<c)
    (hring : ∀ n≤N,∀ t α : ℕ → ℝ,SectorRingData n t α → ∀ i≤n,c≤t i)
    {q v : ℂ} {j : ι} (hq : Vertex F q) (hqo : q∈faceVertices F out)
    (hdegree : Nat.card (IncidentEdges F q)≤N) (hv : Spans (F j) q v) :
    c*B.radius q≤B.radius v := by
  classical
  let _ : LocallyConnectedSpace ((⋃ i,range (F i))ᶜ : Set ℂ) :=
    (isClosed_iUnion_of_finite fun i=>(F i).compact_range.isClosed).isOpen_compl.locallyConnectedSpace
  let _ : DiscreteTopology (ConnectedComponents ((⋃ i,range (F i))ᶜ : Set ℂ)) := inferInstance
  have hmem (d : IncidentFaces F q) : q∈faceVertices F d.val := (mem_faceVertices F _ _).mpr ⟨hq,d.property⟩
  have hsum : (∑ d : IncidentFaces F q,B.angle d.val q)=Real.pi/3 := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun d : Faces F=>q∈closure (face F d)) (fun d=>B.angle d q)
    have hzz : (∑ d : {d : Faces F // ¬q∈closure (face F d)},B.angle d.val q)=0 := by
      apply Finset.sum_eq_zero
      intro faceIndex _
      exact B.angle_zero _ _ (fun membership=>faceIndex.property ((mem_faceVertices F _ _).mp membership).2)
    rw [hzz,add_zero,B.angle_sum q hq,if_pos hqo] at hh
    exact hh
  obtain ⟨n,hn,e,a,hn2,hei,hen⟩ := vertexLink_order F hF Q hQ hK hq
  let o : Fin n := a.symm ⟨out,((mem_faceVertices F _ _).mp hqo).2⟩
  have ho : (a o).val=out := by simp [o]
  have hinner (i : Fin n) (hi : i≠o) : (a i).val≠out := by
    intro H
    exact hi (a.injective (Subtype.ext (H.trans ho.symm)))
  let nx:=CannonCycleOrder.next hn
  have hnxi (i : Fin n) : nx i≠i := CannonCycleOrder.next_ne hn hn2 i
  have exist_w (i : Fin n) : ∃w,Spans (F (e i).val) q w := vertex_spans F hF hq (e i).property
  choose w hw using exist_w
  have hwinj : Function.Injective w := by
    intro i j hij
    have hh:=spans_edge_unique F hF (hw i) (hij ▸ hw j)
    exact e.injective (Subtype.ext hh)
  have hww (i : Fin n) : w i≠w (nx i) := fun hh=>hnxi i (hwinj hh).symm
  have hm (i : Fin n) : q∈faceVertices F (a i).val ∧ w i∈faceVertices F (a i).val ∧ w (nx i)∈faceVertices F (a i).val := by
    refine ⟨hmem (a i),?_,?_⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw i).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hei i) (hw i).mem_right⟩
    · exact (mem_faceVertices F _ _).mpr ⟨(hw (nx i)).vertex_right,
        region_edge_in_closure F hF Q hQ ConnectedComponents.continuous_coe (hen i) (hw (nx i)).mem_right⟩
  have hop (i : Fin n) (hi : i≠o) (hni : nx i≠o) : orientedArea (z q) (z (w (nx i))) (z (w i))*
      orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i))))<0 := by
    let j := (e (nx i)).val
    have had : (a i).val≠(a (nx i)).val := fun hh=>hnxi i (a.injective (Subtype.ext hh)).symm
    have hq0 : q∈faceVertices F (a (nx i)).val := (hm (nx i)).1
    have hw0 : w (nx i)∈faceVertices F (a (nx i)).val := (hm (nx i)).2.1
    have hsp : Spans (F j) q (w (nx i)) := hw (nx i)
    rcases hsp with ⟨he0,he1⟩|⟨he0,he1⟩
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner i hi) (hinner (nx i) hni) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he0]; exact (hw i).ne.symm) (by rw [he1]; exact hww i)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
        (by rw [he1]; exact (hww (nx i)).symm)
      rw [he0,he1,←hz _ (hinner (nx i) hni) _ hq0,←hz _ (hinner (nx i) hni) _ hw0,
        ←hz _ (hinner i hi) _ (hm i).2.1,←hz _ (hinner (nx i) hni) _ (hm (nx i)).2.2] at H
      exact H
    · have H := B.opposite j (a i).val (a (nx i)).val had (hinner i hi) (hinner (nx i) hni) (hen i) (hei (nx i))
        (w i) (hm i).2.1 (by rw [he1]; exact hww i) (by rw [he0]; exact (hw i).ne.symm)
        (w (nx (nx i))) (hm (nx i)).2.2 (by rw [he1]; exact (hww (nx i)).symm)
        (by rw [he0]; exact (hw (nx (nx i))).ne.symm)
      rw [he0,he1,←hz _ (hinner (nx i) hni) _ hq0,←hz _ (hinner (nx i) hni) _ hw0,
        ←hz _ (hinner i hi) _ (hm i).2.1,←hz _ (hinner (nx i) hni) _ (hm (nx i)).2.2] at H
      have hs : orientedArea (z (w (nx i))) (z q) (z (w i))*
          orientedArea (z (w (nx i))) (z q) (z (w (nx (nx i))))=
          orientedArea (z q) (z (w (nx i))) (z (w i))*
          orientedArea (z q) (z (w (nx i))) (z (w (nx (nx i)))) := by
        rw [orientedArea_swap_first (z (w (nx i))) (z q) (z (w i)),
          orientedArea_swap_first (z (w (nx i))) (z q) (z (w (nx (nx i)))),neg_mul_neg]
      rw [hs] at H
      exact H
  let rot := CannonCycleOrder.cutOrder hn o
  have hrnext (k : ℕ) : rot (k+1)=nx (rot k) := CannonCycleOrder.cutOrder_next hn o k
  have hrne (k : ℕ) (hk : k<n-1) : rot k≠o := CannonCycleOrder.cutOrder_ne hn o hk
  have hr0 : rot 0=nx o := CannonCycleOrder.cutOrder_first hn o
  have hrn : rot (n-1)=o := CannonCycleOrder.cutOrder_last hn o
  have hab (i : Fin n) : dist (z q) (z (w i))=B.radius q+B.radius (w i) := by
    have H:=hlen (e i).val
    rcases hw i with ⟨h0,h1⟩|⟨h0,h1⟩
    · simpa only [h0,h1] using H
    · simpa only [h0,h1,dist_comm,add_comm] using H
  have hbc (i : Fin n) (hi : i≠o) :
      dist (z (w i)) (z (w (nx i)))=B.radius (w i)+B.radius (w (nx i)) := by
    rw [hz _ (hinner i hi) _ (hm i).2.1,hz _ (hinner i hi) _ (hm i).2.2]
    exact B.lengths _ _ (hm i).2.1 _ (hm i).2.2 (hww i)
  have ht : ∑ k∈Finset.range (n-1),B.angle (a (rot k)).val q=Real.pi/3 := by
    rw [CannonCycleOrder.sum_cutOrder hn o (fun i=>B.angle (a i).val q) (by rw [ho]; exact B.angle_out q)]
    exact (a.sum_comp (fun d=>B.angle d.val q)).trans hsum
  have hu0 : w (rot 0)∈faceVertices F out := by rw [hr0,←ho]; exact (hm o).2.2
  have hun : w (rot (n-1))∈faceVertices F out := by rw [hrn,←ho]; exact (hm o).2.1
  have hequal := B.outer_radius_eq hF Q hQ hK z hz hlen O
  obtain ⟨t,β,hdata,hfrac⟩ := actual_open_fan_sectorData (show 0<n-1 by omega) (B.radius q)
    (fun k=>B.radius (w (rot k))) (fun k=>B.angle (a (rot k)).val q)
    (B.radius_pos q) (fun index=>B.radius_pos (w (rot index)))
    (fun k hk=>B.angle_pos _ (hinner _ (hrne k hk)) q (hm _).1) ht
    (hequal _ hu0 q hqo) (hequal _ hun q hqo)
    (fun k hk=>by
      rw [hrnext]
      exact B.cosine _ (hinner _ (hrne k hk)) q (hm _).1 _ (hm _).2.1 _ (hm _).2.2
        (hw _).ne (hw _).ne (hww _)) (z q) (fun k=>z (w (rot k))) (fun index _=>hab (rot index))
    (fun k hk=>by rw [hrnext]; exact hbc _ (hrne k hk))
    (fun k hk=>by
      have hstep : rot (k+2)=nx (nx (rot k)) := by rw [show k+2=(k+1)+1 by omega,hrnext,hrnext]
      rw [hstep,hrnext]
      exact hop _ (hrne k (by omega)) (by rw [←hrnext]; exact hrne (k+1) hk))
    (fun k hk l hl hkl=>hpack _ (hw _).vertex_right _ (hw _).vertex_right (by
      intro hh
      exact hkl (CannonCycleOrder.cutOrder_inj hn o (by omega) (by omega) (hwinj hh))))
  have hnN : n-1≤N := by
    have he := Nat.card_congr e
    rw [Nat.card_fin] at he
    omega
  let i : Fin n := e.symm ⟨j,hv.mem_left⟩
  have heq : (e i).val=j := congrArg Subtype.val (e.apply_symm_apply ⟨j,hv.mem_left⟩)
  have hwv : w i=v := (heq ▸ hw i).other_unique hv
  have hcover : ∃ k,k≤n-1 ∧ rot k=i := by
    by_cases hi : i=o
    · exact ⟨n-1,le_rfl,hrn.trans hi.symm⟩
    · obtain ⟨k,hk,he⟩:=CannonCycleOrder.cutOrder_cover hn o i hi
      exact ⟨k,hk.le,he⟩
  obtain ⟨k,hk,hki⟩:=hcover
  have H := hring (n-1) hnN t β hdata k hk
  rw [hfrac k hk,hki,hwv] at H
  have H' := (le_div_iff₀ (add_pos (B.radius_pos q) (B.radius_pos v))).mp H
  nlinarith [mul_pos hc (B.radius_pos v)]
theorem exists_global_radius_constant (N : ℕ) : ∃ c : ℝ,0<c ∧ c≤1 ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (F : ι → Arc ℂ) [Fintype (Faces F)] (out : Faces F) (B : DevelopedFaces F out),
      Pairwise (fun i j=>Compatible (F i) (F j)) →
      ∀ Q : Finset (ℂ × ℂ),(∀ i,range (F i)⊆⋃ p∈Q,segment ℝ p.1 p.2) →
      (∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) →
      ∀ z : ℂ → ℂ,(∀ d,d≠out → ∀ q∈faceVertices F d,z q=B.chart d q) →
      (∀ i,dist (z (F i 0)) (z (F i 1))=B.radius (F i 0)+B.radius (F i 1)) →
      (∀ u,Vertex F u → ∀ v,Vertex F v → u≠v →B.radius u+B.radius v≤dist (z u) (z v)) →
      FacialCycle F out →
      ∀ q v j,Vertex F q → Nat.card (IncidentEdges F q)≤N →
        Spans (F j) q v → c*B.radius q≤B.radius v := by
  obtain ⟨ci,hci,hci1,hringi⟩ := exists_bounded_ring_constant N
  obtain ⟨cb,hcb,_,hringb⟩ := exists_bounded_sector_constant N
  refine ⟨min ci cb,lt_min hci hcb,(min_le_left _ _).trans hci1,?_⟩
  intro ι _ _ _ F _ out B hF Q hQ hK z hz hlen hpack O q v j hq hdeg hv
  by_cases hqo : q∈faceVertices F out
  · exact (mul_le_mul_of_nonneg_right (min_le_right ci cb) (B.radius_pos q).le).trans
      (B.boundary_radius_control hF Q hQ hK z hz hlen hpack O N cb hcb hringb hq hqo hdeg hv)
  · exact (mul_le_mul_of_nonneg_right (min_le_left ci cb) (B.radius_pos q).le).trans
      (B.interior_radius_control hF Q hQ hK z hz hpack N ci hci hringi hq hqo hdeg hv)
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.BoundaryFiniteSphereRealizations ===
section
section
section
section
noncomputable section
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence
open scoped OnePoint
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
open scoped Classical
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_finite_sphere_realizations (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ M L r₀ : ℝ,1≤M ∧ 1≤L ∧ 0<r₀ ∧ ∃ N : ℕ, ∃ c : ℝ,0<c ∧ c≤1 ∧ ∃ kr kc : ℕ,
    ∀ r : ℝ,0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T,∀ y∈T,x≠y → r≤dist x y) →
      (∀ x : Boundary D,∃ y∈T,dist x y≤r) →
      ∀ p : Boundary D,p∉T →
      ∃ e : ℂ → Boundary D,IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ) (H : κ → Arc ℂ),
        Pairwise (fun i j=>Compatible (H i) (H j)) ∧
        ∃ Q : Finset (ℂ × ℂ),(∀ i,range (H i)⊆⋃q∈Q,segment ℝ q.1 q.2) ∧
        (T:Set (Boundary D))⊆e '' (⋃ i,range (H i)) ∧
        (∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q})) ∧
        (∀ i,∀ t s : I,dist (e (H i t)) (e (H i s))≤M*r) ∧
        (∀ d,∀ z∈closure (face H d),∀ w∈closure (face H d),dist (e z) (e w)≤L*r) ∧
        (∀ d,∀ x∈compactifiedFace H e d,∀ y∈compactifiedFace H e d,dist x y≤L*r) ∧
        (∀ x : Boundary D,Nat.card {i : κ | ∃ t:I,dist (e (H i t)) x<2*M*r}≤N) ∧
        (∀ x : Boundary D,(T.filter (fun y=>dist x y<(L+3)*r)).card≤kr) ∧
        (∀ x : Boundary D,Nat.card {v : ℂ | Vertex H v ∧ dist (e v) x<(L+3)*r}≤kc) ∧
        (∀ v : ℂ,Nat.card {i : κ | v∈range (H i)}≤N) ∧
        (∀ d : Faces H,(faceVertices H d).card=3) ∧
        ∃ _ : Fintype (Faces H),∃ out : Faces H,
          (∀ d,d≠out → IsCompact (closure (face H d))) ∧
          ∃ B : DevelopedFaces H out, ∃ z : ℂ → ℂ,
            (∀ d,d≠out → ∀ q∈faceVertices H d,z q=B.chart d q) ∧
            (∀ i,dist (z (H i 0)) (z (H i 1))=B.radius (H i 0)+B.radius (H i 1)) ∧
            (∀ u,Vertex H u → ∀ v,Vertex H v → u≠v → B.radius u+B.radius v≤dist (z u) (z v)) ∧
            (∀ j,∀ u v,Spans (H j) u v → c*B.radius u≤B.radius v ∧ c*B.radius v≤B.radius u) ∧
            (∀ d,∀ v∈faceVertices H d,faceHull H z d⊆closedBall (z v) ((1+c⁻¹)*B.radius v)) ∧
            ∃ J : OnePoint ℂ≃ₜOnePoint ℂ,
              (∀ x∈frontier (faceHull H z out),J (x:OnePoint ℂ)=(x:OnePoint ℂ)) ∧
              J '' ((↑) '' faceHull H z out : Set (OnePoint ℂ))=
                (((↑) '' interior (faceHull H z out) : Set (OnePoint ℂ)))ᶜ ∧
              ∃ f : C(Boundary D,OnePoint ℂ),Function.Surjective f ∧
                (∀ d : Faces H,d≠out → MapsTo f (compactifiedFace H e d) ((↑) '' faceHull H z d)) ∧
                MapsTo f (compactifiedFace H e out)
                  (J '' ((↑) '' faceHull H z out : Set (OnePoint ℂ))) ∧
                (∀ i t,f (e (H i t))=((Path.segment (z (H i 0)) (z (H i 1)) t:ℂ):OnePoint ℂ)) ∧
                (∀ x y : Boundary D,f x=f y → dist x y≤2*(L*r)) ∧
                (∀ S : Set (OnePoint ℂ),IsPreconnected S →
                  IsPreconnected (⋃ (d : {d : Faces H // (S∩sphereTile H z out d).Nonempty}),
                    compactifiedFace H e d.val)) ∧
                (∀ S : Set (OnePoint ℂ),f ⁻¹' S⊆
                  ⋃ (d : {d : Faces H // (S∩sphereTile H z out d).Nonempty}),
                    compactifiedFace H e d.val) ∧
                (∀ a : Fin 3 → Boundary D,(∀ i j,i≠j → 2*(L*r)<dist (a i) (a j)) →
                  ∃ N : OnePoint ℂ≃ₜOnePoint ℂ,N∈CannonMobius.biholomorphic ∧
                    ∃ g : C(Boundary D,OnePoint ℂ),(∀ x,g x=N (f x)) ∧ Function.Surjective g ∧
                      (∀ i,g (a i)=CannonMobius.std i) ∧
                      (∀ x y,g x=g y → dist x y≤2*(L*r))) := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨M,L,r₀,hM,hL,hr₀,N,hgraph⟩ := boundary_uniform_circle_packing D hδ φ
  obtain ⟨c,hc,hc1,hcgraph⟩ := exists_global_radius_constant N
  obtain ⟨Q₀,C,_hQ₀,hC,hpoly⟩:=relative_polynomial_packing D hδ
  have hpolypack : CannonPacking.PolynomialPacking (X:=Boundary D) Q₀ C:=hpoly
  obtain ⟨kr,kc,hcharge⟩:=CannonCarrierCharging.uniform_original_charging_counts Q₀ C L hpolypack hC.le hL N
  have hL4 : 0<L+4 := by linarith
  refine ⟨M,L,min r₀ ((L+4)⁻¹),hM,hL,lt_min hr₀ (inv_pos.mpr hL4),N,c,hc,hc1,kr,kc,?_⟩
  intro r hr hrs T hsep hcover p hp
  have hrs₀ : r≤r₀:=hrs.trans (min_le_left _ _)
  have hscale : (L+4)*r≤1 := by
    have hh:=mul_le_mul_of_nonneg_left (hrs.trans (min_le_right _ _)) hL4.le
    simpa only [mul_inv_cancel₀ hL4.ne'] using hh
  obtain ⟨e,he,heR,κ,hκ,hκd,hκn,H,hH,Q,hQ,hT,hK,hE,hD,hN,hdeg,htri,hfaces,hpack⟩ :=
    hgraph r hr hrs₀ T hsep hcover p hp
  let _ : Fintype κ := hκ
  let _ : DecidableEq κ := hκd
  let _ : Nonempty κ := hκn
  let _ : Fintype (Faces H) := hfaces
  obtain ⟨hrow,hcol⟩:=hcharge r M hr hM hscale T hsep hcover H e hN
  obtain ⟨out,hout⟩:=outer_face_compact_others H
  obtain ⟨B,-⟩:=hpack out
  obtain ⟨z,hz,hlen,hdis,J,hJ,hJI,f,hf,hfin,hfout,hfedge⟩:=B.spherical_realization hH Q hQ hK htri hout
  obtain ⟨O⟩:=facialCycle_exists H hH Q hQ hK out (htri out)
  have hring : ∀ j u v,Spans (H j) u v → c*B.radius u≤B.radius v ∧ c*B.radius v≤B.radius u := by
    intro j u v huv
    exact ⟨hcgraph H out B hH Q hQ hK z hz hlen hdis O u v j huv.vertex_left (hdeg u) huv,
      hcgraph H out B hH Q hQ hK z hz hlen hdis O v u j huv.vertex_right (hdeg v) huv.symm⟩
  let E : OnePoint ℂ≃ₜBoundary D:=OnePoint.equivOfIsEmbeddingOfRangeEq p e he.isEmbedding heR
  let g : C(Boundary D,OnePoint ℂ):=f.comp ⟨E.symm,E.symm.continuous⟩
  have hge (x : ℂ) : g (e x)=f (x:OnePoint ℂ) := by
    change f (E.symm (E (x:OnePoint ℂ)))=f (x:OnePoint ℂ)
    rw [E.symm_apply_apply]
  have hfin' (d : Faces H) (hd : d≠out) :
      MapsTo g (compactifiedFace H e d) ((↑) '' faceHull H z d) := by
    apply compactifiedFace_mapsTo H e g d _
    · exact ((((faceVertices H d).finite_toSet.image z).isCompact_convexHull ℝ).image
        OnePoint.continuous_coe).isClosed
    · intro x hx
      simpa only [Function.comp_apply,hge] using hfin d hd hx
  have hfout' : MapsTo g (compactifiedFace H e out)
      (J '' ((↑) '' faceHull H z out : Set (OnePoint ℂ))) := by
    apply compactifiedFace_mapsTo H e g out _
    · exact (((((faceVertices H out).finite_toSet.image z).isCompact_convexHull ℝ).image
        OnePoint.continuous_coe).image J.continuous).isClosed
    · intro x hx
      simpa only [Function.comp_apply,hge] using hfout hx
  have hmaps (d : Faces H) : MapsTo g (compactifiedFace H e d) (sphereTile H z out d) := by
    by_cases hd : d=out
    · subst d
      simpa [sphereTile,hJI] using hfout'
    · simpa only [sphereTile,if_neg hd] using hfin' d hd
  have hdiam := fun d=>compactifiedFace_dist_bound H e d (L*r) (hD d)
  obtain ⟨hcycles,hinter,hfill⟩:=B.hull_geometry hH Q hQ hK htri z hz
  have hdense : DenseRange e := by
    have hd : DenseRange (E ∘ ((↑):ℂ → OnePoint ℂ)) :=
      E.surjective.denseRange.comp OnePoint.denseRange_coe E.continuous
    exact hd
  have hcorner (d : Faces H) : (faceVertices H d).Nonempty := by
    rw [←Finset.card_pos,htri d]
    norm_num
  have hsourcecover := (compactified_face_interiors_cover H hH Q hQ hcorner e he p heR hdense).1
  have hfiber := sphere_realization_fiber_bound e he.continuous g hsourcecover z B.radius B.radius_pos
      hlen hdis hcycles hinter hfill hmaps (L*r) hdiam
  refine ⟨e,he,heR,κ,hκ,hκd,hκn,H,hH,Q,hQ,hT,hK,hE,hD,hdiam,hN,hrow,hcol,hdeg,htri,hfaces,out,hout,
    B,z,hz,hlen,hdis,hring,?_,J,hJ,hJI,g,hf.comp E.symm.surjective,hfin',hfout',?_,hfiber,?_,?_,?_⟩
  · intro d v hv
    obtain ⟨C⟩:=facialCycle_exists H hH Q hQ hK d (htri d)
    exact C.hull_radius_bound z B.radius B.radius_pos c hc hlen hring hv
  · intro i t
    rw [hge,hfedge]
  · intro S hS
    exact sphere_carrier_preconnected e he.continuous z B.radius B.radius_pos hlen hdis
      hcycles hinter hfill S hS
  · exact CannonFiniteCarrier.preimage_subset_carrier _ _ g hsourcecover hmaps
  · intro a ha
    exact CannonMobius.normalize_finite_realization g (hf.comp E.symm.surjective) (2*(L*r)) hfiber a ha
end CannonRelease
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.NormalizePackingCenters ===
section
section
section
section
noncomputable section
namespace CannonMobius
open Set Metric Topology
open scoped OnePoint
theorem normalize_packing_centers {ν : Type*}
    (z : ν → ℂ) (r : ν → ℝ) (hr : ∀ v,0<r v)
    (hsep : ∀ u v,u≠v → r u+r v≤dist (z u) (z v))
    (b : Fin 3 → ν) (hb : Function.Injective b) :
    ∃ N : Sphere ≃ₜ Sphere,N∈biholomorphic ∧
      (∀ i,N ((z (b i):ℂ):Sphere)=std i) ∧
      (∀ v,IsOpen (N '' ((↑) '' ball (z v) (r v) : Set Sphere))) ∧
      Pairwise (fun u v=>Disjoint (N '' ((↑) '' ball (z u) (r u) : Set Sphere))
        (N '' ((↑) '' ball (z v) (r v) : Set Sphere))) ∧
      (∀ v,∃ i j : Fin 3,i≠j ∧
        std i∉N '' ((↑) '' ball (z v) (r v) : Set Sphere) ∧
        std j∉N '' ((↑) '' ball (z v) (r v) : Set Sphere)) := by
  have hz : Function.Injective z := by
    intro u v huv
    by_contra hne
    have hh:=hsep u v hne
    rw [huv,dist_self] at hh
    linarith [hr u,hr v]
  let t : Triple:=⟨fun i=>(z (b i):Sphere),OnePoint.coe_injective.comp (hz.comp hb)⟩
  obtain ⟨M,hM,hMt⟩:=exists_triple_normalizer t
  let N : Sphere ≃ₜ Sphere:=M.symm
  have hN (i : Fin 3) : N (z (b i):Sphere)=std i := by
    have H : M (std i)=(z (b i):Sphere):=congrArg (fun t : Triple=>t.val i) hMt
    dsimp only [N]
    rw [←H,M.symm_apply_apply]
  have hout {v : ν} {i : Fin 3} (hi : b i≠v) :
      std i∉N '' ((↑) '' ball (z v) (r v) : Set Sphere) := by
    rintro ⟨_,⟨w,hw,rfl⟩,hew⟩
    have hcoe : (w:Sphere)=(z (b i):Sphere):=N.injective (hew.trans (hN i).symm)
    have hew : w=z (b i):=OnePoint.coe_injective hcoe
    rw [hew] at hw
    have hh:=hsep (b i) v hi
    have hh':=mem_ball.mp hw
    linarith [hr (b i)]
  refine ⟨N,biholomorphic.inv_mem hM,hN,?_,?_,?_⟩
  · intro v
    exact N.isOpenMap _ (OnePoint.isOpenMap_coe _ isOpen_ball)
  · intro u v huv
    apply disjoint_left.mpr
    rintro q ⟨_,⟨w,hwu,rfl⟩,hwq⟩ ⟨_,⟨w',hwv,rfl⟩,hwq'⟩
    have heq : w=w' := OnePoint.coe_injective (N.injective (hwq.trans hwq'.symm))
    subst w'
    have h1:=mem_ball.mp hwu
    have h2:=mem_ball.mp hwv
    have ht:=dist_triangle (z u) w (z v)
    rw [dist_comm (z u) w] at ht
    have hh:=hsep u v huv
    linarith
  · intro v
    have hx : ∃ i j : Fin 3,i≠j ∧ b i≠v ∧ b j≠v := by
      by_cases h0 : b 0=v
      · refine ⟨1,2,by decide,?_,?_⟩ <;> intro h
        · have hh:=hb (h.trans h0.symm)
          exact (by decide : (1:Fin 3)≠0) hh
        · have hh:=hb (h.trans h0.symm)
          exact (by decide : (2:Fin 3)≠0) hh
      · by_cases h1 : b 1=v
        · refine ⟨0,2,by decide,h0,?_⟩
          intro h
          have hh:=hb (h.trans h1.symm)
          exact (by decide : (2:Fin 3)≠1) hh
        · exact ⟨0,1,by decide,h0,h1⟩
    obtain ⟨i,j,hij,hi,hj⟩:=hx
    exact ⟨i,j,hij,hout hi,hout hj⟩
end CannonMobius
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.GraphVerticesDenseOriginal ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval
variable {X ι : Type*} [MetricSpace X] [Fintype ι]
omit [Fintype ι] in
lemma graph_vertices_dense_from_original_net (H : ι → Arc ℂ) (e : ℂ → X)
    (T : Finset X) (r M : ℝ)
    (hT : (T : Set X)⊆e '' (⋃ i,range (H i)))
    (hcover : ∀ x : X,∃ y∈T,dist x y≤r)
    (hE : ∀ i,∀ t s:I,dist (e (H i t)) (e (H i s))≤M*r) :
    ∀ x : X,∃ v : GraphVertices H,dist x (e v.val)≤(1+M)*r := by
  intro x
  obtain ⟨y,hy,hxy⟩:=hcover x
  obtain ⟨z,hz,hez⟩:=hT hy
  obtain ⟨i,t,rfl⟩:=mem_iUnion.mp hz
  refine ⟨⟨H i 0,⟨i,Or.inl rfl⟩⟩,?_⟩
  have hh:=dist_triangle x (e (H i t)) (e (H i 0))
  have ht:=hE i t 0
  rw [hez] at hh ht
  change dist x (e (H i 0)) ≤ (1+M)*r
  nlinarith
omit [Fintype ι] in
lemma separated_graph_marks (H : ι → Arc ℂ) (e : ℂ → X)
    (T : Finset X) (r M s0 : ℝ) (a : Fin 3 → X)
    (hT : (T : Set X)⊆e '' (⋃ i,range (H i)))
    (hcover : ∀ x : X,∃ y∈T,dist x y≤r)
    (hE : ∀ i,∀ t s:I,dist (e (H i t)) (e (H i s))≤M*r)
    (ha : ∀ i j,i≠j → s0≤dist (a i) (a j)) (hs0 : 2*((1+M)*r)<s0) :
    ∃ b : Fin 3 → GraphVertices H,Function.Injective b ∧
      ∀ i,dist (a i) (e (b i).val)≤(1+M)*r := by
  choose b hb using fun i=>graph_vertices_dense_from_original_net H e T r M hT hcover hE (a i)
  refine ⟨b,?_,hb⟩
  intro i j hij
  by_contra hne
  have hd:=dist_triangle (a i) (e (b i).val) (a j)
  have hj:=hb j
  rw [←hij,dist_comm (a j) (e (b i).val)] at hj
  have hi:=hb i
  have hs:=ha i j hne
  linarith
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.RealizationVertex ===
section
section
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology unitInterval
open scoped OnePoint
variable {X ι : Type*} [MetricSpace X] [Fintype ι]
omit [MetricSpace X] [Fintype ι] in
lemma realization_at_vertex (H : ι → Arc ℂ) (e : ℂ → X)
    (z : ℂ → ℂ) (f : X → OnePoint ℂ)
    (hfedge : ∀ i t,f (e (H i t))=((Path.segment (z (H i 0))
      (z (H i 1)) t:ℂ):OnePoint ℂ)) (v : GraphVertices H) :
    f (e v.val)=(z v.val:OnePoint ℂ) := by
  obtain ⟨i,hi|hi⟩:=v.property
  · rw [←hi,hfedge]
    simp
  · rw [←hi,hfedge]
    simp
omit [Fintype ι] in
theorem packing_center_normalized_realization (H : ι → Arc ℂ) (e : ℂ → X)
    (T : Finset X) (mesh M sep : ℝ) (a : Fin 3 → X)
    (hT : (T : Set X)⊆e '' (⋃ i,range (H i)))
    (hcover : ∀ x : X,∃ y∈T,dist x y≤ mesh)
    (hE : ∀ i,∀ t s:I,dist (e (H i t)) (e (H i s))≤M*mesh)
    (ha : ∀ i j,i≠j → sep≤dist (a i) (a j)) (hsep : 2*((1+M)*mesh)<sep)
    (z : ℂ → ℂ) (rad : ℂ → ℝ) (hr : ∀ v,Vertex H v → 0<rad v)
    (hdis : ∀ u,Vertex H u → ∀ v,Vertex H v → u≠v → rad u+rad v≤dist (z u) (z v))
    (f : C(X,OnePoint ℂ)) (hfs : Function.Surjective f)
    (hfedge : ∀ i t,f (e (H i t))=((Path.segment (z (H i 0))
      (z (H i 1)) t:ℂ):OnePoint ℂ)) :
    ∃ b : Fin 3 → GraphVertices H,Function.Injective b ∧
      (∀ i,dist (a i) (e (b i).val)≤(1+M)*mesh) ∧
      ∃ N : OnePoint ℂ≃ₜOnePoint ℂ,N∈CannonMobius.biholomorphic ∧
        ∃ g : C(X,OnePoint ℂ),(∀ x,g x=N (f x)) ∧ Function.Surjective g ∧
          (∀ i,g (e (b i).val)=CannonMobius.std i) ∧
          (∀ v : GraphVertices H,IsOpen
            (N '' ((↑) '' ball (z v.val) (rad v.val) : Set (OnePoint ℂ)))) ∧
          Pairwise (fun u v : GraphVertices H=>Disjoint
            (N '' ((↑) '' ball (z u.val) (rad u.val) : Set (OnePoint ℂ)))
            (N '' ((↑) '' ball (z v.val) (rad v.val) : Set (OnePoint ℂ)))) ∧
          (∀ v : GraphVertices H,∃ i j : Fin 3,i≠j ∧
            CannonMobius.std i∉N '' ((↑) '' ball (z v.val) (rad v.val) : Set (OnePoint ℂ)) ∧
            CannonMobius.std j∉N '' ((↑) '' ball (z v.val) (rad v.val) : Set (OnePoint ℂ))) := by
  obtain ⟨b,hb,hba⟩:=separated_graph_marks H e T mesh M sep a hT hcover hE ha hsep
  obtain ⟨N,hN,hNb,hNo,hNd,hNmarks⟩:=CannonMobius.normalize_packing_centers
    (fun v : GraphVertices H=>z v.val) (fun v=>rad v.val) (fun v=>hr v.val v.property)
    (fun u v huv=>hdis u.val u.property v.val v.property (fun h=>huv (Subtype.ext h))) b hb
  let g : C(X,OnePoint ℂ):=⟨fun x=>N (f x),N.continuous.comp f.continuous⟩
  refine ⟨b,hb,hba,N,hN,g,fun x=>rfl,N.surjective.comp hfs,?_,hNo,hNd,hNmarks⟩
  intro i
  change N (f (e (b i).val))=CannonMobius.std i
  rw [realization_at_vertex H e z f hfedge]
  exact hNb i
end CannonEmbeddedArc.Arc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.Weights ===
section
section
section
section
section
noncomputable section
open scoped InnerProductSpace
open Set
namespace CannonDuality
variable {ι : Type*} [Fintype ι]
public abbrev Weights (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
public def Nonnegative (w : Weights ι) : Prop := ∀ i, 0 ≤ w i
public def Admissible (V : Set (Weights ι)) (w : Weights ι) : Prop :=
  Nonnegative w ∧ ∀ v ∈ V, 1 ≤ ⟪w, v⟫_ℝ
public def Modulus (V : Set (Weights ι)) : ℝ :=
  sInf {e : ℝ | ∃ w : Weights ι, Admissible V w ∧ e = ‖w‖ ^ 2}
lemma inner_bound_convexHull {V : Set (Weights ι)} {w : Weights ι} {c : ℝ}
    (h : ∀ v ∈ V, c ≤ ⟪w, v⟫_ℝ) :
    ∀ v ∈ convexHull ℝ V, c ≤ ⟪w, v⟫_ℝ := by
  apply convexHull_min h
  intro x hx y hy a b ha hb hab
  change c ≤ ⟪w, a • x + b • y⟫_ℝ
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  change c ≤ ⟪w, x⟫_ℝ at hx
  change c ≤ ⟪w, y⟫_ℝ at hy
  calc
    c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ⟪w, x⟫_ℝ + b * ⟪w, y⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
lemma nonnegative_convexHull {V : Set (Weights ι)}
    (h : ∀ v ∈ V, Nonnegative v) :
    ∀ v ∈ convexHull ℝ V, Nonnegative v := by
  apply convexHull_min h
  intro x hx y hy a b ha hb hab i
  change 0 ≤ a * x i + b * y i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
theorem exists_dual_minimizer (V : Finset (Weights ι)) (hne : V.Nonempty)
    (hnonneg : ∀ v ∈ V, Nonnegative v)
    (hpositive : ∀ v ∈ V, 1 ≤ ∑ i, v i) :
    ∃ P ∈ convexHull ℝ (V : Set (Weights ι)),
      Nonnegative P ∧ P ≠ 0 ∧ ∀ v ∈ V, ‖P‖ ^ 2 ≤ ⟪P, v⟫_ℝ := by
  have hK : (convexHull ℝ (V : Set (Weights ι))).Nonempty :=
    hne.to_set.mono (subset_convexHull ℝ _)
  obtain ⟨P, hP, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hK
    ((V.finite_toSet.isCompact_convexHull ℝ).isComplete)
    (convex_convexHull ℝ _) (0 : Weights ι)
  refine ⟨P, hP, nonnegative_convexHull hnonneg P hP, ?_, ?_⟩
  · let one : Weights ι := (WithLp.toLp 2 fun _ => (1 : ℝ))
    have hsum : ∀ v ∈ (V : Set (Weights ι)), 1 ≤ ⟪one, v⟫_ℝ := by
      intro v hv
      simpa [one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hpositive v hv
    have hb := inner_bound_convexHull hsum P hP
    intro hz
    norm_num [hz] at hb
  · have hproj := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _)
      hP).mp hmin
    intro v hv
    have hi := hproj v (subset_convexHull ℝ _ hv)
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hi
    linarith
lemma normalized_admissible {V : Set (Weights ι)} {P : Weights ι}
    (hP : Nonnegative P) (hPne : P ≠ 0)
    (hdual : ∀ v ∈ V, ‖P‖ ^ 2 ≤ ⟪P, v⟫_ℝ) :
    Admissible V ((‖P‖ ^ 2)⁻¹ • P) := by
  have hp : 0 < ‖P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPne)
  constructor
  · intro i
    change 0 ≤ (‖P‖ ^ 2)⁻¹ * P i
    exact mul_nonneg (inv_nonneg.mpr hp.le) (hP i)
  · intro v hv
    rw [real_inner_smul_left]
    calc
      1 = (‖P‖ ^ 2)⁻¹ * ‖P‖ ^ 2 := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (‖P‖ ^ 2)⁻¹ * ⟪P, v⟫_ℝ :=
        mul_le_mul_of_nonneg_left (hdual v hv) (inv_nonneg.mpr hp.le)
lemma normalized_energy {P : Weights ι} (hPne : P ≠ 0) :
    ‖(‖P‖ ^ 2)⁻¹ • P‖ ^ 2 = (‖P‖ ^ 2)⁻¹ := by
  have hp : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hPne
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
lemma admissible_energy_lower {V : Set (Weights ι)} {P : Weights ι}
    (hP : P ∈ convexHull ℝ V) (hPne : P ≠ 0)
    {w : Weights ι} (hw : Admissible V w) :
    (‖P‖ ^ 2)⁻¹ ≤ ‖w‖ ^ 2 := by
  have hpair : 1 ≤ ⟪w, P⟫_ℝ := inner_bound_convexHull hw.2 P hP
  have hcs := real_inner_mul_inner_self_le w P
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have hprod : 1 ≤ ‖w‖ ^ 2 * ‖P‖ ^ 2 := by nlinarith
  have hp : 0 < ‖P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPne)
  simpa only [one_div] using (div_le_iff₀ hp).mpr hprod
theorem modulus_eq_inverse_dual_energy (V : Finset (Weights ι)) (hne : V.Nonempty)
    (hnonneg : ∀ v ∈ V, Nonnegative v)
    (hpositive : ∀ v ∈ V, 1 ≤ ∑ i, v i) :
    ∃ P ∈ convexHull ℝ (V : Set (Weights ι)),
      Nonnegative P ∧ P ≠ 0 ∧
      Modulus (V : Set (Weights ι)) = (‖P‖ ^ 2)⁻¹ ∧
      Admissible (V : Set (Weights ι)) ((‖P‖ ^ 2)⁻¹ • P) := by
  obtain ⟨P, hP, hnon, hneP, hdual⟩ := exists_dual_minimizer V hne hnonneg hpositive
  have hadm := normalized_admissible hnon hneP hdual
  have henergy := normalized_energy hneP
  refine ⟨P, hP, hnon, hneP, ?_, hadm⟩
  apply le_antisymm
  · apply csInf_le
    · use 0
      rintro _ ⟨w, _, rfl⟩
      exact sq_nonneg ‖w‖
    · exact ⟨_, hadm, henergy.symm⟩
  · apply le_csInf
    · exact ⟨_, _, hadm, rfl⟩
    · rintro e ⟨w, hw, rfl⟩
      exact admissible_energy_lower hP hneP hw
theorem crossing_dual_weights (V : Finset (Weights ι)) (W : Set (Weights ι))
    (hne : V.Nonempty) (hnonneg : ∀ v ∈ V, Nonnegative v)
    (hpositive : ∀ v ∈ V, 1 ≤ ∑ i, v i)
    (hcross : ∀ w ∈ W, ∀ v ∈ V, 1 ≤ ⟪w, v⟫_ℝ) :
    ∃ P : Weights ι, Admissible W P ∧
      ‖P‖ ^ 2 = (Modulus (V : Set (Weights ι)))⁻¹ := by
  obtain ⟨P, hP, hnon, hneP, hmod, _⟩ :=
    modulus_eq_inverse_dual_energy V hne hnonneg hpositive
  refine ⟨P, ⟨hnon, ?_⟩, ?_⟩
  · intro w hw
    rw [real_inner_comm]
    exact inner_bound_convexHull (hcross w hw) P hP
  · rw [hmod, inv_inv]
end CannonDuality
namespace CannonCells
open Set CannonDuality
open scoped InnerProductSpace
variable {X ι : Type*} [Fintype ι]
public noncomputable def indices (C : ι → Set X) (A : Set X) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => (A ∩ C i).Nonempty)
public noncomputable def weight (s : Finset ι) : Weights ι := by
  classical
  exact WithLp.toLp 2 (fun i => if i ∈ s then (1:ℝ) else 0)
public noncomputable def incidence (C : ι → Set X) (A : Set X) : Weights ι :=
  weight (indices C A)
public noncomputable def familyVectors (C : ι → Set X) (F : Set (Set X)) : Finset (Weights ι) :=
  ((Set.toFinite (indices C '' F)).toFinset).image weight
lemma mem_indices (C : ι → Set X) (A : Set X) (i : ι) :
    i ∈ indices C A ↔ (A ∩ C i).Nonempty := by
  classical
  simp [indices]
lemma mem_familyVectors (C : ι → Set X) (F : Set (Set X)) (v : Weights ι) :
    v ∈ familyVectors C F ↔ ∃ A ∈ F, incidence C A = v := by
  classical
  simp only [familyVectors,Finset.mem_image,Set.Finite.mem_toFinset,Set.mem_image,incidence]
  constructor
  · rintro ⟨s,⟨A,hA,rfl⟩,hv⟩
    exact ⟨A,hA,hv⟩
  · rintro ⟨A,hA,hv⟩
    exact ⟨indices C A,⟨A,hA,rfl⟩,hv⟩
lemma incidence_nonnegative (C : ι → Set X) (A : Set X) : Nonnegative (incidence C A) := by
  classical
  intro i
  change 0 ≤ if i ∈ indices C A then (1:ℝ) else 0
  split <;> norm_num
lemma incidence_at (C : ι → Set X) (A : Set X) {i : ι} (hi : (A ∩ C i).Nonempty) :
    incidence C A i = 1 := by
  classical
  change (if i ∈ indices C A then (1:ℝ) else 0) = 1
  rw [if_pos ((mem_indices C A i).mpr hi)]
lemma incidence_positive (C : ι → Set X) (hC : ∀ x, ∃ i, x ∈ C i)
    {A : Set X} (hA : A.Nonempty) : 1 ≤ ∑ i, incidence C A i := by
  classical
  obtain ⟨x,hx⟩ := hA
  obtain ⟨i,hi⟩ := hC x
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => incidence_nonnegative C A j)
    (Finset.mem_univ i)
  rwa [incidence_at C A ⟨x,hx,hi⟩] at h
lemma incidence_cross (C : ι → Set X) (hC : ∀ x, ∃ i, x ∈ C i)
    {A B : Set X} (hAB : (A ∩ B).Nonempty) :
    1 ≤ ⟪incidence C A,incidence C B⟫_ℝ := by
  classical
  obtain ⟨x,hxA,hxB⟩ := hAB
  obtain ⟨i,hi⟩ := hC x
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,dotProduct]
  have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    mul_nonneg (incidence_nonnegative C B j) (incidence_nonnegative C A j)) (Finset.mem_univ i)
  rw [incidence_at C A ⟨x,hxA,hi⟩,incidence_at C B ⟨x,hxB,hi⟩,one_mul] at hh
  exact hh
public noncomputable def modulus (C : ι → Set X) (F : Set (Set X)) : ℝ :=
  Modulus (familyVectors C F : Set (Weights ι))
lemma admissible_iff (C : ι → Set X) (F : Set (Set X)) (w : Weights ι) :
    Admissible (familyVectors C F : Set (Weights ι)) w ↔
      Nonnegative w ∧ ∀ A ∈ F, 1 ≤ ∑ i ∈ indices C A, w i := by
  classical
  have hinner (A : Set X) : ⟪w,incidence C A⟫_ℝ = ∑ i ∈ indices C A, w i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [incidence,weight,dotProduct]
  constructor
  · rintro ⟨hn,hw⟩
    refine ⟨hn,fun A hA => ?_⟩
    rw [← hinner]
    exact hw _ ((mem_familyVectors C F _).mpr ⟨A,hA,rfl⟩)
  · rintro ⟨hn,hw⟩
    refine ⟨hn,?_⟩
    intro v hv
    obtain ⟨A,hA,rfl⟩ := (mem_familyVectors C F v).mp hv
    rw [hinner]
    exact hw A hA
lemma familyVectors_nonempty (C : ι → Set X) {F : Set (Set X)} (hF : F.Nonempty) :
    (familyVectors C F).Nonempty := by
  obtain ⟨A,hA⟩ := hF
  exact ⟨incidence C A,(mem_familyVectors C F _).mpr ⟨A,hA,rfl⟩⟩
theorem modulus_minimum (C : ι → Set X) (hC : ∀ x, ∃ i, x ∈ C i)
    {F : Set (Set X)} (hF : F.Nonempty) (hFn : ∀ A ∈ F, A.Nonempty) :
    0 < modulus C F ∧ ∃ w : Weights ι,
      Admissible (familyVectors C F : Set (Weights ι)) w ∧ ‖w‖^2 = modulus C F := by
  have hn : ∀ v ∈ familyVectors C F, Nonnegative v := by
    intro v hv
    obtain ⟨A,hA,rfl⟩ := (mem_familyVectors C F v).mp hv
    exact incidence_nonnegative C A
  have hp : ∀ v ∈ familyVectors C F, 1 ≤ ∑ i, v i := by
    intro v hv
    obtain ⟨A,hA,rfl⟩ := (mem_familyVectors C F v).mp hv
    exact incidence_positive C hC (hFn A hA)
  obtain ⟨P,_,_,hP,hmod,hadm⟩ := modulus_eq_inverse_dual_energy
    (familyVectors C F) (familyVectors_nonempty C hF) hn hp
  have hpositive : 0 < ‖P‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hP)
  refine ⟨?_,(‖P‖^2)⁻¹ • P,hadm,?_⟩
  · change 0 < Modulus _
    rw [hmod]
    exact inv_pos.mpr hpositive
  · exact (normalized_energy hP).trans hmod.symm
theorem transverse_weights (C : ι → Set X) (hC : ∀ x, ∃ i, x ∈ C i)
    {F H : Set (Set X)} (hF : F.Nonempty) (hFn : ∀ A ∈ F, A.Nonempty)
    (hcross : ∀ A ∈ F, ∀ B ∈ H, (A ∩ B).Nonempty) :
    ∃ ρ : Weights ι, Admissible (familyVectors C H : Set (Weights ι)) ρ ∧
      ‖ρ‖^2 = (modulus C F)⁻¹ := by
  apply crossing_dual_weights (familyVectors C F) (familyVectors C H : Set (Weights ι))
    (familyVectors_nonempty C hF)
  · intro v hv
    obtain ⟨A,hA,rfl⟩ := (mem_familyVectors C F v).mp hv
    exact incidence_nonnegative C A
  · intro v hv
    obtain ⟨A,hA,rfl⟩ := (mem_familyVectors C F v).mp hv
    exact incidence_positive C hC (hFn A hA)
  · intro w hw v hv
    obtain ⟨A,hA,rfl⟩ := (mem_familyVectors C F v).mp hv
    obtain ⟨B,hB,rfl⟩ := (mem_familyVectors C H w).mp hw
    exact incidence_cross C hC (by simpa only [Set.inter_comm] using hcross A hA B hB)
end CannonCells
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.RadialIncidenceLength ===
section
section
section
section
section
section
open MeasureTheory Set
open scoped BigOperators
namespace CannonRadialEnergy
open scoped Classical
theorem radial_incidence_length {ι : Type*} [Fintype ι]
    {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    (d r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ t ∈ Icc a b,
      1 ≤ ∑ i, if |t - d i| ≤ A * r i then w i else 0) :
    b - a ≤ 2 * A * ∑ i, r i * w i := by
  classical
  let J : ι → Set ℝ := fun i => Icc (d i - A * r i) (d i + A * r i)
  let f : ι → ℝ → ℝ := fun i => (J i).indicator (fun _ => w i)
  have hf (i : ι) : Integrable (f i) volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrable_const (w i)
  have hg : Integrable ((Icc a b).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrable_const 1
  have hiff (i : ι) (t : ℝ) : t ∈ J i ↔ |t - d i| ≤ A * r i := by
    simp only [J, mem_Icc, abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have he (t : ℝ) : (∑ i, f i t) =
      ∑ i, if |t-d i| ≤ A*r i then w i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f, indicator_apply, hiff]
  have hnonneg (i : ι) (t : ℝ) : 0 ≤ f i t := by
    exact indicator_nonneg (fun _ _ => hw i) t
  have hpoint (t : ℝ) : (Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) t ≤ ∑ i, f i t := by
    by_cases ht : t ∈ Icc a b
    · simpa only [indicator_of_mem ht, he] using hcover t ht
    · rw [indicator_of_notMem ht]
      exact Finset.sum_nonneg (fun i _ => hnonneg i t)
  have hbound := integral_mono hg (integrable_finsetSum _ (fun i _ => hf i)) hpoint
  have hint (i : ι) : (∫ t, f i t) = 2 * A * r i * w i := by
    have hh : d i-A*r i ≤ d i+A*r i := by nlinarith [mul_nonneg hA (hr i)]
    dsimp [f,J]
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hh,
      smul_eq_mul]
    ring
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hab,
    smul_eq_mul, mul_one, integral_finsetSum _ (fun i _ => hf i)] at hbound
  simp only [hint] at hbound
  calc
    b-a ≤ ∑ i, 2*A*r i*w i := hbound
    _ = 2*A*∑ i, r i*w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
theorem radial_incidence_energy {ι : Type*} [Fintype ι]
    {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    (d r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ t ∈ Icc a b,
      1 ≤ ∑ i, if |t - d i| ≤ A * r i then w i else 0) :
    (b - a)^2 ≤ 4 * A^2 * (∑ i, r i^2) * ∑ i, w i^2 := by
  have hh := radial_incidence_length hab hA d r w hr hw hcover
  have hsq : (b-a)^2 ≤ (2*A*(∑ i, r i*w i))^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hab) hh 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r w
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*A^2 by positivity)
  calc
    (b-a)^2 ≤ (2*A*(∑ i, r i*w i))^2 := hsq
    _ = 4*A^2*(∑ i, r i*w i)^2 := by ring
    _ ≤ 4*A^2*((∑ i, r i^2)*(∑ i, w i^2)) := hm
    _ = _ := by ring
end CannonRadialEnergy
end
end
end
end
end
end
-- === MOD: OAI.Geometry.Cannon.Modulus.RadialCellEnergy ===
section
section
section
section
section
section
open MeasureTheory Set
open scoped BigOperators
namespace CannonRadialEnergy
open scoped Classical
theorem radial_cell_energy {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    {a b A : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    (p : X) (c : ι → X) (r w : ι → ℝ) (U : ι → Set X)
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hcell : ∀ i, U i ⊆ Metric.closedBall (c i) (A*r i))
    (hadm : ∀ t ∈ Icc a b,
      1 ≤ ∑ i, if (U i ∩ Metric.sphere p t).Nonempty then w i else 0) :
    (b-a)^2 ≤ 4*A^2*(∑ i, r i^2)*∑ i, w i^2 := by
  classical
  apply radial_incidence_energy hab hA (fun i => dist p (c i)) r w hr hw
  intro t ht
  apply (hadm t ht).trans
  apply Finset.sum_le_sum
  intro i hi
  by_cases hu : (U i ∩ Metric.sphere p t).Nonempty
  · have hu₀ := hu
    rcases hu with ⟨x,hx,hxt⟩
    have hd : dist x p=t := hxt
    have hxc : dist x (c i) ≤ A*r i := hcell i hx
    have hrad : |t-dist p (c i)| ≤ A*r i := by
      simpa only [hd, dist_comm (c i) p] using (abs_dist_sub_le x (c i) p).trans hxc
    simp only [hrad,hu₀,if_pos,le_refl]
  · rw [if_neg hu]
    split_ifs
    · exact hw i
    · exact le_rfl
theorem radial_cell_energy_budget {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    {a b A P : ℝ} (hab : a ≤ b) (hA : 0 ≤ A)
    (p : X) (c : ι → X) (r w : ι → ℝ) (U : ι → Set X)
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hcell : ∀ i, U i ⊆ Metric.closedBall (c i) (A*r i))
    (hbudget : (∑ i, r i^2) ≤ P)
    (hadm : ∀ t ∈ Icc a b,
      1 ≤ ∑ i, if (U i ∩ Metric.sphere p t).Nonempty then w i else 0) :
    (b-a)^2 ≤ 4*A^2*P*∑ i, w i^2 := by
  apply (radial_cell_energy hab hA p c r w U hr hw hcell hadm).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbudget (by positivity))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
end CannonRadialEnergy
namespace CannonRadialEnergy
open scoped Classical
theorem disjoint_disk_square_budget {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (r : ι → ℝ) (p : ℂ) {R : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hR : 0 ≤ R)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i))
      (Metric.ball (c j) (r j))))
    (hcontain : ∀ i, Metric.ball (c i) (r i) ⊆ Metric.ball p R) :
    (∑ i, r i^2) ≤ R^2 := by
  classical
  have harea (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
      volume.real (Metric.ball z s) = s^2*Real.pi := by
    simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs]
  have hU : (⋃ i ∈ (Finset.univ : Finset ι), Metric.ball (c i) (r i)) ⊆ Metric.ball p R := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨_,hxi⟩
    exact hcontain i hxi
  have hs : volume.real (⋃ i ∈ (Finset.univ : Finset ι), Metric.ball (c i) (r i)) =
      ∑ i, volume.real (Metric.ball (c i) (r i)) := by
    apply measureReal_biUnion_finset
    · intro i hi j hj hij
      exact hdisj hij
    · exact fun _ _ => Metric.isOpen_ball.measurableSet
    · intro i hi
      rw [Complex.volume_ball]
      finiteness
  have hh := measureReal_mono (μ := volume) hU (by rw [Complex.volume_ball]; finiteness)
  rw [hs,harea p hR] at hh
  simp only [harea _ (hr _)] at hh
  rw [← Finset.sum_mul] at hh
  nlinarith [Real.pi_pos]
theorem disk_realization_radial_energy {ι : Type*} [Fintype ι]
    {a b A R : ℝ} (hab : a ≤ b) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (p q : ℂ) (c : ι → ℂ) (r w : ι → ℝ) (U : ι → Set ℂ)
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i))
      (Metric.ball (c j) (r j))))
    (hcontain : ∀ i, Metric.ball (c i) (r i) ⊆ Metric.ball q R)
    (hcell : ∀ i, U i ⊆ Metric.closedBall (c i) (A*r i))
    (hadm : ∀ t ∈ Icc a b,
      1 ≤ ∑ i, if (U i ∩ Metric.sphere p t).Nonempty then w i else 0) :
    (b-a)^2 ≤ 4*A^2*R^2*∑ i, w i^2 := by
  exact radial_cell_energy_budget hab hA p c r w U hr hw hcell
    (disjoint_disk_square_budget c r q hr hR hdisj hcontain) hadm
end CannonRadialEnergy
end
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CannonRadialEnergy
open CannonCells CannonDuality
theorem disk_radial_modulus_lower {ι : Type*} [Fintype ι]
    {a b A R : ℝ} (hab : a ≤ b) (hA : 0 < A) (hR : 0 < R)
    (p q : ℂ) (c : ι → ℂ) (r : ι → ℝ) (U : ι → Set ℂ)
    (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i))
      (Metric.ball (c j) (r j))))
    (hcontain : ∀ i, Metric.ball (c i) (r i) ⊆ Metric.ball q R)
    (hcell : ∀ i, U i ⊆ Metric.closedBall (c i) (A*r i))
    (hcover : ∀ t ∈ Icc a b, ∃ i, (Metric.sphere p t ∩ U i).Nonempty) :
    (b-a)^2/(4*A^2*R^2) ≤
      CannonCells.modulus U (Metric.sphere p '' Icc a b) := by
  classical
  let F : Set (Set ℂ) := Metric.sphere p '' Icc a b
  have hpos : 0 < 4*A^2*R^2 := by positivity
  have hone : Admissible (familyVectors U F : Set (Weights ι))
      (WithLp.toLp 2 (fun _ : ι => (1 : ℝ))) := by
    rw [admissible_iff]
    constructor
    · intro i
      exact zero_le_one
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨i,hi⟩ := hcover t ht
      have hmem : i ∈ indices U (Metric.sphere p t) := (mem_indices _ _ _).2 hi
      have hle := Finset.single_le_sum (f := fun _ : ι => (1 : ℝ))
        (fun _ _ => zero_le_one) hmem
      exact hle
  change _ ≤ sInf {e : ℝ | ∃ w : Weights ι,
    Admissible (familyVectors U F : Set (Weights ι)) w ∧ e=‖w‖^2}
  apply le_csInf
  · exact ⟨_,⟨_,hone,rfl⟩⟩
  · rintro e ⟨w,hw,rfl⟩
    obtain ⟨hw₀,hadm⟩ := (admissible_iff U F w).1 hw
    have he := disk_realization_radial_energy hab hA.le hR.le p q c r (fun i => w i) U
      hr hw₀ hdisj hcontain hcell ?_
    · have hnorm : ‖w‖^2=∑ i, (w i)^2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs,sq_abs]
      rw [hnorm]
      exact (div_le_iff₀ hpos).2 (by nlinarith [he])
    · intro t ht
      have htF : Metric.sphere p t ∈ F := ⟨t,ht,rfl⟩
      have hh := hadm _ htF
      simpa only [indices,Finset.sum_filter,inter_comm] using hh
end CannonRadialEnergy
namespace CannonCells
open Set CannonDuality
variable {X Y ι : Type*} [Fintype ι]
lemma indices_image_preimage (f : X → Y) (C : ι → Set X) (A : Set Y) :
    indices (fun i => f '' C i) A = indices C (f ⁻¹' A) := by
  classical
  ext i
  rw [mem_indices,mem_indices]
  constructor
  · rintro ⟨y,hy,⟨x,hx,rfl⟩⟩
    exact ⟨x,hy,hx⟩
  · rintro ⟨x,hx,hC⟩
    exact ⟨f x,hx,⟨x,hC,rfl⟩⟩
theorem modulus_image_preimage (f : X → Y) (C : ι → Set X) (F : Set (Set Y)) :
    modulus (fun i => f '' C i) F = modulus C ((fun A => f ⁻¹' A) '' F) := by
  classical
  have he : familyVectors (fun i => f '' C i) F =
      familyVectors C ((fun A => f ⁻¹' A) '' F) := by
    ext v
    rw [mem_familyVectors,mem_familyVectors]
    constructor
    · rintro ⟨A,hA,hv⟩
      refine ⟨f ⁻¹' A,⟨A,hA,rfl⟩,?_⟩
      simpa only [incidence,indices_image_preimage] using hv
    · rintro ⟨_,⟨A,hA,rfl⟩,hv⟩
      refine ⟨A,hA,?_⟩
      simpa only [incidence,indices_image_preimage] using hv
  simp only [modulus,he]
end CannonCells
namespace CannonRadialEnergy
open Set CannonDuality CannonCells
theorem source_radial_modulus_lower {X ι : Type*} [Fintype ι]
    {a b A R : ℝ} (hab : a ≤ b) (hA : 0 < A) (hR : 0 < R)
    (C : ι → Set X) (F : Set (Set X)) (f : X → ℂ)
    (hC : ∀ x, ∃ i, x ∈ C i) (hFn : ∀ K ∈ F, K.Nonempty)
    (p q : ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i))
      (Metric.ball (c j) (r j))))
    (hcontain : ∀ i, Metric.ball (c i) (r i) ⊆ Metric.ball q R)
    (hcell : ∀ i, f '' C i ⊆ Metric.closedBall (c i) (A*r i))
    (hcross : ∀ t ∈ Icc a b, ∃ K ∈ F, K ⊆ f ⁻¹' Metric.sphere p t) :
    (b-a)^2/(4*A^2*R^2) ≤ CannonCells.modulus C F := by
  classical
  have hF : F.Nonempty := by
    obtain ⟨K,hK,_⟩ := hcross a ⟨le_rfl,hab⟩
    exact ⟨K,hK⟩
  obtain ⟨_,w,hw,he⟩ := modulus_minimum C hC hF hFn
  obtain ⟨hw₀,hadm⟩ := (admissible_iff C F w).1 hw
  have hrad : ∀ t ∈ Icc a b,
      1 ≤ ∑ i, if ((f '' C i) ∩ Metric.sphere p t).Nonempty then w i else 0 := by
    intro t ht
    obtain ⟨K,hK,hsub⟩ := hcross t ht
    have hisub : indices C K ⊆ indices C (f ⁻¹' Metric.sphere p t) := by
      intro i hi
      obtain ⟨x,hx,hxi⟩ := (mem_indices _ _ _).1 hi
      exact (mem_indices _ _ _).2 ⟨x,hsub hx,hxi⟩
    have hh := (hadm K hK).trans (Finset.sum_le_sum_of_subset_of_nonneg hisub
      (fun i _ _ => hw₀ i))
    rw [← indices_image_preimage f C (Metric.sphere p t)] at hh
    simpa only [indices,Finset.sum_filter,inter_comm] using hh
  have henergy := disk_realization_radial_energy hab hA.le hR.le p q c r
    (fun i => w i) (fun i => f '' C i) hr hw₀ hdisj hcontain hcell hrad
  have hnorm : ‖w‖^2=∑ i, (w i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  rw [← hnorm,he] at henergy
  exact (div_le_iff₀ (show 0 < 4*A^2*R^2 by positivity)).2 (by nlinarith [henergy])
end CannonRadialEnergy
end
end
end
section
noncomputable section
namespace CannonTransfer
theorem overlap_energy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (R : α → Finset β) (w : β → ℝ) (kr kc : ℕ)
    (hrow : ∀ i, (R i).card ≤ kr)
    (hcol : ∀ j, (Finset.univ.filter (fun i => j ∈ R i)).card ≤ kc) :
    (∑ i, (∑ j ∈ R i, w j)^2) ≤
      (kr : ℝ) * kc * (∑ j, (w j)^2) := by
  classical
  have hrowE (i : α) : (∑ j ∈ R i, w j)^2 ≤ (kr : ℝ) * (∑ j ∈ R i, (w j)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R i) (fun _ => (1:ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrow i)
      (Finset.sum_nonneg (fun j _ => sq_nonneg (w j))))
  have hswap : (∑ i, ∑ j ∈ R i, (w j)^2) =
      ∑ j, ((Finset.univ.filter (fun i => j ∈ R i)).card : ℝ) * (w j)^2 := by
    calc
      _ = ∑ i, ∑ j : β, if j ∈ R i then (w j)^2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j ∈ R i), (w j)^2 := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = _ := by simp
  calc
    _ ≤ ∑ i, (kr : ℝ) * (∑ j ∈ R i, (w j)^2) := Finset.sum_le_sum (fun i _ => hrowE i)
    _ = (kr : ℝ) * (∑ i, ∑ j ∈ R i, (w j)^2) := (Finset.mul_sum ..).symm
    _ = (kr : ℝ) * (∑ j, ((Finset.univ.filter (fun i => j ∈ R i)).card : ℝ) * (w j)^2) := by rw [hswap]
    _ ≤ (kr : ℝ) * (∑ j, (kc : ℝ) * (w j)^2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcol j) (sq_nonneg (w j)))
    _ = _ := by rw [← Finset.mul_sum]; ring
end CannonTransfer
end
end
section
noncomputable section
open Set Metric Topology
open scoped BigOperators
open Classical
open scoped Classical
namespace CannonCarrierCharging
lemma sum_le_charges {ι ν : Type*} [DecidableEq ι] [DecidableEq ν]
    (I : Finset ι) (A : Finset ν) (R : ν → Finset ι) (w : ι → ℝ)
    (hw : ∀ i,0≤w i) (hcover : ∀ i∈I,∃ v∈A,i∈R v) :
    (∑ i∈I,w i)≤∑ v∈A,∑ i∈R v,w i := by
  have hi (i : ι) (hi : i∈I) : w i≤∑ v∈A,if i∈R v then w i else 0 := by
    obtain ⟨v,hv,hiv⟩:=hcover i hi
    have hh:=Finset.single_le_sum (s:=A) (f:=fun v=>if i∈R v then w i else 0)
      (fun v _=>by split; exact hw i; exact le_rfl) hv
    simpa only [if_pos hiv] using hh
  calc
    _ ≤ ∑ i∈I,∑ v∈A,if i∈R v then w i else 0 := Finset.sum_le_sum hi
    _ = ∑ v∈A,∑ i∈I,if i∈R v then w i else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi=>(Finset.mem_filter.mp hi).2) (fun i _ _=>hw i)
theorem path_cell_charging {X Y ι ν κ : Type*} [MetricSpace X]
    [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (A : κ → Set X) (K : κ → Set Y) (U : ν → Set Y)
    (s : κ → ν) (v : ν → X) (q : ι → X) (S : Set Y)
    (mesh η D : ℝ)
    (hdiam : ∀ d,∀ x∈A d,dist x (v (s d))≤D)
    (hstar : ∀ d,K d⊆U (s d))
    {x y : X} (γ : Path x y)
    (hγ : range γ⊆thickening η (⋃ (d : {d : κ // (S∩K d).Nonempty}),A d.val))
    (w : ι → ℝ) (hw : ∀ i,0≤w i) :
    (∑ i∈CannonCells.indices (fun i=>ball (q i) (2*mesh)) (range γ),w i) ≤
      ∑ j∈Finset.univ.filter (fun j=>(S∩U j).Nonempty),
        ∑ i∈Finset.univ.filter (fun i=>dist (q i) (v j)<2*mesh+η+D),w i := by
  classical
  apply sum_le_charges _ _ _ _ hw
  intro i hi
  obtain ⟨z,hzγ,hzq⟩:=(CannonCells.mem_indices _ _ _).mp hi
  obtain ⟨a,ha,hza⟩:=mem_thickening_iff.mp (hγ hzγ)
  obtain ⟨d,had⟩:=mem_iUnion.mp ha
  refine ⟨s d.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  · obtain ⟨b,hbS,hbK⟩:=d.property
    exact ⟨b,hbS,hstar d.val hbK⟩
  · have hdist:=dist_triangle (q i) z (v (s d.val))
    have hdist':=dist_triangle z a (v (s d.val))
    have hd:=hdiam d.val a had
    have hz:=mem_ball.mp hzq
    rw [dist_comm z (q i)] at hz
    linarith
theorem carrier_admissible_charging {X Y ι ν κ : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]
    (A : κ → Set X) (K : κ → Set Y) (U : ν → Set Y)
    (s : κ → ν) (v : ν → X) (q : ι → X) (S : Set Y)
    (mesh η D : ℝ) (hη : 0<η)
    (hdiam : ∀ d,∀ x∈A d,dist x (v (s d))≤D)
    (hstar : ∀ d,K d⊆U (s d))
    (hconn : IsPreconnected (⋃ (d : {d : κ // (S∩K d).Nonempty}),A d.val))
    {x y : X}
    (hx : x∈⋃ (d : {d : κ // (S∩K d).Nonempty}),A d.val)
    (hy : y∈⋃ (d : {d : κ // (S∩K d).Nonempty}),A d.val)
    (F : Set (Set X)) (hF : ∀ γ : Path x y,range γ∈F)
    (w : CannonDuality.Weights ι)
    (hw : CannonDuality.Admissible (CannonCells.familyVectors
      (fun i=>ball (q i) (2*mesh)) F : Set (CannonDuality.Weights ι)) w) :
    1≤∑ j∈Finset.univ.filter (fun j=>(S∩U j).Nonempty),
      ∑ i∈Finset.univ.filter (fun i=>dist (q i) (v j)<2*mesh+η+D),w i := by
  obtain ⟨γ,hγ⟩:=CannonFiniteCarrier.path_in_open_enlargement hconn
    isOpen_thickening (self_subset_thickening hη _) hx hy
  obtain ⟨hw0,hw1⟩:=(CannonCells.admissible_iff _ _ _).mp hw
  apply (hw1 (range γ) (hF γ)).trans
  apply path_cell_charging A K U s v q S mesh η D hdiam hstar γ _ (fun i=>w i) hw0
  rintro _ ⟨t,rfl⟩
  exact hγ t
end CannonCarrierCharging
namespace CannonCarrierCharging
open CannonCells CannonDuality
theorem radial_carrier_modulus_bound {X ι ν κ : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]
    (A : κ → Set X) (K : κ → Set ℂ) (U : ν → Set ℂ)
    (s : κ → ν) (v : ν → X) (q : ι → X)
    (mesh η D : ℝ) (hη : 0<η)
    (hdiam : ∀ d,∀ x∈A d,dist x (v (s d))≤D)
    (hstar : ∀ d,K d⊆U (s d))
    (F : Set (Set X)) (hFn : ∀ E∈F,E.Nonempty)
    (hcover : ∀ x,∃ i,x∈ball (q i) (2*mesh))
    {a b L R : ℝ} (hab : a≤b) (hL : 0≤L) (hR : 0≤R)
    (p c0 : ℂ) (c : ν → ℂ) (rad : ν → ℝ)
    (hr : ∀ j,0≤rad j)
    (hdisj : Pairwise (fun i j=>Disjoint (ball (c i) (rad i)) (ball (c j) (rad j))))
    (hcontain : ∀ j,ball (c j) (rad j)⊆ball c0 R)
    (hcell : ∀ j,U j⊆closedBall (c j) (L*rad j))
    (hconn : ∀ t∈Icc a b,IsPreconnected
      (⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val))
    (hcross : ∀ t∈Icc a b,
      ∃ x∈⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
      ∃ y∈⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
        ∀ γ : Path x y,range γ∈F)
    (kr kc : ℕ)
    (hrow : ∀ j,(Finset.univ.filter (fun i=>dist (q i) (v j)<2*mesh+η+D)).card≤kr)
    (hcol : ∀ i,(Finset.univ.filter (fun j=>dist (q i) (v j)<2*mesh+η+D)).card≤kc) :
    (b-a)^2≤4*L^2*R^2*(kr:ℝ)*kc*modulus (fun i=>ball (q i) (2*mesh)) F := by
  classical
  have hF : F.Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩:=hcross a ⟨le_rfl,hab⟩
    obtain ⟨γ,-⟩:=CannonFiniteCarrier.path_in_open_enlargement (hconn a ⟨le_rfl,hab⟩)
      isOpen_thickening (self_subset_thickening hη _) hx hy
    exact ⟨range γ,hxy γ⟩
  obtain ⟨_,w,hw,he⟩:=modulus_minimum (fun i=>ball (q i) (2*mesh)) hcover hF hFn
  let J : ν → Finset ι:=fun j=>Finset.univ.filter (fun i=>dist (q i) (v j)<2*mesh+η+D)
  let W : ν → ℝ:=fun j=>∑ i∈J j,w i
  have hW : ∀ j,0≤W j := fun j=>Finset.sum_nonneg fun i _=>hw.1 i
  have hadm : ∀ t∈Icc a b,1≤∑ j,if (U j∩sphere p t).Nonempty then W j else 0 := by
    intro t ht
    obtain ⟨x,hx,y,hy,hxy⟩:=hcross t ht
    have hh:=carrier_admissible_charging A K U s v q (sphere p t) mesh η D hη hdiam hstar
      (hconn t ht) hx hy F hxy w hw
    simpa only [W,J,Finset.sum_filter,inter_comm] using hh
  have hrad:=CannonRadialEnergy.disk_realization_radial_energy hab hL hR p c0 c rad W U
    hr hW hdisj hcontain hcell hadm
  have heW:=CannonTransfer.overlap_energy J (fun i=>w i) kr kc hrow (by
    intro i
    simpa only [J,Finset.mem_filter,Finset.mem_univ,true_and] using hcol i)
  have hnorm : ∑ i,(w i)^2=‖w‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ 4*L^2*R^2*∑ j,W j^2 := hrad
    _ ≤ 4*L^2*R^2*((kr:ℝ)*kc*∑ i,(w i)^2) :=
      mul_le_mul_of_nonneg_left heW (by positivity)
    _ = _ := by rw [hnorm,he]; ring
end CannonCarrierCharging
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ClippedRadialEnergy ===
section
section
noncomputable section
open Set Metric Topology
open scoped BigOperators OnePoint
namespace CannonRadialEnergy
open scoped Classical
open Set Metric
theorem clipped_radial_energy {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (K : ι → Set X) (c : ι → X) (r w : ι → ℝ) (good : ι → Prop)
    (hr : ∀ i,0≤r i) (hw : ∀ i,0≤w i)
    (p : X) {a b R P : ℝ} (hab : a≤b) (hb : b≤R) (hR : 0≤R)
    (hcell : ∀ i,good i → K i⊆closedBall (c i) (3*r i))
    (hbudget : (∑ i,if good i ∧ (K i∩closedBall p R).Nonempty then
      (min (r i) R)^2 else 0)≤P)
    (D : ℕ) (hbad : (Finset.univ.filter (fun i=>¬good i)).card≤D)
    (hadm : ∀ t∈Icc a b,1≤∑ i,if (K i∩sphere p t).Nonempty then w i else 0) :
    (b-a)^2≤36*(P+(D:ℝ)*R^2)*∑ i,w i^2 := by
  classical
  let act (i : ι) := (K i∩closedBall p R).Nonempty
  let U (i : ι) := K i∩closedBall p R
  let rad (i : ι) := if act i then (if good i then min (r i) R else R) else 0
  let cen (i : ι) := if good i ∧ r i≤R then c i else p
  have hrad (i : ι) : 0≤rad i := by
    dsimp [rad]
    split_ifs
    · exact le_min (hr i) hR
    · exact hR
    · exact le_rfl
  have hU (i : ι) : U i⊆closedBall (cen i) (3*rad i) := by
    intro x hx
    have ha : act i:=⟨x,hx⟩
    dsimp [rad,cen]
    rw [if_pos ha]
    by_cases hg : good i
    · rw [if_pos hg]
      by_cases hrR : r i≤R
      · rw [if_pos ⟨hg,hrR⟩,min_eq_left hrR]
        exact hcell i hg hx.1
      · rw [if_neg (fun h=>hrR h.2),min_eq_right (le_of_not_ge hrR)]
        exact (mem_closedBall.mp hx.2).trans (by linarith)
    · rw [if_neg hg,if_neg (fun h=>hg h.1)]
      exact (mem_closedBall.mp hx.2).trans (by linarith)
  have hbud : (∑ i,rad i^2)≤P+(D:ℝ)*R^2 := by
    have he (i : ι) : rad i^2 ≤
        (if good i ∧ act i then (min (r i) R)^2 else 0)+
        (if ¬good i then R^2 else 0) := by
      by_cases ha : act i <;> by_cases hg : good i <;> simp [rad,ha,hg,sq_nonneg]
    calc
      _ ≤ ∑ i,((if good i ∧ act i then (min (r i) R)^2 else 0)+
          (if ¬good i then R^2 else 0)) := Finset.sum_le_sum (fun i _=>he i)
      _ = (∑ i,if good i ∧ act i then (min (r i) R)^2 else 0)+
          ((Finset.univ.filter (fun i=>¬good i)).card:ℝ)*R^2 := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [←Finset.sum_filter]
        simp
      _ ≤ P+(D:ℝ)*R^2 := add_le_add hbudget
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) (sq_nonneg R))
  have hadm' : ∀ t∈Icc a b,1≤∑ i,if (U i∩sphere p t).Nonempty then w i else 0 := by
    intro t ht
    convert hadm t ht using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply propext
    constructor
    · rintro ⟨x,⟨hx,-⟩,hxt⟩
      exact ⟨x,hx,hxt⟩
    · rintro ⟨x,hx,hxt⟩
      exact ⟨x,⟨hx,(mem_sphere.mp hxt).le.trans (ht.2.trans hb)⟩,hxt⟩
  have hh:=radial_cell_energy_budget hab (show (0:ℝ)≤3 by norm_num) p cen rad w U
    hrad hw hU hbud hadm'
  norm_num at hh ⊢
  exact hh
end CannonRadialEnergy
namespace CannonCarrierCharging
open CannonCells CannonDuality
open scoped Classical
theorem clipped_spherical_carrier_modulus {X ι κ : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : κ → Set X) (K : κ → Set (OnePoint ℂ)) (v : κ → X) (q : ι → X)
    (mesh η diam : ℝ) (hη : 0<η)
    (hdiam : ∀ d,∀ x∈A d,dist x (v d)≤diam)
    (F : Set (Set X)) (hFn : ∀ E∈F,E.Nonempty)
    (hcover : ∀ x,∃ i,x∈ball (q i) (2*mesh))
    (c : κ → ℂ) (rad : κ → ℝ) (good : κ → Prop)
    (hr : ∀ d,0≤rad d) (p : ℂ) {a b R : ℝ}
    (hab : a≤b) (hb : b≤R) (hR : 0≤R) (D : ℕ)
    (hcell : ∀ d,good d → ((↑) : ℂ → OnePoint ℂ) ⁻¹' K d⊆closedBall (c d) (3*rad d))
    (hbudget : (∑ d,if good d ∧ ((((↑) : ℂ → OnePoint ℂ) ⁻¹' K d)∩closedBall p R).Nonempty
      then (min (rad d) R)^2 else 0)≤(25*(D:ℝ)+1)*R^2)
    (hbad : (Finset.univ.filter (fun d=>¬good d)).card≤D)
    (hconn : ∀ t∈Icc a b,IsPreconnected
      (⋃ (d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val))
    (hcross : ∀ t∈Icc a b,
      ∃ x∈⋃ (d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val,
      ∃ y∈⋃ (d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val,
        ∀ γ : Path x y,range γ∈F)
    (kr kc : ℕ)
    (hrow : ∀ d,(Finset.univ.filter (fun i=>dist (q i) (v d)<2*mesh+η+diam)).card≤kr)
    (hcol : ∀ i,(Finset.univ.filter (fun d=>dist (q i) (v d)<2*mesh+η+diam)).card≤kc) :
    (b-a)^2≤36*(26*(D:ℝ)+1)*R^2*(kr:ℝ)*kc*modulus (fun i=>ball (q i) (2*mesh)) F := by
  classical
  have hF : F.Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩:=hcross a ⟨le_rfl,hab⟩
    obtain ⟨γ,-⟩:=CannonFiniteCarrier.path_in_open_enlargement (hconn a ⟨le_rfl,hab⟩)
      isOpen_thickening (self_subset_thickening hη _) hx hy
    exact ⟨range γ,hxy γ⟩
  obtain ⟨_,w,hw,he⟩:=modulus_minimum (fun i=>ball (q i) (2*mesh)) hcover hF hFn
  let J : κ → Finset ι:=fun d=>Finset.univ.filter (fun i=>dist (q i) (v d)<2*mesh+η+diam)
  let W : κ → ℝ:=fun d=>∑ i∈J d,w i
  have hW : ∀ d,0≤W d:=fun d=>Finset.sum_nonneg fun i _=>hw.1 i
  have hiff (d : κ) (t : ℝ) :
      (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty ↔
      ((((↑) : ℂ → OnePoint ℂ) ⁻¹' K d)∩sphere p t).Nonempty := by
    constructor
    · rintro ⟨x,⟨z,hz,rfl⟩,hx⟩
      exact ⟨z,hx,hz⟩
    · rintro ⟨z,hz,hzt⟩
      exact ⟨(z:OnePoint ℂ),⟨z,hzt,rfl⟩,hz⟩
  have hadm : ∀ t∈Icc a b,1≤∑ d,if ((((↑) : ℂ → OnePoint ℂ) ⁻¹' K d)∩sphere p t).Nonempty
      then W d else 0 := by
    intro t ht
    obtain ⟨x,hx,y,hy,hxy⟩:=hcross t ht
    have hh:=carrier_admissible_charging A K K id v q ((↑) '' sphere p t : Set (OnePoint ℂ))
      mesh η diam hη hdiam (fun _=>Subset.rfl) (hconn t ht) hx hy F hxy w hw
    simpa only [W,J,Finset.sum_filter,hiff] using hh
  have hrad:=CannonRadialEnergy.clipped_radial_energy
    (fun d=>((↑) : ℂ → OnePoint ℂ) ⁻¹' K d) c rad W good hr hW p hab hb hR hcell hbudget D hbad hadm
  have heW:=CannonTransfer.overlap_energy J (fun i=>w i) kr kc hrow (by
    intro i
    simpa only [J,Finset.mem_filter,Finset.mem_univ,true_and] using hcol i)
  have hnorm : ∑ i,(w i)^2=‖w‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ 36*((25*(D:ℝ)+1)*R^2+(D:ℝ)*R^2)*∑ d,W d^2 := hrad
    _ ≤ 36*((25*(D:ℝ)+1)*R^2+(D:ℝ)*R^2)*((kr:ℝ)*kc*∑ i,(w i)^2) :=
      mul_le_mul_of_nonneg_left heW (by positivity)
    _ = _ := by rw [hnorm,he]; ring
end CannonCarrierCharging
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.Round ===
section
section
section
section
noncomputable section
namespace CannonMobius
open Set Metric Topology
open scoped OnePoint
public abbrev Round := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
public def north : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
lemma north_norm : ‖north‖=1 := by simp [north]
lemma north_ne_zero : north ≠ 0 := by intro h; simpa [h] using north_norm
public def planeHyperplane : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ north)ᗮ := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
  exact Complex.isometryOfOrthonormal
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 north_ne_zero)
public def roundChart : Sphere ≃ₜ Round :=
  planeHyperplane.toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere north_norm)
@[simp] lemma roundChart_coe (z : ℂ) :
    roundChart (z:Sphere)=stereoInvFun north_norm (planeHyperplane z) := rfl
public instance sphereMetric : MetricSpace Sphere :=
  roundChart.isEmbedding.comapMetricSpace roundChart
lemma sphere_dist (p q : Sphere) : dist p q=dist (roundChart p) (roundChart q) := rfl
lemma roundChart_isometry : Isometry roundChart := Isometry.of_dist_eq (fun _ _ => rfl)
end CannonMobius
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.Chart ===
section
section
noncomputable section
namespace CannonStereo
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma stereo_inner {v : E} (hv : ‖v‖=1) (x y : (ℝ ∙ v)ᗮ) :
    inner ℝ (stereoInvFunAux v x) (stereoInvFunAux v y) =
      (16*inner ℝ (x:E) (y:E)+(‖x‖^2-4)*(‖y‖^2-4)) /
        ((‖x‖^2+4)*(‖y‖^2+4)) := by
  have hx := Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2
  have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
  have hy' : inner ℝ v (y:E)=0 := by rw [real_inner_comm,hy]
  simp only [stereoInvFunAux_apply,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,conj_trivial,hx,hy',real_inner_self_eq_norm_sq,hv]
  simp only [div_eq_mul_inv,mul_inv_rev,Submodule.norm_coe]
  ring
lemma stereo_dist_sq {v : E} (hv : ‖v‖=1) (x y : (ℝ ∙ v)ᗮ) :
    (dist (stereoInvFun hv x) (stereoInvFun hv y))^2 =
      16*(dist x y)^2/((‖x‖^2+4)*(‖y‖^2+4)) := by
  have hx := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv x.2)
  have hy := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv y.2)
  change (dist (stereoInvFunAux v x) (stereoInvFunAux v y))^2=_
  rw [dist_eq_norm,norm_sub_sq_real,hx,hy,stereo_inner hv]
  rw [dist_eq_norm,norm_sub_sq_real]
  have hp : ‖x‖^2+4 ≠ 0 := by positivity
  have hq : ‖y‖^2+4 ≠ 0 := by positivity
  simp only [Submodule.coe_inner]
  field_simp [hp,hq]
  ring
lemma stereo_dist {v : E} (hv : ‖v‖=1) (x y : (ℝ ∙ v)ᗮ) :
    dist (stereoInvFun hv x) (stereoInvFun hv y) =
      4*dist x y/(Real.sqrt (‖x‖^2+4)*Real.sqrt (‖y‖^2+4)) := by
  have hx : 0 < Real.sqrt (‖x‖^2+4) := Real.sqrt_pos.mpr (by positivity)
  have hy : 0 < Real.sqrt (‖y‖^2+4) := Real.sqrt_pos.mpr (by positivity)
  have hh := stereo_dist_sq hv x y
  have he : (4*dist x y/(Real.sqrt (‖x‖^2+4)*Real.sqrt (‖y‖^2+4)))^2 =
      16*(dist x y)^2/((‖x‖^2+4)*(‖y‖^2+4)) := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    norm_num
  nlinarith [div_nonneg (show 0 ≤ 4*dist x y by positivity) (mul_nonneg hx.le hy.le),
    dist_nonneg (x:=stereoInvFun hv x) (y:=stereoInvFun hv y)]
end CannonStereo
noncomputable section
namespace CannonMobius
open Set Metric Topology
open scoped OnePoint
lemma coe_dist_sq (z w : ℂ) : dist (z:Sphere) (w:Sphere)^2=
    16*dist z w^2/((‖z‖^2+4)*(‖w‖^2+4)) := by
  rw [sphere_dist,roundChart_coe,roundChart_coe,CannonStereo.stereo_dist_sq]
  simp only [planeHyperplane.isometry.dist_eq,planeHyperplane.norm_map]
lemma coe_dist_le (z w : ℂ) : dist (z:Sphere) (w:Sphere) ≤ dist z w := by
  have h:=coe_dist_sq z w
  have hden : 0<(‖z‖^2+4)*(‖w‖^2+4):=by positivity
  have hden' : 16≤(‖z‖^2+4)*(‖w‖^2+4):=by nlinarith [sq_nonneg ‖z‖,sq_nonneg ‖w‖,mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w‖)]
  have hs : dist (z:Sphere) (w:Sphere)^2 ≤ dist z w^2 := by
    rw [h,div_le_iff₀ hden]
    nlinarith [mul_nonneg (sq_nonneg (dist z w)) (show 0≤(‖z‖^2+4)*(‖w‖^2+4)-16 by linarith)]
  nlinarith [dist_nonneg (x:=z) (y:=w),dist_nonneg (x:=(z:Sphere)) (y:=(w:Sphere))]
lemma isometry_of_punctured_dist (f : Sphere ≃ₜ Sphere) (p : ℂ)
    (h : ∀ z w : ℂ,z≠p → w≠p → dist (f (z:Sphere)) (f (w:Sphere))=dist (z:Sphere) (w:Sphere)) :
    Isometry f := by
  let S : Set Sphere:=((↑) : ℂ → Sphere) '' {p}ᶜ
  have hd : Dense S:=OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (dense_compl_singleton p)
  have hx (x : Sphere) (hx : x∈S) : ∀ y,dist (f x) (f y)=dist x y := by
    have he : EqOn (fun y=>dist (f x) (f y)) (fun y=>dist x y) S := by
      rintro y ⟨w,hw,rfl⟩
      obtain ⟨z,hz,rfl⟩:=hx
      exact h z w hz hw
    have he':=he.closure (continuous_const.dist f.continuous) (continuous_const.dist continuous_id)
    rw [hd.closure_eq] at he'
    exact fun _=>he' (mem_univ _)
  apply Isometry.of_dist_eq
  intro x y
  have he : EqOn (fun x=>dist (f x) (f y)) (fun x=>dist x y) S:=fun x hh=>hx x hh y
  have he':=he.closure (f.continuous.dist continuous_const) (continuous_id.dist continuous_const)
  rw [hd.closure_eq] at he'
  exact he' (mem_univ _)
public def chartZero : Sphere ≃ₜ Sphere := affine 4 0 (by norm_num)*inversion
public def chartOne : Sphere ≃ₜ Sphere := affine 5 (-1) (by norm_num)*inversion*affine (-1) 1 (by norm_num)
lemma chartZero_finite {z : ℂ} (hz : z≠0) : chartZero (z:Sphere)=((4/z:ℂ):Sphere) := by
  change affine 4 0 _ (inv (z:Sphere))=_
  rw [inv_coe hz,affine_coe]
  simp [div_eq_mul_inv]
lemma chartOne_finite {z : ℂ} (hz : z≠1) : chartOne (z:Sphere)=(((z+4)/(1-z):ℂ):Sphere) := by
  have hden : -(1:ℂ)*z+1≠0:=by intro e; apply hz; linear_combination -e
  change affine 5 (-1) _ (inv (affine (-1) 1 _ (z:Sphere)))=_
  rw [affine_coe,inv_coe hden,affine_coe]
  congr 1
  have hn : (1:ℂ)-z≠0:=sub_ne_zero.mpr hz.symm
  simp only [neg_one_mul,neg_add_eq_sub]
  field_simp
  ring
lemma chartOne_norm_id (z : ℂ) : ‖z+4‖^2+4*‖1-z‖^2=5*(‖z‖^2+4) := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  norm_num
  ring
theorem chartZero_isometry : Isometry chartZero := by
  apply isometry_of_punctured_dist _ 0
  intro z w hz hw
  rw [chartZero_finite hz,chartZero_finite hw]
  have hnz : ‖z‖≠0:=norm_ne_zero_iff.mpr hz
  have hnw : ‖w‖≠0:=norm_ne_zero_iff.mpr hw
  have he : (4:ℂ)/z-4/w= -4*(z-w)/(z*w):=by field_simp; ring
  have hs : dist ((4/z:ℂ):Sphere) ((4/w:ℂ):Sphere)^2=dist (z:Sphere) (w:Sphere)^2 := by
    rw [coe_dist_sq,coe_dist_sq]
    simp only [dist_eq_norm,he,norm_div,norm_mul,norm_neg,Complex.norm_ofNat]
    field_simp
    ring
  nlinarith [dist_nonneg (x:=((4/z:ℂ):Sphere)) (y:=((4/w:ℂ):Sphere)),dist_nonneg (x:=(z:Sphere)) (y:=(w:Sphere))]
theorem chartOne_isometry : Isometry chartOne := by
  apply isometry_of_punctured_dist _ 1
  intro z w hz hw
  rw [chartOne_finite hz,chartOne_finite hw]
  have hz' : (1:ℂ)-z≠0:=sub_ne_zero.mpr hz.symm
  have hw' : (1:ℂ)-w≠0:=sub_ne_zero.mpr hw.symm
  have hnz : ‖(1:ℂ)-z‖≠0:=norm_ne_zero_iff.mpr hz'
  have hnw : ‖(1:ℂ)-w‖≠0:=norm_ne_zero_iff.mpr hw'
  have he : (z+4)/(1-z)-(w+4)/(1-w)=5*(z-w)/((1-z)*(1-w)):=by field_simp; ring
  have hs : dist (((z+4)/(1-z):ℂ):Sphere) (((w+4)/(1-w):ℂ):Sphere)^2=dist (z:Sphere) (w:Sphere)^2 := by
    rw [coe_dist_sq,coe_dist_sq]
    simp only [dist_eq_norm,he,norm_div,norm_mul,Complex.norm_ofNat]
    have hiz:=chartOne_norm_id z
    have hiw:=chartOne_norm_id w
    field_simp
    have hiz' : ‖z+4‖^2+‖1-z‖^2*4=5*(‖z‖^2+4):=by nlinarith [hiz]
    have hiw' : ‖w+4‖^2+‖1-w‖^2*4=5*(‖w‖^2+4):=by nlinarith [hiw]
    rw [hiz',hiw']
    ring
  nlinarith [dist_nonneg (x:=(((z+4)/(1-z):ℂ):Sphere)) (y:=(((w+4)/(1-w):ℂ):Sphere)),dist_nonneg (x:=(z:Sphere)) (y:=(w:Sphere))]
end CannonMobius
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Uniformization.AnnulusFamily ===
section
section
section
section
noncomputable section
namespace CannonUniformization
open Set Metric unitInterval
variable {X : Type*} [MetricSpace X]
public def annulusFamily (o : X) (r R : ℝ) : Set (Set X) :=
  {A | ∃ u v : X, ∃ p : Path u v, A = range p ∧ dist u o ≤ r ∧ R ≤ dist v o}
end CannonUniformization
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.Ambient ===
section
section
section
section
noncomputable section
namespace CannonCarrierCharging
open Set Metric Topology CannonCells CannonUniformization
variable {X : Type*} [MetricSpace X]
lemma radial_level_preimage {Y : Type*} [PseudoMetricSpace Y] (f : C(X,Y)) (E : Set X) (hE : IsPreconnected E)
    (p : Y) {u v : X} (hu : u∈E) (hv : v∈E) {a b : ℝ}
    (hu' : dist (f u) p≤a) (hv' : b≤dist (f v) p) :
    ∀ t∈Icc a b,∃ x∈E,f x∈sphere p t := by
  intro t ht
  have hc : ContinuousOn (fun x=>dist (f x) p) E :=
    (f.continuous.dist continuous_const).continuousOn
  obtain ⟨x,hx,hxt⟩:=hE.intermediate_value hu hv hc ⟨hu'.trans ht.1,ht.2.trans hv'⟩
  exact ⟨x,hx,hxt⟩
theorem radial_continua_carrier_crossing {Y κ : Type*} [PseudoMetricSpace Y]
    (f : C(X,Y)) (A : κ → Set X) (K : κ → Set Y)
    (hpre : ∀ S : Set Y,f ⁻¹' S⊆⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val)
    (E F : Set X) (hE : IsPreconnected E) (hF : IsPreconnected F)
    (o : X) (r R : ℝ) (hEin : E⊆closedBall o r) (hFout : F⊆(ball o R)ᶜ)
    (p : Y) (a b : ℝ)
    (hErange : ∃ u∈E,∃ v∈E,dist (f u) p≤a ∧ b≤dist (f v) p)
    (hFrange : ∃ u∈F,∃ v∈F,dist (f u) p≤a ∧ b≤dist (f v) p) :
    ∀ t∈Icc a b,
      ∃ x∈⋃(d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
      ∃ y∈⋃(d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
        ∀ γ : Path x y,range γ∈annulusFamily o r R := by
  obtain ⟨u,hu,v,hv,hu',hv'⟩:=hErange
  obtain ⟨u',huF,v',hvF,huF',hvF'⟩:=hFrange
  intro t ht
  obtain ⟨x,hx,hfx⟩:=radial_level_preimage f E hE p hu hv hu' hv' t ht
  obtain ⟨y,hy,hfy⟩:=radial_level_preimage f F hF p huF hvF huF' hvF' t ht
  refine ⟨x,hpre _ hfx,y,hpre _ hfy,?_⟩
  intro γ
  exact ⟨x,y,γ,rfl,hEin hx,le_of_not_gt (hFout hy)⟩
lemma circle_carriers_preconnected {κ : Type*}
    (A : κ → Set X) (K : κ → Set ℂ)
    (hc : ∀ S : Set ℂ,IsPreconnected S →
      IsPreconnected (⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val))
    (p : ℂ) (t : ℝ) :
    IsPreconnected (⋃(d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val) := by
  apply hc
  apply isPreconnected_sphere
  simp
end CannonCarrierCharging
namespace CannonCarrierCharging
open Set Metric Topology CannonUniformization
open scoped OnePoint
variable {X : Type*} [MetricSpace X]
lemma spherical_radial_level_preimage (f : C(X,OnePoint ℂ))
    (E : Set X) (hE : IsPreconnected E) (p : ℂ)
    {u v : X} (hu : u∈E) (hv : v∈E) {a b : ℝ}
    (hu' : f u∈((↑) '' closedBall p a : Set (OnePoint ℂ)))
    (hv' : f v∉((↑) '' ball p b : Set (OnePoint ℂ))) :
    ∀ t∈Icc a b,∃ x∈E,f x∈((↑) '' sphere p t : Set (OnePoint ℂ)) := by
  intro t ht
  let U : Set (OnePoint ℂ):=((↑) '' closedBall p t)
  let V : Set (OnePoint ℂ):=((↑) '' ball p t)ᶜ
  have hU : IsClosed U := ((isCompact_closedBall p t).image OnePoint.continuous_coe).isClosed
  have hV : IsClosed V := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have huc : f u∈U := by
    obtain ⟨z,hz,hzf⟩:=hu'
    exact ⟨z,(mem_closedBall.mp hz).trans ht.1,hzf⟩
  have hvc : f v∈V := by
    intro h
    apply hv'
    obtain ⟨z,hz,hzf⟩:=h
    exact ⟨z,(mem_ball.mp hz).trans_le ht.2,hzf⟩
  have hcover : f '' E⊆U∪V := by
    intro y _
    by_cases hy : y∈((↑) '' ball p t : Set (OnePoint ℂ))
    · obtain ⟨z,hz,rfl⟩:=hy
      exact Or.inl ⟨z,(mem_ball.mp hz).le,rfl⟩
    · exact Or.inr hy
  obtain ⟨q,⟨x,hx,hxq⟩,hqU,hqV⟩:=isPreconnected_closed_iff.mp
    (hE.image f f.continuous.continuousOn) U V hU hV hcover
    ⟨f u,mem_image_of_mem f hu,huc⟩ ⟨f v,mem_image_of_mem f hv,hvc⟩
  obtain ⟨z,hz,hzq⟩:=hqU
  have hnot : ¬dist z p<t := by
    intro hh
    exact hqV ⟨z,hh,hzq⟩
  refine ⟨x,hx,z,le_antisymm hz (le_of_not_gt hnot),?_⟩
  exact hzq.trans hxq.symm
theorem spherical_continua_carrier_crossing {κ : Type*}
    (f : C(X,OnePoint ℂ)) (A : κ → Set X) (K : κ → Set (OnePoint ℂ))
    (hpre : ∀ S : Set (OnePoint ℂ),f ⁻¹' S⊆
      ⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val)
    (E F : Set X) (hE : IsPreconnected E) (hF : IsPreconnected F)
    (o : X) (r R : ℝ) (hEin : E⊆closedBall o r) (hFout : F⊆(ball o R)ᶜ)
    (p : ℂ) (a b : ℝ)
    (hErange : ∃ u∈E,∃ v∈E,
      f u∈((↑) '' closedBall p a : Set (OnePoint ℂ)) ∧
      f v∉((↑) '' ball p b : Set (OnePoint ℂ)))
    (hFrange : ∃ u∈F,∃ v∈F,
      f u∈((↑) '' closedBall p a : Set (OnePoint ℂ)) ∧
      f v∉((↑) '' ball p b : Set (OnePoint ℂ))) :
    ∀ t∈Icc a b,
      ∃ x∈⋃(d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val,
      ∃ y∈⋃(d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val,
        ∀ γ : Path x y,range γ∈annulusFamily o r R := by
  obtain ⟨u,hu,v,hv,hu',hv'⟩:=hErange
  obtain ⟨u',huF,v',hvF,huF',hvF'⟩:=hFrange
  intro t ht
  obtain ⟨x,hx,hfx⟩:=spherical_radial_level_preimage f E hE p hu hv hu' hv' t ht
  obtain ⟨y,hy,hfy⟩:=spherical_radial_level_preimage f F hF p huF hvF huF' hvF' t ht
  refine ⟨x,hpre _ hfx,y,hpre _ hfy,?_⟩
  intro γ
  exact ⟨x,y,γ,rfl,hEin hx,le_of_not_gt (hFout hy)⟩
lemma spherical_circle_carriers_preconnected {κ : Type*}
    (A : κ → Set X) (K : κ → Set (OnePoint ℂ))
    (hc : ∀ S : Set (OnePoint ℂ),IsPreconnected S →
      IsPreconnected (⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val))
    (p : ℂ) (t : ℝ) :
    IsPreconnected
      (⋃(d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val) := by
  apply hc
  exact (isPreconnected_sphere (by simp) p t).image _ OnePoint.continuous_coe.continuousOn
end CannonCarrierCharging
end
end
section
noncomputable section
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonCarrierCharging CannonUniformization
open scoped OnePoint
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_annular_circle_carriers (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ L c : ℝ,1≤L ∧ 0<c ∧ c≤1 ∧ ∀ {κ : Type*},
      ∀ A : κ → Set (Boundary D),∀ K : κ → Set (OnePoint ℂ),
      ∀ f : C(Boundary D,OnePoint ℂ),
      (∀ S : Set (OnePoint ℂ),f ⁻¹' S⊆
        ⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val) →
      ∀ (o a₀ b₀ z₀ : Boundary D) (r R : ℝ),0<r → 0<R →
        dist o a₀≤r → R≤dist o b₀ → R≤dist o z₀ →
      ∀ (p : ℂ) (a b : ℝ),
        f o∈((↑) '' closedBall p a : Set (OnePoint ℂ)) →
        f a₀∉((↑) '' ball p b : Set (OnePoint ℂ)) →
        f b₀∈((↑) '' closedBall p a : Set (OnePoint ℂ)) →
        f z₀∉((↑) '' ball p b : Set (OnePoint ℂ)) →
      ∀ t∈Icc a b,
        ∃ x∈⋃(d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val,
        ∃ y∈⋃(d : {d : κ // (((↑) '' sphere p t : Set (OnePoint ℂ))∩K d).Nonempty}),A d.val,
          ∀ γ : Path x y,range γ∈annulusFamily o (L*r) (c*R) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨L,hL,hinner⟩:=boundary_controlled_paths D hδ φ
  obtain ⟨c,hc,hc1,houter⟩:=boundary_outside_paths D hδ φ
  refine ⟨L,c,hL,hc,hc1,?_⟩
  intro κ A K f hpre o a₀ b₀ z₀ r R hr hR ha₀ hb₀ hz₀ p a b ho ha hb hz
  have hi:=hinner o o a₀ r hr (by change dist o o≤r; simpa using hr.le) ha₀
  have ho':=houter o b₀ z₀ R hR hb₀ hz₀
  let γ : Path o a₀:=hi.somePath
  let η : Path b₀ z₀:=ho'.somePath
  have hγ : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hη : IsPreconnected (range η) := isPreconnected_range η.continuous
  have hhγ : range γ⊆closedBall o (L*r) := by
    rintro x ⟨t,rfl⟩
    have hh:=hi.somePath_mem t
    change dist o (γ t)<L*r at hh
    exact (dist_comm (γ t) o).le.trans hh.le
  have hhη : range η⊆(ball o (c*R))ᶜ := by
    rintro x ⟨t,rfl⟩ hx
    have hh:=ho'.somePath_mem t
    change c*R<dist o (η t) at hh
    have hx':=mem_ball.mp hx
    rw [dist_comm] at hx'
    exact (not_lt_of_ge hh.le) hx'
  exact spherical_continua_carrier_crossing f A K hpre (range γ) (range η) hγ hη
    o (L*r) (c*R) hhγ hhη p a b
    ⟨o,⟨0,γ.source⟩,a₀,⟨1,γ.target⟩,ho,ha⟩
    ⟨b₀,⟨0,η.source⟩,z₀,⟨1,η.target⟩,hb,hz⟩
end CannonRelease
end
end
section
noncomputable section
open Set Metric Topology
open scoped BigOperators
open Classical
open scoped Classical
namespace CannonRadialEnergy
theorem local_radial_cell_energy_budget {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y]
    {a b L P : ℝ} (hab : a≤b) (hL : 0≤L)
    (p : Y) (c : ι → Y) (r w : ι → ℝ) (U : ι → Set Y)
    (hr : ∀ i,0≤r i) (hw : ∀ i,0≤w i)
    (hcell : ∀ i,(∃ t∈Icc a b,(U i∩sphere p t).Nonempty) →
      U i⊆closedBall (c i) (L*r i))
    (hbudget : (∑ i,if ∃ t∈Icc a b,(U i∩sphere p t).Nonempty then r i^2 else 0)≤P)
    (hadm : ∀ t∈Icc a b,1≤∑ i,if (U i∩sphere p t).Nonempty then w i else 0) :
    (b-a)^2≤4*L^2*P*∑ i,w i^2 := by
  classical
  let act : ι → Prop:=fun i=>∃ t∈Icc a b,(U i∩sphere p t).Nonempty
  let r' : ι → ℝ:=fun i=>if act i then r i else 0
  let U' : ι → Set Y:=fun i=>if act i then U i else ∅
  apply radial_cell_energy_budget hab hL p c r' w U'
  · intro i
    dsimp only [r']
    split_ifs
    · exact hr i
    · exact le_rfl
  · exact hw
  · intro i
    by_cases hi : act i
    · simpa only [U',r',if_pos hi] using hcell i hi
    · simp only [U',r',if_neg hi,empty_subset]
  · simpa only [r',ite_pow,zero_pow (by decide : 2≠0)] using hbudget
  · intro t ht
    convert hadm t ht using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : act i
    · simp only [U',if_pos hi]
    · have hn : ¬(U i∩sphere p t).Nonempty:=fun h=>hi ⟨t,ht,h⟩
      simp [U',hi,hn]
end CannonRadialEnergy
namespace CannonCarrierCharging
open CannonCells CannonDuality
theorem metric_carrier_modulus_bound {X Y ι ν κ : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] [LocallyPathConnectedSpace X] [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]
    (A : κ → Set X) (K : κ → Set Y) (U : ν → Set Y)
    (s : κ → ν) (v : ν → X) (q : ι → X)
    (mesh η D : ℝ) (hη : 0<η)
    (hdiam : ∀ d,∀ x∈A d,dist x (v (s d))≤D)
    (hstar : ∀ d,K d⊆U (s d))
    (F : Set (Set X)) (hFn : ∀ E∈F,E.Nonempty)
    (hcover : ∀ x,∃ i,x∈ball (q i) (2*mesh))
    {a b L P : ℝ} (hab : a≤b) (hL : 0≤L) (hP : 0≤P)
    (p : Y) (c : ν → Y) (rad : ν → ℝ) (hr : ∀ j,0≤rad j)
    (hcell : ∀ j,(∃ t∈Icc a b,(U j∩sphere p t).Nonempty) →
      U j⊆closedBall (c j) (L*rad j))
    (hbudget : (∑ j,if ∃ t∈Icc a b,(U j∩sphere p t).Nonempty then rad j^2 else 0)≤P)
    (hconn : ∀ t∈Icc a b,IsPreconnected
      (⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val))
    (hcross : ∀ t∈Icc a b,
      ∃ x∈⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
      ∃ y∈⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
        ∀ γ : Path x y,range γ∈F)
    (kr kc : ℕ)
    (hrow : ∀ j,(Finset.univ.filter (fun i=>dist (q i) (v j)<2*mesh+η+D)).card≤kr)
    (hcol : ∀ i,(Finset.univ.filter (fun j=>dist (q i) (v j)<2*mesh+η+D)).card≤kc) :
    (b-a)^2≤4*L^2*P*(kr:ℝ)*kc*modulus (fun i=>ball (q i) (2*mesh)) F := by
  classical
  have hF : F.Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩:=hcross a ⟨le_rfl,hab⟩
    obtain ⟨γ,-⟩:=CannonFiniteCarrier.path_in_open_enlargement (hconn a ⟨le_rfl,hab⟩)
      isOpen_thickening (self_subset_thickening hη _) hx hy
    exact ⟨range γ,hxy γ⟩
  obtain ⟨_,w,hw,he⟩:=modulus_minimum (fun i=>ball (q i) (2*mesh)) hcover hF hFn
  let J : ν → Finset ι:=fun j=>Finset.univ.filter (fun i=>dist (q i) (v j)<2*mesh+η+D)
  let W : ν → ℝ:=fun j=>∑ i∈J j,w i
  have hW : ∀ j,0≤W j := fun j=>Finset.sum_nonneg fun i _=>hw.1 i
  have hadm : ∀ t∈Icc a b,1≤∑ j,if (U j∩sphere p t).Nonempty then W j else 0 := by
    intro t ht
    obtain ⟨x,hx,y,hy,hxy⟩:=hcross t ht
    have hh:=carrier_admissible_charging A K U s v q (sphere p t) mesh η D hη hdiam hstar
      (hconn t ht) hx hy F hxy w hw
    simpa only [W,J,Finset.sum_filter,inter_comm] using hh
  have hrad:=CannonRadialEnergy.local_radial_cell_energy_budget hab hL p c rad W U
    hr hW hcell hbudget hadm
  have heW:=CannonTransfer.overlap_energy J (fun i=>w i) kr kc hrow (by
    intro i
    simpa only [J,Finset.mem_filter,Finset.mem_univ,true_and] using hcol i)
  have hnorm : ∑ i,(w i)^2=‖w‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ 4*L^2*P*∑ j,W j^2 := hrad
    _ ≤ 4*L^2*P*((kr:ℝ)*kc*∑ i,(w i)^2) :=
      mul_le_mul_of_nonneg_left heW (by positivity)
    _ = _ := by rw [hnorm,he]; ring
end CannonCarrierCharging
end
end
section
noncomputable section
namespace CannonRoundRadial
open Set Metric Topology
open scoped InnerProductSpace
public abbrev Ambient:=EuclideanSpace ℝ (Fin 3)
public abbrev Round:=sphere (0:Ambient) 1
theorem metric_sphere_preconnected (p : Round) (t : ℝ) :
    IsPreconnected (sphere p t) := by
  have hp : ‖(p:Ambient)‖=1:=by simpa only [mem_sphere,dist_zero_right] using p.property
  have hbound (x : Round) : dist x p≤2 := by
    have hx : ‖(x:Ambient)‖=1:=by simpa only [mem_sphere,dist_zero_right] using x.property
    have h:=dist_triangle (x:Ambient) 0 (p:Ambient)
    change dist (x:Ambient) (p:Ambient)≤2
    simpa only [dist_zero_right,dist_zero_left,hx,hp,one_add_one_eq_two] using h
  by_cases ht : 0≤t ∧ t≤2
  swap
  · have he : sphere p t=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' : dist x p=t:=hx
      exact ht ⟨hx' ▸ dist_nonneg,hx' ▸ hbound x⟩
    rw [he]
    exact isPreconnected_empty
  have hp0 : (p:Ambient)≠0:=by intro h; simp [h] at hp
  let V : Submodule ℝ Ambient:=(ℝ ∙ (p:Ambient))ᗮ
  let a : ℝ:=1-t^2/2
  have hamin : -1≤a := by
    have hm:=mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    dsimp only [a]
    nlinarith
  have hamax : a≤1 := by dsimp only [a]; nlinarith [sq_nonneg t]
  have hRa : 0≤1-a^2 := by
    have hh:=mul_nonneg (show 0≤1-a by linarith) (show 0≤1+a by linarith)
    nlinarith
  let R : ℝ:=Real.sqrt (1-a^2)
  have hR : 0≤R:=Real.sqrt_nonneg _
  have hR2 : R^2=1-a^2:=Real.sq_sqrt hRa
  have hpp : inner ℝ (p:Ambient) (p:Ambient)=1 := by
    rw [real_inner_self_eq_norm_sq,hp]
    norm_num
  have orth (v : V) : inner ℝ (p:Ambient) (v:Ambient)=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  let g : V → Ambient:=fun v=>a•(p:Ambient)+(v:Ambient)
  have hg : Continuous g:=continuous_const.add (show Continuous fun v:V=>(v:Ambient) from continuous_subtype_val)
  have hnorm (v : V) : ‖g v‖^2=a^2+‖v‖^2 := by
    dsimp only [g]
    rw [norm_add_sq_real,real_inner_smul_left,orth,norm_smul,hp]
    simp only [mul_one,mul_zero,add_zero,Real.norm_eq_abs,sq_abs,Submodule.norm_coe]
  have hgp (v : V) : inner ℝ (g v) (p:Ambient)=a := by
    dsimp only [g]
    rw [inner_add_left,real_inner_smul_left,hpp,real_inner_comm,orth]
    ring
  have heq : (Subtype.val : Round → Ambient) '' sphere p t = g '' sphere (0:V) R := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy0 : ‖(y:Ambient)‖=1:=by simpa only [mem_sphere,dist_zero_right] using y.property
      have hyp : ‖(y:Ambient)-(p:Ambient)‖=t:=by simpa only [mem_sphere,Subtype.dist_eq,dist_eq_norm] using hy
      have hi : inner ℝ (y:Ambient) (p:Ambient)=a := by
        have hh:=norm_sub_sq_real (y:Ambient) (p:Ambient)
        rw [hy0,hp,hyp] at hh
        dsimp only [a]
        nlinarith
      have hv : (y:Ambient)-a•(p:Ambient)∈V := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        rw [inner_sub_left,real_inner_smul_left,hi,hpp]
        ring
      let v : V:=⟨(y:Ambient)-a•(p:Ambient),hv⟩
      have he : g v=(y:Ambient) := by dsimp only [g,v]; module
      have hvn : ‖v‖=R := by
        have hh:=hnorm v
        rw [he,hy0] at hh
        nlinarith [norm_nonneg v]
      refine ⟨v,?_,he⟩
      simpa only [mem_sphere,dist_zero_right] using hvn
    · rintro ⟨v,hv,rfl⟩
      have hvn : ‖v‖=R:=by simpa only [mem_sphere,dist_zero_right] using hv
      have hgn : ‖g v‖=1 := by
        have hh:=hnorm v
        rw [hvn] at hh
        nlinarith [norm_nonneg (g v)]
      have hgt : ‖g v-(p:Ambient)‖=t := by
        have hh:=norm_sub_sq_real (g v) (p:Ambient)
        rw [hgn,hp,hgp] at hh
        dsimp only [a] at hh
        nlinarith [norm_nonneg (g v-(p:Ambient))]
      refine ⟨⟨g v,by simpa only [mem_sphere,dist_zero_right] using hgn⟩,?_,rfl⟩
      simpa only [mem_sphere,Subtype.dist_eq,dist_eq_norm] using hgt
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [heq]
  apply IsPreconnected.image _ _ hg.continuousOn
  apply isPreconnected_sphere
  let _ : Fact (Module.finrank ℝ Ambient=2+1):=⟨by simp [Ambient]⟩
  have hv : Module.finrank ℝ V=2:=Submodule.finrank_orthogonal_span_singleton hp0
  rw [←Module.finrank_eq_rank,hv]
  norm_num
theorem metric_circle_carriers_preconnected {X κ : Type*} [TopologicalSpace X]
    (A : κ → Set X) (K : κ → Set Round)
    (hc : ∀ S : Set Round,IsPreconnected S →
      IsPreconnected (⋃ (d : {d : κ // (S∩K d).Nonempty}),A d.val))
    (p : Round) (t : ℝ) :
    IsPreconnected (⋃ (d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val) :=
  hc _ (metric_sphere_preconnected p t)
end CannonRoundRadial
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.SqDiffNormDiff ===
section
section
noncomputable section
noncomputable section
noncomputable section
namespace CannonRadialWitness
open Set Metric
lemma sq_diff_le_of_norm_diff {u v η : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hlo : -η≤u-v) (hhi : u-v≤η) (hs : u+v≤3) :
    -3*η≤u^2-v^2 ∧ u^2-v^2≤3*η := by
  have he : 0≤η:=by linarith
  have hsum : 0≤u+v:=by linarith
  constructor
  · nlinarith [mul_nonneg (show 0≤u-v+η by linarith) hsum,
      mul_nonneg he (show 0≤3-(u+v) by linarith)]
  · nlinarith [mul_nonneg (show 0≤η-(u-v) by linarith) hsum,
      mul_nonneg he (show 0≤3-(u+v) by linarith)]
lemma norm_one_sq (z : ℂ) : ‖z-1‖^2=‖z‖^2-2*z.re+1 := by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  ring
theorem two_center_small {E : Set ℂ} (hE : IsPreconnected E) {x y : ℂ}
    (hx : x∈E) (hy : y∈E) (hxn : ‖x‖≤1) {η : ℝ} (hη : 0≤η) (hη1 : η≤1)
    (h0 : ∀ z∈E,|‖z‖-‖x‖|≤η)
    (h1 : ∀ z∈E,|‖z-1‖-‖x-1‖|≤η) :
    dist x y^2≤102*η := by
  have hn (z : ℂ) (hz : z∈E) : ‖z‖≤2 := by
    have hh:=(abs_le.mp (h0 z hz)).2
    linarith
  have hns (z : ℂ) (hz : z∈E) :
      -3*η≤‖z‖^2-‖x‖^2 ∧ ‖z‖^2-‖x‖^2≤3*η :=
    sq_diff_le_of_norm_diff (norm_nonneg _) (norm_nonneg _)
      (abs_le.mp (h0 z hz)).1 (abs_le.mp (h0 z hz)).2 (by linarith [hn z hz])
  have hn1x : ‖x-1‖≤2 := by
    have ht:=norm_sub_le x (1:ℂ)
    norm_num at ht
    linarith
  have hn1 (z : ℂ) (hz : z∈E) : ‖z-1‖≤3 := by
    have ht:=norm_sub_le z (1:ℂ)
    norm_num at ht
    linarith [hn z hz]
  have hns1 (z : ℂ) (hz : z∈E) :
      -5*η≤‖z-1‖^2-‖x-1‖^2 ∧ ‖z-1‖^2-‖x-1‖^2≤5*η := by
    have hd:=abs_le.mp (h1 z hz)
    have hs : ‖z-1‖+‖x-1‖≤5:=by linarith [hn1 z hz]
    have hsum : 0≤‖z-1‖+‖x-1‖:=by positivity
    constructor
    · nlinarith [mul_nonneg (show 0≤‖z-1‖-‖x-1‖+η by linarith) hsum,
        mul_nonneg hη (show 0≤5-(‖z-1‖+‖x-1‖) by linarith)]
    · nlinarith [mul_nonneg (show 0≤η-(‖z-1‖-‖x-1‖) by linarith) hsum,
        mul_nonneg hη (show 0≤5-(‖z-1‖+‖x-1‖) by linarith)]
  have hre (z : ℂ) (hz : z∈E) : -(4*η)≤z.re-x.re ∧ z.re-x.re≤4*η := by
    have hh:=hns z hz
    have hh1:=hns1 z hz
    rw [norm_one_sq z,norm_one_sq x] at hh1
    constructor <;> linarith
  have hres (z : ℂ) (hz : z∈E) : -3≤z.re+x.re ∧ z.re+x.re≤3 := by
    have hz':=abs_le.mp (Complex.abs_re_le_norm z)
    have hx':=abs_le.mp (Complex.abs_re_le_norm x)
    constructor <;> linarith [hn z hz]
  have hre2 (z : ℂ) (hz : z∈E) : -12*η≤z.re^2-x.re^2 ∧ z.re^2-x.re^2≤12*η := by
    have habs : |z.re^2-x.re^2|≤12*η := by
      calc
        _ = |z.re-x.re| * |z.re+x.re| := by rw [←abs_mul]; congr 1; ring
        _ ≤ (4*η)*3 := mul_le_mul (abs_le.mpr (hre z hz))
          (abs_le.mpr (hres z hz)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    constructor <;> linarith [abs_le.mp habs]
  have him2 (z : ℂ) (hz : z∈E) : -15*η≤z.im^2-x.im^2 ∧ z.im^2-x.im^2≤15*η := by
    have hh:=hns z hz
    have hh':=hre2 z hz
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq] at hh
    simp only [Complex.normSq_apply] at hh
    constructor <;> nlinarith
  have hw : ∃ w∈E,w.im=(x.im+y.im)/2 := by
    rcases le_total x.im y.im with hxy|hyx
    · exact hE.intermediate_value hx hy Complex.continuous_im.continuousOn
        (show (x.im+y.im)/2∈Icc x.im y.im by constructor <;> linarith)
    · exact hE.intermediate_value hy hx Complex.continuous_im.continuousOn
        (show (x.im+y.im)/2∈Icc y.im x.im by constructor <;> linarith)
  obtain ⟨w,hw,hwim⟩:=hw
  have himdiff : (x.im-y.im)^2≤90*η := by
    have hhy:=him2 y hy
    have hhw:=him2 w hw
    rw [hwim] at hhw
    nlinarith
  have hrediff : (x.re-y.re)^2≤12*η := by
    have hr:=hre y hy
    have hxre:=abs_le.mp (Complex.abs_re_le_norm x)
    have hyre:=abs_le.mp (Complex.abs_re_le_norm y)
    have hb : |y.re-x.re|≤3:=abs_le.mpr (by constructor <;> linarith [hn y hy])
    have hm:=mul_le_mul (abs_le.mpr hr) hb (abs_nonneg (y.re-x.re)) (by positivity : 0≤4*η)
    rw [←sq, sq_abs] at hm
    nlinarith
  rw [dist_eq_norm,←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith
theorem two_center_band {E : Set ℂ} (hE : IsPreconnected E) {x y : ℂ}
    (hx : x∈E) (hy : y∈E) (hxn : ‖x‖≤1) {η : ℝ} (hη : 0≤η) (hη1 : η≤1)
    (hxy : 102*η<dist x y^2) :
    ∃ c : ℂ,(c=0 ∨ c=1) ∧ ∃ a b : ℝ,0≤a ∧ a≤b ∧ b≤3 ∧ b-a=η ∧
      ∃ u∈E,∃ v∈E,dist u c≤a ∧ b≤dist v c := by
  have hn : ¬((∀ z∈E,|‖z‖-‖x‖|≤η) ∧ (∀ z∈E,|‖z-1‖-‖x-1‖|≤η)) := by
    intro h
    exact (not_lt_of_ge (two_center_small hE hx hy hxn hη hη1 h.1 h.2)) hxy
  have hw : ∃ c : ℂ,(c=0 ∨ c=1) ∧ dist x c≤2 ∧ ∃ z∈E,η < |dist z c-dist x c| := by
    push Not at hn
    by_cases h0 : ∀ z∈E,|‖z‖-‖x‖|≤η
    · obtain ⟨z,hz,hh⟩:=hn h0
      refine ⟨1,Or.inr rfl,?_,z,hz,?_⟩
      · have hh:=norm_sub_le x (1:ℂ)
        norm_num at hh
        rw [dist_eq_norm]
        linarith
      · simpa only [dist_eq_norm] using hh
    · push Not at h0
      obtain ⟨z,hz,hh⟩:=h0
      exact ⟨0,Or.inl rfl,by simpa only [dist_zero_right] using hxn.trans (by norm_num),
        z,hz,by simpa only [dist_zero_right] using hh⟩
  obtain ⟨c,hc,hxc,z,hz,hh⟩:=hw
  refine ⟨c,hc,?_⟩
  rcases lt_abs.mp hh with hp|hm
  · exact ⟨dist x c,dist x c+η,dist_nonneg,by linarith,by linarith,by ring,
      x,hx,z,hz,le_rfl,by linarith⟩
  · exact ⟨dist x c-η,dist x c,by linarith [dist_nonneg (x:=z) (y:=c)],
      by linarith,by linarith,by ring,z,hz,x,hx,by linarith,le_rfl⟩
lemma normalized_dist (p q u v : ℂ) {R : ℝ} (hpq : dist p q=R) :
    dist ((u-p)/(q-p)) ((v-p)/(q-p))=dist u v/R := by
  rw [dist_eq_norm,←sub_div]
  have he : (u-p)-(v-p)=u-v:=by ring
  rw [he,norm_div,←dist_eq_norm,←dist_eq_norm,dist_comm q p,hpq]
theorem two_center_band_scaled {E : Set ℂ} (hE : IsPreconnected E) {x y p q : ℂ}
    (hx : x∈E) (hy : y∈E) {R η : ℝ} (hR : 0<R) (hpq : dist p q=R)
    (hxp : dist x p≤R) (hη : 0≤η) (hη1 : η≤1)
    (hxy : 102*η*R^2<dist x y^2) :
    ∃ c : ℂ,(c=p ∨ c=q) ∧ ∃ a b : ℝ,0≤a ∧ a≤b ∧ b≤3*R ∧ b-a=η*R ∧
      ∃ u∈E,∃ v∈E,dist u c≤a ∧ b≤dist v c := by
  let f : ℂ → ℂ:=fun z=>(z-p)/(q-p)
  have hf : Continuous f:=(continuous_id.sub continuous_const).div_const _
  have hfp : f p=0:=by simp [f]
  have hpq0 : q-p≠0:=by
    intro h
    have hh : q=p:=sub_eq_zero.mp h
    simp [hh] at hpq
    linarith
  have hfq : f q=1:=by simp [f,hpq0]
  have hfd (u v : ℂ) : dist (f u) (f v)=dist u v/R:=normalized_dist p q u v hpq
  have hxn : ‖f x‖≤1:=by
    rw [←dist_zero_right,←hfp,hfd]
    exact (div_le_one hR).mpr hxp
  have hxy' : 102*η<dist (f x) (f y)^2 := by
    rw [hfd,div_pow]
    exact (lt_div_iff₀ (sq_pos_of_pos hR)).mpr hxy
  obtain ⟨c,hc,a,b,ha,hab,hb,hw,u,⟨u',hu,rfl⟩,v,⟨v',hv,rfl⟩,huc,hvc⟩:=
    two_center_band (hE.image f hf.continuousOn) (mem_image_of_mem f hx)
      (mem_image_of_mem f hy) hxn hη hη1 hxy'
  have hband (c' : ℂ) (he : f c'=c) :
      ∃ a b : ℝ,0≤a ∧ a≤b ∧ b≤3*R ∧ b-a=η*R ∧
        ∃ u∈E,∃ v∈E,dist u c'≤a ∧ b≤dist v c' := by
    refine ⟨a*R,b*R,mul_nonneg ha hR.le,mul_le_mul_of_nonneg_right hab hR.le,
      mul_le_mul_of_nonneg_right hb hR.le,?_,u',hu,v',hv,?_,?_⟩
    · rw [←sub_mul,hw]
    · rw [←he,hfd] at huc
      exact (div_le_iff₀ hR).mp huc
    · rw [←he,hfd] at hvc
      exact (le_div_iff₀ hR).mp hvc
  rcases hc with rfl|rfl
  · exact ⟨p,Or.inl rfl,hband p hfp⟩
  · exact ⟨q,Or.inr rfl,hband q hfq⟩
end CannonRadialWitness
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.TracePreconnected ===
section
section
noncomputable section
namespace CannonRadialWitness
open Set Metric Topology CannonMobius
open scoped OnePoint
lemma trace_preconnected {S : Set Sphere} (hS : IsPreconnected S) (hinf : ∞∉S) :
    IsPreconnected (((↑) : ℂ → Sphere) ⁻¹' S) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
  have he : ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' S)=S := by
    apply image_preimage_eq_of_subset
    intro y hy
    exact OnePoint.ne_infty_iff_exists.mp (fun he=>hinf (he ▸ hy))
  rwa [he]
theorem spherical_two_center_band {S : Set Sphere} (hS : IsPreconnected S)
    {x p q : ℂ} {y : Sphere} (hx : (x:Sphere)∈S) (hy : y∈S)
    {R η : ℝ} (hR : 0<R) (hpq : dist p q=R) (hxp : dist x p≤R)
    (hη : 0≤η) (hη1 : η≤1) (hxy : 102*η*R^2<dist (x:Sphere) y^2) :
    ∃ c : ℂ,(c=p ∨ c=q) ∧ ∃ a b : ℝ,0≤a ∧ a≤b ∧ b≤3*R ∧ b-a=η*R ∧
      ∃ u∈S,∃ v∈S,u∈((↑) '' closedBall c a : Set Sphere) ∧
        v∉((↑) '' ball c b : Set Sphere) := by
  by_cases hinf : ∞∈S
  · refine ⟨p,Or.inl rfl,R,R+η*R,hR.le,?_,?_,by ring,(x:Sphere),hx,∞,hinf,⟨x,hxp,rfl⟩,?_⟩
    · nlinarith
    · nlinarith
    · rintro ⟨z,_hz,he⟩
      exact OnePoint.coe_ne_infty z he
  · obtain ⟨y',rfl⟩:=OnePoint.ne_infty_iff_exists.mp (show y≠∞ from fun he=>hinf (he ▸ hy))
    have hxy' : 102*η*R^2<dist x y'^2 := by
      apply hxy.trans_le
      exact pow_le_pow_left₀ dist_nonneg (coe_dist_le x y') 2
    obtain ⟨c,hc,a,b,ha,hab,hb,hw,u,hu,v,hv,hu',hv'⟩:=two_center_band_scaled
      (trace_preconnected hS hinf) hx hy hR hpq hxp hη hη1 hxy'
    refine ⟨c,hc,a,b,ha,hab,hb,hw,(u:Sphere),hu,(v:Sphere),hv,⟨u,hu',rfl⟩,?_⟩
    rintro ⟨z,hz,hez⟩
    have hzv : z=v:=OnePoint.coe_injective hez
    subst z
    exact not_lt_of_ge hv' hz
lemma continuum_point_at_radius {S : Set Sphere} (hS : IsPreconnected S)
    {p : ℂ} (hp : (p:Sphere)∈S) (hinf : ∞∈S) {R : ℝ} (hR : 0≤R) :
    ∃ q : ℂ,(q:Sphere)∈S ∧ dist p q=R := by
  let f : C(Sphere,Sphere):=ContinuousMap.id Sphere
  have h1 : f (p:Sphere)∈((↑) '' closedBall p R : Set Sphere):=⟨p,mem_closedBall_self hR,rfl⟩
  have h2 : f ∞∉((↑) '' ball p R : Set Sphere) := by
    rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  obtain ⟨x,hx,z,hz,hzx⟩:=CannonCarrierCharging.spherical_radial_level_preimage f S hS p hp hinf h1 h2 R ⟨le_rfl,le_rfl⟩
  refine ⟨z,?_,?_⟩
  · exact hzx ▸ hx
  · simpa only [mem_sphere,dist_comm] using hz
end CannonRadialWitness
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.ThreeMarksTwoMetrics ===
section
section
section
section
noncomputable section
namespace CannonFiniteNormalization
open Set Metric
lemma three_marks_two_metrics {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (v : Fin 3 → X) (w : Fin 3 → Y) {s t : ℝ}
    (hv : ∀ i j,i ≠ j → s ≤ dist (v i) (v j))
    (hw : ∀ i j,i ≠ j → t ≤ dist (w i) (w j)) (x : X) (y : Y) :
    ∃ i,s/2 ≤ dist x (v i) ∧ t/2 ≤ dist y (w i) := by
  classical
  by_contra hn
  have hc (i : Fin 3) : dist x (v i) < s/2 ∨ dist y (w i) < t/2 := by
    by_cases hi : s/2 ≤ dist x (v i)
    · exact Or.inr (lt_of_not_ge (fun hh=>hn ⟨i,hi,hh⟩))
    · exact Or.inl (lt_of_not_ge hi)
  let b : Fin 3 → Bool:=fun i=>decide (dist x (v i) < s/2)
  have hb : Function.Injective b := by
    intro i j hij
    by_contra hne
    have heq : (dist x (v i) < s/2)↔(dist x (v j) < s/2) := by
      simpa only [b,decide_eq_decide] using hij
    by_cases hi : dist x (v i) < s/2
    · have hj:=heq.mp hi
      have ht:=dist_triangle (v i) x (v j)
      rw [dist_comm (v i) x] at ht
      have hs:=hv i j hne
      linarith
    · have hi':=(hc i).resolve_left hi
      have hj':=(hc j).resolve_left (fun hj=>hi (heq.mpr hj))
      have ht:=dist_triangle (w i) y (w j)
      rw [dist_comm (w i) y] at ht
      have hs:=hw i j hne
      linarith
  have hh:=Fintype.card_le_of_injective b hb
  norm_num at hh
lemma normalized_outer_endpoint {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) (v : Fin 3 → X) (w : Fin 3 → Y)
    {s t R B : ℝ} (hv : ∀ i j,i ≠ j → s ≤ dist (v i) (v j))
    (hw : ∀ i j,i ≠ j → t ≤ dist (w i) (w j))
    (hmark : ∀ i,f (v i)=w i) (hR : R ≤ s/2) (hB : B ≤ t/2) (o : X) :
    ∃ z : X,R ≤ dist o z ∧ B ≤ dist (f z) (f o) := by
  obtain ⟨i,hi,hwi⟩:=three_marks_two_metrics v w hv hw o (f o)
  refine ⟨v i,hR.trans hi,?_⟩
  rw [hmark i,dist_comm]
  exact hB.trans hwi
lemma nearby_marks_separated {X : Type*} [PseudoMetricSpace X]
    (a v : Fin 3 → X) {s e : ℝ}
    (ha : ∀ i j,i ≠ j → s ≤ dist (a i) (a j))
    (hv : ∀ i,dist (a i) (v i) ≤ e) :
    ∀ i j,i ≠ j → s-2*e ≤ dist (v i) (v j) := by
  intro i j hij
  have h:=dist_triangle (a i) (v i) (a j)
  have h':=dist_triangle (v i) (v j) (a j)
  rw [dist_comm (v j) (a j)] at h'
  have hi:=hv i
  have hj:=hv j
  have hs:=ha i j hij
  linarith
lemma moving_normalized_outer_endpoint {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) (a v : Fin 3 → X) (w : Fin 3 → Y)
    {s t e R B : ℝ} (ha : ∀ i j,i ≠ j → s ≤ dist (a i) (a j))
    (hv : ∀ i,dist (a i) (v i) ≤ e)
    (hw : ∀ i j,i ≠ j → t ≤ dist (w i) (w j))
    (hmark : ∀ i,f (v i)=w i) (hR : R ≤ (s-2*e)/2)
    (hB : B ≤ t/2) (o : X) :
    ∃ z : X,R ≤ dist o z ∧ B ≤ dist (f z) (f o) :=
  normalized_outer_endpoint f v w (nearby_marks_separated a v ha hv)
    hw hmark hR hB o
end CannonFiniteNormalization
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.CarrierHomeomorph ===
section
section
section
section
noncomputable section
namespace CannonRoundRadial
open Set Metric Topology
theorem carrier_homeomorph {X Y Z ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (A : ι → Set X) (K : ι → Set Y)
    (hc : ∀ S : Set Y,IsPreconnected S →
      IsPreconnected (⋃ (i : {i : ι // (S∩K i).Nonempty}),A i.val))
    (N : Y ≃ₜ Z) (S : Set Z) (hS : IsPreconnected S) :
    IsPreconnected (⋃ (i : {i : ι // (S∩N '' K i).Nonempty}),A i.val) := by
  have he (i : ι) : (S∩N '' K i).Nonempty ↔ (N ⁻¹' S∩K i).Nonempty := by
    constructor
    · rintro ⟨_,hs,⟨x,hx,rfl⟩⟩
      exact ⟨x,hs,hx⟩
    · rintro ⟨x,hx,hk⟩
      exact ⟨N x,hx,⟨x,hk,rfl⟩⟩
  have hpre : IsPreconnected (N ⁻¹' S) := by
    rw [←Homeomorph.image_symm]
    exact hS.image N.symm N.symm.continuous.continuousOn
  have hu : (⋃ (i : {i : ι // (S∩N '' K i).Nonempty}),A i.val)=
      (⋃ (i : {i : ι // (N ⁻¹' S∩K i).Nonempty}),A i.val) := by
    ext x
    simp only [mem_iUnion,Subtype.exists]
    constructor <;> rintro ⟨i,hi,hx⟩
    · exact ⟨i,(he i).mp hi,hx⟩
    · exact ⟨i,(he i).mpr hi,hx⟩
  rw [hu]
  exact hc _ hpre
theorem round_realization {X ι : Type*} [PseudoMetricSpace X]
    (A : ι → Set X) (K : ι → Set (OnePoint ℂ))
    (f : C(X,OnePoint ℂ)) (hfs : Function.Surjective f)
    (hpre : ∀ S : Set (OnePoint ℂ),f ⁻¹' S⊆
      ⋃ (i : {i : ι // (S∩K i).Nonempty}),A i.val)
    (hc : ∀ S : Set (OnePoint ℂ),IsPreconnected S →
      IsPreconnected (⋃ (i : {i : ι // (S∩K i).Nonempty}),A i.val))
    (eps : ℝ) (hfib : ∀ x y,f x=f y → dist x y≤eps)
    (N : OnePoint ℂ≃ₜOnePoint ℂ) :
    ∃ g : C(X,Round),Function.Surjective g ∧
      (∀ x,g x=CannonMobius.roundChart (N (f x))) ∧
      (∀ x y,g x=g y → dist x y≤eps) ∧
      (∀ S : Set Round,g ⁻¹' S⊆
        ⋃ (i : {i : ι // (S∩(N.trans CannonMobius.roundChart) '' K i).Nonempty}),A i.val) ∧
      (∀ p : Round,∀ t : ℝ,IsPreconnected
        (⋃ (i : {i : ι // (sphere p t∩(N.trans CannonMobius.roundChart) '' K i).Nonempty}),A i.val)) := by
  let E : OnePoint ℂ≃ₜRound:=N.trans CannonMobius.roundChart
  let g : C(X,Round):=⟨E ∘ f,E.continuous.comp f.continuous⟩
  refine ⟨g,E.surjective.comp hfs,fun x=>rfl,?_,?_,?_⟩
  · intro x y hxy
    exact hfib x y (E.injective hxy)
  · intro S x hx
    have hx' : f x∈E ⁻¹' S:=hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hpre (E ⁻¹' S) (show x∈f ⁻¹' (E ⁻¹' S) from hx'))
    obtain ⟨q,hq,hqK⟩:=i.property
    exact mem_iUnion.mpr ⟨⟨i.val,⟨E q,hq,⟨q,hqK,rfl⟩⟩⟩,hi⟩
  · intro p t
    exact carrier_homeomorph A K hc E _ (metric_sphere_preconnected p t)
end CannonRoundRadial
end
end
section
noncomputable section
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonCarrierCharging CannonUniformization
open scoped OnePoint
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_annular_metric_carriers (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ L c : ℝ,1≤L ∧ 0<c ∧ c≤1 ∧ ∀ {Y κ : Type*},∀ [PseudoMetricSpace Y],
      ∀ A : κ → Set (Boundary D),∀ K : κ → Set (Y),
      ∀ f : C(Boundary D,Y),
      (∀ S : Set (Y),f ⁻¹' S⊆
        ⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val) →
      ∀ (o a₀ b₀ z₀ : Boundary D) (r R : ℝ),0<r → 0<R →
        dist o a₀≤r → R≤dist o b₀ → R≤dist o z₀ →
      ∀ (p : Y) (a b : ℝ),
        dist (f o) p≤a →
        b≤dist (f a₀) p →
        dist (f b₀) p≤a →
        b≤dist (f z₀) p →
      ∀ t∈Icc a b,
        ∃ x∈⋃(d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
        ∃ y∈⋃(d : {d : κ // (sphere p t∩K d).Nonempty}),A d.val,
          ∀ γ : Path x y,range γ∈annulusFamily o (L*r) (c*R) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨L,hL,hinner⟩:=boundary_controlled_paths D hδ φ
  obtain ⟨c,hc,hc1,houter⟩:=boundary_outside_paths D hδ φ
  refine ⟨L,c,hL,hc,hc1,?_⟩
  intro Y κ _ A K f hpre o a₀ b₀ z₀ r R hr hR ha₀ hb₀ hz₀ p a b ho ha hb hz
  have hi:=hinner o o a₀ r hr (by change dist o o≤r; simpa using hr.le) ha₀
  have ho':=houter o b₀ z₀ R hR hb₀ hz₀
  let γ : Path o a₀:=hi.somePath
  let η : Path b₀ z₀:=ho'.somePath
  have hγ : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hη : IsPreconnected (range η) := isPreconnected_range η.continuous
  have hhγ : range γ⊆closedBall o (L*r) := by
    rintro x ⟨t,rfl⟩
    have hh:=hi.somePath_mem t
    change dist o (γ t)<L*r at hh
    exact (dist_comm (γ t) o).le.trans hh.le
  have hhη : range η⊆(ball o (c*R))ᶜ := by
    rintro x ⟨t,rfl⟩ hx
    have hh:=ho'.somePath_mem t
    change c*R<dist o (η t) at hh
    have hx':=mem_ball.mp hx
    rw [dist_comm] at hx'
    exact (not_lt_of_ge hh.le) hx'
  exact radial_continua_carrier_crossing f A K hpre (range γ) (range η) hγ hη
    o (L*r) (c*R) hhγ hhη p a b
    ⟨o,⟨0,γ.source⟩,a₀,⟨1,γ.target⟩,ho,ha⟩
    ⟨b₀,⟨0,η.source⟩,z₀,⟨1,η.target⟩,hb,hz⟩
end CannonRelease
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.BoundaryNormalizedAnnularCarriers ===
section
section
section
section
noncomputable section
namespace CannonRelease
open Set Metric Topology CannonGraph CannonCarrierCharging CannonUniformization
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_normalized_annular_carriers (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ L c : ℝ,1 ≤ L ∧ 0 < c ∧ c ≤ 1 ∧ ∀ {Y κ : Type*},∀ [PseudoMetricSpace Y],
      ∀ A : κ → Set (Boundary D),∀ K : κ → Set Y,
      ∀ f : C(Boundary D,Y),
      (∀ S : Set Y,f ⁻¹' S ⊆
        ⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val) →
      ∀ v : Fin 3 → Boundary D,∀ w : Fin 3 → Y,∀ s t : ℝ,
        (∀ i j,i ≠ j → s ≤ dist (v i) (v j)) →
        (∀ i j,i ≠ j → t ≤ dist (w i) (w j)) →
        (∀ i,f (v i)=w i) →
      ∀ (o a₀ b₀ : Boundary D) (r R : ℝ),0 < r → 0 < R → R ≤ s/2 →
        dist o a₀ ≤ r → R ≤ dist o b₀ →
      ∀ a b : ℝ,0 ≤ a → b ≤ t/2 →
        b ≤ dist (f a₀) (f o) → dist (f b₀) (f o) ≤ a →
      ∀ q∈Icc a b,
        ∃ x∈⋃(d : {d : κ // (sphere (f o) q∩K d).Nonempty}),A d.val,
        ∃ y∈⋃(d : {d : κ // (sphere (f o) q∩K d).Nonempty}),A d.val,
          ∀ γ : Path x y,range γ∈annulusFamily o (L*r) (c*R) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨L,c,hL,hc,hc1,hcross⟩:=boundary_annular_metric_carriers D hδ φ
  refine ⟨L,c,hL,hc,hc1,?_⟩
  intro Y κ _ A K f hpre v w s t hv hw hmark o a₀ b₀ r R hr hR hRs ha₀ hb₀
    a b ha hb hfa hfb
  obtain ⟨z,hz,hfz⟩:=CannonFiniteNormalization.normalized_outer_endpoint
    f v w hv hw hmark hRs hb o
  exact hcross A K f hpre o a₀ b₀ z r R hr hR ha₀ hb₀ hz
    (f o) a b (by simpa using ha) hfa hfb hfz
end CannonRelease
end
end
end
end
section
noncomputable section
namespace CannonTileTopology
open Set Topology Metric
open scoped OnePoint
lemma regular_tiles_inter_frontier {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : closure (interior A)=A) (hB : closure (interior B)=B)
    (hd : Disjoint (interior A) (interior B)) {x : X} (hxA : x∈A) (hxB : x∈B) :
    x∈frontier A ∩ frontier B := by
  have hda : Disjoint (interior A) B := hB ▸ hd.closure_right isOpen_interior
  have hdb : Disjoint A (interior B) := hA ▸ hd.closure_left isOpen_interior
  exact ⟨⟨subset_closure hxA,fun h=>Set.disjoint_left.mp hda h hxB⟩,
    ⟨subset_closure hxB,fun h=>Set.disjoint_left.mp hdb hxA h⟩⟩
lemma disk_center_tile_incidence {X κ ν : Type*} [TopologicalSpace X]
    (K : κ → Set X) (V : κ → Set ν) (B : ν → Set X) (p : ν → X)
    (hreg : ∀ d,closure (interior (K d))=K d)
    (hd : Pairwise (fun d e=>Disjoint (interior (K d)) (interior (K e))))
    (hfront : ∀ d,frontier (K d)⊆⋃ j∈V d,B j)
    (hsep : ∀ i j,i≠j → p i∉B j)
    (hvertex : ∀ j,∃ d,j∈V d ∧ p j∈K d) :
    ∀ j d,p j∈K d → j∈V d := by
  intro j d hj
  by_contra hn
  obtain ⟨e,hje,hpe⟩:=hvertex j
  have hde : d≠e:=by intro h; subst e; exact hn hje
  have hf:=(regular_tiles_inter_frontier (hreg d) (hreg e) (hd hde) hj hpe).1
  obtain ⟨i,hi,hpi⟩:=mem_iUnion₂.mp (hfront d hf)
  exact hsep j i (fun h=>hn (h ▸ hi)) hpi
lemma compact_trace {K : Set (OnePoint ℂ)} (hc : IsClosed K) (hpole : ∞∉K) :
    IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) := by
  have he : (↑) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' K)=K := by
    apply image_preimage_eq_of_subset
    intro x hx
    exact OnePoint.ne_infty_iff_exists.mp (fun h=>hpole (h ▸ hx))
  have hc' : IsClosed (((↑) : ℂ → OnePoint ℂ) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' K)) := by rw [he]; exact hc
  exact (OnePoint.isClosed_image_coe.mp hc').2
lemma image_regular {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {K : Set X} (hk : closure (interior K)=K) :
    closure (interior (f '' K))=f '' K := by
  rw [←f.image_interior,←f.image_closure,hk]
lemma trace_frontier (K : Set (OnePoint ℂ)) :
    frontier (((↑) : ℂ → OnePoint ℂ) ⁻¹' K)=
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' frontier K :=
  (OnePoint.isOpenMap_coe.preimage_frontier_eq_frontier_preimage
    OnePoint.continuous_coe K).symm
lemma trace_regular {K : Set (OnePoint ℂ)} (hk : closure (interior K)=K) :
    closure (interior (((↑) : ℂ → OnePoint ℂ) ⁻¹' K))=
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' K := by
  rw [←OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage
      OnePoint.continuous_coe,
    ←OnePoint.isOpenMap_coe.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe,hk]
end CannonTileTopology
namespace CannonTileTopology
open Set Metric Topology
open scoped OnePoint
lemma coe_image_interior (K : Set ℂ) :
    interior (((↑) : ℂ → OnePoint ℂ) '' K)=((↑) : ℂ → OnePoint ℂ) '' interior K := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z,hz,rfl⟩:=interior_subset hx
    have h:=OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage OnePoint.continuous_coe
      (((↑) : ℂ → OnePoint ℂ) '' K)
    rw [Set.preimage_image_eq _ OnePoint.coe_injective] at h
    exact ⟨z,h ▸ hx,rfl⟩
  · exact OnePoint.isOpenMap_coe.image_interior_subset _
lemma coe_closure_interior {K : Set ℂ} (hc : IsCompact K)
    (hr : closure (interior K)=K) :
    closure (((↑) : ℂ → OnePoint ℂ) '' interior K)=((↑) : ℂ → OnePoint ℂ) '' K := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono interior_subset) (hc.image OnePoint.continuous_coe).isClosed
  · simpa only [hr] using (image_closure_subset_closure_image (OnePoint.continuous_coe (X := ℂ)) (s := interior K))
lemma coe_regular {K : Set ℂ} (hc : IsCompact K) (hr : closure (interior K)=K) :
    closure (interior (((↑) : ℂ → OnePoint ℂ) '' K))=((↑) : ℂ → OnePoint ℂ) '' K := by
  rw [coe_image_interior,coe_closure_interior hc hr]
lemma coe_frontier {K : Set ℂ} (hc : IsCompact K) :
    frontier (((↑) : ℂ → OnePoint ℂ) '' K)=((↑) : ℂ → OnePoint ℂ) '' frontier K := by
  rw [frontier,frontier,(hc.image OnePoint.continuous_coe).isClosed.closure_eq,
    hc.isClosed.closure_eq,coe_image_interior,Set.image_sdiff OnePoint.coe_injective]
lemma coe_interior_frontier {K : Set ℂ} (hc : IsCompact K)
    (hr : closure (interior K)=K) :
    frontier (((↑) : ℂ → OnePoint ℂ) '' interior K)=((↑) : ℂ → OnePoint ℂ) '' frontier K := by
  rw [frontier,coe_closure_interior hc hr,
    (OnePoint.isOpenMap_coe _ isOpen_interior).interior_eq,
    frontier,hc.isClosed.closure_eq,Set.image_sdiff OnePoint.coe_injective]
lemma segment_two_closedBalls {a b : ℂ} {r s : ℝ}
    (h : dist a b=r+s) : segment ℝ a b⊆closedBall a r∪closedBall b s := by
  intro z hz
  have he:=dist_add_dist_of_mem_segment hz
  rw [h,dist_comm a z] at he
  by_cases hza : dist z a≤r
  · exact Or.inl hza
  · exact Or.inr (show dist z b ≤ s by linarith)
end CannonTileTopology
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.MarkedChart ===
section
section
noncomputable section
noncomputable section
noncomputable section
namespace CannonMobius
open Set Metric Topology
open scoped OnePoint
public def markedChart (i : Fin 3) : Sphere ≃ₜ Sphere:=![1,chartZero,chartOne] i
lemma markedChart_biholomorphic (i : Fin 3) : markedChart i∈biholomorphic := by
  fin_cases i
  · exact biholomorphic.one_mem
  · exact biholomorphic.mul_mem (affine_biholomorphic _ _ _) inversion_biholomorphic
  · exact biholomorphic.mul_mem
      (biholomorphic.mul_mem (affine_biholomorphic _ _ _) inversion_biholomorphic)
      (affine_biholomorphic _ _ _)
lemma markedChart_isometry (i : Fin 3) : Isometry (markedChart i) := by
  fin_cases i
  · exact isometry_id
  · exact chartZero_isometry
  · exact chartOne_isometry
lemma markedChart_pole (i : Fin 3) : markedChart i (std i)=∞ := by
  fin_cases i
  · rfl
  · change affine 4 0 _ (inv ((0:ℂ):Sphere))=∞
    rw [inv_zero,affine_infty]
  · change affine 5 (-1) _ (inv (affine (-1) 1 _ ((1:ℂ):Sphere)))=∞
    rw [affine_coe]
    norm_num
lemma markedChart_other (i j : Fin 3) (hij : i≠j) :
    ∃ z : ℂ,markedChart i (std j)=(z:Sphere) ∧ ‖z‖≤4 := by
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact ⟨0,rfl,by norm_num⟩
  · exact ⟨1,rfl,by norm_num⟩
  · refine ⟨0,?_,by norm_num⟩
    change affine 4 0 _ (inv ∞)=_
    rw [inv_infty,affine_coe]
    norm_num
  · exact ⟨4,by simpa [markedChart,std] using chartZero_finite (z:=1) (by norm_num),by norm_num⟩
  · refine ⟨-1,?_,by norm_num⟩
    change affine 5 (-1) _ (inv (affine (-1) 1 (by norm_num) ∞))=_
    rw [affine_infty,inv_infty,affine_coe]
    norm_num
  · exact ⟨4,by simpa [markedChart,std] using chartOne_finite (z:=0) (by norm_num),by norm_num⟩
lemma coordinate_bound_away_pole {δ : ℝ} (hδ : 0<δ) :
    ∃ B : ℝ,1≤B ∧ ∀ z : ℂ,δ≤dist (z:Sphere) ∞ → ‖z‖≤B := by
  let K : Set Sphere:={p | δ≤dist p ∞}
  have hK : IsClosed K:=isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hinfinity : ∞∉K := by simpa [K] using hδ
  have hc:=CannonTileTopology.compact_trace hK hinfinity
  obtain ⟨B,hB⟩:=hc.isBounded.subset_closedBall 0
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro z hz
  have hh:=hB hz
  rw [mem_closedBall,dist_zero_right] at hh
  exact hh.trans (le_max_right _ _)
lemma coordinate_comparison {B : ℝ} (_hB : 0≤B) {z w : ℂ}
    (hz : ‖z‖≤B) (hw : ‖w‖≤B) :
    dist z w≤(B^2+4)*dist (z:Sphere) (w:Sphere) := by
  have he:=coe_dist_sq z w
  have hd : 0<(‖z‖^2+4)*(‖w‖^2+4):=by positivity
  have hz2:=pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hw2:=pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hden : (‖z‖^2+4)*(‖w‖^2+4)≤(B^2+4)^2 := by
    calc
      _ ≤ (B^2+4)*(B^2+4):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _:=by ring
  have hs : dist z w^2 ≤ ((B^2+4)*dist (z:Sphere) (w:Sphere))^2 := by
    have hh:=(div_eq_iff hd.ne').mp he.symm
    have hm:=mul_le_mul_of_nonneg_left hden (sq_nonneg (dist (z:Sphere) (w:Sphere)))
    nlinarith [sq_nonneg (dist z w)]
  have hn : 0≤(B^2+4)*dist (z:Sphere) (w:Sphere):=by positivity
  nlinarith [dist_nonneg (x:=z) (y:=w)]
end CannonMobius
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.ThreeMarksAvoidTwo ===
section
section
section
section
noncomputable section
namespace CannonFiniteNormalization
open Set Metric
variable {X Y : Type*} [MetricSpace X]
lemma three_marks_avoid_two_points (v : Fin 3 → X) {sep : ℝ}
    (hv : ∀ i j,i≠j → sep≤dist (v i) (v j)) (x y : X) :
    ∃ i,sep/2≤dist x (v i) ∧ sep/2≤dist y (v i) := by
  classical
  by_contra hn
  have hc (i : Fin 3) : dist x (v i)<sep/2 ∨ dist y (v i)<sep/2 := by
    by_cases hi : sep/2≤dist x (v i)
    · exact Or.inr (lt_of_not_ge (fun hh=>hn ⟨i,hi,hh⟩))
    · exact Or.inl (lt_of_not_ge hi)
  let b : Fin 3 → Bool:=fun i=>decide (dist x (v i)<sep/2)
  have hb : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hsv:=hv i j hne
    have hd (z : X) (hi : dist z (v i)<sep/2) (hj : dist z (v j)<sep/2) : False := by
      have ht:=dist_triangle (v i) z (v j)
      rw [dist_comm (v i) z] at ht
      linarith
    have heq : (dist x (v i)<sep/2)↔(dist x (v j)<sep/2) := by
      simpa only [b,decide_eq_decide] using hij
    by_cases hi : dist x (v i)<sep/2
    · exact hd x hi (heq.mp hi)
    · exact hd y ((hc i).resolve_left hi) ((hc j).resolve_left (fun hj=>hi (heq.mpr hj)))
  have hh:=Fintype.card_le_of_injective b hb
  norm_num at hh
lemma chart_mark_avoiding_images (f : X → Y) (v : Fin 3 → X) (w : Fin 3 → Y)
    {sep eps : ℝ} (hv : ∀ i j,i≠j → sep≤dist (v i) (v j))
    (heps : eps<sep/2) (hfiber : ∀ x y,f x=f y → dist x y≤eps)
    (hmark : ∀ i,f (v i)=w i) (x y : X) :
    ∃ i,sep/2≤dist x (v i) ∧ sep/2≤dist y (v i) ∧ f x≠w i ∧ f y≠w i := by
  obtain ⟨i,hix,hiy⟩:=three_marks_avoid_two_points v hv x y
  refine ⟨i,hix,hiy,?_,?_⟩
  · intro h
    have hh:=hfiber x (v i) (h.trans (hmark i).symm)
    linarith
  · intro h
    have hh:=hfiber y (v i) (h.trans (hmark i).symm)
    linarith
end CannonFiniteNormalization
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.ThreeSeparation ===
section
section
noncomputable section
namespace CannonFiniteNormalization
open Set Metric Topology CannonMobius
open scoped OnePoint
lemma three_separation {X : Type*} [MetricSpace X] (v : Fin 3 → X)
    (hv : Function.Injective v) :
    ∃ s : ℝ,0<s ∧ ∀ i j,i≠j → s≤dist (v i) (v j) := by
  let s:=min (dist (v 0) (v 1)) (min (dist (v 0) (v 2)) (dist (v 1) (v 2)))
  have hpos (i j : Fin 3) (hij : i≠j) : 0<dist (v i) (v j):=dist_pos.mpr (hv.ne hij)
  refine ⟨s,lt_min (hpos 0 1 (by decide)) (lt_min (hpos 0 2 (by decide)) (hpos 1 2 (by decide))),?_⟩
  have h01 : s≤dist (v 0) (v 1):=min_le_left _ _
  have h02 : s≤dist (v 0) (v 2):=(min_le_right _ _).trans (min_le_left _ _)
  have h12 : s≤dist (v 1) (v 2):=(min_le_right _ _).trans (min_le_right _ _)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact h01
  · exact h02
  · rwa [dist_comm]
  · exact h12
  · rwa [dist_comm]
  · rwa [dist_comm]
theorem uniform_relative_chart_selection :
    ∃ C : ℝ,1≤C ∧ ∀ {X : Type*},∀ [MetricSpace X],
    ∀ (f : X → Sphere) (v : Fin 3 → X) (s : ℝ),0<s →
      (∀ i j,i≠j → s≤dist (v i) (v j)) → (∀ i,f (v i)=std i) →
    ∀ (o b : X) (R : ℝ), R ≤ s / 2 → R≤dist o b →
      ∃ i : Fin 3,R≤dist o (v i) ∧ ∃ u : X,R≤dist o u ∧
        ∃ x p : ℂ,markedChart i (f o)=(x:Sphere) ∧
          markedChart i (f u)=(p:Sphere) ∧ dist x p≤C*dist (f o) (f b) := by
  obtain ⟨t,ht,hstd⟩:=three_separation std std_injective
  let δ:=t/4
  have hδ : 0<δ:=by dsimp [δ]; positivity
  obtain ⟨B,hB,hbound⟩:=coordinate_bound_away_pole hδ
  let C:=max 1 (max (B^2+4) ((B+4)/δ))
  have hC : 1≤C:=le_max_left _ _
  have hC1 : B^2+4≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hC2 : (B+4)/δ≤C:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro X _ f v s hs hv hmark o b R hRs hb
  obtain ⟨i,hi,hfi⟩:=three_marks_two_metrics v std hv hstd o (f o)
  have hdist (y : Sphere) : dist (markedChart i y) ∞=dist y (std i) := by
    rw [←markedChart_pole i]
    exact (markedChart_isometry i).dist_eq _ _
  have hxo : markedChart i (f o)≠∞ := by
    intro he
    have hh:=hdist (f o)
    rw [he,dist_self] at hh
    linarith
  obtain ⟨x,hx⟩:=OnePoint.ne_infty_iff_exists.mp hxo
  have hxn : ‖x‖≤B := by
    apply hbound
    rw [hx,hdist]
    exact (by dsimp [δ]; linarith : δ≤t/2).trans hfi
  by_cases hsmall : dist (f o) (f b)<δ
  · have hbfar : δ≤dist (markedChart i (f b)) ∞ := by
      rw [hdist]
      have hh:=dist_triangle (f o) (f b) (std i)
      dsimp [δ] at *
      linarith
    have hbfin : markedChart i (f b)≠∞ := by intro he; rw [he,dist_self] at hbfar; linarith
    obtain ⟨p,hp⟩:=OnePoint.ne_infty_iff_exists.mp hbfin
    refine ⟨i,hRs.trans hi,b,hb,x,p,hx.symm,hp.symm,?_⟩
    have hpn : ‖p‖≤B:=hbound p (by rwa [hp])
    calc
      dist x p ≤ (B^2+4)*dist (x:Sphere) (p:Sphere):=coordinate_comparison (by linarith) hxn hpn
      _ = (B^2+4)*dist (f o) (f b):=by rw [hx,hp,(markedChart_isometry i).dist_eq]
      _ ≤ C*dist (f o) (f b):=mul_le_mul_of_nonneg_right hC1 dist_nonneg
  · obtain ⟨j,hj,hij⟩:=three_marks_avoid_two_points v hv o (v i)
    have hne : i≠j := by intro he; rw [he,dist_self] at hij; linarith
    obtain ⟨p,hp,hpn⟩:=markedChart_other i j hne
    refine ⟨i,hRs.trans hi,v j,hRs.trans hj,x,p,hx.symm,by rw [hmark,hp],?_⟩
    calc
      dist x p ≤ ‖x‖+‖p‖:=dist_le_norm_add_norm _ _
      _ ≤ B+4:=add_le_add hxn hpn
      _ = ((B+4)/δ)*δ:=by field_simp
      _ ≤ ((B+4)/δ)*dist (f o) (f b):=mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (by positivity)
      _ ≤ C*dist (f o) (f b):=mul_le_mul_of_nonneg_right hC2 dist_nonneg
end CannonFiniteNormalization
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.PreimageCarrierPostcompose ===
section
section
noncomputable section
namespace CannonCarrierCharging
open Set Metric Topology CannonMobius CannonUniformization CannonRadialWitness
open scoped OnePoint
lemma preimage_carrier_postcompose {X Y Z κ : Type*}
    (A : κ → Set X) (K : κ → Set Y) (f : X → Y) (N : Y → Z)
    (hpre : ∀ S : Set Y,f ⁻¹' S ⊆ ⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val) :
    ∀ S : Set Z,(N ∘ f) ⁻¹' S ⊆ ⋃(d : {d : κ // (S∩N '' K d).Nonempty}),A d.val := by
  intro S x hx
  obtain ⟨d,hd⟩:=mem_iUnion.mp (hpre (N ⁻¹' S) hx)
  obtain ⟨y,hy,hyk⟩:=d.property
  exact mem_iUnion.mpr ⟨⟨d.val,⟨N y,hy,⟨y,hyk,rfl⟩⟩⟩,hd⟩
theorem relative_radial_carrier_witness :
    ∃ C : ℝ,1 ≤ C ∧ ∀ {X κ : Type*},∀ [MetricSpace X],
    ∀ (L σ : ℝ),
      (∀ o u v : X,∀ s : ℝ,0<s → dist o u ≤ s → dist o v ≤ s →
        JoinedIn (closedBall o (L*s)) u v) →
      (∀ o u v : X,∀ s : ℝ,0<s → s ≤ dist o u → s ≤ dist o v →
        JoinedIn (ball o (σ*s))ᶜ u v) →
    ∀ (A : κ → Set X) (K : κ → Set Sphere) (f : C(X,Sphere)),
      (∀ S : Set Sphere,f ⁻¹' S ⊆ ⋃(d : {d : κ // (S∩K d).Nonempty}),A d.val) →
    ∀ (v : Fin 3 → X) (s : ℝ),0<s →
      (∀ i j,i≠j → s ≤ dist (v i) (v j)) → (∀ i,f (v i)=std i) →
    ∀ (o a₀ b₀ : X) (r R ε η : ℝ),0<r → 0<R → R  ≤  s/2 →
      dist o a₀ ≤ r → R ≤ dist o b₀ →
      0<dist (f o) (f b₀) → 0<ε → 0 ≤ η → η ≤ 1 → 102*η*C^2<ε^2 →
      ε*dist (f o) (f b₀)<dist (f o) (f a₀) →
    ∃ i : Fin 3,∃ p : ℂ,∃ a b : ℝ,0 ≤ a ∧ a ≤ b ∧
      b ≤ 3*(C*dist (f o) (f b₀)) ∧ b-a=η*(C*dist (f o) (f b₀)) ∧
      ∀ t∈Icc a b,
        ∃ x∈⋃(d : {d : κ // (((↑) '' sphere p t : Set Sphere)∩markedChart i '' K d).Nonempty}),A d.val,
        ∃ y∈⋃(d : {d : κ // (((↑) '' sphere p t : Set Sphere)∩markedChart i '' K d).Nonempty}),A d.val,
          ∀ γ : Path x y,range γ∈annulusFamily o (L*r) (σ*R) := by
  obtain ⟨C,hC,hsel⟩:=CannonFiniteNormalization.uniform_relative_chart_selection
  refine ⟨C,hC,?_⟩
  intro X κ _ L σ hinner houter A K f hpre v s hs hv hmark o a₀ b₀ r R ε η hr hR hRs ha₀ hb₀ hdb hε hη hη1 hηε hdiff
  obtain ⟨i,hi,u,hu,x,p,hx,hp,hxp⟩:=hsel f v s hs hv hmark o b₀ R hRs hb₀
  let g : C(X,Sphere):=⟨fun y=>markedChart i (f y),(markedChart i).continuous.comp f.continuous⟩
  have hgpole : g (v i)=∞:=by change markedChart i (f (v i))=∞; rw [hmark,markedChart_pole]
  have hiE:=hinner o o a₀ r hr (by simpa using hr.le) ha₀
  have hoF:=houter o u (v i) R hR hu hi
  let γ : Path o a₀:=hiE.somePath
  let ζ : Path u (v i):=hoF.somePath
  let E:=range γ
  let F:=range ζ
  have hE : IsPreconnected E:=isPreconnected_range γ.continuous
  have hF : IsPreconnected F:=isPreconnected_range ζ.continuous
  have hEa : a₀∈E:=⟨1,γ.target⟩
  have hEo : o∈E:=⟨0,γ.source⟩
  have hFu : u∈F:=⟨0,ζ.source⟩
  have hFv : v i∈F:=⟨1,ζ.target⟩
  have hEin : E ⊆ closedBall o (L*r):=by rintro y ⟨t,rfl⟩; exact hiE.somePath_mem t
  have hFout : F ⊆ (ball o (σ*R))ᶜ:=by rintro y ⟨t,rfl⟩; exact hoF.somePath_mem t
  have hgF : IsPreconnected (g '' F):=hF.image g g.continuous.continuousOn
  have hFp : (p:Sphere)∈g '' F:=⟨u,hFu,hp⟩
  have hFinf : ∞∈g '' F:=⟨v i,hFv,hgpole⟩
  let S:=C*dist (f o) (f b₀)
  have hS : 0<S:=mul_pos (by linarith) hdb
  obtain ⟨q,hq,hpq⟩:=continuum_point_at_radius hgF hFp hFinf hS.le
  have hxy : 102*η*S^2<dist (x:Sphere) (g a₀)^2 := by
    have he : dist (x:Sphere) (g a₀)=dist (f o) (f a₀) := by
      rw [←hx]
      exact (markedChart_isometry i).dist_eq _ _
    rw [he]
    have hh:=mul_lt_mul_of_pos_right hηε (sq_pos_of_pos hdb)
    have hh' : (ε*dist (f o) (f b₀))^2<dist (f o) (f a₀)^2:=
      pow_lt_pow_left₀ hdiff (by positivity) (by decide)
    dsimp [S]
    nlinarith [hh']
  obtain ⟨c,hc,a,b,ha,hab,hb,hw,uE,huE,vE,hvE,huE',hvE'⟩:=spherical_two_center_band
    (hE.image g g.continuous.continuousOn) (show (x:Sphere)∈g '' E from ⟨o,hEo,hx⟩)
    (mem_image_of_mem g hEa) hS hpq hxp hη hη1 hxy
  have hcF : (c:Sphere)∈g '' F:=by rcases hc with rfl|rfl; exact hFp; exact hq
  obtain ⟨uF,huF,hguF⟩:=hcF
  obtain ⟨uE,huE,rfl⟩:=huE
  obtain ⟨vE,hvE,rfl⟩:=hvE
  refine ⟨i,c,a,b,ha,hab,hb,hw,?_⟩
  apply spherical_continua_carrier_crossing g A (fun d=>markedChart i '' K d)
    (preimage_carrier_postcompose A K f (markedChart i) hpre) E F hE hF
    o (L*r) (σ*R) hEin hFout c a b
    ⟨uE,huE,vE,hvE,huE',hvE'⟩
  refine ⟨uF,huF,v i,hFv,?_,?_⟩
  · exact ⟨c,mem_closedBall_self ha,hguF.symm⟩
  · rw [hgpole]
    exact OnePoint.infty_notMem_image_coe
end CannonCarrierCharging
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.AnalyticFixInftyAffine ===
section
section
noncomputable section
namespace CannonMobius
open Set
open scoped OnePoint
lemma analytic_fix_infty_eq_affine (f : Sphere ≃ₜ Sphere) (hInfinity : f ∞=∞)
    (hf : f ∈ biholomorphic) : ∃ a b : ℂ, ∃ ha : a ≠ 0, f=affine a b ha := by
  obtain ⟨a,b,ha,he⟩ := analytic_fix_infty_affine f hInfinity hf.1 hf.2
  refine ⟨a,b,ha,?_⟩
  apply Homeomorph.ext
  intro p
  induction p using OnePoint.rec with
  | infty => exact hInfinity
  | coe z => exact he z
theorem biholomorphic_normal_form (f : Sphere ≃ₜ Sphere) (hf : f ∈ biholomorphic) :
    (∃ a b : ℂ, ∃ ha : a ≠ 0, f=affine a b ha) ∨
    (∃ p a b : ℂ, ∃ ha : a ≠ 0,
      f=affine 1 p one_ne_zero*inversion*affine a b ha) := by
  by_cases hInfinity : f ∞=∞
  · exact Or.inl (analytic_fix_infty_eq_affine f hInfinity hf)
  · have hp : ∃ p : ℂ, f ∞=(p:Sphere) := by
      induction h : f ∞ using OnePoint.rec with
      | infty => exact (hInfinity h).elim
      | coe p => exact ⟨p,rfl⟩
    obtain ⟨p,hp⟩ := hp
    let N : Sphere ≃ₜ Sphere := inversion*affine 1 (-p) one_ne_zero
    have hNg : N ∈ biholomorphic := biholomorphic.mul_mem inversion_biholomorphic
      (affine_biholomorphic 1 (-p) one_ne_zero)
    have hNf : (N*f) ∞=∞ := by
      change inv (affine 1 (-p) one_ne_zero (f ∞))=∞
      rw [hp,affine_coe]
      simp only [one_mul,add_neg_cancel,inv_zero]
    obtain ⟨a,b,ha,he⟩ := analytic_fix_infty_eq_affine (N*f) hNf (biholomorphic.mul_mem hNg hf)
    have hNi : N⁻¹=affine 1 p one_ne_zero*inversion := by
      rw [show N=inversion*affine 1 (-p) one_ne_zero from rfl,mul_inv_rev]
      change (affine 1 (-p) one_ne_zero).symm*inversion=affine 1 p one_ne_zero*inversion
      rw [affine_symm]
      simp only [inv_one,neg_neg,div_one]
    refine Or.inr ⟨p,a,b,ha,?_⟩
    calc
      f=N⁻¹*(N*f) := by rw [← mul_assoc,inv_mul_cancel,one_mul]
      _=affine 1 p one_ne_zero*inversion*affine a b ha := by rw [hNi,he]
theorem biholomorphic_mem_of_generators (S : Subgroup (Sphere ≃ₜ Sphere))
    (ha : ∀ a b : ℂ, ∀ h : a ≠ 0, affine a b h ∈ S) (hi : inversion ∈ S)
    {f : Sphere ≃ₜ Sphere} (hf : f ∈ biholomorphic) : f ∈ S := by
  rcases biholomorphic_normal_form f hf with ⟨a,b,h,rfl⟩ | ⟨p,a,b,h,rfl⟩
  · exact ha a b h
  · exact S.mul_mem (S.mul_mem (ha 1 p one_ne_zero) hi) (ha a b h)
end CannonMobius
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.Quad ===
section
section
noncomputable section
namespace CannonGeneralizedDisk
open Set Metric
open scoped ComplexConjugate OnePoint
public structure Quad where
  A : ℝ
  b : ℂ
  C : ℝ
public def Quad.value (q : Quad) (z : ℂ) : ℝ :=
  q.A*Complex.normSq z-2*(conj q.b*z).re+q.C
public def Quad.discr (q : Quad) : ℝ := Complex.normSq q.b-q.A*q.C
public def Quad.region (q : Quad) : Set (OnePoint ℂ) :=
  {p | p.elim (q.A<0) (fun z=>q.value z<0)}
@[simp] lemma Quad.mem_region_coe (q : Quad) (z : ℂ) :
    (z : OnePoint ℂ)∈q.region ↔ q.value z<0 := Iff.rfl
@[simp] lemma Quad.mem_region_infty (q : Quad) :
    ∞∈q.region ↔ q.A<0 := Iff.rfl
lemma Quad.value_inner (q : Quad) (z : ℂ) :
    q.value z=q.A*‖z‖^2-2*inner ℝ q.b z+q.C := by
  simp only [value,Complex.normSq_eq_norm_sq,Complex.inner,mul_comm (conj q.b) z]
public def Quad.affine (q : Quad) (a b : ℂ) : Quad :=
  ⟨q.A,(q.A:ℂ)*b+a*q.b,
    q.A*Complex.normSq b+2*(conj (a*q.b)*b).re+q.C*Complex.normSq a⟩
public def Quad.inv (q : Quad) : Quad := ⟨q.C,conj q.b,q.A⟩
lemma Quad.affine_value (q : Quad) (a b z : ℂ) :
    (q.affine a b).value (a*z+b)=Complex.normSq a*q.value z := by
  simp only [value,affine,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring
lemma Quad.affine_discr (q : Quad) (a b : ℂ) :
    (q.affine a b).discr=Complex.normSq a*q.discr := by
  simp only [discr,affine,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring
lemma Quad.inv_discr (q : Quad) : q.inv.discr=q.discr := by
  simp only [discr,inv,Complex.normSq_conj]
  ring
lemma Quad.inv_value (q : Quad) {z : ℂ} (hz : z≠0) :
    q.inv.value z⁻¹=q.value z/Complex.normSq z := by
  have hnorm : Complex.normSq z≠0:=(Complex.normSq_pos.mpr hz).ne'
  change q.C*Complex.normSq z⁻¹-2*(conj (conj q.b)*z⁻¹).re+q.A = _
  rw [Complex.normSq_inv]
  simp only [value,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.inv_re,Complex.inv_im]
  field_simp
  ring
lemma Quad.affine_mem_iff (q : Quad) (a b : ℂ) (ha : a≠0) (z : ℂ) :
    (q.affine a b).value (a*z+b)<0 ↔ q.value z<0 := by
  rw [affine_value]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ (Complex.normSq_pos.mpr ha) :
      Complex.normSq a*q.value z<Complex.normSq a*0 ↔ q.value z<0)
lemma Quad.inv_mem_iff (q : Quad) {z : ℂ} (hz : z≠0) :
    q.inv.value z⁻¹<0 ↔ q.value z<0 := by
  rw [inv_value q hz,div_lt_iff₀ (Complex.normSq_pos.mpr hz),zero_mul]
public def disk (a : ℂ) (r : ℝ) : Quad := ⟨1,a,Complex.normSq a-r^2⟩
lemma disk_value (a z : ℂ) (r : ℝ) :
    (disk a r).value z=dist z a^2-r^2 := by
  rw [Quad.value_inner,dist_eq_norm,norm_sub_sq_real]
  simp only [disk,one_mul,Complex.normSq_eq_norm_sq]
  rw [real_inner_comm a z]
  ring
lemma disk_discr (a : ℂ) (r : ℝ) : (disk a r).discr=r^2 := by
  simp [disk,Quad.discr]
lemma disk_region (a : ℂ) {r : ℝ} (hr : 0<r) :
    (disk a r).region=((↑) '' ball a r : Set (OnePoint ℂ)) := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp [disk,Quad.region]
  | coe z =>
    rw [Quad.mem_region_coe,disk_value]
    constructor
    · intro h
      exact ⟨z,by rw [mem_ball]; nlinarith [dist_nonneg (x:=z) (y:=a)],rfl⟩
    · rintro ⟨w,hw,hwz⟩
      have he : w=z:=OnePoint.coe_injective hwz
      subst w
      rw [mem_ball] at hw
      nlinarith [dist_nonneg (x:=z) (y:=a)]
end CannonGeneralizedDisk
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.AffineRegion ===
section
section
noncomputable section
namespace CannonMobius
open Set Metric Topology CannonGeneralizedDisk
open scoped OnePoint
lemma affine_region (q : Quad) (a b : ℂ) (ha : a≠0) :
    affine a b ha '' q.region=(q.affine a b).region := by
  have hf (p : Sphere) : affine a b ha p∈(q.affine a b).region ↔ p∈q.region := by
    induction p using OnePoint.rec with
    | infty => simp only [affine_infty,Quad.mem_region_infty,Quad.affine]
    | coe z => simpa only [affine_coe,Quad.mem_region_coe] using q.affine_mem_iff a b ha z
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (hf p).mpr hp
  · intro hx
    refine ⟨(affine a b ha).symm x,?_,(affine a b ha).apply_symm_apply x⟩
    apply (hf _).mp
    simpa only [Homeomorph.apply_symm_apply] using hx
lemma inversion_region (q : Quad) : inversion '' q.region=q.inv.region := by
  have hf (p : Sphere) : inversion p∈q.inv.region ↔ p∈q.region := by
    induction p using OnePoint.rec with
    | infty =>
      change q.inv.value 0<0 ↔ q.A<0
      simp [Quad.value,Quad.inv]
    | coe z =>
      by_cases hz : z=0
      · subst z
        change inv ((0:ℂ):Sphere)∈q.inv.region ↔ ((0:ℂ):Sphere)∈q.region
        rw [inv_zero]
        simp [Quad.region,Quad.value,Quad.inv]
      · simpa only [show inversion (z:Sphere)=(z⁻¹:ℂ) from inv_coe hz,
          Quad.mem_region_coe] using q.inv_mem_iff hz
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (hf p).mpr hp
  · intro hx
    refine ⟨inversion.symm x,?_,inversion.apply_symm_apply x⟩
    apply (hf _).mp
    simpa only [Homeomorph.apply_symm_apply] using hx
theorem biholomorphic_region (N : Sphere ≃ₜ Sphere) (hN : N∈biholomorphic)
    (q : Quad) (hq : 0<q.discr) :
    ∃ q' : Quad,0<q'.discr ∧ N '' q.region=q'.region := by
  rcases biholomorphic_normal_form N hN with ⟨a,b,ha,rfl⟩|⟨p,a,b,ha,rfl⟩
  · refine ⟨q.affine a b,?_,affine_region q a b ha⟩
    rw [Quad.affine_discr]
    exact mul_pos (Complex.normSq_pos.mpr ha) hq
  · refine ⟨(q.affine a b).inv.affine 1 p,?_,?_⟩
    · rw [Quad.affine_discr,Quad.inv_discr,Quad.affine_discr]
      simpa only [Complex.normSq_one,one_mul] using mul_pos (Complex.normSq_pos.mpr ha) hq
    · rw [←affine_region (q.affine a b).inv 1 p one_ne_zero,
        ←inversion_region (q.affine a b),←affine_region q a b ha]
      rw [Set.image_image,Set.image_image]
      rfl
end CannonMobius
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.CompleteSquare ===
section
section
noncomputable section
namespace CannonGeneralizedDisk
open Set Metric
open scoped ComplexConjugate OnePoint
lemma Quad.complete_square (q : Quad) (hA : q.A≠0) (z : ℂ) :
    q.value z=q.A*(dist z (q.b/(q.A:ℂ))^2-q.discr/q.A^2) := by
  rw [dist_eq_norm,←Complex.normSq_eq_norm_sq]
  simp only [value,discr,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  field_simp
  ring
lemma Quad.finite_disk (q : Quad) (hA : 0<q.A) (hq : 0<q.discr) :
    ∃ a : ℂ,∃ r : ℝ,0<r ∧ q.region=((↑) '' ball a r : Set (OnePoint ℂ)) := by
  let a : ℂ:=q.b/(q.A:ℂ)
  let r : ℝ:=Real.sqrt q.discr/q.A
  have hr : 0<r:=div_pos (Real.sqrt_pos.mpr hq) hA
  have hr2 : r^2=q.discr/q.A^2:=by
    dsimp [r]
    rw [div_pow,Real.sq_sqrt hq.le]
  refine ⟨a,r,hr,?_⟩
  ext p
  induction p using OnePoint.rec with
  | infty => simp [Quad.region,not_lt.mpr hA.le]
  | coe z =>
    rw [Quad.mem_region_coe,q.complete_square hA.ne' z,←hr2]
    change q.A*(dist z a^2-r^2)<0 ↔ (z:OnePoint ℂ)∈(↑) '' ball a r
    have hm : q.A*(dist z a^2-r^2)<0 ↔ dist z a^2-r^2<0 := by
      simpa only [mul_zero] using
        (mul_lt_mul_iff_right₀ hA : q.A*(dist z a^2-r^2)<q.A*0 ↔ dist z a^2-r^2<0)
    rw [hm]
    constructor
    · intro h
      refine ⟨z,mem_ball.mpr ?_,rfl⟩
      nlinarith [dist_nonneg (x:=z) (y:=a)]
    · rintro ⟨w,hw,he⟩
      have he' : w=z:=OnePoint.coe_injective he
      subst w
      have hd:=mem_ball.mp hw
      nlinarith [dist_nonneg (x:=z) (y:=a)]
end CannonGeneralizedDisk
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.ClosureCoeBall ===
section
section
noncomputable section
namespace CannonMobius
open Set Metric Topology CannonGeneralizedDisk
open scoped OnePoint
lemma closure_coe_ball (a : ℂ) {r : ℝ} (hr : 0<r) :
    closure ((↑) '' ball a r : Set Sphere)=(↑) '' closedBall a r := by
  apply subset_antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      (((isCompact_closedBall a r).image OnePoint.continuous_coe).isClosed)
  · rw [←closure_ball a hr.ne']
    exact image_closure_subset_closure_image OnePoint.continuous_coe
theorem biholomorphic_finite_disk (N : Sphere ≃ₜ Sphere) (hN : N∈biholomorphic)
    (a : ℂ) {r : ℝ} (hr : 0<r)
    (hpole : ∞∉N '' ((↑) '' closedBall a r : Set Sphere)) :
    ∃ a' : ℂ,∃ r' : ℝ,0<r' ∧
      N '' ((↑) '' ball a r : Set Sphere)=((↑) '' ball a' r' : Set Sphere) ∧
      N '' ((↑) '' closedBall a r : Set Sphere)=((↑) '' closedBall a' r' : Set Sphere) := by
  have hq : 0<(disk a r).discr:=by rw [disk_discr]; exact sq_pos_of_pos hr
  have hfinite : ∃ q' : Quad,0<q'.A ∧ 0<q'.discr ∧
      N '' (disk a r).region=q'.region := by
    rcases biholomorphic_normal_form N hN with ⟨α,β,hα,rfl⟩|⟨p,α,β,hα,rfl⟩
    · refine ⟨(disk a r).affine α β,by norm_num [Quad.affine,disk],?_,
        affine_region _ α β hα⟩
      rw [Quad.affine_discr]
      exact mul_pos (Complex.normSq_pos.mpr hα) hq
    · let w : ℂ:=-β/α
      have hw : α*w+β=0 := by
        dsimp only [w]
        rw [mul_div_cancel₀ (-β) hα,neg_add_cancel]
      have hmap : (affine 1 p one_ne_zero*inversion*affine α β hα) (w:Sphere)=∞ := by
        change affine 1 p one_ne_zero (inv (affine α β hα (w:Sphere)))=∞
        rw [affine_coe,hw,inv_zero,affine_infty]
      have hwr : r<dist w a := by
        by_contra hn
        exact hpole ⟨(w:Sphere),⟨w,mem_closedBall.mpr (le_of_not_gt hn),rfl⟩,hmap⟩
      have hval : 0<(disk a r).value w := by
        rw [disk_value]
        nlinarith [dist_nonneg (x:=w) (y:=a)]
      have hC : 0<((disk a r).affine α β).C := by
        have he:=Quad.affine_value (disk a r) α β w
        rw [hw] at he
        have he' : ((disk a r).affine α β).C=Complex.normSq α*(disk a r).value w := by
          simpa [Quad.value] using he
        rw [he']
        exact mul_pos (Complex.normSq_pos.mpr hα) hval
      refine ⟨((disk a r).affine α β).inv.affine 1 p,hC,?_,?_⟩
      · rw [Quad.affine_discr,Quad.inv_discr,Quad.affine_discr]
        simpa only [Complex.normSq_one,one_mul] using
          mul_pos (Complex.normSq_pos.mpr hα) hq
      · rw [←affine_region ((disk a r).affine α β).inv 1 p one_ne_zero,
          ←inversion_region ((disk a r).affine α β),←affine_region (disk a r) α β hα]
        rw [Set.image_image,Set.image_image]
        rfl
  obtain ⟨q',hA,hq',he⟩:=hfinite
  obtain ⟨a',r',hr',hreg⟩:=q'.finite_disk hA hq'
  rw [disk_region a hr,hreg] at he
  refine ⟨a',r',hr',he,?_⟩
  rw [←closure_coe_ball a hr,←closure_coe_ball a' hr',N.image_closure,he]
end CannonMobius
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.TangentDiskMeet ===
section
section
noncomputable section
namespace CannonTileTopology
open Set Metric Topology
open scoped OnePoint
lemma tangent_disk_meet {a b : ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (hd : dist a b=r+s) : (closedBall a r∩closedBall b s).Nonempty := by
  let q:=AffineMap.lineMap a b (r/(r+s))
  have hsum : 0<r+s:=add_pos hr hs
  have ht : 0≤r/(r+s):=div_nonneg hr.le hsum.le
  have ht' : r/(r+s)≤1:=(div_le_one hsum).mpr (by linarith)
  refine ⟨q,?_,?_⟩
  · change dist q a≤r
    dsimp [q]
    rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht,hd,div_mul_cancel₀ _ hsum.ne']
  · change dist q b ≤ s
    dsimp [q]
    rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'),hd]
    have he : (1-r/(r+s))*(r+s)=s:=by field_simp; ring
    exact he.le
lemma transformed_disks_touch (N : OnePoint ℂ ≃ₜ OnePoint ℂ)
    {a b a' b' : ℂ} {r s r' s' : ℝ} (hr : 0<r) (hs : 0<s)
    (hd : dist a b=r+s)
    (ha : N '' ((↑) '' closedBall a r : Set (OnePoint ℂ))=(↑) '' closedBall a' r')
    (hb : N '' ((↑) '' closedBall b s : Set (OnePoint ℂ))=(↑) '' closedBall b' s') :
    dist a' b'≤r'+s' := by
  obtain ⟨q,hqa,hqb⟩:=tangent_disk_meet hr hs hd
  have ha' : N (q:OnePoint ℂ)∈((↑) '' closedBall a' r' : Set (OnePoint ℂ)):=
    ha ▸ ⟨(q:OnePoint ℂ),⟨q,hqa,rfl⟩,rfl⟩
  have hb' : N (q:OnePoint ℂ)∈((↑) '' closedBall b' s' : Set (OnePoint ℂ)):=
    hb ▸ ⟨(q:OnePoint ℂ),⟨q,hqb,rfl⟩,rfl⟩
  obtain ⟨u,hu,heu⟩:=ha'
  obtain ⟨v,hv,hev⟩:=hb'
  have huv : u=v:=OnePoint.coe_injective (heu.trans hev.symm)
  subst v
  have ht:=dist_triangle a' u b'
  rw [dist_comm a' u] at ht
  exact ht.trans (add_le_add hu hv)
lemma packing_balls_disjoint {ν : Type*} (z : ν → ℂ) (r : ν → ℝ)
    (hsep : ∀ i j,i≠j → r i+r j≤dist (z i) (z j)) :
    Pairwise fun i j=>Disjoint (ball (z i) (r i)) (ball (z j) (r j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro q hqi hqj
  have h1:=mem_ball.mp hqi
  have h2:=mem_ball.mp hqj
  have ht:=dist_triangle (z i) q (z j)
  rw [dist_comm (z i) q] at ht
  have hs:=hsep i j hij
  linarith
end CannonTileTopology
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.FinitePackingVertex ===
section
section
noncomputable section
namespace CannonMobius
open Set Metric Topology CannonTileTopology
open scoped OnePoint
theorem finite_packing_at_vertex {ν : Type*} (z : ν → ℂ) (r : ν → ℝ)
    (hr : ∀ j,0<r j) (hsep : ∀ i j,i≠j → r i+r j≤dist (z i) (z j))
    (N : Sphere ≃ₜ Sphere) (hN : N∈biholomorphic) (pole : ν)
    (hpole : N (z pole:Sphere)=∞) :
    ∃ c : {j : ν // j≠pole} → ℂ,∃ t : {j : ν // j≠pole} → ℝ,
      (∀ j,0<t j) ∧
      (∀ j,N '' ((↑) '' ball (z j.val) (r j.val) : Set Sphere)=(↑) '' ball (c j) (t j)) ∧
      (∀ j,N '' ((↑) '' closedBall (z j.val) (r j.val) : Set Sphere)=(↑) '' closedBall (c j) (t j)) ∧
      Pairwise (fun i j=>Disjoint (ball (c i) (t i)) (ball (c j) (t j))) := by
  have hex (j : {j : ν // j≠pole}) : ∃ c : ℂ,∃ t : ℝ,0<t ∧
      N '' ((↑) '' ball (z j.val) (r j.val) : Set Sphere)=(↑) '' ball c t ∧
      N '' ((↑) '' closedBall (z j.val) (r j.val) : Set Sphere)=(↑) '' closedBall c t := by
    apply biholomorphic_finite_disk N hN (z j.val) (hr j.val)
    rintro ⟨p,⟨q,hq,rfl⟩,hep⟩
    have hqpole : q=z pole:=OnePoint.coe_injective (N.injective (hep.trans hpole.symm))
    subst q
    have hs:=hsep pole j.val j.property.symm
    have hq':=mem_closedBall.mp hq
    linarith [hr pole]
  choose c t ht hb hc using hex
  refine ⟨c,t,ht,hb,hc,?_⟩
  intro i j hij
  have hn : i.val≠j.val:=fun h=>hij (Subtype.ext h)
  have hd:=packing_balls_disjoint z r hsep hn
  have hd':=hd.image OnePoint.coe_injective.injOn (subset_univ _) (subset_univ _)
  have hd'':=hd'.image N.injective.injOn (subset_univ _) (subset_univ _)
  rw [hb i,hb j] at hd''
  exact hd''.of_image
end CannonMobius
end
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m25 : Prop := ∀ (a b : ℂ), Continuous (OAI.CannonTriangleWinding.area a b)
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m25
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
