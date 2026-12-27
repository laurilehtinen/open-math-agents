import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
-- === MOD: Schoenflies.QuantitativeStages ===
section
open Set
namespace Schoenflies
variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}
  {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
public def TargetFaceMesh
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (bound : ℝ) : Prop :=
  ∀ {F : γ}, F ∈ P.str.faces → Metric.diam (closure (P.tgt.cell F)) < bound
namespace TargetFaceMesh
variable {T : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
  {par : γ → γ} {bound : ℝ}
theorem refine (hmesh : TargetFaceMesh P bound) (href : T.tgt.Refines P.tgt par) :
    TargetFaceMesh T bound := by
  intro F hF
  exact lt_of_le_of_lt
    (href.diam_cell_le P.tgt_isCellDecomposition
      (Plane.isBounded_closedSquare 0 1) (T.str.mem_cells_of_mem_faces hF))
    (hmesh (href.parent_mem_faces hF))
theorem forwardTransfer (hmesh : TargetFaceMesh P bound)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (h : IsTransferOf T P H Hdraw par) : TargetFaceMesh T bound :=
  hmesh.refine h.refines_tgt
theorem diam_star_lt (hmesh : TargetFaceMesh P bound)
    {σ : γ} (hσ : σ ∈ P.str.cells) :
    Metric.diam (P.tgt.star σ) < 2 * bound :=
  P.tgt_isCellDecomposition.diam_star_lt P.str_combInvariants
    (Plane.isBounded_closedSquare 0 1) hσ
    (fun _ hF _ => hmesh hF)
end TargetFaceMesh
public structure QuantitativeReverseStage
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (anchors : List Plane) (bound : ℝ) where
  cover : TargetSegmentCover P
  overlay : TargetSegmentCover.MeshOverlayTransferData cover anchors
  delta_lt_half_bound : overlay.delta < bound / 2
namespace QuantitativeReverseStage
variable {anchors : List Plane} {bound : ℝ}
  (w : QuantitativeReverseStage P anchors bound)
public abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.overlay.pair
public abbrev parent : γ → γ := w.overlay.parent
theorem transition : StageTransition w.pair P w.parent :=
  w.overlay.transfer.stageTransition
theorem diam_targetStar_lt_bound {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    Metric.diam (w.pair.tgt.star σ) < bound := by
  have hstar := w.overlay.diam_targetStar_lt hσ
  linarith [w.delta_lt_half_bound]
theorem targetFaceMesh : TargetFaceMesh w.pair w.overlay.delta := by
  intro F hF
  exact w.overlay.diam_closure_targetFace_lt hF
end QuantitativeReverseStage
theorem exists_quantitativeReverseStage [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (anchors : List Plane) {bound : ℝ} (hbound : 0 < bound) :
    Nonempty (QuantitativeReverseStage P anchors bound) := by
  obtain ⟨Q⟩ := P.exists_targetSegmentCover
  have hhalf : 0 < bound / 2 := by positivity
  obtain ⟨w, hw⟩ := Q.exists_meshOverlayTransferData_lt_inside
    hsep hcycle anchors hhalf
  exact ⟨{ cover := Q, overlay := w, delta_lt_half_bound := hw }⟩
end Schoenflies
end


-- === MOD: Schoenflies.SourceOverlay ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
namespace Graph
variable {β : Type*} {G H : Graph Plane β} {drawing drawing' : β → ℝ → Plane}
theorem isDrawing_congr_of_eqOn (h : G.IsDrawing drawing)
    (heq : ∀ {e : β}, e ∈ E(G) → drawing' e = drawing e) :
    G.IsDrawing drawing' where
  edge_param := by
    intro e he
    rw [heq he]
    exact h.edge_param he
  vertex_mem_edgeArc := by
    intro e x y v hxy hv hve
    rw [edgeArc, heq hxy.edge_mem] at hve
    exact h.vertex_mem_edgeArc hxy hv hve
  edge_inter := by
    intro e f he hf hef p hpe hpf
    rw [edgeArc, heq he] at hpe
    rw [edgeArc, heq hf] at hpf
    exact h.edge_inter he hf hef hpe hpf
theorem isDrawing_union_of_common_vertices (hG : G.IsDrawing drawing)
    (hH : H.IsDrawing drawing) (hcompat : G.Compatible H)
    (hcross : ∀ {p : Plane}, p ∈ pointSet G drawing → p ∈ pointSet H drawing →
      p ∈ V(G) ∧ p ∈ V(H)) :
    (G.union H).IsDrawing drawing := by
  have hGle : G ≤ G.union H := Graph.left_le_union _ _
  have hHle : H ≤ G.union H := hcompat.right_le_union
  have inc_of_mem (K : Graph Plane β) (hK : K.IsDrawing drawing)
      {e : β} (he : e ∈ E(K)) {p : Plane} (hpV : p ∈ V(K))
      (hpe : p ∈ edgeArc drawing e) : K.Inc e p := by
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
    rcases hK.vertex_mem_edgeArc hxy hpV hpe with rfl | rfl
    · exact hxy.inc_left
    · exact hxy.inc_right
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases he with he | he
    · obtain ⟨hc, hi, hlink⟩ := hG.edge_param he
      exact ⟨hc, hi, hGle.isLink_mono hlink⟩
    · obtain ⟨hc, hi, hlink⟩ := hH.edge_param he
      exact ⟨hc, hi, hHle.isLink_mono hlink⟩
  · intro e x y v hxy hv hve
    rcases (hcompat.union_isLink).1 hxy with hxyG | hxyH
    · have hvG : v ∈ V(G) := by
        rcases hv with hvG | hvH
        · exact hvG
        · exact (hcross (Graph.edgeArc_subset_pointSet hxyG.edge_mem hve)
            (Graph.vertexSet_subset_pointSet hvH)).1
      exact hG.vertex_mem_edgeArc hxyG hvG hve
    · have hvH : v ∈ V(H) := by
        rcases hv with hvG | hvH
        · exact (hcross (Graph.vertexSet_subset_pointSet hvG)
            (Graph.edgeArc_subset_pointSet hxyH.edge_mem hve)).2
        · exact hvH
      exact hH.vertex_mem_edgeArc hxyH hvH hve
  · intro e f he hf hef p hpe hpf
    rcases he with heG | heH <;> rcases hf with hfG | hfH
    · obtain ⟨hpV, hpeInc, hpfInc⟩ := hG.edge_inter heG hfG hef hpe hpf
      exact ⟨Or.inl hpV, hpeInc.mono hGle, hpfInc.mono hGle⟩
    · obtain ⟨hpVG, hpVH⟩ := hcross
        (Graph.edgeArc_subset_pointSet heG hpe)
        (Graph.edgeArc_subset_pointSet hfH hpf)
      exact ⟨Or.inl hpVG, (inc_of_mem G hG heG hpVG hpe).mono hGle,
        (inc_of_mem H hH hfH hpVH hpf).mono hHle⟩
    · obtain ⟨hpVG, hpVH⟩ := hcross
        (Graph.edgeArc_subset_pointSet hfG hpf)
        (Graph.edgeArc_subset_pointSet heH hpe)
      exact ⟨Or.inl hpVG, (inc_of_mem H hH heH hpVH hpe).mono hHle,
        (inc_of_mem G hG hfG hpVG hpf).mono hGle⟩
    · obtain ⟨hpV, hpeInc, hpfInc⟩ := hH.edge_inter heH hfH hef hpe hpf
      exact ⟨Or.inr hpV, hpeInc.mono hHle, hpfInc.mono hHle⟩
theorem IsDrawing.isConnected_edgesCover_of_isWalk (h : G.IsDrawing drawing)
    {u v : Plane} {W : List β} (hW : G.IsWalk u W v) (hne : W ≠ []) :
    IsConnected (Graph.edgesCover drawing W) := by
  induction hW with
  | nil => exact (hne rfl).elim
  | @cons u w v e W hlink htail ih =>
      rw [Graph.edgesCover_cons]
      by_cases hWnil : W = []
      · subst W
        rw [Graph.edgesCover_nil, Set.union_empty]
        exact (h.edge_isArcBetween hlink).isArc.isConnected
      · apply IsConnected.union
          (Hs := (h.edge_isArcBetween hlink).isArc.isConnected)
          (Ht := ih hWnil)
        refine ⟨w, h.inc_mem_edgeArc hlink.inc_right, ?_⟩
        rw [← h.pointSet_pathGraphOf htail hWnil]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact Graph.mem_walkVertices_self
theorem IsDrawing.isConnected_pointSet (h : G.IsDrawing drawing) (hG : G.Connected) :
    IsConnected (Graph.pointSet G drawing) := by
  obtain ⟨c, hc⟩ := hG.nonempty
  have bridge : ∀ {u : Plane}, u ∈ V(G) →
      ∃ A : Set Plane, A ⊆ Graph.pointSet G drawing ∧ c ∈ A ∧ u ∈ A ∧ IsConnected A := by
    intro u hu
    by_cases hcu : c = u
    · subst u
      exact ⟨{c}, fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        exact hz ▸ Graph.vertexSet_subset_pointSet hc,
        Set.mem_singleton c, Set.mem_singleton c, isConnected_singleton⟩
    · obtain ⟨W, hW⟩ := hG.reaches hc hu
      have hWne : W ≠ [] := by
        intro hnil
        subst W
        exact hcu hW.eq_of_nil
      have hsubset : Graph.edgesCover drawing W ⊆ Graph.pointSet G drawing := by
        intro z hz
        obtain ⟨e, heW, hze⟩ := Graph.mem_edgesCover_iff.1 hz
        exact Graph.edgeArc_subset_pointSet (hW.edge_mem heW) hze
      have hcW : c ∈ Graph.edgesCover drawing W := by
        rw [← h.pointSet_pathGraphOf hW hWne]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact Graph.mem_walkVertices_self
      have huW : u ∈ Graph.edgesCover drawing W := by
        rw [← h.pointSet_pathGraphOf hW hWne]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact hW.target_mem_walkVertices
      exact ⟨Graph.edgesCover drawing W, hsubset, hcW, huW,
        Schoenflies.Graph.IsDrawing.isConnected_edgesCover_of_isWalk h hW hWne⟩
  refine ⟨⟨c, Graph.vertexSet_subset_pointSet hc⟩, isPreconnected_of_forall c ?_⟩
  intro y hy
  rcases hy with hyV | hyE
  · obtain ⟨A, hA, hcA, hyA, hAconn⟩ := bridge hyV
    exact ⟨A, hA, hcA, hyA, hAconn.isPreconnected⟩
  · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨A, hA, hcA, huA, hAconn⟩ := bridge huv.left_mem
    let B := Graph.edgeArc drawing e
    have hBconn : IsConnected B := (h.edge_isArcBetween huv).isArc.isConnected
    have huB : u ∈ B := h.inc_mem_edgeArc huv.inc_left
    refine ⟨A ∪ B, Set.union_subset hA (Graph.edgeArc_subset_pointSet he),
      Or.inl hcA, Or.inr hye, ?_⟩
    exact (IsConnected.union ⟨u, huA, huB⟩ hAconn hBconn).isPreconnected
end Graph
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
public structure SourceNonboundarySegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) where
  pieces : List Piece
  nondeg : ∀ Q ∈ pieces, Q.Nondeg
  cover_eq : cover pieces =
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing
  source : ∀ Q ∈ pieces, ∃ e ∈ E(P.str.skel),
    e ∉ E(P.str.outerGraph) ∧ Q.seg ⊆ edgeArc P.src.drawing e
namespace GeneratedPair
theorem exists_sourceNonboundarySegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    Nonempty (SourceNonboundarySegmentCover P) := by
  let G := P.sourceNonboundaryGraph
  have hdraw : G.IsDrawing P.src.drawing :=
    P.src.isDrawing.mono P.sourceNonboundaryGraph_le
  have hincident : ∀ z ∈ V(G), ∃ e, G.Inc e z := by
    intro z hz
    change z ∈ P.sourceNonboundaryVertices at hz
    obtain ⟨e, he, heOuter, hinc⟩ := hz
    obtain ⟨w, hlink⟩ := hinc
    have hz' : z ∈ P.sourceNonboundaryVertices :=
      ⟨e, he, heOuter, ⟨w, hlink⟩⟩
    have hw : w ∈ P.sourceNonboundaryVertices :=
      ⟨e, he, heOuter, hlink.inc_right⟩
    have hdeleted :
        (P.src.graph.deleteEdges E(P.str.outerGraph)).IsLink e z w := by
      rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, Graph.restrict_isLink]
      exact ⟨⟨he, heOuter⟩, hlink⟩
    exact ⟨e, w, hdeleted, hz', hw⟩
  have hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc P.src.drawing e) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
      hxy.1.edge_mem
    obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
    have heAbstract : e ∈ E(P.str.skel) := by
      rwa [P.src.edgeSet_graph] at heSrc
    exact P.src_isWeaklyAdmissible.isPolygonal heAbstract heOuter
  obtain ⟨pieces, hnd, hcover, hsource⟩ :=
    hdraw.exists_segmentCover hpoly hincident
  refine ⟨⟨pieces, hnd, hcover, ?_⟩⟩
  intro Q hQ
  obtain ⟨e, heG, hsub⟩ := hsource Q hQ
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
  have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
    hxy.1.edge_mem
  obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
  exact ⟨e, by rwa [P.src.edgeSet_graph] at heSrc, heOuter, hsub⟩
end GeneratedPair
namespace SourceNonboundarySegmentCover
variable (Q : SourceNonboundarySegmentCover P)
public noncomputable def localPieces (p : Plane) (s epsilon : ℝ) : List Piece :=
  Q.pieces ++ localGridEdges p s (localGridCount s epsilon)
public noncomputable def localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : Graph Plane Piece :=
  attachGraph (Q.localPieces p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)
public instance localOverlay_finite (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    (Q.localOverlay p s epsilon extra).Finite := attachGraph_finite _ _
theorem localPieces_nondeg {p : Plane} {s epsilon : ℝ} (hs : 0 < s) :
    ∀ R ∈ Q.localPieces p s epsilon, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact Q.nondeg R hR
  · exact localGridEdges_nondeg hs (one_le_localGridCount s epsilon) R hR
theorem localOverlay_isDrawing {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    Graph.IsDrawing (Q.localOverlay p s epsilon extra) segmentDrawing :=
  attachGraph_isDrawing (Q.localPieces_nondeg hs) _
theorem localOverlay_pointSet (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing =
      Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪
        cover (localGridEdges p s (localGridCount s epsilon)) := by
  rw [localOverlay, attachGraph_pointSet, localPieces, cover_append, Q.cover_eq]
theorem sourceCore_subset_localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ⊆
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  rw [Q.localOverlay_pointSet]
  exact subset_union_left
theorem localGrid_subset_localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    cover (localGridEdges p s (localGridCount s epsilon)) ⊆
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  rw [Q.localOverlay_pointSet]
  exact subset_union_right
theorem localGridVertices_subset_localOverlay {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    V(localGrid p s (localGridCount s epsilon)) ⊆
      V(Q.localOverlay p s epsilon extra) := by
  intro x hx
  rw [localGrid_eq, pieceListGraph_vertexSet] at hx
  simp only [endSet, Set.mem_setOf_eq] at hx
  obtain ⟨R, hR, hxR⟩ := hx
  change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right Q.pieces hR) x hxR
  · exact mem_cover_iff.2 ⟨R, List.mem_append_right Q.pieces hR, by
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩
theorem localOverlay_grid_edge_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {R : Piece},
      R ∈ E(Q.localOverlay p s epsilon extra) →
      (edgeArc segmentDrawing R ∩
        (edgeArc segmentDrawing A \ V(Q.localOverlay p s epsilon extra))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  obtain ⟨z, hzR, hzA, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.localPieces p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_right Q.pieces hAList)
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.localOverlay_isDrawing hs extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A
theorem localGrid_isPlaneSubdivisionExtension {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      (Q.localOverlay p s epsilon extra) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := Q.localOverlay_isDrawing hs extra
  vertexSet_subset := Q.localGridVertices_subset_localOverlay hs extra
  pointSet_subset := by
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact Q.localGrid_subset_localOverlay p s epsilon extra
  edge_subset := by
    intro A hA R hR hmeet
    exact Q.localOverlay_grid_edge_subset hs extra hA hR hmeet
theorem localOverlay_edge_source {p : Plane} {s epsilon : ℝ} {extra : List Plane}
    {R : Piece} (hR : R ∈ E(Q.localOverlay p s epsilon extra)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ localGridEdges p s (localGridCount s epsilon), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · exact Or.inr ⟨A, hA, hsub⟩
theorem sourceCoreVertices_subset_localOverlay {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    V(P.sourceNonboundaryGraph) ⊆ V(Q.localOverlay p s epsilon extra) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right extra (by
      rw [Finset.mem_toList, mem_vertexFinset]
      exact hx)
  · rw [localPieces, cover_append, Q.cover_eq]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)
theorem sourceNonboundaryGraph_edge_mem {e : γ} (he : e ∈ E(P.str.skel))
    (heOuter : e ∉ E(P.str.outerGraph)) :
    e ∈ E(P.sourceNonboundaryGraph) := by
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have habSrc := hab.map P.src.pos
  have heSrc : e ∈ E(P.src.graph) := by rwa [P.src.edgeSet_graph]
  have hdeleted : (P.src.graph.deleteEdges E(P.str.outerGraph)).IsLink
      e (P.src.pos a) (P.src.pos b) := by
    rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, Graph.restrict_isLink]
    exact ⟨⟨heSrc, heOuter⟩, habSrc⟩
  have ha : P.src.pos a ∈ P.sourceNonboundaryVertices :=
    ⟨e, heSrc, heOuter, habSrc.inc_left⟩
  have hb : P.src.pos b ∈ P.sourceNonboundaryVertices :=
    ⟨e, heSrc, heOuter, habSrc.inc_right⟩
  exact ⟨P.src.pos a, P.src.pos b, hdeleted, ha, hb⟩
theorem localOverlay_edge_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → e ∉ E(P.str.outerGraph) → ∀ {R : Piece},
      R ∈ E(Q.localOverlay p s epsilon extra) →
      (edgeArc segmentDrawing R ∩
        (P.src.cell e \ V(Q.localOverlay p s epsilon extra))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc P.src.drawing e := by
  intro e he heOuter R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  have hzCore : z ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing :=
    Graph.edgeArc_subset_pointSet
      (sourceNonboundaryGraph_edge_mem (P := P) he heOuter) hzOldArc
  have hzCover : z ∈ cover Q.pieces := by rwa [Q.cover_eq]
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, hgOuter, hAg⟩ := Q.source A hA
  have hzg : z ∈ edgeArc P.src.drawing g := hAg hzA
  have hznotOldVertex : z ∉ V(P.src.graph) := by
    intro hzV
    rcases P.src.isDrawing.vertex_mem_edgeArc (hab.map P.src.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have heg : e = g := P.src.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ edgeArc P.src.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.localPieces p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_left _ hA) hzA
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.localOverlay_isDrawing hs extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold
theorem localGridPoint_mem_closedSquare {p : Plane} {s : ℝ} {k i j : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    gridPt (localGridX p s k) (localGridY p s k) i j ∈ Plane.closedSquare p s := by
  have hxmono := (localGridX_strictMono (p := p) hs hk).monotone
  have hymono := (localGridY_strictMono (p := p) hs hk).monotone
  rw [Plane.closedSquare_eq_inter]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, gridPt]
  constructor
  · constructor
    · calc
        p 0 - s = localGridX p s k 0 := (localGridX_zero p s k).symm
        _ ≤ localGridX p s k i := hxmono (Nat.zero_le i)
    · calc
        localGridX p s k i ≤ localGridX p s k k := hxmono hi
        _ = p 0 + s := localGridX_last hk
  · constructor
    · calc
        p 1 - s = localGridY p s k 0 := (localGridY_zero p s k).symm
        _ ≤ localGridY p s k j := hymono (Nat.zero_le j)
    · calc
        localGridY p s k j ≤ localGridY p s k k := hymono hj
        _ = p 1 + s := localGridY_last hk
theorem cover_localGridEdges_subset_closedSquare {p : Plane} {s : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) :
    cover (localGridEdges p s k) ⊆ Plane.closedSquare p s := by
  intro z hz
  obtain ⟨R, hR, hzR⟩ := mem_cover_iff.1 hz
  rcases (mem_gridEdges_iff hk hk).1 hR with
      ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact (Plane.convex_closedSquare p s).segment_subset
      (localGridPoint_mem_closedSquare hs hk (by omega) hj)
      (localGridPoint_mem_closedSquare hs hk (by omega) hj) hzR
  · exact (Plane.convex_closedSquare p s).segment_subset
      (localGridPoint_mem_closedSquare hs hk hi (by omega))
      (localGridPoint_mem_closedSquare hs hk hi (by omega)) hzR
theorem localOverlay_pointSet_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom) (extra : List Plane) :
    Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing ⊆ srcDom := by
  rw [Q.localOverlay_pointSet]
  apply Set.union_subset
  · exact (Graph.pointSet_mono P.sourceNonboundaryGraph_le).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · exact (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)).trans hwindow
theorem localOverlay_edge_dichotomy {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.localOverlay p s epsilon extra) →
      IsPolygonal (edgeArc segmentDrawing R) ∧
        edgeArc segmentDrawing R \ V(Q.localOverlay p s epsilon extra) ⊆
          srcDom \ srcOuter := by
  intro R hR
  refine ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
  intro x hx
  have hxSeg : x ∈ R.seg := by
    rw [← edgeArc_segmentDrawing]
    exact hx.1
  rcases Q.localOverlay_edge_source hR with hOld | hGrid
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, heNotOuter, hAe⟩ := Q.source A hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hxe : x ∈ edgeArc P.src.drawing e := hAe (hRA hxSeg)
    have hxCell : x ∈ P.src.cell e := by
      rw [P.src.cell_edge hab]
      refine ⟨hxe, ?_⟩
      intro hxEnds
      have habSrc := hab.map P.src.pos
      rcases hxEnds with hxa | hxb
      · apply hx.2
        rw [hxa]
        apply Q.sourceCoreVertices_subset_localOverlay hs extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_left⟩
      · apply hx.2
        rw [hxb]
        apply Q.sourceCoreVertices_subset_localOverlay hs extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_right⟩
    exact P.src_isWeaklyAdmissible.cell_subset he heNotOuter hxCell
  · obtain ⟨A, hA, hRA⟩ := hGrid
    exact hwindow (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩))
theorem sourceCore_inter_outer_vertices {x : Plane}
    (hxCore : x ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing)
    (hxOuter : x ∈ srcOuter) :
    x ∈ V(P.sourceNonboundaryGraph) ∧
      x ∈ V(P.str.outerGraph.map P.src.pos) := by
  have hxOuterSet : x ∈ P.src.outerSet := by
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hxOuter
  change x ∈ Graph.pointSet (P.str.outerGraph.map P.src.pos) P.src.drawing at hxOuterSet
  have hxCoreV : x ∈ V(P.sourceNonboundaryGraph) := by
    rcases hxCore with hxV | hxE
    · exact hxV
    · obtain ⟨e, heCore, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, habCore⟩ :=
        P.sourceNonboundaryGraph.exists_isLink_of_mem_edgeSet heCore
      have habSrc := P.sourceNonboundaryGraph_le.isLink_mono habCore
      have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
        habCore.1.edge_mem
      obtain ⟨heSrc, heNotOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
      have hxSrcV : x ∈ V(P.src.graph) := by
        rcases hxOuterSet with hxOuterV | hxOuterE
        · exact (P.str.outerGraph_le.map P.src.pos).vertexSet_mono hxOuterV
        · obtain ⟨f, hfOuterGraph, hxf⟩ := Set.mem_iUnion₂.1 hxOuterE
          have hfOuter : f ∈ E(P.str.outerGraph) := by
            rwa [Graph.edgeSet_map] at hfOuterGraph
          have hfSrc : f ∈ E(P.src.graph) := by
            rw [P.src.edgeSet_graph]
            exact P.str.outerGraph_le.edgeSet_mono hfOuter
          have hef : e ≠ f := fun hef => heNotOuter (hef ▸ hfOuter)
          exact (P.src.isDrawing.edge_inter heSrc hfSrc hef hxe hxf).1
      rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxSrcV hxe with hxa | hxb
      · exact hxa.symm ▸ habCore.left_mem
      · exact hxb.symm ▸ habCore.right_mem
  refine ⟨hxCoreV, ?_⟩
  rcases hxOuterSet with hxOuterV | hxOuterE
  · exact hxOuterV
  · obtain ⟨f, hfOuter, hxf⟩ := Set.mem_iUnion₂.1 hxOuterE
    obtain ⟨a, b, habOuter⟩ :=
      (P.str.outerGraph.map P.src.pos).exists_isLink_of_mem_edgeSet hfOuter
    have habSrc := (P.str.outerGraph_le.map P.src.pos).isLink_mono habOuter
    have hxSrcV := P.sourceNonboundaryGraph_le.vertexSet_mono hxCoreV
    rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxSrcV hxf with hxa | hxb
    · exact hxa.symm ▸ habOuter.left_mem
    · exact hxb.symm ▸ habOuter.right_mem
public structure LocalOverlayRelabeling (p : Plane) (s epsilon : ℝ) (extra : List Plane) where
  name : Piece → γ
  name_inj : InjOn name E(Q.localOverlay p s epsilon extra)
  name_fresh : ∀ R ∈ E(Q.localOverlay p s epsilon extra), name R ∉ P.str.cells
theorem exists_localOverlayRelabeling [Infinite γ]
    (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Nonempty (Q.LocalOverlayRelabeling p s epsilon extra) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.localOverlay p s epsilon extra) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩
namespace LocalOverlayRelabeling
variable {Q : SourceNonboundarySegmentCover P} {p : Plane} {s epsilon : ℝ}
  {extra : List Plane} (w : Q.LocalOverlayRelabeling p s epsilon extra)
public abbrev outerGraph (_w : Q.LocalOverlayRelabeling p s epsilon extra) : Graph Plane γ :=
  P.str.outerGraph.map P.src.pos
public noncomputable abbrev innerGraph : Graph Plane γ :=
  (Q.localOverlay p s epsilon extra).relabelEdges w.name w.name_inj
public noncomputable def graph : Graph Plane γ := w.outerGraph.union w.innerGraph
public noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing e
theorem compatible : w.outerGraph.Compatible w.innerGraph := by
  apply Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, Graph.edgeSet_map, Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    w.drawing e = P.src.drawing e := by simp [drawing, he]
theorem drawing_of_inner {e : γ} (he : e ∈ E(w.innerGraph)) :
    w.drawing e =
      (Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing e := by
  rw [drawing, if_neg]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem outer_isDrawing : w.outerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply w.drawing_of_outer
  rwa [Graph.edgeSet_map] at he
theorem inner_isDrawing (hs : 0 < s) : w.innerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.localOverlay_isDrawing hs extra).relabelEdges w.name_inj)
  intro e he
  exact w.drawing_of_inner he
theorem outer_pointSet : Graph.pointSet w.outerGraph w.drawing = srcOuter := by
  calc
    Graph.pointSet w.outerGraph w.drawing =
        Graph.pointSet w.outerGraph P.src.drawing := by
      apply Graph.pointSet_congr
      intro e he
      simpa only [Graph.edgeArc] using congrArg (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_outer (by rwa [Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq
theorem inner_pointSet :
    Graph.pointSet w.innerGraph w.drawing =
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  calc
    Graph.pointSet w.innerGraph w.drawing =
        Graph.pointSet w.innerGraph
          ((Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing) := by
      apply Graph.pointSet_congr
      intro e he
      simpa only [Graph.edgeArc] using congrArg (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_inner he)
    _ = Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing :=
      Graph.pointSet_relabelEdges w.name_inj
theorem graph_isDrawing (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    w.graph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    w.outer_isDrawing (w.inner_isDrawing hs) w.compatible
  intro x hxOuter hxInner
  rw [w.outer_pointSet] at hxOuter
  rw [w.inner_pointSet, Q.localOverlay_pointSet] at hxInner
  rcases hxInner with hxCore | hxGrid
  · obtain ⟨hxCoreV, hxOuterV⟩ :=
      sourceCore_inter_outer_vertices (P := P) hxCore hxOuter
    refine ⟨hxOuterV, ?_⟩
    rw [Graph.vertexSet_relabelEdges]
    exact Q.sourceCoreVertices_subset_localOverlay hs extra hxCoreV
  · have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxGrid
    exact ((hwindow hxWindow).2 hxOuter).elim
theorem graph_finite : w.graph.Finite where
  finite_vertexSet := by
    rw [graph, Graph.vertexSet_union, outerGraph, Graph.vertexSet_map,
      Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union (Graph.finite_vertexSet (Q.localOverlay p s epsilon extra))
  finite_edgeSet := by
    rw [graph, Graph.edgeSet_union, outerGraph, Graph.edgeSet_map,
      Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((Graph.finite_edgeSet (Q.localOverlay p s epsilon extra)).image w.name)
theorem graph_pointSet :
    Graph.pointSet w.graph w.drawing =
      srcOuter ∪ (Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪
        cover (localGridEdges p s (localGridCount s epsilon))) := by
  rw [graph, Graph.pointSet_union, w.outer_pointSet, w.inner_pointSet,
    Q.localOverlay_pointSet]
theorem sourceSkeleton_subset_graph :
    P.src.skeletonSet ⊆ Graph.pointSet w.graph w.drawing := by
  rw [P.skeletonSet_eq_sourceNonboundaryGraph_union, w.graph_pointSet]
  intro x hx
  rcases hx with hxCore | hxOuter
  · exact Or.inr (Or.inl hxCore)
  · exact Or.inl hxOuter
theorem sourceVertices_subset_graph (hs : 0 < s) :
    V(P.src.graph) ⊆ V(w.graph) := by
  intro x hx
  obtain ⟨z, hz, hzx, -⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
  obtain ⟨D, hD⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hx hz
  obtain ⟨e, heD, hinc⟩ :=
    hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
  have heSrc : e ∈ E(P.src.graph) := hD.edge_mem heD
  by_cases heOuter : e ∈ E(P.str.outerGraph)
  · rw [graph, Graph.vertexSet_union]
    exact Or.inl
      (((P.str.outerGraph_le.map P.src.pos).inc_congr
        (by rwa [Graph.edgeSet_map])).2 hinc).vertex_mem
  · have hxCore : x ∈ V(P.sourceNonboundaryGraph) := by
      change x ∈ P.sourceNonboundaryVertices
      exact ⟨e, heSrc, heOuter, hinc⟩
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by
      rw [Graph.vertexSet_relabelEdges]
      exact Q.sourceCoreVertices_subset_localOverlay hs extra hxCore)
theorem graph_pointSet_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    Graph.pointSet w.graph w.drawing ⊆ srcDom := by
  rw [graph, Graph.pointSet_union]
  apply Set.union_subset
  · rw [w.outer_pointSet, ← P.src_isWeaklyAdmissible.outerSet_eq]
    exact (Graph.pointSet_mono (P.str.outerGraph_le.map P.src.pos)).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · rw [w.inner_pointSet]
    exact Q.localOverlay_pointSet_subset hs (hwindow.trans sdiff_subset) extra
theorem graph_edge_dichotomy (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → edgeArc w.drawing e ⊆ srcOuter ∨
      (IsPolygonal (edgeArc w.drawing e) ∧
        edgeArc w.drawing e \ V(w.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← w.outer_pointSet]
      exact Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun f : ℝ → Plane => f '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    obtain ⟨hpoly, hinterior⟩ := Q.localOverlay_edge_dichotomy hs hwindow extra hR
    refine Or.inr ⟨hpoly, ?_⟩
    intro x hx
    apply hinterior
    refine ⟨hx.1, ?_⟩
    intro hxVertex
    apply hx.2
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])
theorem graph_edge_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(w.graph) →
      (edgeArc w.drawing f ∩ (P.src.cell e \ V(w.graph))).Nonempty →
      edgeArc w.drawing f ⊆ edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznotGraph⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hze : z ∈ edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  rcases hf with hfOuter | hfInner
  · have hfAbstract : f ∈ E(P.str.outerGraph) := by
      rwa [Graph.edgeSet_map] at hfOuter
    have hzfSrc : z ∈ edgeArc P.src.drawing f := by
      have hdraw := w.drawing_of_outer hfAbstract
      simpa only [Graph.edgeArc] using
        (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hzf)
    have hznotOld : z ∉ V(P.src.graph) := fun hzOld =>
      hznotGraph (w.sourceVertices_subset_graph hs hzOld)
    have hef : e = f := P.src.isDrawing.unique_edge_at
      (by rw [Graph.edgeSet_map]; exact he)
      (by rw [Graph.edgeSet_map]; exact P.str.outerGraph_le.edgeSet_mono hfAbstract)
      hznotOld hze hzfSrc
    subst f
    have hdraw := w.drawing_of_outer hfAbstract
    rw [Graph.edgeArc, hdraw]
    intro y hy
    exact hy
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    by_cases heOuter : e ∈ E(P.str.outerGraph)
    · exfalso
      have heMixed : e ∈ E(w.graph) := Or.inl (by
        rw [Graph.edgeSet_map]
        exact heOuter)
      have hne : e ≠ w.name R := fun heq =>
        w.name_fresh R hR (heq ▸ P.str.mem_cells_of_mem_edgeSet he)
      have hzeMixed : z ∈ edgeArc w.drawing e := by
        have hdraw := w.drawing_of_outer heOuter
        simpa only [Graph.edgeArc] using
          (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hze)
      have hzVertex :=
        (w.graph_isDrawing hs hwindow).edge_inter heMixed (Or.inr hname) hne
          hzeMixed hzf |>.1
      exact hznotGraph hzVertex
    · rw [harc]
      apply Q.localOverlay_edge_subset hs extra he heOuter hR
      refine ⟨z, harc ▸ hzf, hzCell, ?_⟩
      intro hzLocal
      apply hznotGraph
      rw [graph, Graph.vertexSet_union]
      exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])
theorem source_isPlaneSubdivisionExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := P.src.isDrawing
  isDrawing := w.graph_isDrawing hs hwindow
  vertexSet_subset := w.sourceVertices_subset_graph hs
  pointSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    have heAbstract : e ∈ E(P.str.skel) := by
      simpa only [P.src.edgeSet_graph] using he
    obtain ⟨z, hzf, hze, hznot⟩ := hmeet
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heAbstract
    apply w.graph_edge_subset hs hwindow heAbstract hf
    refine ⟨z, hzf, ?_, hznot⟩
    rw [P.src.cell_edge hab]
    refine ⟨hze, ?_⟩
    rintro (rfl | rfl)
    · exact hznot (w.sourceVertices_subset_graph hs (hab.map P.src.pos).left_mem)
    · exact hznot (w.sourceVertices_subset_graph hs (hab.map P.src.pos).right_mem)
theorem sourceTrace_isTwoConnected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (Graph.traceGraph w.graph w.drawing P.src.skeletonSet).IsTwoConnected :=
  (w.source_isPlaneSubdivisionExtension hs hwindow).trace_isTwoConnected
    P.src_isWeaklyAdmissible.isTwoConnected
theorem localGridVertices_subset_graph (hs : 0 < s) :
    V(localGrid p s (localGridCount s epsilon)) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, Graph.vertexSet_union]
  exact Or.inr (by
    rw [Graph.vertexSet_relabelEdges]
    exact Q.localGridVertices_subset_localOverlay hs extra hx)
theorem localGrid_subset_graph :
    Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      Graph.pointSet w.graph w.drawing := by
  rw [localGrid_eq, pieceListGraph_pointSet, w.graph_pointSet]
  intro x hx
  exact Or.inr (Or.inr hx)
theorem graph_grid_edge_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {f : γ},
      f ∈ E(w.graph) →
      (edgeArc w.drawing f ∩
        (edgeArc segmentDrawing A \ V(w.graph))).Nonempty →
      edgeArc w.drawing f ⊆ edgeArc segmentDrawing A := by
  intro A hA f hf hmeet
  obtain ⟨z, hzf, hzA, hznotGraph⟩ := hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hzWindow : z ∈ Plane.closedSquare p s :=
    cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, by rwa [edgeArc_segmentDrawing] at hzA⟩)
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hwindow hzWindow).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.localOverlay_grid_edge_subset hs extra hA hR
    refine ⟨z, harc ▸ hzf, hzA, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])
theorem localGrid_isPlaneSubdivisionExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := w.graph_isDrawing hs hwindow
  vertexSet_subset := w.localGridVertices_subset_graph hs
  pointSet_subset := w.localGrid_subset_graph
  edge_subset := by
    intro A hA f hf hmeet
    exact w.graph_grid_edge_subset hs hwindow hA hf hmeet
theorem localGridTrace_isTwoConnected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (Graph.traceGraph w.graph w.drawing
      (Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing)).IsTwoConnected :=
  (w.localGrid_isPlaneSubdivisionExtension hs hwindow).trace_isTwoConnected
    (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon))
theorem graph_isTwoConnected_of_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing) :
    w.graph.IsTwoConnected := by
  let T := Graph.traceGraph w.graph w.drawing P.src.skeletonSet
  let K := Graph.traceGraph w.graph w.drawing
    (Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
  have hT2 : T.IsTwoConnected := w.sourceTrace_isTwoConnected hs hwindow
  have hK2 : K.IsTwoConnected := w.localGridTrace_isTwoConnected hs hwindow
  have haT : a ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haV, haSource⟩
  have hbT : b ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbV, hbSource⟩
  have haK : a ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haV, haGrid⟩
  have hbK : b ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbV, hbGrid⟩
  have hcompat : T.Compatible K :=
    Graph.Compatible.of_le_le (Graph.traceGraph_le _) (Graph.traceGraph_le _)
  have hU2 : (T.union K).IsTwoConnected :=
    hT2.union hcompat hK2 hab haT haK hbT hbK
  apply hU2.of_le_of_vertexSet_subset
    (Graph.union_le (Graph.traceGraph_le _) (Graph.traceGraph_le _))
  intro x hx
  rw [Graph.vertexSet_union]
  have hxPoint : x ∈ Graph.pointSet w.graph w.drawing :=
    Graph.vertexSet_subset_pointSet hx
  rw [w.graph_pointSet] at hxPoint
  rcases hxPoint with hxOuter | hxCore | hxGrid
  · exact Or.inl (by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inr hxOuter⟩)
  · exact Or.inl (by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inl hxCore⟩)
  · exact Or.inr (by
      rw [Graph.traceGraph_vertexSet, localGrid_eq, pieceListGraph_pointSet]
      exact ⟨hx, hxGrid⟩)
theorem graph_isConnected_diff_of_source_connected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hmeet : ((P.src.skeletonSet \ srcOuter) ∩
      Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing).Nonempty) :
    IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Kset := Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : Graph.pointSet w.graph w.drawing \ srcOuter =
      (P.src.skeletonSet \ srcOuter) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxCore | hxGrid
      · exact (hxNotOuter hxOuter).elim
      · exact Or.inl ⟨by
          rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
          exact Or.inl hxCore, hxNotOuter⟩
      · exact Or.inr (by
          simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨hxSource, hxNotOuter⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl hxCore)
        · exact Or.inl hxOuter
      · refine ⟨?_, hKmiss hxK⟩
        rw [w.graph_pointSet]
        exact Or.inr (Or.inr (by
          simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK))
  rw [hcarrier]
  exact IsConnected.union hmeet hsource hKconn
theorem isSourceExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected)
    (hconnected : IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing where
  finite := w.graph_finite
  isDrawing := w.graph_isDrawing hs hwindow
  isTwoConnected := htwo
  vertexSet_subset := w.sourceVertices_subset_graph hs
  skeletonSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    exact w.graph_edge_subset hs hwindow he hf hmeet
  pointSet_subset := w.graph_pointSet_subset hs hwindow
  edge_dichotomy := by
    intro f hf
    exact w.graph_edge_dichotomy hs hwindow hf
  isConnected := hconnected
theorem isSourceExtension_of_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hconnected : IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing :=
  w.isSourceExtension hs hwindow
    (w.graph_isTwoConnected_of_two_common hs hwindow hab haV hbV
      haSource hbSource haGrid hbGrid)
    hconnected
theorem isSourceExtension_of_source_connected_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing := by
  have hsource' : IsConnected (P.src.skeletonSet \ srcOuter) := by
    rwa [P.src_nonboundary_eq] at hsource
  have haNotOuter : a ∉ srcOuter := by
    intro haOuter
    have haCover : a ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [localGrid_eq, pieceListGraph_pointSet] using haGrid
    have haWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) haCover
    exact (hwindow haWindow).2 haOuter
  apply w.isSourceExtension_of_two_common hs hwindow hab haV hbV
    haSource hbSource haGrid hbGrid
  apply w.graph_isConnected_diff_of_source_connected hs hwindow hsource'
  exact ⟨a, ⟨haSource, haNotOuter⟩, haGrid⟩
end LocalOverlayRelabeling
end SourceNonboundarySegmentCover
end Schoenflies
end


-- === MOD: Schoenflies.SourceAttachment ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
theorem GeneratedPair.src_face_subset_interior {F : γ} (hF : F ∈ P.str.faces) :
    P.src.cell F ⊆ srcDom \ srcOuter := by
  intro x hx
  refine ⟨P.src_isCellDecomposition.cell_subset_domain
    (P.str.mem_cells_of_mem_faces hF) hx, ?_⟩
  intro hxOuter
  have hxSkel : x ∈ P.src.skeletonSet := by
    rw [← P.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
    exact P.src.outerSet_subset_skeletonSet hxOuter
  exact Set.disjoint_left.1
    (P.src.disjoint_cell_skeletonSet P.src_isCellDecomposition hF) hx hxSkel
public structure SourceFaceCrosscutData (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (F : γ) (A : Piece) where
  face_mem : F ∈ P.str.faces
  crosscut : Piece
  nondeg : crosscut.Nondeg
  left_mem_frontier : crosscut.1 ∈ frontier (P.src.cell F)
  right_mem_frontier : crosscut.2 ∈ frontier (P.src.cell F)
  left_mem_skeleton : crosscut.1 ∈ P.src.skeletonSet
  right_mem_skeleton : crosscut.2 ∈ P.src.skeletonSet
  interior_subset_face : crosscut.interior ⊆ P.src.cell F
  grid_subset : A.seg ⊆ crosscut.seg
namespace SourceFaceCrosscutData
variable {F : γ} {A : Piece}
theorem seg_subset_interior (d : SourceFaceCrosscutData P F A)
    (hfrontier : frontier (P.src.cell F) ⊆ srcDom \ srcOuter) :
    d.crosscut.seg ⊆ srcDom \ srcOuter := by
  intro x hx
  by_cases hxLeft : x = d.crosscut.1
  · exact hfrontier (hxLeft ▸ d.left_mem_frontier)
  by_cases hxRight : x = d.crosscut.2
  · exact hfrontier (hxRight ▸ d.right_mem_frontier)
  exact P.src_face_subset_interior d.face_mem (d.interior_subset_face
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hx))
end SourceFaceCrosscutData
theorem GeneratedPair.exists_sourceFaceCrosscutData {F : γ} {A : Piece}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior) :
    Nonempty (SourceFaceCrosscutData P F A) := by
  obtain ⟨q₀, q₁, hne, hq₀, hq₁, hinterior, -, hswallow⟩ :=
    exists_crosscut hab (P.src_isFaceJordan.isOpen hF) hFbdd (hAline hy)
  have hfrontier :=
    P.src_isCellDecomposition.frontier_cell_subset_skeletonSet P.src_isFaceJordan hF
  exact ⟨{
    face_mem := hF
    crosscut := (q₀, q₁)
    nondeg := hne
    left_mem_frontier := hq₀
    right_mem_frontier := hq₁
    left_mem_skeleton := hfrontier hq₀
    right_mem_skeleton := hfrontier hq₁
    interior_subset_face := hinterior
    grid_subset := seg_subset_crosscut hswallow hAline hy
  }⟩
public structure SourceCrosscutGeometry
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (J : Piece) : Prop where
  seg_subset_domain : J.seg ⊆ srcDom
  interior_subset : J.interior ⊆ srcDom \ srcOuter
  left_vertex_of_mem_outer : J.1 ∈ srcOuter → J.1 ∈ V(P.src.graph)
  right_vertex_of_mem_outer : J.2 ∈ srcOuter → J.2 ∈ V(P.src.graph)
namespace SourceCrosscutGeometry
theorem of_seg_subset_interior {J : Piece} (hJopen : J.seg ⊆ srcDom \ srcOuter) :
    SourceCrosscutGeometry P J where
  seg_subset_domain := hJopen.trans sdiff_subset
  interior_subset := (openSegment_subset_segment ℝ _ _).trans hJopen
  left_vertex_of_mem_outer h :=
    ((hJopen (left_mem_segment ℝ _ _)).2 h).elim
  right_vertex_of_mem_outer h :=
    ((hJopen (right_mem_segment ℝ _ _)).2 h).elim
end SourceCrosscutGeometry
theorem GeneratedPair.sourceVertex_mem_outerGraph {x : Plane}
    (hxV : x ∈ V(P.src.graph)) (hxOuter : x ∈ srcOuter) :
    x ∈ V(P.str.outerGraph.map P.src.pos) := by
  rw [← P.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
  rcases hxOuter with hxOuterV | hxOuterE
  · exact hxOuterV
  · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxOuterE
    obtain ⟨a, b, hab⟩ :=
      (P.str.outerGraph.map P.src.pos).exists_isLink_of_mem_edgeSet he
    have habSrc := (P.str.outerGraph_le.map P.src.pos).isLink_mono hab
    rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxV hxe with rfl | rfl
    · exact hab.left_mem
    · exact hab.right_mem
public structure RefinedSourceFaceCrosscutData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (A : Piece) where
  crosscutData : SourceFaceCrosscutData P F A
  subdivision : GeneratedPair.SubdivideSetData P
    ({crosscutData.crosscut.1, crosscutData.crosscut.2} : Set Plane)
  geometry : SourceCrosscutGeometry subdivision.pair crosscutData.crosscut
theorem SourceFaceCrosscutData.exists_refinement [Infinite γ]
    {F : γ} {A : Piece} (d : SourceFaceCrosscutData P F A) :
    Nonempty (RefinedSourceFaceCrosscutData P F A) := by
  have hendsFinite : ({d.crosscut.1, d.crosscut.2} : Set Plane).Finite :=
    Set.toFinite _
  have hendsSource : ({d.crosscut.1, d.crosscut.2} : Set Plane) ⊆
      P.src.skeletonSet := by
    intro x hx
    rcases hx with rfl | hx
    · exact d.left_mem_skeleton
    · simpa only [Set.mem_singleton_iff] using hx ▸ d.right_mem_skeleton
  obtain ⟨r⟩ := P.exists_subdivideSetData hendsFinite hendsSource
  have hgeom : SourceCrosscutGeometry r.pair d.crosscut := by
    refine {
      seg_subset_domain := ?_
      interior_subset := ?_
      left_vertex_of_mem_outer := fun _ => r.vertexSet_subset
        (Set.mem_insert d.crosscut.1 {d.crosscut.2})
      right_vertex_of_mem_outer := fun _ => r.vertexSet_subset
        (Set.mem_insert_of_mem d.crosscut.1 (Set.mem_singleton d.crosscut.2))
    }
    · intro x hx
      by_cases hxLeft : x = d.crosscut.1
      · exact P.src_isWeaklyAdmissible.skeletonSet_subset
          (hxLeft ▸ d.left_mem_skeleton)
      by_cases hxRight : x = d.crosscut.2
      · exact P.src_isWeaklyAdmissible.skeletonSet_subset
          (hxRight ▸ d.right_mem_skeleton)
      exact (P.src_face_subset_interior d.face_mem
        (d.interior_subset_face
          (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hx))).1
    · exact d.interior_subset_face |>.trans (P.src_face_subset_interior d.face_mem)
  exact ⟨{
    crosscutData := d
    subdivision := r
    geometry := hgeom
  }⟩
namespace SourceNonboundarySegmentCover
variable (Q : SourceNonboundarySegmentCover P)
public noncomputable def crosscutPieces (J : Piece) (p : Plane) (s epsilon : ℝ) : List Piece :=
  (Q.pieces ++ [J]) ++ localGridEdges p s (localGridCount s epsilon)
public noncomputable def crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : Graph Plane Piece :=
  attachGraph (Q.crosscutPieces J p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)
public instance crosscutOverlay_finite (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : (Q.crosscutOverlay J p s epsilon extra).Finite :=
  attachGraph_finite _ _
theorem crosscutPieces_nondeg {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) :
    ∀ R ∈ Q.crosscutPieces J p s epsilon, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · rcases List.mem_append.1 hR with hR | hR
    · exact Q.nondeg R hR
    · rw [List.mem_singleton] at hR
      subst R
      exact hJ
  · exact localGridEdges_nondeg hs (one_le_localGridCount s epsilon) R hR
theorem crosscutOverlay_isDrawing {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    Graph.IsDrawing (Q.crosscutOverlay J p s epsilon extra) segmentDrawing :=
  attachGraph_isDrawing (Q.crosscutPieces_nondeg hs hJ) _
theorem crosscutOverlay_pointSet (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing =
      (Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪ J.seg) ∪
        cover (localGridEdges p s (localGridCount s epsilon)) := by
  rw [crosscutOverlay, attachGraph_pointSet, crosscutPieces, cover_append,
    cover_append, Q.cover_eq]
  simp only [cover_cons, cover_nil, Set.union_empty]
theorem sourceCore_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ⊆
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_left.trans subset_union_left
theorem crosscut_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    J.seg ⊆ Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_right.trans subset_union_left
theorem localGrid_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    cover (localGridEdges p s (localGridCount s epsilon)) ⊆
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_right
theorem sourceCoreVertices_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    V(P.sourceNonboundaryGraph) ⊆ V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right extra (by
      rw [Finset.mem_toList, Graph.mem_vertexFinset]
      exact hx)
  · rw [crosscutPieces, cover_append, cover_append, Q.cover_eq]
    exact Or.inl (Or.inl (Graph.vertexSet_subset_pointSet hx))
theorem crosscutEnds_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ({J.1, J.2} : Set Plane) ⊆ V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · exact attachPoints_endsAreCut _ _ J
      (List.mem_append_left _ (List.mem_append_right Q.pieces (List.mem_singleton_self J)))
      x hx
  · exact mem_cover_iff.2 ⟨J,
      List.mem_append_left _ (List.mem_append_right Q.pieces (List.mem_singleton_self J)), by
        rcases hx with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩
theorem localGridVertices_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    V(localGrid p s (localGridCount s epsilon)) ⊆
      V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  rw [localGrid_eq, pieceListGraph_vertexSet] at hx
  simp only [endSet, Set.mem_setOf_eq] at hx
  obtain ⟨R, hR, hxR⟩ := hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right (Q.pieces ++ [J]) hR) x hxR
  · exact mem_cover_iff.2 ⟨R, List.mem_append_right (Q.pieces ++ [J]) hR, by
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩
theorem crosscutOverlay_edge_source {J : Piece} {p : Plane} {s epsilon : ℝ}
    {extra : List Plane} {R : Piece} (hR : R ∈ E(Q.crosscutOverlay J p s epsilon extra)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      R.seg ⊆ J.seg ∨
        ∃ A ∈ localGridEdges p s (localGridCount s epsilon), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hGrid
  · rcases List.mem_append.1 hA with hOld | hCrosscut
    · exact Or.inl ⟨A, hOld, hsub⟩
    · rw [List.mem_singleton] at hCrosscut
      exact Or.inr (Or.inl (hCrosscut ▸ hsub))
  · exact Or.inr (Or.inr ⟨A, hGrid, hsub⟩)
theorem crosscutOverlay_pointSet_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJdom : J.seg ⊆ srcDom)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing ⊆ srcDom := by
  rw [Q.crosscutOverlay_pointSet]
  apply Set.union_subset
  · apply Set.union_subset
    · exact (Graph.pointSet_mono P.sourceNonboundaryGraph_le).trans
        P.src_isWeaklyAdmissible.skeletonSet_subset
    · exact hJdom
  · exact (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)).trans (hwindow.trans sdiff_subset)
theorem crosscutOverlay_edge_dichotomy {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      IsPolygonal (_root_.Graph.edgeArc segmentDrawing R) ∧
        _root_.Graph.edgeArc segmentDrawing R \ V(Q.crosscutOverlay J p s epsilon extra) ⊆
          srcDom \ srcOuter := by
  intro R hR
  refine ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
  intro x hx
  have hxSeg : x ∈ R.seg := by
    rw [← edgeArc_segmentDrawing]
    exact hx.1
  rcases Q.crosscutOverlay_edge_source hR with hOld | hCrosscut | hGrid
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, heNotOuter, hAe⟩ := Q.source A hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hxe : x ∈ _root_.Graph.edgeArc P.src.drawing e := hAe (hRA hxSeg)
    have hxCell : x ∈ P.src.cell e := by
      rw [P.src.cell_edge hab]
      refine ⟨hxe, ?_⟩
      intro hxEnds
      have habSrc := hab.map P.src.pos
      rcases hxEnds with hxa | hxb
      · apply hx.2
        rw [hxa]
        apply Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_left⟩
      · apply hx.2
        rw [hxb]
        apply Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_right⟩
    exact P.src_isWeaklyAdmissible.cell_subset he heNotOuter hxCell
  · have hxLeft : x ≠ J.1 := by
      intro h
      apply hx.2
      rw [h]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert J.1 {J.2})
    have hxRight : x ≠ J.2 := by
      intro h
      apply hx.2
      rw [h]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight)
        (hCrosscut hxSeg))
  · obtain ⟨A, hA, hRA⟩ := hGrid
    exact hwindow (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩))
theorem crosscutOverlay_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → e ∉ E(P.str.outerGraph) → ∀ {R : Piece},
      R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (P.src.cell e \ V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc P.src.drawing e := by
  intro e he heOuter R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ _root_.Graph.edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  have hzCore : z ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing :=
    Graph.edgeArc_subset_pointSet
      (sourceNonboundaryGraph_edge_mem (P := P) he heOuter) hzOldArc
  have hzCover : z ∈ cover Q.pieces := by rwa [Q.cover_eq]
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, -, hAg⟩ := Q.source A hA
  have hzg : z ∈ _root_.Graph.edgeArc P.src.drawing g := hAg hzA
  have hznotOldVertex : z ∉ V(P.src.graph) := by
    intro hzV
    rcases P.src.isDrawing.vertex_mem_edgeArc (hab.map P.src.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have heg : e = g := P.src.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ _root_.Graph.edgeArc P.src.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A)
      (List.mem_append_left _ (List.mem_append_left [J] hA)) hzA
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold
theorem crosscutOverlay_grid_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {R : Piece},
      R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (_root_.Graph.edgeArc segmentDrawing A \
          V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  obtain ⟨z, hzR, hzA, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_right (Q.pieces ++ [J]) hAList)
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A
theorem crosscutOverlay_crosscut_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (_root_.Graph.edgeArc segmentDrawing J \
          V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc segmentDrawing J := by
  intro R hR hmeet
  obtain ⟨z, hzR, hzJ, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'J⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := J)
      (List.mem_append_left _
        (List.mem_append_right Q.pieces (List.mem_singleton_self J)))
      (by rwa [edgeArc_segmentDrawing] at hzJ)
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'J
theorem crosscutOverlay_localGrid_isPlaneSubdivisionExtension
    {J : Piece} {p : Plane} {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg)
    (extra : List Plane) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      (Q.crosscutOverlay J p s epsilon extra) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := Q.crosscutOverlay_isDrawing hs hJ extra
  vertexSet_subset := Q.localGridVertices_subset_crosscutOverlay hs hJ extra
  pointSet_subset := by
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact Q.localGrid_subset_crosscutOverlay J p s epsilon extra
  edge_subset := by
    intro A hA R hR hmeet
    exact Q.crosscutOverlay_grid_edge_subset hs hJ extra hA hR hmeet
theorem pieceListGraph_single_isDrawing {J : Piece} (hJ : J.Nondeg) :
    _root_.Graph.IsDrawing (pieceListGraph [J]) segmentDrawing where
  edge_param := by
    intro R hR
    rw [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR
    subst R
    refine ⟨AffineMap.lineMap_continuous.continuousOn, injOn_lineMap hJ, ?_⟩
    simp [segmentDrawing]
  vertex_mem_edgeArc := by
    intro R x y v hR hv _
    rw [pieceListGraph_isLink] at hR
    obtain ⟨hRJ, hxy⟩ := hR
    rw [List.mem_singleton] at hRJ
    subst R
    rw [pieceListGraph_vertexSet] at hv
    obtain ⟨A, hAJ, hvA⟩ := hv
    rw [List.mem_singleton] at hAJ
    subst A
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvA
    · exact hvA.symm
  edge_inter := by
    intro R A hR hA hne
    rw [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR hA
    exact (hne (hR.trans hA.symm)).elim
public structure CrosscutOverlayRelabeling (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) where
  name : Piece → γ
  name_inj : InjOn name E(Q.crosscutOverlay J p s epsilon extra)
  name_fresh : ∀ R ∈ E(Q.crosscutOverlay J p s epsilon extra), name R ∉ P.str.cells
theorem exists_crosscutOverlayRelabeling [Infinite γ]
    (J : Piece) (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Nonempty (Q.CrosscutOverlayRelabeling J p s epsilon extra) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.crosscutOverlay J p s epsilon extra) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩
namespace CrosscutOverlayRelabeling
variable {Q : SourceNonboundarySegmentCover P} {J : Piece} {p : Plane}
  {s epsilon : ℝ} {extra : List Plane}
  (w : Q.CrosscutOverlayRelabeling J p s epsilon extra)
public abbrev outerGraph (_w : Q.CrosscutOverlayRelabeling J p s epsilon extra) :
    _root_.Graph Plane γ := P.str.outerGraph.map P.src.pos
public noncomputable abbrev innerGraph : _root_.Graph Plane γ :=
  (Q.crosscutOverlay J p s epsilon extra).relabelEdges w.name w.name_inj
public noncomputable def graph : _root_.Graph Plane γ := w.outerGraph.union w.innerGraph
public noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.crosscutOverlay J p s epsilon extra).relabelDrawing
      w.name segmentDrawing e
theorem compatible : w.outerGraph.Compatible w.innerGraph := by
  apply _root_.Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    w.drawing e = P.src.drawing e := by simp [drawing, he]
theorem drawing_of_inner {e : γ} (he : e ∈ E(w.innerGraph)) :
    w.drawing e =
      (Q.crosscutOverlay J p s epsilon extra).relabelDrawing
        w.name segmentDrawing e := by
  rw [drawing, if_neg]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem outer_isDrawing : w.outerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply w.drawing_of_outer
  rwa [_root_.Graph.edgeSet_map] at he
theorem inner_isDrawing (hs : 0 < s) (hJ : J.Nondeg) :
    w.innerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.crosscutOverlay_isDrawing hs hJ extra).relabelEdges w.name_inj)
  intro e he
  exact w.drawing_of_inner he
theorem outer_pointSet :
    _root_.Graph.pointSet w.outerGraph w.drawing = srcOuter := by
  calc
    _root_.Graph.pointSet w.outerGraph w.drawing =
        _root_.Graph.pointSet w.outerGraph P.src.drawing := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_outer (by rwa [_root_.Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq
theorem inner_pointSet :
    _root_.Graph.pointSet w.innerGraph w.drawing =
      _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
        segmentDrawing := by
  calc
    _root_.Graph.pointSet w.innerGraph w.drawing =
        _root_.Graph.pointSet w.innerGraph
          ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
            w.name segmentDrawing) := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval) (w.drawing_of_inner he)
    _ = _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
        segmentDrawing :=
      _root_.Graph.pointSet_relabelEdges w.name_inj
theorem graph_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    w.graph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    w.outer_isDrawing (w.inner_isDrawing hs hJ) w.compatible
  intro x hxOuter hxInner
  rw [w.outer_pointSet] at hxOuter
  rw [w.inner_pointSet, Q.crosscutOverlay_pointSet] at hxInner
  rcases hxInner with (hxCore | hxCrosscut) | hxGrid
  · obtain ⟨hxCoreV, hxOuterV⟩ :=
      sourceCore_inter_outer_vertices (P := P) hxCore hxOuter
    refine ⟨hxOuterV, ?_⟩
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra hxCoreV
  · by_cases hxLeft : x = J.1
    · subst x
      refine ⟨P.sourceVertex_mem_outerGraph
          (hJgeom.left_vertex_of_mem_outer hxOuter) hxOuter, ?_⟩
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert J.1 {J.2})
    by_cases hxRight : x = J.2
    · subst x
      refine ⟨P.sourceVertex_mem_outerGraph
          (hJgeom.right_vertex_of_mem_outer hxOuter) hxOuter, ?_⟩
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact ((hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hxCrosscut)).2
        hxOuter).elim
  · have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxGrid
    exact ((hwindow hxWindow).2 hxOuter).elim
theorem graph_finite : w.graph.Finite where
  finite_vertexSet := by
    rw [graph, _root_.Graph.vertexSet_union, outerGraph, _root_.Graph.vertexSet_map,
      _root_.Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union
      (_root_.Graph.finite_vertexSet (Q.crosscutOverlay J p s epsilon extra))
  finite_edgeSet := by
    rw [graph, _root_.Graph.edgeSet_union, outerGraph, _root_.Graph.edgeSet_map,
      _root_.Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((_root_.Graph.finite_edgeSet
        (Q.crosscutOverlay J p s epsilon extra)).image w.name)
theorem graph_pointSet :
    _root_.Graph.pointSet w.graph w.drawing =
      srcOuter ∪ ((
        _root_.Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪ J.seg) ∪
          cover (localGridEdges p s (localGridCount s epsilon))) := by
  rw [graph, _root_.Graph.pointSet_union, w.outer_pointSet, w.inner_pointSet,
    Q.crosscutOverlay_pointSet]
theorem sourceSkeleton_subset_graph :
    P.src.skeletonSet ⊆ _root_.Graph.pointSet w.graph w.drawing := by
  rw [P.skeletonSet_eq_sourceNonboundaryGraph_union, w.graph_pointSet]
  intro x hx
  rcases hx with hxCore | hxOuter
  · exact Or.inr (Or.inl (Or.inl hxCore))
  · exact Or.inl hxOuter
theorem sourceVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    V(P.src.graph) ⊆ V(w.graph) := by
  intro x hx
  obtain ⟨z, hz, hzx, -⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
  obtain ⟨D, hD⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hx hz
  obtain ⟨e, heD, hinc⟩ :=
    hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
  have heSrc : e ∈ E(P.src.graph) := hD.edge_mem heD
  by_cases heOuter : e ∈ E(P.str.outerGraph)
  · rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inl
      (((P.str.outerGraph_le.map P.src.pos).inc_congr
        (by rwa [_root_.Graph.edgeSet_map])).2 hinc).vertex_mem
  · have hxCore : x ∈ V(P.sourceNonboundaryGraph) := by
      change x ∈ P.sourceNonboundaryVertices
      exact ⟨e, heSrc, heOuter, hinc⟩
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra hxCore)
theorem crosscutEnds_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    ({J.1, J.2} : Set Plane) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra hx)
theorem graph_pointSet_subset (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet w.graph w.drawing ⊆ srcDom := by
  rw [graph, _root_.Graph.pointSet_union]
  apply Set.union_subset
  · rw [w.outer_pointSet, ← P.src_isWeaklyAdmissible.outerSet_eq]
    exact (_root_.Graph.pointSet_mono (P.str.outerGraph_le.map P.src.pos)).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · rw [w.inner_pointSet]
    exact Q.crosscutOverlay_pointSet_subset hs hJgeom.seg_subset_domain hwindow extra
theorem graph_edge_dichotomy (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → _root_.Graph.edgeArc w.drawing e ⊆ srcOuter ∨
      (IsPolygonal (_root_.Graph.edgeArc w.drawing e) ∧
        _root_.Graph.edgeArc w.drawing e \ V(w.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun f : ℝ → Plane => f '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    obtain ⟨hpoly, hinterior⟩ :=
      Q.crosscutOverlay_edge_dichotomy hs hJ hJgeom hwindow extra hR
    refine Or.inr ⟨hpoly, ?_⟩
    intro x hx
    apply hinterior
    refine ⟨hx.1, ?_⟩
    intro hxVertex
    apply hx.2
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])
theorem graph_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩ (P.src.cell e \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆ _root_.Graph.edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznotGraph⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hze : z ∈ _root_.Graph.edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  rcases hf with hfOuter | hfInner
  · have hfAbstract : f ∈ E(P.str.outerGraph) := by
      rwa [_root_.Graph.edgeSet_map] at hfOuter
    have hzfSrc : z ∈ _root_.Graph.edgeArc P.src.drawing f := by
      have hdraw := w.drawing_of_outer hfAbstract
      simpa only [_root_.Graph.edgeArc] using
        (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hzf)
    have hznotOld : z ∉ V(P.src.graph) := fun hzOld =>
      hznotGraph (w.sourceVertices_subset_graph hs hJ hzOld)
    have hef : e = f := P.src.isDrawing.unique_edge_at
      (by rw [_root_.Graph.edgeSet_map]; exact he)
      (by
        rw [_root_.Graph.edgeSet_map]
        exact P.str.outerGraph_le.edgeSet_mono hfAbstract)
      hznotOld hze hzfSrc
    subst f
    have hdraw := w.drawing_of_outer hfAbstract
    rw [_root_.Graph.edgeArc, hdraw]
    intro y hy
    exact hy
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    by_cases heOuter : e ∈ E(P.str.outerGraph)
    · exfalso
      have heMixed : e ∈ E(w.graph) := Or.inl (by
        rw [_root_.Graph.edgeSet_map]
        exact heOuter)
      have hne : e ≠ w.name R := fun heq =>
        w.name_fresh R hR (heq ▸ P.str.mem_cells_of_mem_edgeSet he)
      have hzeMixed : z ∈ _root_.Graph.edgeArc w.drawing e := by
        have hdraw := w.drawing_of_outer heOuter
        simpa only [_root_.Graph.edgeArc] using
          (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hze)
      have hzVertex :=
        (w.graph_isDrawing hs hJ hJgeom hwindow).edge_inter
          heMixed (Or.inr hname) hne hzeMixed hzf |>.1
      exact hznotGraph hzVertex
    · rw [harc]
      apply Q.crosscutOverlay_edge_subset hs hJ extra he heOuter hR
      refine ⟨z, harc ▸ hzf, hzCell, ?_⟩
      intro hzLocal
      apply hznotGraph
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])
theorem source_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := P.src.isDrawing
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := w.sourceVertices_subset_graph hs hJ
  pointSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    have heAbstract : e ∈ E(P.str.skel) := by
      simpa only [P.src.edgeSet_graph] using he
    obtain ⟨z, hzf, hze, hznot⟩ := hmeet
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heAbstract
    apply w.graph_edge_subset hs hJ hJgeom hwindow heAbstract hf
    refine ⟨z, hzf, ?_, hznot⟩
    rw [P.src.cell_edge hab]
    refine ⟨hze, ?_⟩
    rintro (rfl | rfl)
    · exact hznot (w.sourceVertices_subset_graph hs hJ (hab.map P.src.pos).left_mem)
    · exact hznot (w.sourceVertices_subset_graph hs hJ (hab.map P.src.pos).right_mem)
theorem sourceTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (_root_.Graph.traceGraph w.graph w.drawing P.src.skeletonSet).IsTwoConnected :=
  (w.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trace_isTwoConnected
    P.src_isWeaklyAdmissible.isTwoConnected
theorem localGridVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    V(localGrid p s (localGridCount s epsilon)) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.localGridVertices_subset_crosscutOverlay hs hJ extra hx)
theorem localGrid_subset_graph :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet w.graph w.drawing := by
  rw [localGrid_eq, pieceListGraph_pointSet, w.graph_pointSet]
  intro x hx
  exact Or.inr (Or.inr hx)
theorem graph_grid_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {f : γ},
      f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩
        (_root_.Graph.edgeArc segmentDrawing A \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆
        _root_.Graph.edgeArc segmentDrawing A := by
  intro A hA f hf hmeet
  obtain ⟨z, hzf, hzA, hznotGraph⟩ := hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hzWindow : z ∈ Plane.closedSquare p s :=
    cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, by rwa [edgeArc_segmentDrawing] at hzA⟩)
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hwindow hzWindow).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.crosscutOverlay_grid_edge_subset hs hJ extra hA hR
    refine ⟨z, harc ▸ hzf, hzA, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])
theorem graph_crosscut_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J) :
    ∀ {f : γ}, f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩
        (_root_.Graph.edgeArc segmentDrawing J \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆
        _root_.Graph.edgeArc segmentDrawing J := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzJ, hznotGraph⟩ := hmeet
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    have hzSeg : z ∈ J.seg := by rwa [edgeArc_segmentDrawing] at hzJ
    have hzLeft : z ≠ J.1 := by
      intro h
      apply hznotGraph
      rw [h]
      exact w.crosscutEnds_subset_graph hs hJ (Set.mem_insert J.1 {J.2})
    have hzRight : z ≠ J.2 := by
      intro h
      apply hznotGraph
      rw [h]
      exact w.crosscutEnds_subset_graph hs hJ
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact ((hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hzLeft) (Ne.symm hzRight) hzSeg)).2
        hzOuter).elim
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.crosscutOverlay_crosscut_edge_subset hs hJ extra hR
    refine ⟨z, harc ▸ hzf, hzJ, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])
theorem crosscut_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension (pieceListGraph [J]) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := pieceListGraph_single_isDrawing hJ
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := by
    intro x hx
    rw [pieceListGraph_vertexSet] at hx
    simp only [endSet, Set.mem_setOf_eq] at hx
    obtain ⟨R, hR, hxR⟩ := hx
    simp only [List.mem_singleton] at hR
    subst R
    exact w.crosscutEnds_subset_graph hs hJ hxR
  pointSet_subset := by
    rw [pieceListGraph_pointSet]
    intro x hx
    rw [w.graph_pointSet]
    exact Or.inr (Or.inl (Or.inr (by simpa using hx)))
  edge_subset := by
    intro R hR f hf hmeet
    simp only [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR
    subst R
    exact w.graph_crosscut_edge_subset hs hJ hJgeom hf hmeet
theorem localGrid_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := w.localGridVertices_subset_graph hs hJ
  pointSet_subset := w.localGrid_subset_graph
  edge_subset := by
    intro A hA f hf hmeet
    exact w.graph_grid_edge_subset hs hJ hwindow hA hf hmeet
theorem localGridTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (_root_.Graph.traceGraph w.graph w.drawing
      (_root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing)).IsTwoConnected :=
  (w.localGrid_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trace_isTwoConnected
    (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon))
theorem exists_crosscut_trace (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∃ D : List γ, w.graph.IsPath J.1 D J.2 ∧
      _root_.Graph.edgesCover w.drawing D = J.seg := by
  obtain ⟨D, hD, hcover⟩ :=
    (w.crosscut_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).exists_edge_trace
      (pieceListGraph_isLink_self (List.mem_singleton_self J))
  exact ⟨D, hD, by simpa only [edgeArc_segmentDrawing] using hcover⟩
theorem graph_isTwoConnected_of_crosscut_grid_edge (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    w.graph.IsTwoConnected := by
  obtain ⟨D, hD, hcover⟩ := w.exists_crosscut_trace hs hJ hJgeom hwindow
  let T := _root_.Graph.traceGraph w.graph w.drawing P.src.skeletonSet
  let C := w.graph.pathGraphOf J.1 D
  let K := _root_.Graph.traceGraph w.graph w.drawing
    (_root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
  have hT2 : T.IsTwoConnected :=
    w.sourceTrace_isTwoConnected hs hJ hJgeom hwindow
  have hJ1Graph : J.1 ∈ V(w.graph) :=
    w.crosscutEnds_subset_graph hs hJ (Set.mem_insert J.1 {J.2})
  have hJ2Graph : J.2 ∈ V(w.graph) :=
    w.crosscutEnds_subset_graph hs hJ (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
  have hJ1T : J.1 ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hJ1Graph, hJsource.1⟩
  have hJ2T : J.2 ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hJ2Graph, hJsource.2⟩
  have hTC : T.Compatible C :=
    _root_.Graph.Compatible.of_le_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk)
  have hU2 : (T.union C).IsTwoConnected :=
    hT2.ear hTC hD.isPathGraph_pathGraphOf hJ hJ1T hJ2T
  have hK2 : K.IsTwoConnected :=
    w.localGridTrace_isTwoConnected hs hJ hJgeom hwindow
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hAlink :
      (localGrid p s (localGridCount s epsilon)).IsLink A A.1 A.2 := by
    rw [localGrid_eq]
    exact pieceListGraph_isLink_self hAList
  have hA1Graph : A.1 ∈ V(w.graph) :=
    w.localGridVertices_subset_graph hs hJ hAlink.left_mem
  have hA2Graph : A.2 ∈ V(w.graph) :=
    w.localGridVertices_subset_graph hs hJ hAlink.right_mem
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA2J : A.2 ∈ J.seg := hAJ (right_mem_segment ℝ _ _)
  have hA1C : A.1 ∈ V(C) := by
    rw [_root_.Graph.pathGraphOf_vertexSet]
    apply (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
      hD.isWalk hA1Graph
    rw [hcover]
    exact hA1J
  have hA2C : A.2 ∈ V(C) := by
    rw [_root_.Graph.pathGraphOf_vertexSet]
    apply (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
      hD.isWalk hA2Graph
    rw [hcover]
    exact hA2J
  have hA1U : A.1 ∈ V(T.union C) := by
    rw [_root_.Graph.vertexSet_union]
    exact Or.inr hA1C
  have hA2U : A.2 ∈ V(T.union C) := by
    rw [_root_.Graph.vertexSet_union]
    exact Or.inr hA2C
  have hA1K : A.1 ∈ V(K) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hA1Graph,
      (_root_.Graph.edgeArc_subset_pointSet hA) (by
        rw [edgeArc_segmentDrawing]
        exact left_mem_segment ℝ _ _)⟩
  have hA2K : A.2 ∈ V(K) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hA2Graph,
      (_root_.Graph.edgeArc_subset_pointSet hA) (by
        rw [edgeArc_segmentDrawing]
        exact right_mem_segment ℝ _ _)⟩
  have hUKcompat : (T.union C).Compatible K :=
    _root_.Graph.Compatible.of_le_le
      (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
        (_root_.Graph.pathGraphOf_le hD.isWalk))
      (_root_.Graph.traceGraph_le _)
  have hAne : A.1 ≠ A.2 :=
    localGridEdges_nondeg hs (one_le_localGridCount s epsilon) A hAList
  have hAll2 : ((T.union C).union K).IsTwoConnected :=
    hU2.union hUKcompat hK2 hAne hA1U hA1K hA2U hA2K
  apply hAll2.of_le_of_vertexSet_subset
    (_root_.Graph.union_le
      (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
        (_root_.Graph.pathGraphOf_le hD.isWalk))
      (_root_.Graph.traceGraph_le _))
  intro x hx
  rw [_root_.Graph.vertexSet_union]
  have hxPoint : x ∈ _root_.Graph.pointSet w.graph w.drawing :=
    _root_.Graph.vertexSet_subset_pointSet hx
  rw [w.graph_pointSet] at hxPoint
  rcases hxPoint with hxOuter | hxRest
  · exact Or.inl (Or.inl (by
      rw [_root_.Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inr hxOuter⟩))
  · rcases hxRest with hxCoreJ | hxGrid
    · rcases hxCoreJ with hxCore | hxJ
      · exact Or.inl (Or.inl (by
          rw [_root_.Graph.traceGraph_vertexSet]
          exact ⟨hx, by
            rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
            exact Or.inl hxCore⟩))
      · exact Or.inl (Or.inr (by
          rw [_root_.Graph.pathGraphOf_vertexSet]
          apply
            (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
              hD.isWalk hx
          rw [hcover]
          exact hxJ))
    · exact Or.inr (by
        rw [_root_.Graph.traceGraph_vertexSet]
        exact ⟨hx, by rwa [localGrid_eq, pieceListGraph_pointSet]⟩)
theorem graph_isConnected_diff_of_crosscut_grid_edge (hs : 0 < s)
    (hJopen : J.seg ⊆ srcDom \ srcOuter)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsConnected (_root_.Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJconn : IsConnected J.seg :=
    (convex_segment J.1 J.2).isConnected ⟨J.1, left_mem_segment ℝ _ _⟩
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hJmiss : J.seg ⊆ srcOuterᶜ := fun x hxJ hxOuter => (hJopen hxJ).2 hxOuter
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : _root_.Graph.pointSet w.graph w.drawing \ srcOuter =
      ((P.src.skeletonSet \ srcOuter) ∪ J.seg) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxRest
      · exact (hxNotOuter hxOuter).elim
      · rcases hxRest with hxCoreJ | hxGrid
        · rcases hxCoreJ with hxCore | hxJ
          · exact Or.inl (Or.inl ⟨by
              rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
              exact Or.inl hxCore, hxNotOuter⟩)
          · exact Or.inl (Or.inr hxJ)
        · exact Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨⟨hxSource, hxNotOuter⟩ | hxJ⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl (Or.inl hxCore))
        · exact Or.inl hxOuter
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inl (Or.inr hxJ)), hJmiss hxJ⟩
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK)), hKmiss hxK⟩
  have hsourceJmeet : ((P.src.skeletonSet \ srcOuter) ∩ J.seg).Nonempty :=
    ⟨J.1, ⟨hJsource, (hJopen (left_mem_segment ℝ _ _)).2⟩,
      left_mem_segment ℝ _ _⟩
  have hsourceJconn : IsConnected ((P.src.skeletonSet \ srcOuter) ∪ J.seg) :=
    IsConnected.union hsourceJmeet hsource hJconn
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  rw [hcarrier]
  exact IsConnected.union ⟨A.1, Or.inr hA1J, hA1K⟩ hsourceJconn hKconn
theorem graph_isConnected_diff_of_crosscut_grid_edge_of_end_not_outer (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    (hJattach : J.1 ∉ srcOuter ∨ J.2 ∉ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsConnected (_root_.Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Jset := J.seg \ srcOuter
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJinteriorConn : IsConnected J.interior :=
    (convex_openSegment J.1 J.2).isConnected
      ⟨midpoint ℝ J.1 J.2, midpoint_mem_openSegment J.1 J.2⟩
  have hJconn : IsConnected Jset := by
    apply hJinteriorConn.subset_closure
    · intro x hx
      exact ⟨openSegment_subset_segment ℝ _ _ hx, (hJgeom.interior_subset hx).2⟩
    · change J.seg \ srcOuter ⊆ closure (openSegment ℝ J.1 J.2)
      rw [closure_openSegment]
      exact sdiff_subset
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : _root_.Graph.pointSet w.graph w.drawing \ srcOuter =
      ((P.src.skeletonSet \ srcOuter) ∪ Jset) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxRest
      · exact (hxNotOuter hxOuter).elim
      · rcases hxRest with hxCoreJ | hxGrid
        · rcases hxCoreJ with hxCore | hxJ
          · exact Or.inl (Or.inl ⟨by
              rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
              exact Or.inl hxCore, hxNotOuter⟩)
          · exact Or.inl (Or.inr ⟨hxJ, hxNotOuter⟩)
        · exact Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨⟨hxSource, hxNotOuter⟩ | ⟨hxJ, hxNotOuter⟩⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl (Or.inl hxCore))
        · exact Or.inl hxOuter
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inl (Or.inr hxJ)), hxNotOuter⟩
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK)), hKmiss hxK⟩
  have hsourceJmeet : ((P.src.skeletonSet \ srcOuter) ∩ Jset).Nonempty := by
    rcases hJattach with hleft | hright
    · exact ⟨J.1, ⟨hJsource.1, hleft⟩, ⟨left_mem_segment ℝ _ _, hleft⟩⟩
    · exact ⟨J.2, ⟨hJsource.2, hright⟩, ⟨right_mem_segment ℝ _ _, hright⟩⟩
  have hsourceJconn : IsConnected ((P.src.skeletonSet \ srcOuter) ∪ Jset) :=
    IsConnected.union hsourceJmeet hsource hJconn
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  have hA1NotOuter : A.1 ∉ srcOuter := hKmiss hA1K
  rw [hcarrier]
  exact IsConnected.union
    ⟨A.1, Or.inr ⟨hA1J, hA1NotOuter⟩, hA1K⟩ hsourceJconn hKconn
theorem isSourceExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected)
    (hconnected : IsConnected
      (_root_.Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing where
  finite := w.graph_finite
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  isTwoConnected := htwo
  vertexSet_subset := w.sourceVertices_subset_graph hs hJ
  skeletonSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    exact w.graph_edge_subset hs hJ hJgeom hwindow he hf hmeet
  pointSet_subset := w.graph_pointSet_subset hs hJgeom hwindow
  edge_dichotomy := by
    intro f hf
    exact w.graph_edge_dichotomy hs hJ hJgeom hwindow hf
  isConnected := hconnected
theorem isSourceExtension_of_crosscut_grid_edge (hs : 0 < s) (hJ : J.Nondeg)
    (hJopen : J.seg ⊆ srcDom \ srcOuter)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing := by
  let hJgeom : SourceCrosscutGeometry P J :=
    SourceCrosscutGeometry.of_seg_subset_interior hJopen
  exact w.isSourceExtension hs hJ hJgeom hwindow
    (w.graph_isTwoConnected_of_crosscut_grid_edge hs hJ hJgeom hwindow
      hJsource hA hAJ)
    (w.graph_isConnected_diff_of_crosscut_grid_edge hs hJopen hwindow
      hsource hJsource.1 hA hAJ)
theorem isSourceExtension_of_crosscut_grid_edge_of_end_not_outer
    (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    (hJattach : J.1 ∉ srcOuter ∨ J.2 ∉ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing :=
  w.isSourceExtension hs hJ hJgeom hwindow
    (w.graph_isTwoConnected_of_crosscut_grid_edge hs hJ hJgeom hwindow
      hJsource hA hAJ)
    (w.graph_isConnected_diff_of_crosscut_grid_edge_of_end_not_outer hs hJgeom hwindow
      hsource hJsource hJattach hA hAJ)
end CrosscutOverlayRelabeling
end SourceNonboundarySegmentCover
public structure LocalGridSourceExtensionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (p : Plane) (s epsilon : ℝ) where
  graph : _root_.Graph Plane γ
  drawing : γ → ℝ → Plane
  isSourceExtension : IsSourceExtension P.src srcOuter srcDom graph drawing
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet graph drawing
public structure RefinedCrosscutOverlayData
    {F : γ} {A : Piece} (r : RefinedSourceFaceCrosscutData P F A)
    (p : Plane) (s epsilon : ℝ) where
  cover : SourceNonboundarySegmentCover r.subdivision.pair
  relabeling : cover.CrosscutOverlayRelabeling r.crosscutData.crosscut p s epsilon []
  isDrawing : relabeling.graph.IsDrawing relabeling.drawing
  isTwoConnected : relabeling.graph.IsTwoConnected
  sourceSkeleton_subset :
    r.subdivision.pair.src.skeletonSet ⊆
      _root_.Graph.pointSet relabeling.graph relabeling.drawing
  pointSet_subset :
    _root_.Graph.pointSet relabeling.graph relabeling.drawing ⊆ srcDom
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet relabeling.graph relabeling.drawing
namespace RefinedCrosscutOverlayData
public noncomputable def toLocalGridSourceExtensionData
    {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    {r : RefinedSourceFaceCrosscutData P F A}
    (o : RefinedCrosscutOverlayData r p s epsilon)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected r.subdivision.pair.src.nonboundary)
    (hattach : r.crosscutData.crosscut.1 ∉ srcOuter ∨
      r.crosscutData.crosscut.2 ∉ srcOuter)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    LocalGridSourceExtensionData r.subdivision.pair p s epsilon := by
  have hsource' : IsConnected
      (r.subdivision.pair.src.skeletonSet \ srcOuter) := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hsource
  have hJsource :
      r.crosscutData.crosscut.1 ∈ r.subdivision.pair.src.skeletonSet ∧
        r.crosscutData.crosscut.2 ∈ r.subdivision.pair.src.skeletonSet := by
    rw [r.subdivision.skeletonSet_eq]
    exact ⟨r.crosscutData.left_mem_skeleton, r.crosscutData.right_mem_skeleton⟩
  exact {
    graph := o.relabeling.graph
    drawing := o.relabeling.drawing
    isSourceExtension :=
      o.relabeling.isSourceExtension_of_crosscut_grid_edge_of_end_not_outer
        hs r.crosscutData.nondeg r.geometry hwindow hsource' hJsource hattach
        hA r.crosscutData.grid_subset
    localGrid_subset := o.localGrid_subset
  }
end RefinedCrosscutOverlayData
theorem GeneratedPair.exists_refinedCrosscutOverlayData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      RefinedCrosscutOverlayData r p s epsilon) := by
  obtain ⟨d⟩ := P.exists_sourceFaceCrosscutData hF hFbdd hab hAline hy
  obtain ⟨r⟩ := d.exists_refinement
  obtain ⟨Q⟩ := r.subdivision.pair.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_crosscutOverlayRelabeling
    r.crosscutData.crosscut p s epsilon []
  have hJsource :
      r.crosscutData.crosscut.1 ∈ r.subdivision.pair.src.skeletonSet ∧
        r.crosscutData.crosscut.2 ∈ r.subdivision.pair.src.skeletonSet := by
    rw [r.subdivision.skeletonSet_eq]
    exact ⟨r.crosscutData.left_mem_skeleton, r.crosscutData.right_mem_skeleton⟩
  exact ⟨⟨r, {
    cover := Q
    relabeling := w
    isDrawing := w.graph_isDrawing hs r.crosscutData.nondeg r.geometry hwindow
    isTwoConnected := w.graph_isTwoConnected_of_crosscut_grid_edge
      hs r.crosscutData.nondeg r.geometry hwindow hJsource hA r.crosscutData.grid_subset
    sourceSkeleton_subset := w.sourceSkeleton_subset_graph
    pointSet_subset := w.graph_pointSet_subset hs r.geometry hwindow
    localGrid_subset := w.localGrid_subset_graph
  }⟩⟩
theorem GeneratedPair.exists_localGridSourceExtension_of_face_frontier
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hfrontier : frontier (P.src.cell F) ⊆ srcDom \ srcOuter)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) := by
  obtain ⟨d⟩ := P.exists_sourceFaceCrosscutData hF hFbdd hab hAline hy
  obtain ⟨Q⟩ := P.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_crosscutOverlayRelabeling d.crosscut p s epsilon []
  have hsource' : IsConnected (P.src.skeletonSet \ srcOuter) := by
    rwa [P.src_nonboundary_eq] at hsource
  exact ⟨{
    graph := w.graph
    drawing := w.drawing
    isSourceExtension :=
      w.isSourceExtension_of_crosscut_grid_edge hs d.nondeg
        (d.seg_subset_interior hfrontier) hwindow hsource'
        ⟨d.left_mem_skeleton, d.right_mem_skeleton⟩ hA d.grid_subset
    localGrid_subset := w.localGrid_subset_graph
  }⟩
end Schoenflies
end


-- === MOD: Schoenflies.OverlayExtension ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
namespace IsPlaneSubdivisionExtension
variable {β δ κ : Type*}
  {G : Graph Plane β} {Gdraw : β → ℝ → Plane}
  {H : Graph Plane δ} {Hdraw : δ → ℝ → Plane}
  {K : Graph Plane κ} {Kdraw : κ → ℝ → Plane}
theorem trans (hGH : IsPlaneSubdivisionExtension G Gdraw H Hdraw)
    (hHK : IsPlaneSubdivisionExtension H Hdraw K Kdraw) :
    IsPlaneSubdivisionExtension G Gdraw K Kdraw where
  finite := hHK.finite
  oldIsDrawing := hGH.oldIsDrawing
  isDrawing := hHK.isDrawing
  vertexSet_subset := hGH.vertexSet_subset.trans hHK.vertexSet_subset
  pointSet_subset := hGH.pointSet_subset.trans hHK.pointSet_subset
  edge_subset := by
    intro e he f hf hmeet
    obtain ⟨z, hzf, hze, hznotK⟩ := hmeet
    have hzH : z ∈ Graph.pointSet H Hdraw :=
      hGH.pointSet_subset (Graph.edgeArc_subset_pointSet he hze)
    rcases hzH with hzHV | hzHE
    · exact (hznotK (hHK.vertexSet_subset hzHV)).elim
    · obtain ⟨g, hg, hzg⟩ := Set.mem_iUnion₂.1 hzHE
      have hznotH : z ∉ V(H) := fun hzV => hznotK (hHK.vertexSet_subset hzV)
      exact (hHK.edge_subset hg hf ⟨z, hzf, hzg, hznotK⟩).trans
        (hGH.edge_subset he hg ⟨z, hzg, hze, hznotH⟩)
end IsPlaneSubdivisionExtension
public noncomputable def currentOverlayPieces (pieces : List Piece) (extra : List Plane) : List Piece :=
  (attachGraph pieces extra).edgeFinset.toList
@[simp] theorem mem_currentOverlayPieces {pieces : List Piece} {extra : List Plane} {R : Piece} :
    R ∈ currentOverlayPieces pieces extra ↔ R ∈ E(attachGraph pieces extra) := by
  rw [currentOverlayPieces, Finset.mem_toList, Graph.mem_edgeFinset]
public noncomputable def extendedOverlayPieces
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) : List Piece :=
  currentOverlayPieces pieces extra ++ joins
public noncomputable def extendOverlay
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) : Graph Plane Piece :=
  attachGraph (extendedOverlayPieces pieces extra joins)
    (attachGraph pieces extra).vertexFinset.toList
public instance extendOverlay_finite (pieces : List Piece) (extra : List Plane) (joins : List Piece) :
    (extendOverlay pieces extra joins).Finite := attachGraph_finite _ _
theorem currentOverlayPieces_nondeg {pieces : List Piece} {extra : List Plane}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) :
    ∀ R ∈ currentOverlayPieces pieces extra, R.Nondeg := by
  intro R hR
  have hRedge : R ∈ E(attachGraph pieces extra) := mem_currentOverlayPieces.1 hR
  change R ∈ overlayPieces pieces (attachPoints pieces extra) at hRedge
  exact overlayPieces_nondeg _ hpieces R hRedge
theorem cover_currentOverlayPieces (pieces : List Piece) (extra : List Plane) :
    cover (currentOverlayPieces pieces extra) =
      Graph.pointSet (attachGraph pieces extra) segmentDrawing := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := mem_cover_iff.1 hx
    exact Graph.edgeArc_subset_pointSet (mem_currentOverlayPieces.1 hR) (by
      rwa [edgeArc_segmentDrawing])
  · intro hx
    rcases hx with hxV | hxE
    · change x ∈ V(overlayGraph pieces (attachPoints pieces extra)) at hxV
      obtain ⟨R, hR, hxR⟩ := hxV
      apply mem_cover_iff.2
      refine ⟨R, mem_currentOverlayPieces.2 hR, ?_⟩
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 hxE
      exact mem_cover_iff.2 ⟨R, mem_currentOverlayPieces.2 hR, by
        rwa [edgeArc_segmentDrawing] at hxR⟩
theorem extendOverlay_pointSet
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) :
    Graph.pointSet (extendOverlay pieces extra joins) segmentDrawing =
      Graph.pointSet (attachGraph pieces extra) segmentDrawing ∪ cover joins := by
  rw [extendOverlay, attachGraph_pointSet, extendedOverlayPieces, cover_append,
    cover_currentOverlayPieces]
theorem extendOverlay_isDrawing
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    Graph.IsDrawing (extendOverlay pieces extra joins) segmentDrawing := by
  apply attachGraph_isDrawing
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact currentOverlayPieces_nondeg hpieces R hR
  · exact hjoins R hR
theorem attachGraphVertices_subset_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(attachGraph pieces extra) ⊆ V(extendOverlay pieces extra joins) := by
  intro x hx
  change x ∈ V(overlayGraph (extendedOverlayPieces pieces extra joins)
    (attachPoints (extendedOverlayPieces pieces extra joins)
      (attachGraph pieces extra).vertexFinset.toList))
  apply overlayGraph_mem_vertexSet_of_mem_cover
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · exact currentOverlayPieces_nondeg hpieces R hR
    · exact hjoins R hR
  · apply mem_attachPoints_of_mem
    rw [Finset.mem_toList, Graph.mem_vertexFinset]
    exact hx
  · rw [extendedOverlayPieces, cover_append, cover_currentOverlayPieces]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)
theorem extendOverlay_edge_subset
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {A : Piece}, A ∈ E(attachGraph pieces extra) → ∀ {R : Piece},
      R ∈ E(extendOverlay pieces extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (Graph.edgeArc segmentDrawing A \ V(extendOverlay pieces extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  obtain ⟨z, hzR, hzA, hznot⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (extendedOverlayPieces pieces extra joins)
        (attachGraph pieces extra).vertexFinset.toList)
      (P₀ := A)
      (List.mem_append_left joins (mem_currentOverlayPieces.2 hA))
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (extendOverlay_isDrawing hpieces hjoins).unique_edge_at
      hR hR' hznot hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A
theorem extendOverlay_edge_source
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    {R : Piece} (hR : R ∈ E(extendOverlay pieces extra joins)) :
    (∃ A ∈ E(attachGraph pieces extra), R.seg ⊆ A.seg) ∨
      ∃ A ∈ joins, R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (extendedOverlayPieces pieces extra joins)
    (attachPoints (extendedOverlayPieces pieces extra joins)
      (attachGraph pieces extra).vertexFinset.toList) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, mem_currentOverlayPieces.1 hA, hsub⟩
  · exact Or.inr ⟨A, hA, hsub⟩
theorem attachGraph_isPlaneSubdivisionExtension_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    IsPlaneSubdivisionExtension (attachGraph pieces extra) segmentDrawing
      (extendOverlay pieces extra joins) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := attachGraph_isDrawing hpieces extra
  isDrawing := extendOverlay_isDrawing hpieces hjoins
  vertexSet_subset := attachGraphVertices_subset_extendOverlay hpieces hjoins
  pointSet_subset := by
    rw [extendOverlay_pointSet]
    exact subset_union_left
  edge_subset := by
    intro A hA R hR hmeet
    exact extendOverlay_edge_subset hpieces hjoins hA hR hmeet
theorem attachGraphTrace_isTwoConnected_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg)
    (htwo : (attachGraph pieces extra).IsTwoConnected) :
    (Graph.traceGraph (extendOverlay pieces extra joins) segmentDrawing
      (Graph.pointSet (attachGraph pieces extra) segmentDrawing)).IsTwoConnected :=
  (attachGraph_isPlaneSubdivisionExtension_extendOverlay hpieces hjoins).trace_isTwoConnected
    htwo
end Schoenflies
end


-- === MOD: Schoenflies.SourceJoining ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
namespace Graph
variable {β : Type*} {G A B : _root_.Graph Plane β} {drawing : β → ℝ → Plane}
theorem IsDrawing.common_vertices_of_disjoint_subgraphs (h : G.IsDrawing drawing)
    (hA : A ≤ G) (hB : B ≤ G) (hdisj : Disjoint E(A) E(B))
    {x : Plane} (hxA : x ∈ _root_.Graph.pointSet A drawing)
    (hxB : x ∈ _root_.Graph.pointSet B drawing) :
    x ∈ V(A) ∩ V(B) := by
  rcases hxA with hxAV | hxAE
  · refine ⟨hxAV, ?_⟩
    rcases hxB with hxBV | hxBE
    · exact hxBV
    · obtain ⟨e, heB, hxe⟩ := Set.mem_iUnion₂.1 hxBE
      obtain ⟨u, v, huv⟩ := B.exists_isLink_of_mem_edgeSet heB
      rcases h.vertex_mem_edgeArc (hB.isLink_mono huv) (hA.vertexSet_mono hxAV) hxe with
        rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
  · rcases hxB with hxBV | hxBE
    · refine ⟨?_, hxBV⟩
      obtain ⟨e, heA, hxe⟩ := Set.mem_iUnion₂.1 hxAE
      obtain ⟨u, v, huv⟩ := A.exists_isLink_of_mem_edgeSet heA
      rcases h.vertex_mem_edgeArc (hA.isLink_mono huv) (hB.vertexSet_mono hxBV) hxe with
        rfl | rfl
      · exact huv.left_mem
      · exact huv.right_mem
    · obtain ⟨e, heA, hxe⟩ := Set.mem_iUnion₂.1 hxAE
      obtain ⟨f, hfB, hxf⟩ := Set.mem_iUnion₂.1 hxBE
      have hef : e ≠ f := fun hef => Set.disjoint_left.1 hdisj heA (hef ▸ hfB)
      have hinter := h.edge_inter
        (hA.edgeSet_mono heA) (hB.edgeSet_mono hfB) hef hxe hxf
      obtain ⟨a, b, hab⟩ := A.exists_isLink_of_mem_edgeSet heA
      obtain ⟨c, d, hcd⟩ := B.exists_isLink_of_mem_edgeSet hfB
      have hxAV : x ∈ V(A) := by
        rcases h.vertex_mem_edgeArc (hA.isLink_mono hab) hinter.1 hxe with rfl | rfl
        · exact hab.left_mem
        · exact hab.right_mem
      have hxBV : x ∈ V(B) := by
        rcases h.vertex_mem_edgeArc (hB.isLink_mono hcd) hinter.1 hxf with rfl | rfl
        · exact hcd.left_mem
        · exact hcd.right_mem
      exact ⟨hxAV, hxBV⟩
end Graph
theorem head_getLast_mem_endSet_segsOf {vs : List Plane} (hvs : vs ≠ [])
    (hne : vs.head hvs ≠ vs.getLast hvs) :
    vs.head hvs ∈ endSet (segsOf vs) ∧ vs.getLast hvs ∈ endSet (segsOf vs) := by
  classical
  induction vs with
  | nil => exact (hvs rfl).elim
  | cons u tl ih =>
      match tl with
      | [] => exact (hne rfl).elim
      | v :: rest =>
          rw [segsOf_cons_cons]
          by_cases huv : u = v
          · rw [if_pos huv]
            subst u
            exact ih (List.cons_ne_nil v rest) hne
          · rw [if_neg huv]
            constructor
            · exact ⟨(u, v), List.mem_cons_self, Or.inl rfl⟩
            · by_cases hvlast : v = (v :: rest).getLast (List.cons_ne_nil v rest)
              · exact ⟨(u, v), List.mem_cons_self, Or.inr (by
                  rw [List.getLast_cons (a := u) (List.cons_ne_nil v rest)]
                  exact hvlast.symm)⟩
              · obtain ⟨-, hlast⟩ := ih (List.cons_ne_nil v rest) hvlast
                obtain ⟨A, hA, hxA⟩ := hlast
                exact ⟨A, List.mem_cons_of_mem _ hA, by
                  rw [List.getLast_cons (a := u) (List.cons_ne_nil v rest)]
                  exact hxA⟩
namespace SourceNonboundarySegmentCover
variable {Q : SourceNonboundarySegmentCover P} {J : Piece} {p : Plane}
  {s epsilon : ℝ} {extra : List Plane}
public noncomputable def joinedCrosscutOverlay
    (Q : SourceNonboundarySegmentCover P) (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) (joins : List Piece) : Graph Plane Piece :=
  extendOverlay (Q.crosscutPieces J p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins
public instance joinedCrosscutOverlay_finite
    (Q : SourceNonboundarySegmentCover P) (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) (joins : List Piece) :
    (Q.joinedCrosscutOverlay J p s epsilon extra joins).Finite :=
  extendOverlay_finite _ _ _
theorem joinedCrosscutOverlay_pointSet (Q : SourceNonboundarySegmentCover P)
    (J : Piece) (p : Plane) (s epsilon : ℝ) (extra : List Plane) (joins : List Piece) :
    Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing =
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing ∪ cover joins := by
  exact extendOverlay_pointSet _ _ _
theorem joinedCrosscutOverlay_isDrawing
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    Graph.IsDrawing (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing :=
  extendOverlay_isDrawing (Q.crosscutPieces_nondeg hs hJ) hjoins
theorem crosscutOverlayVertices_subset_joinedCrosscutOverlay
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(Q.crosscutOverlay J p s epsilon extra) ⊆
      V(Q.joinedCrosscutOverlay J p s epsilon extra joins) :=
  attachGraphVertices_subset_extendOverlay (Q.crosscutPieces_nondeg hs hJ) hjoins
theorem crosscutOverlay_isPlaneSubdivisionExtension_joined
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    IsPlaneSubdivisionExtension
      (Q.crosscutOverlay J p s epsilon extra) segmentDrawing
      (Q.joinedCrosscutOverlay J p s epsilon extra joins) segmentDrawing :=
  attachGraph_isPlaneSubdivisionExtension_extendOverlay
    (Q.crosscutPieces_nondeg hs hJ) hjoins
theorem joinedCrosscutOverlay_old_edge_subset
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {A : Piece}, A ∈ E(Q.crosscutOverlay J p s epsilon extra) → ∀ {R : Piece},
      R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (Graph.edgeArc segmentDrawing A \
          V(Q.joinedCrosscutOverlay J p s epsilon extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  exact extendOverlay_edge_subset (Q.crosscutPieces_nondeg hs hJ) hjoins hA hR hmeet
theorem joinedCrosscutOverlay_join_subset
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {R : Piece}, R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (cover joins \ V(Q.joinedCrosscutOverlay J p s epsilon extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ cover joins := by
  intro R hR hmeet
  obtain ⟨z, hzR, hzJoin, hznot⟩ := hmeet
  obtain ⟨A, hA, hzA⟩ := mem_cover_iff.1 hzJoin
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints
        (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
          (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
        (Q.crosscutOverlay J p s epsilon extra).vertexFinset.toList)
      (P₀ := A)
      (List.mem_append_right
        (currentOverlayPieces (Q.crosscutPieces J p s epsilon)
          (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) hA)
      hzA
  have hzR'Arc : z ∈ Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.joinedCrosscutOverlay_isDrawing hs hJ hjoins).unique_edge_at
      hR hR' hznot hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact fun x hx => mem_cover_iff.2 ⟨A, hA, hR'A hx⟩
theorem joinEnds_subset_joinedCrosscutOverlay
    (hs : 0 < s) (hJ : J.Nondeg) {joins : List Piece}
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    endSet joins ⊆ V(Q.joinedCrosscutOverlay J p s epsilon extra joins) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := hx
  change x ∈ V(overlayGraph
    (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
    (attachPoints
      (extendedOverlayPieces (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList) joins)
      (Q.crosscutOverlay J p s epsilon extra).vertexFinset.toList))
  apply overlayGraph_mem_vertexSet_of_mem_cover
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · exact currentOverlayPieces_nondeg (Q.crosscutPieces_nondeg hs hJ) R hR
    · exact hjoins R hR
  · exact attachPoints_endsAreCut _ _ A
      (List.mem_append_right _ hA) x hxA
  · exact mem_cover_iff.2 ⟨A, List.mem_append_right _ hA, by
      rcases hxA with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩
public structure JoinedCrosscutOverlayRelabeling
    (w : Q.CrosscutOverlayRelabeling J p s epsilon extra) (joins : List Piece) where
  name : Piece → γ
  name_inj : InjOn name E(Q.joinedCrosscutOverlay J p s epsilon extra joins)
  name_fresh : ∀ R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins),
    name R ∉ P.str.cells
theorem CrosscutOverlayRelabeling.exists_joinedRelabeling [Infinite γ]
    (w : Q.CrosscutOverlayRelabeling J p s epsilon extra) (joins : List Piece) :
    Nonempty (JoinedCrosscutOverlayRelabeling w joins) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.joinedCrosscutOverlay J p s epsilon extra joins) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩
namespace JoinedCrosscutOverlayRelabeling
variable {joins : List Piece}
  {w : Q.CrosscutOverlayRelabeling J p s epsilon extra}
  (u : JoinedCrosscutOverlayRelabeling w joins)
public abbrev outerGraph (_u : JoinedCrosscutOverlayRelabeling w joins) :
    _root_.Graph Plane γ := P.str.outerGraph.map P.src.pos
public noncomputable abbrev innerGraph : _root_.Graph Plane γ :=
  (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelEdges u.name u.name_inj
public noncomputable def graph : _root_.Graph Plane γ := u.outerGraph.union u.innerGraph
public noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
      u.name segmentDrawing e
theorem compatible : u.outerGraph.Compatible u.innerGraph := by
  apply _root_.Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem disjoint_edgeSet : Disjoint E(u.outerGraph) E(u.innerGraph) := by
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    u.drawing e = P.src.drawing e := by simp [drawing, he]
theorem drawing_of_inner {e : γ} (he : e ∈ E(u.innerGraph)) :
    u.drawing e =
      (Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
        u.name segmentDrawing e := by
  rw [drawing, if_neg]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => u.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
theorem outer_isDrawing : u.outerGraph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply u.drawing_of_outer
  rwa [_root_.Graph.edgeSet_map] at he
theorem inner_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    u.innerGraph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.joinedCrosscutOverlay_isDrawing hs hJ hjoins).relabelEdges u.name_inj)
  intro e he
  exact u.drawing_of_inner he
theorem outer_pointSet :
    _root_.Graph.pointSet u.outerGraph u.drawing = srcOuter := by
  calc
    _root_.Graph.pointSet u.outerGraph u.drawing =
        _root_.Graph.pointSet u.outerGraph P.src.drawing := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval)
        (u.drawing_of_outer (by rwa [_root_.Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq
theorem inner_pointSet :
    _root_.Graph.pointSet u.innerGraph u.drawing =
      _root_.Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins)
        segmentDrawing := by
  calc
    _root_.Graph.pointSet u.innerGraph u.drawing =
        _root_.Graph.pointSet u.innerGraph
          ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
            u.name segmentDrawing) := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval) (u.drawing_of_inner he)
    _ = _root_.Graph.pointSet (Q.joinedCrosscutOverlay J p s epsilon extra joins)
        segmentDrawing := _root_.Graph.pointSet_relabelEdges u.name_inj
theorem graph_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    u.graph.IsDrawing u.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    u.outer_isDrawing (u.inner_isDrawing hs hJ hjoins) u.compatible
  intro x hxOuter hxInner
  rw [u.outer_pointSet] at hxOuter
  rw [u.inner_pointSet, Q.joinedCrosscutOverlay_pointSet] at hxInner
  rcases hxInner with hxOldInner | hxJoin
  · have hxOldOuter : x ∈ _root_.Graph.pointSet w.outerGraph w.drawing := by
      rwa [w.outer_pointSet]
    have hxOldInner' : x ∈ _root_.Graph.pointSet w.innerGraph w.drawing := by
      rwa [w.inner_pointSet]
    have hOldDisjoint : Disjoint E(w.outerGraph) E(w.innerGraph) := by
      rw [Set.disjoint_left, _root_.Graph.edgeSet_map,
        _root_.Graph.edgeSet_relabelEdges]
      intro e heOuter heInner
      obtain ⟨R, hR, hname⟩ := heInner
      rw [← hname] at heOuter
      exact w.name_fresh R hR
        (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))
    have hxOldVertices :=
      Schoenflies.Graph.IsDrawing.common_vertices_of_disjoint_subgraphs
        (w.graph_isDrawing hs hJ hJgeom hwindow)
        (_root_.Graph.left_le_union _ _) w.compatible.right_le_union hOldDisjoint
        hxOldOuter hxOldInner'
    refine ⟨hxOldVertices.1, ?_⟩
    rw [_root_.Graph.vertexSet_relabelEdges] at hxOldVertices ⊢
    exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
      hs hJ hjoins hxOldVertices.2
  · exact ((hjoinsOpen hxJoin).2 hxOuter).elim
theorem graph_finite : u.graph.Finite where
  finite_vertexSet := by
    rw [graph, _root_.Graph.vertexSet_union, outerGraph, _root_.Graph.vertexSet_map,
      _root_.Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union
      (_root_.Graph.finite_vertexSet
        (Q.joinedCrosscutOverlay J p s epsilon extra joins))
  finite_edgeSet := by
    rw [graph, _root_.Graph.edgeSet_union, outerGraph, _root_.Graph.edgeSet_map,
      _root_.Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((_root_.Graph.finite_edgeSet
        (Q.joinedCrosscutOverlay J p s epsilon extra joins)).image u.name)
theorem graph_pointSet :
    _root_.Graph.pointSet u.graph u.drawing =
      _root_.Graph.pointSet w.graph w.drawing ∪ cover joins := by
  rw [graph, _root_.Graph.pointSet_union, u.outer_pointSet, u.inner_pointSet,
    Q.joinedCrosscutOverlay_pointSet]
  calc
    srcOuter ∪
        (_root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
          segmentDrawing ∪ cover joins) =
        (srcOuter ∪
          _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing) ∪
            cover joins := by ac_rfl
    _ = _root_.Graph.pointSet w.graph w.drawing ∪ cover joins := by
      rw [CrosscutOverlayRelabeling.graph, _root_.Graph.pointSet_union,
        w.outer_pointSet, w.inner_pointSet]
theorem oldVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(w.graph) ⊆ V(u.graph) := by
  intro x hx
  rw [CrosscutOverlayRelabeling.graph, _root_.Graph.vertexSet_union] at hx
  rw [graph, _root_.Graph.vertexSet_union]
  rcases hx with hxOuter | hxInner
  · exact Or.inl hxOuter
  · exact Or.inr (by
      rw [_root_.Graph.vertexSet_relabelEdges] at hxInner ⊢
      exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
        hs hJ hjoins hxInner)
theorem old_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩
        (_root_.Graph.edgeArc w.drawing e \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ _root_.Graph.edgeArc w.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hze, hznot⟩ := hmeet
  rcases he with heOuter | heInner
  · have heAbstract : e ∈ E(P.str.outerGraph) := by
      rwa [_root_.Graph.edgeSet_map] at heOuter
    have heNew : e ∈ E(u.graph) := Or.inl heOuter
    have hzeNew : z ∈ _root_.Graph.edgeArc u.drawing e := by
      have hu := u.drawing_of_outer heAbstract
      have hw := w.drawing_of_outer heAbstract
      rw [_root_.Graph.edgeArc, hu]
      rw [_root_.Graph.edgeArc, hw] at hze
      exact hze
    have hef : e = f :=
      (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).unique_edge_at
        heNew hf hznot hzeNew hzf
    subst f
    have hu := u.drawing_of_outer heAbstract
    have hw := w.drawing_of_outer heAbstract
    intro y hy
    rw [_root_.Graph.edgeArc, hu] at hy
    rw [_root_.Graph.edgeArc, hw]
    exact hy
  · obtain ⟨A, hA, rfl⟩ := heInner
    have hAOld : w.name A ∈ E(w.innerGraph) := ⟨A, hA, rfl⟩
    have hOldArc : _root_.Graph.edgeArc w.drawing (w.name A) =
        _root_.Graph.edgeArc segmentDrawing A := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name A) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name A) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (w.drawing_of_inner hAOld)
        _ = _root_.Graph.edgeArc segmentDrawing A :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hA
    rcases hf with hfOuter | hfInner
    · exfalso
      have hzOldOuter : z ∈ _root_.Graph.pointSet w.outerGraph w.drawing := by
        rw [w.outer_pointSet, ← u.outer_pointSet]
        exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
      have hzOldInner : z ∈ _root_.Graph.pointSet w.innerGraph w.drawing :=
        _root_.Graph.edgeArc_subset_pointSet hAOld (hOldArc ▸ hze)
      have hOldDisjoint : Disjoint E(w.outerGraph) E(w.innerGraph) := by
        rw [Set.disjoint_left, _root_.Graph.edgeSet_map,
          _root_.Graph.edgeSet_relabelEdges]
        intro g hgOuter hgInner
        obtain ⟨R, hR, hname⟩ := hgInner
        rw [← hname] at hgOuter
        exact w.name_fresh R hR
          (P.str.mem_cells_of_mem_edgeSet
            (P.str.outerGraph_le.edgeSet_mono hgOuter))
      have hzOldVertex :=
        Schoenflies.Graph.IsDrawing.common_vertices_of_disjoint_subgraphs
          (w.graph_isDrawing hs hJ hJgeom hwindow)
          (_root_.Graph.left_le_union _ _) w.compatible.right_le_union hOldDisjoint
          hzOldOuter hzOldInner |>.2
      apply hznot
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by
        rw [_root_.Graph.vertexSet_relabelEdges] at hzOldVertex ⊢
        exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
          hs hJ hjoins hzOldVertex)
    · obtain ⟨R, hR, rfl⟩ := hfInner
      have hRNew : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
      have hNewArc : _root_.Graph.edgeArc u.drawing (u.name R) =
          _root_.Graph.edgeArc segmentDrawing R := by
        calc
          _root_.Graph.edgeArc u.drawing (u.name R) =
              _root_.Graph.edgeArc
                ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                  u.name segmentDrawing) (u.name R) := by
            simpa only [_root_.Graph.edgeArc] using congrArg
              (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRNew)
          _ = _root_.Graph.edgeArc segmentDrawing R :=
            _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
      rw [hNewArc, hOldArc]
      apply Q.joinedCrosscutOverlay_old_edge_subset hs hJ hjoins hA hR
      refine ⟨z, hNewArc ▸ hzf, hOldArc ▸ hze, ?_⟩
      intro hzLocal
      apply hznot
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])
theorem oldGraph_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension w.graph w.drawing u.graph u.drawing where
  finite := u.graph_finite
  oldIsDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  isDrawing := u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen
  vertexSet_subset := u.oldVertices_subset_graph hs hJ hjoins
  pointSet_subset := by
    rw [u.graph_pointSet]
    exact subset_union_left
  edge_subset := by
    intro e he f hf hmeet
    exact u.old_edge_subset hs hJ hJgeom hwindow hjoins hjoinsOpen he hf hmeet
theorem oldTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected) :
    (_root_.Graph.traceGraph u.graph u.drawing
      (_root_.Graph.pointSet w.graph w.drawing)).IsTwoConnected :=
  (u.oldGraph_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
    |>.trace_isTwoConnected htwo
theorem joinEnds_subset_graph (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg) :
    endSet joins ⊆ V(u.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.joinEnds_subset_joinedCrosscutOverlay hs hJ hjoins hx)
theorem joins_subset_graph :
    cover joins ⊆ _root_.Graph.pointSet u.graph u.drawing := by
  rw [u.graph_pointSet]
  exact subset_union_right
theorem graph_join_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩ (cover joins \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ cover joins := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzJoin, hznot⟩ := hmeet
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← u.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hjoinsOpen hzJoin).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hRInner : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
    have hArc : _root_.Graph.edgeArc u.drawing (u.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc u.drawing (u.name R) =
            _root_.Graph.edgeArc
              ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                u.name segmentDrawing) (u.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRInner)
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
    rw [hArc]
    apply Q.joinedCrosscutOverlay_join_subset hs hJ hjoins hR
    refine ⟨z, hArc ▸ hzf, hzJoin, ?_⟩
    intro hzLocal
    apply hznot
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])
theorem joinTrace_pointSet (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet
      (_root_.Graph.traceGraph u.graph u.drawing (cover joins)) u.drawing = cover joins :=
  _root_.Graph.pointSet_traceGraph_eq
    (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen)
    _ u.joins_subset_graph (by
      intro f hf hmeet
      exact u.graph_join_subset hs hJ hjoins hjoinsOpen hf hmeet)
theorem exists_join_trace (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hArc : IsArcBetween (cover joins) x y) :
    ∃ D : List γ, u.graph.IsPath x D y ∧
      _root_.Graph.edgesCover u.drawing D = cover joins := by
  let T := _root_.Graph.traceGraph u.graph u.drawing (cover joins)
  have hTle : T ≤ u.graph := _root_.Graph.traceGraph_le _
  letI : u.graph.Finite := u.graph_finite
  letI : T.Finite := _root_.Graph.Finite.of_le hTle
  have hpoint : _root_.Graph.pointSet T u.drawing = cover joins :=
    u.joinTrace_pointSet hs hJ hJgeom hwindow hjoins hjoinsOpen
  have hxGraph : x ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hxEnd
  have hyGraph : y ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hyEnd
  have hxT : x ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hxGraph, hArc.left_mem⟩
  have hyT : y ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hyGraph, hArc.right_mem⟩
  have hTconn : T.Connected := _root_.Graph.connected_of_isPreconnected_pointSet
    ((u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).mono hTle)
    (hpoint.symm ▸ hArc.isArc.isConnected.isPreconnected) ⟨x, hxT⟩
  obtain ⟨D, hD⟩ := (hTconn.reaches hxT hyT).exists_isPath
  have hDGraph : u.graph.IsPath x D y := hD.mono hTle
  have hPathArc : IsArcBetween (_root_.Graph.edgesCover u.drawing D) x y :=
    (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen).path_isArcBetween
      hDGraph (hDGraph.ne_nil hxy)
  have hcoverSub : _root_.Graph.edgesCover u.drawing D ⊆ cover joins := by
    rw [← hpoint]
    exact _root_.Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDGraph,
    hPathArc.eq_of_subset_arc hArc hArc hcoverSub Set.Subset.rfl⟩
theorem graph_isTwoConnected_of_join (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (hOldTwo : w.graph.IsTwoConnected)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hxOld : x ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hyOld : y ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hArc : IsArcBetween (cover joins) x y) :
    u.graph.IsTwoConnected := by
  obtain ⟨D, hD, hcover⟩ :=
    u.exists_join_trace hs hJ hJgeom hwindow hjoins hjoinsOpen
      hxy hxEnd hyEnd hArc
  let T := _root_.Graph.traceGraph u.graph u.drawing
    (_root_.Graph.pointSet w.graph w.drawing)
  let C := u.graph.pathGraphOf x D
  have hT2 : T.IsTwoConnected :=
    u.oldTrace_isTwoConnected hs hJ hJgeom hwindow hjoins hjoinsOpen hOldTwo
  have hxGraph : x ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hxEnd
  have hyGraph : y ∈ V(u.graph) := u.joinEnds_subset_graph hs hJ hjoins hyEnd
  have hxT : x ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hxGraph, hxOld⟩
  have hyT : y ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hyGraph, hyOld⟩
  have hTC : T.Compatible C :=
    _root_.Graph.Compatible.of_le_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk)
  have hUnion2 : (T.union C).IsTwoConnected :=
    hT2.ear hTC hD.isPathGraph_pathGraphOf hxy hxT hyT
  apply hUnion2.of_le_of_vertexSet_subset
    (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk))
  intro z hz
  rw [_root_.Graph.vertexSet_union]
  have hzPoint : z ∈ _root_.Graph.pointSet u.graph u.drawing :=
    _root_.Graph.vertexSet_subset_pointSet hz
  rw [u.graph_pointSet] at hzPoint
  rcases hzPoint with hzOld | hzJoin
  · exact Or.inl (by
      rw [_root_.Graph.traceGraph_vertexSet]
      exact ⟨hz, hzOld⟩)
  · exact Or.inr (by
      rw [_root_.Graph.pathGraphOf_vertexSet]
      apply (u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen)
        |>.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hz
      rw [hcover]
      exact hzJoin)
theorem source_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing u.graph u.drawing :=
  (w.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trans
    (u.oldGraph_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
theorem graph_pointSet_subset (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet u.graph u.drawing ⊆ srcDom := by
  rw [u.graph_pointSet]
  exact Set.union_subset (w.graph_pointSet_subset hs hJgeom hwindow)
    (hjoinsOpen.trans sdiff_subset)
theorem joinedInner_edge_source {R : Piece}
    (hR : R ∈ E(Q.joinedCrosscutOverlay J p s epsilon extra joins)) :
    (∃ A ∈ E(Q.crosscutOverlay J p s epsilon extra), R.seg ⊆ A.seg) ∨
      ∃ A ∈ joins, R.seg ⊆ A.seg := by
  exact extendOverlay_edge_source hR
theorem graph_edge_dichotomy (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(u.graph) → _root_.Graph.edgeArc u.drawing e ⊆ srcOuter ∨
      (IsPolygonal (_root_.Graph.edgeArc u.drawing e) ∧
        _root_.Graph.edgeArc u.drawing e \ V(u.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← u.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hRInner : u.name R ∈ E(u.innerGraph) := ⟨R, hR, rfl⟩
    have hArc : _root_.Graph.edgeArc u.drawing (u.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc u.drawing (u.name R) =
            _root_.Graph.edgeArc
              ((Q.joinedCrosscutOverlay J p s epsilon extra joins).relabelDrawing
                u.name segmentDrawing) (u.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) (u.drawing_of_inner hRInner)
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing u.name_inj hR
    rw [hArc]
    refine Or.inr ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
    intro x hx
    have hxSeg : x ∈ R.seg := by
      rw [← edgeArc_segmentDrawing]
      exact hx.1
    rcases joinedInner_edge_source (Q := Q) hR with hOld | hJoin
    · obtain ⟨A, hA, hRA⟩ := hOld
      obtain ⟨-, hAopen⟩ :=
        Q.crosscutOverlay_edge_dichotomy hs hJ hJgeom hwindow extra hA
      apply hAopen
      refine ⟨by
        rw [edgeArc_segmentDrawing]
        exact hRA hxSeg, ?_⟩
      intro hxOldVertex
      apply hx.2
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by
        rw [_root_.Graph.vertexSet_relabelEdges]
        exact Q.crosscutOverlayVertices_subset_joinedCrosscutOverlay
          hs hJ hjoins hxOldVertex)
    · obtain ⟨A, hA, hRA⟩ := hJoin
      exact hjoinsOpen (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩)
theorem graph_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(u.graph) →
      (_root_.Graph.edgeArc u.drawing f ∩ (P.src.cell e \ V(u.graph))).Nonempty →
      _root_.Graph.edgeArc u.drawing f ⊆ _root_.Graph.edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznot⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have heSrc : e ∈ E(P.src.graph) := by rwa [P.src.edgeSet_graph]
  apply (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen).edge_subset
    heSrc hf
  refine ⟨z, hzf, ?_, hznot⟩
  rw [P.src.cell_edge hab] at hzCell
  exact hzCell.1
theorem graph_isConnected_diff_of_join (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg)
    {x y : Plane} (hxJ : x ∈ J.interior)
    (hySource : y ∈ P.src.skeletonSet \ srcOuter)
    (hArc : IsArcBetween (cover joins) x y) :
    IsConnected (_root_.Graph.pointSet u.graph u.drawing \ srcOuter) := by
  let Sset := P.src.skeletonSet \ srcOuter
  let Jset := J.seg \ srcOuter
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJinteriorConn : IsConnected J.interior :=
    (convex_openSegment J.1 J.2).isConnected
      ⟨midpoint ℝ J.1 J.2, midpoint_mem_openSegment J.1 J.2⟩
  have hJconn : IsConnected Jset := by
    apply hJinteriorConn.subset_closure
    · intro z hz
      exact ⟨openSegment_subset_segment ℝ _ _ hz, (hJgeom.interior_subset hz).2⟩
    · change J.seg \ srcOuter ⊆ closure (openSegment ℝ J.1 J.2)
      rw [closure_openSegment]
      exact sdiff_subset
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro z hzK hzOuter
    have hzCover : z ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzK
    have hzWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hzCover
    exact (hwindow hzWindow).2 hzOuter
  have hcarrier : _root_.Graph.pointSet u.graph u.drawing \ srcOuter =
      ((Sset ∪ Jset) ∪ Kset) ∪ cover joins := by
    ext z
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_union,
      Set.mem_sdiff, Set.mem_sdiff]
    constructor
    · rintro ⟨hzGraph, hzNotOuter⟩
      rw [u.graph_pointSet, w.graph_pointSet] at hzGraph
      rcases hzGraph with hzOld | hzJoin
      · rcases hzOld with hzOuter | hzRest
        · exact (hzNotOuter hzOuter).elim
        · rcases hzRest with hzCoreJ | hzGrid
          · rcases hzCoreJ with hzCore | hzJ
            · exact Or.inl (Or.inl (Or.inl ⟨by
                rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
                exact Or.inl hzCore, hzNotOuter⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hzJ, hzNotOuter⟩))
          · exact Or.inl (Or.inr (by
              simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzGrid))
      · exact Or.inr hzJoin
    · rintro (⟨⟨⟨hzSource, hzNotOuter⟩ | ⟨hzJ, hzNotOuter⟩⟩ | hzK⟩ | hzJoin)
      · refine ⟨?_, hzNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hzSource
        rw [u.graph_pointSet, w.graph_pointSet]
        rcases hzSource with hzCore | hzOuter
        · exact Or.inl (Or.inr (Or.inl (Or.inl hzCore)))
        · exact Or.inl (Or.inl hzOuter)
      · exact ⟨by
          rw [u.graph_pointSet, w.graph_pointSet]
          exact Or.inl (Or.inr (Or.inl (Or.inr hzJ))), hzNotOuter⟩
      · exact ⟨by
          rw [u.graph_pointSet, w.graph_pointSet]
          exact Or.inl (Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hzK))), hKmiss hzK⟩
      · exact ⟨by rw [u.graph_pointSet]; exact Or.inr hzJoin,
          (hjoinsOpen hzJoin).2⟩
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  have hA1J : A.1 ∈ Jset :=
    ⟨hAJ (left_mem_segment ℝ _ _), hKmiss hA1K⟩
  have hJK : IsConnected (Jset ∪ Kset) :=
    IsConnected.union ⟨A.1, hA1J, hA1K⟩ hJconn hKconn
  have hJoinConn : IsConnected (cover joins) := hArc.isArc.isConnected
  have hSourceJoin : IsConnected (Sset ∪ cover joins) :=
    IsConnected.union ⟨y, hySource, hArc.right_mem⟩ hsource hJoinConn
  have hxJset : x ∈ Jset :=
    ⟨openSegment_subset_segment ℝ _ _ hxJ, (hJgeom.interior_subset hxJ).2⟩
  have hAll : IsConnected ((Sset ∪ cover joins) ∪ (Jset ∪ Kset)) :=
    IsConnected.union ⟨x, Or.inr hArc.left_mem, Or.inl hxJset⟩ hSourceJoin hJK
  rw [hcarrier]
  convert hAll using 1
  ac_rfl
theorem isSourceExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hjoins : ∀ R ∈ joins, R.Nondeg)
    (hjoinsOpen : cover joins ⊆ srcDom \ srcOuter)
    (hOldTwo : w.graph.IsTwoConnected)
    {x y : Plane} (hxy : x ≠ y) (hxEnd : x ∈ endSet joins)
    (hyEnd : y ∈ endSet joins) (hxOld : x ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hyOld : y ∈ _root_.Graph.pointSet w.graph w.drawing)
    (hArc : IsArcBetween (cover joins) x y)
    (hconnected : IsConnected
      (_root_.Graph.pointSet u.graph u.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom u.graph u.drawing where
  finite := u.graph_finite
  isDrawing := u.graph_isDrawing hs hJ hJgeom hwindow hjoins hjoinsOpen
  isTwoConnected := u.graph_isTwoConnected_of_join hs hJ hJgeom hwindow
    hjoins hjoinsOpen hOldTwo hxy hxEnd hyEnd hxOld hyOld hArc
  vertexSet_subset :=
    (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
      |>.vertexSet_subset
  skeletonSet_subset :=
    (u.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow hjoins hjoinsOpen)
      |>.pointSet_subset
  edge_subset := by
    intro e he f hf hmeet
    exact u.graph_edge_subset hs hJ hJgeom hwindow hjoins hjoinsOpen he hf hmeet
  pointSet_subset := u.graph_pointSet_subset hs hJgeom hwindow hjoinsOpen
  edge_dichotomy := by
    intro e he
    exact u.graph_edge_dichotomy hs hJ hJgeom hwindow hjoins hjoinsOpen he
  isConnected := hconnected
end JoinedCrosscutOverlayRelabeling
end SourceNonboundarySegmentCover
public structure JoinedLocalGridSourceExtensionData
    {F : γ} {A : Piece} (r : RefinedSourceFaceCrosscutData P F A)
    (p : Plane) (s epsilon : ℝ) where
  oldOverlay : RefinedCrosscutOverlayData r p s epsilon
  joins : List Piece
  joinedRelabeling :
    SourceNonboundarySegmentCover.JoinedCrosscutOverlayRelabeling
      oldOverlay.relabeling joins
  isSourceExtension :
    IsSourceExtension r.subdivision.pair.src srcOuter srcDom
      joinedRelabeling.graph joinedRelabeling.drawing
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet joinedRelabeling.graph joinedRelabeling.drawing
theorem RefinedCrosscutOverlayData.exists_joinedLocalGridSourceExtensionData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    {r : RefinedSourceFaceCrosscutData P F A}
    (o : RefinedCrosscutOverlayData r p s epsilon)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hopen : IsOpen (srcDom \ srcOuter))
    (hconn : IsPreconnected (srcDom \ srcOuter))
    (hsource : IsConnected r.subdivision.pair.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (JoinedLocalGridSourceExtensionData r p s epsilon) := by
  let d := r.crosscutData
  let x : Plane := midpoint ℝ d.crosscut.1 d.crosscut.2
  have hxJ : x ∈ d.crosscut.interior := midpoint_mem_openSegment _ _
  have hxOpen : x ∈ srcDom \ srcOuter := r.geometry.interior_subset hxJ
  obtain ⟨y, hyNonboundary⟩ := hsource.nonempty
  have hySource : y ∈ r.subdivision.pair.src.skeletonSet \ srcOuter := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hyNonboundary
  have hyOpen : y ∈ srcDom \ srcOuter :=
    ⟨r.subdivision.pair.src_isWeaklyAdmissible.skeletonSet_subset hySource.1,
      hySource.2⟩
  have hxy : x ≠ y := by
    intro hxy
    have hxFace : x ∈ P.src.cell F := r.crosscutData.interior_subset_face hxJ
    have hyOldSource : y ∈ P.src.skeletonSet := by
      rw [← r.subdivision.skeletonSet_eq]
      exact hySource.1
    exact Set.disjoint_left.1
      (P.src.disjoint_cell_skeletonSet P.src_isCellDecomposition
        r.crosscutData.face_mem) hxFace (hxy ▸ hyOldSource)
  obtain ⟨vs, hvs, hhead, hlast, hpolyOpen, hpolyArc⟩ :=
    exists_simple_poly_of_isPreconnected hopen hconn hxOpen hyOpen hxy
  let joins := segsOf vs
  have hxPoly : x ∈ poly vs := hpolyArc.left_mem
  have hyPoly : y ∈ poly vs := hpolyArc.right_mem
  have hcover : Schoenflies.cover joins = poly vs :=
    cover_segsOf_eq hxPoly hyPoly hxy
  have hjoins : ∀ R ∈ joins, R.Nondeg := segsOf_nondeg vs
  have hjoinsOpen : Schoenflies.cover joins ⊆ srcDom \ srcOuter := by
    rw [hcover]
    exact hpolyOpen
  have hjoinArc : IsArcBetween (Schoenflies.cover joins) x y := by
    rw [hcover]
    exact hpolyArc
  have hHeadLastNe : vs.head hvs ≠ vs.getLast hvs := by
    rw [hhead, hlast]
    exact hxy
  obtain ⟨hheadEnd, hlastEnd⟩ :=
    head_getLast_mem_endSet_segsOf hvs hHeadLastNe
  have hxEnd : x ∈ endSet joins := by
    rw [← hhead]
    exact hheadEnd
  have hyEnd : y ∈ endSet joins := by
    rw [← hlast]
    exact hlastEnd
  obtain ⟨u⟩ := o.relabeling.exists_joinedRelabeling joins
  have hxOld : x ∈ _root_.Graph.pointSet o.relabeling.graph o.relabeling.drawing := by
    rw [o.relabeling.graph_pointSet]
    exact Or.inr (Or.inl (Or.inr
      (openSegment_subset_segment ℝ _ _ hxJ)))
  have hyOld : y ∈ _root_.Graph.pointSet o.relabeling.graph o.relabeling.drawing :=
    o.relabeling.sourceSkeleton_subset_graph hySource.1
  have hsource' : IsConnected
      (r.subdivision.pair.src.skeletonSet \ srcOuter) := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hsource
  have hconnected : IsConnected
      (_root_.Graph.pointSet u.graph u.drawing \ srcOuter) :=
    u.graph_isConnected_diff_of_join hs r.geometry hwindow hsource'
      hjoinsOpen hA r.crosscutData.grid_subset hxJ hySource hjoinArc
  exact ⟨{
    oldOverlay := o
    joins := joins
    joinedRelabeling := u
    isSourceExtension :=
      u.isSourceExtension hs r.crosscutData.nondeg r.geometry hwindow
        hjoins hjoinsOpen o.isTwoConnected hxy hxEnd hyEnd hxOld hyOld
        hjoinArc hconnected
    localGrid_subset := o.localGrid_subset.trans (by
      rw [u.graph_pointSet]
      exact subset_union_left)
  }⟩
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hopen : IsOpen (srcDom \ srcOuter))
    (hconn : IsPreconnected (srcDom \ srcOuter))
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  obtain ⟨⟨r, o⟩⟩ := P.exists_refinedCrosscutOverlayData
    hF hFbdd hab hAline hy hs hwindow hA
  have hrsource : IsConnected r.subdivision.pair.src.nonboundary := by
    rw [r.subdivision.pair.src_nonboundary_eq, r.subdivision.skeletonSet_eq,
      ← P.src_nonboundary_eq]
    exact hsource
  obtain ⟨j⟩ := o.exists_joinedLocalGridSourceExtensionData
    hs hwindow hopen hconn hrsource hA
  exact ⟨⟨r, j⟩⟩
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  apply P.exists_joinedLocalGridSourceExtensionData hF hFbdd hab hAline hy
    hs hwindow
  · rw [union_inside_sdiff]
    exact hC.isOpen_inside
  · rw [union_inside_sdiff]
    exact hC.isConnected_inside.isPreconnected
  · exact hsource
  · exact hA
theorem gridHEdge_interior_snd {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane}
    (hz : z ∈ (gridHEdge xc yc i j).interior) : z 1 = yc j := by
  change z ∈ openSegment ℝ (gridPt xc yc i j) (gridPt xc yc (i + 1) j) at hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp [AffineMap.lineMap_apply, gridPt]
theorem localGrid_horizontal_extremes_interior_disjoint
    {p : Plane} {s : ℝ} {k : ℕ} (hs : 0 < s) (hk : 1 ≤ k) :
    Disjoint
      (gridHEdge (localGridX p s k) (localGridY p s k) 0 0).interior
      (gridHEdge (localGridX p s k) (localGridY p s k) 0 k).interior := by
  rw [Set.disjoint_left]
  intro z hzBottom hzTop
  have hzBottomCoord := gridHEdge_interior_snd hzBottom
  have hzTopCoord := gridHEdge_interior_snd hzTop
  have hrows : localGridY p s k 0 ≠ localGridY p s k k :=
    ne_of_lt ((localGridY_strictMono hs hk) (by omega))
  exact hrows (hzBottomCoord.symm.trans hzTopCoord)
theorem GeneratedPair.exists_localGridEdge_interior_disjoint_of_common_subsingleton
    {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton) :
    ∃ A ∈ E(localGrid p s (localGridCount s epsilon)),
      Disjoint A.interior P.src.skeletonSet := by
  classical
  let k := localGridCount s epsilon
  let A₀ := gridHEdge (localGridX p s k) (localGridY p s k) 0 0
  let A₁ := gridHEdge (localGridX p s k) (localGridY p s k) 0 k
  have hk : 1 ≤ k := one_le_localGridCount s epsilon
  have hA₀List : A₀ ∈ localGridEdges p s k := by
    change A₀ ∈ gridEdges (localGridX p s k) (localGridY p s k) k k
    exact gridHEdge_mem_gridEdges (by omega) (Nat.zero_le k) hk
  have hA₁List : A₁ ∈ localGridEdges p s k := by
    change A₁ ∈ gridEdges (localGridX p s k) (localGridY p s k) k k
    exact gridHEdge_mem_gridEdges (by omega) (le_refl k) hk
  have hA₀ : A₀ ∈ E(localGrid p s k) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA₀List
  have hA₁ : A₁ ∈ E(localGrid p s k) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA₁List
  by_cases hdisj₀ : Disjoint A₀.interior P.src.skeletonSet
  · exact ⟨A₀, hA₀, hdisj₀⟩
  · have hdisj₁ : Disjoint A₁.interior P.src.skeletonSet := by
      by_contra hnot
      rw [Set.disjoint_left] at hdisj₀ hnot
      push Not at hdisj₀ hnot
      obtain ⟨z₀, hz₀Int, hz₀Source⟩ := hdisj₀
      obtain ⟨z₁, hz₁Int, hz₁Source⟩ := hnot
      have hz₀Grid : z₀ ∈ _root_.Graph.pointSet (localGrid p s k) segmentDrawing := by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact mem_cover_iff.2 ⟨A₀, hA₀List,
          openSegment_subset_segment ℝ _ _ hz₀Int⟩
      have hz₁Grid : z₁ ∈ _root_.Graph.pointSet (localGrid p s k) segmentDrawing := by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact mem_cover_iff.2 ⟨A₁, hA₁List,
          openSegment_subset_segment ℝ _ _ hz₁Int⟩
      have hzEq : z₀ = z₁ :=
        hcommon ⟨hz₀Source, hz₀Grid⟩ ⟨hz₁Source, hz₁Grid⟩
      exact Set.disjoint_left.1
        (localGrid_horizontal_extremes_interior_disjoint hs hk)
        hz₀Int (hzEq ▸ hz₁Int)
    exact ⟨A₁, hA₁, hdisj₁⟩
theorem GeneratedPair.exists_localGridSourceExtensionData_of_common_not_subsingleton
    [Infinite γ] {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    (hcommon : ¬(P.src.skeletonSet ∩
      _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing).Subsingleton) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hcommon
  obtain ⟨Q⟩ := P.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_localOverlayRelabeling p s epsilon [a, b]
  have commonVertex : ∀ {x : Plane}, x ∈ [a, b] →
      x ∈ P.src.skeletonSet →
      x ∈ _root_.Graph.pointSet
        (localGrid p s (localGridCount s epsilon)) segmentDrawing →
      x ∈ V(w.graph) := by
    intro x hxList hxSource hxGrid
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [localGrid_eq, pieceListGraph_pointSet] using hxGrid
    have hxWindow : x ∈ Plane.closedSquare p s :=
      SourceNonboundarySegmentCover.cover_localGridEdges_subset_closedSquare hs
        (one_le_localGridCount s epsilon) hxCover
    have hxNotOuter : x ∉ srcOuter := (hwindow hxWindow).2
    have hxCore : x ∈
        _root_.Graph.pointSet P.sourceNonboundaryGraph P.src.drawing := by
      rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
      exact hxSource.resolve_right hxNotOuter
    change x ∈ V(w.outerGraph.union w.innerGraph)
    rw [_root_.Graph.vertexSet_union]
    refine Or.inr ?_
    rw [_root_.Graph.vertexSet_relabelEdges]
    change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
      (attachPoints (Q.localPieces p s epsilon)
        ([a, b] ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
    apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
    · exact mem_attachPoints_of_mem (List.mem_append_left _ hxList)
    · change x ∈ cover (Q.pieces ++
        localGridEdges p s (localGridCount s epsilon))
      rw [cover_append, Q.cover_eq]
      exact Or.inl hxCore
  have haV : a ∈ V(w.graph) := commonVertex (by simp) ha.1 ha.2
  have hbV : b ∈ V(w.graph) := commonVertex (by simp) hb.1 hb.2
  exact ⟨{
    graph := w.graph
    drawing := w.drawing
    isSourceExtension :=
      w.isSourceExtension_of_source_connected_two_common hs hwindow hsource
        hab haV hbV ha.1 hb.1 ha.2 hb.2
    localGrid_subset := w.localGrid_subset_graph
  }⟩
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_of_disjoint_edge
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hdisj : Disjoint A.interior P.src.skeletonSet) :
    Nonempty (Σ F : γ, Σ r : RefinedSourceFaceCrosscutData P F A,
      JoinedLocalGridSourceExtensionData r p s epsilon) := by
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hAne : A.Nondeg :=
    localGridEdges_nondeg hs (one_le_localGridCount s epsilon) A hAList
  have hADom : A.interior ⊆ C ∪ inside C := by
    intro z hz
    exact (hwindow (SourceNonboundarySegmentCover.cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, openSegment_subset_segment ℝ _ _ hz⟩))).1
  obtain ⟨F, hF, hAF, -⟩ :=
    P.src_isCellDecomposition.exists_unique_face_subset_cell
      (P.src_isCellDecomposition.cellsAbsorb P.src_isFaceJordan)
      (convex_openSegment A.1 A.2).isPreconnected
      ⟨midpoint ℝ A.1 A.2, midpoint_mem_openSegment A.1 A.2⟩
      hADom hdisj
  have hAline : A.interior ⊆ Plane.line A.1 A.2 ∩ P.src.cell F := by
    intro z hz
    refine ⟨?_, hAF hz⟩
    change z ∈ openSegment ℝ A.1 A.2 at hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact Plane.lineMap_mem_line A.1 A.2 t
  obtain ⟨⟨r, j⟩⟩ := P.exists_joinedLocalGridSourceExtensionData_inside
    hC hF (P.src_isFaceJordan.isBounded hF) hAne hAline
      (midpoint_mem_openSegment A.1 A.2) hs hwindow hsource hA
  exact ⟨⟨F, r, j⟩⟩
theorem GeneratedPair.exists_joinedLocalGridSourceExtensionData_of_common_subsingleton
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary)
    (hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton) :
    Nonempty (Σ F : γ, Σ A : Piece,
      Σ r : RefinedSourceFaceCrosscutData P F A,
        JoinedLocalGridSourceExtensionData r p s epsilon) := by
  obtain ⟨A, hA, hdisj⟩ :=
    P.exists_localGridEdge_interior_disjoint_of_common_subsingleton hs hcommon
  obtain ⟨⟨F, r, j⟩⟩ :=
    P.exists_joinedLocalGridSourceExtensionData_of_disjoint_edge
      hC hs hwindow hsource hA hdisj
  exact ⟨⟨F, A, r, j⟩⟩
theorem GeneratedPair.exists_localGridSourceExtensionData_cases
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) ∨
      Nonempty (Σ F : γ, Σ A : Piece,
        Σ r : RefinedSourceFaceCrosscutData P F A,
          JoinedLocalGridSourceExtensionData r p s epsilon) := by
  classical
  by_cases hcommon :
      (P.src.skeletonSet ∩
        _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
          segmentDrawing).Subsingleton
  · exact Or.inr
      (P.exists_joinedLocalGridSourceExtensionData_of_common_subsingleton
        hC hs hwindow hsource hcommon)
  · exact Or.inl
      (P.exists_localGridSourceExtensionData_of_common_not_subsingleton
        hs hwindow hsource hcommon)
namespace GeneratedPair.SubdivideSetData
theorem stageTransition {s : Set Plane} (r : GeneratedPair.SubdivideSetData P s) :
    StageTransition r.pair P r.parent where
  refines_src := r.refines_src
  refines_tgt := r.refines_tgt
  sourceSkeletonSet_subset := by
    rw [r.skeletonSet_eq]
  homeo_eqOn := r.homeo_eqOn
end GeneratedPair.SubdivideSetData
public structure LocalGridForwardStageData {C : Set Plane}
    (P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom)
    (p : Plane) (s epsilon : ℝ) where
  pair : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom
  parent : γ → γ
  transition : StageTransition pair P parent
  src_isAdmissible : pair.src.IsAdmissible C (C ∪ inside C)
  tgt_isAdmissible : pair.tgt.IsAdmissible tgtOuter tgtDom
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      pair.src.skeletonSet
theorem GeneratedPair.exists_localGridForwardStageData
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) tgtOuter tgtDom}
    {p : Plane} {s epsilon : ℝ}
    (hC : IsSeparating C)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridForwardStageData P p s epsilon) := by
  rcases P.exists_localGridSourceExtensionData_cases hC hs hwindow hsource with
    hdirect | hrefined
  · obtain ⟨d⟩ := hdirect
    obtain ⟨T, par, hT⟩ :=
      finite_transfer_toward_square d.isSourceExtension
    exact ⟨{
      pair := T
      parent := par
      transition := hT.stageTransition
      src_isAdmissible := hT.src_isAdmissible
      tgt_isAdmissible := hT.tgt_isAdmissible
      localGrid_subset := by
        rw [hT.skeletonSet_eq]
        exact d.localGrid_subset
    }⟩
  · obtain ⟨⟨F, A, r, j⟩⟩ := hrefined
    obtain ⟨T, par, hT⟩ :=
      finite_transfer_toward_square j.isSourceExtension
    exact ⟨{
      pair := T
      parent := r.subdivision.parent ∘ par
      transition := hT.stageTransition.trans r.subdivision.stageTransition
      src_isAdmissible := hT.src_isAdmissible
      tgt_isAdmissible := hT.tgt_isAdmissible
      localGrid_subset := by
        rw [hT.skeletonSet_eq]
        exact j.localGrid_subset
    }⟩
end Schoenflies
end


-- === MOD: Schoenflies.LimitMap ===
section
open Set Metric Bornology Filter
open scoped Graph
namespace Schoenflies
namespace CellStructure
variable {γ : Type*} {S : CellStructure γ}
theorem outerCells_subset_cells : S.outerCells ⊆ S.cells := by
  rintro κ (hv | he)
  · exact S.mem_cells_of_mem_vertexSet (S.outerGraph_le.vertexSet_mono hv)
  · exact S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono he)
theorem mem_faces_of_notMem_skel {σ : γ} (hσ : σ ∈ S.cells) (h : σ ∉ V(S.skel) ∪ E(S.skel)) :
    σ ∈ S.faces := by
  rcases hσ with hσ | hσ
  · exact absurd hσ h
  · exact hσ
theorem mem_skel_of_sub_face (hS : S.CombInvariants) {σ F : γ}
    (hσ : σ ∈ S.cells) (hsub : S.sub σ F) (hne : σ ≠ F) : σ ∈ V(S.skel) ∪ E(S.skel) := by
  rcases hσ with hσ | hσ
  · exact hσ
  · exact absurd (hS.face_maximal hσ hsub).symm hne
theorem notMem_outerCells_of_mem_faces {F : γ} (hF : F ∈ S.faces) : F ∉ S.outerCells := by
  rintro (hv | he)
  · exact S.faces_ne_vertexSet hF (S.outerGraph_le.vertexSet_mono hv) rfl
  · exact S.faces_ne_edgeSet hF (S.outerGraph_le.edgeSet_mono he) rfl
theorem notMem_outerCells_of_nonboundary_edge {f : γ} (hf : f ∈ E(S.skel))
    (h : f ∉ E(S.outerGraph)) : f ∉ S.outerCells := by
  rintro (hv | he)
  · exact S.vertexSet_ne_edgeSet (S.outerGraph_le.vertexSet_mono hv) hf rfl
  · exact h he
namespace Realization
variable (R : S.Realization)
theorem pointSet_map_eq_iUnion_cell {H : Graph γ γ} (hH : H ≤ S.skel) :
    Graph.pointSet (H.map R.pos) R.drawing = ⋃ κ ∈ V(H) ∪ E(H), R.cell κ := by
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.iUnion₂_subset fun κ hκ => ?_)
  · rcases hz with hz | hz
    ·
      rw [Graph.vertexSet_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact Set.mem_biUnion (Or.inl hv)
        (by rw [R.cell_vertex (hH.vertexSet_mono hv)]; rfl)
    ·
      rw [Graph.edgeSet_map] at hz
      obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      by_cases hend : z ∈ ({R.pos a, R.pos b} : Set Plane)
      · rcases hend with rfl | rfl
        · exact Set.mem_biUnion (Or.inl hl.left_mem)
            (by rw [R.cell_vertex (hH.vertexSet_mono hl.left_mem)]; rfl)
        · exact Set.mem_biUnion (Or.inl hl.right_mem)
            (by rw [R.cell_vertex (hH.vertexSet_mono hl.right_mem)]; rfl)
      · exact Set.mem_biUnion (Or.inr he) (by rw [R.cell_edge (hl.mono hH)]; exact ⟨hze, hend⟩)
  · rcases hκ with hv | he
    · rw [R.cell_vertex (hH.vertexSet_mono hv)]
      exact Set.singleton_subset_iff.2 (Graph.vertexSet_subset_pointSet
        (by rw [Graph.vertexSet_map]; exact ⟨κ, hv, rfl⟩))
    · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
      rw [R.cell_edge (hl.mono hH)]
      exact Set.Subset.trans Set.sdiff_subset
        (Graph.edgeArc_subset_pointSet (by rw [Graph.edgeSet_map]; exact he))
theorem skeletonSet_eq_iUnion_cell :
    R.skeletonSet = ⋃ κ ∈ V(S.skel) ∪ E(S.skel), R.cell κ :=
  R.pointSet_map_eq_iUnion_cell le_rfl
theorem outerSet_eq_iUnion_cell : R.outerSet = ⋃ κ ∈ S.outerCells, R.cell κ :=
  R.pointSet_map_eq_iUnion_cell S.outerGraph_le
variable {R}
theorem cell_subset_outerSet {κ : γ} (hκ : κ ∈ S.outerCells) : R.cell κ ⊆ R.outerSet := by
  rw [R.outerSet_eq_iUnion_cell]; exact Set.subset_biUnion_of_mem hκ
namespace IsCellDecomposition
variable {R : S.Realization} {D : Set Plane} {σ τ : γ} {x : Plane}
theorem cell_disjoint_outerSet (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hout : σ ∉ S.outerCells) : Disjoint (R.cell σ) R.outerSet := by
  rw [R.outerSet_eq_iUnion_cell, Set.disjoint_iUnion₂_right]
  intro κ hκ
  exact h.disjoint hσ (outerCells_subset_cells hκ) (fun hcon => hout (hcon ▸ hκ))
theorem cell_disjoint_biUnion (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) {K : Set γ}
    (hK : K ⊆ S.cells) (hnot : σ ∉ K) : Disjoint (R.cell σ) (⋃ κ ∈ K, R.cell κ) := by
  rw [Set.disjoint_iUnion₂_right]
  exact fun κ hκ => h.disjoint hσ (hK hκ) fun hcon => hnot (hcon ▸ hκ)
theorem cell_disjoint_skeletonSet (h : R.IsCellDecomposition D) {F : γ} (hF : F ∈ S.faces) :
    Disjoint (R.cell F) R.skeletonSet := by
  rw [R.skeletonSet_eq_iUnion_cell]
  refine h.cell_disjoint_biUnion (S.mem_cells_of_mem_faces hF) (fun κ hκ => ?_) ?_
  · rcases hκ with hv | he
    exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]
  · rintro (hv | he)
    exacts [S.faces_ne_vertexSet hF hv rfl, S.faces_ne_edgeSet hF he rfl]
theorem skeletonSet_subset_domain (h : R.IsCellDecomposition D) : R.skeletonSet ⊆ D := by
  rw [R.skeletonSet_eq_iUnion_cell]
  refine Set.iUnion₂_subset fun κ hκ => h.cell_subset_domain ?_
  rcases hκ with hv | he
  exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]
theorem star_face_eq_closure (h : R.IsCellDecomposition D) (hS : S.CombInvariants) {F : γ}
    (hF : F ∈ S.faces) : R.star F = closure (R.cell F) := by
  rw [h.star_eq_faces hS (S.mem_cells_of_mem_faces hF)]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun T hT => ?_)
    (Set.subset_biUnion_of_mem (u := fun T => closure (R.cell T))
      (show F ∈ {T | T ∈ S.faces ∧ S.sub F T} from
        ⟨hF, h.sub_refl (S.mem_cells_of_mem_faces hF)⟩))
  exact (congrArg (fun c => closure (R.cell c)) (hS.face_maximal hF hT.2)).le
theorem carrier_mem_outerCells [Nonempty γ] (h : R.IsCellDecomposition D)
    (hx : x ∈ R.outerSet) : R.carrier x ∈ S.outerCells := by
  rw [R.outerSet_eq_iUnion_cell] at hx
  obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.1 hx
  rwa [h.carrier_eq (outerCells_subset_cells hκ) hxκ]
theorem closure_cell_meets_outer_iff (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    (closure (R.cell τ) ∩ R.outerSet).Nonempty ↔ ∃ κ ∈ S.outerCells, S.sub κ τ := by
  constructor
  · rintro ⟨p, hpτ, hpout⟩
    rw [R.outerSet_eq_iUnion_cell] at hpout
    obtain ⟨κ, hκ, hpκ⟩ := Set.mem_iUnion₂.1 hpout
    exact ⟨κ, hκ, h.sub_of_mem (outerCells_subset_cells hκ) hτ hpκ hpτ⟩
  · rintro ⟨κ, hκ, hsub⟩
    obtain ⟨z, hz⟩ := h.nonempty (outerCells_subset_cells hκ)
    exact ⟨z, h.subset_closure (outerCells_subset_cells hκ) hτ hsub hz, cell_subset_outerSet hκ hz⟩
theorem star_meets_outer_iff (h : R.IsCellDecomposition D)
    (hS : S.CombInvariants) (σ : γ) :
    (R.star σ ∩ R.outerSet).Nonempty ↔ ∃ τ, S.sub σ τ ∧ ∃ κ ∈ S.outerCells, S.sub κ τ := by
  constructor
  · rintro ⟨p, hpstar, hpout⟩
    obtain ⟨τ, hτ, hpτ⟩ := mem_star_iff.1 hpstar
    exact ⟨τ, hτ, (h.closure_cell_meets_outer_iff (hS.sub_mem_right hτ)).1 ⟨p, hpτ, hpout⟩⟩
  · rintro ⟨τ, hτ, hex⟩
    obtain ⟨p, hpτ, hpout⟩ := (h.closure_cell_meets_outer_iff (hS.sub_mem_right hτ)).2 hex
    exact ⟨p, closure_cell_subset_star hτ hpτ, hpout⟩
end IsCellDecomposition
end Realization
public structure LimitTower (γ : Type*) [Nonempty γ] where
  str : ℕ → CellStructure γ
  src : ∀ n, (str n).Realization
  tgt : ∀ n, (str n).Realization
  skelHomeo : ∀ n, SkeletonHomeo (src n) (tgt n)
  par : ℕ → γ → γ
  dom : Set Plane
  bdry : Set Plane
  dom' : Set Plane
  bdry' : Set Plane
  eps : ℕ → ℝ
  srcDecomp : ∀ n, (src n).IsCellDecomposition dom
  tgtDecomp : ∀ n, (tgt n).IsCellDecomposition dom'
  comb : ∀ n, (str n).CombInvariants
  srcRefines : ∀ n, (src (n + 1)).Refines (src n) (par n)
  tgtRefines : ∀ n, (tgt (n + 1)).Refines (tgt n) (par n)
  srcOuterSet : ∀ n, (src n).outerSet = bdry
  tgtOuterSet : ∀ n, (tgt n).outerSet = bdry'
  isClosed_dom : IsClosed dom
  isClosed_dom' : IsClosed dom'
  isBounded_dom : IsBounded dom
  isBounded_dom' : IsBounded dom'
  isOpen_int : IsOpen (dom \ bdry)
  isOpen_int' : IsOpen (dom' \ bdry')
  skeletonSet_mono : ∀ n, (src n).skeletonSet ⊆ (src (n + 1)).skeletonSet
  skelHomeo_succ : ∀ n,
    Set.EqOn (skelHomeo (n + 1)).toFun (skelHomeo n).toFun (src n).skeletonSet
  diam_tgtStar_le : ∀ n, ∀ ⦃σ⦄, σ ∈ (str n).cells → diam ((tgt n).star σ) ≤ eps n
  tendsto_eps : Tendsto eps atTop (nhds 0)
  tendsto_diam_srcStar : ∀ ⦃x⦄, x ∈ dom \ bdry →
    Tendsto (fun n => diam ((src n).star ((src n).carrier x))) atTop (nhds 0)
namespace LimitTower
variable [Nonempty γ] (L : LimitTower γ) {x y z : Plane} {m n : ℕ} {σ : γ}
public def region : Set Plane := L.dom \ L.bdry
public def region' : Set Plane := L.dom' \ L.bdry'
public def tgtStar (n : ℕ) (x : Plane) : Set Plane := (L.tgt n).star ((L.src n).carrier x)
public def srcStar (n : ℕ) (x : Plane) : Set Plane := (L.src n).star ((L.src n).carrier x)
variable {L}
theorem mem_region_iff : x ∈ L.region ↔ x ∈ L.dom ∧ x ∉ L.bdry := Iff.rfl
theorem mem_region'_iff : x ∈ L.region' ↔ x ∈ L.dom' ∧ x ∉ L.bdry' := Iff.rfl
theorem region_subset_dom : L.region ⊆ L.dom := Set.sdiff_subset
theorem region'_subset_dom' : L.region' ⊆ L.dom' := Set.sdiff_subset
theorem isOpen_region (L : LimitTower γ) : IsOpen L.region := L.isOpen_int
theorem isOpen_region' (L : LimitTower γ) : IsOpen L.region' := L.isOpen_int'
theorem tgtStar_eq (n : ℕ) (x : Plane) :
    L.tgtStar n x = (L.tgt n).star ((L.src n).carrier x) := rfl
theorem srcStar_eq (n : ℕ) (x : Plane) :
    L.srcStar n x = (L.src n).star ((L.src n).carrier x) := rfl
theorem exists_lt_of_tendsto_zero {f : ℕ → ℝ} (h : Tendsto f atTop (nhds 0)) {r : ℝ}
    (hr : 0 < r) : ∃ n, f n < r :=
  (h.eventually (Iio_mem_nhds hr)).exists
theorem srcStar_subset_dom (n : ℕ) (σ : γ) : (L.src n).star σ ⊆ L.dom :=
  ((L.srcDecomp n).star_subset_closure_domain (L.comb n)).trans L.isClosed_dom.closure_subset
theorem tgtStar_subset_dom' (n : ℕ) (σ : γ) : (L.tgt n).star σ ⊆ L.dom' :=
  ((L.tgtDecomp n).star_subset_closure_domain (L.comb n)).trans L.isClosed_dom'.closure_subset
theorem isBounded_tgt_star (n : ℕ) (σ : γ) : IsBounded ((L.tgt n).star σ) :=
  (L.tgtDecomp n).isBounded_star (L.comb n) L.isBounded_dom'
theorem isBounded_src_star (n : ℕ) (σ : γ) : IsBounded ((L.src n).star σ) :=
  (L.srcDecomp n).isBounded_star (L.comb n) L.isBounded_dom
theorem isBounded_srcStar (n : ℕ) (x : Plane) : IsBounded (L.srcStar n x) :=
  isBounded_src_star n _
theorem isBounded_tgtStar (n : ℕ) (x : Plane) : IsBounded (L.tgtStar n x) :=
  isBounded_tgt_star n _
theorem mem_srcStar_self (hx : x ∈ L.dom) (n : ℕ) : x ∈ L.srcStar n x :=
  (L.srcDecomp n).mem_star_carrier hx
theorem tendsto_diam_srcStar_point (hx : x ∈ L.region) :
    Tendsto (fun n => diam (L.srcStar n x)) atTop (nhds 0) :=
  L.tendsto_diam_srcStar hx
theorem tgtStar_succ_subset (hx : x ∈ L.dom) (n : ℕ) : L.tgtStar (n + 1) x ⊆ L.tgtStar n x :=
  (L.srcRefines n).target_star_subset (L.tgtRefines n) (L.comb (n + 1)) (L.srcDecomp n)
    (L.srcDecomp (n + 1)) hx
theorem tgtStar_antitone (hx : x ∈ L.dom) : Antitone (fun n => L.tgtStar n x) :=
  antitone_nat_of_succ_le (L.tgtStar_succ_subset hx)
theorem tgtStar_nonempty (hx : x ∈ L.dom) (n : ℕ) : (L.tgtStar n x).Nonempty :=
  (L.tgtDecomp n).star_nonempty ((L.srcDecomp n).mem_cells_carrier hx)
theorem isCompact_tgtStar (n : ℕ) (x : Plane) : IsCompact (L.tgtStar n x) :=
  (L.tgtDecomp n).isCompact_star (L.comb n) L.isBounded_dom'
theorem diam_tgtStar (hx : x ∈ L.dom) (n : ℕ) : diam (L.tgtStar n x) ≤ L.eps n :=
  L.diam_tgtStar_le n ((L.srcDecomp n).mem_cells_carrier hx)
theorem tendsto_diam_tgtStar (hx : x ∈ L.dom) :
    Tendsto (fun n => diam (L.tgtStar n x)) atTop (nhds 0) :=
  squeeze_zero (fun _ => diam_nonneg) (L.diam_tgtStar hx) L.tendsto_eps
theorem exists_eq_singleton_iInter_tgtStar (hx : x ∈ L.dom) :
    ∃ p, ⋂ n, L.tgtStar n x = {p} :=
  Plane.eq_singleton_iInter_of_diam_tendsto_zero (L.tgtStar_nonempty hx)
    (fun n => L.isCompact_tgtStar n x) (L.tgtStar_antitone hx) (L.tendsto_diam_tgtStar hx)
open scoped Classical in
public noncomputable def F (L : LimitTower γ) (x : Plane) : Plane :=
  if h : ∃ p, ⋂ n, L.tgtStar n x = {p} then h.choose else 0
theorem iInter_tgtStar_eq (hx : x ∈ L.dom) : ⋂ n, L.tgtStar n x = {L.F x} := by
  rw [F, dif_pos (L.exists_eq_singleton_iInter_tgtStar hx)]
  exact (L.exists_eq_singleton_iInter_tgtStar hx).choose_spec
theorem F_mem_iInter (hx : x ∈ L.dom) : L.F x ∈ ⋂ n, L.tgtStar n x := by
  rw [L.iInter_tgtStar_eq hx]
  exact rfl
theorem F_mem_tgtStar (hx : x ∈ L.dom) (n : ℕ) : L.F x ∈ L.tgtStar n x :=
  Set.mem_iInter.1 (L.F_mem_iInter hx) n
theorem eq_F_of_mem_iInter (hx : x ∈ L.dom) (hz : ∀ n, z ∈ L.tgtStar n x) : z = L.F x := by
  have : z ∈ ⋂ n, L.tgtStar n x := Set.mem_iInter.2 hz
  rwa [L.iInter_tgtStar_eq hx, Set.mem_singleton_iff] at this
theorem F_mem_dom' (hx : x ∈ L.dom) : L.F x ∈ L.dom' :=
  tgtStar_subset_dom' 0 _ (L.F_mem_tgtStar hx 0)
theorem dist_F_le_of_mem_tgtStar (hx : x ∈ L.dom) (hz : z ∈ L.tgtStar n x) :
    dist (L.F x) z ≤ L.eps n :=
  le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _) (L.F_mem_tgtStar hx n) hz)
    (L.diam_tgtStar hx n)
theorem skeletonSet_mono_le (hmn : m ≤ n) : (L.src m).skeletonSet ⊆ (L.src n).skeletonSet := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans (L.skeletonSet_mono n)
theorem skelHomeo_eqOn (hmn : m ≤ n) :
    Set.EqOn (L.skelHomeo n).toFun (L.skelHomeo m).toFun (L.src m).skeletonSet := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n hmn ih =>
    intro w hw
    rw [L.skelHomeo_succ n (skeletonSet_mono_le hmn hw), ih hw]
theorem skelHomeo_mem_tgtStar (hx : x ∈ (L.src n).skeletonSet) :
    (L.skelHomeo n).toFun x ∈ L.tgtStar n x := by
  rw [(L.src n).skeletonSet_eq_iUnion_cell] at hx
  obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.1 hx
  have hcells : κ ∈ (L.str n).cells := by
    rcases hκ with hv | he
    exacts [(L.str n).mem_cells_of_mem_vertexSet hv, (L.str n).mem_cells_of_mem_edgeSet he]
  have hgx : (L.skelHomeo n).toFun x ∈ (L.tgt n).cell κ := by
    rw [← (L.skelHomeo n).image_cell hκ]
    exact Set.mem_image_of_mem _ hxκ
  rw [tgtStar_eq, (L.srcDecomp n).carrier_eq hcells hxκ]
  exact Realization.closure_cell_subset_star ((L.tgtDecomp n).sub_refl hcells)
    (_root_.subset_closure hgx)
theorem F_eq_skelHomeo (hx : x ∈ (L.src n).skeletonSet) (hxD : x ∈ L.dom) :
    L.F x = (L.skelHomeo n).toFun x := by
  refine (eq_F_of_mem_iInter hxD fun m => ?_).symm
  rcases le_or_gt n m with hnm | hmn
  · rw [← skelHomeo_eqOn hnm hx]
    exact skelHomeo_mem_tgtStar (skeletonSet_mono_le hnm hx)
  · exact tgtStar_antitone hxD hmn.le (skelHomeo_mem_tgtStar hx)
theorem tgtStar_subset_of_mem_cellNbhd (hx : x ∈ L.dom) (hzD : z ∈ L.dom)
    (hz : z ∈ (L.src n).cellNbhd x) : L.tgtStar n z ⊆ L.tgtStar n x :=
  (L.tgtDecomp n).star_anti_of_sub (L.comb n) ((L.srcDecomp n).mem_cells_carrier hx)
    ((L.srcDecomp n).mem_cells_carrier hzD)
    ((L.srcDecomp n).sub_carrier_of_mem_cellNbhd hx hz hzD)
theorem continuousOn_F (L : LimitTower γ) : ContinuousOn L.F L.dom := by
  rw [Metric.continuousOn_iff]
  intro x hx η hη
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hη
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((L.src n).isOpen_cellNbhd x) x ((L.src n).mem_cellNbhd_self x)
  refine ⟨δ, hδ, fun a ha hadist => ?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_F_le_of_mem_tgtStar hx
    (tgtStar_subset_of_mem_cellNbhd hx ha (hball (Metric.mem_ball.2 hadist))
      (L.F_mem_tgtStar ha n))) hn
theorem star_meets_bdry_iff (L : LimitTower γ) (n : ℕ) (σ : γ) :
    ((L.src n).star σ ∩ L.bdry).Nonempty ↔ ((L.tgt n).star σ ∩ L.bdry').Nonempty := by
  rw [← L.srcOuterSet n, ← L.tgtOuterSet n, (L.srcDecomp n).star_meets_outer_iff (L.comb n) σ,
    (L.tgtDecomp n).star_meets_outer_iff (L.comb n) σ]
theorem exists_srcStar_subset_region (hx : x ∈ L.region) : ∃ n, L.srcStar n x ⊆ L.region := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 L.isOpen_region x hx
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero (L.tendsto_diam_srcStar hx) hr
  refine ⟨n, fun w hw => hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ hn))⟩
  exact dist_le_diam_of_mem (isBounded_srcStar n x) hw
    (mem_srcStar_self (region_subset_dom hx) n)
theorem F_mem_region' (hx : x ∈ L.region) : L.F x ∈ L.region' := by
  obtain ⟨n, hn⟩ := exists_srcStar_subset_region hx
  refine ⟨F_mem_dom' (region_subset_dom hx), fun hcon => ?_⟩
  obtain ⟨w, hw, hwb⟩ := (L.star_meets_bdry_iff n ((L.src n).carrier x)).2
    ⟨L.F x, L.F_mem_tgtStar (region_subset_dom hx) n, hcon⟩
  exact (hn hw).2 hwb
theorem injOn_F (L : LimitTower γ) : Set.InjOn L.F L.region := by
  intro x hx y hy hxy
  have hmeet : ∀ n, (L.srcStar n x ∩ L.srcStar n y).Nonempty := fun n =>
    (Realization.star_inter_nonempty_congr (L.tgtDecomp n) (L.srcDecomp n) (L.comb n)).1
      ⟨L.F x, L.F_mem_tgtStar (region_subset_dom hx) n,
        hxy ▸ L.F_mem_tgtStar (region_subset_dom hy) n⟩
  have hbound : ∀ n, dist x y ≤ diam (L.srcStar n x) + diam (L.srcStar n y) := by
    intro n
    obtain ⟨w, hwx, hwy⟩ := hmeet n
    refine le_trans (dist_triangle x w y) (add_le_add ?_ ?_)
    · exact dist_le_diam_of_mem (isBounded_srcStar n x)
        (mem_srcStar_self (region_subset_dom hx) n) hwx
    · exact dist_le_diam_of_mem (isBounded_srcStar n y) hwy
        (mem_srcStar_self (region_subset_dom hy) n)
  have hzero : dist x y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (tendsto_diam_srcStar_point hx).add (tendsto_diam_srcStar_point hy)) hbound
  exact dist_le_zero.1 hzero
theorem tgt_cell_subset_region' (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : (L.tgt n).cell σ ⊆ L.region' := by
  intro w hw
  refine ⟨(L.tgtDecomp n).cell_subset_domain hσ hw, fun hb => ?_⟩
  rw [← L.tgtOuterSet n] at hb
  exact Set.disjoint_left.1 ((L.tgtDecomp n).cell_disjoint_outerSet hσ hout) hw hb
theorem exists_mem_tgt_skeletonSet (hy : y ∈ L.region') {δ : ℝ} (hδ : 0 < δ) :
    ∃ n w, w ∈ (L.tgt n).skeletonSet ∧ w ∈ L.region' ∧ dist y w < δ := by
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hδ
  by_cases hys : y ∈ (L.tgt n).skeletonSet
  · exact ⟨n, y, hys, hy, by simpa using hδ⟩
  have hyD : y ∈ L.dom' := region'_subset_dom' hy
  have hcar : (L.tgt n).carrier y ∈ (L.str n).cells := (L.tgtDecomp n).mem_cells_carrier hyD
  have hface : (L.tgt n).carrier y ∈ (L.str n).faces := by
    refine mem_faces_of_notMem_skel hcar fun hmem => hys ?_
    exact Realization.cell_subset_skeletonSet hmem ((L.tgtDecomp n).mem_cell_carrier hyD)
  obtain ⟨f, hf, hfout, hfsub⟩ := (L.comb n).nonboundary_edge hface
  have hfc : f ∈ (L.str n).cells := (L.str n).mem_cells_of_mem_edgeSet hf
  obtain ⟨w, hw⟩ := (L.tgtDecomp n).nonempty hfc
  have hwstar : w ∈ (L.tgt n).star ((L.tgt n).carrier y) :=
    Realization.closure_cell_subset_star ((L.tgtDecomp n).sub_refl hcar)
      ((L.tgtDecomp n).subset_closure hfc hcar hfsub hw)
  refine ⟨n, w, Realization.cell_subset_skeletonSet (Or.inr hf) hw,
    tgt_cell_subset_region' n hfc (notMem_outerCells_of_nonboundary_edge hf hfout) hw,
    lt_of_le_of_lt (le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _)
      ((L.tgtDecomp n).mem_star_carrier hyD) hwstar) (L.diam_tgtStar_le n hcar)) hn⟩
public def preStar (L : LimitTower γ) (n : ℕ) (y : Plane) : Set Plane :=
  (L.src n).star ((L.tgt n).carrier y)
theorem preStar_succ_subset (hy : y ∈ L.dom') (n : ℕ) :
    L.preStar (n + 1) y ⊆ L.preStar n y :=
  (L.tgtRefines n).target_star_subset (L.srcRefines n) (L.comb (n + 1)) (L.tgtDecomp n)
    (L.tgtDecomp (n + 1)) hy
theorem preStar_nonempty (hy : y ∈ L.dom') (n : ℕ) : (L.preStar n y).Nonempty :=
  (L.srcDecomp n).star_nonempty ((L.tgtDecomp n).mem_cells_carrier hy)
theorem isCompact_preStar (n : ℕ) (y : Plane) : IsCompact (L.preStar n y) :=
  (L.srcDecomp n).isCompact_star (L.comb n) L.isBounded_dom
theorem nonempty_iInter_preStar (hy : y ∈ L.dom') : (⋂ n, L.preStar n y).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => preStar_succ_subset hy n) (preStar_nonempty hy) (isCompact_preStar 0 y)
    fun n => (isCompact_preStar n y).isClosed
theorem F_eq_of_mem_iInter_preStar (hy : y ∈ L.dom') (hxD : x ∈ L.dom)
    (hx : ∀ n, x ∈ L.preStar n y) : L.F x = y := by
  have hbound : ∀ n, dist (L.F x) y ≤ 2 * L.eps n := by
    intro n
    obtain ⟨τ, hτ, hxτ⟩ := Realization.mem_star_iff.1 (hx n)
    have hτc : τ ∈ (L.str n).cells := (L.comb n).sub_mem_right hτ
    have hsub : (L.str n).sub ((L.src n).carrier x) τ :=
      (L.srcDecomp n).sub_of_mem ((L.srcDecomp n).mem_cells_carrier hxD) hτc
        ((L.srcDecomp n).mem_cell_carrier hxD) hxτ
    obtain ⟨w, hw⟩ := (L.tgtDecomp n).nonempty hτc
    have hwx : w ∈ L.tgtStar n x :=
      Realization.closure_cell_subset_star hsub (_root_.subset_closure hw)
    have hwy : w ∈ (L.tgt n).star ((L.tgt n).carrier y) :=
      Realization.closure_cell_subset_star hτ (_root_.subset_closure hw)
    have h₁ : dist (L.F x) w ≤ L.eps n := dist_F_le_of_mem_tgtStar hxD hwx
    have h₂ : dist w y ≤ L.eps n :=
      le_trans (dist_le_diam_of_mem (isBounded_tgt_star n _) hwy
        ((L.tgtDecomp n).mem_star_carrier hy))
        (L.diam_tgtStar_le n ((L.tgtDecomp n).mem_cells_carrier hy))
    calc dist (L.F x) y ≤ dist (L.F x) w + dist w y := dist_triangle _ _ _
      _ ≤ 2 * L.eps n := by linarith
  have hzero : dist (L.F x) y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using L.tendsto_eps.const_mul 2) hbound
  exact dist_le_zero.1 hzero
theorem exists_tgt_star_subset_region' (hy : y ∈ L.region') :
    ∃ n, (L.tgt n).star ((L.tgt n).carrier y) ⊆ L.region' := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 L.isOpen_region' y hy
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero L.tendsto_eps hr
  refine ⟨n, fun w hw => hball (Metric.mem_ball.2 ?_)⟩
  have h₁ : dist w y ≤ diam ((L.tgt n).star ((L.tgt n).carrier y)) :=
    dist_le_diam_of_mem (isBounded_tgt_star n _) hw
      ((L.tgtDecomp n).mem_star_carrier (region'_subset_dom' hy))
  have h₂ := L.diam_tgtStar_le n ((L.tgtDecomp n).mem_cells_carrier (region'_subset_dom' hy))
  linarith
theorem exists_mem_region_F_eq (hy : y ∈ L.region') : ∃ x, x ∈ L.region ∧ L.F x = y := by
  obtain ⟨n, hn⟩ := exists_tgt_star_subset_region' hy
  obtain ⟨x, hx⟩ := nonempty_iInter_preStar (region'_subset_dom' hy)
  have hmem : ∀ m, x ∈ L.preStar m y := Set.mem_iInter.1 hx
  have hxD : x ∈ L.dom := srcStar_subset_dom 0 _ (hmem 0)
  refine ⟨x, ⟨hxD, fun hb => ?_⟩, F_eq_of_mem_iInter_preStar (region'_subset_dom' hy) hxD hmem⟩
  obtain ⟨w, hw, hwb⟩ := (L.star_meets_bdry_iff n ((L.tgt n).carrier y)).1 ⟨x, hmem n, hb⟩
  exact (hn hw).2 hwb
theorem src_cell_subset_region (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : (L.src n).cell σ ⊆ L.region := by
  intro w hw
  refine ⟨(L.srcDecomp n).cell_subset_domain hσ hw, fun hb => ?_⟩
  rw [← L.srcOuterSet n] at hb
  exact Set.disjoint_left.1 ((L.srcDecomp n).cell_disjoint_outerSet hσ hout) hw hb
theorem src_carrier_notMem_outerCells (hx : x ∈ L.region) (n : ℕ) :
    (L.src n).carrier x ∉ (L.str n).outerCells := fun hc =>
  hx.2 (by
    rw [← L.srcOuterSet n]
    exact Realization.cell_subset_outerSet hc ((L.srcDecomp n).mem_cell_carrier hx.1))
theorem tgt_carrier_notMem_outerCells (hy : y ∈ L.region') (n : ℕ) :
    (L.tgt n).carrier y ∉ (L.str n).outerCells := fun hc =>
  hy.2 (by
    rw [← L.tgtOuterSet n]
    exact Realization.cell_subset_outerSet hc ((L.tgtDecomp n).mem_cell_carrier hy.1))
theorem F_mem_cell_of_mem_cell_face (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).faces)
    (hx : x ∈ (L.src n).cell σ) : L.F x ∈ (L.tgt n).cell σ := by
  have hσc : σ ∈ (L.str n).cells := (L.str n).mem_cells_of_mem_faces hσ
  have hxr : x ∈ L.region :=
    src_cell_subset_region n hσc (notMem_outerCells_of_mem_faces hσ) hx
  have hcar : (L.src n).carrier x = σ := (L.srcDecomp n).carrier_eq hσc hx
  have hclos : L.F x ∈ closure ((L.tgt n).cell σ) := by
    have := L.F_mem_tgtStar hxr.1 n
    rwa [tgtStar_eq, hcar, (L.tgtDecomp n).star_face_eq_closure (L.comb n) hσ] at this
  rw [(L.tgtDecomp n).closure_eq hσc] at hclos
  obtain ⟨ρ, ⟨hρ, hρsub⟩, hFρ⟩ := Set.mem_iUnion₂.1 hclos
  by_cases hρσ : ρ = σ
  · exact hρσ ▸ hFρ
  exfalso
  have hFskel : L.F x ∈ (L.tgt n).skeletonSet :=
    Realization.cell_subset_skeletonSet (mem_skel_of_sub_face (L.comb n) hρ hρsub hρσ) hFρ
  obtain ⟨w, hwskel, hwF⟩ : ∃ w ∈ (L.src n).skeletonSet, (L.skelHomeo n).toFun w = L.F x := by
    rw [← (L.skelHomeo n).image_skeletonSet] at hFskel
    exact hFskel
  have hFr : L.F x ∈ L.region' := F_mem_region' hxr
  have hwr : w ∈ L.region := by
    refine ⟨(L.srcDecomp n).skeletonSet_subset_domain hwskel, fun hb => hFr.2 ?_⟩
    rw [← L.tgtOuterSet n, ← hwF, ← (L.skelHomeo n).image_outerSet]
    exact Set.mem_image_of_mem _ (by rwa [L.srcOuterSet n])
  have hwx : w = x := L.injOn_F hwr hxr (by
    rw [F_eq_skelHomeo hwskel hwr.1, hwF])
  exact Set.disjoint_left.1 ((L.srcDecomp n).cell_disjoint_skeletonSet hσ) hx (hwx ▸ hwskel)
theorem image_cell (n : ℕ) {σ : γ} (hσ : σ ∈ (L.str n).cells)
    (hout : σ ∉ (L.str n).outerCells) : L.F '' ((L.src n).cell σ) = (L.tgt n).cell σ := by
  by_cases hskel : σ ∈ V((L.str n).skel) ∪ E((L.str n).skel)
  ·
    rw [Set.image_congr (fun w hw => F_eq_skelHomeo
      (Realization.cell_subset_skeletonSet hskel hw)
      ((L.srcDecomp n).cell_subset_domain hσ hw))]
    exact (L.skelHomeo n).image_cell hskel
  have hface : σ ∈ (L.str n).faces := mem_faces_of_notMem_skel hσ hskel
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact F_mem_cell_of_mem_cell_face n hface hw
  obtain ⟨w, hwr, rfl⟩ := exists_mem_region_F_eq (tgt_cell_subset_region' n hσ hout hy)
  refine Set.mem_image_of_mem _ ?_
  set ρ := (L.src n).carrier w with hρdef
  have hρc : ρ ∈ (L.str n).cells := (L.srcDecomp n).mem_cells_carrier hwr.1
  have hρface : ρ ∈ (L.str n).faces := by
    refine mem_faces_of_notMem_skel hρc fun hmem => ?_
    refine Set.disjoint_left.1 ((L.tgtDecomp n).cell_disjoint_skeletonSet hface) hy ?_
    rw [F_eq_skelHomeo (Realization.cell_subset_skeletonSet hmem
      ((L.srcDecomp n).mem_cell_carrier hwr.1)) hwr.1]
    refine Realization.cell_subset_skeletonSet hmem ?_
    rw [← (L.skelHomeo n).image_cell hmem]
    exact Set.mem_image_of_mem _ ((L.srcDecomp n).mem_cell_carrier hwr.1)
  have hin : L.F w ∈ (L.tgt n).cell ρ :=
    F_mem_cell_of_mem_cell_face n hρface ((L.srcDecomp n).mem_cell_carrier hwr.1)
  have : ρ = σ := by
    by_contra hne
    exact Set.disjoint_left.1 ((L.tgtDecomp n).disjoint hρc hσ hne) hin hy
  rw [← this]
  exact (L.srcDecomp n).mem_cell_carrier hwr.1
theorem tgt_carrier_F (hx : x ∈ L.region) (n : ℕ) :
    (L.tgt n).carrier (L.F x) = (L.src n).carrier x := by
  refine (L.tgtDecomp n).carrier_eq ((L.srcDecomp n).mem_cells_carrier hx.1) ?_
  rw [← image_cell n ((L.srcDecomp n).mem_cells_carrier hx.1)
    (src_carrier_notMem_outerCells hx n)]
  exact Set.mem_image_of_mem _ ((L.srcDecomp n).mem_cell_carrier hx.1)
open scoped Classical in
public noncomputable def inv (L : LimitTower γ) (y : Plane) : Plane :=
  if h : ∃ x, x ∈ L.region ∧ L.F x = y then h.choose else 0
theorem inv_spec (h : ∃ x, x ∈ L.region ∧ L.F x = y) :
    L.inv y ∈ L.region ∧ L.F (L.inv y) = y := by
  rw [inv, dif_pos h]
  exact h.choose_spec
theorem inv_mem_region (hy : y ∈ L.region') : L.inv y ∈ L.region :=
  (inv_spec (exists_mem_region_F_eq hy)).1
theorem F_inv (hy : y ∈ L.region') : L.F (L.inv y) = y :=
  (inv_spec (exists_mem_region_F_eq hy)).2
theorem inv_F (hx : x ∈ L.region) : L.inv (L.F x) = x :=
  L.injOn_F (inv_spec ⟨x, hx, rfl⟩).1 hx (inv_spec ⟨x, hx, rfl⟩).2
theorem src_carrier_inv (hy : y ∈ L.region') (n : ℕ) :
    (L.src n).carrier (L.inv y) = (L.tgt n).carrier y := by
  have h := tgt_carrier_F (inv_mem_region hy) n
  rw [F_inv hy] at h
  exact h.symm
theorem continuousOn_inv (L : LimitTower γ) : ContinuousOn L.inv L.region' := by
  rw [Metric.continuousOn_iff]
  intro y hy η hη
  have hxr : L.inv y ∈ L.region := inv_mem_region hy
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_zero (tendsto_diam_srcStar_point hxr) hη
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 ((L.tgt n).isOpen_cellNbhd y) y ((L.tgt n).mem_cellNbhd_self y)
  refine ⟨δ, hδ, fun z hz hzdist => ?_⟩
  have hsub : (L.str n).sub ((L.tgt n).carrier y) ((L.tgt n).carrier z) :=
    (L.tgtDecomp n).sub_carrier_of_mem_cellNbhd (region'_subset_dom' hy)
      (hball (Metric.mem_ball.2 hzdist)) (region'_subset_dom' hz)
  rw [← src_carrier_inv hy n, ← src_carrier_inv hz n] at hsub
  have hmem : L.inv z ∈ L.srcStar n (L.inv y) :=
    (L.srcDecomp n).star_anti_of_sub (L.comb n) ((L.srcDecomp n).mem_cells_carrier hxr.1)
      ((L.srcDecomp n).mem_cells_carrier (inv_mem_region hz).1) hsub
      ((L.srcDecomp n).mem_star_carrier (inv_mem_region hz).1)
  exact lt_of_le_of_lt
    (dist_le_diam_of_mem (isBounded_srcStar n _) hmem (mem_srcStar_self hxr.1 n)) hn
theorem isHomeoOn_F (L : LimitTower γ) : IsHomeoOn L.F L.inv L.region L.region' where
  mapsTo := fun _ hx => F_mem_region' hx
  mapsTo_inv := fun _ hy => inv_mem_region hy
  continuousOn := L.continuousOn_F.mono region_subset_dom
  continuousOn_inv := L.continuousOn_inv
  invOn := ⟨fun _ hx => inv_F hx, fun _ hy => F_inv hy⟩
theorem image_region (L : LimitTower γ) : L.F '' L.region = L.region' :=
  L.isHomeoOn_F.image_eq
theorem interior_homeomorphism (L : LimitTower γ) :
    IsHomeoOn L.F L.inv L.region L.region' ∧
      ∀ n, ∀ x ∈ (L.src n).skeletonSet, x ∈ L.dom → L.F x = (L.skelHomeo n).toFun x :=
  ⟨L.isHomeoOn_F, fun _ _ hx hxD => F_eq_skelHomeo hx hxD⟩
end LimitTower
end CellStructure
end Schoenflies
end


-- === MOD: Schoenflies.StageTower ===
section
open Bornology Filter Metric Set Topology
open scoped Graph
namespace Schoenflies
variable {γ : Type*} [Nonempty γ] {S₀ : CellStructure γ} {C : Set Plane}
theorem isBounded_union_inside (hC : IsSeparating C) : IsBounded (C ∪ inside C) := by
  rw [Set.union_comm, ← (IsRegionOf.inside C).closure_eq hC]
  exact hC.isBounded_inside.closure
theorem isOpen_union_inside_sdiff (hC : IsSeparating C) : IsOpen ((C ∪ inside C) \ C) := by
  rw [union_inside_sdiff]; exact hC.isOpen_inside
theorem isOpen_closedSquare_sdiff_modelCurve :
    IsOpen (Plane.closedSquare 0 1 \ modelCurve) := by
  rw [closedSquare_sdiff_modelCurve]; exact Plane.isOpen_openSquare 0 1
public structure StageSequence (γ : Type*) [Nonempty γ] (S₀ : CellStructure γ) (C : Set Plane) where
  stage : ℕ → GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)
  par : ℕ → γ → γ
  transition : ∀ n, StageTransition (stage (n + 1)) (stage n) (par n)
  eps : ℕ → ℝ
  diam_tgtStar_le : ∀ n, ∀ ⦃σ⦄, σ ∈ (stage n).str.cells → diam ((stage n).tgt.star σ) ≤ eps n
  tendsto_eps : Tendsto eps atTop (nhds 0)
  tendsto_diam_srcStar : ∀ ⦃x⦄, x ∈ inside C →
    Tendsto (fun n => diam ((stage n).src.star ((stage n).src.carrier x))) atTop (nhds 0)
  base : S₀.CombInvariants
  isSeparating : IsSeparating C
namespace StageSequence
variable (T : StageSequence γ S₀ C)
theorem refines_src (n : ℕ) :
    (T.stage (n + 1)).src.Refines (T.stage n).src (T.par n) :=
  (T.transition n).refines_src
theorem refines_tgt (n : ℕ) :
    (T.stage (n + 1)).tgt.Refines (T.stage n).tgt (T.par n) :=
  (T.transition n).refines_tgt
theorem skeletonSet_mono (n : ℕ) :
    (T.stage n).src.skeletonSet ⊆ (T.stage (n + 1)).src.skeletonSet :=
  (T.transition n).sourceSkeletonSet_subset
theorem skelHomeo_succ (n : ℕ) :
    Set.EqOn (T.stage (n + 1)).homeo.toFun (T.stage n).homeo.toFun
      (T.stage n).src.skeletonSet :=
  (T.transition n).homeo_eqOn
public def limitTower : CellStructure.LimitTower γ where
  str n := (T.stage n).str
  src n := (T.stage n).src
  tgt n := (T.stage n).tgt
  skelHomeo n := (T.stage n).homeo
  par := T.par
  dom := C ∪ inside C
  bdry := C
  dom' := Plane.closedSquare 0 1
  bdry' := modelCurve
  eps := T.eps
  srcDecomp n := (T.stage n).src_isCellDecomposition
  tgtDecomp n := (T.stage n).tgt_isCellDecomposition
  comb n := (T.stage n).combInvariants T.base
  srcRefines := T.refines_src
  tgtRefines := T.refines_tgt
  srcOuterSet n := (T.stage n).src_isWeaklyAdmissible.outerSet_eq
  tgtOuterSet n := (T.stage n).tgt_isWeaklyAdmissible.outerSet_eq
  isClosed_dom := isClosed_union_inside T.isSeparating
  isClosed_dom' := Plane.isClosed_closedSquare 0 1
  isBounded_dom := isBounded_union_inside T.isSeparating
  isBounded_dom' := Plane.isBounded_closedSquare 0 1
  isOpen_int := isOpen_union_inside_sdiff T.isSeparating
  isOpen_int' := isOpen_closedSquare_sdiff_modelCurve
  skeletonSet_mono := T.skeletonSet_mono
  skelHomeo_succ := T.skelHomeo_succ
  diam_tgtStar_le := T.diam_tgtStar_le
  tendsto_eps := T.tendsto_eps
  tendsto_diam_srcStar := by
    intro x hx
    exact T.tendsto_diam_srcStar (by rwa [union_inside_sdiff] at hx)
@[simp] theorem limitTower_region : T.limitTower.region = inside C := union_inside_sdiff C
@[simp] theorem limitTower_region' : T.limitTower.region' = Plane.openSquare 0 1 :=
  closedSquare_sdiff_modelCurve
theorem isHomeoOn_F :
    IsHomeoOn T.limitTower.F T.limitTower.inv (inside C) (Plane.openSquare 0 1) := by
  have h := T.limitTower.isHomeoOn_F
  rwa [limitTower_region, limitTower_region'] at h
theorem F_eq_skelHomeo {n : ℕ} {x : Plane} (hx : x ∈ (T.stage n).src.skeletonSet)
    (hxD : x ∈ C ∪ inside C) : T.limitTower.F x = (T.stage n).homeo.toFun x :=
  CellStructure.LimitTower.F_eq_skelHomeo hx hxD
end StageSequence
end Schoenflies
end

-- === MOD: Schoenflies.Windows ===
section
open Filter Metric Set
namespace Schoenflies
variable {C U : Set Plane} {p q x b : Plane} {r ε δ : ℝ}
theorem Plane.eq_of_supDist_eq_zero (h : Plane.supDist p q = 0) : p = q := by
  have hle : ‖p - q‖ ≤ Real.sqrt 2 * Plane.supNorm (p - q) := Plane.norm_le_sqrt_two_mul_supNorm _
  rw [show Plane.supNorm (p - q) = Plane.supDist p q from rfl, h, mul_zero] at hle
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
public noncomputable def supRadius (C : Set Plane) (p : Plane) : ℝ := sInf (Plane.supDist p '' C)
theorem supDist_continuousOn (p : Plane) : Continuous (Plane.supDist p) :=
  continuous_supNorm.comp (continuous_const.sub continuous_id)
theorem exists_supRadius_eq (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) :
    ∃ q ∈ C, supRadius C p = Plane.supDist p q ∧
      ∀ z ∈ C, Plane.supDist p q ≤ Plane.supDist p z := by
  obtain ⟨q, hqC, hmin⟩ := hC.exists_isMinOn hCne (supDist_continuousOn p).continuousOn
  have hle : ∀ z ∈ C, Plane.supDist p q ≤ Plane.supDist p z := fun z hz => isMinOn_iff.1 hmin z hz
  refine ⟨q, hqC, ?_, hle⟩
  refine IsLeast.csInf_eq ⟨⟨q, hqC, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hle z hz
theorem supRadius_le (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) (hq : q ∈ C) :
    supRadius C p ≤ Plane.supDist p q := by
  obtain ⟨z, -, heq, hmin⟩ := exists_supRadius_eq hC hCne p
  rw [heq]; exact hmin q hq
theorem supRadius_nonneg (hC : IsCompact C) (hCne : C.Nonempty) (p : Plane) :
    0 ≤ supRadius C p := by
  obtain ⟨z, -, heq, -⟩ := exists_supRadius_eq hC hCne p
  rw [heq]; exact Plane.supDist_nonneg _ _
theorem supRadius_pos (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C) :
    0 < supRadius C p := by
  obtain ⟨q, hqC, heq, -⟩ := exists_supRadius_eq hC hCne p
  rw [heq]
  rcases (Plane.supDist_nonneg p q).lt_or_eq with h | h
  · exact h
  · exact absurd (Plane.eq_of_supDist_eq_zero h.symm ▸ hqC) hp
theorem notMem_of_supDist_lt_supRadius (hC : IsCompact C) (hCne : C.Nonempty)
    (h : Plane.supDist x p < supRadius C p) : x ∉ C := by
  intro hx
  exact absurd (supRadius_le hC hCne p hx) (not_le.2 (by rwa [Plane.supDist_comm p x]))
theorem supRadius_le_add (hC : IsCompact C) (hCne : C.Nonempty) (p q : Plane) :
    supRadius C p ≤ supRadius C q + Plane.supDist p q := by
  obtain ⟨z, hzC, heq, -⟩ := exists_supRadius_eq hC hCne q
  refine (supRadius_le hC hCne p hzC).trans ?_
  rw [heq, add_comm]
  exact Plane.supDist_triangle p q z
theorem abs_supRadius_sub_le (hC : IsCompact C) (hCne : C.Nonempty) (p q : Plane) :
    |supRadius C p - supRadius C q| ≤ Plane.supDist p q := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [supRadius_le_add hC hCne p q], ?_⟩
  have := supRadius_le_add hC hCne q p
  rw [Plane.supDist_comm q p] at this
  linarith
theorem openSquare_supRadius_subset_inside (hC : IsCompact C) (hCne : C.Nonempty)
    (hsep : IsSeparating C) (hp : p ∈ inside C) :
    Plane.openSquare p (supRadius C p) ⊆ inside C := by
  have hmiss : Plane.openSquare p (supRadius C p) ⊆ Cᶜ := fun x hx =>
    notMem_of_supDist_lt_supRadius hC hCne hx
  have hmem : p ∈ Plane.openSquare p (supRadius C p) := by
    have hpC : p ∉ C := fun h => (inside_subset_compl hp) h
    simpa [Plane.openSquare, Plane.supDist_self] using supRadius_pos hC hCne hpC
  have := (Plane.convex_openSquare p (supRadius C p)).isPreconnected.subset_connectedComponentIn
    hmem hmiss
  rwa [hsep.connectedComponentIn_eq_inside hp] at this
public noncomputable def windowRadius (C : Set Plane) (ε : ℝ) (p : Plane) : ℝ :=
  supRadius C p - min (supRadius C p / 2) ε
public noncomputable def window (C : Set Plane) (ε : ℝ) (p : Plane) : Set Plane :=
  Plane.closedSquare p (windowRadius C ε p)
public noncomputable def openWindow (C : Set Plane) (ε : ℝ) (p : Plane) : Set Plane :=
  Plane.openSquare p (windowRadius C ε p)
theorem windowRadius_pos (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C) :
    0 < windowRadius C ε p := by
  have hr := supRadius_pos hC hCne hp
  have : min (supRadius C p / 2) ε ≤ supRadius C p / 2 := min_le_left _ _
  rw [windowRadius]; linarith
theorem windowRadius_lt_supRadius (hC : IsCompact C) (hCne : C.Nonempty) (hp : p ∉ C)
    (hε : 0 < ε) : windowRadius C ε p < supRadius C p := by
  have hr := supRadius_pos hC hCne hp
  have : 0 < min (supRadius C p / 2) ε := lt_min (by linarith) hε
  rw [windowRadius]; linarith
theorem sub_windowRadius_le (C : Set Plane) (ε : ℝ) (p : Plane) :
    supRadius C p - windowRadius C ε p ≤ ε := by
  rw [windowRadius]
  simp
theorem le_windowRadius (C : Set Plane) (ε : ℝ) (p : Plane) :
    supRadius C p - ε ≤ windowRadius C ε p := by
  have := sub_windowRadius_le C ε p; linarith
theorem window_subset_inside (hC : IsCompact C) (hCne : C.Nonempty) (hsep : IsSeparating C)
    (hp : p ∈ inside C) (hε : 0 < ε) : window C ε p ⊆ inside C := by
  have hpC : p ∉ C := fun h => (inside_subset_compl hp) h
  refine subset_trans (fun x hx => ?_) (openSquare_supRadius_subset_inside hC hCne hsep hp)
  exact lt_of_le_of_lt hx (windowRadius_lt_supRadius hC hCne hpC hε)
theorem mem_openWindow_of_supDist_lt (hC : IsCompact C) (hCne : C.Nonempty)
    (hbx : Plane.supDist b x < supRadius C x / 8) (hε : ε < supRadius C x / 8) :
    x ∈ openWindow C ε b := by
  set d := supRadius C x with hd
  have hlip : d ≤ supRadius C b + Plane.supDist x b := supRadius_le_add hC hCne x b
  rw [Plane.supDist_comm x b] at hlip
  have hrb : 7 * d / 8 < supRadius C b := by linarith
  have hsb : 3 * d / 4 < windowRadius C ε b :=
    lt_of_lt_of_le (by linarith) (le_windowRadius C ε b)
  have hxb : Plane.supDist x b < d / 8 := by rwa [Plane.supDist_comm x b]
  have hdpos : 0 < d := by linarith [Plane.supDist_nonneg b x]
  exact lt_trans hxb (by linarith)
public def recur {α : Type*} (f : ℕ → α) (n : ℕ) : α := f (Nat.unpair n).1
theorem exists_le_recur_eq {α : Type*} (f : ℕ → α) (k N : ℕ) :
    ∃ n, N ≤ n ∧ recur f n = f k :=
  ⟨Nat.pair k N, Nat.right_le_pair k N, by rw [recur, Nat.unpair_pair]⟩
theorem tendsto_two_pow_neg :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
theorem two_pow_neg_pos (n : ℕ) : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
theorem exists_mem_rat_supDist_lt {B : Set Plane} (hB : Dense B) (hU : IsOpen U)
    (hx : x ∈ U) (hδ : 0 < δ) : ∃ b ∈ B, b ∈ U ∧ Plane.supDist b x < δ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨b, hbB, hbmem⟩ :=
    hB.exists_mem_open Metric.isOpen_ball ⟨x, mem_ball_self (lt_min hρ hδ)⟩
  refine ⟨b, hbB, hball (ball_subset_ball (min_le_left _ _) hbmem), ?_⟩
  refine lt_of_le_of_lt (Plane.supNorm_le_norm _) ?_
  rw [← dist_eq_norm]
  exact lt_of_lt_of_le (mem_ball.1 hbmem) (min_le_right _ _)
end Schoenflies
end


-- === MOD: Schoenflies.QuantitativeForwardStages ===
section
open Metric Set
namespace Schoenflies
variable {γ : Type*} [Nonempty γ] {S₀ : CellStructure γ} {C : Set Plane}
  {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
theorem localGrid_frame_subset {p : Plane} {s : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) :
    Plane.closedSquare p s \ Plane.openSquare p s ⊆
      cover (localGridEdges p s k) := by
  intro z hz
  have hclosed := hz.1
  rw [Plane.closedSquare_eq_inter] at hclosed
  have hopen := hz.2
  rw [Plane.openSquare_eq_inter] at hopen
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hclosed
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, not_and_or, not_lt] at hopen
  rcases hopen with hX | hY
  · rcases hX with hleft | hright
    · exact mem_cover_of_coord_eq hs hk (Nat.zero_le k) hz.1 (by
        rw [localGridX_zero]
        linarith [hclosed.1.1])
    · exact mem_cover_of_coord_eq hs hk (le_refl k) hz.1 (by
        rw [localGridX_last hk]
        linarith [hclosed.1.2])
  · rcases hY with hbottom | htop
    · exact mem_cover_of_coord_eq' hs hk (Nat.zero_le k) hz.1 (by
        rw [localGridY_zero]
        linarith [hclosed.2.1])
    · exact mem_cover_of_coord_eq' hs hk (le_refl k) hz.1 (by
        rw [localGridY_last hk]
        linarith [hclosed.2.2])
namespace LocalGridForwardStageData
variable {p : Plane} {s epsilon : ℝ}
  (w : LocalGridForwardStageData P p s epsilon)
theorem face_subset_openSquare (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s)
    {F : γ} (hF : F ∈ w.pair.str.faces)
    (hsub : w.pair.str.sub (w.pair.src.carrier x) F) :
    w.pair.src.cell F ⊆ Plane.openSquare p s := by
  have hxClosed : x ∈ Plane.closedSquare p s := by
    change Plane.supDist x p ≤ s
    exact hx.le
  have hxDom : x ∈ C ∪ inside C := (hwindow hxClosed).1
  have hxCell : x ∈ w.pair.src.cell (w.pair.src.carrier x) :=
    w.pair.src_isCellDecomposition.mem_cell_carrier hxDom
  have hxClosure : x ∈ closure (w.pair.src.cell F) :=
    w.pair.src_isCellDecomposition.mem_closure_face
      (w.pair.src_isCellDecomposition.mem_cells_carrier hxDom) hF hsub hxCell
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.1 (Plane.isOpen_openSquare p s) x hx
  obtain ⟨y, hyFace, hyDist⟩ := Metric.mem_closure_iff.1 hxClosure ρ hρ
  have hyOpen : y ∈ Plane.openSquare p s := hball (by
    rw [mem_ball, dist_comm]
    exact hyDist)
  have hfrontier : frontier (Plane.openSquare p s) ⊆ w.pair.src.skeletonSet := by
    intro z hz
    apply w.localGrid_subset
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact localGrid_frame_subset hs (one_le_localGridCount s epsilon)
      (frontier_openSquare_subset p s hz)
  exact subset_of_isPreconnected_of_frontier_disjoint
    (Plane.isOpen_openSquare p s)
    (w.pair.src_isFaceJordan.isConnected hF).isPreconnected
    ((w.pair.src.disjoint_cell_skeletonSet
      w.pair.src_isCellDecomposition hF).mono_right hfrontier)
    ⟨y, hyFace, hyOpen⟩
theorem diam_closure_face_le (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s)
    {F : γ} (hF : F ∈ w.pair.str.faces)
    (hsub : w.pair.str.sub (w.pair.src.carrier x) F) :
    diam (closure (w.pair.src.cell F)) ≤ epsilon := by
  rw [Metric.diam_closure]
  apply Metric.diam_le_of_forall_dist_le hepsilon.le
  intro y hy z hz
  apply le_of_lt
  refine lt_trans ?_ (localGridCount_spec (s := s) hepsilon)
  apply dist_lt_of_avoiding_localGrid (p := p) hs
    (one_le_localGridCount s epsilon)
    (w.pair.src_isFaceJordan.isConnected hF).isPreconnected
    ((w.face_subset_openSquare hs hwindow hx hF hsub).trans fun q hq => by
      change Plane.supDist q p ≤ s
      exact hq.le)
  · intro q hq hqGrid
    exact Set.disjoint_left.1
      (w.pair.src.disjoint_cell_skeletonSet
        w.pair.src_isCellDecomposition hF) hq
      (w.localGrid_subset (by
        rw [localGrid_eq, pieceListGraph_pointSet]
        exact hqGrid))
  · exact hy
  · exact hz
theorem diam_sourceStar_le (hC : IsSeparating C)
    (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hwindow : Plane.closedSquare p s ⊆ (C ∪ inside C) \ C)
    {x : Plane} (hx : x ∈ Plane.openSquare p s) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * epsilon := by
  have hxClosed : x ∈ Plane.closedSquare p s := by
    change Plane.supDist x p ≤ s
    exact hx.le
  have hxDom : x ∈ C ∪ inside C := (hwindow hxClosed).1
  exact w.pair.src_isCellDecomposition.diam_star_le
    w.pair.str_combInvariants (isBounded_union_inside hC)
    (w.pair.src_isCellDecomposition.mem_cells_carrier hxDom)
    (fun F hF hsub => w.diam_closure_face_le hs hepsilon hwindow hx hF hsub)
omit [Nonempty γ] in
theorem targetFaceMesh {bound : ℝ} (hmesh : TargetFaceMesh P bound) :
    TargetFaceMesh w.pair bound :=
  hmesh.refine w.transition.refines_tgt
end LocalGridForwardStageData
omit [Nonempty γ] in
theorem GeneratedPair.exists_localGridForwardStageData_window [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon meshEpsilon : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (_hmeshEpsilon : 0 < meshEpsilon)
    (hsource : IsConnected P.src.nonboundary) :
    Nonempty (LocalGridForwardStageData P p
      (windowRadius C windowEpsilon p) meshEpsilon) := by
  have hpC : p ∉ C := fun hpC => inside_subset_compl hp hpC
  have hs : 0 < windowRadius C windowEpsilon p :=
    windowRadius_pos hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hpC
  have hwindow : window C windowEpsilon p ⊆ (C ∪ inside C) \ C := by
    intro x hx
    have hxInside := window_subset_inside hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hC hp hwindowEpsilon hx
    exact ⟨Or.inr hxInside, inside_subset_compl hxInside⟩
  exact P.exists_localGridForwardStageData hC hs hwindow hsource
public structure QuantitativeForwardStage
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (p : Plane) (windowEpsilon meshEpsilon targetBound : ℝ) where
  forward : LocalGridForwardStageData P p
    (windowRadius C windowEpsilon p) meshEpsilon
  targetFaceMesh : TargetFaceMesh forward.pair targetBound
namespace QuantitativeForwardStage
variable {p : Plane} {windowEpsilon meshEpsilon targetBound : ℝ}
  (w : QuantitativeForwardStage P p windowEpsilon meshEpsilon targetBound)
public abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.forward.pair
public abbrev parent : γ → γ := w.forward.parent
omit [Nonempty γ] in
theorem transition : StageTransition w.pair P w.parent := w.forward.transition
theorem diam_sourceStar_le (hC : IsSeparating C)
    (hp : p ∈ inside C)
    (hwindowEpsilon : 0 < windowEpsilon) (hmeshEpsilon : 0 < meshEpsilon)
    {x : Plane} (hx : x ∈ openWindow C windowEpsilon p) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * meshEpsilon := by
  have hwindow : window C windowEpsilon p ⊆ (C ∪ inside C) \ C := by
    intro z hz
    have hzInside := window_subset_inside hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty hC hp hwindowEpsilon hz
    exact ⟨Or.inr hzInside, inside_subset_compl hzInside⟩
  exact w.forward.diam_sourceStar_le hC
    (windowRadius_pos hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty
      (fun hpC => inside_subset_compl hp hpC))
    hmeshEpsilon hwindow hx
end QuantitativeForwardStage
omit [Nonempty γ] in
theorem GeneratedPair.exists_quantitativeForwardStage [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon meshEpsilon targetBound : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (hmeshEpsilon : 0 < meshEpsilon)
    (hsource : IsConnected P.src.nonboundary)
    (hmesh : TargetFaceMesh P targetBound) :
    Nonempty (QuantitativeForwardStage P p windowEpsilon meshEpsilon targetBound) := by
  obtain ⟨w⟩ := P.exists_localGridForwardStageData_window hC hp
    hwindowEpsilon hmeshEpsilon hsource
  exact ⟨{ forward := w, targetFaceMesh := w.targetFaceMesh hmesh }⟩
public structure QuantitativeSuccessor
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (anchors : List Plane) (p : Plane)
    (windowEpsilon sourceBound targetBound : ℝ) where
  reverse : QuantitativeReverseStage P anchors targetBound
  forward : QuantitativeForwardStage reverse.pair p windowEpsilon sourceBound
    reverse.overlay.delta
namespace QuantitativeSuccessor
variable {anchors : List Plane} {p : Plane}
  {windowEpsilon sourceBound targetBound : ℝ}
  (w : QuantitativeSuccessor P anchors p windowEpsilon sourceBound targetBound)
public abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.forward.pair
public abbrev parent : γ → γ := w.reverse.parent ∘ w.forward.parent
omit [Nonempty γ] in
theorem transition : StageTransition w.pair P w.parent :=
  w.forward.transition.trans w.reverse.transition
omit [Nonempty γ] in
theorem diam_targetStar_lt {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    diam (w.pair.tgt.star σ) < targetBound := by
  have hstar := TargetFaceMesh.diam_star_lt w.forward.targetFaceMesh hσ
  linarith [w.reverse.delta_lt_half_bound]
theorem diam_sourceStar_le (hC : IsSeparating C) (hp : p ∈ inside C)
    (hwindowEpsilon : 0 < windowEpsilon) (hsourceBound : 0 < sourceBound)
    {x : Plane} (hx : x ∈ openWindow C windowEpsilon p) :
    diam (w.pair.src.star (w.pair.src.carrier x)) ≤ 2 * sourceBound :=
  w.forward.diam_sourceStar_le hC hp hwindowEpsilon hsourceBound hx
end QuantitativeSuccessor
omit [Nonempty γ] in
theorem GeneratedPair.exists_quantitativeSuccessor [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (anchors : List Plane) {p : Plane} (hp : p ∈ inside C)
    {windowEpsilon sourceBound targetBound : ℝ}
    (hwindowEpsilon : 0 < windowEpsilon) (hsourceBound : 0 < sourceBound)
    (htargetBound : 0 < targetBound) :
    Nonempty (QuantitativeSuccessor P anchors p
      windowEpsilon sourceBound targetBound) := by
  obtain ⟨r⟩ := exists_quantitativeReverseStage P
    hC hcycle anchors htargetBound
  obtain ⟨f⟩ := r.pair.exists_quantitativeForwardStage hC hp
    hwindowEpsilon hsourceBound
    r.overlay.transfer.src_isAdmissible.isConnected_nonboundary r.targetFaceMesh
  exact ⟨{ reverse := r, forward := f }⟩
end Schoenflies
end


-- === MOD: Schoenflies.QuantitativeRecursion ===
section
open Filter Metric Set
namespace Schoenflies
variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}
public structure QuantitativeSchedule (C : Set Plane) where
  centreBase : ℕ → Plane
  centreBase_mem : ∀ n, centreBase n ∈ inside C
  anchors : ℕ → List Plane
namespace QuantitativeSchedule
variable (q : QuantitativeSchedule C)
public def centre (n : ℕ) : Plane := recur q.centreBase n
theorem centre_mem (n : ℕ) : q.centre n ∈ inside C := q.centreBase_mem _
end QuantitativeSchedule
public noncomputable def dyadicScale (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹ / 2
theorem dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  rw [dyadicScale]
  positivity
theorem tendsto_dyadicScale : Tendsto dyadicScale atTop (nhds 0) := by
  change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ / 2) atTop (nhds 0)
  simpa only [zero_div] using tendsto_two_pow_neg.div_const (2 : ℝ)
public noncomputable def dyadicTargetBound (n : ℕ) : ℝ := 4 * dyadicScale n
theorem dyadicTargetBound_pos (n : ℕ) : 0 < dyadicTargetBound n :=
  mul_pos (by norm_num) (dyadicScale_pos n)
theorem tendsto_dyadicTargetBound :
    Tendsto dyadicTargetBound atTop (nhds 0) := by
  change Tendsto (fun n => 4 * dyadicScale n) atTop (nhds 0)
  simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_dyadicScale
public noncomputable def quantitativeTargetEps : ℕ → ℝ
  | 0 => 4
  | n + 1 => dyadicTargetBound n
theorem tendsto_quantitativeTargetEps :
    Tendsto quantitativeTargetEps atTop (nhds 0) := by
  apply (tendsto_add_atTop_iff_nat (f := quantitativeTargetEps) 1).mp
  simpa only [quantitativeTargetEps] using tendsto_dyadicTargetBound
variable [Infinite γ]
  (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
  (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
  (q : QuantitativeSchedule C)
public noncomputable def scheduledQuantitativeSuccessor
    (n : ℕ)
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)) :
    QuantitativeSuccessor P (q.anchors n) (q.centre n)
      (dyadicScale n) (dyadicScale n) (dyadicTargetBound n) :=
  Classical.choice (P.exists_quantitativeSuccessor hC hcycle (q.anchors n)
    (q.centre_mem n) (dyadicScale_pos n) (dyadicScale_pos n)
      (dyadicTargetBound_pos n))
public noncomputable def quantitativeStage : ℕ →
    GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  fun n => Nat.rec P₀
    (fun k P => (scheduledQuantitativeSuccessor hC hcycle q k P).pair) n
@[simp] theorem quantitativeStage_zero :
    quantitativeStage P₀ hC hcycle q 0 = P₀ := rfl
@[simp] theorem quantitativeStage_succ (n : ℕ) :
    quantitativeStage P₀ hC hcycle q (n + 1) =
      (scheduledQuantitativeSuccessor hC hcycle q n
        (quantitativeStage P₀ hC hcycle q n)).pair := by
  rfl
public noncomputable def quantitativeParent (n : ℕ) : γ → γ :=
  (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).parent
theorem quantitativeTransition (n : ℕ) :
    StageTransition
      (quantitativeStage P₀ hC hcycle q (n + 1))
      (quantitativeStage P₀ hC hcycle q n)
      (quantitativeParent P₀ hC hcycle q n) := by
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).transition
theorem quantitativeStage_diam_targetStar_lt (n : ℕ) {σ : γ}
    (hσ : σ ∈ (quantitativeStage P₀ hC hcycle q (n + 1)).str.cells) :
    diam ((quantitativeStage P₀ hC hcycle q (n + 1)).tgt.star σ) <
      dyadicTargetBound n := by
  rw [quantitativeStage_succ] at hσ ⊢
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).diam_targetStar_lt hσ
theorem quantitativeStage_diam_targetStar_le (n : ℕ) {σ : γ}
    (hσ : σ ∈ (quantitativeStage P₀ hC hcycle q n).str.cells) :
    diam ((quantitativeStage P₀ hC hcycle q n).tgt.star σ) ≤
      quantitativeTargetEps n := by
  cases n with
  | zero =>
      have hstar : P₀.tgt.star σ ⊆ Plane.closedSquare 0 1 :=
        (P₀.tgt_isCellDecomposition.star_subset_closure_domain
          P₀.str_combInvariants).trans
            (Plane.isClosed_closedSquare 0 1).closure_subset
      have hsquare : Plane.closedSquare 0 1 ⊆ ball (0 : Plane) 2 := by
        simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
          (Plane.closedSquare_subset_ball (c := (0 : Plane)) (ρ := 2) (by norm_num))
      change diam (P₀.tgt.star σ) ≤ 4
      calc
        diam (P₀.tgt.star σ) ≤ 2 * (2 : ℝ) :=
          Metric.diam_le_of_subset_closedBall (by norm_num)
            (hstar.trans (hsquare.trans ball_subset_closedBall))
        _ = 4 := by norm_num
  | succ n =>
      exact (quantitativeStage_diam_targetStar_lt P₀ hC hcycle q n hσ).le
theorem quantitativeStage_diam_sourceStar_le (n : ℕ) {x : Plane}
    (hx : x ∈ openWindow C (dyadicScale n) (q.centre n)) :
    diam ((quantitativeStage P₀ hC hcycle q (n + 1)).src.star
      ((quantitativeStage P₀ hC hcycle q (n + 1)).src.carrier x)) ≤
        2 * dyadicScale n := by
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).diam_sourceStar_le
      hC (q.centre_mem n) (dyadicScale_pos n) (dyadicScale_pos n) hx
theorem quantitativeStage_sourceStar_subset_of_le {n m : ℕ} (hnm : n ≤ m)
    {x : Plane} (hx : x ∈ C ∪ inside C) :
    (quantitativeStage P₀ hC hcycle q m).src.star
        ((quantitativeStage P₀ hC hcycle q m).src.carrier x) ⊆
      (quantitativeStage P₀ hC hcycle q n).src.star
        ((quantitativeStage P₀ hC hcycle q n).src.carrier x) := by
  induction m, hnm using Nat.le_induction with
  | base => exact subset_rfl
  | @succ m hnm ih =>
      exact ((quantitativeTransition P₀ hC hcycle q m).refines_src.star_carrier_subset
        (quantitativeStage P₀ hC hcycle q (m + 1)).str_combInvariants
        (quantitativeStage P₀ hC hcycle q m).src_isCellDecomposition
        (quantitativeStage P₀ hC hcycle q (m + 1)).src_isCellDecomposition hx).trans ih
public def QuantitativeSchedule.CentresDense (q : QuantitativeSchedule C) : Prop :=
  ∀ x ∈ inside C, ∀ δ : ℝ, 0 < δ →
    ∃ k, Plane.supDist (q.centreBase k) x < δ
public noncomputable def denseQuantitativeSchedule (hC : IsSeparating C) :
    QuantitativeSchedule C := by
  letI : Nonempty (inside C) := hC.isConnected_inside.nonempty.to_subtype
  exact
    { centreBase := fun n => (TopologicalSpace.denseSeq (inside C) n : Plane)
      centreBase_mem := fun n => (TopologicalSpace.denseSeq (inside C) n).property
      anchors := fun _ => [] }
theorem denseQuantitativeSchedule_centresDense (hC : IsSeparating C) :
    (denseQuantitativeSchedule hC).CentresDense := by
  letI : Nonempty (inside C) := hC.isConnected_inside.nonempty.to_subtype
  intro x hx δ hδ
  obtain ⟨k, hk⟩ :=
    (TopologicalSpace.denseRange_denseSeq (inside C)).exists_dist_lt
      (⟨x, hx⟩ : inside C) hδ
  refine ⟨k, lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) ?_⟩
  rw [dist_comm] at hk
  simpa only [denseQuantitativeSchedule, Subtype.dist_eq] using hk
theorem tendsto_quantitativeStage_diam_sourceStar
    (hdense : q.CentresDense) {x : Plane} (hx : x ∈ inside C) :
    Tendsto (fun n => diam ((quantitativeStage P₀ hC hcycle q n).src.star
      ((quantitativeStage P₀ hC hcycle q n).src.carrier x))) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro η hη
  have hxC : x ∉ C := fun hxC => inside_subset_compl hx hxC
  have hr : 0 < supRadius C x :=
    supRadius_pos hC.isJordanCurve.isCompact hC.isJordanCurve.nonempty hxC
  obtain ⟨k, hk⟩ := hdense x hx (supRadius C x / 8) (by positivity)
  have hthreshold : 0 < min (supRadius C x / 8) (η / 2) := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 tendsto_dyadicScale
    _ hthreshold
  obtain ⟨n, hnN₀, hncentre⟩ := exists_le_recur_eq q.centreBase k N₀
  have hnscaleDist := hN₀ n hnN₀
  have hnscale : dyadicScale n < min (supRadius C x / 8) (η / 2) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicScale_pos n)] at hnscaleDist
    exact hnscaleDist
  have hnwindow : x ∈ openWindow C (dyadicScale n) (q.centre n) := by
    apply mem_openWindow_of_supDist_lt hC.isJordanCurve.isCompact
      hC.isJordanCurve.nonempty
    · rw [QuantitativeSchedule.centre, hncentre]
      exact hk
    · exact hnscale.trans_le (min_le_left _ _)
  have hnstar := quantitativeStage_diam_sourceStar_le P₀ hC hcycle q n hnwindow
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact lt_of_le_of_lt
    (Metric.diam_mono
      (quantitativeStage_sourceStar_subset_of_le P₀ hC hcycle q hm (Or.inr hx))
      ((quantitativeStage P₀ hC hcycle q (n + 1)).src_isCellDecomposition.isBounded_star
        (quantitativeStage P₀ hC hcycle q (n + 1)).str_combInvariants
        (isBounded_union_inside hC)))
    (lt_of_le_of_lt hnstar (by
      have := hnscale.trans_le (min_le_right _ _)
      linarith))
public noncomputable def quantitativeStageSequence
    (hbase : S₀.CombInvariants) (hdense : q.CentresDense) :
    StageSequence γ S₀ C where
  stage := quantitativeStage P₀ hC hcycle q
  par := quantitativeParent P₀ hC hcycle q
  transition := quantitativeTransition P₀ hC hcycle q
  eps := quantitativeTargetEps
  diam_tgtStar_le := quantitativeStage_diam_targetStar_le P₀ hC hcycle q
  tendsto_eps := tendsto_quantitativeTargetEps
  tendsto_diam_srcStar := by
    intro x hx
    exact tendsto_quantitativeStage_diam_sourceStar P₀ hC hcycle q hdense hx
  base := hbase
  isSeparating := hC
public noncomputable def denseQuantitativeStageSequence (hbase : S₀.CombInvariants) :
    StageSequence γ S₀ C :=
  quantitativeStageSequence P₀ hC hcycle (denseQuantitativeSchedule hC) hbase
    (denseQuantitativeSchedule_centresDense hC)
end Schoenflies
end


-- === MOD: Schoenflies.InteriorHomeomorphism ===
section
open Set
namespace Schoenflies
variable {C : Set Plane}
theorem IsHomeoOn.toIsSetHomeoOn {u v : Plane → Plane} {X Y : Set Plane}
    (h : IsHomeoOn u v X Y) : IsSetHomeoOn u v X Y where
  continuousOn := h.continuousOn
  continuousOn_inv := h.continuousOn_inv
  mapsTo := h.mapsTo
  mapsTo_inv := h.mapsTo_inv
  leftInvOn := h.invOn.1
  rightInvOn := h.invOn.2
public noncomputable def prescribedAnchoredInitialData (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    AnchoredInitialData C (anchorSet hC) :=
  (exists_anchoredInitialData_of_homeo hC (anchorSet hC) u v
    hu.toIsSetHomeoOn).choose
theorem prescribedAnchoredInitialData_u (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    (prescribedAnchoredInitialData hC u v hu).toInitialData.u = u :=
  (exists_anchoredInitialData_of_homeo hC (anchorSet hC) u v
    hu.toIsSetHomeoOn).choose_spec.1
public noncomputable def prescribedJordanStageSequence (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    StageSequence InitialCell initialStructure C :=
  denseQuantitativeStageSequence
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      combInvariants_initialStructure
public noncomputable def jordanStageSequence (hC : IsJordanCurve C) :
    StageSequence InitialCell initialStructure C :=
  denseQuantitativeStageSequence (initialData hC).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      combInvariants_initialStructure
theorem exists_isHomeoOn_inside_openSquare (hC : IsJordanCurve C) :
    ∃ F G : Plane → Plane,
      IsHomeoOn F G (inside C) (Plane.openSquare 0 1) := by
  let T := jordanStageSequence hC
  exact ⟨T.limitTower.F, T.limitTower.inv, T.isHomeoOn_F⟩
public noncomputable def jordanInteriorMap (hC : IsJordanCurve C) : Plane → Plane :=
  (jordanStageSequence hC).limitTower.F
public noncomputable def jordanInteriorInv (hC : IsJordanCurve C) : Plane → Plane :=
  (jordanStageSequence hC).limitTower.inv
theorem jordanInteriorMap_isHomeoOn (hC : IsJordanCurve C) :
    IsHomeoOn (jordanInteriorMap hC) (jordanInteriorInv hC)
      (inside C) (Plane.openSquare 0 1) :=
  (jordanStageSequence hC).isHomeoOn_F
theorem jordanInteriorMap_eq_initialData_u (hC : IsJordanCurve C) :
    EqOn (jordanInteriorMap hC) (initialData hC).u C := by
  intro x hx
  let T := jordanStageSequence hC
  have hxskel : x ∈ (T.stage 0).src.skeletonSet := by
    change x ∈ (initialData hC).sourceRealization.skeletonSet
    rw [(initialData hC).sourceRealization_skeletonSet]
    exact Or.inl hx
  calc
    jordanInteriorMap hC x = (T.stage 0).homeo.toFun x :=
      T.F_eq_skelHomeo hxskel (Or.inl hx)
    _ = (initialData hC).skeletonHomeo.toFun x := by rfl
    _ = (initialData hC).u x := (initialData hC).skeletonHomeo_eq_u hx
theorem prescribedJordanStageSequence_F_eq_boundary (hC : IsJordanCurve C)
    (u v : Plane → Plane) (hu : IsHomeoOn u v C modelCurve) :
    EqOn (prescribedJordanStageSequence hC u v hu).limitTower.F u C := by
  intro x hx
  let D := prescribedAnchoredInitialData hC u v hu
  let T := prescribedJordanStageSequence hC u v hu
  have hxskel : x ∈ (T.stage 0).src.skeletonSet := by
    change x ∈ D.toInitialData.sourceRealization.skeletonSet
    rw [D.toInitialData.sourceRealization_skeletonSet]
    exact Or.inl hx
  calc
    T.limitTower.F x = (T.stage 0).homeo.toFun x :=
      T.F_eq_skelHomeo hxskel (Or.inl hx)
    _ = D.toInitialData.skeletonHomeo.toFun x := by rfl
    _ = D.toInitialData.u x := D.toInitialData.skeletonHomeo_eq_u hx
    _ = u x := by rw [prescribedAnchoredInitialData_u hC u v hu]
end Schoenflies
end


-- === MOD: Schoenflies.BoundaryAnchors ===
section
open Filter Metric Set
open scoped Graph
namespace Schoenflies
variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}
theorem CellStructure.Realization.IsAdmissible.isStageOn
    {S : CellStructure γ} {R : S.Realization}
    (h : R.IsAdmissible C (C ∪ inside C)) :
    Graph.IsStageOn R.graph R.drawing C (inside C) where
  isDrawing := R.isDrawing
  polygonal := by
    intro e he hnonboundary
    have heSkel : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at he
    apply h.isPolygonal heSkel
    intro heOuter
    apply hnonboundary
    have heOuterMap : e ∈ E(S.outerGraph.map R.pos) := by
      rw [Graph.edgeSet_map]
      exact heOuter
    rw [← h.outerSet_eq]
    exact Graph.edgeArc_subset_pointSet heOuterMap
  disjoint := Set.disjoint_left.2 fun x hxC hxInside => inside_subset_compl hxInside hxC
  vertex_mem := by
    intro x hxV hxC
    have hxDom : x ∈ C ∪ inside C := h.skeletonSet_subset
      (Graph.vertexSet_subset_pointSet hxV)
    exact hxDom.resolve_left hxC
  edge_split := by
    intro e x y hlink
    have heSkel : e ∈ E(S.skel) := by
      rw [← R.edgeSet_graph]
      exact hlink.edge_mem
    by_cases heOuter : e ∈ E(S.outerGraph)
    · have heOuterMap : e ∈ E(S.outerGraph.map R.pos) := by
        rw [Graph.edgeSet_map]
        exact heOuter
      rw [← h.outerSet_eq]
      exact Or.inl (Graph.edgeArc_subset_pointSet heOuterMap)
    · right
      obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet heSkel
      have hcell := h.cell_subset heSkel heOuter
      rw [R.cell_edge hab, union_inside_sdiff] at hcell
      rcases hlink.eq_and_eq_or_eq_and_eq (hab.map R.pos) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcell
      · simpa only [Set.pair_comm] using hcell
  isConnected_diff := by
    rw [← h.outerSet_eq]
    exact h.isConnected_nonboundary
theorem Graph.IsDrawing.exists_nonboundary_incident_of_mem_closure
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane} [G.Finite]
    (h : G.IsDrawing drawing) {c : Plane} (hcV : c ∈ V(G)) (hcC : c ∈ C)
  (hclosure : c ∈ closure (Graph.pointSet G drawing \ C)) :
    ∃ e, G.Inc e c ∧ Graph.Nonboundary drawing C e := by
  obtain ⟨r, hr, hvert, hedge⟩ := h.exists_square_at hcV
  obtain ⟨z, hzOpen, hzGraph, hzC⟩ := mem_closure_iff.1 hclosure
    (Plane.openSquare c r) (Plane.isOpen_openSquare c r) (Plane.mem_openSquare_self hr)
  have hzClosed : z ∈ Plane.closedSquare c r :=
    Plane.openSquare_subset_closedSquare c r hzOpen
  rcases hzGraph with hzV | hzE
  · have hzc : z = c := by
      by_contra hne
      exact hvert z hzV hne hzClosed
    exact absurd hcC (hzc ▸ hzC)
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    have hinc : G.Inc e c := by
      by_contra hninc
      exact Set.disjoint_left.1 (hedge e he hninc) hzClosed hze
    exact ⟨e, hinc, fun hsub => hzC (hsub hze)⟩
theorem Graph.pointSet_traceGraph_eq_interiorPart
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane}
    (h : G.IsDrawing drawing) (D : Set Plane) :
    Graph.pointSet (Graph.traceGraph G drawing D) drawing =
      Graph.interiorPart G drawing D := by
  apply Set.Subset.antisymm
  · rintro z (hzV | hzE)
    · exact Or.inl hzV
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
      obtain ⟨x, y, hxy⟩ :=
        (Graph.traceGraph G drawing D).exists_isLink_of_mem_edgeSet he
      have ht := (Graph.traceGraph_isLink D).1 hxy
      exact Or.inr (Set.mem_iUnion₂.2 ⟨e, ⟨ht.2.1.edge_mem, ht.1⟩, hze⟩)
  · rintro z (hzV | hzE)
    · exact Or.inl hzV
    · obtain ⟨e, ⟨he, heD⟩, hze⟩ := Set.mem_iUnion₂.1 hzE
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      have harc := h.edge_isArcBetween hxy
      apply Or.inr
      exact Set.mem_iUnion₂.2 ⟨e, by
        rw [Graph.edgeSet_eq_setOf_exists_isLink]
        exact ⟨x, y, (Graph.traceGraph_isLink D).2
          ⟨heD, hxy, heD harc.left_mem, heD harc.right_mem⟩⟩, hze⟩
theorem Graph.IsDrawing.isPolygonal_edgesCover_of_mem
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane}
    (h : G.IsDrawing drawing) {a b : Plane} {W : List γ}
    (hW : G.IsWalk a W b) (hne : W ≠ [])
    (hpoly : ∀ e ∈ W, IsPolygonal (Graph.edgeArc drawing e)) :
    IsPolygonal (Graph.edgesCover drawing W) := by
  induction hW with
  | nil => exact absurd rfl hne
  | @cons a c b e W hlink hW ih =>
      rcases eq_or_ne W [] with rfl | hWne
      · simpa using hpoly e (List.mem_cons_self ..)
      · rw [Graph.edgesCover_cons]
        exact (hpoly e (List.mem_cons_self ..)).union
          (ih hWne fun f hf => hpoly f (List.mem_cons_of_mem e hf))
          ⟨c, (h.edge_isArcBetween hlink).right_mem,
            hW.left_mem_edgesCover h hWne⟩
theorem Graph.IsWalk.exists_lift_map
    {α α' β : Type*} {G : Graph α β} {f : α → α'}
    (hf : Set.InjOn f V(G)) {u : α} (hu : u ∈ V(G))
    {W : List β} {y : α'} (h : (G.map f).IsWalk (f u) W y) :
    ∃ v : α, G.IsWalk u W v ∧ f v = y := by
  induction W generalizing u y with
  | nil =>
      have hy : f u = y := h.eq_of_nil
      exact ⟨u, Graph.IsWalk.nil hu, hy⟩
  | cons e W ih =>
      cases h with
      | @cons _ w _ _ _ hlink htail =>
          obtain ⟨u₀, w₀, hlink₀, hu₀, hw₀⟩ := hlink
          have huu₀ : u₀ = u := hf hlink₀.left_mem hu hu₀
          subst u₀
          subst w
          obtain ⟨v, hv, hfv⟩ := ih hlink₀.right_mem htail
          exact ⟨v, Graph.IsWalk.cons hlink₀ hv, hfv⟩
theorem Graph.IsPath.exists_lift_map
    {α α' β : Type*} {G : Graph α β} {f : α → α'}
    (hf : Set.InjOn f V(G)) {u : α} (hu : u ∈ V(G))
    {W : List β} {y : α'} (h : (G.map f).IsPath (f u) W y) :
    ∃ v : α, G.IsPath u W v ∧ f v = y := by
  induction W generalizing u y with
  | nil =>
      have hy : f u = y := h.isWalk.eq_of_nil
      exact ⟨u, Graph.IsPath.nil hu, hy⟩
  | cons e W ih =>
      cases h with
      | @cons _ w _ _ _ hlink htail hfresh =>
          obtain ⟨u₀, w₀, hlink₀, hu₀, hw₀⟩ := hlink
          have huu₀ : u₀ = u := hf hlink₀.left_mem hu hu₀
          subst u₀
          subst w
          obtain ⟨v, hv, hfv⟩ := ih hlink₀.right_mem htail
          refine ⟨v, Graph.IsPath.cons hlink₀ hv ?_, hfv⟩
          intro huTail
          apply hfresh
          rw [Graph.walkVertices_map]
          exact ⟨u, huTail, rfl⟩
theorem CellStructure.SkeletonHomeo.image_edgesCover
    {S : CellStructure γ} {R₁ R₂ : S.Realization}
    (g : CellStructure.SkeletonHomeo R₁ R₂) {W : List γ}
    (hW : ∀ e ∈ W, e ∈ E(S.skel)) :
    g.toFun '' Graph.edgesCover R₁.drawing W = Graph.edgesCover R₂.drawing W := by
  induction W with
  | nil => simp
  | cons e W ih =>
      rw [Graph.edgesCover_cons, Graph.edgesCover_cons, Set.image_union,
        g.edgeArc_image (hW e (List.mem_cons_self ..)),
        ih (fun f hf => hW f (List.mem_cons_of_mem e hf))]
theorem Graph.IsStageOn.exists_crosscut_path
    {G : Graph Plane γ} {drawing : γ → ℝ → Plane} [G.Finite]
    (h : G.IsStageOn drawing C (inside C)) (hC : IsJordanCurve C)
    {a b : Plane} (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (ha : ∃ e, G.Inc e a ∧ Graph.Nonboundary drawing C e)
    (hb : ∃ e, G.Inc e b ∧ Graph.Nonboundary drawing C e) :
    ∃ W : List γ, G.IsPath a W b ∧
      (∀ e ∈ W, Graph.Nonboundary drawing C e) ∧
      IsCrosscut C (Graph.edgesCover drawing W) a b := by
  classical
  by_cases hbig : ∃ (e : γ) (x y : Plane),
      G.IsLink e x y ∧ Graph.Nonboundary drawing C e ∧ x ∈ C ∧ y ∈ C
  · obtain ⟨e, x, y, hlink, hnonboundary, hxC, hyC⟩ := hbig
    have hlab : G.IsLink e a b :=
      h.isLink_of_ends_mem hlink hnonboundary hxC hyC hab ha hb
    have hpath : G.IsPath a [e] b := Graph.IsPath.single hlab hab
    have hpoly : IsPolygonal (Graph.edgesCover drawing [e]) := by
      rw [Graph.edgesCover_cons, Graph.edgesCover_nil, union_empty]
      exact h.polygonal hlab.edge_mem hnonboundary
    have hinter : Graph.edgesCover drawing [e] \ {a, b} ⊆ inside C := by
      rw [Graph.edgesCover_cons, Graph.edgesCover_nil, union_empty]
      rcases h.edge_split hlab with houter | hinter
      · exact absurd houter hnonboundary
      · exact hinter
    exact ⟨[e], hpath, fun f hf => by
        have hfe : f = e := by simpa using hf
        subst f
        exact hnonboundary,
      ⟨hC, h.isDrawing.path_isArcBetween hpath (by simp), hpoly,
        haC, hbC, hinter⟩⟩
  · have hcase : ∀ ⦃e : γ⦄ ⦃x y : Plane⦄, G.IsLink e x y →
        Graph.Nonboundary drawing C e → x ∈ C → y ∉ C :=
      fun e x y hlink hnonboundary hxC hyC =>
        hbig ⟨e, x, y, hlink, hnonboundary, hxC, hyC⟩
    obtain ⟨ea, ⟨ya, hla⟩, hanb⟩ := ha
    obtain ⟨eb, ⟨yb, hlb⟩, hbnb⟩ := hb
    have hyaD : ya ∈ inside C :=
      h.vertex_mem hla.right_mem (hcase hla hanb haC)
    have hybD : yb ∈ inside C :=
      h.vertex_mem hlb.right_mem (hcase hlb hbnb hbC)
    let K := Graph.traceGraph G drawing (inside C)
    have hKle : K ≤ G := Graph.traceGraph_le _
    letI : K.Finite := Graph.Finite.of_le hKle
    have hKpoint : Graph.pointSet K drawing =
        Graph.interiorPart G drawing (inside C) :=
      Graph.pointSet_traceGraph_eq_interiorPart h.isDrawing (inside C)
    have hyaK : ya ∈ V(K) := by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hla.right_mem, hyaD⟩
    have hybK : yb ∈ V(K) := by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hlb.right_mem, hybD⟩
    have hKconn : K.Connected := Graph.connected_of_isPreconnected_pointSet
      (h.isDrawing.mono hKle)
      (hKpoint.symm ▸ h.isPreconnected_interiorPart hcase) ⟨ya, hyaK⟩
    obtain ⟨W, hWK⟩ := hKconn.exists_isPath hyaK hybK
    have hWG : G.IsPath ya W yb := hWK.mono hKle
    have hybne : yb ≠ b := fun heq =>
      h.notMem_of_mem_curve hbC (heq ▸ hybD)
    have hlast : G.IsPath yb [eb] b := Graph.IsPath.single hlb.symm hybne
    have htail : G.IsPath ya (W ++ [eb]) b := by
      apply hWG.append hlast
      intro y hyW hyLast
      have hyK : y ∈ V(K) := by
        rw [Graph.walkVertices_congr_of_le hKle
          (fun e he => hWK.edge_mem he)] at hyW
        exact Graph.walkVertices_subset_vertexSet hWK.left_mem hyW
      have hyD : y ∈ inside C := by
        rw [Graph.traceGraph_vertexSet] at hyK
        exact hyK.2
      rcases Graph.mem_walkVertices_iff.1 hyLast with rfl | hyCovered
      · rfl
      · obtain ⟨e, he, hinc⟩ := hyCovered
        have heq : e = eb := by simpa using he
        subst e
        rcases hinc.eq_or_eq_of_isLink hlb with rfl | rfl
        · exact absurd hbC (h.notMem_curve hyD)
        · rfl
    have hafresh : a ∉ G.walkVertices ya (W ++ [eb]) := by
      intro haTail
      rcases Graph.mem_walkVertices_iff.1 haTail with haya | haCovered
      · exact h.notMem_of_mem_curve haC (haya ▸ hyaD)
      · rw [Graph.coveredVertices_append] at haCovered
        rcases haCovered with haW | haeb
        · have haK : a ∈ V(K) := by
            have hcoverEq : G.coveredVertices W = K.coveredVertices W :=
              Graph.coveredVertices_congr_of_le hKle (fun e he => hWK.edge_mem he)
            exact Graph.coveredVertices_subset_vertexSet (hcoverEq ▸ haW)
          rw [Graph.traceGraph_vertexSet] at haK
          exact h.notMem_of_mem_curve haC haK.2
        · obtain ⟨e, he, hinc⟩ := haeb
          have heq : e = eb := by simpa using he
          subst e
          rcases hinc.eq_or_eq_of_isLink hlb with heq | heq
          · exact hab heq
          · exact h.notMem_of_mem_curve haC (heq ▸ hybD)
    let Wfull := ea :: (W ++ [eb])
    have hfull : G.IsPath a Wfull b := Graph.IsPath.cons hla htail hafresh
    have hfullne : Wfull ≠ [] := List.cons_ne_nil _ _
    have hWnonboundary : ∀ e ∈ Wfull, Graph.Nonboundary drawing C e := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hanb
      rcases List.mem_append.1 he with heW | heLast
      · have heK := hWK.edge_mem heW
        obtain ⟨x, y, hxyK⟩ := K.exists_isLink_of_mem_edgeSet heK
        have ht := (Graph.traceGraph_isLink (inside C)).1 hxyK
        intro houter
        have hxArc := (h.isDrawing.edge_isArcBetween ht.2.1).left_mem
        exact h.notMem_of_mem_curve (houter hxArc) (ht.1 hxArc)
      · have heq : e = eb := by simpa using heLast
        exact heq ▸ hbnb
    have hpoly : IsPolygonal (Graph.edgesCover drawing Wfull) :=
      Graph.IsDrawing.isPolygonal_edgesCover_of_mem h.isDrawing hfull.isWalk hfullne
        (fun e he => h.polygonal (hfull.edge_mem he) (hWnonboundary e he))
    have hinter : Graph.edgesCover drawing Wfull \ {a, b} ⊆ inside C := by
      rintro z ⟨hzCover, hzab⟩
      apply h.pointSet_diff_subset
      refine ⟨Graph.edgesCover_subset_pointSet
        (fun e he => hfull.edge_mem he) hzCover, fun hzC => ?_⟩
      obtain ⟨e, he, hze⟩ := Graph.mem_edgesCover_iff.1 hzCover
      rcases List.mem_cons.1 he with rfl | he
      · rcases h.edgeArc_inter_curve hla hanb ⟨hze, hzC⟩ with rfl | rfl
        · exact hzab (Or.inl rfl)
        · exact h.notMem_of_mem_curve hzC hyaD
      · rcases List.mem_append.1 he with heW | heLast
        · have heK := hWK.edge_mem heW
          obtain ⟨x, y, hxyK⟩ := K.exists_isLink_of_mem_edgeSet heK
          have ht := (Graph.traceGraph_isLink (inside C)).1 hxyK
          exact h.notMem_of_mem_curve hzC (ht.1 hze)
        · have heq : e = eb := by simpa using heLast
          subst e
          rcases h.edgeArc_inter_curve hlb hbnb ⟨hze, hzC⟩ with rfl | rfl
          · exact hzab (Or.inr rfl)
          · exact h.notMem_of_mem_curve hzC hybD
    exact ⟨Wfull, hfull, hWnonboundary,
      ⟨hC, h.isDrawing.path_isArcBetween hfull hfullne, hpoly,
        haC, hbC, hinter⟩⟩
theorem exists_halfSpoke_tail {N : ℕ} (hN : 2 ≤ N) (z : Plane)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ A : Set Plane, A ⊆ halfSpoke N z ∧ IsPreconnected A ∧ A ⊆ ball z delta ∧
      z ∈ closure A := by
  let f : ℝ → Plane := fun t => t • z
  have hf : Continuous f := continuous_id.smul continuous_const
  obtain ⟨kappa, hkappa, hclose⟩ :=
    Metric.continuousAt_iff.1 hf.continuousAt delta hdelta
  let mu : ℝ := min ((1 - (N : ℝ)⁻¹) / 2) (kappa / 2)
  have hinv : (N : ℝ)⁻¹ < 1 := inv_cast_lt_one hN
  have hmu : 0 < mu := by
    apply lt_min
    · linarith
    · linarith
  have hmugap : mu ≤ (1 - (N : ℝ)⁻¹) / 2 := min_le_left _ _
  have hmukappa : mu ≤ kappa / 2 := min_le_right _ _
  let a : ℝ := 1 - mu
  have ha : a < 1 := by simp only [a]; linarith
  have hinva : (N : ℝ)⁻¹ ≤ a := by simp only [a]; linarith
  refine ⟨f '' Ico a 1, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact smul_mem_halfSpoke (hinva.trans ht.1) ht.2 z
  · exact ((isConnected_Ico ha).image f hf.continuousOn).isPreconnected
  · rintro y ⟨t, ht, rfl⟩
    rw [mem_ball]
    have htmu : 1 - t ≤ mu := by
      have := ht.1
      simp only [a] at this
      linarith
    have htkappa : dist t 1 < kappa := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
      linarith
    simpa only [f, one_smul] using hclose htkappa
  · have h1cl : (1 : ℝ) ∈ closure (Ico a 1) := by
      rw [closure_Ico ha.ne]
      exact ⟨ha.le, le_rfl⟩
    have hclosure := mem_closure_image hf.continuousAt h1cl
    simpa only [f, one_smul] using hclosure
public def quantitativeFreshTargetSet [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) : Set Plane :=
  {z | ∃ n, z ∈ (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.fresh}
theorem quantitativeFreshTargetSet_subset [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) :
    quantitativeFreshTargetSet P₀ hC hcycle q ⊆ modelCurve := by
  rintro z ⟨n, hn⟩
  exact (scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.fresh_mem z hn
theorem quantitativeFresh_halfSpoke_subset_targetSkeleton [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) {n : ℕ} {z : Plane}
    (hz : z ∈ (scheduledQuantitativeSuccessor hC hcycle q n
      (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.fresh) :
    halfSpoke (meshCount ((scheduledQuantitativeSuccessor hC hcycle q n
      (quantitativeStage P₀ hC hcycle q n)).reverse.overlay.delta)) z ⊆
      (quantitativeStage P₀ hC hcycle q (n + 1)).tgt.skeletonSet := by
  let w := scheduledQuantitativeSuccessor hC hcycle q n
    (quantitativeStage P₀ hC hcycle q n)
  rw [quantitativeStage_succ]
  change halfSpoke (meshCount w.reverse.overlay.delta) z ⊆ w.pair.tgt.skeletonSet
  intro y hy
  apply w.forward.transition.targetSkeletonSet_subset
  have hyMesh : y ∈ Graph.pointSet
      (squareMesh w.reverse.overlay.delta w.reverse.overlay.fresh (q.anchors n))
      segmentDrawing := by
    rw [squareMesh_pointSet]
    exact spokePiece_seg_subset_cover (two_le_meshCount w.reverse.overlay.delta) hz
      (halfSpoke_subset (two_le_meshCount w.reverse.overlay.delta) z hy)
  have hyOverlay := w.reverse.cover.squareMesh_subset_meshOverlay
    w.reverse.overlay.delta w.reverse.overlay.fresh (q.anchors n) hyMesh
  rw [w.reverse.overlay.transfer.skeletonSet_eq, Graph.pointSet_relabelEdges]
  exact hyOverlay
theorem quantitativeFreshTargetSet_dense [Infinite γ]
    (P₀ : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hC : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (q : QuantitativeSchedule C) :
    modelCurve ⊆ closure (quantitativeFreshTargetSet P₀ hC hcycle q) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 tendsto_dyadicTargetBound η hη
  let w := scheduledQuantitativeSuccessor hC hcycle q N
    (quantitativeStage P₀ hC hcycle q N)
  obtain ⟨z, hz, hxz⟩ := w.reverse.overlay.fresh_net x hx
  have hboundDist := hN N le_rfl
  have hbound : dyadicTargetBound N < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicTargetBound_pos N)] at hboundDist
    exact hboundDist
  exact ⟨z, ⟨N, hz⟩,
    lt_trans hxz (lt_trans w.reverse.delta_lt_half_bound (by linarith))⟩
variable {u v : Plane → Plane} (hC : IsJordanCurve C)
  (hu : IsHomeoOn u v C modelCurve)
public noncomputable def prescribedTargetAnchorSet : Set Plane :=
  let hsep := jordan_curve_theorem hC
  quantitativeFreshTargetSet
    (prescribedAnchoredInitialData hC u v hu).generatedPair hsep
      outerEdgesFormCycle_initialStructure (denseQuantitativeSchedule hsep)
public noncomputable def prescribedSourceAnchorSet : Set Plane :=
  v '' prescribedTargetAnchorSet hC hu
theorem prescribedTargetAnchorSet_subset :
    prescribedTargetAnchorSet hC hu ⊆ modelCurve := by
  exact quantitativeFreshTargetSet_subset
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC))
theorem prescribedTargetAnchorSet_dense :
    modelCurve ⊆ closure (prescribedTargetAnchorSet hC hu) := by
  exact quantitativeFreshTargetSet_dense
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC))
theorem prescribedSourceAnchorSet_subset :
    prescribedSourceAnchorSet hC hu ⊆ C := by
  rintro x ⟨z, hz, rfl⟩
  exact hu.mapsTo_inv (prescribedTargetAnchorSet_subset hC hu hz)
theorem IsHomeoOn.subset_closure_image_inv
    {f g : Plane → Plane} {s t A : Set Plane}
    (h : IsHomeoOn f g s t) (hA : A ⊆ t) (hdense : t ⊆ closure A) :
    s ⊆ closure (g '' A) := by
  intro x hx
  have hfx : f x ∈ t := h.mapsTo hx
  have hcont : ContinuousWithinAt g A (f x) :=
    (h.continuousOn_inv (f x) hfx).mono hA
  have hcl : g (f x) ∈ closure (g '' A) :=
    hcont.mem_closure_image (hdense hfx)
  rwa [h.invOn.1 hx] at hcl
theorem prescribedSourceAnchorSet_dense :
    C ⊆ closure (prescribedSourceAnchorSet hC hu) := by
  exact IsHomeoOn.subset_closure_image_inv hu
    (prescribedTargetAnchorSet_subset hC hu)
    (prescribedTargetAnchorSet_dense hC hu)
theorem prescribedJordanStage_homeo_eq_boundary (n : ℕ) :
    EqOn ((prescribedJordanStageSequence hC u v hu).stage n).homeo.toFun u C := by
  intro x hx
  let T := prescribedJordanStageSequence hC u v hu
  have hxouter : x ∈ (T.stage n).src.outerSet := by
    rw [(T.stage n).src_isWeaklyAdmissible.outerSet_eq]
    exact hx
  have hxskel : x ∈ (T.stage n).src.skeletonSet :=
    (T.stage n).src.outerSet_subset_skeletonSet hxouter
  exact (T.F_eq_skelHomeo hxskel (Or.inl hx)).symm.trans
    (prescribedJordanStageSequence_F_eq_boundary hC u v hu hx)
theorem prescribedJordanStage_invFun_eq_boundaryInv (n : ℕ) {z : Plane}
    (hz : z ∈ modelCurve) :
    ((prescribedJordanStageSequence hC u v hu).stage n).homeo.invFun z = v z := by
  let T := prescribedJordanStageSequence hC u v hu
  let x := (T.stage n).homeo.invFun z
  have hzouter : z ∈ (T.stage n).tgt.outerSet := by
    rw [(T.stage n).tgt_isWeaklyAdmissible.outerSet_eq]
    exact hz
  have hzskel : z ∈ (T.stage n).tgt.skeletonSet :=
    (T.stage n).tgt.outerSet_subset_skeletonSet hzouter
  have hxouter : x ∈ (T.stage n).src.outerSet := by
    rw [← (T.stage n).homeo.symm.image_outerSet]
    exact ⟨z, hzouter, rfl⟩
  have hxC : x ∈ C := by
    rw [(T.stage n).src_isWeaklyAdmissible.outerSet_eq] at hxouter
    exact hxouter
  apply hu.injOn hxC (hu.mapsTo_inv hz)
  calc
    u x = (T.stage n).homeo.toFun x :=
      (prescribedJordanStage_homeo_eq_boundary hC hu n hxC).symm
    _ = z := (T.stage n).homeo.rightInvOn hzskel
    _ = u (v z) := (hu.invOn.2 hz).symm
theorem prescribedJordanStage_succ_src_isAdmissible (n : ℕ) :
    ((prescribedJordanStageSequence hC u v hu).stage (n + 1)).src.IsAdmissible
      C (C ∪ inside C) := by
  change (quantitativeStage
    (prescribedAnchoredInitialData hC u v hu).generatedPair
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) (n + 1)).src.IsAdmissible
      C (C ∪ inside C)
  rw [quantitativeStage_succ]
  exact (scheduledQuantitativeSuccessor
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) n
    (quantitativeStage
      (prescribedAnchoredInitialData hC u v hu).generatedPair
      (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC)) n)).forward.forward.src_isAdmissible
theorem prescribedSourceAnchorSet_stageWitness {c : Plane}
    (hc : c ∈ prescribedSourceAnchorSet hC hu) :
    ∃ n z, z ∈ (scheduledQuantitativeSuccessor
        (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
        (denseQuantitativeSchedule (jordan_curve_theorem hC)) n
        ((prescribedJordanStageSequence hC u v hu).stage n)).reverse.overlay.fresh ∧
      c = v z ∧
      ((prescribedJordanStageSequence hC u v hu).stage n).homeo.invFun z = c := by
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, z, hn, rfl, ?_⟩
  apply prescribedJordanStage_invFun_eq_boundaryInv hC hu n
  exact prescribedTargetAnchorSet_subset hC hu ⟨n, hn⟩
theorem prescribedSourceAnchorSet_stageClosure {c : Plane}
    (hc : c ∈ prescribedSourceAnchorSet hC hu) :
    ∃ n, c ∈ closure
      (((prescribedJordanStageSequence hC u v hu).stage (n + 1)).src.skeletonSet \ C) := by
  obtain ⟨n, z, hz, hcz, -⟩ := prescribedSourceAnchorSet_stageWitness hC hu hc
  let T := prescribedJordanStageSequence hC u v hu
  let w := scheduledQuantitativeSuccessor
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) n (T.stage n)
  change z ∈ w.reverse.overlay.fresh at hz
  have hzCurve : z ∈ modelCurve := w.reverse.overlay.fresh_mem z hz
  have hhalf : halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (T.stage (n + 1)).tgt.skeletonSet := by
    change halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (quantitativeStage
        (prescribedAnchoredInitialData hC u v hu).generatedPair
        (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
        (denseQuantitativeSchedule (jordan_curve_theorem hC)) (n + 1)).tgt.skeletonSet
    exact quantitativeFresh_halfSpoke_subset_targetSkeleton
      (prescribedAnchoredInitialData hC u v hu).generatedPair
      (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC)) hz
  have hzSkel : z ∈ (T.stage (n + 1)).tgt.skeletonSet := by
    have hzOuter : z ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [(T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hzCurve
    exact (T.stage (n + 1)).tgt.outerSet_subset_skeletonSet hzOuter
  obtain ⟨A, hAhalf, -, -, hzA⟩ := exists_halfSpoke_tail
    (two_le_meshCount w.reverse.overlay.delta) z one_pos
  have hzHalf : z ∈ closure (halfSpoke (meshCount w.reverse.overlay.delta) z) :=
    closure_mono hAhalf hzA
  have hInvImage : (T.stage (n + 1)).homeo.invFun ''
      halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
        (T.stage (n + 1)).src.skeletonSet \ C := by
    rintro x ⟨y, hyHalf, rfl⟩
    have hySkel : y ∈ (T.stage (n + 1)).tgt.skeletonSet := hhalf hyHalf
    have hxSkel : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.skeletonSet := by
      rw [← (T.stage (n + 1)).homeo.symm.image_skeletonSet]
      exact ⟨y, hySkel, rfl⟩
    refine ⟨hxSkel, fun hxC => ?_⟩
    have hxOuter : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.outerSet := by
      rw [(T.stage (n + 1)).src_isWeaklyAdmissible.outerSet_eq]
      exact hxC
    have hyOuter : y ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [← (T.stage (n + 1)).homeo.image_outerSet]
      exact ⟨(T.stage (n + 1)).homeo.invFun y, hxOuter,
        (T.stage (n + 1)).homeo.rightInvOn hySkel⟩
    have hyCurve : y ∈ modelCurve := by
      rw [← (T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hyOuter
    exact halfSpoke_disjoint_modelCurve
      (two_le_meshCount w.reverse.overlay.delta) hzCurve y hyHalf hyCurve
  have hInvClosure : (T.stage (n + 1)).homeo.invFun z ∈ closure
      ((T.stage (n + 1)).homeo.invFun ''
        halfSpoke (meshCount w.reverse.overlay.delta) z) := by
    have hcont :=
      ((T.stage (n + 1)).homeo.continuousOn_invFun z hzSkel).mono hhalf
    exact ContinuousWithinAt.mem_closure_image hcont hzHalf
  refine ⟨n, ?_⟩
  have hcInv : (T.stage (n + 1)).homeo.invFun z = c := by
    rw [prescribedJordanStage_invFun_eq_boundaryInv hC hu (n + 1) hzCurve, ← hcz]
  rw [← hcInv]
  exact closure_mono hInvImage hInvClosure
theorem prescribedSourceAnchorSet_hasSpokes :
    HasSpokes C (prescribedSourceAnchorSet hC hu) u
      (prescribedJordanStageSequence hC u v hu).limitTower.F := by
  intro c hc epsilon hepsilon
  obtain ⟨n, z, hz, hcz, -⟩ := prescribedSourceAnchorSet_stageWitness hC hu hc
  let T := prescribedJordanStageSequence hC u v hu
  let w := scheduledQuantitativeSuccessor
    (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
    (denseQuantitativeSchedule (jordan_curve_theorem hC)) n (T.stage n)
  change z ∈ w.reverse.overlay.fresh at hz
  have hzCurve : z ∈ modelCurve := w.reverse.overlay.fresh_mem z hz
  have hhalf : halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (T.stage (n + 1)).tgt.skeletonSet := by
    change halfSpoke (meshCount w.reverse.overlay.delta) z ⊆
      (quantitativeStage
        (prescribedAnchoredInitialData hC u v hu).generatedPair
        (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
        (denseQuantitativeSchedule (jordan_curve_theorem hC)) (n + 1)).tgt.skeletonSet
    exact quantitativeFresh_halfSpoke_subset_targetSkeleton
      (prescribedAnchoredInitialData hC u v hu).generatedPair
      (jordan_curve_theorem hC) outerEdgesFormCycle_initialStructure
      (denseQuantitativeSchedule (jordan_curve_theorem hC)) hz
  have hzSkel : z ∈ (T.stage (n + 1)).tgt.skeletonSet := by
    have hzOuter : z ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [(T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hzCurve
    exact (T.stage (n + 1)).tgt.outerSet_subset_skeletonSet hzOuter
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousWithinAt_iff.1
    ((T.stage (n + 1)).homeo.continuousOn_invFun z hzSkel) epsilon hepsilon
  obtain ⟨A, hAhalf, hAconn, hAball, hzcl⟩ :=
    exists_halfSpoke_tail (two_le_meshCount w.reverse.overlay.delta) z hdelta
  have hAskel : A ⊆ (T.stage (n + 1)).tgt.skeletonSet := hAhalf.trans hhalf
  let J : Set Plane := (T.stage (n + 1)).homeo.invFun '' A
  have hJinside : J ⊆ inside C := by
    rintro x ⟨y, hyA, rfl⟩
    have hySkel : y ∈ (T.stage (n + 1)).tgt.skeletonSet := hAskel hyA
    have hxSkel : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.skeletonSet := by
      rw [← (T.stage (n + 1)).homeo.symm.image_skeletonSet]
      exact ⟨y, hySkel, rfl⟩
    have hxDom : (T.stage (n + 1)).homeo.invFun y ∈ C ∪ inside C :=
      (T.stage (n + 1)).src_isCellDecomposition.skeletonSet_subset_domain hxSkel
    apply hxDom.resolve_left
    intro hxC
    have hxOuter : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.outerSet := by
      rw [(T.stage (n + 1)).src_isWeaklyAdmissible.outerSet_eq]
      exact hxC
    have hyOuter : y ∈ (T.stage (n + 1)).tgt.outerSet := by
      rw [← (T.stage (n + 1)).homeo.image_outerSet]
      exact ⟨(T.stage (n + 1)).homeo.invFun y, hxOuter,
        (T.stage (n + 1)).homeo.rightInvOn hySkel⟩
    have hyCurve : y ∈ modelCurve := by
      rw [← (T.stage (n + 1)).tgt_isWeaklyAdmissible.outerSet_eq]
      exact hyOuter
    exact halfSpoke_disjoint_modelCurve
      (two_le_meshCount w.reverse.overlay.delta) hzCurve y (hAhalf hyA) hyCurve
  have hJconn : IsPreconnected J := by
    exact hAconn.image (T.stage (n + 1)).homeo.invFun
      ((T.stage (n + 1)).homeo.continuousOn_invFun.mono hAskel)
  have hstageInv : (T.stage (n + 1)).homeo.invFun z = v z :=
    prescribedJordanStage_invFun_eq_boundaryInv hC hu (n + 1) hzCurve
  have hJball : J ⊆ ball c epsilon := by
    rintro x ⟨y, hyA, rfl⟩
    rw [mem_ball, hcz, ← hstageInv]
    exact hclose (hAskel hyA) (hAball hyA)
  have hccl : c ∈ closure J := by
    have hcont :=
      ((T.stage (n + 1)).homeo.continuousOn_invFun z hzSkel).mono hAskel
    have hcl := ContinuousWithinAt.mem_closure_image hcont hzcl
    rw [hstageInv, ← hcz] at hcl
    exact hcl
  have hAim : A ⊆ T.limitTower.F '' J := by
    intro y hyA
    have hySkel : y ∈ (T.stage (n + 1)).tgt.skeletonSet := hAskel hyA
    have hxSkel : (T.stage (n + 1)).homeo.invFun y ∈
        (T.stage (n + 1)).src.skeletonSet := by
      rw [← (T.stage (n + 1)).homeo.symm.image_skeletonSet]
      exact ⟨y, hySkel, rfl⟩
    have hxDom : (T.stage (n + 1)).homeo.invFun y ∈ C ∪ inside C :=
      (T.stage (n + 1)).src_isCellDecomposition.skeletonSet_subset_domain hxSkel
    refine ⟨(T.stage (n + 1)).homeo.invFun y, ⟨y, hyA, rfl⟩, ?_⟩
    rw [T.F_eq_skelHomeo hxSkel hxDom,
      (T.stage (n + 1)).homeo.rightInvOn hySkel]
  have huc : u c = z := by
    rw [hcz]
    exact hu.invOn.2 hzCurve
  refine ⟨J, hJinside, hJconn, hJball, hccl, ?_⟩
  rw [huc]
  exact closure_mono hAim hzcl
theorem prescribedSourceAnchorSet_hasAnchorCrosscuts :
    HasAnchorCrosscuts C (prescribedSourceAnchorSet hC hu) u
      (prescribedJordanStageSequence hC u v hu).limitTower.F := by
  classical
  intro a b ha hb hab
  have haC : a ∈ C := prescribedSourceAnchorSet_subset hC hu ha
  have hbC : b ∈ C := prescribedSourceAnchorSet_subset hC hu hb
  obtain ⟨na, hacl⟩ := prescribedSourceAnchorSet_stageClosure hC hu ha
  obtain ⟨nb, hbcl⟩ := prescribedSourceAnchorSet_stageClosure hC hu hb
  let T := prescribedJordanStageSequence hC u v hu
  let N := max na nb
  let P := T.stage (N + 1)
  have hna : na + 1 ≤ N + 1 := Nat.add_le_add_right (Nat.le_max_left na nb) 1
  have hnb : nb + 1 ≤ N + 1 := Nat.add_le_add_right (Nat.le_max_right na nb) 1
  have haclP : a ∈ closure (P.src.skeletonSet \ C) := by
    apply closure_mono ?_ hacl
    rintro x ⟨hx, hxC⟩
    exact ⟨T.limitTower.skeletonSet_mono_le hna hx, hxC⟩
  have hbclP : b ∈ closure (P.src.skeletonSet \ C) := by
    apply closure_mono ?_ hbcl
    rintro x ⟨hx, hxC⟩
    exact ⟨T.limitTower.skeletonSet_mono_le hnb hx, hxC⟩
  have haSkel : a ∈ P.src.skeletonSet := by
    apply P.src.outerSet_subset_skeletonSet
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact haC
  have hbSkel : b ∈ P.src.skeletonSet := by
    apply P.src.outerSet_subset_skeletonSet
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hbC
  obtain ⟨r⟩ := P.exists_subdivideSetData ((Set.finite_singleton b).insert a) (by
    rintro x (rfl | rfl)
    · exact haSkel
    · exact hbSkel)
  have haV : a ∈ V(r.pair.src.graph) := r.vertexSet_subset (Or.inl rfl)
  have hbV : b ∈ V(r.pair.src.graph) := r.vertexSet_subset (Or.inr rfl)
  have haclr : a ∈ closure (r.pair.src.skeletonSet \ C) := by
    rw [r.skeletonSet_eq]
    exact haclP
  have hbclr : b ∈ closure (r.pair.src.skeletonSet \ C) := by
    rw [r.skeletonSet_eq]
    exact hbclP
  have hPAdmissible : P.src.IsAdmissible C (C ∪ inside C) :=
    prescribedJordanStage_succ_src_isAdmissible hC hu N
  have hrAdmissible : r.pair.src.IsAdmissible C (C ∪ inside C) := by
    apply r.pair.src_isAdmissible
    rw [r.pair.src_nonboundary_eq, r.skeletonSet_eq, ← P.src_nonboundary_eq]
    exact hPAdmissible.isConnected_nonboundary
  have hrTargetAdmissible :
      r.pair.tgt.IsAdmissible modelCurve (Plane.closedSquare 0 1) :=
    r.pair.tgt_isAdmissible hrAdmissible.isConnected_nonboundary
  letI : r.pair.src.graph.Finite := CellStructure.Realization.finite_graph r.pair.src
  have hsourceStage := hrAdmissible.isStageOn
  have htargetStage : Graph.IsStageOn r.pair.tgt.graph r.pair.tgt.drawing
      modelCurve (inside modelCurve) := by
    apply CellStructure.Realization.IsAdmissible.isStageOn
    rw [modelCurve_union_inside]
    exact hrTargetAdmissible
  obtain ⟨ea, hea⟩ :=
    Graph.IsDrawing.exists_nonboundary_incident_of_mem_closure
      (G := r.pair.src.graph) (drawing := r.pair.src.drawing) (C := C)
      r.pair.src.isDrawing haV haC haclr
  obtain ⟨eb, heb⟩ :=
    Graph.IsDrawing.exists_nonboundary_incident_of_mem_closure
      (G := r.pair.src.graph) (drawing := r.pair.src.drawing) (C := C)
      r.pair.src.isDrawing hbV hbC hbclr
  obtain ⟨W, hWsrc, hWnonboundary, hPcross⟩ :=
    Graph.IsStageOn.exists_crosscut_path hsourceStage hC hab haC hbC
      ⟨ea, hea⟩ ⟨eb, heb⟩
  let Q : Set Plane := Graph.edgesCover r.pair.src.drawing W
  let Q' : Set Plane := r.pair.homeo.toFun '' Q
  have hQSkel : Q ⊆ r.pair.src.skeletonSet :=
    Graph.edgesCover_subset_pointSet (fun e he => hWsrc.edge_mem he)
  have hWedge : ∀ e ∈ W, e ∈ E(r.pair.str.skel) := by
    intro e he
    rw [← r.pair.src.edgeSet_graph]
    exact hWsrc.edge_mem he
  have hWnotOuter : ∀ e ∈ W, e ∉ E(r.pair.str.outerGraph) := by
    intro e he heOuter
    apply hWnonboundary e he
    intro x hx
    have hxOuter : x ∈ r.pair.src.outerSet :=
      Graph.edgeArc_subset_pointSet (by
        rw [Graph.edgeSet_map]
        exact heOuter) hx
    rwa [r.pair.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
  rw [CellStructure.Realization.vertexSet_graph] at haV hbV
  obtain ⟨alpha, halpha, halphaPos⟩ := haV
  obtain ⟨beta, hbeta, hbetaPos⟩ := hbV
  have hsrcPathMapped : (r.pair.str.skel.map r.pair.src.pos).IsPath
      (r.pair.src.pos alpha) W (r.pair.src.pos beta) := by
    rw [halphaPos, hbetaPos]
    exact hWsrc
  obtain ⟨beta', hAbstractPath, hbeta'Pos⟩ :=
    Graph.IsPath.exists_lift_map r.pair.src.injOn_pos halpha hsrcPathMapped
  have hbeta'eq : beta' = beta :=
    r.pair.src.injOn_pos hAbstractPath.right_mem hbeta hbeta'Pos
  subst beta'
  have htargetPath : r.pair.tgt.graph.IsPath
      (r.pair.tgt.pos alpha) W (r.pair.tgt.pos beta) := by
    exact Graph.IsPath.map r.pair.tgt.injOn_pos hAbstractPath
  have htargetPoly : IsPolygonal (Graph.edgesCover r.pair.tgt.drawing W) :=
    Graph.IsDrawing.isPolygonal_edgesCover_of_mem r.pair.tgt.isDrawing
      htargetPath.isWalk (hWsrc.ne_nil hab) (fun e he =>
        hrTargetAdmissible.isPolygonal (hWedge e he) (hWnotOuter e he))
  have hQ'image : Q' = Graph.edgesCover r.pair.tgt.drawing W := by
    exact CellStructure.SkeletonHomeo.image_edgesCover r.pair.homeo hWedge
  have hga : r.pair.homeo.toFun a = u a := by
    calc
      r.pair.homeo.toFun a = P.homeo.toFun a := r.homeo_eqOn haSkel
      _ = u a := prescribedJordanStage_homeo_eq_boundary hC hu (N + 1) haC
  have hgb : r.pair.homeo.toFun b = u b := by
    calc
      r.pair.homeo.toFun b = P.homeo.toFun b := r.homeo_eqOn hbSkel
      _ = u b := prescribedJordanStage_homeo_eq_boundary hC hu (N + 1) hbC
  have hQ'target : IsCrosscut modelCurve Q'
      (r.pair.homeo.toFun a) (r.pair.homeo.toFun b) := by
    apply hPcross.image_of_injOn hQSkel r.pair.homeo.continuousOn_toFun
      r.pair.homeo.injOn isJordanCurve_modelCurve
    · change IsPolygonal Q'
      rw [hQ'image]
      exact htargetPoly
    · rw [hga]
      exact hu.mapsTo haC
    · rw [hgb]
      exact hu.mapsTo hbC
    · rintro y ⟨x, ⟨hxQ, hyEnds⟩, rfl⟩
      have hxSkel : x ∈ r.pair.src.skeletonSet := hQSkel hxQ
      have hySkel : r.pair.homeo.toFun x ∈ r.pair.tgt.skeletonSet := by
        rw [← r.pair.homeo.image_skeletonSet]
        exact Set.mem_image_of_mem _ hxSkel
      apply htargetStage.pointSet_diff_subset
      refine ⟨hySkel, fun hyCurve => ?_⟩
      have hyOuter : r.pair.homeo.toFun x ∈ r.pair.tgt.outerSet := by
        rw [r.pair.tgt_isWeaklyAdmissible.outerSet_eq]
        exact hyCurve
      have hxOuter : x ∈ r.pair.src.outerSet := by
        rw [← r.pair.homeo.symm.image_outerSet]
        exact ⟨r.pair.homeo.toFun x, hyOuter,
          r.pair.homeo.leftInvOn hxSkel⟩
      have hxC : x ∈ C := by
        rw [← r.pair.src_isWeaklyAdmissible.outerSet_eq]
        exact hxOuter
      have hxEnds : x ∈ ({a, b} : Set Plane) := by
        have hxInter : x ∈ Q ∩ C := ⟨hxQ, hxC⟩
        rw [hPcross.inter_eq] at hxInter
        exact hxInter
      rcases hxEnds with rfl | rfl
      · exact hyEnds (Or.inl rfl)
      · exact hyEnds (Or.inr rfl)
  have hFQ : Set.EqOn T.limitTower.F r.pair.homeo.toFun (Q \ {a, b}) := by
    intro x hx
    have hxP : x ∈ P.src.skeletonSet := by
      rw [← r.skeletonSet_eq]
      exact hQSkel hx.1
    have hxDom : x ∈ C ∪ inside C :=
      P.src_isCellDecomposition.skeletonSet_subset_domain hxP
    calc
      T.limitTower.F x = P.homeo.toFun x := T.F_eq_skelHomeo hxP hxDom
      _ = r.pair.homeo.toFun x := (r.homeo_eqOn hxP).symm
  have hagree : T.limitTower.F '' (Q \ {a, b}) =
      Q' \ {r.pair.homeo.toFun a, r.pair.homeo.toFun b} := by
    exact image_sdiff_eq_of_eqOn hQSkel r.pair.homeo.injOn
      hPcross.arc.left_mem hPcross.arc.right_mem hFQ
  refine ⟨Q, Q', hPcross, ?_, ?_⟩
  · simpa only [hga, hgb] using hQ'target
  · simpa only [hga, hgb] using hagree
end Schoenflies
end


-- === MOD: Schoenflies.JordanSchoenflies ===
section
open Set
namespace Schoenflies
theorem hasLimitHomeomorphism : HasLimitHomeomorphism := by
  intro C u v hC hu
  let T := prescribedJordanStageSequence hC u v hu
  exact ⟨prescribedSourceAnchorSet hC hu, T.limitTower.F, T.limitTower.inv,
    prescribedSourceAnchorSet_subset hC hu,
    prescribedSourceAnchorSet_dense hC hu,
    T.isHomeoOn_F,
    prescribedSourceAnchorSet_hasAnchorCrosscuts hC hu,
    prescribedSourceAnchorSet_hasSpokes hC hu⟩
theorem squareExtension : SquareExtension :=
  squareExtension_of_hasLimitHomeomorphism hasLimitHomeomorphism
variable {C C' : Set Plane}
theorem jordan_schoenflies {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G univ univ ∧ EqOn F f C :=
  jordan_schoenflies_of_squareExtension squareExtension hC hC' hfg
theorem jordan_schoenflies_homeomorph {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F : Plane ≃ₜ Plane, EqOn F f C :=
  jordan_schoenflies_homeomorph_of_squareExtension squareExtension hC hC' hfg
theorem jordan_schoenflies_of_homeomorph
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (e : ↥C ≃ₜ ↥C') :
    ∃ F : Plane ≃ₜ Plane, ∀ z : ↥C, F z = e z :=
  jordan_schoenflies_of_homeomorph_of_squareExtension squareExtension hC hC' e
end Schoenflies
end

namespace OAI.CD_SM
open scoped Classical Topology
public def m6 : Prop := Schoenflies.SquareExtension
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m6
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 => h a0 a1 a2 a3 a4 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
