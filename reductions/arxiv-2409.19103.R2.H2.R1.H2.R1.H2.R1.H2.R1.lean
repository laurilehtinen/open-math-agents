import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
-- === MOD: Schoenflies.CommonSubdivision ===
section
open Set
open scoped Graph
namespace Graph
open Schoenflies
variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
  {e : β} {x y : Plane}
theorem connected_of_isPreconnected_pointSet [G.Finite]
    (hdraw : IsDrawing G drawing) (hconn : IsPreconnected (pointSet G drawing))
    (hne : V(G).Nonempty) : G.Connected := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  by_contra hxy
  let A : Graph Plane β := G.induce (G.component x)
  let B : Graph Plane β := G.induce (V(G) \ G.component x)
  have hAle : A ≤ G := G.induce_le component_subset_vertexSet
  have hBle : B ≤ G := G.induce_le Set.sdiff_subset
  letI : A.Finite := Graph.Finite.of_le hAle
  letI : B.Finite := Graph.Finite.of_le hBle
  have hAclosed : IsClosed (pointSet A drawing) := (hdraw.mono hAle).isClosed_pointSet
  have hBclosed : IsClosed (pointSet B drawing) := (hdraw.mono hBle).isClosed_pointSet
  have hcover : pointSet G drawing ⊆ pointSet A drawing ∪ pointSet B drawing := by
    intro z hz
    rcases hz with hzV | hzE
    · by_cases hzC : z ∈ G.component x
      · exact Or.inl (Or.inl hzC)
      · exact Or.inr (Or.inl ⟨hzV, hzC⟩)
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
      obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
      by_cases huC : u ∈ G.component x
      · have hvC : v ∈ G.component x := mem_component_of_isLink huC huv
        exact Or.inl (Or.inr (Set.mem_iUnion₂_of_mem
          (show e ∈ E(A) by
            rw [edgeSet_eq_setOf_exists_isLink]
            exact ⟨u, v, huv, huC, hvC⟩) hze))
      · have hvC : v ∉ G.component x := by
          intro hvC
          exact huC (mem_component_of_isLink hvC huv.symm)
        exact Or.inr (Or.inr (Set.mem_iUnion₂_of_mem
          (show e ∈ E(B) by
            rw [edgeSet_eq_setOf_exists_isLink]
            exact ⟨u, v, huv, ⟨huv.left_mem, huC⟩, ⟨huv.right_mem, hvC⟩⟩) hze))
  have hAB : Disjoint (pointSet A drawing) (pointSet B drawing) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    rcases hzA with hzAV | hzAE <;> rcases hzB with hzBV | hzBE
    · exact hzBV.2 hzAV
    · obtain ⟨e, heB, hze⟩ := Set.mem_iUnion₂.1 hzBE
      rw [edgeSet_eq_setOf_exists_isLink] at heB
      obtain ⟨u, v, huv, huB, hvB⟩ := heB
      have hzinc := hdraw.vertex_mem_edgeArc huv (component_subset_vertexSet hzAV) hze
      rcases hzinc with rfl | rfl
      exacts [huB.2 hzAV, hvB.2 hzAV]
    · obtain ⟨e, heA, hze⟩ := Set.mem_iUnion₂.1 hzAE
      rw [edgeSet_eq_setOf_exists_isLink] at heA
      obtain ⟨u, v, huv, huA, hvA⟩ := heA
      have hzinc := hdraw.vertex_mem_edgeArc huv hzBV.1 hze
      rcases hzinc with rfl | rfl
      exacts [hzBV.2 huA, hzBV.2 hvA]
    · obtain ⟨e, heA, hzeA⟩ := Set.mem_iUnion₂.1 hzAE
      obtain ⟨f, hfB, hzfB⟩ := Set.mem_iUnion₂.1 hzBE
      have heG : e ∈ E(G) := hAle.edgeSet_mono heA
      have hfG : f ∈ E(G) := hBle.edgeSet_mono hfB
      have hef : e ≠ f := by
        intro hef
        subst f
        rw [edgeSet_eq_setOf_exists_isLink] at heA hfB
        obtain ⟨u, v, huv, huA, -⟩ := heA
        obtain ⟨u', v', huv', huB, hvB⟩ := hfB
        rcases huv.left_eq_or_eq huv' with h | h
        · exact huB.2 (h ▸ huA)
        · exact hvB.2 (h ▸ huA)
      obtain ⟨hzV, ⟨u, heu⟩, ⟨v, hfv⟩⟩ :=
        hdraw.edge_inter heG hfG hef hzeA hzfB
      rw [edgeSet_eq_setOf_exists_isLink] at heA hfB
      obtain ⟨a, b, hab, haA, hbA⟩ := heA
      obtain ⟨c, d, hcd, hcB, hdB⟩ := hfB
      rcases heu.left_eq_or_eq hab with rfl | rfl <;>
        rcases hfv.left_eq_or_eq hcd with rfl | rfl
      all_goals first | exact hcB.2 haA | exact hdB.2 haA | exact hcB.2 hbA | exact hdB.2 hbA
  have hdisj : pointSet G drawing ∩ (pointSet A drawing ∩ pointSet B drawing) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨-, hzA, hzB⟩
    exact Set.disjoint_left.1 hAB hzA hzB
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hconn
      _ _ hAclosed hBclosed hcover hdisj) with hsub | hsub
  · have hyB : y ∈ pointSet B drawing := Or.inl ⟨hy, hxy⟩
    exact Set.disjoint_left.1 hAB (hsub (Or.inl hy)) hyB
  · have hxA : x ∈ pointSet A drawing := Or.inl (mem_component_self hx)
    exact Set.disjoint_left.1 hAB hxA (hsub (Or.inl hx))
public def traceGraph (G : Graph Plane β) (drawing : β → ℝ → Plane) (A : Set Plane) :
    Graph Plane β :=
  (G.restrict {e | edgeArc drawing e ⊆ A}).induce (V(G) ∩ A)
@[simp] theorem traceGraph_vertexSet (A : Set Plane) :
    V(traceGraph G drawing A) = V(G) ∩ A := rfl
@[simp] theorem traceGraph_isLink (A : Set Plane) :
    (traceGraph G drawing A).IsLink e x y ↔
      edgeArc drawing e ⊆ A ∧ G.IsLink e x y ∧ x ∈ A ∧ y ∈ A := by
  simp only [traceGraph, induce_isLink, restrict_isLink, Set.mem_setOf_eq,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hsub, hlink⟩, ⟨-, hxA⟩, ⟨-, hyA⟩⟩
    exact ⟨hsub, hlink, hxA, hyA⟩
  · rintro ⟨hsub, hlink, hxA, hyA⟩
    exact ⟨⟨hsub, hlink⟩, ⟨hlink.left_mem, hxA⟩, ⟨hlink.right_mem, hyA⟩⟩
theorem traceGraph_le (A : Set Plane) : traceGraph G drawing A ≤ G :=
  le_trans (induce_le Set.inter_subset_left) restrict_le
theorem traceGraph_mono {A B : Set Plane} (hAB : A ⊆ B) :
    traceGraph G drawing A ≤ traceGraph G drawing B where
  vertexSet_mono := by
    rw [traceGraph_vertexSet, traceGraph_vertexSet]
    exact Set.inter_subset_inter_right _ hAB
  isLink_mono := by
    intro e x y hlink
    rw [traceGraph_isLink] at hlink ⊢
    exact ⟨hlink.1.trans hAB, hlink.2.1, hAB hlink.2.2.1, hAB hlink.2.2.2⟩
theorem pointSet_traceGraph_subset (A : Set Plane) :
    pointSet (traceGraph G drawing A) drawing ⊆ A := by
  rintro z (hz | hz)
  · exact hz.2
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    rw [edgeSet_eq_setOf_exists_isLink] at he
    obtain ⟨x, y, hxy⟩ := he
    exact (traceGraph_isLink A).1 hxy |>.1 hze
theorem pointSet_traceGraph_eq (hdraw : IsDrawing G drawing) (A : Set Plane)
    (hsub : A ⊆ pointSet G drawing)
    (habsorb : ∀ ⦃e⦄, e ∈ E(G) →
      (edgeArc drawing e ∩ (A \ V(G))).Nonempty → edgeArc drawing e ⊆ A) :
    pointSet (traceGraph G drawing A) drawing = A := by
  apply Set.Subset.antisymm (pointSet_traceGraph_subset A)
  intro z hzA
  rcases hsub hzA with hzV | hzE
  · exact Or.inl ⟨hzV, hzA⟩
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    by_cases hzVG : z ∈ V(G)
    · exact Or.inl ⟨hzVG, hzA⟩
    · have heA : edgeArc drawing e ⊆ A :=
        habsorb he ⟨z, ⟨hze, hzA, hzVG⟩⟩
      exact Or.inr (Set.mem_iUnion₂_of_mem
        (show e ∈ E(traceGraph G drawing A) by
          rw [edgeSet_eq_setOf_exists_isLink]
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
          have harc := hdraw.edge_isArcBetween hxy
          exact ⟨x, y, (traceGraph_isLink A).2
            ⟨heA, hxy, heA harc.left_mem, heA harc.right_mem⟩⟩)
        hze)
theorem IsDrawing.mem_walkVertices_of_mem_edgesCover_walk (hdraw : IsDrawing G drawing)
    {u v z : Plane} {W : List β} (hW : G.IsWalk u W v)
    (hzV : z ∈ V(G)) (hz : z ∈ edgesCover drawing W) : z ∈ G.walkVertices u W := by
  obtain ⟨e, heW, hze⟩ := mem_edgesCover_iff.1 hz
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hW.edge_mem heW)
  rcases hdraw.vertex_mem_edgeArc hxy hzV hze with rfl | rfl
  · exact mem_walkVertices_of_mem_covered ⟨e, heW, hxy.inc_left⟩
  · exact mem_walkVertices_of_mem_covered ⟨e, heW, hxy.inc_right⟩
theorem IsTwoConnected.spanning_mono {α δ : Type*} {A B : Graph α δ}
    (hA : A.IsTwoConnected) (hAB : A ≤ B) (hV : V(B) ⊆ V(A)) :
    B.IsTwoConnected where
  hasThreeVertices := hA.hasThreeVertices.mono hAB.vertexSet_mono
  connected := by
    obtain ⟨u, hu⟩ := hA.connected.nonempty
    exact Connected.of_hub (hAB.vertexSet_mono hu) fun x hx =>
      (hA.connected.reaches hu (hV hx)).mono hAB
  deleteVerts_connected := by
    intro x _
    have hdel := deleteVerts_mono hAB ({x} : Set α)
    obtain ⟨u, hu⟩ := (hA.deleteVerts_connected' x).nonempty
    exact Connected.of_hub (hdel.vertexSet_mono hu) fun y hy =>
      ((hA.deleteVerts_connected' x).reaches hu (by
        rw [vertexSet_deleteVerts] at hy ⊢
        exact ⟨hV hy.1, hy.2⟩)).mono hdel
end Graph
namespace Schoenflies
open Graph
variable {γ : Type*} {S : CellStructure γ} {R : S.Realization}
  {outer dom : Set Plane} {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
theorem trace_absorb (hH : IsSourceExtension R outer dom H Hdraw) :
    ∀ ⦃f⦄, f ∈ E(H) →
      (edgeArc Hdraw f ∩ (R.skeletonSet \ V(H))).Nonempty →
      edgeArc Hdraw f ⊆ R.skeletonSet := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzskel, hznotH⟩ := hmeet
  rcases hzskel with hzV | hzE
  · exact absurd (hH.vertexSet_subset hzV) hznotH
  · obtain ⟨e, heR, hze⟩ := Set.mem_iUnion₂.1 hzE
    have heS : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at heR
    obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet heS
    have hza : z ≠ R.pos a := by
      intro h
      apply hznotH
      rw [h]
      exact hH.vertexSet_subset (by
        rw [R.vertexSet_graph]
        exact ⟨a, hab.left_mem, rfl⟩)
    have hzb : z ≠ R.pos b := by
      intro h
      apply hznotH
      rw [h]
      exact hH.vertexSet_subset (by
        rw [R.vertexSet_graph]
        exact ⟨b, hab.right_mem, rfl⟩)
    exact (hH.edge_subset heS hf ⟨z, hzf, by
      rw [R.cell_edge hab]
      exact ⟨hze, by simp [hza, hzb]⟩, hznotH⟩).trans
        (Graph.edgeArc_subset_pointSet heR)
theorem trace_pointSet (hH : IsSourceExtension R outer dom H Hdraw) :
    Graph.pointSet (Graph.traceGraph H Hdraw R.skeletonSet) Hdraw = R.skeletonSet :=
  Graph.pointSet_traceGraph_eq hH.isDrawing R.skeletonSet hH.skeletonSet_subset
    (trace_absorb hH)
theorem edge_trace_pointSet (hH : IsSourceExtension R outer dom H Hdraw)
    {e : γ} (he : e ∈ E(S.skel)) :
    Graph.pointSet (Graph.traceGraph H Hdraw (edgeArc R.drawing e)) Hdraw =
      edgeArc R.drawing e := by
  have heR : e ∈ E(R.graph) := by rwa [R.edgeSet_graph]
  refine Graph.pointSet_traceGraph_eq hH.isDrawing _
    ((Graph.edgeArc_subset_pointSet heR).trans hH.skeletonSet_subset) ?_
  intro f hf hmeet
  obtain ⟨z, hzf, hze, hznotH⟩ := hmeet
  obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet he
  have hza : z ≠ R.pos a := by
    intro h
    apply hznotH
    rw [h]
    exact hH.vertexSet_subset (by
      rw [R.vertexSet_graph]
      exact ⟨a, hab.left_mem, rfl⟩)
  have hzb : z ≠ R.pos b := by
    intro h
    apply hznotH
    rw [h]
    exact hH.vertexSet_subset (by
      rw [R.vertexSet_graph]
      exact ⟨b, hab.right_mem, rfl⟩)
  exact hH.edge_subset he hf ⟨z, hzf, by
    rw [R.cell_edge hab]
    exact ⟨hze, by simp [hza, hzb]⟩, hznotH⟩
theorem exists_edge_trace (hH : IsSourceExtension R outer dom H Hdraw)
    {e a b : γ} (hab : S.skel.IsLink e a b) :
    ∃ D : List γ, H.IsPath (R.pos a) D (R.pos b) ∧
      Graph.edgesCover Hdraw D = edgeArc R.drawing e := by
  let K := Graph.traceGraph H Hdraw (edgeArc R.drawing e)
  have hKle : K ≤ H := Graph.traceGraph_le _
  letI : H.Finite := hH.finite
  letI : K.Finite := Graph.Finite.of_le hKle
  have hpoint : pointSet K Hdraw = edgeArc R.drawing e :=
    edge_trace_pointSet hH hab.edge_mem
  have haH : R.pos a ∈ V(H) := hH.vertexSet_subset (by
    rw [R.vertexSet_graph]
    exact ⟨a, hab.left_mem, rfl⟩)
  have hbH : R.pos b ∈ V(H) := hH.vertexSet_subset (by
    rw [R.vertexSet_graph]
    exact ⟨b, hab.right_mem, rfl⟩)
  have hOldArc := R.isDrawing.edge_isArcBetween (hab.map R.pos)
  have haK : R.pos a ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haH, hOldArc.left_mem⟩
  have hbK : R.pos b ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbH, hOldArc.right_mem⟩
  have hKconn : K.Connected := Graph.connected_of_isPreconnected_pointSet
    (hH.isDrawing.mono hKle) (hpoint.symm ▸ hOldArc.isArc.isConnected.isPreconnected)
    ⟨R.pos a, haK⟩
  obtain ⟨D, hD⟩ := (hKconn.reaches haK hbK).exists_isPath
  have hDH : H.IsPath (R.pos a) D (R.pos b) := hD.mono hKle
  have hne : R.pos a ≠ R.pos b := R.isDrawing.ne_of_isLink (hab.map R.pos)
  have hPathArc : IsArcBetween (Graph.edgesCover Hdraw D) (R.pos a) (R.pos b) :=
    hH.isDrawing.path_isArcBetween hDH (hDH.ne_nil hne)
  have hcoverSub : Graph.edgesCover Hdraw D ⊆ edgeArc R.drawing e := by
    rw [← hpoint]
    exact Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDH, hPathArc.eq_of_subset_arc hOldArc hOldArc hcoverSub
    (Set.Subset.rfl)⟩
theorem pathGraph_edge_trace_le (hH : IsSourceExtension R outer dom H Hdraw)
    {e a b : γ} (hab : S.skel.IsLink e a b) {D : List γ}
    (hD : H.IsPath (R.pos a) D (R.pos b))
    (hcover : Graph.edgesCover Hdraw D = edgeArc R.drawing e) :
    H.pathGraphOf (R.pos a) D ≤
      Graph.traceGraph H Hdraw (edgeArc R.drawing e) := by
  have hne : R.pos a ≠ R.pos b := R.isDrawing.ne_of_isLink (hab.map R.pos)
  have hPpoint : pointSet (H.pathGraphOf (R.pos a) D) Hdraw =
      Graph.edgesCover Hdraw D :=
    hH.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
  have hPle : H.pathGraphOf (R.pos a) D ≤ H := Graph.pathGraphOf_le hD.isWalk
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hPle.vertexSet_mono hz, hcover ▸ hPpoint ▸ (Or.inl hz)⟩
  · intro f x y hlink
    have hfP : f ∈ E(H.pathGraphOf (R.pos a) D) := hlink.edge_mem
    have hfD : f ∈ D := by
      rwa [Graph.pathGraphOf_edgeSet hD.isWalk] at hfP
    have hlinkH : H.IsLink f x y := hPle.isLink_mono hlink
    have hsub : edgeArc Hdraw f ⊆ edgeArc R.drawing e := by
      rw [← hcover]
      exact fun z hz => Graph.mem_edgesCover hfD hz
    have harc := hH.isDrawing.edge_isArcBetween hlinkH
    exact (Graph.traceGraph_isLink _).2
      ⟨hsub, hlinkH, hsub harc.left_mem, hsub harc.right_mem⟩
theorem old_vertex_mem_trace (hH : IsSourceExtension R outer dom H Hdraw)
    {a : γ} (ha : a ∈ V(S.skel)) :
    R.pos a ∈ V(Graph.traceGraph H Hdraw R.skeletonSet) := by
  rw [Graph.traceGraph_vertexSet]
  exact ⟨hH.vertexSet_subset (by rw [R.vertexSet_graph]; exact ⟨a, ha, rfl⟩),
    R.pos_mem_skeletonSet ha⟩
theorem reaches_trace_of_isWalk (hH : IsSourceExtension R outer dom H Hdraw)
    {a b : γ} {W : List γ} (hW : S.skel.IsWalk a W b) :
    (Graph.traceGraph H Hdraw R.skeletonSet).Reaches (R.pos a) (R.pos b) := by
  induction hW with
  | nil ha => exact .refl (old_vertex_mem_trace hH ha)
  | @cons a w b e W hlink htail ih =>
    obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hlink
    have hPle : H.pathGraphOf (R.pos a) D ≤
        Graph.traceGraph H Hdraw R.skeletonSet :=
      (pathGraph_edge_trace_le hH hlink hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet
          (by rw [R.edgeSet_graph]; exact hlink.edge_mem)))
    have hreach : (H.pathGraphOf (R.pos a) D).Reaches (R.pos a) (R.pos w) :=
      ⟨D, hD.pathGraphOf.isWalk⟩
    exact (hreach.mono hPle).trans ih
theorem old_vertices_reach_trace (hH : IsSourceExtension R outer dom H Hdraw)
    (hR2 : R.graph.IsTwoConnected) {a b : γ}
    (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel)) :
    (Graph.traceGraph H Hdraw R.skeletonSet).Reaches (R.pos a) (R.pos b) := by
  have hS2 : S.skel.IsTwoConnected :=
    (Graph.isTwoConnected_map_iff R.injOn_pos).1 hR2
  obtain ⟨W, hW⟩ := hS2.connected.reaches ha hb
  exact reaches_trace_of_isWalk hH hW
theorem exists_reaches_old_vertex (hH : IsSourceExtension R outer dom H Hdraw)
    {x : Plane} (hx : x ∈ V(Graph.traceGraph H Hdraw R.skeletonSet)) :
    ∃ a ∈ V(S.skel),
      (Graph.traceGraph H Hdraw R.skeletonSet).Reaches x (R.pos a) := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(R.graph)
  · rw [R.vertexSet_graph] at hxold
    obtain ⟨a, ha, rfl⟩ := hxold
    exact ⟨a, ha, .refl (old_vertex_mem_trace hH ha)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, heR, hxe⟩ := Set.mem_iUnion₂.1 hxE
      have heS : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at heR
      obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet heS
      obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hab
      have hxwalk : x ∈ H.walkVertices (R.pos a) D :=
        hH.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(H.pathGraphOf (R.pos a) D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : H.pathGraphOf (R.pos a) D ≤
          Graph.traceGraph H Hdraw R.skeletonSet :=
        (pathGraph_edge_trace_le hH hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet heR))
      have haP : R.pos a ∈ V(H.pathGraphOf (R.pos a) D) :=
        Graph.mem_vertexSet_pathGraphOf_self
      exact ⟨a, hab.left_mem,
        ((hD.isPathGraph_pathGraphOf.connected.reaches hxP haP).mono hPle)⟩
theorem exists_reaches_old_vertex_delete
    (hH : IsSourceExtension R outer dom H Hdraw) {c x : Plane}
    (hx : x ∈ V(Graph.traceGraph H Hdraw R.skeletonSet)) (hxc : x ≠ c) :
    ∃ a ∈ V(S.skel),
      ((Graph.traceGraph H Hdraw R.skeletonSet).deleteVerts {c}).Reaches x (R.pos a) := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(R.graph)
  · rw [R.vertexSet_graph] at hxold
    obtain ⟨a, ha, rfl⟩ := hxold
    exact ⟨a, ha, .refl (Graph.mem_deleteVerts_singleton_of_ne
      (old_vertex_mem_trace hH ha) hxc)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, heR, hxe⟩ := Set.mem_iUnion₂.1 hxE
      have heS : e ∈ E(S.skel) := by rwa [R.edgeSet_graph] at heR
      obtain ⟨a, b, hab⟩ := S.skel.exists_isLink_of_mem_edgeSet heS
      obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hab
      have hxwalk : x ∈ H.walkVertices (R.pos a) D :=
        hH.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(H.pathGraphOf (R.pos a) D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : H.pathGraphOf (R.pos a) D ≤
          Graph.traceGraph H Hdraw R.skeletonSet :=
        (pathGraph_edge_trace_le hH hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet heR))
      rcases hD.isPathGraph_pathGraphOf.reaches_an_end hxP hxc with hreach | hreach
      · exact ⟨a, hab.left_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩
      · exact ⟨b, hab.right_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩
theorem reaches_trace_delete_of_deleteVerts_isWalk
    (hH : IsSourceExtension R outer dom H Hdraw)
    {z a b : γ} {W : List γ}
    (hzS : z ∈ V(S.skel))
    (hW : (S.skel.deleteVerts {z}).IsWalk a W b) :
    ((Graph.traceGraph H Hdraw R.skeletonSet).deleteVerts {R.pos z}).Reaches
      (R.pos a) (R.pos b) := by
  induction hW with
  | nil ha =>
      rw [Graph.mem_deleteVerts_singleton] at ha
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (old_vertex_mem_trace hH ha.1) (fun h => ha.2 (by
          simpa using R.injOn_pos ha.1 hzS h)))
  | @cons a w b e W hlink htail ih =>
    rw [Graph.deleteVerts_isLink] at hlink
    have hlinkS := hlink.1
    obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hlinkS
    have hne : R.pos a ≠ R.pos w := R.isDrawing.ne_of_isLink (hlinkS.map R.pos)
    have hPpoint : pointSet (H.pathGraphOf (R.pos a) D) Hdraw =
        Graph.edgesCover Hdraw D :=
      hH.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hznot : R.pos z ∉ H.walkVertices (R.pos a) D := by
      intro hz
      have hzarc : R.pos z ∈ edgeArc R.drawing e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      have hzV : R.pos z ∈ V(R.graph) := by
        rw [R.vertexSet_graph]
        exact ⟨z, hzS, rfl⟩
      rcases R.isDrawing.vertex_mem_edgeArc (hlinkS.map R.pos) hzV hzarc with hza | hzw
      · have haz : a ≠ z := by simpa using hlink.2.1
        exact haz (R.injOn_pos hlinkS.left_mem hzS hza.symm)
      · have hwz : w ≠ z := by simpa using hlink.2.2
        exact hwz (R.injOn_pos hlinkS.right_mem hzS hzw.symm)
    have hPle : H.pathGraphOf (R.pos a) D ≤
        Graph.traceGraph H Hdraw R.skeletonSet :=
      (pathGraph_edge_trace_le hH hlinkS hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet
          (by rw [R.edgeSet_graph]; exact hlinkS.edge_mem)))
    have hreach : ((H.pathGraphOf (R.pos a) D).deleteVerts {R.pos z}).Reaches
        (R.pos a) (R.pos w) :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hznot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih
theorem reaches_trace_delete_of_deleteEdges_isWalk
    (hH : IsSourceExtension R outer dom H Hdraw)
    {c : Plane} (hcold : c ∉ V(R.graph))
    {e₀ : γ} (he₀ : e₀ ∈ E(S.skel)) (hce₀ : c ∈ edgeArc R.drawing e₀)
    {a b : γ} {W : List γ}
    (hW : (S.skel.deleteEdges {e₀}).IsWalk a W b) :
    ((Graph.traceGraph H Hdraw R.skeletonSet).deleteVerts {c}).Reaches
      (R.pos a) (R.pos b) := by
  induction hW with
  | @nil x hx =>
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (old_vertex_mem_trace hH (by simpa using hx)) (fun h => hcold (by
          rw [R.vertexSet_graph]
          exact ⟨x, by simpa using hx, h⟩)))
  | @cons a w b e W hlink htail ih =>
    change S.skel.IsLink e a w ∧ e ∉ ({e₀} : Set γ) at hlink
    have hlinkS := hlink.1
    have hee₀ : e ≠ e₀ := by simpa using hlink.2
    obtain ⟨D, hD, hcover⟩ := exists_edge_trace hH hlinkS
    have hne : R.pos a ≠ R.pos w := R.isDrawing.ne_of_isLink (hlinkS.map R.pos)
    have hPpoint : pointSet (H.pathGraphOf (R.pos a) D) Hdraw =
        Graph.edgesCover Hdraw D :=
      hH.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hcnot : c ∉ H.walkVertices (R.pos a) D := by
      intro hc
      have hce : c ∈ edgeArc R.drawing e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      exact hcold (R.isDrawing.edge_inter he₀ hlinkS.edge_mem (Ne.symm hee₀)
        hce₀ hce |>.1)
    have hPle : H.pathGraphOf (R.pos a) D ≤
        Graph.traceGraph H Hdraw R.skeletonSet :=
      (pathGraph_edge_trace_le hH hlinkS hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet
          (by rw [R.edgeSet_graph]; exact hlinkS.edge_mem)))
    have hreach : ((H.pathGraphOf (R.pos a) D).deleteVerts {c}).Reaches
        (R.pos a) (R.pos w) :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hcnot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih
theorem trace_isTwoConnected
    (hH : IsSourceExtension R outer dom H Hdraw)
    (hR2 : R.graph.IsTwoConnected) :
    (Graph.traceGraph H Hdraw R.skeletonSet).IsTwoConnected := by
  let K := Graph.traceGraph H Hdraw R.skeletonSet
  have hS2 : S.skel.IsTwoConnected :=
    (Graph.isTwoConnected_map_iff R.injOn_pos).1 hR2
  have hVold : V(R.graph) ⊆ V(K) := by
    rw [R.vertexSet_graph]
    rintro x ⟨a, ha, rfl⟩
    exact old_vertex_mem_trace hH ha
  refine {
    hasThreeVertices := hR2.hasThreeVertices.mono hVold
    connected := ?_
    deleteVerts_connected := ?_
  }
  · obtain ⟨a, ha⟩ := hS2.connected.nonempty
    refine Graph.Connected.of_hub (old_vertex_mem_trace hH ha) ?_
    intro x hx
    obtain ⟨b, hb, hxb⟩ := exists_reaches_old_vertex hH hx
    exact (old_vertices_reach_trace hH hR2 ha hb).trans hxb.symm
  · intro c hcK
    obtain ⟨p, hpR, hpc, -⟩ := hR2.hasThreeVertices.exists_ne_ne c c
    have hpK : p ∈ V(K) := hVold hpR
    have hpDel : p ∈ V(K.deleteVerts {c}) :=
      Graph.mem_deleteVerts_singleton_of_ne hpK hpc
    refine Graph.Connected.of_hub hpDel ?_
    intro x hx
    rw [Graph.mem_deleteVerts_singleton] at hx
    obtain ⟨a, ha, hxa⟩ := exists_reaches_old_vertex_delete hH hx.1 hx.2
    obtain ⟨b, hb, hpb⟩ := exists_reaches_old_vertex_delete hH hpK hpc
    have habReach : (K.deleteVerts {c}).Reaches (R.pos a) (R.pos b) := by
      by_cases hcold : c ∈ V(R.graph)
      · rw [R.vertexSet_graph] at hcold
        obtain ⟨z, hzS, hzc⟩ := hcold
        have haDel := hxa.right_mem
        have hbDel := hpb.right_mem
        rw [Graph.mem_deleteVerts_singleton] at haDel hbDel
        have haz : a ≠ z := by
          intro h
          apply haDel.2
          rw [h, hzc]
        have hbz : b ≠ z := by
          intro h
          apply hbDel.2
          rw [h, hzc]
        have haSdel : a ∈ V(S.skel.deleteVerts {z}) :=
          Graph.mem_deleteVerts_singleton_of_ne ha haz
        have hbSdel : b ∈ V(S.skel.deleteVerts {z}) :=
          Graph.mem_deleteVerts_singleton_of_ne hb hbz
        obtain ⟨W, hW⟩ := (hS2.deleteVerts_connected hzS).reaches haSdel hbSdel
        simpa [hzc] using reaches_trace_delete_of_deleteVerts_isWalk hH hzS hW
      · have hcskel : c ∈ R.skeletonSet := by
          rw [Graph.traceGraph_vertexSet] at hcK
          exact hcK.2
        rcases hcskel with hcV | hcE
        · exact absurd hcV hcold
        · obtain ⟨e₀, he₀R, hce₀⟩ := Set.mem_iUnion₂.1 hcE
          have he₀ : e₀ ∈ E(S.skel) := by rwa [R.edgeSet_graph] at he₀R
          obtain ⟨u, v, huv⟩ := S.skel.exists_isLink_of_mem_edgeSet he₀
          have hcyc : S.skel.LiesOnCycle e₀ :=
            (Graph.liesOnCycle_iff_deleteEdges_reaches huv).2 (hS2.no_bridge huv)
          have hdel : (S.skel.deleteEdges {e₀}).Connected :=
            hS2.connected.deleteEdges_singleton hcyc
          have haDel : a ∈ V(S.skel.deleteEdges {e₀}) := by simpa using ha
          have hbDel : b ∈ V(S.skel.deleteEdges {e₀}) := by simpa using hb
          obtain ⟨W, hW⟩ := hdel.reaches haDel hbDel
          exact reaches_trace_delete_of_deleteEdges_isWalk hH hcold he₀ hce₀ hW
    exact hpb.trans (habReach.symm.trans hxa.symm)
variable {β δ : Type*} {G : Graph Plane β} {Gdraw : β → ℝ → Plane}
  {K : Graph Plane δ} {Kdraw : δ → ℝ → Plane}
public structure IsPlaneSubdivisionExtension (G : Graph Plane β) (Gdraw : β → ℝ → Plane)
    (K : Graph Plane δ) (Kdraw : δ → ℝ → Plane) : Prop where
  finite : K.Finite
  oldIsDrawing : G.IsDrawing Gdraw
  isDrawing : K.IsDrawing Kdraw
  vertexSet_subset : V(G) ⊆ V(K)
  pointSet_subset : pointSet G Gdraw ⊆ pointSet K Kdraw
  edge_subset : ∀ ⦃e⦄, e ∈ E(G) → ∀ ⦃f⦄, f ∈ E(K) →
    (edgeArc Kdraw f ∩ (edgeArc Gdraw e \ V(K))).Nonempty →
      edgeArc Kdraw f ⊆ edgeArc Gdraw e
namespace IsPlaneSubdivisionExtension
theorem trace_absorb (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw) :
    ∀ ⦃f⦄, f ∈ E(K) →
      (edgeArc Kdraw f ∩ (pointSet G Gdraw \ V(K))).Nonempty →
      edgeArc Kdraw f ⊆ pointSet G Gdraw := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzold, hznotK⟩ := hmeet
  rcases hzold with hzV | hzE
  · exact absurd (h.vertexSet_subset hzV) hznotK
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    exact (h.edge_subset he hf ⟨z, hzf, hze, hznotK⟩).trans
      (Graph.edgeArc_subset_pointSet he)
theorem trace_pointSet (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw) :
    pointSet (Graph.traceGraph K Kdraw (pointSet G Gdraw)) Kdraw = pointSet G Gdraw :=
  Graph.pointSet_traceGraph_eq h.isDrawing _ h.pointSet_subset h.trace_absorb
theorem edge_trace_pointSet (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {e : β} (he : e ∈ E(G)) :
    pointSet (Graph.traceGraph K Kdraw (edgeArc Gdraw e)) Kdraw = edgeArc Gdraw e := by
  refine Graph.pointSet_traceGraph_eq h.isDrawing _
    ((Graph.edgeArc_subset_pointSet he).trans h.pointSet_subset) ?_
  intro f hf hmeet
  exact h.edge_subset he hf hmeet
theorem exists_edge_trace (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {e : β} {a b : Plane} (hab : G.IsLink e a b) :
    ∃ D : List δ, K.IsPath a D b ∧ edgesCover Kdraw D = edgeArc Gdraw e := by
  let T := Graph.traceGraph K Kdraw (edgeArc Gdraw e)
  have hTK : T ≤ K := Graph.traceGraph_le _
  letI : K.Finite := h.finite
  letI : T.Finite := Graph.Finite.of_le hTK
  have hpoint : pointSet T Kdraw = edgeArc Gdraw e := h.edge_trace_pointSet hab.edge_mem
  have haK : a ∈ V(K) := h.vertexSet_subset hab.left_mem
  have hbK : b ∈ V(K) := h.vertexSet_subset hab.right_mem
  have hOldArc := h.oldIsDrawing.edge_isArcBetween hab
  have haT : a ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haK, hOldArc.left_mem⟩
  have hbT : b ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbK, hOldArc.right_mem⟩
  have hTconn : T.Connected := Graph.connected_of_isPreconnected_pointSet
    (h.isDrawing.mono hTK) (hpoint.symm ▸ hOldArc.isArc.isConnected.isPreconnected) ⟨a, haT⟩
  obtain ⟨D, hD⟩ := (hTconn.reaches haT hbT).exists_isPath
  have hDK : K.IsPath a D b := hD.mono hTK
  have hne : a ≠ b := h.oldIsDrawing.ne_of_isLink hab
  have hPathArc : IsArcBetween (edgesCover Kdraw D) a b :=
    h.isDrawing.path_isArcBetween hDK (hDK.ne_nil hne)
  have hcoverSub : edgesCover Kdraw D ⊆ edgeArc Gdraw e := by
    rw [← hpoint]
    exact Graph.edgesCover_subset_pointSet fun g hg => hD.edge_mem hg
  exact ⟨D, hDK, hPathArc.eq_of_subset_arc hOldArc hOldArc hcoverSub Set.Subset.rfl⟩
theorem pathGraph_edge_trace_le (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {e : β} {a b : Plane} (hab : G.IsLink e a b) {D : List δ}
    (hD : K.IsPath a D b) (hcover : edgesCover Kdraw D = edgeArc Gdraw e) :
    K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (edgeArc Gdraw e) := by
  have hne : a ≠ b := h.oldIsDrawing.ne_of_isLink hab
  have hPpoint : pointSet (K.pathGraphOf a D) Kdraw = edgesCover Kdraw D :=
    h.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
  have hPK : K.pathGraphOf a D ≤ K := Graph.pathGraphOf_le hD.isWalk
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hPK.vertexSet_mono hz, hcover ▸ hPpoint ▸ Or.inl hz⟩
  · intro f x y hlink
    have hfP : f ∈ E(K.pathGraphOf a D) := hlink.edge_mem
    have hfD : f ∈ D := by
      rwa [Graph.pathGraphOf_edgeSet hD.isWalk] at hfP
    have hlinkK : K.IsLink f x y := hPK.isLink_mono hlink
    have hsub : edgeArc Kdraw f ⊆ edgeArc Gdraw e := by
      rw [← hcover]
      exact fun z hz => Graph.mem_edgesCover hfD hz
    have harc := h.isDrawing.edge_isArcBetween hlinkK
    exact (Graph.traceGraph_isLink _).2
      ⟨hsub, hlinkK, hsub harc.left_mem, hsub harc.right_mem⟩
theorem old_vertex_mem_trace (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {a : Plane} (ha : a ∈ V(G)) :
    a ∈ V(Graph.traceGraph K Kdraw (pointSet G Gdraw)) := by
  rw [Graph.traceGraph_vertexSet]
  exact ⟨h.vertexSet_subset ha, Or.inl ha⟩
theorem reaches_trace_of_isWalk (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {a b : Plane} {W : List β} (hW : G.IsWalk a W b) :
    (Graph.traceGraph K Kdraw (pointSet G Gdraw)).Reaches a b := by
  induction hW with
  | nil ha => exact .refl (h.old_vertex_mem_trace ha)
  | @cons a w b e W hlink htail ih =>
    obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hlink
    have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
      (h.pathGraph_edge_trace_le hlink hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet hlink.edge_mem))
    have hreach : (K.pathGraphOf a D).Reaches a w := ⟨D, hD.pathGraphOf.isWalk⟩
    exact (hreach.mono hPle).trans ih
theorem old_vertices_reach_trace (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    (hG2 : G.IsTwoConnected) {a b : Plane} (ha : a ∈ V(G)) (hb : b ∈ V(G)) :
    (Graph.traceGraph K Kdraw (pointSet G Gdraw)).Reaches a b := by
  obtain ⟨W, hW⟩ := hG2.connected.reaches ha hb
  exact h.reaches_trace_of_isWalk hW
theorem exists_reaches_old_vertex (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {x : Plane} (hx : x ∈ V(Graph.traceGraph K Kdraw (pointSet G Gdraw))) :
    ∃ a ∈ V(G), (Graph.traceGraph K Kdraw (pointSet G Gdraw)).Reaches x a := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(G)
  · exact ⟨x, hxold, .refl (h.old_vertex_mem_trace hxold)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
      obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hab
      have hxwalk : x ∈ K.walkVertices a D :=
        h.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(K.pathGraphOf a D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
        (h.pathGraph_edge_trace_le hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet he))
      have haP : a ∈ V(K.pathGraphOf a D) := Graph.mem_vertexSet_pathGraphOf_self
      exact ⟨a, hab.left_mem,
        (hD.isPathGraph_pathGraphOf.connected.reaches hxP haP).mono hPle⟩
theorem exists_reaches_old_vertex_delete
    (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw) {c x : Plane}
    (hx : x ∈ V(Graph.traceGraph K Kdraw (pointSet G Gdraw))) (hxc : x ≠ c) :
    ∃ a ∈ V(G),
      ((Graph.traceGraph K Kdraw (pointSet G Gdraw)).deleteVerts {c}).Reaches x a := by
  rw [Graph.traceGraph_vertexSet] at hx
  by_cases hxold : x ∈ V(G)
  · exact ⟨x, hxold, .refl (Graph.mem_deleteVerts_singleton_of_ne
      (h.old_vertex_mem_trace hxold) hxc)⟩
  · rcases hx.2 with hxV | hxE
    · exact absurd hxV hxold
    · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
      obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hab
      have hxwalk : x ∈ K.walkVertices a D :=
        h.isDrawing.mem_walkVertices_of_mem_edgesCover_walk hD.isWalk hx.1 (hcover ▸ hxe)
      have hxP : x ∈ V(K.pathGraphOf a D) := by
        rw [Graph.pathGraphOf_vertexSet]
        exact hxwalk
      have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
        (h.pathGraph_edge_trace_le hab hD hcover).trans
          (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet he))
      rcases hD.isPathGraph_pathGraphOf.reaches_an_end hxP hxc with hreach | hreach
      · exact ⟨a, hab.left_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩
      · exact ⟨b, hab.right_mem, hreach.mono (Graph.deleteVerts_mono hPle _)⟩
theorem reaches_trace_delete_of_deleteVerts_isWalk
    (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {z a b : Plane} {W : List β} (hzG : z ∈ V(G))
    (hW : (G.deleteVerts {z}).IsWalk a W b) :
    ((Graph.traceGraph K Kdraw (pointSet G Gdraw)).deleteVerts {z}).Reaches a b := by
  induction hW with
  | nil ha =>
      rw [Graph.mem_deleteVerts_singleton] at ha
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (h.old_vertex_mem_trace ha.1) ha.2)
  | @cons a w b e W hlink htail ih =>
    rw [Graph.deleteVerts_isLink] at hlink
    have hlinkG := hlink.1
    obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hlinkG
    have hne : a ≠ w := h.oldIsDrawing.ne_of_isLink hlinkG
    have hPpoint : pointSet (K.pathGraphOf a D) Kdraw = edgesCover Kdraw D :=
      h.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hznot : z ∉ K.walkVertices a D := by
      intro hz
      have hzarc : z ∈ edgeArc Gdraw e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      rcases h.oldIsDrawing.vertex_mem_edgeArc hlinkG hzG hzarc with hza | hzw
      · exact hlink.2.1 hza.symm
      · exact hlink.2.2 hzw.symm
    have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
      (h.pathGraph_edge_trace_le hlinkG hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet hlinkG.edge_mem))
    have hreach : ((K.pathGraphOf a D).deleteVerts {z}).Reaches a w :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hznot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih
theorem reaches_trace_delete_of_deleteEdges_isWalk
    (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    {c : Plane} (hcold : c ∉ V(G)) {e₀ : β} (he₀ : e₀ ∈ E(G))
    (hce₀ : c ∈ edgeArc Gdraw e₀) {a b : Plane} {W : List β}
    (hW : (G.deleteEdges {e₀}).IsWalk a W b) :
    ((Graph.traceGraph K Kdraw (pointSet G Gdraw)).deleteVerts {c}).Reaches a b := by
  induction hW with
  | @nil x hx =>
      exact .refl (Graph.mem_deleteVerts_singleton_of_ne
        (h.old_vertex_mem_trace (by simpa using hx)) (fun hxc => hcold (hxc ▸ by simpa using hx)))
  | @cons a w b e W hlink htail ih =>
    change G.IsLink e a w ∧ e ∉ ({e₀} : Set β) at hlink
    have hlinkG := hlink.1
    have hee₀ : e ≠ e₀ := by simpa using hlink.2
    obtain ⟨D, hD, hcover⟩ := h.exists_edge_trace hlinkG
    have hne : a ≠ w := h.oldIsDrawing.ne_of_isLink hlinkG
    have hPpoint : pointSet (K.pathGraphOf a D) Kdraw = edgesCover Kdraw D :=
      h.isDrawing.pointSet_pathGraphOf hD.isWalk (hD.ne_nil hne)
    have hcnot : c ∉ K.walkVertices a D := by
      intro hc
      have hce : c ∈ edgeArc Gdraw e := by
        rw [← hcover, ← hPpoint]
        exact Or.inl (by rwa [Graph.pathGraphOf_vertexSet])
      exact hcold (h.oldIsDrawing.edge_inter he₀ hlinkG.edge_mem (Ne.symm hee₀)
        hce₀ hce |>.1)
    have hPle : K.pathGraphOf a D ≤ Graph.traceGraph K Kdraw (pointSet G Gdraw) :=
      (h.pathGraph_edge_trace_le hlinkG hD hcover).trans
        (Graph.traceGraph_mono (Graph.edgeArc_subset_pointSet hlinkG.edge_mem))
    have hreach : ((K.pathGraphOf a D).deleteVerts {c}).Reaches a w :=
      ⟨D, hD.pathGraphOf.isWalk.deleteVerts_singleton (by
        rw [Graph.walkVertices_pathGraphOf]
        exact hcnot)⟩
    exact (hreach.mono (Graph.deleteVerts_mono hPle _)).trans ih
theorem trace_isTwoConnected (h : IsPlaneSubdivisionExtension G Gdraw K Kdraw)
    (hG2 : G.IsTwoConnected) :
    (Graph.traceGraph K Kdraw (pointSet G Gdraw)).IsTwoConnected := by
  let T := Graph.traceGraph K Kdraw (pointSet G Gdraw)
  have hVold : V(G) ⊆ V(T) := fun _ hz => h.old_vertex_mem_trace hz
  have hthree : T.HasThreeVertices := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hG2.hasThreeVertices
    exact ⟨a, hVold ha, b, hVold hb, c, hVold hc, hab, hac, hbc⟩
  refine {
    hasThreeVertices := hthree
    connected := ?_
    deleteVerts_connected := ?_
  }
  · obtain ⟨a, ha⟩ := hG2.connected.nonempty
    refine Graph.Connected.of_hub (h.old_vertex_mem_trace ha) ?_
    intro x hx
    obtain ⟨b, hb, hxb⟩ := h.exists_reaches_old_vertex hx
    exact (h.old_vertices_reach_trace hG2 ha hb).trans hxb.symm
  · intro c hcT
    obtain ⟨p, hpG, hpc, -⟩ := hG2.hasThreeVertices.exists_ne_ne c c
    have hpT : p ∈ V(T) := hVold hpG
    have hpDel : p ∈ V(T.deleteVerts {c}) :=
      Graph.mem_deleteVerts_singleton_of_ne hpT hpc
    refine Graph.Connected.of_hub hpDel ?_
    intro x hx
    rw [Graph.mem_deleteVerts_singleton] at hx
    obtain ⟨a, ha, hxa⟩ := h.exists_reaches_old_vertex_delete hx.1 hx.2
    obtain ⟨b, hb, hpb⟩ := h.exists_reaches_old_vertex_delete hpT hpc
    have habReach : (T.deleteVerts {c}).Reaches a b := by
      by_cases hcold : c ∈ V(G)
      · have haDel := hxa.right_mem
        have hbDel := hpb.right_mem
        rw [Graph.mem_deleteVerts_singleton] at haDel hbDel
        have hac : a ≠ c := haDel.2
        have hbc : b ≠ c := hbDel.2
        have haGdel : a ∈ V(G.deleteVerts {c}) :=
          Graph.mem_deleteVerts_singleton_of_ne ha hac
        have hbGdel : b ∈ V(G.deleteVerts {c}) :=
          Graph.mem_deleteVerts_singleton_of_ne hb hbc
        obtain ⟨W, hW⟩ := (hG2.deleteVerts_connected hcold).reaches haGdel hbGdel
        exact h.reaches_trace_delete_of_deleteVerts_isWalk hcold hW
      · have hcpoint : c ∈ pointSet G Gdraw := by
          rw [Graph.traceGraph_vertexSet] at hcT
          exact hcT.2
        rcases hcpoint with hcV | hcE
        · exact absurd hcV hcold
        · obtain ⟨e₀, he₀, hce₀⟩ := Set.mem_iUnion₂.1 hcE
          obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he₀
          have hcyc : G.LiesOnCycle e₀ :=
            (Graph.liesOnCycle_iff_deleteEdges_reaches huv).2 (hG2.no_bridge huv)
          have hdel : (G.deleteEdges {e₀}).Connected :=
            hG2.connected.deleteEdges_singleton hcyc
          have haDel : a ∈ V(G.deleteEdges {e₀}) := by simpa using ha
          have hbDel : b ∈ V(G.deleteEdges {e₀}) := by simpa using hb
          obtain ⟨W, hW⟩ := hdel.reaches haDel hbDel
          exact h.reaches_trace_delete_of_deleteEdges_isWalk hcold he₀ hce₀ hW
    exact hpb.trans (habReach.symm.trans hxa.symm)
end IsPlaneSubdivisionExtension
end Schoenflies
namespace Schoenflies
namespace CellStructure
variable {γ : Type*} {S : CellStructure γ}
theorem exists_substWalk_raw {edge left right newEdge₁ newEdge₂ u v : γ}
    {W : List γ} (hl : S.skel.IsLink edge left right)
    (h : S.skel.IsWalk u W v) :
    ∃ W', CellStructure.SubstWalk S edge left right newEdge₁ newEdge₂ u W W' := by
  induction h with
  | nil hx => exact ⟨[], .nil _⟩
  | @cons a w b f W hfw _ ih =>
    obtain ⟨W', hW'⟩ := ih
    by_cases hf : f = edge
    · subst hf
      rcases hl.eq_and_eq_or_eq_and_eq hfw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · subst h₁; subst h₂; exact ⟨_, .forward hW'⟩
      · subst h₁; subst h₂; exact ⟨_, .backward hW'⟩
    · exact ⟨_, .other hfw hf hW'⟩
theorem exists_subdivData (hcycles : S.BoundaryCycles)
    {edge left right newVertex newEdge₁ newEdge₂ : γ}
    (hl : S.skel.IsLink edge left right)
    (hv : newVertex ∉ S.cells) (he₁ : newEdge₁ ∉ S.cells)
    (he₂ : newEdge₂ ∉ S.cells) (hv₁ : newVertex ≠ newEdge₁)
    (hv₂ : newVertex ≠ newEdge₂) (he₁₂ : newEdge₁ ≠ newEdge₂) :
    ∃ d : S.SubdivData, d.edge = edge ∧ d.left = left ∧ d.right = right ∧
      d.newVertex = newVertex ∧ d.newEdge₁ = newEdge₁ ∧ d.newEdge₂ = newEdge₂ := by
  classical
  have hex : ∀ F : γ, ∃ W' : List γ, F ∈ S.faces → ∃ u,
      S.skel.IsWalk u (S.boundary F) u ∧
        CellStructure.SubstWalk S edge left right newEdge₁ newEdge₂ u
          (S.boundary F) W' := by
    intro F
    by_cases hF : F ∈ S.faces
    · let c := hcycles.faceCycle F hF
      obtain ⟨W', hW'⟩ := exists_substWalk_raw hl c.isWalk
      exact ⟨W', fun _ => ⟨c.target, c.isWalk, hW'⟩⟩
    · exact ⟨[], fun h => (hF h).elim⟩
  choose newBoundary hnewBoundary using hex
  let d : S.SubdivData := {
    edge := edge
    left := left
    right := right
    newVertex := newVertex
    newEdge₁ := newEdge₁
    newEdge₂ := newEdge₂
    isLink := hl
    newVertex_notMem := hv
    newEdge₁_notMem := he₁
    newEdge₂_notMem := he₂
    newVertex_ne₁ := hv₁
    newVertex_ne₂ := hv₂
    newEdge_ne := he₁₂
    newBoundary := newBoundary
    boundary_subst := by
      intro F hF
      exact hnewBoundary F hF
  }
  exact ⟨d, rfl, rfl, rfl, rfl, rfl, rfl⟩
namespace SubdivData
theorem skeleton_isTwoConnected {d : S.SubdivData}
    (hS2 : S.skel.IsTwoConnected) (hlr : d.left ≠ d.right) :
    d.skeleton.IsTwoConnected := by
  have htail : d.skeleton.IsPath d.newVertex [d.newEdge₂] d.right :=
    .single d.isLink_newEdge₂ (fun h => d.newVertex_notMem (h ▸ d.right_mem_cells))
  have hfresh : d.left ∉ d.skeleton.walkVertices d.newVertex [d.newEdge₂] := by
    intro h
    rw [Graph.walkVertices_cons d.isLink_newEdge₂, Graph.walkVertices_nil] at h
    rcases h with h | h
    · exact d.newVertex_notMem (h.symm ▸ d.left_mem_cells)
    · exact hlr (by simpa using h)
  have hpath : d.skeleton.IsPath d.left [d.newEdge₁, d.newEdge₂] d.right :=
    .cons d.isLink_newEdge₁ htail hfresh
  let P := d.skeleton.pathGraphOf d.left [d.newEdge₁, d.newEdge₂]
  have hP : P.IsPathGraph d.left [d.newEdge₁, d.newEdge₂] d.right :=
    hpath.isPathGraph_pathGraphOf
  have hdel : S.skel.deleteEdges {d.edge} ≤ d.skeleton := by
    refine ⟨?_, ?_⟩
    · rw [Graph.vertexSet_deleteEdges, d.skeleton_vertexSet]
      exact Set.subset_insert _ _
    · intro e x y hlink
      change S.skel.IsLink e x y ∧ e ∉ ({d.edge} : Set γ) at hlink
      exact d.skeleton_isLink_of_old (by simpa using hlink.2) hlink.1
  have hPle : P ≤ d.skeleton := Graph.pathGraphOf_le hpath.isWalk
  have hcompat : (S.skel.deleteEdges {d.edge}).Compatible P :=
    Graph.Compatible.of_le_le hdel hPle
  have hnew : ∀ x ∈ V(P), x ≠ d.left → x ≠ d.right → x ∉ V(S.skel) := by
    intro x hx hxl hxr hxS
    rw [Graph.pathGraphOf_vertexSet, Graph.walkVertices_cons d.isLink_newEdge₁,
      Graph.walkVertices_cons d.isLink_newEdge₂, Graph.walkVertices_nil] at hx
    rcases hx with rfl | rfl | hx
    · exact hxl rfl
    · exact d.newVertex_notMem (S.mem_cells_of_mem_vertexSet hxS)
    · exact hxr (by simpa using hx)
  have hB2 : ((S.skel.deleteEdges {d.edge}).union P).IsTwoConnected :=
    hS2.replace_edge_by_path d.isLink hlr hcompat hP hnew
  have hBle : (S.skel.deleteEdges {d.edge}).union P ≤ d.skeleton :=
    Graph.union_le hdel hPle
  apply hB2.spanning_mono hBle
  intro x hx
  rw [d.skeleton_vertexSet] at hx
  rcases hx with rfl | hx
  · apply Set.mem_union_right
    rw [Graph.pathGraphOf_vertexSet, Graph.walkVertices_cons d.isLink_newEdge₁,
      Graph.walkVertices_cons d.isLink_newEdge₂, Graph.walkVertices_nil]
    simp
  · exact Set.mem_union_left _ (by simpa using hx)
theorem outerSet_realize {d : S.SubdivData} {R : S.Realization}
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (d.realize R t ht).outerSet = R.outerSet := by
  by_cases he : d.edge ∈ E(S.outerGraph)
  · have hedge : (⋃ f ∈ E(S.outerGraph), Graph.edgeArc R.drawing f) =
        Graph.edgeArc R.drawing d.edge ∪
          ⋃ f ∈ E(S.outerGraph) \ {d.edge}, Graph.edgeArc R.drawing f := by
      rw [← Set.biUnion_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
    have hnew : (⋃ f ∈ E(d.outer), Graph.edgeArc (d.realizeDrawing R t) f) =
        Graph.edgeArc R.drawing d.edge ∪
          ⋃ f ∈ E(S.outerGraph) \ {d.edge}, Graph.edgeArc R.drawing f := by
      rw [d.outer_edgeSet_of_mem he, Set.biUnion_insert, Set.biUnion_insert,
        Set.iUnion₂_congr (fun f (hf : f ∈ E(S.outerGraph) \ {d.edge}) =>
          d.edgeArc_of_ne (R := R) (t := t)
            (d.ne_newEdge₁_of_mem_cells
              (S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hf.1)))
            (d.ne_newEdge₂_of_mem_cells
              (S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hf.1)))),
        ← Set.union_assoc, d.edgeArc_new_union ht]
    have hvertex : d.realizePos R t '' V(d.outer) =
        insert (R.drawing d.edge t) (R.pos '' V(S.outerGraph)) := by
      rw [CellStructure.SubdivData.outer, subdivGraph_vertexSet]
      simp only [d.outer_isLink he, and_true, Set.setOf_eq_eq_singleton,
        Set.image_union, Set.image_singleton, d.realizePos_newVertex]
      rw [Set.union_comm]
      congr 1
      apply Set.image_congr
      intro z hz
      exact d.realizePos_of_mem_vertexSet (S.outerGraph_le.vertexSet_mono hz)
    have hM : R.drawing d.edge t ∈ Graph.edgeArc R.drawing d.edge :=
      ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
    change Graph.pointSet (d.outer.map (d.realizePos R t)) (d.realizeDrawing R t) =
      Graph.pointSet (S.outerGraph.map R.pos) R.drawing
    rw [Graph.pointSet, Graph.pointSet, Graph.vertexSet_map, Graph.vertexSet_map,
      Graph.edgeSet_map, Graph.edgeSet_map, hvertex, hnew, hedge, Set.insert_union,
      Set.insert_eq_of_mem (Set.mem_union_right _ (Set.mem_union_left _ hM))]
  · change Graph.pointSet (d.outer.map (d.realizePos R t)) (d.realizeDrawing R t) =
      Graph.pointSet (S.outerGraph.map R.pos) R.drawing
    rw [d.outer_eq he]
    have hgraph : S.outerGraph.map (d.realizePos R t) = S.outerGraph.map R.pos :=
      Graph.map_eq_of_eqOn fun z hz => d.realizePos_of_mem_vertexSet
        (S.outerGraph_le.vertexSet_mono hz)
    rw [hgraph]
    apply Graph.pointSet_congr
    intro f hf
    rw [Graph.edgeSet_map] at hf
    have hfc := S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hf)
    exact d.edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc)
      (d.ne_newEdge₂_of_mem_cells hfc)
theorem old_notMem_outer {d : S.SubdivData} {f : γ}
    (hfe : f ≠ d.edge) (hnew : f ∉ E(d.outer)) :
    f ∉ E(S.outerGraph) := by
  intro hfO
  by_cases heO : d.edge ∈ E(S.outerGraph)
  · apply hnew
    rw [d.outer_edgeSet_of_mem heO]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hfO, hfe⟩)
  · rw [d.outer_eq heO] at hnew
    exact hnew hfO
theorem edge_notMem_outer_of_newEdge₁ {d : S.SubdivData}
    (hnew : d.newEdge₁ ∉ E(d.outer)) : d.edge ∉ E(S.outerGraph) := by
  intro heO
  apply hnew
  rw [d.outer_edgeSet_of_mem heO]
  exact Set.mem_insert _ _
theorem edge_notMem_outer_of_newEdge₂ {d : S.SubdivData}
    (hnew : d.newEdge₂ ∉ E(d.outer)) : d.edge ∉ E(S.outerGraph) := by
  intro heO
  apply hnew
  rw [d.outer_edgeSet_of_mem heO]
  exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
theorem isWeaklyAdmissible_realize {d : S.SubdivData} {R : S.Realization}
    {outer dom : Set Plane} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hR : R.IsWeaklyAdmissible outer dom) :
    (d.realize R t ht).IsWeaklyAdmissible outer dom where
  isTwoConnected := by
    have hS2 : S.skel.IsTwoConnected :=
      (Graph.isTwoConnected_map_iff R.injOn_pos).1 hR.isTwoConnected
    have hlr : d.left ≠ d.right := fun h =>
      R.isDrawing.ne_of_isLink (d.isLink.map R.pos) (congrArg R.pos h)
    exact (d.skeleton_isTwoConnected hS2 hlr).map (d.realize R t ht).injOn_pos
  outerSet_eq := (d.outerSet_realize ht).trans hR.outerSet_eq
  isPolygonal := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    change e ∉ E(d.outer) at houter
    rw [d.skeleton_edgeSet] at he
    rcases he with rfl | rfl | ⟨heS, hee⟩
    · exact (d.isArcBetween_newEdge₁ ht).isPolygonal_of_subset_arc
        (R.isDrawing.edge_isArcBetween (d.isLink.map R.pos))
        (hR.isPolygonal d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₁ houter))
        (d.edgeArc_newEdge₁_subset ht)
    · exact (d.isArcBetween_newEdge₂ ht).isPolygonal_of_subset_arc
        (R.isDrawing.edge_isArcBetween (d.isLink.map R.pos))
        (hR.isPolygonal d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₂ houter))
        (d.edgeArc_newEdge₂_subset ht)
    · have hfc := S.mem_cells_of_mem_edgeSet heS
      simp only [CellStructure.SubdivData.realize_drawing]
      rw [d.edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc)
        (d.ne_newEdge₂_of_mem_cells hfc)]
      exact hR.isPolygonal heS (d.old_notMem_outer (by simpa using hee) houter)
  cell_subset := by
    intro e he houter
    change e ∈ E(d.skeleton) at he
    change e ∉ E(d.outer) at houter
    rw [d.skeleton_edgeSet] at he
    rcases he with rfl | rfl | ⟨heS, hee⟩
    · exact (d.isRefinement_realize ht).cell_subset_edge (Or.inr (Or.inl rfl)) |>.trans
        (hR.cell_subset d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₁ houter))
    · exact (d.isRefinement_realize ht).cell_subset_edge (Or.inr (Or.inr rfl)) |>.trans
        (hR.cell_subset d.edge_mem_edgeSet (d.edge_notMem_outer_of_newEdge₂ houter))
    · rw [CellStructure.SubdivData.realize_cell,
        d.realizeCell_of_mem_cells (S.mem_cells_of_mem_edgeSet heS)]
      exact hR.cell_subset heS
        (d.old_notMem_outer (by simpa using hee) houter)
  skeletonSet_subset := by
    rw [d.skeletonSet_realize ht]
    exact hR.skeletonSet_subset
end SubdivData
end CellStructure
end Schoenflies
namespace Schoenflies
namespace GeneratedPair
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
public noncomputable def subdivide
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (d : P.str.SubdivData) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom where
  str := P.str.subdivideEdge d
  generated := .subdivideEdge P.generated d
  str_combInvariants := d.combInvariants P.str_combInvariants
  str_boundaryCycles := d.boundaryCycles P.str_boundaryCycles P.str_combInvariants
  src := d.realize P.src t ht
  tgt := d.realize P.tgt (d.targetParam P.homeo t) (d.targetParam_mem_Ioo P.homeo ht)
  homeo := d.realizeHomeo P.homeo ht
  src_isCellDecomposition :=
    (d.realize_isCellDecomposition_and_isFaceJordan ht P.str_combInvariants
      P.src_isCellDecomposition P.src_isFaceJordan).1
  tgt_isCellDecomposition :=
    (d.realize_isCellDecomposition_and_isFaceJordan (d.targetParam_mem_Ioo P.homeo ht)
      P.str_combInvariants P.tgt_isCellDecomposition P.tgt_isFaceJordan).1
  src_isFaceJordan :=
    (d.realize_isCellDecomposition_and_isFaceJordan ht P.str_combInvariants
      P.src_isCellDecomposition P.src_isFaceJordan).2.1
  tgt_isFaceJordan :=
    (d.realize_isCellDecomposition_and_isFaceJordan (d.targetParam_mem_Ioo P.homeo ht)
      P.str_combInvariants P.tgt_isCellDecomposition P.tgt_isFaceJordan).2.1
  tgtInterior_isOpen := P.tgtInterior_isOpen
  tgtInterior_frontier_subset := by
    rw [d.skeletonSet_realize (d.targetParam_mem_Ioo P.homeo ht)]
    exact P.tgtInterior_frontier_subset
  tgt_isPolygonal := by
    intro e he
    change e ∈ E(d.skeleton) at he
    rw [d.skeleton_edgeSet] at he
    rcases he with rfl | rfl | ⟨heS, -⟩
    · exact (d.isArcBetween_newEdge₁ (d.targetParam_mem_Ioo P.homeo ht)).isPolygonal_of_subset_arc
        (P.tgt.isDrawing.edge_isArcBetween (d.isLink.map P.tgt.pos))
        (P.tgt_isPolygonal d.edge_mem_edgeSet)
        (d.edgeArc_newEdge₁_subset (d.targetParam_mem_Ioo P.homeo ht))
    · exact (d.isArcBetween_newEdge₂ (d.targetParam_mem_Ioo P.homeo ht)).isPolygonal_of_subset_arc
        (P.tgt.isDrawing.edge_isArcBetween (d.isLink.map P.tgt.pos))
        (P.tgt_isPolygonal d.edge_mem_edgeSet)
        (d.edgeArc_newEdge₂_subset (d.targetParam_mem_Ioo P.homeo ht))
    · have hfc := P.str.mem_cells_of_mem_edgeSet heS
      simp only [CellStructure.SubdivData.realize_drawing]
      rw [d.edgeArc_of_ne (d.ne_newEdge₁_of_mem_cells hfc)
        (d.ne_newEdge₂_of_mem_cells hfc)]
      exact P.tgt_isPolygonal heS
  src_isWeaklyAdmissible := d.isWeaklyAdmissible_realize ht P.src_isWeaklyAdmissible
  tgt_isWeaklyAdmissible := d.isWeaklyAdmissible_realize
    (d.targetParam_mem_Ioo P.homeo ht) P.tgt_isWeaklyAdmissible
@[simp] theorem subdivide_src
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (d : P.str.SubdivData) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (P.subdivide d ht).src = d.realize P.src t ht := rfl
@[simp] theorem subdivide_tgt
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (d : P.str.SubdivData) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (P.subdivide d ht).tgt =
      d.realize P.tgt (d.targetParam P.homeo t) (d.targetParam_mem_Ioo P.homeo ht) := rfl
public structure SubdivideAtData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (p : Plane) where
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  parent : γ → γ
  refines_src : pair.src.Refines P.src parent
  refines_tgt : pair.tgt.Refines P.tgt parent
  skeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  targetSkeletonSet_eq : pair.tgt.skeletonSet = P.tgt.skeletonSet
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  vertexSet_eq : V(pair.src.graph) = insert p V(P.src.graph)
  targetVertexSet_eq :
    V(pair.tgt.graph) = insert (P.homeo.toFun p) V(P.tgt.graph)
theorem exists_subdivideAtData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {p : Plane}
    (hp : p ∈ P.src.skeletonSet) : Nonempty (SubdivideAtData P p) := by
  classical
  by_cases hpV : p ∈ V(P.src.graph)
  · exact ⟨{
      pair := P
      parent := id
      refines_src := CellStructure.Realization.Refines.refl P.src
      refines_tgt := CellStructure.Realization.Refines.refl P.tgt
      skeletonSet_eq := rfl
      targetSkeletonSet_eq := rfl
      homeo_eqOn := fun _ _ => rfl
      vertexSet_eq := (Set.insert_eq_of_mem hpV).symm
      targetVertexSet_eq := by
        rw [P.src.vertexSet_graph] at hpV
        obtain ⟨a, ha, rfl⟩ := hpV
        rw [P.homeo.pos_apply ha, P.tgt.vertexSet_graph]
        have hmem : P.tgt.pos a ∈ P.tgt.pos '' V(P.str.skel) := ⟨a, ha, rfl⟩
        exact (Set.insert_eq_of_mem hmem).symm
    }⟩
  · rcases hp with hpoldV | hpedge
    · exact absurd hpoldV hpV
    · obtain ⟨e, heR, t, ht, rfl⟩ := Set.mem_iUnion₂.1 hpedge
      have heS : e ∈ E(P.str.skel) := by rwa [P.src.edgeSet_graph] at heR
      obtain ⟨left, right, hlr⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heS
      have ht0 : t ≠ 0 := by
        intro h
        apply hpV
        rw [h]
        exact (P.src.isDrawing.edge_param heR).2.2.left_mem
      have ht1 : t ≠ 1 := by
        intro h
        apply hpV
        rw [h]
        exact (P.src.isDrawing.edge_param heR).2.2.right_mem
      have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      letI : Finite (Fin 3) := inferInstance
      obtain ⟨fresh, hfresh, havoid⟩ :=
        exists_injective_avoiding P.str.cells P.str.finite_cells (Fin 3)
      have h01 : fresh 0 ≠ fresh 1 := fun h => by
        have := hfresh h
        omega
      have h02 : fresh 0 ≠ fresh 2 := fun h => by
        have := hfresh h
        omega
      have h12 : fresh 1 ≠ fresh 2 := fun h => by
        have := hfresh h
        omega
      obtain ⟨d, hdedge, -, -, -, -, -⟩ :=
        CellStructure.exists_subdivData P.str_boundaryCycles hlr
          (havoid 0) (havoid 1) (havoid 2) h01 h02 h12
      let T := P.subdivide d htIoo
      exact ⟨{
        pair := T
        parent := d.parent
        refines_src :=
          (d.realize_isCellDecomposition_and_isFaceJordan htIoo P.str_combInvariants
            P.src_isCellDecomposition P.src_isFaceJordan).2.2
        refines_tgt :=
          (d.realize_isCellDecomposition_and_isFaceJordan
            (d.targetParam_mem_Ioo P.homeo htIoo) P.str_combInvariants
            P.tgt_isCellDecomposition P.tgt_isFaceJordan).2.2
        skeletonSet_eq := d.skeletonSet_realize htIoo
        targetSkeletonSet_eq :=
          d.skeletonSet_realize (d.targetParam_mem_Ioo P.homeo htIoo)
        homeo_eqOn := fun _ _ => rfl
        vertexSet_eq := by
          change V(d.realizeGraph P.src t) = _
          rw [d.realizeGraph_vertexSet, hdedge]
        targetVertexSet_eq := by
          change V(d.realizeGraph P.tgt (d.targetParam P.homeo t)) = _
          rw [d.realizeGraph_vertexSet,
            d.drawing_targetParam P.homeo (Set.Ioo_subset_Icc_self htIoo), hdedge]
      }⟩
public structure SubdivideTargetAtData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (p : Plane) where
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  parent : γ → γ
  refines_src : pair.src.Refines P.src parent
  refines_tgt : pair.tgt.Refines P.tgt parent
  sourceSkeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  skeletonSet_eq : pair.tgt.skeletonSet = P.tgt.skeletonSet
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  vertexSet_eq : V(pair.tgt.graph) = insert p V(P.tgt.graph)
theorem exists_subdivideTargetAtData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {p : Plane}
    (hp : p ∈ P.tgt.skeletonSet) : Nonempty (SubdivideTargetAtData P p) := by
  let q := P.homeo.invFun p
  have hq : q ∈ P.src.skeletonSet := by
    rw [← P.homeo.symm.image_skeletonSet]
    exact ⟨p, hp, rfl⟩
  obtain ⟨w⟩ := exists_subdivideAtData P hq
  exact ⟨{
    pair := w.pair
    parent := w.parent
    refines_src := w.refines_src
    refines_tgt := w.refines_tgt
    sourceSkeletonSet_eq := w.skeletonSet_eq
    skeletonSet_eq := w.targetSkeletonSet_eq
    homeo_eqOn := w.homeo_eqOn
    vertexSet_eq := by
      rw [w.targetVertexSet_eq, P.homeo.rightInvOn hp]
  }⟩
public structure SubdivideSetData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (s : Set Plane) where
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  parent : γ → γ
  refines_src : pair.src.Refines P.src parent
  refines_tgt : pair.tgt.Refines P.tgt parent
  skeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  vertexSet_subset : s ⊆ V(pair.src.graph)
theorem exists_subdivideSetData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {s : Set Plane}
    (hs : s.Finite) (hsub : s ⊆ P.src.skeletonSet) :
    Nonempty (SubdivideSetData P s) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact ⟨{
        pair := P
        parent := id
        refines_src := CellStructure.Realization.Refines.refl P.src
        refines_tgt := CellStructure.Realization.Refines.refl P.tgt
        skeletonSet_eq := rfl
        homeo_eqOn := fun _ _ => rfl
        vertexSet_subset := Set.empty_subset _
      }⟩
  | @insert a s ha hs ih =>
      have hskeleton : s ⊆ P.src.skeletonSet := fun x hx =>
        hsub (Set.mem_insert_of_mem a hx)
      obtain ⟨w⟩ := ih hskeleton
      have haSkeleton : a ∈ w.pair.src.skeletonSet := by
        rw [w.skeletonSet_eq]
        exact hsub (Set.mem_insert a s)
      obtain ⟨q⟩ := exists_subdivideAtData w.pair haSkeleton
      exact ⟨{
        pair := q.pair
        parent := w.parent ∘ q.parent
        refines_src := q.refines_src.trans w.refines_src
        refines_tgt := q.refines_tgt.trans w.refines_tgt
        skeletonSet_eq := q.skeletonSet_eq.trans w.skeletonSet_eq
        homeo_eqOn := by
          intro x hx
          calc
            q.pair.homeo.toFun x = w.pair.homeo.toFun x :=
              q.homeo_eqOn (by rwa [w.skeletonSet_eq])
            _ = P.homeo.toFun x := w.homeo_eqOn hx
        vertexSet_subset := by
          intro x hx
          rw [q.vertexSet_eq]
          rcases hx with rfl | hx
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (w.vertexSet_subset hx)
      }⟩
public structure SubdivideTargetSetData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (s : Set Plane) where
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  parent : γ → γ
  refines_src : pair.src.Refines P.src parent
  refines_tgt : pair.tgt.Refines P.tgt parent
  sourceSkeletonSet_eq : pair.src.skeletonSet = P.src.skeletonSet
  skeletonSet_eq : pair.tgt.skeletonSet = P.tgt.skeletonSet
  homeo_eqOn : Set.EqOn pair.homeo.toFun P.homeo.toFun P.src.skeletonSet
  vertexSet_subset : s ⊆ V(pair.tgt.graph)
theorem exists_subdivideTargetSetData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {s : Set Plane}
    (hs : s.Finite) (hsub : s ⊆ P.tgt.skeletonSet) :
    Nonempty (SubdivideTargetSetData P s) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact ⟨{
        pair := P
        parent := id
        refines_src := CellStructure.Realization.Refines.refl P.src
        refines_tgt := CellStructure.Realization.Refines.refl P.tgt
        sourceSkeletonSet_eq := rfl
        skeletonSet_eq := rfl
        homeo_eqOn := fun _ _ => rfl
        vertexSet_subset := Set.empty_subset _
      }⟩
  | @insert a s ha hs ih =>
      have hskeleton : s ⊆ P.tgt.skeletonSet := fun x hx =>
        hsub (Set.mem_insert_of_mem a hx)
      obtain ⟨w⟩ := ih hskeleton
      have haSkeleton : a ∈ w.pair.tgt.skeletonSet := by
        rw [w.skeletonSet_eq]
        exact hsub (Set.mem_insert a s)
      obtain ⟨q⟩ := exists_subdivideTargetAtData w.pair haSkeleton
      exact ⟨{
        pair := q.pair
        parent := w.parent ∘ q.parent
        refines_src := q.refines_src.trans w.refines_src
        refines_tgt := q.refines_tgt.trans w.refines_tgt
        sourceSkeletonSet_eq := q.sourceSkeletonSet_eq.trans w.sourceSkeletonSet_eq
        skeletonSet_eq := q.skeletonSet_eq.trans w.skeletonSet_eq
        homeo_eqOn := by
          intro x hx
          calc
            q.pair.homeo.toFun x = w.pair.homeo.toFun x :=
              q.homeo_eqOn (by rwa [w.sourceSkeletonSet_eq])
            _ = P.homeo.toFun x := w.homeo_eqOn hx
        vertexSet_subset := by
          intro x hx
          rw [q.vertexSet_eq]
          rcases hx with rfl | hx
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (w.vertexSet_subset hx)
      }⟩
end GeneratedPair
end Schoenflies
namespace Schoenflies
open Graph
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
public structure CommonSubdivisionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) where
  graph : Graph Plane γ
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  parent : γ → γ
  graph_isTwoConnected : graph.IsTwoConnected
  graph_le : graph ≤ H
  isPartialTransferOf : IsPartialTransferOf pair P graph Hdraw parent
public noncomputable def commonSubdivisionData [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    CommonSubdivisionData P H Hdraw := by
  classical
  let K := Graph.traceGraph H Hdraw P.src.skeletonSet
  have hKle : K ≤ H := Graph.traceGraph_le _
  letI : H.Finite := hH.finite
  letI : K.Finite := Graph.Finite.of_le hKle
  have hK2 : K.IsTwoConnected :=
    trace_isTwoConnected hH P.src_isWeaklyAdmissible.isTwoConnected
  have hvertices : V(K) ⊆ P.src.skeletonSet := by
    intro x hx
    rw [Graph.traceGraph_vertexSet] at hx
    exact hx.2
  let w := Classical.choice (GeneratedPair.exists_subdivideSetData P
    (Graph.finite_vertexSet K) hvertices)
  exact {
    graph := K
    pair := w.pair
    parent := w.parent
    graph_isTwoConnected := hK2
    graph_le := hKle
    isPartialTransferOf := {
      refines_src := w.refines_src
      refines_tgt := w.refines_tgt
      sourceSkeletonSet_subset := by rw [w.skeletonSet_eq]
      homeo_eqOn := w.homeo_eqOn
      skeletonSet_eq := w.skeletonSet_eq.trans (trace_pointSet hH).symm
      vertexSet_subset := w.vertexSet_subset
    }
  }
theorem commonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    CommonSubdivision P H Hdraw := by
  let w := commonSubdivisionData hH
  exact ⟨w.graph, w.pair, w.parent, w.graph_isTwoConnected, w.graph_le,
    w.isPartialTransferOf⟩
theorem transfer_of_ears [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsPartialTransferOf T P H Hdraw par :=
  transfer_of_ears_of_commonSubdivision hH (commonSubdivision hH)
theorem finite_transfer_toward_square [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.src srcOuter srcDom H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTransferOf T P H Hdraw par :=
  finite_transfer_toward_square_of_commonSubdivision hH (commonSubdivision hH)
end Schoenflies
end


-- === MOD: Schoenflies.FreshAccess ===
section
open Metric Set
namespace Schoenflies
variable {D K F N : Set Plane} {cells : Set (Set Plane)} {p v a z : Plane} {r s t ε : ℝ}
theorem convex_accessCone (p v : Plane) (s : ℝ) : Convex ℝ (accessCone p v s) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hαβ
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  set A := ‖x - p‖ with hA
  set B := ‖y - p‖ with hB
  set Ix := inner ℝ v (x - p) with hIx
  set Iy := inner ℝ v (y - p) with hIy
  have hshift : α • x + (1 - α) • y - p = α • (x - p) + (1 - α) • (y - p) := by module
  have hnorm : ‖α • x + (1 - α) • y - p‖ ≤ α * A + (1 - α) * B := by
    rw [hshift]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα,
      abs_of_nonneg hβ]
  have hinner : inner ℝ v (α • x + (1 - α) • y - p) = α * Ix + (1 - α) * Iy := by
    rw [hshift, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcomb : ∀ c d : ℝ, min c d ≤ α * c + (1 - α) * d ∧ α * c + (1 - α) * d ≤ max c d := by
    intro c d
    have h1 : α * min c d ≤ α * c := mul_le_mul_of_nonneg_left (min_le_left _ _) hα
    have h2 : (1 - α) * min c d ≤ (1 - α) * d := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ
    have h3 : α * c ≤ α * max c d := mul_le_mul_of_nonneg_left (le_max_left _ _) hα
    have h4 : (1 - α) * d ≤ (1 - α) * max c d := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
    constructor <;> nlinarith
  refine ⟨hnorm.trans_lt (lt_of_le_of_lt (hcomb A B).2 (max_lt hx1 hy1)), ?_⟩
  rw [hinner]
  have hdef : min (Ix - A / 2) (Iy - B / 2) ≤ α * (Ix - A / 2) + (1 - α) * (Iy - B / 2) :=
    (hcomb (Ix - A / 2) (Iy - B / 2)).1
  have hminpos : 0 < min (Ix - A / 2) (Iy - B / 2) :=
    lt_min (by linarith) (by linarith)
  nlinarith
theorem isPreconnected_accessCone (p v : Plane) (s : ℝ) :
    IsPreconnected (accessCone p v s) := (convex_accessCone p v s).isPreconnected
private theorem half_lt_inner_self (hv : ‖v‖ = 1) : 1 / 2 < inner ℝ v v := by
  rw [real_inner_self_eq_norm_sq, hv]
  norm_num
private theorem dist_apex_axis (hv : ‖v‖ = 1) (ht : 0 < t) : dist p (p + t • v) = t := by
  have hshift : p + t • v - p = t • v := by module
  rw [dist_comm, dist_eq_norm, hshift, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
theorem mem_closure_accessCone (hv : ‖v‖ = 1) (hs : 0 < s) : p ∈ closure (accessCone p v s) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨p + (min ε s / 2) • v, ?_, ?_⟩
  · have hpos : 0 < min ε s / 2 := by positivity
    have hlt : min ε s / 2 < s := by
      have := min_le_right ε s
      linarith
    exact mem_accessCone hv (half_lt_inner_self hv) hpos hlt
  · have hpos : 0 < min ε s / 2 := by positivity
    rw [dist_apex_axis hv hpos]
    have := min_le_left ε s
    linarith
theorem polyAccessible_accessCone (hv : ‖v‖ = 1) (hs : 0 < s) (hsub : accessCone p v s ⊆ N) :
    PolyAccessible N p := by
  have hhalf : (0:ℝ) < s / 2 := by linarith
  have hmono : accessCone p v (s / 2) ⊆ accessCone p v s := accessCone_mono (by linarith)
  have hz : p + (s / 2) • v ∈ accessCone p v s :=
    mem_accessCone hv (half_lt_inner_self hv) hhalf (by linarith)
  refine PolyAccessible.of_openSegment (hsub hz) ?_
  exact ((openSegment_subset_accessCone hv (half_lt_inner_self hv) hhalf).trans hmono).trans hsub
theorem exists_accessCone_disjoint (h : StronglyAccessible D a) (hK : IsCompact K) (ha : a ∉ K) :
    ∃ (v : Plane) (s : ℝ), ‖v‖ = 1 ∧ 0 < s ∧ accessCone a v s ⊆ D ∧
      Disjoint (accessCone a v s) K := by
  obtain ⟨v, hv, r, hr, hcone⟩ := h.exists_cone
  obtain ⟨ρ, hρ, hball⟩ := Plane.exists_ball_subset_diff isOpen_univ hK ⟨mem_univ a, ha⟩
  refine ⟨v, min r ρ, hv, lt_min hr hρ, hcone _ (min_le_left _ _), ?_⟩
  refine Set.disjoint_left.2 fun x hx hxK => ?_
  exact (hball (accessCone_subset_ball_self (accessCone_mono (min_le_right r ρ) hx))).2 hxK
public def CellsAbsorbIn (D K : Set Plane) (cells : Set (Set Plane)) : Prop :=
  ∀ N : Set Plane, N ⊆ D → IsPreconnected N → Disjoint N K →
    ∀ R ∈ cells, (N ∩ R).Nonempty → N ⊆ R
theorem CellsAbsorb.cellsAbsorbIn (h : CellsAbsorb K cells) : CellsAbsorbIn D K cells :=
  fun N _ hN hdisj R hR hmeet => h N hN hdisj R hR hmeet
theorem accessCone_subset_cell (habs : CellsAbsorb K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F)
    (hv : ‖v‖ = 1) (hs : 0 < s) (hD : accessCone a v s ⊆ D)
    (hdisj : Disjoint (accessCone a v s) K) :
    accessCone a v s ⊆ F := by
  obtain ⟨x, hx⟩ := accessCone_nonempty hv hs
  obtain ⟨R, hR, hxR⟩ := hcover x (hD hx) (Set.disjoint_left.1 hdisj hx)
  have hsub : accessCone a v s ⊆ R :=
    habs _ (isPreconnected_accessCone a v s) hdisj R hR ⟨x, hx, hxR⟩
  rw [← hunique R hR (closure_mono hsub (mem_closure_accessCone hv hs))]
  exact hsub
theorem accessCone_subset_cell_in (habs : CellsAbsorbIn D K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F)
    (hv : ‖v‖ = 1) (hs : 0 < s) (hD : accessCone a v s ⊆ D)
    (hdisj : Disjoint (accessCone a v s) K) :
    accessCone a v s ⊆ F := by
  obtain ⟨x, hx⟩ := accessCone_nonempty hv hs
  obtain ⟨R, hR, hxR⟩ := hcover x (hD hx) (Set.disjoint_left.1 hdisj hx)
  have hsub : accessCone a v s ⊆ R :=
    habs _ hD (isPreconnected_accessCone a v s) hdisj R hR ⟨x, hx, hxR⟩
  rw [← hunique R hR (closure_mono hsub (mem_closure_accessCone hv hs))]
  exact hsub
theorem polyAccessible_of_stronglyAccessible (h : StronglyAccessible D a) (hK : IsCompact K)
    (ha : a ∉ K) (habs : CellsAbsorb K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F) :
    PolyAccessible F a := by
  obtain ⟨v, s, hv, hs, hD, hdisj⟩ := exists_accessCone_disjoint h hK ha
  exact polyAccessible_accessCone hv hs
    (accessCone_subset_cell habs hcover hunique hv hs hD hdisj)
theorem polyAccessible_of_stronglyAccessible_in (h : StronglyAccessible D a)
    (hK : IsCompact K) (ha : a ∉ K) (habs : CellsAbsorbIn D K cells)
    (hcover : ∀ x ∈ D, x ∉ K → ∃ R ∈ cells, x ∈ R)
    (hunique : ∀ R ∈ cells, a ∈ closure R → R = F) :
    PolyAccessible F a := by
  obtain ⟨v, s, hv, hs, hD, hdisj⟩ := exists_accessCone_disjoint h hK ha
  exact polyAccessible_accessCone hv hs
    (accessCone_subset_cell_in habs hcover hunique hv hs hD hdisj)
end Schoenflies
end


-- === MOD: Schoenflies.FiniteTransferTarget ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
public structure IsTargetPartialTransferOf
    (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop where
  refines_src : T.src.Refines P.src par
  refines_tgt : T.tgt.Refines P.tgt par
  sourceSkeletonSet_subset : P.src.skeletonSet ⊆ T.src.skeletonSet
  homeo_eqOn : Set.EqOn T.homeo.toFun P.homeo.toFun P.src.skeletonSet
  skeletonSet_eq : T.tgt.skeletonSet = pointSet B Hdraw
  vertexSet_subset : V(B) ⊆ V(T.tgt.graph)
theorem IsTargetPartialTransferOf.targetSkeletonSet_subset
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (hT : IsTargetPartialTransferOf T P B Hdraw par) :
    P.tgt.skeletonSet ⊆ T.tgt.skeletonSet := by
  intro y hy
  rw [← P.homeo.image_skeletonSet] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxT : x ∈ T.src.skeletonSet := hT.sourceSkeletonSet_subset hx
  have himage : T.homeo.toFun x ∈ T.tgt.skeletonSet := by
    rw [← T.homeo.image_skeletonSet]
    exact Set.mem_image_of_mem T.homeo.toFun hxT
  rwa [hT.homeo_eqOn hx] at himage
theorem IsTargetPartialTransferOf.source_pos_eq_invFun_target_pos
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (hT : IsTargetPartialTransferOf T P B Hdraw par) {v : γ}
    (hv : v ∈ V(T.str.skel)) (hvP : T.tgt.pos v ∈ P.tgt.skeletonSet) :
    T.src.pos v = P.homeo.invFun (T.tgt.pos v) := by
  have hinvP : P.homeo.invFun (T.tgt.pos v) ∈ P.src.skeletonSet := by
    rw [← P.homeo.symm.image_skeletonSet]
    exact ⟨T.tgt.pos v, hvP, rfl⟩
  apply T.homeo.injOn
  · exact T.src.pos_mem_skeletonSet hv
  · exact hT.sourceSkeletonSet_subset hinvP
  · rw [T.homeo.pos_apply hv, hT.homeo_eqOn hinvP,
      P.homeo.rightInvOn hvP]
public structure IsTargetTransferOf
    (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (par : γ → γ) : Prop
    extends IsTargetPartialTransferOf T P H Hdraw par where
  src_isAdmissible : T.src.IsAdmissible srcOuter srcDom
  tgt_isAdmissible : T.tgt.IsAdmissible tgtOuter tgtDom
public def TargetCommonSubdivision
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∃ (K : Graph Plane γ) (T₀ : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
      (par₀ : γ → γ),
    K.IsTwoConnected ∧ K ≤ H ∧ IsTargetPartialTransferOf T₀ P K Hdraw par₀
public def TargetEarStep [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∃ (T' : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par' : γ → γ),
        IsTargetPartialTransferOf T' P (B.union (H.pathGraphOf a D)) Hdraw par'
public structure TargetEarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a : Plane) (D : List γ) where
  splitData : T.str.SplitData
  srcPos : γ → Plane
  srcDraw : γ → ℝ → Plane
  tgtPos : γ → Plane
  tgtDraw : γ → ℝ → Plane
  srcCrosscut : splitData.EarCrosscut T.src srcPos srcDraw
  tgtCrosscut : splitData.EarCrosscut T.tgt tgtPos tgtDraw
  earHomeo : splitData.EarHomeo srcPos srcDraw tgtPos tgtDraw
  srcEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (Graph.edgeArc srcDraw e)
  tgtEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (Graph.edgeArc tgtDraw e)
  tgtEarSet_eq : splitData.earSet tgtPos tgtDraw = Graph.edgesCover Hdraw D
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.tgt tgtPos tgtDraw tgtCrosscut).graph)
namespace TargetEarStepData
variable {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
  {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {a : Plane} {D : List γ}
public noncomputable def pair (w : TargetEarStepData T B H Hdraw a D) :
    GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom :=
  T.split T.str_combInvariants w.splitData w.srcPos w.srcDraw w.tgtPos w.tgtDraw
    w.srcCrosscut w.tgtCrosscut w.earHomeo w.srcEdgePolygonal w.tgtEdgePolygonal
@[simp] theorem pair_src (w : TargetEarStepData T B H Hdraw a D) :
    w.pair.src =
      w.splitData.realize T.src w.srcPos w.srcDraw w.srcCrosscut := rfl
@[simp] theorem pair_tgt (w : TargetEarStepData T B H Hdraw a D) :
    w.pair.tgt =
      w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut := rfl
theorem isTargetPartialTransferOf_pair
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom} {b : Plane}
    {par : γ → γ} (w : TargetEarStepData T B H Hdraw a D)
    (hdraw : H.IsDrawing Hdraw) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (hT : IsTargetPartialTransferOf T P B Hdraw par) :
    IsTargetPartialTransferOf w.pair P (B.union (H.pathGraphOf a D)) Hdraw
      (par ∘ w.splitData.parent) where
  refines_src :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.srcCrosscut
      T.str_combInvariants T.src_isCellDecomposition T.src_isFaceJordan).2.2).trans
      hT.refines_src
  refines_tgt :=
    ((w.splitData.isCellDecomposition_and_isFaceJordan_realize w.tgtCrosscut
      T.str_combInvariants T.tgt_isCellDecomposition T.tgt_isFaceJordan).2.2).trans
      hT.refines_tgt
  sourceSkeletonSet_subset :=
    hT.sourceSkeletonSet_subset.trans
      (w.splitData.skeletonSet_subset_realize w.srcCrosscut)
  homeo_eqOn := by
    intro x hx
    calc
      w.pair.homeo.toFun x = T.homeo.toFun x :=
        w.splitData.splitHomeo_eqOn
          (g := T.homeo) (hE₁ := w.srcCrosscut) (hE₂ := w.tgtCrosscut)
          (m := w.earHomeo) (hT.sourceSkeletonSet_subset hx)
      _ = P.homeo.toFun x := hT.homeo_eqOn hx
  skeletonSet_eq := by
    change (w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut).skeletonSet = _
    rw [w.splitData.skeletonSet_realize, hT.skeletonSet_eq, w.tgtEarSet_eq,
      Graph.pointSet_union, hdraw.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)]
  vertexSet_subset := by
    change V(B.union (H.pathGraphOf a D)) ⊆
      V((w.splitData.realize T.tgt w.tgtPos w.tgtDraw w.tgtCrosscut).graph)
    exact w.vertexSet_subset
end TargetEarStepData
public def TargetEarStepConstruction [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (_hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      Nonempty (TargetEarStepData T B H Hdraw a D)
theorem targetEarStep_of_data [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hbuild : TargetEarStepConstruction P H Hdraw hH) :
    TargetEarStep P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint T par hT
  rcases Graph.ear_edges_notMem_or_union_eq hBH hpath hab haB hbB hint with hnew | hsame
  · obtain ⟨w⟩ := hbuild B a b D hB hBH hpath hab haB hbB hint hnew T par hT
    exact ⟨w.pair, par ∘ w.splitData.parent,
      w.isTargetPartialTransferOf_pair hH.isDrawing hpath hab hT⟩
  · refine ⟨T, par, ?_⟩
    rw [hsame]
    exact hT
theorem exists_target_face_of_ear
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {par : γ → γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hint : ∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    (hT : IsTargetPartialTransferOf T P B Hdraw par) :
    ∃ u v F, u ∈ V(T.str.skel) ∧ v ∈ V(T.str.skel) ∧ u ≠ v ∧
      T.tgt.pos u = a ∧ T.tgt.pos v = b ∧ F ∈ T.str.faces ∧
      Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell F ∧
      T.str.sub u F ∧ T.str.sub v F := by
  have haT := hT.vertexSet_subset haB
  have hbT := hT.vertexSet_subset hbB
  rw [CellStructure.Realization.vertexSet_graph] at haT hbT
  obtain ⟨u, hu, hua⟩ := haT
  obtain ⟨v, hv, hvb⟩ := hbT
  have huv : u ≠ v := by
    intro huv
    apply hab
    rw [← hua, ← hvb, huv]
  have harc : IsArcBetween (Graph.edgesCover Hdraw D) a b :=
    hH.isDrawing.path_isArcBetween hpath (hpath.ne_nil hab)
  let N := Graph.edgesCover Hdraw D \ {a, b}
  have hNconn : IsPreconnected N := harc.isConnected_diff.isPreconnected
  have hNne : N.Nonempty := harc.isConnected_diff.nonempty
  have hND : N ⊆ tgtDom := by
    intro x hx
    exact hH.pointSet_subset
      (Graph.edgesCover_subset_pointSet (fun g hg => hpath.edge_mem hg) hx.1)
  have hNdisj : Disjoint N T.tgt.skeletonSet := by
    rw [hT.skeletonSet_eq]
    refine Set.disjoint_left.2 fun x hx hxB ↦ hx.2 ?_
    exact hH.isDrawing.edgesCover_inter_pointSet hBH hpath hint hnew ⟨hx.1, hxB⟩
  obtain ⟨F, hF, hNF, huF, hvF, -⟩ :=
    T.tgt_isCellDecomposition.exists_face_of_ear
      (T.tgt_isCellDecomposition.cellsAbsorb T.tgt_isFaceJordan)
      hNconn hNne hND hNdisj hu hv
      (hua ▸ harc.left_mem_closure_diff) (hvb ▸ harc.right_mem_closure_diff)
  exact ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hNF, huF, hvF⟩
theorem target_ear_edge_not_outer
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {F : γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hpath : H.IsPath a D b) (hF : F ∈ T.str.faces)
    (hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell F) :
    ∀ e ∈ D, ¬ Graph.edgeArc Hdraw e ⊆ tgtOuter := by
  intro e he houter
  have houterSkel : tgtOuter ⊆ T.tgt.skeletonSet := by
    intro z hz
    apply T.tgt.outerSet_subset_skeletonSet
    rw [T.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hz
  have harcPair : edgeArc Hdraw e ⊆ ({a, b} : Set Plane) := by
    intro z hz
    by_contra hzpair
    have hzCell : z ∈ T.tgt.cell F :=
      hinside ⟨Graph.mem_edgesCover he hz, hzpair⟩
    have hzSkel : z ∈ T.tgt.skeletonSet := houterSkel (houter hz)
    exact Set.disjoint_left.1
      (T.tgt.disjoint_cell_skeletonSet T.tgt_isCellDecomposition hF) hzCell hzSkel
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (hpath.edge_mem he)
  have harc := hH.isDrawing.edge_isArcBetween hxy
  have hxyne := hH.isDrawing.ne_of_isLink hxy
  rcases harcPair harc.left_mem with rfl | rfl <;>
    rcases harcPair harc.right_mem with rfl | rfl
  · exact hxyne rfl
  · exact harc.not_subset_pair harcPair
  · exact harc.not_subset_pair (by simpa [Set.pair_comm] using harcPair)
  · exact hxyne rfl
theorem target_ear_edge_polygonal
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {F : γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hpath : H.IsPath a D b) (hF : F ∈ T.str.faces)
    (hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell F) :
    ∀ e ∈ D, IsPolygonal (Graph.edgeArc Hdraw e) := by
  intro e he
  rcases hH.edge_dichotomy (hpath.edge_mem he) with houter | hpoly
  · exact absurd houter (target_ear_edge_not_outer hH hpath hF hinside e he)
  · exact hpoly.1
public def TargetBoundaryAnchored {β : Type*}
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane β) (Hdraw : β → ℝ → Plane) : Prop :=
  ∀ {f : β} {y : Plane}, f ∈ E(H) → H.Inc f y → y ∈ tgtOuter →
    ¬ edgeArc Hdraw f ⊆ tgtOuter →
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun y)
public def NewTargetBoundaryAnchored {β : Type*}
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (base : Set Plane)
    (H : Graph Plane β) (Hdraw : β → ℝ → Plane) : Prop :=
  ∀ {B : Graph Plane β}, B ≤ H → base ⊆ pointSet B Hdraw →
    ∀ {f : β} {y : Plane}, f ∈ E(H) → f ∉ E(B) → H.Inc f y → y ∈ tgtOuter →
      ¬ edgeArc Hdraw f ⊆ tgtOuter →
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun y)
theorem TargetBoundaryAnchored.new
    {β : Type*} {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane β} {Hdraw : β → ℝ → Plane}
    (h : TargetBoundaryAnchored P H Hdraw) (base : Set Plane) :
    NewTargetBoundaryAnchored P base H Hdraw := by
  intro B hBH _ f y hf _ hinc hy hnot
  exact h hf hinc hy hnot
public def NonouterIncidenceUniqueAtBoundary {β : Type*}
    (H : Graph Plane β) (Hdraw : β → ℝ → Plane) (outer : Set Plane) : Prop :=
  ∀ {z : Plane} {e f : β}, z ∈ outer → e ∈ E(H) → f ∈ E(H) →
    H.Inc e z → H.Inc f z →
    ¬ edgeArc Hdraw e ⊆ outer → ¬ edgeArc Hdraw f ⊆ outer → e = f
public def NoNewNonouterIncidenceAtBoundary {β : Type*}
    (base : Set Plane) (H : Graph Plane β) (Hdraw : β → ℝ → Plane)
    (outer : Set Plane) : Prop :=
  ∀ {B : Graph Plane β}, B ≤ H → base ⊆ pointSet B Hdraw →
    ∀ {z : Plane} {e f : β}, z ∈ outer → e ∈ E(H) → f ∈ E(B) →
      H.Inc e z → B.Inc f z →
      ¬ edgeArc Hdraw e ⊆ outer → ¬ edgeArc Hdraw f ⊆ outer →
      e ∉ E(B) → False
theorem NonouterIncidenceUniqueAtBoundary.noNew
    {β : Type*} {H : Graph Plane β} {Hdraw : β → ℝ → Plane} {outer : Set Plane}
    (h : NonouterIncidenceUniqueAtBoundary H Hdraw outer) (base : Set Plane) :
    NoNewNonouterIncidenceAtBoundary base H Hdraw outer := by
  intro B hBH _ z e f hz he hf heinc hfinc henot hfnot heNew
  have hfH : f ∈ E(H) := hBH.edgeSet_mono hf
  have hfincH : H.Inc f z := (hBH.inc_congr hf).1 hfinc
  have hef : e = f := h hz he hfH heinc hfincH henot hfnot
  exact heNew (hef ▸ hf)
theorem edge_mem_of_edgeArc_subset_pointSet
    {β : Type*} {G B : Graph Plane β} {drawing : β → ℝ → Plane}
    (hdraw : G.IsDrawing drawing) (hBG : B ≤ G) {e : β} (he : e ∈ E(G))
    (hsub : edgeArc drawing e ⊆ pointSet B drawing) : e ∈ E(B) := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have harc := hdraw.edge_isArcBetween hxy
  obtain ⟨p, hpArc, hpEnds⟩ := not_subset.1 harc.not_subset_pair
  rcases hsub hpArc with hpV | hpE
  · rcases hdraw.vertex_mem_edgeArc hxy (hBG.vertexSet_mono hpV) hpArc with rfl | rfl
    · exact absurd (Or.inl rfl) hpEnds
    · exact absurd (Or.inr rfl) hpEnds
  · obtain ⟨f, hfB, hpf⟩ := Set.mem_iUnion₂.1 hpE
    by_cases hef : e = f
    · exact hef ▸ hfB
    · obtain ⟨hpV, -, -⟩ :=
        hdraw.edge_inter he (hBG.edgeSet_mono hfB) hef hpArc hpf
      rcases hdraw.vertex_mem_edgeArc hxy hpV hpArc with rfl | rfl
      · exact absurd (Or.inl rfl) hpEnds
      · exact absurd (Or.inr rfl) hpEnds
theorem eq_of_edgeArc_subset
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    (hdraw : G.IsDrawing drawing) {e f : β} (he : e ∈ E(G)) (hf : f ∈ E(G))
    (hsub : edgeArc drawing e ⊆ edgeArc drawing f) : e = f := by
  by_contra hef
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have harc := hdraw.edge_isArcBetween hxy
  obtain ⟨p, hpArc, hpEnds⟩ := not_subset.1 harc.not_subset_pair
  obtain ⟨hpV, -, -⟩ := hdraw.edge_inter he hf hef hpArc (hsub hpArc)
  rcases hdraw.vertex_mem_edgeArc hxy hpV hpArc with rfl | rfl
  · exact hpEnds (Or.inl rfl)
  · exact hpEnds (Or.inr rfl)
theorem TargetBoundaryAnchored.relabelEdges {β δ : Type*} [Nonempty β]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane β} {Hdraw : β → ℝ → Plane} {f : β → δ}
    (h : TargetBoundaryAnchored P H Hdraw) (hf : InjOn f E(H)) :
    TargetBoundaryAnchored P (H.relabelEdges f hf) (H.relabelDrawing f Hdraw) := by
  intro d y hd hinc hy hnot
  obtain ⟨e, he, rfl⟩ := hd
  obtain ⟨g, hg, hge, hginc⟩ :=
    (Graph.relabelEdges_inc H f hf (f e) y).1 hinc
  have hgeq : g = e := hf hg he hge
  subst g
  apply h he hginc hy
  intro hsub
  apply hnot
  rwa [Graph.edgeArc_relabelDrawing hf he]
theorem NonouterIncidenceUniqueAtBoundary.relabelEdges {β δ : Type*} [Nonempty β]
    {H : Graph Plane β} {Hdraw : β → ℝ → Plane} {outer : Set Plane}
    {f : β → δ} (h : NonouterIncidenceUniqueAtBoundary H Hdraw outer)
    (hf : InjOn f E(H)) :
    NonouterIncidenceUniqueAtBoundary
      (H.relabelEdges f hf) (H.relabelDrawing f Hdraw) outer := by
  intro z d k hz hd hk hdinc hkinc hdnot hknot
  obtain ⟨e, he, rfl⟩ := hd
  obtain ⟨g, hg, rfl⟩ := hk
  obtain ⟨e', he', he'f, he'inc⟩ :=
    (Graph.relabelEdges_inc H f hf (f e) z).1 hdinc
  obtain ⟨g', hg', hg'f, hg'inc⟩ :=
    (Graph.relabelEdges_inc H f hf (f g) z).1 hkinc
  have he'e : e' = e := hf he' he he'f
  have hg'g : g' = g := hf hg' hg hg'f
  subst e'
  subst g'
  apply congrArg f
  apply h hz he hg he'inc hg'inc
  · intro hsub
    apply hdnot
    rwa [Graph.edgeArc_relabelDrawing hf he]
  · intro hsub
    apply hknot
    rwa [Graph.edgeArc_relabelDrawing hf hg]
public structure TargetSideEarStepData (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (B H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) (a b : Plane) (D : List γ) where
  splitData : T.str.SplitData
  tgtPos : γ → Plane
  tgtDraw : γ → ℝ → Plane
  tgtCrosscut : splitData.EarCrosscut T.tgt tgtPos tgtDraw
  tgtEdgePolygonal : ∀ ⦃e⦄, e ∈ E(splitData.ear) →
    IsPolygonal (Graph.edgeArc tgtDraw e)
  target_pos_source : T.tgt.pos splitData.source = a
  target_pos_target : T.tgt.pos splitData.target = b
  tgtEarSet_eq : splitData.earSet tgtPos tgtDraw = Graph.edgesCover Hdraw D
  vertexSet_subset :
    V(B.union (H.pathGraphOf a D)) ⊆
      V((splitData.realize T.tgt tgtPos tgtDraw tgtCrosscut).graph)
theorem exists_targetSideEarStepData [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) :
    ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
      H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      (∀ g ∈ D, g ∉ E(B)) →
      ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
        IsTargetPartialTransferOf T P B Hdraw par →
        Nonempty (TargetSideEarStepData T B H Hdraw a b D) := by
  classical
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨u, v, F, hu, hv, huv, hua, hvb, hF, hinside, huF, hvF⟩ :=
    exists_target_face_of_ear hH hBH hpath hab haB hbB hint hnew hT
  let paths := T.str_boundaryCycles.boundaryPaths F hF u v hu hv huF hvF huv
  let Q : Graph Plane γ := H.pathGraphOf a D
  have hQle : Q ≤ H := Graph.pathGraphOf_le hpath.isWalk
  have hQpath : Q.IsPathGraph a D b := hpath.isPathGraph_pathGraphOf
  have haQ : a ∈ V(Q) := Graph.mem_vertexSet_pathGraphOf_self
  have hbQ : b ∈ V(Q) := by
    rw [Graph.pathGraphOf_vertexSet]
    exact hpath.target_mem_walkVertices
  have hQfinV : V(Q).Finite := hpath.isWalk.finite_vertexSet_pathGraphOf
  have hQfinE : E(Q).Finite := hpath.isWalk.finite_edgeSet_pathGraphOf
  have huCell : u ∈ T.str.cells := T.str.mem_cells_of_mem_vertexSet hu
  have hvCell : v ∈ T.str.cells := T.str.mem_cells_of_mem_vertexSet hv
  obtain ⟨vname, vname_a, vname_b, vname_inj, vname_fresh⟩ :=
    exists_injective_pinned_avoiding T.str.finite_cells huCell hvCell huv hQfinV hab
  let newVertices : Set γ := vname '' (V(Q) \ {a, b})
  have hnewVertices_fin : newVertices.Finite := hQfinV.sdiff.image vname
  have hnewVertices_avoid : Disjoint newVertices T.str.cells := by
    rw [Set.disjoint_left]
    rintro z ⟨x, ⟨hxQ, hxab⟩, rfl⟩ hzCell
    exact vname_fresh x hxQ (fun h => hxab (Or.inl h)) (fun h => hxab (Or.inr h)) hzCell
  let edgeUsed : Set γ := T.str.cells ∪ newVertices
  have hedgeUsed_fin : edgeUsed.Finite := T.str.finite_cells.union hnewVertices_fin
  letI : Finite E(Q) := Set.finite_coe_iff.mpr hQfinE
  obtain ⟨freshEdge, freshEdge_inj, freshEdge_avoid⟩ :=
    exists_injective_avoiding edgeUsed hedgeUsed_fin E(Q)
  let ename : γ → γ := fun e => if he : e ∈ E(Q) then freshEdge ⟨e, he⟩ else u
  have ename_apply {e : γ} (he : e ∈ E(Q)) : ename e = freshEdge ⟨e, he⟩ := by
    simp [ename, he]
  have ename_inj : InjOn ename E(Q) := by
    intro e he f hf hef
    have hsub : (⟨e, he⟩ : E(Q)) = ⟨f, hf⟩ := by
      apply freshEdge_inj
      calc
        freshEdge ⟨e, he⟩ = ename e := (ename_apply he).symm
        _ = ename f := hef
        _ = freshEdge ⟨f, hf⟩ := ename_apply hf
    exact congrArg (fun z : E(Q) => z.1) hsub
  have ename_avoid {e : γ} (he : e ∈ E(Q)) : ename e ∉ edgeUsed := by
    rw [ename_apply he]
    exact freshEdge_avoid ⟨e, he⟩
  let newEdges : Set γ := ename '' E(Q)
  have hnewEdges_fin : newEdges.Finite := hQfinE.image ename
  have hnewEdges_avoid : Disjoint newEdges edgeUsed := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he, rfl⟩
    exact ename_avoid he
  let faceUsed : Set γ := edgeUsed ∪ newEdges
  have hfaceUsed_fin : faceUsed.Finite := hedgeUsed_fin.union hnewEdges_fin
  obtain ⟨freshFace, freshFace_inj, freshFace_avoid⟩ :=
    exists_injective_avoiding faceUsed hfaceUsed_fin (Fin 2)
  let face₁ : γ := freshFace 0
  let face₂ : γ := freshFace 1
  let relabelled : Graph Plane γ := Q.relabelEdges ename ename_inj
  let ear : Graph γ γ := relabelled.map vname
  have hVear : V(ear) = vname '' V(Q) := by simp [ear, relabelled]
  have hEear : E(ear) = ename '' E(Q) := by simp [ear, relabelled]
  have hearPath : ear.IsPathGraph u (D.map ename) v := by
    have hrel := hQpath.relabelEdges ename_inj
    have hmap := hrel.map (by simpa [relabelled] using vname_inj)
    simpa [ear, relabelled, vname_a, vname_b] using hmap
  have hear_disjoint : Disjoint V(ear) E(ear) := by
    rw [Set.disjoint_left]
    rintro z hzV hzE
    rw [hVear] at hzV
    rw [hEear] at hzE
    obtain ⟨x, hxQ, rfl⟩ := hzV
    obtain ⟨e, heQ, heq⟩ := hzE
    have hedgeAvoid := ename_avoid heQ
    apply hedgeAvoid
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl (by rw [heq, vname_a]; exact huCell)
    rcases eq_or_ne x b with rfl | hxb
    · exact Or.inl (by rw [heq, vname_b]; exact hvCell)
    · exact Or.inr ⟨x, ⟨hxQ, by simp [hxa, hxb]⟩, heq.symm⟩
  have hvertex_inter : V(ear) ∩ V(T.str.skel) = {u, v} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hzEar, hzOld⟩
      rw [hVear] at hzEar
      obtain ⟨x, hxQ, rfl⟩ := hzEar
      rcases eq_or_ne x a with rfl | hxa
      · simp [vname_a]
      rcases eq_or_ne x b with rfl | hxb
      · simp [vname_b]
      exfalso
      exact vname_fresh x hxQ hxa hxb (T.str.mem_cells_of_mem_vertexSet hzOld)
    · rintro z (rfl | rfl)
      · exact ⟨hVear ▸ ⟨a, haQ, vname_a⟩, hu⟩
      · exact ⟨hVear ▸ ⟨b, hbQ, vname_b⟩, hv⟩
  have hface₁Avoid : face₁ ∉ faceUsed := freshFace_avoid 0
  have hface₂Avoid : face₂ ∉ faceUsed := freshFace_avoid 1
  let d : T.str.SplitData := {
    face := F
    face₁ := face₁
    face₂ := face₂
    ear := ear
    source := u
    target := v
    earWalk := D.map ename
    path₁ := paths.path₁
    path₂ := paths.path₂
    isPathGraph := hearPath
    isPath₁ := paths.isPath₁
    isPath₂ := paths.isPath₂
    ear_disjoint := hear_disjoint
    source_ne_target := huv
    face_mem := hF
    vertexSet_inter := hvertex_inter
    edge_fresh := by
      intro e he
      rw [hEear] at he
      obtain ⟨f, hf, rfl⟩ := he
      exact fun hmem => ename_avoid hf (Or.inl hmem)
    vertex_fresh := by
      intro z hz hzu hzv
      rw [hVear] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxa : x ≠ a := fun h => hzu (h ▸ vname_a)
      have hxb : x ≠ b := fun h => hzv (h ▸ vname_b)
      exact vname_fresh x hx hxa hxb
    face₁_notMem := fun h => hface₁Avoid (Or.inl (Or.inl h))
    face₂_notMem := fun h => hface₂Avoid (Or.inl (Or.inl h))
    face₁_notMem_ear := by
      rintro (hz | hz)
      · rw [hVear] at hz
        obtain ⟨x, hx, heq⟩ := hz
        rcases eq_or_ne x a with rfl | hxa
        · apply hface₁Avoid (Or.inl (Or.inl (show face₁ ∈ T.str.cells by
            rw [← heq, vname_a]; exact huCell)))
        rcases eq_or_ne x b with rfl | hxb
        · apply hface₁Avoid (Or.inl (Or.inl (show face₁ ∈ T.str.cells by
            rw [← heq, vname_b]; exact hvCell)))
        · exact hface₁Avoid (Or.inl (Or.inr ⟨x, ⟨hx, by simp [hxa, hxb]⟩, heq⟩))
      · rw [hEear] at hz
        exact hface₁Avoid (Or.inr hz)
    face₂_notMem_ear := by
      rintro (hz | hz)
      · rw [hVear] at hz
        obtain ⟨x, hx, heq⟩ := hz
        rcases eq_or_ne x a with rfl | hxa
        · apply hface₂Avoid (Or.inl (Or.inl (show face₂ ∈ T.str.cells by
            rw [← heq, vname_a]; exact huCell)))
        rcases eq_or_ne x b with rfl | hxb
        · apply hface₂Avoid (Or.inl (Or.inl (show face₂ ∈ T.str.cells by
            rw [← heq, vname_b]; exact hvCell)))
        · exact hface₂Avoid (Or.inl (Or.inr ⟨x, ⟨hx, by simp [hxa, hxb]⟩, heq⟩))
      · rw [hEear] at hz
        exact hface₂Avoid (Or.inr hz)
    face_ne := fun h => Fin.zero_ne_one (freshFace_inj h)
    sub_face := paths.sub_face
    paths_meet := paths.paths_meet
  }
  let tgtPos : γ → Plane := Function.invFunOn vname V(Q)
  let tgtDraw : γ → ℝ → Plane := Graph.relabelDrawing Q ename Hdraw
  have hQdraw : Graph.IsDrawing Q Hdraw := hH.isDrawing.mono hQle
  have hrelDraw : Graph.IsDrawing relabelled tgtDraw := hQdraw.relabelEdges ename_inj
  have hearGraph : d.earGraph tgtPos = relabelled := by
    change (relabelled.map vname).map tgtPos = relabelled
    simpa [tgtPos, relabelled] using
      (Graph.map_map_invFunOn (G := relabelled) (f := vname)
        (by simpa [relabelled] using vname_inj))
  have htgtSet : d.earSet tgtPos tgtDraw = Graph.edgesCover Hdraw D := by
    rw [CellStructure.SplitData.earSet, hearGraph, Graph.pointSet_relabelEdges ename_inj]
    simpa [Q] using hH.isDrawing.pointSet_pathGraphOf hpath.isWalk (hpath.ne_nil hab)
  have htgtEdgeOrig := target_ear_edge_polygonal hH hpath hF hinside
  have htgtEdgePoly : ∀ ⦃e⦄, e ∈ E(d.ear) →
      IsPolygonal (Graph.edgeArc tgtDraw e) := by
    intro e he
    change e ∈ E(ear) at he
    rw [hEear] at he
    obtain ⟨f, hfQ, rfl⟩ := he
    rw [Graph.edgeArc_relabelDrawing ename_inj hfQ]
    apply htgtEdgeOrig f
    rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ
  have htgtPoly : IsPolygonal (d.earSet tgtPos tgtDraw) := by
    rw [htgtSet]
    exact hQdraw.isPolygonal_edgesCover
      (fun f hfQ => htgtEdgeOrig f (by
        rwa [Graph.pathGraphOf_edgeSet hpath.isWalk] at hfQ))
      hpath.pathGraphOf.isWalk (hpath.ne_nil hab)
  have htgt : d.EarCrosscut T.tgt tgtPos tgtDraw := {
    pos_source := by
      change tgtPos u = T.tgt.pos u
      rw [hua]
      change Function.invFunOn vname V(Q) u = a
      rw [← vname_a, vname_inj.leftInvOn_invFunOn haQ]
    pos_target := by
      change tgtPos v = T.tgt.pos v
      rw [hvb]
      change Function.invFunOn vname V(Q) v = b
      rw [← vname_b, vname_inj.leftInvOn_invFunOn hbQ]
    injOn := by
      change InjOn (Function.invFunOn vname V(Q)) V(ear)
      rw [hVear]
      exact Function.invFunOn_injOn_image vname V(Q)
    isDrawing := by rw [hearGraph]; exact hrelDraw
    subset_face := by
      rw [htgtSet]
      simpa [d, hua, hvb] using hinside
    disjoint_skeleton := T.tgt.disjoint_cell_skeletonSet T.tgt_isCellDecomposition hF
    polygonal := htgtPoly
  }
  refine ⟨{
    splitData := d
    tgtPos := tgtPos
    tgtDraw := tgtDraw
    tgtCrosscut := htgt
    tgtEdgePolygonal := htgtEdgePoly
    target_pos_source := hua
    target_pos_target := hvb
    tgtEarSet_eq := htgtSet
    vertexSet_subset := ?_
  }⟩
  change V(B.union (H.pathGraphOf a D)) ⊆
    V((T.str.splitFace d).skel.map (d.splitPos T.tgt tgtPos))
  rw [htgt.splitGraph_eq]
  intro x hx
  rcases hx with hxB | hxQ
  · exact Or.inl (hT.vertexSet_subset hxB)
  · apply Or.inr
    rw [hearGraph, Graph.vertexSet_relabelEdges]
    exact hxQ
theorem GeneratedPair.target_pos_mem_outer_of_source_pos_mem_outer
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {v : γ}
    (hv : v ∈ V(T.str.skel)) (hx : T.src.pos v ∈ srcOuter) :
    T.tgt.pos v ∈ tgtOuter := by
  have hxOuter : T.src.pos v ∈ T.src.outerSet :=
    T.src_isWeaklyAdmissible.outerSet_eq.symm ▸ hx
  have himage : T.homeo.toFun (T.src.pos v) ∈ T.tgt.outerSet := by
    rw [← T.homeo.image_outerSet]
    exact Set.mem_image_of_mem T.homeo.toFun hxOuter
  rw [T.homeo.pos_apply hv] at himage
  rwa [T.tgt_isWeaklyAdmissible.outerSet_eq] at himage
theorem targetEarEndpointStronglyAccessible_of_newBoundaryAnchored
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    {a b : Plane} {D : List γ} {par : γ → γ}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hBH : B ≤ H) (hnew : ∀ g ∈ D, g ∉ E(B))
    (hpath : H.IsPath a D b) (hab : a ≠ b)
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (w : TargetSideEarStepData T B H Hdraw a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      StronglyAccessible (srcDom \ srcOuter) (T.src.pos w.splitData.source)) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      StronglyAccessible (srcDom \ srcOuter) (T.src.pos w.splitData.target)) := by
  let d := w.splitData
  have hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆ T.tgt.cell d.face := by
    intro x hx
    apply w.tgtCrosscut.subset_face
    refine ⟨?_, ?_⟩
    · rw [w.tgtEarSet_eq]
      exact hx.1
    · simpa only [w.target_pos_source, w.target_pos_target] using hx.2
  have hnotOuter := target_ear_edge_not_outer hH hpath d.face_mem hinside
  obtain ⟨eₛ, heₛ, hincₛ⟩ :=
    hpath.isWalk.exists_inc_source (hpath.ne_nil hab)
  obtain ⟨eₜ, heₜ, hincₜ⟩ :=
    hpath.reverse.isWalk.exists_inc_source (hpath.reverse.ne_nil (Ne.symm hab))
  have heₜD : eₜ ∈ D := by simpa using heₜ
  have target_mem_original : ∀ {v : γ}, T.tgt.pos v ∈ tgtOuter →
      T.tgt.pos v ∈ P.tgt.skeletonSet := by
    intro v hv
    apply P.tgt.outerSet_subset_skeletonSet
    exact (Set.ext_iff.mp P.tgt_isWeaklyAdmissible.outerSet_eq (T.tgt.pos v)).mpr hv
  constructor
  · intro hx
    have hy := T.target_pos_mem_outer_of_source_pos_mem_outer d.source_mem_skel hx
    have haOuter : a ∈ tgtOuter := by rwa [← w.target_pos_source]
    rw [hT.source_pos_eq_invFun_target_pos d.source_mem_skel
      (target_mem_original hy), w.target_pos_source]
    exact hanchor hBH (by rw [← hT.skeletonSet_eq]; exact hT.targetSkeletonSet_subset)
      (hpath.edge_mem heₛ) (hnew eₛ heₛ) hincₛ haOuter (hnotOuter eₛ heₛ)
  · intro hx
    have hy := T.target_pos_mem_outer_of_source_pos_mem_outer d.target_mem_skel hx
    have hbOuter : b ∈ tgtOuter := by rwa [← w.target_pos_target]
    rw [hT.source_pos_eq_invFun_target_pos d.target_mem_skel
      (target_mem_original hy), w.target_pos_target]
    exact hanchor hBH (by rw [← hT.skeletonSet_eq]; exact hT.targetSkeletonSet_subset)
      (hpath.edge_mem heₜD) (hnew eₜ heₜD) hincₜ hbOuter (hnotOuter eₜ heₜD)
public def CellStructure.OuterOnlyAt (S : CellStructure γ) (v : γ) : Prop :=
  ∀ {e : γ}, S.skel.Inc e v → e ∈ E(S.outerGraph)
public def CellStructure.OuterIncidenceAtMostTwo (S : CellStructure γ) (v : γ) : Prop :=
  ∀ ⦃e f g : γ⦄, S.outerGraph.Inc e v → S.outerGraph.Inc f v →
    S.outerGraph.Inc g v → e = f ∨ e = g ∨ f = g
public def CellStructure.OuterIncidenceAtMostTwoEverywhere (S : CellStructure γ) : Prop :=
  ∀ v, S.OuterIncidenceAtMostTwo v
public def CellStructure.OuterEdgesFormCycle (S : CellStructure γ) : Prop :=
  ∃ e u v D, S.outerGraph.IsCycleThrough e u v D ∧
    E(S.outerGraph) = {f | f ∈ e :: D}
theorem CellStructure.OuterEdgesFormCycle.outerIncidenceAtMostTwoEverywhere
    {S : CellStructure γ} (h : S.OuterEdgesFormCycle) :
    S.OuterIncidenceAtMostTwoEverywhere := by
  obtain ⟨e, u, v, D, hc, hE⟩ := h
  intro z f g k hf hg hk
  have hfC : f ∈ e :: D := by
    change f ∈ ({f | f ∈ e :: D} : Set γ)
    rw [← hE]
    exact hf.edge_mem
  have hgC : g ∈ e :: D := by
    change g ∈ ({f | f ∈ e :: D} : Set γ)
    rw [← hE]
    exact hg.edge_mem
  have hkC : k ∈ e :: D := by
    change k ∈ ({f | f ∈ e :: D} : Set γ)
    rw [← hE]
    exact hk.edge_mem
  obtain ⟨a, b, W, hrot, hperm⟩ := hc.rotate hfC
  have hg' : g = f ∨ g ∈ W := List.mem_cons.1 (hperm.mem_iff.2 hgC)
  have hk' : k = f ∨ k ∈ W := List.mem_cons.1 (hperm.mem_iff.2 hkC)
  rcases hf.eq_or_eq_of_isLink hrot.isLink with rfl | rfl
  · rcases hg' with rfl | hgW
    · exact Or.inl rfl
    rcases hk' with rfl | hkW
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr
        (hrot.isPath.inc_source_unique hgW hkW hg hk))
  · rcases hg' with rfl | hgW
    · exact Or.inl rfl
    rcases hk' with rfl | hkW
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (hrot.isPath.reverse.inc_source_unique
        (by simpa using hgW) (by simpa using hkW) hg hk))
namespace CellStructure.SubdivData
theorem exists_substWalk_of_isWalk {S : CellStructure γ} (d : S.SubdivData)
    {u v : γ} {W : List γ} (hW : S.skel.IsWalk u W v) :
  ∃ W', d.SubstWalk u W W' := by
  induction hW with
  | nil _ =>
      refine ⟨[], ?_⟩
      exact CellStructure.SubstWalk.nil (S := S) (edge := d.edge)
        (left := d.left) (right := d.right) (newEdge₁ := d.newEdge₁)
        (newEdge₂ := d.newEdge₂) _
  | @cons u w v f W hl hW ih =>
      obtain ⟨W', hsub⟩ := ih
      by_cases hfe : f = d.edge
      · subst f
        rcases hl.eq_and_eq_or_eq_and_eq d.isLink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨d.newEdge₁ :: d.newEdge₂ :: W', .forward hsub⟩
        · exact ⟨d.newEdge₂ :: d.newEdge₁ :: W', .backward hsub⟩
      · exact ⟨f :: W', .other hl hfe hsub⟩
theorem SubstWalk.newEdges_mem_output_of_mem_input {S : CellStructure γ}
    {d : S.SubdivData} {u : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (he : d.edge ∈ W) :
    d.newEdge₁ ∈ W' ∧ d.newEdge₂ ∈ W' := by
  induction hsub with
  | nil => simp at he
  | forward => simp
  | backward => simp
  | @other u w f W W' hl hne hs ih =>
      have heW : d.edge ∈ W := by
        rcases List.mem_cons.1 he with h | h
        · exact absurd h.symm hne
        · exact h
      exact ⟨List.mem_cons_of_mem _ (ih heW).1, List.mem_cons_of_mem _ (ih heW).2⟩
theorem SubstWalk.mem_output_iff_of_mem_input {S : CellStructure γ}
    {d : S.SubdivData} {u x : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (he : d.edge ∈ W) :
    x ∈ W' ↔ x = d.newEdge₁ ∨ x = d.newEdge₂ ∨ (x ∈ W ∧ x ≠ d.edge) := by
  constructor
  · intro hx
    rcases hsub.mem_input_of_mem_output hx with rfl | rfl | hxW
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hxW, fun h => hsub.edge_notMem_output (h ▸ hx)⟩)
  · rintro (rfl | rfl | ⟨hxW, hne⟩)
    · exact (hsub.newEdges_mem_output_of_mem_input he).1
    · exact (hsub.newEdges_mem_output_of_mem_input he).2
    · exact hsub.mem_output_of_mem_input_of_ne hxW hne
theorem outerEdgesFormCycle {S : CellStructure γ} (d : S.SubdivData)
    (hcycle : S.OuterEdgesFormCycle) :
    (S.subdivideEdge d).OuterEdgesFormCycle := by
  by_cases heOuter : d.edge ∈ E(S.outerGraph)
  · obtain ⟨e, u, v, D, hc, hE⟩ := hcycle
    have heList : d.edge ∈ e :: D := by
      change d.edge ∈ ({f | f ∈ e :: D} : Set γ)
      rw [← hE]
      exact heOuter
    have hclosedOuter : S.outerGraph.IsWalk v (e :: D) v :=
      .cons hc.isLink.symm hc.isPath.isWalk
    have hclosed : S.skel.IsWalk v (e :: D) v := hclosedOuter.mono S.outerGraph_le
    obtain ⟨W', hsub⟩ := d.exists_substWalk_of_isWalk hclosed
    obtain ⟨e', u', D', hW', hc'⟩ :=
      SubstWalk.exists_isCycleThrough hsub hclosed (hc.mono S.outerGraph_le)
    have houtput : ∀ f ∈ W', f ∈ E(d.outer) := by
      intro f hf
      rw [d.outer_edgeSet_of_mem heOuter]
      rcases (hsub.mem_output_iff_of_mem_input heList).1 hf with rfl | rfl | ⟨hfC, hfe⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have hfOld : f ∈ E(S.outerGraph) := by
          rw [hE]
          exact hfC
        have hfDiff : f ∈ E(S.outerGraph) \ {d.edge} := ⟨hfOld, by simpa using hfe⟩
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hfDiff)
    have hcOuter : d.outer.IsCycleThrough e' u' v D' := by
      apply hc'.anti d.outer_le_skeleton
      intro f hf
      exact houtput f (hW' ▸ hf)
    refine ⟨e', u', v, D', hcOuter, ?_⟩
    have hEdges : E(d.outer) = {f | f ∈ W'} := by
      ext f
      rw [d.outer_edgeSet_of_mem heOuter]
      change (f = d.newEdge₁ ∨ f = d.newEdge₂ ∨
          (f ∈ E(S.outerGraph) ∧ f ≠ d.edge)) ↔ f ∈ W'
      rw [hsub.mem_output_iff_of_mem_input heList]
      constructor
      · rintro (h | h | ⟨hf, hne⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by
            change f ∈ ({f | f ∈ e :: D} : Set γ)
            rwa [← hE], hne⟩)
      · rintro (h | h | ⟨hf, hne⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by
            rw [hE]
            exact hf, hne⟩)
    simpa only [CellStructure.subdivideEdge_outerGraph, hW'] using hEdges
  · unfold CellStructure.OuterEdgesFormCycle
    rw [CellStructure.subdivideEdge_outerGraph, d.outer_eq heOuter]
    exact hcycle
end CellStructure.SubdivData
theorem CellStructure.SplitData.outerEdgesFormCycle {S : CellStructure γ}
    (d : S.SplitData) (hcycle : S.OuterEdgesFormCycle) :
    (S.splitFace d).OuterEdgesFormCycle := by
  unfold CellStructure.OuterEdgesFormCycle
  rw [CellStructure.splitFace_outerGraph]
  exact hcycle
theorem GeneratedStructure.outerEdgesFormCycle {S₀ S : CellStructure γ}
    (h : GeneratedStructure S₀ S) (h₀ : S₀.OuterEdgesFormCycle) :
    S.OuterEdgesFormCycle := by
  induction h with
  | base => exact h₀
  | subdivideEdge _ d ih => exact d.outerEdgesFormCycle ih
  | splitFace _ d ih => exact d.outerEdgesFormCycle ih
theorem GeneratedStructure.outerIncidenceAtMostTwoEverywhere
    {S₀ S : CellStructure γ} (h : GeneratedStructure S₀ S)
    (h₀ : S₀.OuterEdgesFormCycle) : S.OuterIncidenceAtMostTwoEverywhere :=
  (h.outerEdgesFormCycle h₀).outerIncidenceAtMostTwoEverywhere
theorem CellStructure.FaceCycle.exists_distinct_incident_edges
    {S : CellStructure γ} {F v : γ} (c : S.FaceCycle F)
    (hloopless : ∀ ⦃e x y : γ⦄, S.skel.IsLink e x y → x ≠ y)
    (hv : v ∈ V(S.skel)) (hvF : S.sub v F) :
    ∃ e f, e ≠ f ∧ e ∈ c.edge :: c.walk ∧ f ∈ c.edge :: c.walk ∧
      S.skel.Inc e v ∧ S.skel.Inc f v := by
  have hvW := c.mem_walk_of_vertex_sub hv hvF
  have huv : c.source ≠ c.target := hloopless c.isCycle.isLink
  by_cases hvu : v = c.source
  · subst hvu
    obtain ⟨f, hf, hfinc⟩ :=
      c.isCycle.isPath.isWalk.exists_inc_source (c.isCycle.isPath.ne_nil huv)
    exact ⟨c.edge, f, fun hef => c.isCycle.notMem (hef ▸ hf),
      List.mem_cons_self, List.mem_cons_of_mem _ hf, c.isCycle.isLink.inc_left, hfinc⟩
  by_cases hvq : v = c.target
  · subst hvq
    obtain ⟨f, hf, hfinc⟩ := c.isCycle.isPath.reverse.isWalk.exists_inc_source
      (c.isCycle.isPath.reverse.ne_nil (Ne.symm huv))
    have hfD : f ∈ c.walk := by simpa using hf
    exact ⟨c.edge, f, fun hef => c.isCycle.notMem (hef ▸ hfD),
      List.mem_cons_self, List.mem_cons_of_mem _ hfD, c.isCycle.isLink.inc_right, hfinc⟩
  obtain ⟨W₁, W₂, hwalk, h₁, h₂, -⟩ := c.isCycle.isPath.split hvW
  obtain ⟨e, he, heinc⟩ :=
    h₁.reverse.isWalk.exists_inc_source (h₁.reverse.ne_nil hvu)
  obtain ⟨f, hf, hfinc⟩ := h₂.isWalk.exists_inc_source (h₂.ne_nil hvq)
  have heW₁ : e ∈ W₁ := by simpa using he
  have hef : e ≠ f := by
    intro heq
    have hnodup : (W₁ ++ W₂).Nodup := hwalk ▸ c.isCycle.isPath.nodup
    apply List.disjoint_of_nodup_append hnodup heW₁
    rwa [heq]
  have heD : e ∈ c.walk := hwalk ▸ List.mem_append_left W₂ heW₁
  have hfD : f ∈ c.walk := hwalk ▸ List.mem_append_right W₁ hf
  exact ⟨e, f, hef, List.mem_cons_of_mem _ heD, List.mem_cons_of_mem _ hfD, heinc, hfinc⟩
theorem IsTargetPartialTransferOf.exists_ambient_nonouter_incident
    {P T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    [B.Finite]
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (hBdraw : B.IsDrawing Hdraw) {v e : γ}
    (hvB : T.tgt.pos v ∈ V(B)) (hvOuter : T.tgt.pos v ∈ tgtOuter)
    (hinc : T.str.skel.Inc e v) (heOuter : e ∉ E(T.str.outerGraph)) :
    ∃ f ∈ E(B), B.Inc f (T.tgt.pos v) ∧
      ¬ edgeArc Hdraw f ⊆ tgtOuter := by
  obtain ⟨w, hl⟩ := hinc
  have harc := T.tgt.isDrawing.edge_isArcBetween (hl.map T.tgt.pos)
  have hclosure : T.tgt.pos v ∈ closure (T.tgt.cell e) := by
    rw [T.tgt.cell_edge hl]
    exact harc.left_mem_closure_diff
  obtain ⟨r, hr, hvert, hedge⟩ := hBdraw.exists_square_at hvB
  obtain ⟨z, hzNear, hzCell⟩ := mem_closure_iff.1 hclosure
    (Plane.openSquare (T.tgt.pos v) r) (Plane.isOpen_openSquare _ _)
    (Plane.mem_openSquare_self hr)
  have hzClosed : z ∈ Plane.closedSquare (T.tgt.pos v) r :=
    Plane.openSquare_subset_closedSquare _ _ hzNear
  have hzOuter : z ∉ tgtOuter :=
    (T.tgt_isWeaklyAdmissible.cell_subset hl.edge_mem heOuter hzCell).2
  have hzSkel : z ∈ T.tgt.skeletonSet :=
    T.tgt.cell_subset_skeletonSet (Or.inr hl.edge_mem) hzCell
  have hzB : z ∈ pointSet B Hdraw := by
    rw [← hT.skeletonSet_eq]
    exact hzSkel
  rcases hzB with hzV | hzE
  · have hzv : z = T.tgt.pos v := by
      by_contra hne
      exact hvert z hzV hne hzClosed
    exact absurd (hzv ▸ hvOuter) hzOuter
  · obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.1 hzE
    have hfinc : B.Inc f (T.tgt.pos v) := by
      by_contra hninc
      exact Set.disjoint_left.1 (hedge f hf hninc) hzClosed hzf
    exact ⟨f, hf, hfinc, fun hsub => hzOuter (hsub hzf)⟩
theorem targetEarEndpointsOuterOnly_of_noNewNonouterIncidence
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    {B : Graph Plane γ} {a b : Plane} {D : List γ} {par : γ → γ}
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (w : TargetSideEarStepData T B H Hdraw a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.source) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.target) := by
  letI : H.Finite := hH.finite
  letI : B.Finite := Graph.Finite.of_le hBH
  have hBdraw := hH.isDrawing.mono hBH
  have hinside : Graph.edgesCover Hdraw D \ {a, b} ⊆
      T.tgt.cell w.splitData.face := by
    intro x hx
    apply w.tgtCrosscut.subset_face
    refine ⟨?_, ?_⟩
    · rw [w.tgtEarSet_eq]
      exact hx.1
    · simpa only [w.target_pos_source, w.target_pos_target] using hx.2
  have hnotOuter := target_ear_edge_not_outer hH hpath w.splitData.face_mem hinside
  obtain ⟨eₛ, heₛ, hincₛ⟩ :=
    hpath.isWalk.exists_inc_source (hpath.ne_nil hab)
  obtain ⟨eₜ, heₜ, hincₜ⟩ :=
    hpath.reverse.isWalk.exists_inc_source (hpath.reverse.ne_nil (Ne.symm hab))
  have heₜD : eₜ ∈ D := by simpa using heₜ
  have endpoint_outerOnly : ∀ {v : γ} {y : Plane} {e : γ},
      v ∈ V(T.str.skel) → T.tgt.pos v = y → y ∈ V(B) →
      e ∈ D → H.Inc e y → ¬ edgeArc Hdraw e ⊆ tgtOuter →
      T.src.pos v ∈ srcOuter → T.str.OuterOnlyAt v := by
    intro v y e hv hpos hyB heD heinc henot hx
    have hyOuter : y ∈ tgtOuter := by
      rw [← hpos]
      exact T.target_pos_mem_outer_of_source_pos_mem_outer hv hx
    intro g hg
    by_contra hgOuter
    have hvB : T.tgt.pos v ∈ V(B) := by rwa [hpos]
    have hvOuter : T.tgt.pos v ∈ tgtOuter := by rwa [hpos]
    obtain ⟨f, hfB, hfincB, hfnot⟩ :=
      hT.exists_ambient_nonouter_incident hBdraw hvB hvOuter hg hgOuter
    exact hnoNew hBH (by rw [← hT.skeletonSet_eq]; exact hT.targetSkeletonSet_subset)
      hyOuter (hpath.edge_mem heD) hfB heinc
      (hpos ▸ hfincB) henot hfnot (hnew e heD)
  constructor
  · intro hx
    exact endpoint_outerOnly (v := w.splitData.source) (y := a) (e := eₛ)
      w.splitData.source_mem_skel w.target_pos_source haB
      heₛ hincₛ (hnotOuter eₛ heₛ) hx
  · intro hx
    exact endpoint_outerOnly (v := w.splitData.target) (y := b) (e := eₜ)
      w.splitData.target_mem_skel w.target_pos_target hbB
      heₜD hincₜ (hnotOuter eₜ heₜD) hx
theorem targetEarEndpointsOuterOnly_of_nonouterIncidenceUnique
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    {B : Graph Plane γ} {a b : Plane} {D : List γ} {par : γ → γ}
    (hBH : B ≤ H) (hpath : H.IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    {T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    (hT : IsTargetPartialTransferOf T P B Hdraw par)
    (w : TargetSideEarStepData T B H Hdraw a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.source) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.target) :=
  targetEarEndpointsOuterOnly_of_noNewNonouterIncidence
    P hH (hunique.noNew P.tgt.skeletonSet) hBH hpath hab haB hbB hnew hT w
theorem GeneratedPair.unique_source_face_of_outerOnly
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {v F : γ}
    (hv : v ∈ V(T.str.skel)) (hF : F ∈ T.str.faces) (hvF : T.str.sub v F)
    (houter : T.str.OuterOnlyAt v) (htwo : T.str.OuterIncidenceAtMostTwo v) :
    ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
      T.src.pos v ∈ closure R → R = T.src.cell F := by
  have hloopless : ∀ ⦃e x y : γ⦄, T.str.skel.IsLink e x y → x ≠ y := by
    intro e x y hxy hxyEq
    exact T.tgt.isDrawing.ne_of_isLink (hxy.map T.tgt.pos) (congrArg T.tgt.pos hxyEq)
  have face_edges : ∀ {Z : γ}, Z ∈ T.str.faces → T.str.sub v Z →
      ∃ e f, e ≠ f ∧ T.str.outerGraph.Inc e v ∧ T.str.outerGraph.Inc f v ∧
        T.str.sub e Z ∧ T.str.sub f Z := by
    intro Z hZ hvZ
    let c := T.str_boundaryCycles.faceCycle Z hZ
    obtain ⟨e, f, hef, heC, hfC, heinc, hfinc⟩ :=
      c.exists_distinct_incident_edges hloopless hv hvZ
    have heOuter : e ∈ E(T.str.outerGraph) := houter heinc
    have hfOuter : f ∈ E(T.str.outerGraph) := houter hfinc
    exact ⟨e, f, hef, (T.str.outerGraph_le.inc_congr heOuter).2 heinc,
      (T.str.outerGraph_le.inc_congr hfOuter).2 hfinc,
      c.sub_of_mem_pathCells (Or.inl heC), c.sub_of_mem_pathCells (Or.inl hfC)⟩
  obtain ⟨e₁, e₂, he₁₂, he₁inc, he₂inc, he₁F, -⟩ := face_edges hF hvF
  intro R hR hvR
  obtain ⟨Z, hZ, rfl⟩ := hR
  have hvZ : T.str.sub v Z :=
    T.src_isCellDecomposition.sub_of_pos_mem_closure_cell hv hZ hvR
  obtain ⟨f₁, f₂, hf₁₂, hf₁inc, hf₂inc, hf₁Z, hf₂Z⟩ := face_edges hZ hvZ
  have hcommon : e₁ = f₁ ∨ e₁ = f₂ := by
    rcases htwo he₁inc he₂inc hf₁inc with hbad | h | h
    · exact absurd hbad he₁₂
    · exact Or.inl h
    · rcases htwo he₁inc he₂inc hf₂inc with hbad | h' | hbad'
      · exact absurd hbad he₁₂
      · exact Or.inr h'
      · exact absurd (h.symm.trans hbad') hf₁₂
  have he₁Outer : e₁ ∈ E(T.str.outerGraph) := he₁inc.edge_mem
  obtain ⟨Q, hQ, huniq⟩ := T.str_combInvariants.outerEdge_unique he₁Outer
  have he₁Z : T.str.sub e₁ Z := hcommon.elim
    (fun h => h ▸ hf₁Z) (fun h => h ▸ hf₂Z)
  exact congrArg T.src.cell
    ((huniq Z ⟨hZ, he₁Z⟩).trans (huniq F ⟨hF, he₁F⟩).symm)
public def GeneratedPair.sourceNonboundaryVertices
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) : Set Plane :=
  {x | ∃ e, e ∈ E(T.src.graph) ∧ e ∉ E(T.str.outerGraph) ∧ T.src.graph.Inc e x}
public def GeneratedPair.sourceNonboundaryGraph
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) : Graph Plane γ :=
  (T.src.graph.deleteEdges E(T.str.outerGraph)).induce T.sourceNonboundaryVertices
theorem GeneratedPair.sourceNonboundaryGraph_le
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    T.sourceNonboundaryGraph ≤ T.src.graph := by
  apply (Graph.induce_le ?_).trans Graph.deleteEdges_le
  rintro x ⟨e, -, -, hinc⟩
  exact hinc.vertex_mem
public instance GeneratedPair.sourceNonboundaryGraph_finite
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    T.sourceNonboundaryGraph.Finite :=
  Graph.Finite.of_le T.sourceNonboundaryGraph_le
theorem GeneratedPair.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {v : γ}
    (hv : v ∈ V(T.str.skel)) (houter : T.str.OuterOnlyAt v) :
    T.src.pos v ∉ pointSet T.sourceNonboundaryGraph T.src.drawing := by
  have abstract_incident : ∀ {e : γ}, T.src.graph.Inc e (T.src.pos v) →
      T.str.skel.Inc e v := by
    intro e hinc
    change (T.str.skel.map T.src.pos).Inc e (T.src.pos v) at hinc
    rw [Graph.map_inc] at hinc
    obtain ⟨w, hincw, hvw⟩ := hinc
    have heq : v = w := T.src.injOn_pos hv hincw.vertex_mem hvw
    rwa [heq]
  intro hx
  rcases hx with hxV | hxE
  · change T.src.pos v ∈ T.sourceNonboundaryVertices at hxV
    obtain ⟨e, -, heOuter, hinc⟩ := hxV
    exact heOuter (houter (abstract_incident hinc))
  · obtain ⟨e, heCore, hxe⟩ := Set.mem_iUnion₂.1 hxE
    change e ∈ E((T.src.graph.deleteEdges E(T.str.outerGraph)).induce
      T.sourceNonboundaryVertices) at heCore
    obtain ⟨p, q, hpq⟩ :=
      (T.src.graph.deleteEdges E(T.str.outerGraph)).induce
        T.sourceNonboundaryVertices |>.exists_isLink_of_mem_edgeSet heCore
    have heDeleted : e ∈ E(T.src.graph.deleteEdges E(T.str.outerGraph)) := hpq.1.edge_mem
    obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
    obtain ⟨x, y, hxy⟩ := T.src.graph.exists_isLink_of_mem_edgeSet heSrc
    have hvSrc : T.src.pos v ∈ V(T.src.graph) := by
      rw [CellStructure.Realization.vertexSet_graph]
      exact ⟨v, hv, rfl⟩
    have hinc : T.src.graph.Inc e (T.src.pos v) := by
      rcases T.src.isDrawing.vertex_mem_edgeArc hxy hvSrc hxe with h | h
      · exact h ▸ hxy.inc_left
      · exact h ▸ hxy.inc_right
    exact heOuter (houter (abstract_incident hinc))
theorem GeneratedPair.skeletonSet_eq_sourceNonboundaryGraph_union
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    T.src.skeletonSet = pointSet T.sourceNonboundaryGraph T.src.drawing ∪ srcOuter := by
  have hdecomp : T.src.skeletonSet =
      pointSet T.sourceNonboundaryGraph T.src.drawing ∪ T.src.outerSet := by
    apply Set.Subset.antisymm
    · intro x hx
      change x ∈ pointSet T.src.graph T.src.drawing at hx
      rcases hx with hxV | hxE
      · obtain ⟨e, he, hinc⟩ : ∃ e, e ∈ E(T.src.graph) ∧ T.src.graph.Inc e x := by
          obtain ⟨z, hz, hzx, -⟩ :=
            T.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
          obtain ⟨D, hD⟩ :=
            T.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hxV hz
          obtain ⟨e, heD, hinc⟩ :=
            hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
          exact ⟨e, hD.edge_mem heD, hinc⟩
        by_cases heOuter : e ∈ E(T.str.outerGraph)
        · apply Or.inr
          apply Graph.vertexSet_subset_pointSet
          have hOle : T.str.outerGraph.map T.src.pos ≤ T.src.graph :=
            T.str.outerGraph_le.map T.src.pos
          exact ((hOle.inc_congr (by rwa [Graph.edgeSet_map])).2 hinc).vertex_mem
        · apply Or.inl
          apply Graph.vertexSet_subset_pointSet
          exact ⟨e, he, heOuter, hinc⟩
      · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxE
        by_cases heOuter : e ∈ E(T.str.outerGraph)
        · exact Or.inr (Graph.edgeArc_subset_pointSet (by
            rw [Graph.edgeSet_map]
            exact heOuter) hxe)
        · apply Or.inl
          exact Graph.edgeArc_subset_pointSet (by
            obtain ⟨u, v, huv⟩ := T.src.graph.exists_isLink_of_mem_edgeSet he
            exact ⟨u, v, ⟨⟨huv, heOuter⟩,
              ⟨e, he, heOuter, huv.inc_left⟩, ⟨e, he, heOuter, huv.inc_right⟩⟩⟩) hxe
    · exact Set.union_subset
        (Graph.pointSet_mono T.sourceNonboundaryGraph_le)
        T.src.outerSet_subset_skeletonSet
  exact hdecomp.trans (congrArg (pointSet T.sourceNonboundaryGraph T.src.drawing ∪ ·)
    T.src_isWeaklyAdmissible.outerSet_eq)
theorem GeneratedPair.isCompact_sourceNonboundaryGraph
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    IsCompact (pointSet T.sourceNonboundaryGraph T.src.drawing) :=
  (T.src.isDrawing.mono T.sourceNonboundaryGraph_le).isCompact_pointSet
theorem GeneratedPair.source_cellsAbsorbIn_nonboundary
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    CellsAbsorbIn (srcDom \ srcOuter)
      (pointSet T.sourceNonboundaryGraph T.src.drawing)
      {A | ∃ F ∈ T.str.faces, A = T.src.cell F} := by
  intro N hND hN hNdisj R hR hmeet
  apply (T.src_isCellDecomposition.cellsAbsorb T.src_isFaceJordan)
    N hN ?_ R hR hmeet
  rw [Set.disjoint_left]
  intro x hxN hxSkel
  rw [T.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSkel
  rcases hxSkel with hxCore | hxOuter
  · exact Set.disjoint_left.1 hNdisj hxN hxCore
  · exact (hND hxN).2 hxOuter
theorem GeneratedPair.exists_source_face_of_mem_interior_notMem_nonboundary
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) {x : Plane}
    (hx : x ∈ srcDom \ srcOuter)
    (hxCore : x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing) :
    ∃ R ∈ {A : Set Plane | ∃ F ∈ T.str.faces, A = T.src.cell F}, x ∈ R := by
  have hxSkel : x ∉ T.src.skeletonSet := by
    rw [T.skeletonSet_eq_sourceNonboundaryGraph_union]
    rintro (hcore | houter)
    · exact hxCore hcore
    · exact hx.2 houter
  have hxDom : x ∈ ⋃ σ ∈ T.str.cells, T.src.cell σ := by
    rw [T.src_isCellDecomposition.iUnion_eq]
    exact hx.1
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.1 hxDom
  have hσFace : σ ∈ T.str.faces := by
    rcases hσ with (hv | he) | hface
    · exact absurd (T.src.cell_subset_skeletonSet (Or.inl hv) hxσ) hxSkel
    · exact absurd (T.src.cell_subset_skeletonSet (Or.inr he) hxσ) hxSkel
    · exact hface
  exact ⟨T.src.cell σ, ⟨σ, hσFace, rfl⟩, hxσ⟩
theorem GeneratedPair.source_polyAccessible_of_fresh
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} {x : Plane}
    (hstrong : StronglyAccessible (srcDom \ srcOuter) x)
    (hfresh : x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing)
    (hunique : ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
      x ∈ closure R → R = T.src.cell F) :
    PolyAccessible (T.src.cell F) x := by
  exact polyAccessible_of_stronglyAccessible_in hstrong
    T.isCompact_sourceNonboundaryGraph hfresh T.source_cellsAbsorbIn_nonboundary
    (fun _ hy hycore =>
      T.exists_source_face_of_mem_interior_notMem_nonboundary hy hycore) hunique
theorem GeneratedPair.source_polyAccessible_of_notMem_outer
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {F : γ} {x : Plane} (hF : F ∈ T.str.faces) (hx : x ∈ closure (T.src.cell F))
    (hxOuter : x ∉ srcOuter) : PolyAccessible (T.src.cell F) x := by
  let G := T.src.graph.deleteEdges E(T.str.outerGraph)
  let O := T.str.outerGraph.map T.src.pos
  have hOle : O ≤ T.src.graph := T.str.outerGraph_le.map T.src.pos
  have hGunion : G.union O = T.src.graph := by
    apply Graph.eq_of_le_of_subset_subset (Graph.union_le Graph.deleteEdges_le hOle)
    · intro z hz
      exact Or.inl (by rwa [Graph.vertexSet_deleteEdges])
    · intro e he
      by_cases heOuter : e ∈ E(T.str.outerGraph)
      · exact Or.inr (by rwa [Graph.edgeSet_map])
      · exact Or.inl (Graph.mem_edgeSet_deleteEdges_iff.2 ⟨he, heOuter⟩)
  have hK : T.src.skeletonSet = pointSet G T.src.drawing ∪ srcOuter := by
    change pointSet T.src.graph T.src.drawing = _
    rw [← hGunion, Graph.pointSet_union]
    change pointSet G T.src.drawing ∪ T.src.outerSet = _
    rw [T.src_isWeaklyAdmissible.outerSet_eq]
  letI : G.Finite := Graph.Finite.of_le Graph.deleteEdges_le
  have hGdraw : G.IsDrawing T.src.drawing := T.src.isDrawing.mono Graph.deleteEdges_le
  have hGpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc T.src.drawing e) := by
    intro e he
    rw [Graph.mem_edgeSet_deleteEdges_iff] at he
    exact T.src_isWeaklyAdmissible.isPolygonal he.1 he.2
  let cells : Set (Set Plane) := {A | ∃ Z ∈ T.str.faces, A = T.src.cell Z}
  have hFcells : T.src.cell F ∈ cells := ⟨F, hF, rfl⟩
  have hdisj : Disjoint (T.src.cell F) T.src.skeletonSet :=
    T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition hF
  letI : O.Finite := Graph.Finite.of_le hOle
  have houterCompact : IsCompact srcOuter := by
    rw [← T.src_isWeaklyAdmissible.outerSet_eq]
    exact T.src.isCompact_skeletonSet.of_isClosed_subset
      (T.src.isDrawing.mono hOle).isClosed_pointSet T.src.outerSet_subset_skeletonSet
  exact Graph.polygonal_side_accessibility hGdraw hGpoly
    houterCompact hK (T.src_isCellDecomposition.cellsAbsorb T.src_isFaceJordan)
    hFcells hdisj hx hxOuter
public def GeneratedPair.SourceEndpointReady
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (x : Plane) : Prop :=
  x ∉ srcOuter ∨
    StronglyAccessible (srcDom \ srcOuter) x ∧
      x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing ∧
      ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
        x ∈ closure R → R = T.src.cell F
public def GeneratedPair.SourceEndpointFreshCombinatorics
    (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (x : Plane) : Prop :=
  x ∈ srcOuter →
    x ∉ pointSet T.sourceNonboundaryGraph T.src.drawing ∧
      ∀ R ∈ {A : Set Plane | ∃ Z ∈ T.str.faces, A = T.src.cell Z},
        x ∈ closure R → R = T.src.cell F
public def TargetEarFreshCombinatorics [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∀ w : TargetSideEarStepData T B H Hdraw a b D,
        T.SourceEndpointFreshCombinatorics w.splitData.face
            (T.src.pos w.splitData.source) ∧
        T.SourceEndpointFreshCombinatorics w.splitData.face
            (T.src.pos w.splitData.target)
theorem targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerIncidenceAtMostTwo
    [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    (htwo : ∀ (S : CellStructure γ), GeneratedStructure S₀ S →
      S.OuterIncidenceAtMostTwoEverywhere) :
    TargetEarFreshCombinatorics P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hsourceOuterOnly, htargetOuterOnly⟩ :=
    targetEarEndpointsOuterOnly_of_noNewNonouterIncidence P hH hnoNew hBH hpath hab
      haB hbB hnew hT w
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  have htwoT := htwo T.str T.generated
  constructor
  · intro hx
    have houter : T.str.OuterOnlyAt d.source := hsourceOuterOnly hx
    exact ⟨T.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt d.source_mem_skel houter,
      T.unique_source_face_of_outerOnly d.source_mem_skel d.face_mem hsourceSub
        houter (htwoT d.source)⟩
  · intro hx
    have houter : T.str.OuterOnlyAt d.target := htargetOuterOnly hx
    exact ⟨T.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt d.target_mem_skel houter,
      T.unique_source_face_of_outerOnly d.target_mem_skel d.face_mem htargetSub
        houter (htwoT d.target)⟩
theorem targetEarFreshCombinatorics_of_nonouterIncidenceUnique_of_outerIncidenceAtMostTwo
    [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    (htwo : ∀ (S : CellStructure γ), GeneratedStructure S₀ S →
      S.OuterIncidenceAtMostTwoEverywhere) :
    TargetEarFreshCombinatorics P H Hdraw :=
  targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerIncidenceAtMostTwo
    P hH (hunique.noNew P.tgt.skeletonSet) htwo
theorem targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerCycle [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    TargetEarFreshCombinatorics P H Hdraw :=
  targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerIncidenceAtMostTwo
    P hH hnoNew fun _ h => h.outerIncidenceAtMostTwoEverywhere hcycle
theorem targetEarFreshCombinatorics_of_nonouterIncidenceUnique_of_outerCycle [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    TargetEarFreshCombinatorics P H Hdraw :=
  targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerCycle
    P hH (hunique.noNew P.tgt.skeletonSet) hcycle
public def TargetEarFreshInvariant [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∀ w : TargetSideEarStepData T B H Hdraw a b D,
        T.SourceEndpointReady w.splitData.face (T.src.pos w.splitData.source) ∧
        T.SourceEndpointReady w.splitData.face (T.src.pos w.splitData.target)
theorem targetEarFreshInvariant_of_newBoundaryAnchored [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    TargetEarFreshInvariant P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hstrongₛ, hstrongₜ⟩ :=
    targetEarEndpointStronglyAccessible_of_newBoundaryAnchored
      hH hanchor hBH hnew hpath hab hT w
  obtain ⟨hcombₛ, hcombₜ⟩ :=
    hcomb B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  constructor
  · by_cases hx : T.src.pos w.splitData.source ∈ srcOuter
    · obtain ⟨hfresh, hunique⟩ := hcombₛ hx
      exact Or.inr ⟨hstrongₛ hx, hfresh, hunique⟩
    · exact Or.inl hx
  · by_cases hx : T.src.pos w.splitData.target ∈ srcOuter
    · obtain ⟨hfresh, hunique⟩ := hcombₜ hx
      exact Or.inr ⟨hstrongₜ hx, hfresh, hunique⟩
    · exact Or.inl hx
theorem targetEarFreshInvariant_of_boundaryAnchored [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : TargetBoundaryAnchored P H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    TargetEarFreshInvariant P H Hdraw :=
  targetEarFreshInvariant_of_newBoundaryAnchored
    P H Hdraw hH (hanchor.new P.tgt.skeletonSet) hcomb
public def TargetEarEndpointAccessibility [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) : Prop :=
  ∀ (B : Graph Plane γ) (a b : Plane) (D : List γ), B.IsTwoConnected → B ≤ H →
    H.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
    (∀ y ∈ H.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
    (∀ g ∈ D, g ∉ E(B)) →
    ∀ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P B Hdraw par →
      ∀ w : TargetSideEarStepData T B H Hdraw a b D,
        PolyAccessible (T.src.cell w.splitData.face) (T.src.pos w.splitData.source) ∧
        PolyAccessible (T.src.cell w.splitData.face) (T.src.pos w.splitData.target)
theorem targetEarEndpointAccessibility_of_freshInvariant [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hfresh : TargetEarFreshInvariant P H Hdraw) :
    TargetEarEndpointAccessibility P H Hdraw := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hsourceReady, htargetReady⟩ :=
    hfresh B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  have hsourceClosure : T.src.pos d.source ∈ closure (T.src.cell d.face) := by
    have hsub := T.src_isCellDecomposition.subset_closure
      (T.str.mem_cells_of_mem_vertexSet d.source_mem_skel)
      (T.str.mem_cells_of_mem_faces d.face_mem) hsourceSub
    rw [T.src.cell_vertex d.source_mem_skel] at hsub
    exact hsub (Set.mem_singleton _)
  have htargetClosure : T.src.pos d.target ∈ closure (T.src.cell d.face) := by
    have hsub := T.src_isCellDecomposition.subset_closure
      (T.str.mem_cells_of_mem_vertexSet d.target_mem_skel)
      (T.str.mem_cells_of_mem_faces d.face_mem) htargetSub
    rw [T.src.cell_vertex d.target_mem_skel] at hsub
    exact hsub (Set.mem_singleton _)
  constructor
  · rcases hsourceReady with houter | ⟨hstrong, hnew, hunique⟩
    · exact T.source_polyAccessible_of_notMem_outer d.face_mem hsourceClosure houter
    · exact T.source_polyAccessible_of_fresh hstrong hnew hunique
  · rcases htargetReady with houter | ⟨hstrong, hnew, hunique⟩
    · exact T.source_polyAccessible_of_notMem_outer d.face_mem htargetClosure houter
    · exact T.source_polyAccessible_of_fresh hstrong hnew hunique
theorem targetEarStepConstruction_of_endpointAccessibility [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (haccess : TargetEarEndpointAccessibility P H Hdraw) :
    TargetEarStepConstruction P H Hdraw hH := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨w⟩ := exists_targetSideEarStepData P H Hdraw hH
    B a b D hB hBH hpath hab haB hbB hint hnew T par hT
  obtain ⟨hsource, htarget⟩ :=
    haccess B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  let d := w.splitData
  have hends : T.src.pos d.source ≠ T.src.pos d.target := fun h =>
    d.source_ne_target (T.src.injOn_pos d.source_mem_skel d.target_mem_skel h)
  obtain ⟨A, hApoly, hAarc, hAsub⟩ :=
    exists_simple_arc_of_polyAccessible
      (T.src_isFaceJordan.isOpen d.face_mem)
      (T.src_isFaceJordan.isConnected d.face_mem).isPreconnected
      hends hsource htarget
  obtain ⟨srcPos, srcDraw, reverseHomeo, hsrc, hsrcEdgePoly⟩ :=
    w.tgtCrosscut.exists_matched_target hApoly hAarc hAsub
      (T.src.disjoint_cell_skeletonSet T.src_isCellDecomposition d.face_mem)
  exact ⟨{
    splitData := d
    srcPos := srcPos
    srcDraw := srcDraw
    tgtPos := w.tgtPos
    tgtDraw := w.tgtDraw
    srcCrosscut := hsrc
    tgtCrosscut := w.tgtCrosscut
    earHomeo := reverseHomeo.symm
    srcEdgePolygonal := hsrcEdgePoly
    tgtEdgePolygonal := w.tgtEdgePolygonal
    tgtEarSet_eq := w.tgtEarSet_eq
    vertexSet_subset := w.vertexSet_subset
  }⟩
theorem targetEarStep_of_endpointAccessibility [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (haccess : TargetEarEndpointAccessibility P H Hdraw) :
    TargetEarStep P H Hdraw :=
  targetEarStep_of_data hH
    (targetEarStepConstruction_of_endpointAccessibility P H Hdraw hH haccess)
theorem targetEarStep_of_freshInvariant [Infinite γ]
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane)
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hfresh : TargetEarFreshInvariant P H Hdraw) :
    TargetEarStep P H Hdraw :=
  targetEarStep_of_endpointAccessibility P H Hdraw hH
    (targetEarEndpointAccessibility_of_freshInvariant P H Hdraw hfresh)
public structure TargetCommonSubdivisionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (H : Graph Plane γ) (Hdraw : γ → ℝ → Plane) where
  graph : Graph Plane γ
  pair : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom
  parent : γ → γ
  graph_isTwoConnected : graph.IsTwoConnected
  graph_le : graph ≤ H
  isTargetPartialTransferOf : IsTargetPartialTransferOf pair P graph Hdraw parent
public noncomputable def targetCommonSubdivisionData [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) :
    TargetCommonSubdivisionData P H Hdraw := by
  classical
  let K := Graph.traceGraph H Hdraw P.tgt.skeletonSet
  have hKle : K ≤ H := Graph.traceGraph_le _
  letI : H.Finite := hH.finite
  letI : K.Finite := Graph.Finite.of_le hKle
  have hK2 : K.IsTwoConnected :=
    trace_isTwoConnected hH P.tgt_isWeaklyAdmissible.isTwoConnected
  have hvertices : V(K) ⊆ P.tgt.skeletonSet := by
    intro x hx
    rw [Graph.traceGraph_vertexSet] at hx
    exact hx.2
  let w := Classical.choice (GeneratedPair.exists_subdivideTargetSetData P
    (Graph.finite_vertexSet K) hvertices)
  exact {
    graph := K
    pair := w.pair
    parent := w.parent
    graph_isTwoConnected := hK2
    graph_le := hKle
    isTargetPartialTransferOf := {
      refines_src := w.refines_src
      refines_tgt := w.refines_tgt
      sourceSkeletonSet_subset := by
        rw [w.sourceSkeletonSet_eq]
      homeo_eqOn := w.homeo_eqOn
      skeletonSet_eq := w.skeletonSet_eq.trans (trace_pointSet hH).symm
      vertexSet_subset := w.vertexSet_subset
    }
  }
theorem targetCommonSubdivision [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw) :
    TargetCommonSubdivision P H Hdraw := by
  let w := targetCommonSubdivisionData hH
  exact ⟨w.graph, w.pair, w.parent, w.graph_isTwoConnected, w.graph_le,
    w.isTargetPartialTransferOf⟩
theorem targetTransferOfEars [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hsub : TargetCommonSubdivision P H Hdraw) (hstep : TargetEarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetPartialTransferOf T P H Hdraw par := by
  haveI := hH.finite
  obtain ⟨K, T₀, par₀, hK, hKH, hbase⟩ := hsub
  refine hH.isTwoConnected.ear_decomposition
    (motive := fun B => ∃ T par, IsTargetPartialTransferOf T P B Hdraw par)
    (fun g x => hH.isDrawing.not_isLoopAt g x) hK hKH ⟨T₀, par₀, hbase⟩ ?_
  rintro B a b D hB - hBH ⟨T, par, hT⟩ hpath hab haB hbB hint
  exact hstep B a b D hB hBH hpath hab haB hbB hint T par hT
theorem finite_transfer_toward_source_of_targetEarStep [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hstep : TargetEarStep P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par := by
  obtain ⟨T, par, hT⟩ :=
    targetTransferOfEars hH (targetCommonSubdivision hH) hstep
  have hconnTgt : IsConnected T.tgt.nonboundary := by
    rw [CellStructure.Realization.nonboundary,
      T.tgt_isWeaklyAdmissible.outerSet_eq, hT.skeletonSet_eq]
    exact hH.isConnected
  have hconnSrc : IsConnected T.src.nonboundary :=
    T.homeo.isConnected_nonboundary_iff.2 hconnTgt
  exact ⟨T, par, hT, T.src_isAdmissible hconnSrc, T.tgt_isAdmissible hconnSrc⟩
theorem finite_transfer_toward_source_of_endpointAccessibility [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (haccess : TargetEarEndpointAccessibility P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_targetEarStep hH
    (targetEarStep_of_endpointAccessibility P H Hdraw hH haccess)
theorem finite_transfer_toward_source_of_freshInvariant [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hfresh : TargetEarFreshInvariant P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_endpointAccessibility hH
    (targetEarEndpointAccessibility_of_freshInvariant P H Hdraw hfresh)
theorem finite_transfer_toward_source_of_newBoundaryAnchored [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_freshInvariant hH
    (targetEarFreshInvariant_of_newBoundaryAnchored P H Hdraw hH hanchor hcomb)
theorem finite_transfer_toward_source_of_boundaryAnchored [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : TargetBoundaryAnchored P H Hdraw)
    (hcomb : TargetEarFreshCombinatorics P H Hdraw) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_newBoundaryAnchored
    hH (hanchor.new P.tgt.skeletonSet) hcomb
theorem finite_transfer_toward_source_of_relativeBoundaryGeometry [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : NewTargetBoundaryAnchored P P.tgt.skeletonSet H Hdraw)
    (hnoNew : NoNewNonouterIncidenceAtBoundary
      P.tgt.skeletonSet H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_newBoundaryAnchored hH hanchor
    (targetEarFreshCombinatorics_of_noNewNonouterIncidence_of_outerCycle
      P hH hnoNew hcycle)
theorem finite_transfer_toward_source_of_boundaryGeometry [Infinite γ]
    {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (hH : IsSourceExtension P.tgt tgtOuter tgtDom H Hdraw)
    (hanchor : TargetBoundaryAnchored P H Hdraw)
    (hunique : NonouterIncidenceUniqueAtBoundary H Hdraw tgtOuter)
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (par : γ → γ),
      IsTargetTransferOf T P H Hdraw par :=
  finite_transfer_toward_source_of_relativeBoundaryGeometry
    hH (hanchor.new P.tgt.skeletonSet)
      (hunique.noNew P.tgt.skeletonSet) hcycle
end Schoenflies
end


-- === MOD: Schoenflies.InitialOuterCycle ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
theorem initOuter_isLink_edge (i : Fin 6) :
    initOuter.IsLink (.edge i) (.vert i) (.vert (i + 1)) :=
  ⟨⟨i, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
theorem initOuter_inc_iff {e x : InitialCell} :
    initOuter.Inc e x ↔
      e ∈ InitialCell.outerEdges ∧ (x = e.ends.1 ∨ x = e.ends.2) := by
  constructor
  · rintro ⟨y, he, hxy⟩
    rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨he, Or.inl rfl⟩
    · exact ⟨he, Or.inr rfl⟩
  · rintro ⟨⟨i, rfl⟩, rfl | rfl⟩
    · exact (initOuter_isLink_edge i).inc_left
    · exact (initOuter_isLink_edge i).inc_right
theorem isPath_initOuter_complement :
    initOuter.IsPath (.vert 0)
      [.edge 5, .edge 4, .edge 3, .edge 2, .edge 1] (.vert 1) := by
  refine .cons (initOuter_isLink_edge 5).symm
    (.cons (initOuter_isLink_edge 4).symm
      (.cons (initOuter_isLink_edge 3).symm
        (.cons (initOuter_isLink_edge 2).symm
          (Graph.IsPath.single (initOuter_isLink_edge 1).symm (by simp)) ?_) ?_) ?_) ?_
  all_goals
    simp [Graph.walkVertices, Graph.coveredVertices,
      initOuter_inc_iff, InitialCell.outerEdges, InitialCell.ends]
theorem outerEdgesFormCycle_initialStructure : initialStructure.OuterEdgesFormCycle := by
  refine ⟨.edge 0, .vert 0, .vert 1,
    [.edge 5, .edge 4, .edge 3, .edge 2, .edge 1], ?_, ?_⟩
  · exact ⟨initOuter_isLink_edge 0, isPath_initOuter_complement, by simp⟩
  · ext c
    change c ∈ InitialCell.outerEdges ↔
      c ∈ [InitialCell.edge 0, .edge 5, .edge 4, .edge 3, .edge 2, .edge 1]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, rfl⟩
end Schoenflies
end


-- === MOD: Schoenflies.Graph.TwoPaths ===
section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {K P Q : Graph α β} {u v c : α} {W₁ W₂ : List β}
theorem isTwoConnected_of_two_paths (hPK : P ≤ K) (hQK : Q ≤ K) (hV : V(K) ⊆ V(P) ∪ V(Q))
    (hP : P.IsPathGraph u W₁ v) (hQ : Q.IsPathGraph u W₂ v) (huv : u ≠ v)
    (hmeet : ∀ x ∈ V(P), x ∈ V(Q) → x = u ∨ x = v) (h3 : K.HasThreeVertices) :
    K.IsTwoConnected where
  hasThreeVertices := h3
  connected :=
    Connected.of_two_subgraphs hPK hQK hV hP.connected hQ.connected hP.source_mem hQ.source_mem
  deleteVerts_connected := by
    intro c _
    have hreach : ∀ x ∈ V(K), x ≠ c →
        (K.deleteVerts {c}).Reaches x u ∨ (K.deleteVerts {c}).Reaches x v := by
      intro x hx hxc
      rcases hV hx with h | h
      · exact (hP.reaches_an_end h hxc).imp (fun hr ↦ hr.mono (deleteVerts_mono hPK _))
          fun hr ↦ hr.mono (deleteVerts_mono hPK _)
      · exact (hQ.reaches_an_end h hxc).imp (fun hr ↦ hr.mono (deleteVerts_mono hQK _))
          fun hr ↦ hr.mono (deleteVerts_mono hQK _)
    have huK : u ∈ V(K) := hPK.vertexSet_mono hP.source_mem
    have hvK : v ∈ V(K) := hPK.vertexSet_mono hP.target_mem
    by_cases hcu : c = u
    ·
      refine Connected.of_hub
        (mem_deleteVerts_singleton_of_ne hvK (by rw [hcu]; exact Ne.symm huv)) ?_
      intro x hx
      rw [vertexSet_deleteVerts] at hx
      have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
      rcases hreach x hx.1 hxc with hr | hr
      · exact absurd hcu.symm (mem_deleteVerts_singleton.1 hr.right_mem).2
      · exact hr.symm
    by_cases hcv : c = v
    · refine Connected.of_hub
        (mem_deleteVerts_singleton_of_ne huK (fun h ↦ hcu h.symm)) ?_
      intro x hx
      rw [vertexSet_deleteVerts] at hx
      have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
      rcases hreach x hx.1 hxc with hr | hr
      · exact hr.symm
      · exact absurd hcv.symm (mem_deleteVerts_singleton.1 hr.right_mem).2
    have hvu : (K.deleteVerts {c}).Reaches v u := by
      by_cases hcP : c ∈ V(P)
      · have hcQ : c ∉ V(Q) := fun h ↦ by
          rcases hmeet c hcP h with h' | h'
          exacts [hcu h', hcv h']
        have hr := hQ.connected.reaches hQ.target_mem hQ.source_mem
        rw [← deleteVerts_singleton_eq_self hcQ] at hr
        exact hr.mono (deleteVerts_mono hQK _)
      · have hr := hP.connected.reaches hP.target_mem hP.source_mem
        rw [← deleteVerts_singleton_eq_self hcP] at hr
        exact hr.mono (deleteVerts_mono hPK _)
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne huK (fun h ↦ hcu h.symm)) ?_
    intro x hx
    rw [vertexSet_deleteVerts] at hx
    have hxc : x ≠ c := fun h ↦ hx.2 (by simp [h])
    rcases hreach x hx.1 hxc with hr | hr
    · exact hr.symm
    · exact (hr.trans hvu).symm
end Graph
end


-- === MOD: Schoenflies.SquareMesh ===
section
open Metric Set
open scoped Graph
namespace Schoenflies
public def ringSet (r : ℝ) : Set Plane := {x : Plane | Plane.supNorm x = r}
theorem ringSet_one : ringSet 1 = modelCurve := rfl
public def ringPieces (r : ℝ) : List Piece :=
  [(Plane.mk r r, Plane.mk (-r) r),
   (Plane.mk (-r) r, Plane.mk (-r) (-r)),
   (Plane.mk (-r) (-r), Plane.mk r (-r)),
   (Plane.mk r (-r), Plane.mk r r)]
theorem segment_symm_Icc {r : ℝ} (hr : 0 ≤ r) :
    segment ℝ (-r) r = Icc (-r) r := segment_eq_Icc (by linarith)
theorem segment_symm_Icc' {r : ℝ} (hr : 0 ≤ r) :
    segment ℝ r (-r) = Icc (-r) r := by
  rw [segment_symm]; exact segment_symm_Icc hr
theorem cover_ringPieces {r : ℝ} (hr : 0 ≤ r) : cover (ringPieces r) = ringSet r := by
  ext x
  simp only [ringPieces, cover_cons, cover_nil, union_empty, mem_union, Piece.seg,
    mem_segment_horiz, mem_segment_vert, segment_symm_Icc hr, segment_symm_Icc' hr,
    mem_Icc, ringSet, mem_setOf_eq, Plane.supNorm]
  have hleft : ∀ u v : ℝ, |u| = r → |v| ≤ r → max |u| |v| = r := by
    intro u v hu hv; rw [hu]; exact max_eq_left hv
  have hright : ∀ u v : ℝ, |u| ≤ r → |v| = r → max |u| |v| = r := by
    intro u v hu hv; rw [hv]; exact max_eq_right hu
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact hright _ _ (abs_le.2 ⟨h2, h3⟩) (by rw [h1, abs_of_nonneg hr])
    · exact hleft _ _ (by rw [h1, abs_neg, abs_of_nonneg hr]) (abs_le.2 ⟨h2, h3⟩)
    · exact hright _ _ (abs_le.2 ⟨h2, h3⟩) (by rw [h1, abs_neg, abs_of_nonneg hr])
    · exact hleft _ _ (by rw [h1, abs_of_nonneg hr]) (abs_le.2 ⟨h2, h3⟩)
  · intro h
    have h0 : |x 0| ≤ r := h ▸ le_max_left _ _
    have h1 : |x 1| ≤ r := h ▸ le_max_right _ _
    rcases max_choice |x 0| |x 1| with hm | hm
    · rcases abs_eq hr |>.1 (hm.symm.trans h) with he | he
      · exact Or.inr (Or.inr (Or.inr ⟨he, (abs_le.1 h1).1, (abs_le.1 h1).2⟩))
      · exact Or.inr (Or.inl ⟨he, (abs_le.1 h1).1, (abs_le.1 h1).2⟩)
    · rcases abs_eq hr |>.1 (hm.symm.trans h) with he | he
      · exact Or.inl ⟨he, (abs_le.1 h0).1, (abs_le.1 h0).2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨he, (abs_le.1 h0).1, (abs_le.1 h0).2⟩))
theorem mk_ne_mk_of_fst {a b c d : ℝ} (h : a ≠ c) : Plane.mk a b ≠ Plane.mk c d := fun he => by
  rw [← Plane.mk_zero a b, he, Plane.mk_zero] at h; exact h rfl
theorem mk_ne_mk_of_snd {a b c d : ℝ} (h : b ≠ d) : Plane.mk a b ≠ Plane.mk c d := fun he => by
  rw [← Plane.mk_one a b, he, Plane.mk_one] at h; exact h rfl
theorem ringPieces_nondeg {r : ℝ} (hr : 0 < r) : ∀ P ∈ ringPieces r, P.Nondeg := by
  have hne : (r : ℝ) ≠ -r := by intro h; linarith
  intro P hP
  simp only [ringPieces, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact mk_ne_mk_of_fst hne
  · exact mk_ne_mk_of_snd hne
  · exact mk_ne_mk_of_fst hne.symm
  · exact mk_ne_mk_of_snd hne.symm
theorem mem_ringSet_smul {t r : ℝ} (ht : 0 ≤ t) {x : Plane} (hx : x ∈ ringSet r) :
    t • x ∈ ringSet (t * r) := by
  change Plane.supNorm (t • x) = t * r
  rw [Plane.supNorm_smul, abs_of_nonneg ht]
  exact congrArg (fun s => t * s) hx
theorem supNorm_smul_of_mem_modelCurve {t : ℝ} (ht : 0 ≤ t) {z : Plane} (hz : z ∈ modelCurve) :
    Plane.supNorm (t • z) = t := by
  rw [Plane.supNorm_smul, abs_of_nonneg ht, show Plane.supNorm z = 1 from hz, mul_one]
theorem inv_cast_lt_one {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ)⁻¹) < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hN)
theorem inv_cast_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ)⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  positivity
theorem mem_smul_segment {a b : ℝ} {z x : Plane} :
    x ∈ segment ℝ (a • z) (b • z) ↔ ∃ t ∈ segment ℝ a b, x = t • z := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨p * a + q * b, ⟨p, q, hp, hq, hpq, rfl⟩, ?_⟩
    module
  · rintro ⟨t, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    module
theorem smul_segment_eq_image {a b : ℝ} (hab : a ≤ b) (z : Plane) :
    segment ℝ (a • z) (b • z) = (fun t : ℝ => t • z) '' Icc a b := by
  ext x
  rw [mem_smul_segment, segment_eq_Icc hab]
  simp only [mem_image]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩
public noncomputable def spokePiece (N : ℕ) (z : Plane) : Piece := (z, ((N : ℝ)⁻¹) • z)
theorem spokePiece_seg {N : ℕ} (hN : 2 ≤ N) (z : Plane) :
    (spokePiece N z).seg = (fun t : ℝ => t • z) '' Icc ((N : ℝ)⁻¹) 1 := by
  have key : (spokePiece N z).seg = segment ℝ (((N : ℝ)⁻¹) • z) ((1 : ℝ) • z) := by
    rw [Piece.seg, spokePiece, one_smul, segment_symm]
  rw [key, smul_segment_eq_image (inv_cast_lt_one hN).le]
theorem spokePiece_inter_modelCurve {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    (spokePiece N z).seg ∩ modelCurve = {z} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hxS⟩
    rw [spokePiece_seg hN] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h0 : (0 : ℝ) ≤ t := le_trans (inv_cast_pos hN).le ht.1
    have : t = 1 := by
      have hval := supNorm_smul_of_mem_modelCurve h0 hz
      rw [show Plane.supNorm (t • z) = 1 from hxS] at hval
      exact hval.symm
    simp only [this, one_smul]
  · rintro rfl
    exact ⟨left_mem_segment ℝ _ _, hz⟩
theorem spokePiece_subset_closedSquare {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    (spokePiece N z).seg ⊆ Plane.closedSquare 0 1 := by
  rw [spokePiece_seg hN]
  rintro _ ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ≤ t := le_trans (inv_cast_pos hN).le ht.1
  exact mem_closedSquare_zero_one.2 (by rw [supNorm_smul_of_mem_modelCurve h0 hz]; exact ht.2)
theorem spokePiece_nondeg {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    (spokePiece N z).Nondeg := by
  intro h
  have h2 : Plane.supNorm (((N : ℝ)⁻¹) • z) = (N : ℝ)⁻¹ :=
    supNorm_smul_of_mem_modelCurve (inv_cast_pos hN).le hz
  rw [show (((N : ℝ)⁻¹) • z) = z from h.symm, show Plane.supNorm z = 1 from hz] at h2
  have := inv_cast_lt_one hN
  linarith
theorem cover_map {α : Type*} (f : α → Piece) (l : List α) :
    cover (l.map f) = ⋃ a ∈ l, (f a).seg := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, cover_cons, ih]; simp
theorem cover_flatMap' {α : Type*} (f : α → List Piece) (l : List α) :
    cover (l.flatMap f) = ⋃ a ∈ l, cover (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, cover_append, ih]; simp
theorem mem_cover_iff {x : Plane} {l : List Piece} : x ∈ cover l ↔ ∃ P ∈ l, x ∈ P.seg := by
  simp only [cover, mem_iUnion, exists_prop]
theorem splitAt_end_of_mem (p : Plane) (P : Piece) (hmem : p ∈ P.seg) :
    ∃ R ∈ splitAt p P, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  classical
  by_cases hp : p ∈ P.interior
  · refine ⟨(P.1, p), by rw [splitAt, if_pos hp]; simp, ?_, Or.inr rfl⟩
    exact (convex_segment P.1 P.2).segment_subset (left_mem_segment ℝ _ _) hmem
  · refine ⟨P, by rw [splitAt, if_neg hp]; simp, subset_rfl, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hp (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hmem)
theorem splitAt_preserves_end (q : Plane) {p : Plane} {P : Piece} (h : p = P.1 ∨ p = P.2) :
    ∃ R ∈ splitAt q P, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  classical
  by_cases hq : q ∈ P.interior
  · have hqseg : q ∈ P.seg := openSegment_subset_segment ℝ _ _ hq
    rcases h with rfl | rfl
    · refine ⟨(P.1, q), by rw [splitAt, if_pos hq]; simp, ?_, Or.inl rfl⟩
      exact (convex_segment P.1 P.2).segment_subset (left_mem_segment ℝ _ _) hqseg
    · refine ⟨(q, P.2), by rw [splitAt, if_pos hq]; simp, ?_, Or.inr rfl⟩
      exact (convex_segment P.1 P.2).segment_subset hqseg (right_mem_segment ℝ _ _)
  · exact ⟨P, by rw [splitAt, if_neg hq]; simp, subset_rfl, h⟩
theorem splitAllAt_preserves_end (q : Plane) {p : Plane} {P : Piece} {pieces : List Piece}
    (h : ∃ R ∈ pieces, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2)) :
    ∃ R ∈ splitAllAt q pieces, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  obtain ⟨R, hR, hsub, hend⟩ := h
  obtain ⟨R', hR', hsub', hend'⟩ := splitAt_preserves_end q hend
  exact ⟨R', List.mem_flatMap.2 ⟨R, hR, hR'⟩, hsub'.trans hsub, hend'⟩
theorem subdivide_preserves_end (points : List Plane) {pieces : List Piece} {p : Plane}
    {P : Piece} (h : ∃ R ∈ pieces, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2)) :
    ∃ R ∈ subdivide pieces points, R.seg ⊆ P.seg ∧ (p = R.1 ∨ p = R.2) := by
  induction points generalizing pieces with
  | nil => exact h
  | cons q qs ih => exact ih (splitAllAt_preserves_end q h)
theorem subdivide_covers_source (points : List Plane) : ∀ (pieces : List Piece) (P : Piece),
    P ∈ pieces → ∀ x ∈ P.seg,
      ∃ Q ∈ subdivide pieces points, x ∈ Q.seg ∧ Q.seg ⊆ P.seg := by
  induction points with
  | nil => exact fun _ P hP x hx => ⟨P, hP, hx, subset_rfl⟩
  | cons q qs ih =>
    intro pieces P hP x hx
    obtain ⟨P', hP', hxP'⟩ :=
      mem_cover_iff.1 (show x ∈ cover (splitAt q P) by rw [splitAt_cover]; exact hx)
    obtain ⟨Q, hQ, hxQ, hsub⟩ :=
      ih (splitAllAt q pieces) P' (List.mem_flatMap.2 ⟨P, hP, hP'⟩) x hxP'
    exact ⟨Q, hQ, hxQ, hsub.trans (splitAt_subset q P P' hP').1⟩
theorem subdivide_end_of_mem (points : List Plane) : ∀ (pieces : List Piece) (p : Plane),
    p ∈ points → ∀ P ∈ pieces, p ∈ P.seg →
      ∃ Q ∈ subdivide pieces points, Q.seg ⊆ P.seg ∧ (p = Q.1 ∨ p = Q.2) := by
  induction points with
  | nil => intro _ p hp; simp at hp
  | cons q qs ih =>
    intro pieces p hp P hP hmem
    rcases List.mem_cons.1 hp with rfl | hp'
    ·
      obtain ⟨R, hR, hsub, hend⟩ := splitAt_end_of_mem p P hmem
      exact subdivide_preserves_end qs ⟨R, List.mem_flatMap.2 ⟨P, hP, hR⟩, hsub, hend⟩
    · obtain ⟨P', hP', hpP'⟩ :=
        mem_cover_iff.1 (show p ∈ cover (splitAt q P) by rw [splitAt_cover]; exact hmem)
      obtain ⟨Q, hQ, hsub, hend⟩ :=
        ih (splitAllAt q pieces) p hp' P' (List.mem_flatMap.2 ⟨P, hP, hP'⟩) hpP'
      exact ⟨Q, hQ, hsub.trans (splitAt_subset q P P' hP').1, hend⟩
theorem EndsAreCut.mono {pieces : List Piece} {points points' : List Plane}
    (h : EndsAreCut pieces points) (hsub : points ⊆ points') : EndsAreCut pieces points' :=
  fun P hP z hz => hsub (h P hP z hz)
theorem MeetsAreCut.mono {pieces : List Piece} {points points' : List Plane}
    (h : MeetsAreCut pieces points) (hsub : points ⊆ points') : MeetsAreCut pieces points' := by
  intro P hP Q hQ hPQ hne
  obtain ⟨u, v, huv, hu, hv⟩ := h P hP Q hQ hPQ hne
  exact ⟨u, v, huv, hsub hu, hsub hv⟩
public noncomputable def meshRadii (N : ℕ) : List ℝ :=
  (List.range N).map fun j : ℕ => ((j : ℝ) + 1) / (N : ℝ)
theorem mem_meshRadii {N : ℕ} {r : ℝ} :
    r ∈ meshRadii N ↔ ∃ j < N, r = ((j : ℝ) + 1) / N := by
  rw [meshRadii]
  constructor
  · intro hr
    obtain ⟨j, hj, hval⟩ := List.mem_map.1 hr
    exact ⟨j, List.mem_range.1 hj, hval.symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
theorem meshRadii_pos {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ meshRadii N) : 0 < r := by
  obtain ⟨j, _, rfl⟩ := mem_meshRadii.1 hr
  have : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  positivity
theorem meshRadii_le_one {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ meshRadii N) : r ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_meshRadii.1 hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  rw [div_le_one hN0]
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  linarith
theorem one_mem_meshRadii {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) ∈ meshRadii N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  refine mem_meshRadii.2 ⟨N - 1, Nat.sub_lt (by omega) one_pos, ?_⟩
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    have h1 : (1 : ℕ) ≤ N := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hcast]
  field_simp
  ring
theorem inv_mem_meshRadii {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ)⁻¹) ∈ meshRadii N := by
  refine mem_meshRadii.2 ⟨0, by omega, ?_⟩
  norm_num
public noncomputable def meshSegments (N : ℕ) (fresh : List Plane) : List Piece :=
  (meshRadii N).flatMap ringPieces ++ fresh.map (spokePiece N)
theorem mem_meshSegments {N : ℕ} {fresh : List Plane} {P : Piece} :
    P ∈ meshSegments N fresh ↔
      (∃ r ∈ meshRadii N, P ∈ ringPieces r) ∨ ∃ z ∈ fresh, P = spokePiece N z := by
  simp only [meshSegments, List.mem_append, List.mem_flatMap, List.mem_map]
  exact or_congr Iff.rfl ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩
theorem cover_meshSegments {N : ℕ} (hN : 2 ≤ N) (fresh : List Plane) :
    cover (meshSegments N fresh) =
      (⋃ r ∈ meshRadii N, ringSet r) ∪ ⋃ z ∈ fresh, (spokePiece N z).seg := by
  rw [meshSegments, cover_append, cover_flatMap', cover_map]
  congr 1
  exact iUnion₂_congr fun r hr => cover_ringPieces (meshRadii_pos hN hr).le
theorem meshSegments_nondeg {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) : ∀ P ∈ meshSegments N fresh, P.Nondeg := by
  intro P hP
  rcases mem_meshSegments.1 hP with ⟨r, hr, hPr⟩ | ⟨z, hz, rfl⟩
  · exact ringPieces_nondeg (meshRadii_pos hN hr) P hPr
  · exact spokePiece_nondeg hN (hfresh z hz)
theorem ringPieces_seg_subset {r : ℝ} (hr : 0 ≤ r) {P : Piece} (hP : P ∈ ringPieces r) :
    P.seg ⊆ ringSet r := by
  rw [← cover_ringPieces hr]
  exact fun x hx => mem_cover_iff.2 ⟨P, hP, hx⟩
theorem meshSegments_subset_closedSquare {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {P : Piece} (hP : P ∈ meshSegments N fresh) :
    P.seg ⊆ Plane.closedSquare 0 1 := by
  rcases mem_meshSegments.1 hP with ⟨r, hr, hPr⟩ | ⟨z, hz, rfl⟩
  · refine (ringPieces_seg_subset (meshRadii_pos hN hr).le hPr).trans ?_
    exact fun x hx => mem_closedSquare_zero_one.2 (le_of_eq_of_le hx (meshRadii_le_one hN hr))
  · exact spokePiece_subset_closedSquare hN (hfresh z hz)
open scoped Classical in
public noncomputable def meshCutPoints (N : ℕ) (fresh : List Plane) : List Plane :=
  (exists_cut_points (meshSegments N fresh)).choose
theorem meshCutPoints_spec (N : ℕ) (fresh : List Plane) :
    EndsAreCut (meshSegments N fresh) (meshCutPoints N fresh) ∧
      MeetsAreCut (meshSegments N fresh) (meshCutPoints N fresh) :=
  (exists_cut_points (meshSegments N fresh)).choose_spec
public noncomputable def meshPoints (N : ℕ) (fresh anchors : List Plane) : List Plane :=
  anchors ++ meshCutPoints N fresh
theorem meshPoints_endsAreCut (N : ℕ) (fresh anchors : List Plane) :
    EndsAreCut (meshSegments N fresh) (meshPoints N fresh anchors) :=
  (meshCutPoints_spec N fresh).1.mono (List.subset_append_right _ _)
theorem meshPoints_meetsAreCut (N : ℕ) (fresh anchors : List Plane) :
    MeetsAreCut (meshSegments N fresh) (meshPoints N fresh anchors) :=
  (meshCutPoints_spec N fresh).2.mono (List.subset_append_right _ _)
theorem anchors_subset_meshPoints (N : ℕ) (fresh anchors : List Plane) :
    anchors ⊆ meshPoints N fresh anchors := List.subset_append_left _ _
public noncomputable def meshGraph (N : ℕ) (fresh anchors : List Plane) : Graph Plane Piece :=
  overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)
public instance meshGraph_finite (N : ℕ) (fresh anchors : List Plane) :
    Graph.Finite (meshGraph N fresh anchors) :=
  overlayGraph_finite _ _
theorem meshGraph_isDrawing {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) :
    Graph.IsDrawing (meshGraph N fresh anchors) segmentDrawing :=
  overlayGraph_isDrawing _ _ (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors)
theorem meshGraph_pointSet (N : ℕ) (fresh anchors : List Plane) :
    Graph.pointSet (meshGraph N fresh anchors) segmentDrawing = cover (meshSegments N fresh) :=
  overlayGraph_pointSet _ _
theorem meshGraph_edge_source {N : ℕ} {fresh anchors : List Plane} {P : Piece}
    (hP : P ∈ E(meshGraph N fresh anchors)) :
    ∃ R ∈ meshSegments N fresh, P.seg ⊆ R.seg := by
  obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
  obtain ⟨R, hR, hsub, -⟩ := subdivide_subset _ _ Q hQ
  exact ⟨R, hR, by rwa [orientPiece_seg]⟩
theorem meshGraph_edge_nondeg {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {P : Piece}
    (hP : P ∈ E(meshGraph N fresh anchors)) : P.Nondeg :=
  overlayPieces_nondeg _ (meshSegments_nondeg hN hfresh) P hP
theorem meshGraph_mem_vertexSet {N : ℕ} {fresh anchors : List Plane} {v : Plane} :
    v ∈ V(meshGraph N fresh anchors) ↔
      ∃ P ∈ E(meshGraph N fresh anchors), v = P.1 ∨ v = P.2 := Iff.rfl
theorem outer_ringPieces_mem {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {R : Piece}
    (hR : R ∈ ringPieces 1) : R ∈ meshSegments N fresh :=
  mem_meshSegments.2 (Or.inl ⟨1, one_mem_meshRadii hN, hR⟩)
theorem spokePiece_mem_meshSegments {N : ℕ} {fresh : List Plane} {z : Plane} (hz : z ∈ fresh) :
    spokePiece N z ∈ meshSegments N fresh := mem_meshSegments.2 (Or.inr ⟨z, hz, rfl⟩)
theorem fresh_mem_meshPoints {N : ℕ} {fresh : List Plane} (anchors : List Plane) {z : Plane}
    (hz : z ∈ fresh) : z ∈ meshPoints N fresh anchors :=
  meshPoints_endsAreCut N fresh anchors _ (spokePiece_mem_meshSegments hz) z (Or.inl rfl)
theorem anchor_mem_vertexSet {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} {p : Plane}
    (hp : p ∈ anchors) (hpS : p ∈ modelCurve) : p ∈ V(meshGraph N fresh anchors) := by
  obtain ⟨R, hR, hpR⟩ :=
    mem_cover_iff.1 (show p ∈ cover (ringPieces 1) by rw [cover_ringPieces zero_le_one]; exact hpS)
  obtain ⟨Q, hQ, -, hend⟩ := subdivide_end_of_mem (meshPoints N fresh anchors)
    (meshSegments N fresh) p (anchors_subset_meshPoints N fresh anchors hp) R
    (outer_ringPieces_mem hN hR) hpR
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q p).2 hend⟩
public def outerEdges (N : ℕ) (fresh anchors : List Plane) : Set Piece :=
  {P | P ∈ E(meshGraph N fresh anchors) ∧ P.seg ⊆ modelCurve}
theorem cover_outerEdges {N : ℕ} (hN : 2 ≤ N) (fresh anchors : List Plane) :
    ⋃ P ∈ outerEdges N fresh anchors, P.seg = modelCurve := by
  refine subset_antisymm (iUnion₂_subset fun P hP => hP.2) fun x hx => ?_
  obtain ⟨R, hR, hxR⟩ :=
    mem_cover_iff.1 (show x ∈ cover (ringPieces 1) by rw [cover_ringPieces zero_le_one]; exact hx)
  obtain ⟨Q, hQ, hxQ, hsub⟩ := subdivide_covers_source (meshPoints N fresh anchors)
    (meshSegments N fresh) R (outer_ringPieces_mem hN hR) x hxR
  refine mem_iUnion₂.2 ⟨orientPiece Q, ⟨mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, ?_⟩, ?_⟩
  · rw [orientPiece_seg]
    exact hsub.trans (ringPieces_seg_subset zero_le_one hR)
  · rwa [orientPiece_seg]
theorem ringSet_disjoint_modelCurve {r : ℝ} (hr : r ≠ 1) : ringSet r ∩ modelCurve = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxr hx1
  exact hr (hxr.symm.trans hx1)
theorem smul_left_inj {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {z : Plane} (hz : z ∈ modelCurve)
    (h : t • z = s • z) : t = s := by
  rw [← supNorm_smul_of_mem_modelCurve ht hz, ← supNorm_smul_of_mem_modelCurve hs hz, h]
theorem meshGraph_inner_edge_at_fresh {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {P : Piece}
    (hP : P ∈ E(meshGraph N fresh anchors)) (hmeet : (P.seg ∩ modelCurve).Nonempty)
    (hnot : ¬ P.seg ⊆ modelCurve) :
    ∃ z ∈ fresh, P.seg ∩ modelCurve = {z} ∧ (z = P.1 ∨ z = P.2) ∧
      P.seg ⊆ (spokePiece N z).seg := by
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source hP
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨z, hz, rfl⟩
  · exfalso
    have hseg : P.seg ⊆ ringSet r :=
      hsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    by_cases h1 : r = 1
    · exact hnot (by rw [← ringSet_one, ← h1]; exact hseg)
    · obtain ⟨x, hxP, hxS⟩ := hmeet
      have hmem : x ∈ ringSet r ∩ modelCurve := ⟨hseg hxP, hxS⟩
      rw [ringSet_disjoint_modelCurve h1] at hmem
      exact hmem
  · have hle : P.seg ∩ modelCurve ⊆ {z} := by
      rw [← spokePiece_inter_modelCurve hN (hfresh z hz)]
      exact inter_subset_inter_left _ hsub
    obtain ⟨x, hxP, hxS⟩ := hmeet
    have hxz : x = z := hle ⟨hxP, hxS⟩
    subst hxz
    refine ⟨x, hz, subset_antisymm hle (singleton_subset_iff.2 ⟨hxP, hxS⟩), ?_, hsub⟩
    by_contra hcon
    push Not at hcon
    exact overlayPieces_avoids (meshSegments_nondeg hN hfresh) x
      (fresh_mem_meshPoints anchors hz) P hP
      (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hxP)
theorem mem_smul_openSegment {a b : ℝ} {z x : Plane} :
    x ∈ openSegment ℝ (a • z) (b • z) ↔ ∃ t ∈ openSegment ℝ a b, x = t • z := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨p * a + q * b, ⟨p, q, hp, hq, hpq, rfl⟩, ?_⟩
    module
  · rintro ⟨t, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩
    refine ⟨p, q, hp, hq, hpq, ?_⟩
    module
theorem smul_openSegment_eq_image {a b : ℝ} (hab : a < b) (z : Plane) :
    openSegment ℝ (a • z) (b • z) = (fun t : ℝ => t • z) '' Ioo a b := by
  ext x
  rw [mem_smul_openSegment, openSegment_eq_Ioo hab]
  simp only [mem_image]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩
theorem spoke_subpiece_interior {N : ℕ} (hN : 2 ≤ N) {z : Plane}
    {P : Piece} (hnd : P.Nondeg) (hsub : P.seg ⊆ (spokePiece N z).seg)
    (hend : z = P.1 ∨ z = P.2) :
    ∃ t₀ : ℝ, t₀ < 1 ∧ P.interior = (fun t : ℝ => t • z) '' Ioo t₀ 1 := by
  have key : ∀ q : Plane, q ∈ (spokePiece N z).seg → q ≠ z →
      ∃ t₀ : ℝ, t₀ < 1 ∧ openSegment ℝ z q = (fun t : ℝ => t • z) '' Ioo t₀ 1 := by
    intro q hq hne
    rw [spokePiece_seg hN] at hq
    obtain ⟨t₀, ht₀, rfl⟩ := hq
    have hlt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h => hne (by simp [h])
    refine ⟨t₀, hlt, ?_⟩
    have hz1 : openSegment ℝ z (t₀ • z) = openSegment ℝ (t₀ • z) ((1 : ℝ) • z) := by
      rw [one_smul, openSegment_symm]
    rw [hz1, smul_openSegment_eq_image hlt]
  rcases hend with h | h
  · obtain ⟨t₀, hlt, heq⟩ :=
      key P.2 (hsub (right_mem_segment ℝ _ _)) (by rw [h]; exact Ne.symm hnd)
    exact ⟨t₀, hlt, by change openSegment ℝ P.1 P.2 = _; rw [← h, heq]⟩
  · obtain ⟨t₀, hlt, heq⟩ := key P.1 (hsub (left_mem_segment ℝ _ _)) (by rw [h]; exact hnd)
    exact ⟨t₀, hlt, by change openSegment ℝ P.1 P.2 = _; rw [openSegment_symm, ← h, heq]⟩
theorem exists_inner_edge_at_fresh {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ w ∈ fresh, w ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    ∃ P ∈ E(meshGraph N fresh anchors),
      (z = P.1 ∨ z = P.2) ∧ ¬ P.seg ⊆ modelCurve ∧ P.seg ⊆ (spokePiece N z).seg := by
  obtain ⟨Q, hQ, hsub, hend⟩ := subdivide_end_of_mem (meshPoints N fresh anchors)
    (meshSegments N fresh) z (fresh_mem_meshPoints anchors hz) (spokePiece N z)
    (spokePiece_mem_meshSegments hz) (left_mem_segment ℝ _ _)
  have hnd : Q.Nondeg :=
    subdivide_ne (meshPoints N fresh anchors) (meshSegments_nondeg hN hfresh) Q hQ
  refine ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q z).2 hend, ?_, ?_⟩
  · rw [orientPiece_seg]
    intro hcon
    have hsing : Q.seg ⊆ {z} := by
      rw [← spokePiece_inter_modelCurve hN (hfresh z hz)]
      exact subset_inter hsub hcon
    exact hnd ((hsing (left_mem_segment ℝ _ _)).trans (hsing (right_mem_segment ℝ _ _)).symm)
  · rw [orientPiece_seg]; exact hsub
theorem inner_edge_at_fresh_unique {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {z : Plane} (hz : z ∈ fresh)
    {P Q : Piece} (hP : P ∈ E(meshGraph N fresh anchors)) (hendP : z = P.1 ∨ z = P.2)
    (hnotP : ¬ P.seg ⊆ modelCurve) (hQ : Q ∈ E(meshGraph N fresh anchors))
    (hendQ : z = Q.1 ∨ z = Q.2) (hnotQ : ¬ Q.seg ⊆ modelCurve) : P = Q := by
  have hzS : z ∈ modelCurve := hfresh z hz
  have spoke_of : ∀ R : Piece, R ∈ E(meshGraph N fresh anchors) → (z = R.1 ∨ z = R.2) →
      ¬ R.seg ⊆ modelCurve → R.seg ⊆ (spokePiece N z).seg := by
    intro R hR hendR hnotR
    have hzR : z ∈ R.seg := by
      rcases hendR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    obtain ⟨w, hw, hmeetw, -, hsubw⟩ :=
      meshGraph_inner_edge_at_fresh hN hfresh hR ⟨z, hzR, hzS⟩ hnotR
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hmeetw ▸ (show z ∈ R.seg ∩ modelCurve from ⟨hzR, hzS⟩)
      exact this
    rwa [← hzw] at hsubw
  obtain ⟨tP, hltP, hintP⟩ := spoke_subpiece_interior hN
    (meshGraph_edge_nondeg hN hfresh hP) (spoke_of P hP hendP hnotP) hendP
  obtain ⟨tQ, hltQ, hintQ⟩ := spoke_subpiece_interior hN
    (meshGraph_edge_nondeg hN hfresh hQ) (spoke_of Q hQ hendQ hnotQ) hendQ
  by_contra hne
  set s : ℝ := (max tP tQ + 1) / 2 with hs
  have hs1 : s < 1 := by
    rw [hs]
    rcases max_cases tP tQ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hsP : tP < s := by
    rw [hs]; have : tP ≤ max tP tQ := le_max_left _ _
    have : max tP tQ < 1 := max_lt hltP hltQ
    linarith [le_max_left tP tQ]
  have hsQ : tQ < s := by
    rw [hs]; have : max tP tQ < 1 := max_lt hltP hltQ
    linarith [le_max_right tP tQ]
  refine overlayPieces_disjoint_interiors (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors) hP hQ hne
    (x := s • z) ?_ ?_
  · rw [hintP]; exact ⟨s, ⟨hsP, hs1⟩, rfl⟩
  · rw [hintQ]; exact ⟨s, ⟨hsQ, hs1⟩, rfl⟩
theorem unique_inner_edge_at_fresh {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    ∃! P : Piece, P ∈ E(meshGraph N fresh anchors) ∧ (z = P.1 ∨ z = P.2) ∧
      ¬ P.seg ⊆ modelCurve := by
  obtain ⟨P, hP, hend, hnot, -⟩ := exists_inner_edge_at_fresh hN hfresh anchors hz
  exact ⟨P, ⟨hP, hend, hnot⟩, fun Q hQ =>
    inner_edge_at_fresh_unique hN hfresh hz hQ.1 hQ.2.1 hQ.2.2 hP hend hnot⟩
theorem continuous_supNorm : Continuous Plane.supNorm :=
  (continuous_abs.comp (Plane.continuous_coord 0)).max
    (continuous_abs.comp (Plane.continuous_coord 1))
theorem supNorm_sub_le (x y : Plane) :
    Plane.supNorm (x - y) ≤ Plane.supNorm x + Plane.supNorm y := by
  have h := Plane.supDist_triangle x 0 y
  rw [Plane.supDist_zero, Plane.supDist_comm 0 y, Plane.supDist_zero] at h
  exact h
theorem dist_le_sqrt_two_mul_supNorm (x y : Plane) :
    dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := by
  rw [dist_eq_norm]; exact Plane.norm_le_sqrt_two_mul_supNorm _
public def FreshDense (fresh : List Plane) (δ : ℝ) : Prop :=
  ∀ A : Set Plane, A ⊆ modelCurve \ {x | x ∈ fresh} → IsPreconnected A →
    ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ δ / 2
theorem ringSet_subset_cover {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {r : ℝ}
    (hr : r ∈ meshRadii N) : ringSet r ⊆ cover (meshSegments N fresh) := by
  rw [cover_meshSegments hN]
  exact fun x hx => mem_union_left _ (mem_iUnion₂.2 ⟨r, hr, hx⟩)
theorem spokePiece_seg_subset_cover {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {z : Plane}
    (hz : z ∈ fresh) : (spokePiece N z).seg ⊆ cover (meshSegments N fresh) := by
  rw [cover_meshSegments hN]
  exact fun x hx => mem_union_right _ (mem_iUnion₂.2 ⟨z, hz, hx⟩)
theorem radial_diam_bound {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane} {δ : ℝ}
    (hNδ : 2 * Real.sqrt 2 ≤ δ * N) (hdense : FreshDense fresh δ)
    {F : Set Plane} (hconn : IsPreconnected F)
    (hdisj : ∀ x ∈ F, x ∉ cover (meshSegments N fresh))
    {base : Plane} (hb : base ∈ F) (hbase : Plane.supNorm base < 1) :
    (∀ x ∈ F, Plane.supNorm x < 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ δ / 2 + Real.sqrt 2 / N := by
  have hNR0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hring : ∀ r ∈ meshRadii N, ∀ x ∈ F, Plane.supNorm x ≠ r := fun r hr x hx he =>
    hdisj x hx (ringSet_subset_cover hN hr he)
  have himg : IsPreconnected (Plane.supNorm '' F) :=
    hconn.image _ continuous_supNorm.continuousOn
  set c : ℝ := Plane.supNorm base with hc
  have hc0 : 0 ≤ c := Plane.supNorm_nonneg _
  have hcN : 0 ≤ c * (N : ℝ) := mul_nonneg hc0 hNR0.le
  set k : ℕ := ⌊c * (N : ℝ)⌋₊ with hk
  have hkle : (k : ℝ) ≤ c * N := Nat.floor_le hcN
  have hklt : c * (N : ℝ) < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N := by
    rw [hk, Nat.floor_lt hcN]
    calc c * (N : ℝ) < 1 * N := by exact mul_lt_mul_of_pos_right hbase hNR0
      _ = N := one_mul _
  set a : ℝ := (k : ℝ) / N with ha
  set b : ℝ := ((k : ℝ) + 1) / N with hbdef
  have hac : a ≤ c := by rw [ha, div_le_iff₀ hNR0]; exact hkle
  have hcb : c < b := by rw [hbdef, lt_div_iff₀ hNR0]; exact hklt
  have hbmem : b ∈ meshRadii N := mem_meshRadii.2 ⟨k, hkN, rfl⟩
  have hb1 : b ≤ 1 := meshRadii_le_one hN hbmem
  have hba : b - a = 1 / (N : ℝ) := by rw [ha, hbdef, div_sub_div_same]; ring_nf
  have hup : ∀ x ∈ F, Plane.supNorm x < b := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hyb⟩ :=
      himg.Icc_subset ⟨base, hb, rfl⟩ ⟨x, hx, rfl⟩ (mem_Icc.2 ⟨hcb.le, hcon⟩)
    exact hring b hbmem y hy hyb
  have hlow : ∀ x ∈ F, a ≤ Plane.supNorm x := by
    intro x hx
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · rw [ha, hk0]; simpa using Plane.supNorm_nonneg x
    · have hamem : a ∈ meshRadii N := by
        refine mem_meshRadii.2 ⟨k - 1, by omega, ?_⟩
        rw [ha]
        congr 1
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      have hac' : a < c := lt_of_le_of_ne hac fun he => hring a hamem base hb he.symm
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy, hya⟩ :=
        himg.Icc_subset ⟨x, hx, rfl⟩ ⟨base, hb, rfl⟩ (mem_Icc.2 ⟨hcon.le, hac'.le⟩)
      exact hring a hamem y hy hya
  refine ⟨fun x hx => lt_of_lt_of_le (hup x hx) hb1, ?_⟩
  have hthin : Real.sqrt 2 / (N : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hNR0 two_pos]
    linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  ·
    have hsmall : ∀ x ∈ F, Plane.supNorm x < 1 / (N : ℝ) := by
      intro x hx
      have := hup x hx
      rwa [hbdef, hk0, Nat.cast_zero, zero_add] at this
    intro x hx y hy
    calc dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := dist_le_sqrt_two_mul_supNorm x y
      _ ≤ Real.sqrt 2 * (Plane.supNorm x + Plane.supNorm y) :=
          mul_le_mul_of_nonneg_left (supNorm_sub_le x y) hsqrt.le
      _ ≤ Real.sqrt 2 * (1 / (N : ℝ) + 1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hsmall x hx).le (hsmall y hy).le) hsqrt.le
      _ = Real.sqrt 2 / N + Real.sqrt 2 / N := by ring
      _ ≤ δ / 2 + Real.sqrt 2 / N := by linarith
  ·
    have hainv : (N : ℝ)⁻¹ ≤ a := by
      rw [ha, inv_eq_one_div, div_le_div_iff_of_pos_right hNR0]
      exact_mod_cast hk1
    have hapos : 0 < a := lt_of_lt_of_le (by positivity) hainv
    have hpos : ∀ x ∈ F, 0 < Plane.supNorm x := fun x hx => lt_of_lt_of_le hapos (hlow x hx)
    set g : Plane → Plane := fun x => (Plane.supNorm x)⁻¹ • x with hg
    have hrecov : ∀ x ∈ F, Plane.supNorm x • g x = x := by
      intro x hx
      rw [hg]
      simp only [smul_smul]
      rw [mul_inv_cancel₀ (ne_of_gt (hpos x hx)), one_smul]
    have hgS : ∀ x ∈ F, g x ∈ modelCurve := by
      intro x hx
      change Plane.supNorm ((Plane.supNorm x)⁻¹ • x) = 1
      rw [Plane.supNorm_smul, abs_of_nonneg (inv_nonneg.2 (Plane.supNorm_nonneg x))]
      exact inv_mul_cancel₀ (ne_of_gt (hpos x hx))
    have hgcont : ContinuousOn g F :=
      ContinuousOn.smul (continuous_supNorm.continuousOn.inv₀ fun x hx => ne_of_gt (hpos x hx))
        continuousOn_id
    have hgavoid : ∀ x ∈ F, g x ∈ modelCurve \ {w : Plane | w ∈ fresh} := by
      intro x hx
      refine ⟨hgS x hx, fun hmem => hdisj x hx ?_⟩
      refine spokePiece_seg_subset_cover hN hmem ?_
      rw [spokePiece_seg hN]
      exact ⟨Plane.supNorm x, ⟨le_trans hainv (hlow x hx),
        le_trans (hup x hx).le hb1⟩, hrecov x hx⟩
    have hgdist : ∀ x ∈ F, ∀ y ∈ F, dist (g x) (g y) ≤ δ / 2 := fun x hx y hy =>
      hdense (g '' F) (by rintro _ ⟨w, hw, rfl⟩; exact hgavoid w hw) (hconn.image g hgcont)
        (g x) ⟨x, hx, rfl⟩ (g y) ⟨y, hy, rfl⟩
    intro x hx y hy
    have hsplit : x - y = Plane.supNorm x • (g x - g y)
        + (Plane.supNorm x - Plane.supNorm y) • g y := by
      rw [smul_sub, sub_smul, hrecov x hx, hrecov y hy]
      abel
    have hnormy : ‖g y‖ ≤ Real.sqrt 2 := by
      have := Plane.norm_le_sqrt_two_mul_supNorm (g y)
      rwa [show Plane.supNorm (g y) = 1 from hgS y hy, mul_one] at this
    have hts : |Plane.supNorm x - Plane.supNorm y| ≤ 1 / (N : ℝ) := by
      rw [← hba]
      exact abs_le.2 ⟨by linarith [hlow x hx, hup y hy], by linarith [hup x hx, hlow y hy]⟩
    have hx1 : Plane.supNorm x ≤ 1 := le_of_lt (lt_of_lt_of_le (hup x hx) hb1)
    calc dist x y = ‖Plane.supNorm x • (g x - g y)
          + (Plane.supNorm x - Plane.supNorm y) • g y‖ := by rw [dist_eq_norm, hsplit]
      _ ≤ ‖Plane.supNorm x • (g x - g y)‖
          + ‖(Plane.supNorm x - Plane.supNorm y) • g y‖ := norm_add_le _ _
      _ = Plane.supNorm x * ‖g x - g y‖
          + |Plane.supNorm x - Plane.supNorm y| * ‖g y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Plane.supNorm_nonneg x)]
      _ ≤ 1 * (δ / 2) + 1 / (N : ℝ) * Real.sqrt 2 := by
          refine add_le_add (mul_le_mul hx1 ?_ (norm_nonneg _) zero_le_one)
            (mul_le_mul hts hnormy (norm_nonneg _) (by positivity))
          rw [← dist_eq_norm]
          exact hgdist x hx y hy
      _ = δ / 2 + Real.sqrt 2 / N := by ring
theorem cover_meshSegments_subset {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) :
    cover (meshSegments N fresh) ⊆ Plane.closedSquare 0 1 := by
  intro x hx
  obtain ⟨P, hP, hxP⟩ := mem_cover_iff.1 hx
  exact meshSegments_subset_closedSquare hN hfresh hP hxP
theorem meshGraph_face_small {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {δ : ℝ} (hδ : 0 < δ)
    (hNδ : 2 * Real.sqrt 2 < δ * N) (hdense : FreshDense fresh δ) {base : Plane}
    (hbase : base ∈ Graph.exterior (meshGraph N fresh anchors) segmentDrawing)
    (hbdd : Bornology.IsBounded (Graph.face (meshGraph N fresh anchors) segmentDrawing base)) :
    Graph.face (meshGraph N fresh anchors) segmentDrawing base ⊆ Plane.openSquare 0 1 ∧
      Metric.diam (Graph.face (meshGraph N fresh anchors) segmentDrawing base) < δ := by
  have hNR0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  set F := Graph.face (meshGraph N fresh anchors) segmentDrawing base with hF
  have hpt : Graph.pointSet (meshGraph N fresh anchors) segmentDrawing
      = cover (meshSegments N fresh) := meshGraph_pointSet N fresh anchors
  have hsq : Graph.pointSet (meshGraph N fresh anchors) segmentDrawing
      ⊆ Plane.closedSquare 0 1 := by rw [hpt]; exact cover_meshSegments_subset hN hfresh
  have hbM : base ∉ cover (meshSegments N fresh) := by rw [← hpt]; exact hbase
  have hb1 : Plane.supNorm base < 1 := by
    rcases lt_trichotomy (Plane.supNorm base) 1 with h | h | h
    · exact h
    · exact absurd (ringSet_subset_cover hN (one_mem_meshRadii hN) h) hbM
    · exfalso
      have hmem : base ∈ Plane.beyondSquare 1 := by
        rw [Plane.beyondSquare_eq_compl]
        exact fun hc => absurd (mem_closedSquare_zero_one.1 hc) (not_le.2 h)
      exact Graph.not_isBounded_beyondSquare 1
        (hbdd.subset (Graph.beyondSquare_subset_face hsq hmem))
  have hdisj : ∀ x ∈ F, x ∉ cover (meshSegments N fresh) := by
    intro x hx
    have := Graph.face_subset_exterior _ _ _ hx
    rwa [Graph.exterior, hpt, mem_compl_iff] at this
  obtain ⟨hin, hdist⟩ := radial_diam_bound hN hNδ.le hdense
    (Graph.isConnected_face hbase).isPreconnected hdisj (Graph.mem_face hbase) hb1
  refine ⟨fun x hx => mem_openSquare_zero_one.2 (hin x hx), ?_⟩
  have hthin : Real.sqrt 2 / (N : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ hNR0 two_pos]; linarith
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (by positivity) hdist) ?_
  linarith
public noncomputable def halfSpoke (N : ℕ) (z : Plane) : Set Plane :=
  (fun t : ℝ => t • z) '' Ico ((N : ℝ)⁻¹) 1
theorem isConnected_halfSpoke {N : ℕ} (hN : 2 ≤ N) (z : Plane) :
    IsConnected (halfSpoke N z) :=
  (isConnected_Ico (inv_cast_lt_one hN)).image _
    (Continuous.continuousOn (continuous_id.smul continuous_const))
theorem halfSpoke_subset {N : ℕ} (hN : 2 ≤ N) (z : Plane) :
    halfSpoke N z ⊆ (spokePiece N z).seg := by
  rw [halfSpoke, spokePiece_seg hN]
  exact Set.image_mono Ico_subset_Icc_self
theorem halfSpoke_disjoint_modelCurve {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve) :
    ∀ x ∈ halfSpoke N z, x ∉ modelCurve := by
  rintro _ ⟨t, ht, rfl⟩ hmem
  have h0 : (0 : ℝ) ≤ t := le_trans (inv_cast_pos hN).le ht.1
  have : t = 1 := by
    have hval := supNorm_smul_of_mem_modelCurve h0 hz
    rw [show Plane.supNorm (t • z) = 1 from hmem] at hval
    exact hval.symm
  exact absurd this (ne_of_lt ht.2)
theorem smul_mem_halfSpoke {N : ℕ} {t : ℝ} (ht : (N : ℝ)⁻¹ ≤ t) (ht1 : t < 1) (z : Plane) :
    t • z ∈ halfSpoke N z := ⟨t, ⟨ht, ht1⟩, rfl⟩
theorem isConnected_ringSet {r : ℝ} (hr : 0 ≤ r) : IsConnected (ringSet r) := by
  have hseg : ∀ u v : Plane, IsConnected (segment ℝ u v) := fun u v =>
    (convex_segment u v).isConnected ⟨u, left_mem_segment ℝ _ _⟩
  rw [← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, union_empty]
  have hCD : IsConnected (segment ℝ (Plane.mk (-r) (-r)) (Plane.mk r (-r))
      ∪ segment ℝ (Plane.mk r (-r)) (Plane.mk r r)) :=
    (hseg _ _).union ⟨Plane.mk r (-r), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩ (hseg _ _)
  have hBCD := (hseg (Plane.mk (-r) r) (Plane.mk (-r) (-r))).union
    ⟨Plane.mk (-r) (-r), right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩ hCD
  exact (hseg (Plane.mk r r) (Plane.mk (-r) r)).union
    ⟨Plane.mk (-r) r, right_mem_segment ℝ _ _, Or.inl (left_mem_segment ℝ _ _)⟩ hBCD
theorem isConnected_cover_diff_modelCurve {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {z₀ : Plane} (hz₀ : z₀ ∈ fresh) :
    IsConnected (cover (meshSegments N fresh) \ modelCurve) := by
  have hinvpos := inv_cast_pos hN
  have hinvlt := inv_cast_lt_one hN
  set p : Plane := ((N : ℝ)⁻¹) • z₀ with hp
  have hpring : p ∈ ringSet ((N : ℝ)⁻¹) :=
    supNorm_smul_of_mem_modelCurve hinvpos.le (hfresh z₀ hz₀)
  have hphalf : p ∈ halfSpoke N z₀ := smul_mem_halfSpoke le_rfl hinvlt z₀
  have hinvmem : ((N : ℝ)⁻¹) ∈ meshRadii N := inv_mem_meshRadii hN
  have hringsub : ∀ r ∈ meshRadii N, r ≠ 1 →
      ringSet r ⊆ cover (meshSegments N fresh) \ modelCurve := by
    intro r hr hr1 x hx
    exact ⟨ringSet_subset_cover hN hr hx, fun hc => hr1 (hx.symm.trans hc)⟩
  have hhalfsub : ∀ z ∈ fresh, halfSpoke N z ⊆ cover (meshSegments N fresh) \ modelCurve := by
    intro z hz x hx
    exact ⟨spokePiece_seg_subset_cover hN hz (halfSpoke_subset hN z hx),
      halfSpoke_disjoint_modelCurve hN (hfresh z hz) x hx⟩
  refine ⟨⟨p, hhalfsub z₀ hz₀ hphalf⟩, isPreconnected_of_forall p ?_⟩
  intro y hy
  obtain ⟨hyM, hyS⟩ := hy
  rw [cover_meshSegments hN] at hyM
  rcases hyM with hyr | hyz
  ·
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hyr
    have hr1 : r ≠ 1 := fun h => hyS (by rw [← ringSet_one, ← h]; exact hyr)
    have hrpos : 0 < r := meshRadii_pos hN hr
    have hrlt : r < 1 := lt_of_le_of_ne (meshRadii_le_one hN hr) hr1
    have hrinv : ((N : ℝ)⁻¹) ≤ r := by
      obtain ⟨j, hj, rfl⟩ := mem_meshRadii.1 hr
      have hNR0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
      rw [inv_eq_one_div, div_le_div_iff_of_pos_right hNR0]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨ringSet r ∪ halfSpoke N z₀, union_subset (hringsub r hr hr1) (hhalfsub z₀ hz₀),
      Or.inr hphalf, Or.inl hyr, ?_⟩
    exact ((isConnected_ringSet hrpos.le).union
      ⟨r • z₀, supNorm_smul_of_mem_modelCurve hrpos.le (hfresh z₀ hz₀),
        smul_mem_halfSpoke hrinv hrlt z₀⟩ (isConnected_halfSpoke hN z₀)).isPreconnected
  ·
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyz
    rw [spokePiece_seg hN] at hyz
    obtain ⟨t, ht, rfl⟩ := hyz
    have h0 : (0 : ℝ) ≤ t := le_trans hinvpos.le ht.1
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hyS (by
      rw [← ringSet_one]
      exact (supNorm_smul_of_mem_modelCurve h0 (hfresh z hz)).trans h)
    refine ⟨halfSpoke N z ∪ ringSet ((N : ℝ)⁻¹),
      union_subset (hhalfsub z hz) (hringsub _ hinvmem (ne_of_lt hinvlt)),
      Or.inr hpring, Or.inl (smul_mem_halfSpoke ht.1 ht1 z), ?_⟩
    exact ((isConnected_halfSpoke hN z).union
      ⟨((N : ℝ)⁻¹) • z, smul_mem_halfSpoke le_rfl hinvlt z,
        supNorm_smul_of_mem_modelCurve hinvpos.le (hfresh z hz)⟩
      (isConnected_ringSet hinvpos.le)).isPreconnected
public noncomputable def meshCount (δ : ℝ) : ℕ := max 2 (⌈2 * Real.sqrt 2 / δ⌉₊ + 1)
theorem two_le_meshCount (δ : ℝ) : 2 ≤ meshCount δ := le_max_left _ _
theorem meshCount_spec {δ : ℝ} (hδ : 0 < δ) : 2 * Real.sqrt 2 < δ * meshCount δ := by
  have h1 : 2 * Real.sqrt 2 / δ < (meshCount δ : ℝ) := by
    calc 2 * Real.sqrt 2 / δ ≤ (⌈2 * Real.sqrt 2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈2 * Real.sqrt 2 / δ⌉₊ : ℝ) + 1 := by linarith
      _ ≤ (meshCount δ : ℝ) := by exact_mod_cast le_max_right 2 (⌈2 * Real.sqrt 2 / δ⌉₊ + 1)
  rw [div_lt_iff₀ hδ] at h1
  linarith
public noncomputable def squareMesh (δ : ℝ) (fresh anchors : List Plane) : Graph Plane Piece :=
  meshGraph (meshCount δ) fresh anchors
public instance squareMesh_finite (δ : ℝ) (fresh anchors : List Plane) :
    Graph.Finite (squareMesh δ fresh anchors) := meshGraph_finite _ _ _
theorem squareMesh_isDrawing {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane) :
    Graph.IsDrawing (squareMesh δ fresh anchors) segmentDrawing :=
  meshGraph_isDrawing (two_le_meshCount δ) hfresh anchors
theorem squareMesh_pointSet (δ : ℝ) (fresh anchors : List Plane) :
    Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing
      = cover (meshSegments (meshCount δ) fresh) :=
  meshGraph_pointSet _ _ _
theorem modelCurve_subset_squareMesh_pointSet (δ : ℝ) (fresh anchors : List Plane) :
    modelCurve ⊆ Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing := by
  rw [squareMesh_pointSet, ← ringSet_one]
  exact ringSet_subset_cover (two_le_meshCount δ) (one_mem_meshRadii (two_le_meshCount δ))
theorem squareMesh_pointSet_subset {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane) :
    Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing ⊆ Plane.closedSquare 0 1 := by
  rw [squareMesh_pointSet]
  exact cover_meshSegments_subset (two_le_meshCount δ) hfresh
theorem squareMesh_face_small {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {δ : ℝ} (hδ : 0 < δ) (hdense : FreshDense fresh δ) {anchors : List Plane} {base : Plane}
    (hbase : base ∈ Graph.exterior (squareMesh δ fresh anchors) segmentDrawing)
    (hbdd : Bornology.IsBounded (Graph.face (squareMesh δ fresh anchors) segmentDrawing base)) :
    Graph.face (squareMesh δ fresh anchors) segmentDrawing base ⊆ Plane.openSquare 0 1 ∧
      Metric.diam (Graph.face (squareMesh δ fresh anchors) segmentDrawing base) < δ :=
  meshGraph_face_small (two_le_meshCount δ) hfresh hδ (meshCount_spec hδ) hdense hbase hbdd
theorem squareMesh_anchor_mem_vertexSet (δ : ℝ) {fresh anchors : List Plane} {p : Plane}
    (hp : p ∈ anchors) (hpS : p ∈ modelCurve) : p ∈ V(squareMesh δ fresh anchors) :=
  anchor_mem_vertexSet (two_le_meshCount δ) hp hpS
theorem squareMesh_cover_outerEdges (δ : ℝ) (fresh anchors : List Plane) :
    ⋃ P ∈ outerEdges (meshCount δ) fresh anchors, P.seg = modelCurve :=
  cover_outerEdges (two_le_meshCount δ) fresh anchors
theorem squareMesh_inner_edge_at_fresh {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) {anchors : List Plane} {P : Piece}
    (hP : P ∈ E(squareMesh δ fresh anchors)) (hmeet : (P.seg ∩ modelCurve).Nonempty)
    (hnot : ¬ P.seg ⊆ modelCurve) :
    ∃ z ∈ fresh, P.seg ∩ modelCurve = {z} ∧ (z = P.1 ∨ z = P.2) ∧
      P.seg ⊆ (spokePiece (meshCount δ) z).seg :=
  meshGraph_inner_edge_at_fresh (two_le_meshCount δ) hfresh hP hmeet hnot
theorem squareMesh_unique_inner_edge {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) {z : Plane}
    (hz : z ∈ fresh) :
    ∃! P : Piece, P ∈ E(squareMesh δ fresh anchors) ∧ (z = P.1 ∨ z = P.2) ∧
      ¬ P.seg ⊆ modelCurve :=
  unique_inner_edge_at_fresh (two_le_meshCount δ) hfresh anchors hz
theorem squareMesh_isConnected_diff {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) {z₀ : Plane}
    (hz₀ : z₀ ∈ fresh) :
    IsConnected
      (Graph.pointSet (squareMesh δ fresh anchors) segmentDrawing \ modelCurve) := by
  rw [squareMesh_pointSet]
  exact isConnected_cover_diff_modelCurve (two_le_meshCount δ) hfresh hz₀
end Schoenflies
end


-- === MOD: Schoenflies.SquareMeshConnected ===
section
open Metric Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G : Graph α β}
theorem isTwoConnected_of_quad {e₁ e₂ e₃ e₄ : β} {a b c d : α}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ b c) (h₃ : G.IsLink e₃ c d) (h₄ : G.IsLink e₄ d a)
    (hV : ∀ v ∈ V(G), v = a ∨ v = b ∨ v = c ∨ v = d)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    G.IsTwoConnected := by
  have dl : ∀ {f : β} {u v x : α}, G.IsLink f u v → u ≠ x → v ≠ x →
      (G.deleteVerts {x}).IsLink f u v := by
    intro f u v x h hu hv
    exact (deleteVerts_isLink _ _).2 ⟨h, by simpa using hu, by simpa using hv⟩
  have main : ∀ (x p q r : α) (f g : β), G.IsLink f p q → G.IsLink g q r →
      p ≠ x → q ≠ x → r ≠ x → (∀ v ∈ V(G), v = x ∨ v = p ∨ v = q ∨ v = r) →
      (G.deleteVerts {x}).Connected := by
    intro x p q r f g hf hg hp hq hr hcov
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne hf.right_mem hq) ?_
    intro v hv
    obtain ⟨hvG, hvx⟩ := mem_deleteVerts_singleton.1 hv
    rcases hcov v hvG with rfl | rfl | rfl | rfl
    · exact absurd rfl hvx
    · exact (Reaches.of_isLink (dl hf hp hq)).symm
    · exact Reaches.refl (mem_deleteVerts_singleton_of_ne hf.right_mem hq)
    · exact Reaches.of_isLink (dl hg hq hr)
  refine ⟨⟨a, h₁.left_mem, b, h₁.right_mem, c, h₂.right_mem, hab, hac, hbc⟩, ?_, ?_⟩
  · refine Connected.of_hub h₁.left_mem fun v hv ↦ ?_
    rcases hV v hv with rfl | rfl | rfl | rfl
    · exact Reaches.refl h₁.left_mem
    · exact Reaches.of_isLink h₁
    · exact (Reaches.of_isLink h₁).trans (Reaches.of_isLink h₂)
    · exact (Reaches.of_isLink h₄).symm
  · intro x _
    rcases em (x = a) with rfl | hxa
    · exact main x b c d e₂ e₃ h₂ h₃ (Ne.symm hab) (Ne.symm hac) hda
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    rcases em (x = b) with rfl | hxb
    · exact main x c d a e₃ e₄ h₃ h₄ (Ne.symm hbc) (Ne.symm hbd) hab
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    rcases em (x = c) with rfl | hxc
    · exact main x d a b e₄ e₁ h₄ h₁ (Ne.symm hcd) hac hbc
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    rcases em (x = d) with rfl | hxd
    · exact main x a b c e₁ e₂ h₁ h₂ (Ne.symm hda) hbd hcd
        fun v hv ↦ by rcases hV v hv with h | h | h | h <;> tauto
    ·
      refine Connected.deleteVerts_singleton_of_notMem ?_ fun hx ↦ ?_
      · refine Connected.of_hub h₁.left_mem fun v hv ↦ ?_
        rcases hV v hv with rfl | rfl | rfl | rfl
        · exact Reaches.refl h₁.left_mem
        · exact Reaches.of_isLink h₁
        · exact (Reaches.of_isLink h₁).trans (Reaches.of_isLink h₂)
        · exact (Reaches.of_isLink h₄).symm
      · rcases hV x hx with rfl | rfl | rfl | rfl
        exacts [hxa rfl, hxb rfl, hxc rfl, hxd rfl]
public def attachUnion (K : Graph α β) (Γ : ℕ → Graph α β) : ℕ → Graph α β
  | 0 => K
  | (m + 1) => (attachUnion K Γ m).union (Γ m)
@[simp] theorem attachUnion_zero (K : Graph α β) (Γ : ℕ → Graph α β) :
    attachUnion K Γ 0 = K := rfl
@[simp] theorem attachUnion_succ (K : Graph α β) (Γ : ℕ → Graph α β) (m : ℕ) :
    attachUnion K Γ (m + 1) = (attachUnion K Γ m).union (Γ m) := rfl
theorem le_attachUnion (K : Graph α β) (Γ : ℕ → Graph α β) (m : ℕ) :
    K ≤ attachUnion K Γ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (left_le_union _ _)
theorem attachUnion_le {K : Graph α β} {Γ : ℕ → Graph α β} {m : ℕ} (hK : K ≤ G)
    (hΓ : ∀ q, q < m → Γ q ≤ G) : attachUnion K Γ m ≤ G := by
  induction m with
  | zero => exact hK
  | succ m ih => exact union_le (ih fun q hq => hΓ q (by omega)) (hΓ m (by omega))
theorem piece_le_attachUnion {K : Graph α β} {Γ : ℕ → Graph α β} {m q : ℕ} (hK : K ≤ G)
    (hΓ : ∀ r, r < m → Γ r ≤ G) (hq : q < m) : Γ q ≤ attachUnion K Γ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl
    · exact (ih (fun r hr => hΓ r (by omega)) h).trans (left_le_union _ _)
    · exact (Compatible.of_le_le (attachUnion_le hK fun r hr => hΓ r (by omega))
        (hΓ q (by omega))).right_le_union
theorem IsTwoConnected.attach_cycles {K : Graph α β} {Γ : ℕ → Graph α β} {m : ℕ}
    (hK : K.IsTwoConnected) (hKG : K ≤ G) (hΓG : ∀ q, q < m → Γ q ≤ G)
    (hΓ : ∀ q, q < m → (Γ q).IsTwoConnected)
    (hmeet : ∀ q, q < m → ∃ a b : α, a ≠ b ∧ a ∈ V(K) ∧ a ∈ V(Γ q) ∧ b ∈ V(K) ∧ b ∈ V(Γ q)) :
    (attachUnion K Γ m).IsTwoConnected := by
  induction m with
  | zero => exact hK
  | succ m ih =>
    obtain ⟨a, b, hab, haK, haΓ, hbK, hbΓ⟩ := hmeet m (by omega)
    have hih := ih (fun q hq => hΓG q (by omega)) (fun q hq => hΓ q (by omega))
      fun q hq => hmeet q (by omega)
    have hcompat : (attachUnion K Γ m).Compatible (Γ m) :=
      Compatible.of_le_le (attachUnion_le hKG fun q hq => hΓG q (by omega)) (hΓG m (by omega))
    exact hih.union hcompat (hΓ m (by omega)) hab ((le_attachUnion K Γ m).vertexSet_mono haK)
      haΓ ((le_attachUnion K Γ m).vertexSet_mono hbK) hbΓ
theorem isPath_range' {p : ℕ → α} {q : ℕ → β} :
    ∀ (k s : ℕ), (∀ i, s ≤ i → i < s + k → G.IsLink (q i) (p i) (p (i + 1))) →
      (∀ i j, s ≤ i → i ≤ s + k → s ≤ j → j ≤ s + k → p i = p j → i = j) →
      p (s + k) ∈ V(G) → G.IsPath (p s) ((List.range' s k).map q) (p (s + k)) := by
  intro k
  induction k with
  | zero => exact fun s _ _ hmem => IsPath.nil hmem
  | succ k ih =>
    intro s hlink hinj hmem
    have hstep : G.IsLink (q s) (p s) (p (s + 1)) := hlink s le_rfl (by omega)
    have htail : G.IsPath (p (s + 1)) ((List.range' (s + 1) k).map q) (p (s + 1 + k)) :=
      ih (s + 1) (fun i h1 h2 => hlink i (by omega) (by omega))
        (fun i j h1 h2 h3 h4 h => hinj i j (by omega) (by omega) (by omega) (by omega) h)
        (by rw [show s + 1 + k = s + (k + 1) by omega]; exact hmem)
    have hfresh : p s ∉ G.walkVertices (p (s + 1)) ((List.range' (s + 1) k).map q) := by
      intro hmemw
      rcases mem_walkVertices_iff.1 hmemw with h | hcov
      · exact absurd (hinj s (s + 1) le_rfl (by omega) (by omega) (by omega) h) (by omega)
      · obtain ⟨-, ⟨i, hi, rfl⟩, hinc⟩ :
            ∃ e, (∃ i ∈ List.range' (s + 1) k, q i = e) ∧ G.Inc e (p s) := by
          obtain ⟨e, he, hinc⟩ := hcov
          exact ⟨e, List.mem_map.1 he, hinc⟩
        rw [List.mem_range'_1] at hi
        rcases hinc.eq_or_eq_of_isLink (hlink i (by omega) (by omega)) with h | h
        · exact absurd (hinj s i le_rfl (by omega) (by omega) (by omega) h) (by omega)
        · exact absurd (hinj s (i + 1) le_rfl (by omega) (by omega) (by omega) h) (by omega)
    rw [List.range'_succ, List.map_cons, show s + (k + 1) = s + 1 + k by omega]
    exact IsPath.cons hstep htail hfresh
end Graph
namespace Schoenflies
public def pieceListGraph (edges : List Piece) : Graph Plane Piece where
  vertexSet := endSet edges
  IsLink P x y := P ∈ edges ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1))
  edgeSet := {P | P ∈ edges}
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro P x y v w ⟨-, hxy⟩ ⟨-, hvw⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro P
    simp only [Set.mem_setOf_eq]
    exact ⟨fun hP => ⟨P.1, P.2, hP, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hP, _⟩ => hP⟩
  left_mem_of_isLink := by
    rintro P x y ⟨hP, h⟩
    exact ⟨P, hP, by tauto⟩
@[simp] theorem pieceListGraph_vertexSet (l : List Piece) : V(pieceListGraph l) = endSet l := rfl
@[simp] theorem pieceListGraph_mem_edgeSet {l : List Piece} {P : Piece} :
    P ∈ E(pieceListGraph l) ↔ P ∈ l := Iff.rfl
@[simp] theorem pieceListGraph_isLink {l : List Piece} {P : Piece} {x y : Plane} :
    (pieceListGraph l).IsLink P x y ↔
      P ∈ l ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := Iff.rfl
theorem pieceListGraph_mem_vertexSet {l : List Piece} {v : Plane} :
    v ∈ V(pieceListGraph l) ↔ ∃ P ∈ l, v = P.1 ∨ v = P.2 := Iff.rfl
theorem pieceListGraph_isLink_self {l : List Piece} {P : Piece} (h : P ∈ l) :
    (pieceListGraph l).IsLink P P.1 P.2 := ⟨h, Or.inl ⟨rfl, rfl⟩⟩
theorem mem_vertexSet_pieceListGraph_left {l : List Piece} {P : Piece} (h : P ∈ l) :
    P.1 ∈ V(pieceListGraph l) := ⟨P, h, Or.inl rfl⟩
theorem mem_vertexSet_pieceListGraph_right {l : List Piece} {P : Piece} (h : P ∈ l) :
    P.2 ∈ V(pieceListGraph l) := ⟨P, h, Or.inr rfl⟩
theorem pieceListGraph_inc {l : List Piece} {P : Piece} {v : Plane} (hP : P ∈ l)
    (h : v = P.1 ∨ v = P.2) : (pieceListGraph l).Inc P v := by
  rcases h with rfl | rfl
  · exact ⟨P.2, hP, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨P.1, hP, Or.inr ⟨rfl, rfl⟩⟩
theorem plane_eq_of_coords {z w : Plane} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext k
  fin_cases k
  exacts [h0, h1]
theorem endSet_append (l l' : List Piece) : endSet (l ++ l') = endSet l ∪ endSet l' := by
  ext v
  simp only [endSet, Set.mem_setOf_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨P, hP | hP, h⟩
    exacts [Or.inl ⟨P, hP, h⟩, Or.inr ⟨P, hP, h⟩]
  · rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩)
    exacts [⟨P, Or.inl hP, h⟩, ⟨P, Or.inr hP, h⟩]
public instance pieceListGraph_finite (l : List Piece) : Graph.Finite (pieceListGraph l) where
  finite_vertexSet := finite_endSet l
  finite_edgeSet := l.finite_toSet
theorem pieceListGraph_pointSet (l : List Piece) :
    Graph.pointSet (pieceListGraph l) segmentDrawing = cover l := by
  ext z
  simp only [Graph.pointSet, Set.mem_union, Set.mem_iUnion, exists_prop, pieceListGraph_vertexSet,
    endSet, Set.mem_setOf_eq, pieceListGraph_mem_edgeSet, edgeArc_segmentDrawing, cover]
  constructor
  · rintro (⟨P, hP, hzP⟩ | ⟨P, hP, hzP⟩)
    · refine ⟨P, hP, ?_⟩
      rcases hzP with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · exact ⟨P, hP, hzP⟩
  · rintro ⟨P, hP, hzP⟩
    exact Or.inr ⟨P, hP, hzP⟩
theorem pieceListGraph_mono {l l' : List Piece} (h : l ⊆ l') :
    pieceListGraph l ≤ pieceListGraph l' where
  vertexSet_mono := by
    rintro v ⟨P, hP, hv⟩
    exact ⟨P, h hP, hv⟩
  isLink_mono := by
    rintro P x y ⟨hP, hxy⟩
    exact ⟨h hP, hxy⟩
theorem pieceListGraph_compatible (l l' : List Piece) :
    (pieceListGraph l).Compatible (pieceListGraph l') := by
  intro P hP hP' x y
  exact ⟨fun h => ⟨hP', h.2⟩, fun h => ⟨hP, h.2⟩⟩
theorem pieceListGraph_union (l l' : List Piece) :
    (pieceListGraph l).union (pieceListGraph l') = pieceListGraph (l ++ l') := by
  refine Graph.eq_of_le_of_subset_subset
    (Graph.union_le (pieceListGraph_mono (List.subset_append_left _ _))
      (pieceListGraph_mono (List.subset_append_right _ _))) ?_ ?_
  · rw [pieceListGraph_vertexSet, endSet_append, Graph.vertexSet_union]
    exact subset_rfl
  · rintro P hP
    rcases List.mem_append.1 hP with h | h
    exacts [Or.inl h, Or.inr h]
public def gridPt (xc yc : ℕ → ℝ) (i j : ℕ) : Plane := Plane.mk (xc i) (yc j)
public def gridHEdge (xc yc : ℕ → ℝ) (i j : ℕ) : Piece := (gridPt xc yc i j, gridPt xc yc (i + 1) j)
public def gridVEdge (xc yc : ℕ → ℝ) (i j : ℕ) : Piece := (gridPt xc yc i j, gridPt xc yc i (j + 1))
theorem gridPt_ne_of_fst {xc yc : ℕ → ℝ} {i i' j j' : ℕ} (h : xc i ≠ xc i') :
    gridPt xc yc i j ≠ gridPt xc yc i' j' := fun he => by
  have := congrArg (fun p : Plane => p 0) he
  simp only [gridPt, Plane.mk_zero] at this
  exact h this
theorem gridPt_ne_of_snd {xc yc : ℕ → ℝ} {i i' j j' : ℕ} (h : yc j ≠ yc j') :
    gridPt xc yc i j ≠ gridPt xc yc i' j' := fun he => by
  have := congrArg (fun p : Plane => p 1) he
  simp only [gridPt, Plane.mk_one] at this
  exact h this
public def cellEdges (xc yc : ℕ → ℝ) (i j : ℕ) : List Piece :=
  [gridHEdge xc yc i j, gridVEdge xc yc (i + 1) j, gridHEdge xc yc i (j + 1),
    gridVEdge xc yc i j]
public def stripEdges (xc yc : ℕ → ℝ) (i n : ℕ) : List Piece :=
  (List.range n).flatMap (cellEdges xc yc i)
public def gridEdges (xc yc : ℕ → ℝ) (m n : ℕ) : List Piece :=
  (List.range m).flatMap fun i => stripEdges xc yc i n
public def gridGraph (xc yc : ℕ → ℝ) (m n : ℕ) : Graph Plane Piece := pieceListGraph (gridEdges xc yc m n)
theorem stripEdges_succ (xc yc : ℕ → ℝ) (i n : ℕ) :
    stripEdges xc yc i (n + 1) = stripEdges xc yc i n ++ cellEdges xc yc i n := by
  rw [stripEdges, stripEdges, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem stripEdges_one (xc yc : ℕ → ℝ) (i : ℕ) :
    stripEdges xc yc i 1 = cellEdges xc yc i 0 := by
  rw [stripEdges_succ]; simp [stripEdges]
theorem cellEdges_subset_stripEdges {xc yc : ℕ → ℝ} {i j n : ℕ} (h : j < n) :
    cellEdges xc yc i j ⊆ stripEdges xc yc i n :=
  fun _ hP => List.mem_flatMap.2 ⟨j, List.mem_range.2 h, hP⟩
theorem gridEdges_succ (xc yc : ℕ → ℝ) (m n : ℕ) :
    gridEdges xc yc (m + 1) n = gridEdges xc yc m n ++ stripEdges xc yc m n := by
  rw [gridEdges, gridEdges, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem gridEdges_one (xc yc : ℕ → ℝ) (n : ℕ) :
    gridEdges xc yc 1 n = stripEdges xc yc 0 n := by
  rw [gridEdges_succ]; simp [gridEdges]
theorem stripEdges_subset_gridEdges {xc yc : ℕ → ℝ} {i m n : ℕ} (h : i < m) :
    stripEdges xc yc i n ⊆ gridEdges xc yc m n :=
  fun _ hP => List.mem_flatMap.2 ⟨i, List.mem_range.2 h, hP⟩
theorem cellGraph_isTwoConnected {xc yc : ℕ → ℝ} {i j : ℕ} (hx : xc i ≠ xc (i + 1))
    (hy : yc j ≠ yc (j + 1)) : (pieceListGraph (cellEdges xc yc i j)).IsTwoConnected := by
  have h₁ : gridHEdge xc yc i j ∈ cellEdges xc yc i j := by simp [cellEdges]
  have h₂ : gridVEdge xc yc (i + 1) j ∈ cellEdges xc yc i j := by simp [cellEdges]
  have h₃ : gridHEdge xc yc i (j + 1) ∈ cellEdges xc yc i j := by simp [cellEdges]
  have h₄ : gridVEdge xc yc i j ∈ cellEdges xc yc i j := by simp [cellEdges]
  refine Graph.isTwoConnected_of_quad (a := gridPt xc yc i j) (b := gridPt xc yc (i + 1) j)
    (c := gridPt xc yc (i + 1) (j + 1)) (d := gridPt xc yc i (j + 1))
    (pieceListGraph_isLink_self h₁) (pieceListGraph_isLink_self h₂)
    (pieceListGraph_isLink_self h₃).symm (pieceListGraph_isLink_self h₄).symm ?_
    (gridPt_ne_of_fst hx) (gridPt_ne_of_snd hy) (gridPt_ne_of_fst (Ne.symm hx))
    (gridPt_ne_of_snd (Ne.symm hy)) (gridPt_ne_of_fst hx) (gridPt_ne_of_fst (Ne.symm hx))
  rintro v ⟨P, hP, hv⟩
  simp only [cellEdges, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [gridHEdge, gridVEdge] <;> tauto
theorem stripGraph_isTwoConnected {xc yc : ℕ → ℝ} {i : ℕ} (hx : xc i ≠ xc (i + 1)) :
    ∀ k : ℕ, (∀ j ≤ k, yc j ≠ yc (j + 1)) →
      (pieceListGraph (stripEdges xc yc i (k + 1))).IsTwoConnected := by
  intro k
  induction k with
  | zero =>
    intro hy
    rw [stripEdges_one]
    exact cellGraph_isTwoConnected hx (hy 0 le_rfl)
  | succ k ih =>
    intro hy
    have hold : gridHEdge xc yc i (k + 1) ∈ stripEdges xc yc i (k + 1) :=
      cellEdges_subset_stripEdges (Nat.lt_succ_self k) (by simp [cellEdges])
    have hnew : gridHEdge xc yc i (k + 1) ∈ cellEdges xc yc i (k + 1) := by simp [cellEdges]
    rw [stripEdges_succ, ← pieceListGraph_union]
    exact (ih fun j hj => hy j (by omega)).union (pieceListGraph_compatible _ _)
      (cellGraph_isTwoConnected hx (hy (k + 1) le_rfl)) (gridPt_ne_of_fst hx)
      (mem_vertexSet_pieceListGraph_left hold) (mem_vertexSet_pieceListGraph_left hnew)
      (mem_vertexSet_pieceListGraph_right hold) (mem_vertexSet_pieceListGraph_right hnew)
theorem gridGraph_isTwoConnected_aux {xc yc : ℕ → ℝ} {n : ℕ}
    (hy : ∀ j ≤ n, yc j ≠ yc (j + 1)) :
    ∀ k : ℕ, (∀ i ≤ k, xc i ≠ xc (i + 1)) →
      (pieceListGraph (gridEdges xc yc (k + 1) (n + 1))).IsTwoConnected := by
  intro k
  induction k with
  | zero =>
    intro hx
    rw [gridEdges_one]
    exact stripGraph_isTwoConnected (hx 0 le_rfl) n hy
  | succ k ih =>
    intro hx
    have hold : gridVEdge xc yc (k + 1) 0 ∈ gridEdges xc yc (k + 1) (n + 1) :=
      stripEdges_subset_gridEdges (Nat.lt_succ_self k)
        (cellEdges_subset_stripEdges (Nat.succ_pos n) (by simp [cellEdges]))
    have hnew : gridVEdge xc yc (k + 1) 0 ∈ stripEdges xc yc (k + 1) (n + 1) :=
      cellEdges_subset_stripEdges (Nat.succ_pos n) (by simp [cellEdges])
    rw [gridEdges_succ, ← pieceListGraph_union]
    exact (ih fun i hi => hx i (by omega)).union (pieceListGraph_compatible _ _)
      (stripGraph_isTwoConnected (hx (k + 1) le_rfl) n hy) (gridPt_ne_of_snd (hy 0 (by omega)))
      (mem_vertexSet_pieceListGraph_left hold) (mem_vertexSet_pieceListGraph_left hnew)
      (mem_vertexSet_pieceListGraph_right hold) (mem_vertexSet_pieceListGraph_right hnew)
theorem gridGraph_isTwoConnected {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : ∀ i < m, xc i ≠ xc (i + 1)) (hy : ∀ j < n, yc j ≠ yc (j + 1)) :
    (gridGraph xc yc m n).IsTwoConnected := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  exact gridGraph_isTwoConnected_aux (fun j hj => hy j (by omega)) k fun i hi => hx i (by omega)
theorem gridHEdge_mem_gridEdges {xc yc : ℕ → ℝ} {i j m n : ℕ} (hi : i < m) (hj : j ≤ n)
    (hn : 1 ≤ n) : gridHEdge xc yc i j ∈ gridEdges xc yc m n := by
  rcases lt_or_ge j n with h | h
  · exact stripEdges_subset_gridEdges hi (cellEdges_subset_stripEdges h (by simp [cellEdges]))
  · obtain rfl : j = n := le_antisymm hj h
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact stripEdges_subset_gridEdges hi
      (cellEdges_subset_stripEdges (Nat.lt_succ_self k) (by simp [cellEdges]))
theorem gridVEdge_mem_gridEdges {xc yc : ℕ → ℝ} {i j m n : ℕ} (hi : i ≤ m) (hj : j < n)
    (hm : 1 ≤ m) : gridVEdge xc yc i j ∈ gridEdges xc yc m n := by
  rcases lt_or_ge i m with h | h
  · exact stripEdges_subset_gridEdges h (cellEdges_subset_stripEdges hj (by simp [cellEdges]))
  · obtain rfl : i = m := le_antisymm hi h
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact stripEdges_subset_gridEdges (Nat.lt_succ_self k)
      (cellEdges_subset_stripEdges hj (by simp [cellEdges]))
theorem mem_gridEdges_iff {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Piece} :
    P ∈ gridEdges xc yc m n ↔
      (∃ i < m, ∃ j ≤ n, P = gridHEdge xc yc i j) ∨
        ∃ i ≤ m, ∃ j < n, P = gridVEdge xc yc i j := by
  constructor
  · intro hP
    obtain ⟨i, hi, hPi⟩ := List.mem_flatMap.1 hP
    obtain ⟨j, hj, hPj⟩ := List.mem_flatMap.1 hPi
    rw [List.mem_range] at hi hj
    simp only [cellEdges, List.mem_cons, List.not_mem_nil, or_false] at hPj
    rcases hPj with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨i, hi, j, by omega, rfl⟩
    · exact Or.inr ⟨i + 1, by omega, j, hj, rfl⟩
    · exact Or.inl ⟨i, hi, j + 1, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, j, hj, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact gridHEdge_mem_gridEdges hi hj hn
    · exact gridVEdge_mem_gridEdges hi hj hm
theorem mem_vertexSet_gridGraph_iff {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : Plane} :
    v ∈ V(gridGraph xc yc m n) ↔ ∃ i ≤ m, ∃ j ≤ n, v = gridPt xc yc i j := by
  constructor
  · rintro ⟨P, hP, hv⟩
    rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · rcases hv with rfl | rfl
      exacts [⟨i, by omega, j, hj, rfl⟩, ⟨i + 1, by omega, j, hj, rfl⟩]
    · rcases hv with rfl | rfl
      exacts [⟨i, hi, j, by omega, rfl⟩, ⟨i, hi, j + 1, by omega, rfl⟩]
  · rintro ⟨i, hi, j, hj, rfl⟩
    rcases lt_or_ge i m with h | h
    · exact mem_vertexSet_pieceListGraph_left (gridHEdge_mem_gridEdges h hj hn)
    · obtain rfl : i = m := le_antisymm hi h
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact mem_vertexSet_pieceListGraph_right (gridHEdge_mem_gridEdges (Nat.lt_succ_self k) hj hn)
public def bIdx (m n t : ℕ) : ℕ :=
  if t ≤ m then t else if t ≤ m + n then m else if t ≤ 2 * m + n then 2 * m + n - t else 0
public def bIdy (m n t : ℕ) : ℕ :=
  if t ≤ m then 0 else if t ≤ m + n then t - m
    else if t ≤ 2 * m + n then n else 2 * m + 2 * n - t
theorem bIdx_le (m n t : ℕ) : bIdx m n t ≤ m := by unfold bIdx; split_ifs <;> omega
theorem bIdy_le {m n t : ℕ} (h : t ≤ 2 * m + 2 * n) : bIdy m n t ≤ n := by
  unfold bIdy; split_ifs <;> omega
theorem bIdx_bottom {m n t : ℕ} (h : t ≤ m) : bIdx m n t = t := by unfold bIdx; exact if_pos h
theorem bIdy_bottom {m n t : ℕ} (h : t ≤ m) : bIdy m n t = 0 := by unfold bIdy; exact if_pos h
theorem bIdx_right {m n t : ℕ} (h₁ : m ≤ t) (h₂ : t ≤ m + n) : bIdx m n t = m := by
  unfold bIdx; split_ifs <;> omega
theorem bIdy_right {m n t : ℕ} (h₁ : m ≤ t) (h₂ : t ≤ m + n) : bIdy m n t = t - m := by
  unfold bIdy; split_ifs <;> omega
theorem bIdx_top {m n t : ℕ} (h₁ : m + n ≤ t) (h₂ : t ≤ 2 * m + n) :
    bIdx m n t = 2 * m + n - t := by unfold bIdx; split_ifs <;> omega
theorem bIdy_top {m n t : ℕ} (h₁ : m + n ≤ t) (h₂ : t ≤ 2 * m + n) : bIdy m n t = n := by
  unfold bIdy; split_ifs <;> omega
theorem bIdx_left {m n t : ℕ} (h₁ : 2 * m + n ≤ t) (_h₂ : t ≤ 2 * m + 2 * n) :
    bIdx m n t = 0 := by unfold bIdx; split_ifs <;> omega
theorem bIdy_left {m n t : ℕ} (h₁ : 2 * m + n ≤ t) (h₂ : t ≤ 2 * m + 2 * n) :
    bIdy m n t = 2 * m + 2 * n - t := by unfold bIdy; split_ifs <;> omega
theorem bIdx_bIdy_inj {m n t s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ht : t < 2 * m + 2 * n)
    (hs : s < 2 * m + 2 * n) (h₁ : bIdx m n t = bIdx m n s) (h₂ : bIdy m n t = bIdy m n s) :
    t = s := by
  unfold bIdx at h₁
  unfold bIdy at h₂
  split_ifs at h₁ h₂ <;> omega
public def gridBoundaryPt (xc yc : ℕ → ℝ) (m n t : ℕ) : Plane :=
  gridPt xc yc (bIdx m n t) (bIdy m n t)
public def gridBoundaryEdge (xc yc : ℕ → ℝ) (m n t : ℕ) : Piece :=
  if t < m then gridHEdge xc yc t 0
  else if t < m + n then gridVEdge xc yc m (t - m)
  else if t < 2 * m + n then gridHEdge xc yc (2 * m + n - 1 - t) n
  else gridVEdge xc yc 0 (2 * m + 2 * n - 1 - t)
theorem gridBoundaryPt_wrap (xc yc : ℕ → ℝ) (m n : ℕ) :
    gridBoundaryPt xc yc m n (2 * m + 2 * n) = gridBoundaryPt xc yc m n 0 := by
  have e₁ : bIdx m n (2 * m + 2 * n) = 0 := bIdx_left (by omega) (by omega)
  have e₂ : bIdy m n (2 * m + 2 * n) = 0 := by rw [bIdy_left (by omega) (by omega)]; omega
  have e₃ : bIdx m n 0 = 0 := bIdx_bottom (Nat.zero_le m)
  have e₄ : bIdy m n 0 = 0 := bIdy_bottom (Nat.zero_le m)
  rw [gridBoundaryPt, gridBoundaryPt, e₁, e₂, e₃, e₄]
theorem gridBoundaryPt_inj {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : Set.InjOn xc (Set.Iic m)) (hy : Set.InjOn yc (Set.Iic n)) {t s : ℕ}
    (ht : t < 2 * m + 2 * n) (hs : s < 2 * m + 2 * n)
    (h : gridBoundaryPt xc yc m n t = gridBoundaryPt xc yc m n s) : t = s := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [gridBoundaryPt, gridPt, Plane.mk_zero, Plane.mk_one] at h0 h1
  exact bIdx_bIdy_inj hm hn ht hs (hx (bIdx_le m n t) (bIdx_le m n s) h0)
    (hy (bIdy_le (by omega)) (bIdy_le (by omega)) h1)
theorem gridBoundary_isLink {xc yc : ℕ → ℝ} {m n t : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t < 2 * m + 2 * n) :
    (gridGraph xc yc m n).IsLink (gridBoundaryEdge xc yc m n t)
      (gridBoundaryPt xc yc m n t) (gridBoundaryPt xc yc m n (t + 1)) := by
  unfold gridBoundaryEdge gridBoundaryPt gridGraph
  rcases lt_or_ge t m with h₁ | h₁
  ·
    rw [if_pos h₁, bIdx_bottom (by omega), bIdy_bottom (by omega), bIdx_bottom (by omega),
      bIdy_bottom (by omega)]
    exact pieceListGraph_isLink_self (gridHEdge_mem_gridEdges h₁ (Nat.zero_le n) hn)
  rcases lt_or_ge t (m + n) with h₂ | h₂
  ·
    rw [if_neg (by omega), if_pos h₂, bIdx_right (by omega) (by omega),
      bIdy_right (by omega) (by omega), bIdx_right (by omega) (by omega),
      bIdy_right (by omega) (by omega), show t + 1 - m = (t - m) + 1 by omega]
    exact pieceListGraph_isLink_self (gridVEdge_mem_gridEdges le_rfl (by omega) hm)
  rcases lt_or_ge t (2 * m + n) with h₃ | h₃
  ·
    rw [if_neg (by omega), if_neg (by omega), if_pos h₃, bIdx_top (by omega) (by omega),
      bIdy_top (by omega) (by omega), bIdx_top (by omega) (by omega),
      bIdy_top (by omega) (by omega), show 2 * m + n - (t + 1) = 2 * m + n - 1 - t by omega,
      show 2 * m + n - t = 2 * m + n - 1 - t + 1 by omega]
    exact (pieceListGraph_isLink_self (gridHEdge_mem_gridEdges
      (show 2 * m + n - 1 - t < m by omega) le_rfl hn)).symm
  ·
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bIdx_left (by omega) (by omega),
      bIdy_left (by omega) (by omega), bIdx_left (by omega) (by omega),
      bIdy_left (by omega) (by omega),
      show 2 * m + 2 * n - (t + 1) = 2 * m + 2 * n - 1 - t by omega,
      show 2 * m + 2 * n - t = 2 * m + 2 * n - 1 - t + 1 by omega]
    exact (pieceListGraph_isLink_self (gridVEdge_mem_gridEdges (Nat.zero_le m)
      (show 2 * m + 2 * n - 1 - t < n by omega) hm)).symm
public def gridBoundaryDetour (xc yc : ℕ → ℝ) (m n : ℕ) : List Piece :=
  (List.range' 0 (2 * m + 2 * n - 1)).map (gridBoundaryEdge xc yc m n)
public def gridBoundaryLast (xc yc : ℕ → ℝ) (m n : ℕ) : Piece :=
  gridBoundaryEdge xc yc m n (2 * m + 2 * n - 1)
theorem gridGraph_isCycleThrough_boundary {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : Set.InjOn xc (Set.Iic m)) (hy : Set.InjOn yc (Set.Iic n)) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
      (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
      (gridBoundaryDetour xc yc m n) := by
  have hL : 4 ≤ 2 * m + 2 * n := by omega
  have hlast := gridBoundary_isLink (xc := xc) (yc := yc) hm hn
    (show 2 * m + 2 * n - 1 < 2 * m + 2 * n by omega)
  rw [show 2 * m + 2 * n - 1 + 1 = 2 * m + 2 * n by omega, gridBoundaryPt_wrap] at hlast
  refine ⟨hlast.symm, ?_, ?_⟩
  ·
    have := Graph.isPath_range' (G := gridGraph xc yc m n) (p := gridBoundaryPt xc yc m n)
      (q := gridBoundaryEdge xc yc m n) (2 * m + 2 * n - 1) 0
      (fun i _ h => gridBoundary_isLink hm hn (by omega))
      (fun i j _ hi _ hj h => gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) h)
      (by rw [Nat.zero_add]; exact hlast.left_mem)
    rwa [Nat.zero_add] at this
  ·
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_map.1 hmem
    rw [List.mem_range'_1] at hi
    have hli := gridBoundary_isLink (xc := xc) (yc := yc) hm hn
      (show i < 2 * m + 2 * n by omega)
    rw [heq] at hli
    rcases hli.left_eq_or_eq hlast with h | h
    · exact absurd (gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) h) (by omega)
    ·
      obtain rfl : i = 0 := gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) h
      have hnext := hli.right_unique (h ▸ hlast.symm)
      exact absurd (gridBoundaryPt_inj hm hn hx hy (by omega) (by omega) hnext) (by omega)
theorem gridBoundaryEdge_bottom {xc yc : ℕ → ℝ} {m n i : ℕ} (h : i < m) :
    gridBoundaryEdge xc yc m n i = gridHEdge xc yc i 0 := by
  unfold gridBoundaryEdge; rw [if_pos h]
theorem gridBoundaryEdge_right {xc yc : ℕ → ℝ} {m n j : ℕ} (h : j < n) :
    gridBoundaryEdge xc yc m n (m + j) = gridVEdge xc yc m j := by
  unfold gridBoundaryEdge
  rw [if_neg (by omega), if_pos (by omega), show m + j - m = j by omega]
theorem gridBoundaryEdge_top {xc yc : ℕ → ℝ} {m n i : ℕ} (hn : 1 ≤ n) (h : i < m) :
    gridBoundaryEdge xc yc m n (2 * m + n - 1 - i) = gridHEdge xc yc i n := by
  unfold gridBoundaryEdge
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * m + n - 1 - (2 * m + n - 1 - i) = i by omega]
theorem gridBoundaryEdge_left {xc yc : ℕ → ℝ} {m n j : ℕ} (h : j < n) :
    gridBoundaryEdge xc yc m n (2 * m + 2 * n - 1 - j) = gridVEdge xc yc 0 j := by
  unfold gridBoundaryEdge
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 2 * m + 2 * n - 1 - (2 * m + 2 * n - 1 - j) = j by omega]
theorem edgesCover_gridBoundary_eq_iUnion (xc yc : ℕ → ℝ) {m n : ℕ} (hL : 1 ≤ 2 * m + 2 * n) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n)
      = ⋃ t ∈ Set.Iio (2 * m + 2 * n), (gridBoundaryEdge xc yc m n t).seg := by
  ext z
  simp only [Graph.mem_edgesCover_iff, List.mem_cons, gridBoundaryDetour, List.mem_map,
    edgeArc_segmentDrawing, Set.mem_iUnion, Set.mem_Iio, exists_prop]
  constructor
  · rintro ⟨P, (rfl | ⟨i, hi, rfl⟩), hzP⟩
    · exact ⟨2 * m + 2 * n - 1, by omega, hzP⟩
    · rw [List.mem_range'_1] at hi
      exact ⟨i, by omega, hzP⟩
  · rintro ⟨t, ht, hz⟩
    rcases eq_or_lt_of_le (show t ≤ 2 * m + 2 * n - 1 by omega) with rfl | hlt
    · exact ⟨_, Or.inl rfl, hz⟩
    · exact ⟨_, Or.inr ⟨t, List.mem_range'_1.2 ⟨Nat.zero_le t, by omega⟩, rfl⟩, hz⟩
theorem iUnion_gridBoundaryEdge (xc yc : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (⋃ t ∈ Set.Iio (2 * m + 2 * n), (gridBoundaryEdge xc yc m n t).seg) =
      ((⋃ i ∈ Set.Iio m, (gridHEdge xc yc i 0).seg) ∪
          ⋃ j ∈ Set.Iio n, (gridVEdge xc yc m j).seg) ∪
        ((⋃ i ∈ Set.Iio m, (gridHEdge xc yc i n).seg) ∪
          ⋃ j ∈ Set.Iio n, (gridVEdge xc yc 0 j).seg) := by
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Iio, exists_prop]
  constructor
  · rintro ⟨t, ht, hz⟩
    rcases lt_or_ge t m with h₁ | h₁
    · exact Or.inl (Or.inl ⟨t, h₁, by rwa [← gridBoundaryEdge_bottom h₁]⟩)
    rcases lt_or_ge t (m + n) with h₂ | h₂
    · refine Or.inl (Or.inr ⟨t - m, by omega, ?_⟩)
      rwa [← gridBoundaryEdge_right (m := m) (show t - m < n by omega),
        show m + (t - m) = t by omega]
    rcases lt_or_ge t (2 * m + n) with h₃ | h₃
    · refine Or.inr (Or.inl ⟨2 * m + n - 1 - t, by omega, ?_⟩)
      rwa [← gridBoundaryEdge_top hn (show 2 * m + n - 1 - t < m by omega),
        show 2 * m + n - 1 - (2 * m + n - 1 - t) = t by omega]
    · refine Or.inr (Or.inr ⟨2 * m + 2 * n - 1 - t, by omega, ?_⟩)
      rwa [← gridBoundaryEdge_left (m := m) (show 2 * m + 2 * n - 1 - t < n by omega),
        show 2 * m + 2 * n - 1 - (2 * m + 2 * n - 1 - t) = t by omega]
  · rintro ((⟨i, hi, hz⟩ | ⟨j, hj, hz⟩) | (⟨i, hi, hz⟩ | ⟨j, hj, hz⟩))
    · exact ⟨i, by omega, by rwa [gridBoundaryEdge_bottom hi]⟩
    · exact ⟨m + j, by omega, by rwa [gridBoundaryEdge_right hj]⟩
    · exact ⟨2 * m + n - 1 - i, by omega, by rwa [gridBoundaryEdge_top hn hi]⟩
    · exact ⟨2 * m + 2 * n - 1 - j, by omega, by rwa [gridBoundaryEdge_left (m := m) hj]⟩
theorem chain_le_of_le {f : ℕ → ℝ} {m : ℕ} (h : ∀ i, i < m → f i ≤ f (i + 1)) :
    ∀ a b, a ≤ b → b ≤ m → f a ≤ f b := by
  intro a b
  induction b with
  | zero =>
    intro hab _
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    intro hab hb
    rcases Nat.lt_or_ge a (b + 1) with h₁ | h₁
    · exact (ih (by omega) (by omega)).trans (h b (by omega))
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl
theorem iUnion_Icc_chain {f : ℕ → ℝ} : ∀ m : ℕ, 1 ≤ m → (∀ i, i < m → f i ≤ f (i + 1)) →
    (⋃ i ∈ Set.Iio m, Set.Icc (f i) (f (i + 1))) = Set.Icc (f 0) (f m) := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (by omega)
  | succ m ih =>
    intro _ hmono
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsplit : (⋃ i ∈ Set.Iio (m + 1), Set.Icc (f i) (f (i + 1)))
          = (⋃ i ∈ Set.Iio m, Set.Icc (f i) (f (i + 1))) ∪ Set.Icc (f m) (f (m + 1)) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨i, hi, hz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          exacts [Or.inl ⟨i, h, hz⟩, Or.inr hz]
        · rintro (⟨i, hi, hz⟩ | hz)
          exacts [⟨i, by omega, hz⟩, ⟨m, by omega, hz⟩]
      rw [hsplit, ih hm fun i hi => hmono i (by omega),
        Set.Icc_union_Icc_eq_Icc (chain_le_of_le hmono 0 m (by omega) (by omega))
          (hmono m (by omega))]
theorem iUnion_gridHEdge_seg {xc yc : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (j : ℕ) :
    (⋃ i ∈ Set.Iio m, (gridHEdge xc yc i j).seg)
      = segment ℝ (gridPt xc yc 0 j) (gridPt xc yc m j) := by
  have h0m : xc 0 ≤ xc m := chain_le_of_le hmono 0 m (by omega) le_rfl
  ext z
  simp only [gridHEdge, gridPt, Piece.seg, Set.mem_iUnion, Set.mem_Iio, exists_prop,
    mem_segment_horiz]
  constructor
  · rintro ⟨i, hi, hz1, hz0⟩
    refine ⟨hz1, ?_⟩
    rw [segment_eq_Icc (hmono i hi)] at hz0
    rw [segment_eq_Icc h0m]
    exact Set.Icc_subset_Icc (chain_le_of_le hmono 0 i (by omega) (by omega))
      (chain_le_of_le hmono (i + 1) m (by omega) (by omega)) hz0
  · rintro ⟨hz1, hz0⟩
    rw [segment_eq_Icc h0m, ← iUnion_Icc_chain m hm hmono] at hz0
    simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hz0
    obtain ⟨i, hi, hz⟩ := hz0
    exact ⟨i, hi, hz1, by rw [segment_eq_Icc (hmono i hi)]; exact hz⟩
theorem iUnion_gridVEdge_seg {xc yc : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmono : ∀ j, j < n → yc j ≤ yc (j + 1)) (i : ℕ) :
    (⋃ j ∈ Set.Iio n, (gridVEdge xc yc i j).seg)
      = segment ℝ (gridPt xc yc i 0) (gridPt xc yc i n) := by
  have h0n : yc 0 ≤ yc n := chain_le_of_le hmono 0 n (by omega) le_rfl
  ext z
  simp only [gridVEdge, gridPt, Piece.seg, Set.mem_iUnion, Set.mem_Iio, exists_prop,
    mem_segment_vert]
  constructor
  · rintro ⟨j, hj, hz0, hz1⟩
    refine ⟨hz0, ?_⟩
    rw [segment_eq_Icc (hmono j hj)] at hz1
    rw [segment_eq_Icc h0n]
    exact Set.Icc_subset_Icc (chain_le_of_le hmono 0 j (by omega) (by omega))
      (chain_le_of_le hmono (j + 1) n (by omega) (by omega)) hz1
  · rintro ⟨hz0, hz1⟩
    rw [segment_eq_Icc h0n, ← iUnion_Icc_chain n hn hmono] at hz1
    simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hz1
    obtain ⟨j, hj, hz⟩ := hz1
    exact ⟨j, hj, hz0, by rw [segment_eq_Icc (hmono j hj)]; exact hz⟩
theorem edgesCover_gridBoundary {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1)) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n)
      = (segment ℝ (gridPt xc yc 0 0) (gridPt xc yc m 0) ∪
          segment ℝ (gridPt xc yc m 0) (gridPt xc yc m n)) ∪
        (segment ℝ (gridPt xc yc 0 n) (gridPt xc yc m n) ∪
          segment ℝ (gridPt xc yc 0 0) (gridPt xc yc 0 n)) := by
  rw [edgesCover_gridBoundary_eq_iUnion _ _ (by omega), iUnion_gridBoundaryEdge _ _ hm hn,
    iUnion_gridHEdge_seg hm hxmono 0, iUnion_gridHEdge_seg hm hxmono n,
    iUnion_gridVEdge_seg hn hymono m, iUnion_gridVEdge_seg hn hymono 0]
theorem edgesCover_gridBoundary_modelCurve {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = modelCurve := by
  have hcov : cover (ringPieces 1) = modelCurve := by
    rw [cover_ringPieces zero_le_one, ringSet_one]
  rw [edgesCover_gridBoundary hm hn hxmono hymono, ← hcov]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, Piece.seg, gridPt, hx0, hxm,
    hy0, hyn]
  rw [segment_symm ℝ (Plane.mk (1 : ℝ) (1 : ℝ)) (Plane.mk (-1 : ℝ) (1 : ℝ)),
    segment_symm ℝ (Plane.mk (-1 : ℝ) (1 : ℝ)) (Plane.mk (-1 : ℝ) (-1 : ℝ))]
  ext z
  simp only [Set.mem_union]
  tauto
theorem gridGraph_outer_cycle {xc yc : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hx : Set.InjOn xc (Set.Iic m)) (hy : Set.InjOn yc (Set.Iic n))
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
        (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
        (gridBoundaryDetour xc yc m n) ∧
      Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = modelCurve :=
  ⟨gridGraph_isCycleThrough_boundary hm hn hx hy,
    edgesCover_gridBoundary_modelCurve hm hn hxmono hymono hx0 hxm hy0 hyn⟩
theorem coord_le_of_idx_le {f : ℕ → ℝ} {N : ℕ} (hf : StrictMonoOn f (Set.Iic N)) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (h : a ≤ b) : f a ≤ f b := by
  rcases eq_or_lt_of_le h with rfl | h'
  · exact le_rfl
  · exact (hf ha hb h').le
theorem idx_le_of_coord_le {f : ℕ → ℝ} {N : ℕ} (hf : StrictMonoOn f (Set.Iic N)) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (h : f a ≤ f b) : a ≤ b := by
  by_contra hcon
  exact absurd (hf hb ha (by omega)) (by simpa using h)
theorem idx_of_coord_mem {f : ℕ → ℝ} {N : ℕ} (hf : StrictMonoOn f (Set.Iic N)) {a i : ℕ}
    (ha : a ≤ N) (hi : i + 1 ≤ N) (h₁ : f i ≤ f a) (h₂ : f a ≤ f (i + 1)) :
    a = i ∨ a = i + 1 := by
  have := idx_le_of_coord_le hf (by omega) ha h₁
  have := idx_le_of_coord_le hf ha hi h₂
  omega
theorem mem_gridHEdge_seg_iff {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane} :
    z ∈ (gridHEdge xc yc i j).seg ↔ z 1 = yc j ∧ z 0 ∈ segment ℝ (xc i) (xc (i + 1)) :=
  mem_segment_horiz
theorem mem_gridVEdge_seg_iff {xc yc : ℕ → ℝ} {i j : ℕ} {z : Plane} :
    z ∈ (gridVEdge xc yc i j).seg ↔ z 0 = xc i ∧ z 1 ∈ segment ℝ (yc j) (yc (j + 1)) :=
  mem_segment_vert
variable {xc yc : ℕ → ℝ} {m n : ℕ}
theorem gridEdges_nondeg (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Piece} (hP : P ∈ gridEdges xc yc m n) : P.Nondeg := by
  rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact gridPt_ne_of_fst
      (ne_of_lt (hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
  · exact gridPt_ne_of_snd
      (ne_of_lt (hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
theorem end_of_gridPt_mem_seg (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Piece}
    (hP : P ∈ gridEdges xc yc m n) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (hmem : gridPt xc yc a b ∈ P.seg) : gridPt xc yc a b = P.1 ∨ gridPt xc yc a b = P.2 := by
  rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · obtain ⟨hz1, hz0⟩ := mem_gridHEdge_seg_iff.1 hmem
    simp only [gridPt, Plane.mk_one, Plane.mk_zero] at hz1 hz0
    obtain rfl : b = j := hys.injOn hb hj hz1
    rw [segment_eq_Icc (coord_le_of_idx_le hxs (by omega) (by omega) (by omega))] at hz0
    rcases idx_of_coord_mem hxs ha (by omega) hz0.1 hz0.2 with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · obtain ⟨hz0, hz1⟩ := mem_gridVEdge_seg_iff.1 hmem
    simp only [gridPt, Plane.mk_one, Plane.mk_zero] at hz1 hz0
    obtain rfl : a = i := hxs.injOn ha hi hz0
    rw [segment_eq_Icc (coord_le_of_idx_le hys (by omega) (by omega) (by omega))] at hz1
    rcases idx_of_coord_mem hys hb (by omega) hz1.1 hz1.2 with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
theorem gridPt_of_mem_two_edges (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) {P Q : Piece}
    (hP : P ∈ gridEdges xc yc m n) (hQ : Q ∈ gridEdges xc yc m n) (hPQ : P ≠ Q) {z : Plane}
    (hzP : z ∈ P.seg) (hzQ : z ∈ Q.seg) :
    ∃ a ≤ m, ∃ b ≤ n, z = gridPt xc yc a b := by
  have same : ∀ (f : ℕ → ℝ) (N i i' : ℕ), StrictMonoOn f (Set.Iic N) → i + 1 ≤ N → i' + 1 ≤ N →
      i ≠ i' → ∀ c : ℝ, c ∈ segment ℝ (f i) (f (i + 1)) → c ∈ segment ℝ (f i') (f (i' + 1)) →
      ∃ k ≤ N, c = f k := by
    intro f N i i' hf hi hi' hne c hc hc'
    rw [segment_eq_Icc (coord_le_of_idx_le hf (by omega) (by omega) (by omega))] at hc
    rw [segment_eq_Icc (coord_le_of_idx_le hf (by omega) (by omega) (by omega))] at hc'
    rcases lt_or_gt_of_ne hne with h | h
    ·
      refine ⟨i + 1, hi, le_antisymm hc.2 ?_⟩
      exact le_trans (coord_le_of_idx_le hf (by omega) (by omega) (by omega)) hc'.1
    · refine ⟨i, by omega, le_antisymm ?_ hc.1⟩
      exact le_trans hc'.2 (coord_le_of_idx_le hf (by omega) (by omega) (by omega))
  rcases (mem_gridEdges_iff hm hn).1 hP with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ <;>
    rcases (mem_gridEdges_iff hm hn).1 hQ with ⟨i', hi', j', hj', rfl⟩ | ⟨i', hi', j', hj', rfl⟩
  · obtain ⟨hz1, hz0⟩ := mem_gridHEdge_seg_iff.1 hzP
    obtain ⟨hz1', hz0'⟩ := mem_gridHEdge_seg_iff.1 hzQ
    obtain rfl : j = j' := hys.injOn hj hj' (hz1 ▸ hz1')
    have hii : i ≠ i' := by rintro rfl; exact hPQ rfl
    obtain ⟨k, hk, hck⟩ := same xc m i i' hxs (by omega) (by omega) hii _ hz0 hz0'
    exact ⟨k, hk, j, hj, plane_eq_of_coords (by simpa [gridPt] using hck)
      (by simpa [gridPt] using hz1)⟩
  · obtain ⟨hz1, hz0⟩ := mem_gridHEdge_seg_iff.1 hzP
    obtain ⟨hz0', hz1'⟩ := mem_gridVEdge_seg_iff.1 hzQ
    exact ⟨i', hi', j, hj, plane_eq_of_coords (by simpa [gridPt] using hz0')
      (by simpa [gridPt] using hz1)⟩
  · obtain ⟨hz0, hz1⟩ := mem_gridVEdge_seg_iff.1 hzP
    obtain ⟨hz1', hz0'⟩ := mem_gridHEdge_seg_iff.1 hzQ
    exact ⟨i, hi, j', hj', plane_eq_of_coords (by simpa [gridPt] using hz0)
      (by simpa [gridPt] using hz1')⟩
  · obtain ⟨hz0, hz1⟩ := mem_gridVEdge_seg_iff.1 hzP
    obtain ⟨hz0', hz1'⟩ := mem_gridVEdge_seg_iff.1 hzQ
    obtain rfl : i = i' := hxs.injOn hi hi' (hz0 ▸ hz0')
    have hjj : j ≠ j' := by rintro rfl; exact hPQ rfl
    obtain ⟨k, hk, hck⟩ := same yc n j j' hys (by omega) (by omega) hjj _ hz1 hz1'
    exact ⟨i, hi, k, hk, plane_eq_of_coords (by simpa [gridPt] using hz0)
      (by simpa [gridPt] using hck)⟩
theorem gridGraph_isDrawing (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Graph.IsDrawing (gridGraph xc yc m n) segmentDrawing := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    have hne : P.Nondeg := gridEdges_nondeg hxs hys hm hn hP
    refine ⟨AffineMap.lineMap_continuous.continuousOn, injOn_lineMap hne, ?_⟩
    have h0 : segmentDrawing P 0 = P.1 := by simp [segmentDrawing]
    have h1 : segmentDrawing P 1 = P.2 := by simp [segmentDrawing]
    rw [h0, h1]
    exact pieceListGraph_isLink_self hP
  · rintro P x y v ⟨hP, hxy⟩ hv hvarc
    rw [edgeArc_segmentDrawing] at hvarc
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_vertexSet_gridGraph_iff hm hn).1 hv
    have hend := end_of_gridPt_mem_seg hxs hys hm hn hP ha hb hvarc
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hend
    · exact hend.symm
  · intro P Q hP hQ hPQ p hpP hpQ
    rw [edgeArc_segmentDrawing] at hpP hpQ
    obtain ⟨a, ha, b, hb, rfl⟩ := gridPt_of_mem_two_edges hxs hys hm hn hP hQ hPQ hpP hpQ
    have hvert : gridPt xc yc a b ∈ V(gridGraph xc yc m n) :=
      (mem_vertexSet_gridGraph_iff hm hn).2 ⟨a, ha, b, hb, rfl⟩
    exact ⟨hvert, pieceListGraph_inc hP (end_of_gridPt_mem_seg hxs hys hm hn hP ha hb hpP),
      pieceListGraph_inc hQ (end_of_gridPt_mem_seg hxs hys hm hn hQ ha hb hpQ)⟩
theorem gridBoundary_isJordanCurve (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsJordanCurve (Graph.edgesCover segmentDrawing
      (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n)) :=
  (gridGraph_isDrawing hxs hys hm hn).cycle_isJordanCurve
    (gridGraph_isCycleThrough_boundary hm hn hxs.injOn hys.injOn)
end Schoenflies
end


-- === MOD: Schoenflies.SquareMeshFixed ===
section
open Metric Set
open scoped Graph
namespace Schoenflies
theorem pieceListGraph_inc_iff {l : List Piece} {P : Piece} {v : Plane} :
    (pieceListGraph l).Inc P v ↔ P ∈ l ∧ (v = P.1 ∨ v = P.2) := by
  constructor
  · rintro ⟨y, hP, h⟩
    exact ⟨hP, by tauto⟩
  · rintro ⟨hP, h⟩
    exact pieceListGraph_inc hP h
theorem endSet_pair (a q b : Plane) : endSet [((a, q) : Piece), (q, b)] = {a, q, b} := by
  ext x
  simp only [endSet, mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨P, hP, hx⟩
    rcases hP with rfl | rfl <;> simp only [] at hx <;> tauto
  · intro hx
    rcases hx with hx | hx | hx
    exacts [⟨(a, q), Or.inl rfl, Or.inl hx⟩, ⟨(a, q), Or.inl rfl, Or.inr hx⟩,
      ⟨(q, b), Or.inr rfl, Or.inr hx⟩]
theorem coveredVertices_pair (a q b : Plane) :
    (pieceListGraph [((a, q) : Piece), (q, b)]).coveredVertices [((a, q) : Piece), (q, b)]
      = {a, q, b} := by
  ext x
  simp only [Graph.mem_coveredVertices_iff, List.mem_cons, List.not_mem_nil, or_false,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hinc⟩
    obtain ⟨-, hx⟩ := pieceListGraph_inc_iff.1 hinc
    rcases he with rfl | rfl <;> simp only [] at hx <;> tauto
  · intro hx
    have h₁ : ((a, q) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
    have h₂ : ((q, b) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
    rcases hx with hx | hx | hx
    exacts [⟨(a, q), Or.inl rfl, pieceListGraph_inc h₁ (Or.inl hx)⟩,
      ⟨(a, q), Or.inl rfl, pieceListGraph_inc h₁ (Or.inr hx)⟩,
      ⟨(q, b), Or.inr rfl, pieceListGraph_inc h₂ (Or.inr hx)⟩]
theorem isPathGraph_pair {a q b : Plane} (haq : a ≠ q) (hqb : q ≠ b) (hab : a ≠ b) :
    (pieceListGraph [(a, q), (q, b)]).IsPathGraph a [(a, q), (q, b)] b := by
  have h₁ : ((a, q) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
  have h₂ : ((q, b) : Piece) ∈ [((a, q) : Piece), (q, b)] := by simp
  have hlink₁ := pieceListGraph_isLink_self h₁
  have hlink₂ := pieceListGraph_isLink_self h₂
  have hcov : (pieceListGraph [((a, q) : Piece), (q, b)]).coveredVertices [((q, b) : Piece)]
      = {q, b} := by
    ext x
    simp only [Graph.mem_coveredVertices_iff, List.mem_singleton, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl, hinc⟩
      obtain ⟨-, hx⟩ := pieceListGraph_inc_iff.1 hinc
      simpa only [] using hx
    · intro hx
      rcases hx with hx | hx
      exacts [⟨(q, b), rfl, pieceListGraph_inc h₂ (Or.inl hx)⟩,
        ⟨(q, b), rfl, pieceListGraph_inc h₂ (Or.inr hx)⟩]
  have hpath : (pieceListGraph [((a, q) : Piece), (q, b)]).IsPath a [(a, q), (q, b)] b := by
    refine Graph.IsPath.cons hlink₁ (Graph.IsPath.single hlink₂ hqb) ?_
    rw [Graph.walkVertices, hcov]
    simp only [mem_insert_iff, mem_singleton_iff]
    push Not
    exact ⟨haq, haq, hab⟩
  refine ⟨hpath, rfl, ?_⟩
  rw [pieceListGraph_vertexSet, endSet_pair, Graph.walkVertices, coveredVertices_pair]
  simp
public def CleanCut (l : List Piece) (q : Plane) : Prop :=
  (∀ R ∈ l, ∀ S ∈ l, q ∈ R.interior → q ∈ S.interior → R = S) ∧
    ((∀ R ∈ l, q ∉ R.interior) ∨ q ∉ endSet l)
theorem CleanCut.of_no_interior {l : List Piece} {q : Plane} (h : ∀ R ∈ l, q ∉ R.interior) :
    CleanCut l q :=
  ⟨fun R hR _ _ hq _ => absurd hq (h R hR), Or.inl h⟩
theorem openSegment_halves_disjoint {a b p x : Plane} (hab : a ≠ b)
    (hp : p ∈ openSegment ℝ a b) (h₁ : x ∈ openSegment ℝ a p) (h₂ : x ∈ openSegment ℝ p b) :
    False := by
  have hpseg : p ∈ segment ℝ a b := openSegment_subset_segment ℝ _ _ hp
  have hap : a ≠ p := by
    rintro rfl
    exact hab (left_mem_openSegment_iff.1 hp)
  have hpb : p ≠ b := by
    rintro rfl
    exact hab (right_mem_openSegment_iff.1 hp)
  have hle : dist a p ≤ dist a b :=
    (dist_le_of_mem_segment hab (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      (by simp) hpseg).2
  have hlt₁ := dist_lt_of_mem_openSegment hab (left_mem_segment ℝ a b) hpseg hap (by simp) h₁
  have hlt₂ :=
    dist_lt_of_mem_openSegment hab hpseg (right_mem_segment ℝ a b) hpb hle h₂
  linarith [hlt₁.2, hlt₂.1]
theorem splitAllAt_eq_self {l : List Piece} {q : Plane} (h : ∀ R ∈ l, q ∉ R.interior) :
    splitAllAt q l = l := by
  induction l with
  | nil => rfl
  | cons R l ih =>
    rw [splitAllAt, List.flatMap_cons, splitAt, if_neg (h R (List.mem_cons_self ..))]
    rw [show l.flatMap (splitAt q) = splitAllAt q l from rfl,
      ih fun S hS => h S (List.mem_cons_of_mem _ hS)]
    rfl
theorem mem_splitAllAt_iff {l : List Piece} {P R : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    R ∈ splitAllAt q l ↔ (R ∈ l ∧ R ≠ P) ∨ R ∈ [((P.1, q) : Piece), (q, P.2)] := by
  classical
  constructor
  · intro hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.1 hR
    by_cases hqS : q ∈ S.interior
    · obtain rfl := huniq S hS hqS
      rw [splitAt, if_pos hqS] at hRS
      exact Or.inr hRS
    · rw [splitAt, if_neg hqS] at hRS
      obtain rfl : R = S := List.mem_singleton.1 hRS
      exact Or.inl ⟨hS, fun h => hqS (h ▸ hq)⟩
  · rintro (⟨hR, hRP⟩ | hR)
    · have hqR : q ∉ R.interior := fun h => hRP (huniq R hR h)
      exact List.mem_flatMap.2 ⟨R, hR, by rw [splitAt, if_neg hqR]; simp⟩
    · exact List.mem_flatMap.2 ⟨P, hP, by rw [splitAt, if_pos hq]; exact hR⟩
theorem endSet_splitAllAt {l : List Piece} {P : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    endSet (splitAllAt q l) = endSet l ∪ {q} := by
  ext v
  simp only [endSet, mem_setOf_eq, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨R, hR, hv⟩
    rcases (mem_splitAllAt_iff hP hq huniq).1 hR with ⟨hRl, -⟩ | hR2
    · exact Or.inl ⟨R, hRl, hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR2
      rcases hR2 with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [Or.inl ⟨P, hP, Or.inl rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨P, hP, Or.inr rfl⟩]
  · have hleft : ((P.1, q) : Piece) ∈ splitAllAt q l :=
      (mem_splitAllAt_iff hP hq huniq).2 (Or.inr (by simp))
    have hright : ((q, P.2) : Piece) ∈ splitAllAt q l :=
      (mem_splitAllAt_iff hP hq huniq).2 (Or.inr (by simp))
    rintro (⟨R, hR, hv⟩ | hvq)
    · by_cases hRP : R = P
      · subst hRP
        rcases hv with rfl | rfl
        exacts [⟨(R.1, q), hleft, Or.inl rfl⟩, ⟨(q, R.2), hright, Or.inr rfl⟩]
      · exact ⟨R, (mem_splitAllAt_iff hP hq huniq).2 (Or.inl ⟨hR, hRP⟩), hv⟩
    · exact ⟨(P.1, q), hleft, Or.inr hvq⟩
theorem pieceListGraph_splitAllAt_eq {l : List Piece} {P : Piece} {q : Plane} (hP : P ∈ l)
    (hq : q ∈ P.interior) (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) :
    pieceListGraph (splitAllAt q l)
      = ((pieceListGraph l).deleteEdges {P}).union (pieceListGraph [(P.1, q), (q, P.2)]) := by
  have hVsplit : endSet (splitAllAt q l) = endSet l ∪ {q} := endSet_splitAllAt hP hq huniq
  have hqmem : q ∈ endSet (splitAllAt q l) := by rw [hVsplit]; exact Or.inr rfl
  refine (Graph.eq_of_le_of_subset_subset (Graph.union_le ?_ ?_) ?_ ?_).symm
  ·
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Graph.vertexSet_deleteEdges, pieceListGraph_vertexSet] at hv
      rw [pieceListGraph_vertexSet, hVsplit]
      exact mem_union_left _ hv
    · intro R x y hlink
      obtain ⟨⟨hRl, hends⟩, hRP⟩ :
          ((R ∈ l ∧ ((x = R.1 ∧ y = R.2) ∨ (x = R.2 ∧ y = R.1))) ∧ R ∉ ({P} : Set Piece)) := hlink
      exact ⟨(mem_splitAllAt_iff hP hq huniq).2
        (Or.inl ⟨hRl, by simpa using hRP⟩), hends⟩
  · exact pieceListGraph_mono fun R hR => (mem_splitAllAt_iff hP hq huniq).2 (Or.inr hR)
  · intro v hv
    rw [pieceListGraph_vertexSet, hVsplit] at hv
    rw [Graph.vertexSet_union, Graph.vertexSet_deleteEdges, pieceListGraph_vertexSet,
      pieceListGraph_vertexSet]
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr ⟨(P.1, q), by simp, Or.inr hv⟩
  · intro R hR
    rw [pieceListGraph_mem_edgeSet] at hR
    rcases (mem_splitAllAt_iff hP hq huniq).1 hR with ⟨hRl, hRP⟩ | hR2
    · exact Or.inl (Graph.mem_edgeSet_deleteEdges_iff.2 ⟨hRl, by simpa using hRP⟩)
    · exact Or.inr hR2
theorem pieceListGraph_splitAllAt_isTwoConnected {l : List Piece} {P : Piece} {q : Plane}
    (hP : P ∈ l) (hnd : P.Nondeg) (hq : q ∈ P.interior)
    (huniq : ∀ S ∈ l, q ∈ S.interior → S = P) (hnew : q ∉ endSet l)
    (h2 : (pieceListGraph l).IsTwoConnected) :
    (pieceListGraph (splitAllAt q l)).IsTwoConnected := by
  have h1q : P.1 ≠ q := by
    intro h
    rw [← h] at hq
    exact hnd (left_mem_openSegment_iff.1 hq)
  have hq2 : q ≠ P.2 := by
    intro h
    rw [h] at hq
    exact hnd (right_mem_openSegment_iff.1 hq)
  rw [pieceListGraph_splitAllAt_eq hP hq huniq]
  refine h2.replace_edge_by_path (pieceListGraph_isLink_self hP) hnd ?_
    (isPathGraph_pair h1q hq2 hnd) ?_
  ·
    intro R hR hR' x y
    exfalso
    simp only [pieceListGraph_mem_edgeSet, List.mem_cons, List.not_mem_nil, or_false] at hR'
    rw [Graph.mem_edgeSet_deleteEdges_iff, pieceListGraph_mem_edgeSet] at hR
    rcases hR' with rfl | rfl
    exacts [hnew ⟨_, hR.1, Or.inr rfl⟩, hnew ⟨_, hR.1, Or.inl rfl⟩]
  · rintro x ⟨R, hR, hx⟩ hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl <;> rcases hx with rfl | rfl
    exacts [absurd rfl hx1, hnew, hnew, absurd rfl hx2]
theorem CleanCut.splitAllAt {l : List Piece} {q q' : Plane} (hnd : ∀ R ∈ l, R.Nondeg)
    (hq : CleanCut l q) (hq' : CleanCut l q') : CleanCut (splitAllAt q' l) q := by
  classical
  by_cases hsame : q = q'
  · subst hsame
    exact CleanCut.of_no_interior (Schoenflies.splitAllAt_avoids q hnd)
  refine ⟨?_, ?_⟩
  ·
    intro R hR S hS hqR hqS
    obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
    obtain ⟨S₀, hS₀, hSS₀⟩ := List.mem_flatMap.1 hS
    obtain rfl : R₀ = S₀ :=
      hq.1 R₀ hR₀ S₀ hS₀ (splitAt_interior_subset q' R₀ R hRR₀ hqR)
        (splitAt_interior_subset q' S₀ S hSS₀ hqS)
    by_cases hq'R : q' ∈ R₀.interior
    · rw [splitAt, if_pos hq'R] at hRR₀ hSS₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hRR₀ hSS₀
      have hnd₀ : R₀.Nondeg := hnd R₀ hR₀
      rcases hRR₀ with rfl | rfl <;> rcases hSS₀ with rfl | rfl
      · rfl
      · exact absurd (openSegment_halves_disjoint hnd₀ hq'R hqR hqS) not_false
      · exact absurd (openSegment_halves_disjoint hnd₀ hq'R hqS hqR) not_false
      · rfl
    · rw [splitAt, if_neg hq'R] at hRR₀ hSS₀
      rw [List.mem_singleton.1 hRR₀, List.mem_singleton.1 hSS₀]
  · rcases hq.2 with hnone | hend
    · exact Or.inl fun R hR => by
        obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
        exact fun hmem => hnone R₀ hR₀ (splitAt_interior_subset q' R₀ R hRR₀ hmem)
    · refine Or.inr fun hmem => ?_
      obtain ⟨R, hR, hv⟩ := hmem
      obtain ⟨R₀, hR₀, hRR₀⟩ := List.mem_flatMap.1 hR
      rcases splitAt_ends q' R₀ R hRR₀ q hv with h | h
      exacts [hsame h, hend ⟨R₀, hR₀, h⟩]
theorem pieceListGraph_subdivide_isTwoConnected : ∀ (points : List Plane) (l : List Piece),
    (∀ P ∈ l, P.Nondeg) → (∀ q ∈ points, CleanCut l q) →
      (pieceListGraph l).IsTwoConnected →
      (pieceListGraph (subdivide l points)).IsTwoConnected := by
  classical
  intro points
  induction points with
  | nil => exact fun l _ _ h2 => h2
  | cons q qs ih =>
    intro l hnd hclean h2
    rw [subdivide_cons]
    refine ih (splitAllAt q l) (splitAllAt_ne q hnd) ?_ ?_
    · exact fun q' hq' => (hclean q' (List.mem_cons_of_mem _ hq')).splitAllAt hnd
        (hclean q (List.mem_cons_self ..))
    · obtain ⟨huniq, hor⟩ := hclean q (List.mem_cons_self ..)
      rcases hor with hnone | hend
      · rw [splitAllAt_eq_self hnone]; exact h2
      · by_cases hex : ∃ P ∈ l, q ∈ P.interior
        · obtain ⟨P, hP, hqP⟩ := hex
          exact pieceListGraph_splitAllAt_isTwoConnected hP (hnd P hP) hqP
            (fun S hS hqS => huniq S hS P hP hqS hqP) hend h2
        · push Not at hex
          rw [splitAllAt_eq_self hex]; exact h2
theorem notMem_interior_of_end {R : Piece} (hnd : R.Nondeg) {q : Plane} (h : q = R.1 ∨ q = R.2) :
    q ∉ R.interior := by
  rcases h with rfl | rfl
  · exact fun hmem => hnd (left_mem_openSegment_iff.1 hmem)
  · exact fun hmem => hnd (right_mem_openSegment_iff.1 hmem)
variable {xc yc : ℕ → ℝ} {m n : ℕ}
theorem cleanCut_gridEdges (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) (q : Plane) :
    CleanCut (gridEdges xc yc m n) q := by
  have hnd : ∀ P ∈ gridEdges xc yc m n, P.Nondeg :=
    fun P hP => gridEdges_nondeg hxs hys hm hn hP
  have hgrid : ∀ R ∈ gridEdges xc yc m n, q ∈ R.interior →
      ∀ a ≤ m, ∀ b ≤ n, q ≠ gridPt xc yc a b := by
    intro R hR hqR a ha b hb hab
    refine notMem_interior_of_end (hnd R hR) ?_ hqR
    rw [hab]
    exact end_of_gridPt_mem_seg hxs hys hm hn hR ha hb
      (hab ▸ openSegment_subset_segment ℝ _ _ hqR)
  refine ⟨fun R hR S hS hqR hqS => ?_, ?_⟩
  · by_contra hRS
    obtain ⟨a, ha, b, hb, hq⟩ := gridPt_of_mem_two_edges hxs hys hm hn hR hS hRS
      (openSegment_subset_segment ℝ _ _ hqR) (openSegment_subset_segment ℝ _ _ hqS)
    exact hgrid R hR hqR a ha b hb hq
  · by_cases hq : q ∈ endSet (gridEdges xc yc m n)
    · refine Or.inl fun R hR hqR => ?_
      obtain ⟨a, ha, b, hb, hab⟩ := (mem_vertexSet_gridGraph_iff hm hn).1 hq
      exact hgrid R hR hqR a ha b hb hab
    · exact Or.inr hq
theorem gridGraph_subdivide_isTwoConnected (hxs : StrictMonoOn xc (Set.Iic m))
    (hys : StrictMonoOn yc (Set.Iic n)) (hm : 1 ≤ m) (hn : 1 ≤ n) (points : List Plane) :
    (pieceListGraph (subdivide (gridEdges xc yc m n) points)).IsTwoConnected := by
  refine pieceListGraph_subdivide_isTwoConnected points _
    (fun P hP => gridEdges_nondeg hxs hys hm hn hP)
    (fun q _ => cleanCut_gridEdges hxs hys hm hn q) ?_
  exact gridGraph_isTwoConnected hm hn
    (fun i hi => ne_of_lt (hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
    (fun j hj => ne_of_lt (hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)))
theorem edgesCover_gridBoundary_ringSet {r : ℝ} (hr : 0 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxmono : ∀ i, i < m → xc i ≤ xc (i + 1)) (hymono : ∀ j, j < n → yc j ≤ yc (j + 1))
    (hx0 : xc 0 = -r) (hxm : xc m = r) (hy0 : yc 0 = -r) (hyn : yc n = r) :
    Graph.edgesCover segmentDrawing
        (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = ringSet r := by
  rw [edgesCover_gridBoundary hm hn hxmono hymono, ← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, Piece.seg, gridPt, hx0, hxm,
    hy0, hyn]
  rw [segment_symm ℝ (Plane.mk r r) (Plane.mk (-r) r),
    segment_symm ℝ (Plane.mk (-r) r) (Plane.mk (-r) (-r))]
  ext z
  simp only [Set.mem_union]
  tauto
theorem gridGraph_inner_cycle {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hx0 : xc 0 = -r) (hxm : xc m = r) (hy0 : yc 0 = -r) (hyn : yc n = r) :
    (gridGraph xc yc m n).IsCycleThrough (gridBoundaryLast xc yc m n)
        (gridBoundaryPt xc yc m n 0) (gridBoundaryPt xc yc m n (2 * m + 2 * n - 1))
        (gridBoundaryDetour xc yc m n) ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) = ringSet r ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast xc yc m n :: gridBoundaryDetour xc yc m n) ∩ modelCurve = ∅ := by
  have hcov := edgesCover_gridBoundary_ringSet (xc := xc) (yc := yc) hr hm hn
    (fun i hi => (coord_le_of_idx_le hxs (by omega) (by omega) (by omega)))
    (fun j hj => (coord_le_of_idx_le hys (by omega) (by omega) (by omega))) hx0 hxm hy0 hyn
  exact ⟨gridGraph_isCycleThrough_boundary hm hn hxs.injOn hys.injOn, hcov,
    by rw [hcov]; exact ringSet_disjoint_modelCurve hr1⟩
theorem mem_modelCurve_of_supNorm {z : Plane} (h : Plane.supNorm z = 1) : z ∈ modelCurve := h
theorem supNorm_mk (a b : ℝ) : Plane.supNorm (Plane.mk a b) = max |a| |b| := rfl
theorem gridVEdge_not_subset_modelCurve {i j : ℕ} (hxi : |xc i| < 1) (h1 : -1 ≤ yc j)
    (h2 : yc (j + 1) ≤ 1) (hlt : yc j < yc (j + 1)) :
    ¬ (gridVEdge xc yc i j).seg ⊆ modelCurve := by
  intro hsub
  set t : ℝ := (yc j + yc (j + 1)) / 2 with ht
  have hmem : Plane.mk (xc i) t ∈ (gridVEdge xc yc i j).seg := by
    refine mem_gridVEdge_seg_iff.2 ⟨Plane.mk_zero _ _, ?_⟩
    rw [Plane.mk_one, segment_eq_Icc hlt.le]
    constructor <;> (rw [ht]; linarith)
  have hone : Plane.supNorm (Plane.mk (xc i) t) = 1 := hsub hmem
  rw [supNorm_mk] at hone
  have habs : |t| < 1 := by
    rw [abs_lt]
    constructor <;> (rw [ht]; linarith)
  rcases max_cases |xc i| |t| with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hone <;> linarith
theorem gridGraph_full_square_aligned_ends (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hxs : StrictMonoOn xc (Set.Iic m)) (hys : StrictMonoOn yc (Set.Iic n))
    (hx0 : xc 0 = -1) (hxm : xc m = 1) (hy0 : yc 0 = -1) (hyn : yc n = 1)
    {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    gridPt xc yc i 0 ∈ modelCurve ∧ gridPt xc yc i n ∈ modelCurve ∧
      gridPt xc yc i 0 0 = gridPt xc yc i n 0 ∧
      (∃ P ∈ E(gridGraph xc yc m n),
        (gridPt xc yc i 0 = P.1 ∨ gridPt xc yc i 0 = P.2) ∧ ¬ P.seg ⊆ modelCurve) ∧
      (∃ P ∈ E(gridGraph xc yc m n),
        (gridPt xc yc i n = P.1 ∨ gridPt xc yc i n = P.2) ∧ ¬ P.seg ⊆ modelCurve) := by
  have hxi_lo : -1 < xc i := by
    rw [← hx0]; exact hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  have hxi_hi : xc i < 1 := by
    rw [← hxm]; exact hxs (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  have hxi : |xc i| < 1 := abs_lt.2 ⟨hxi_lo, hxi_hi⟩
  have hymono : ∀ a b : ℕ, a ≤ b → b ≤ n → yc a ≤ yc b := fun a b hab hb =>
    coord_le_of_idx_le hys (by omega) (Set.mem_Iic.2 hb) hab
  have hbot : gridPt xc yc i 0 ∈ modelCurve := by
    refine mem_modelCurve_of_supNorm ?_
    rw [gridPt, supNorm_mk, hy0]
    simp only [abs_neg, abs_one]
    exact max_eq_right hxi.le
  have htop : gridPt xc yc i n ∈ modelCurve := by
    refine mem_modelCurve_of_supNorm ?_
    rw [gridPt, supNorm_mk, hyn, abs_one]
    exact max_eq_right hxi.le
  refine ⟨hbot, htop, by simp only [gridPt, Plane.mk_zero], ?_, ?_⟩
  ·
    refine ⟨gridVEdge xc yc i 0, gridVEdge_mem_gridEdges (by omega) (by omega) hm,
      Or.inl rfl, ?_⟩
    refine gridVEdge_not_subset_modelCurve hxi (by rw [hy0]) ?_ ?_
    · rw [← hyn]; exact hymono 1 n (by omega) le_rfl
    · exact hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  ·
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨gridVEdge xc yc i k, gridVEdge_mem_gridEdges (by omega) (by omega) hm,
      Or.inr rfl, ?_⟩
    refine gridVEdge_not_subset_modelCurve hxi ?_ (by rw [hyn]) ?_
    · rw [← hy0]; exact hymono 0 k (by omega) (by omega)
    · exact hys (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
theorem end_mem_vertexSet_meshGraph {N : ℕ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ meshSegments N fresh) {z : Plane} (hz : z = R.1 ∨ z = R.2) :
    z ∈ V(meshGraph N fresh anchors) := by
  obtain ⟨Q, hQ, -, hend⟩ :=
    subdivide_preserves_end (meshPoints N fresh anchors) ⟨R, hR, subset_rfl, hz⟩
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, (orientPiece_ends Q z).2 hend⟩
theorem supNorm_eq_of_isLink_of_fresh_nil {N : ℕ} (hN : 2 ≤ N) {anchors : List Plane}
    {P : Piece} {x y : Plane} (h : (meshGraph N [] anchors).IsLink P x y) :
    Plane.supNorm x = Plane.supNorm y := by
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source h.1
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨z, hz, -⟩
  · have hring : P.seg ⊆ ringSet r :=
      hsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    have h1 : Plane.supNorm P.1 = r := hring (left_mem_segment ℝ _ _)
    have h2 : Plane.supNorm P.2 = r := hring (right_mem_segment ℝ _ _)
    rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1.trans h2.symm, h2.trans h1.symm]
  · exact absurd hz (by simp)
theorem not_connected_meshGraph_of_fresh_nil {N : ℕ} (hN : 2 ≤ N) (anchors : List Plane) :
    ¬ (meshGraph N [] anchors).Connected := by
  intro hconn
  have hinv : ∀ {u v : Plane}, (meshGraph N [] anchors).Reaches u v →
      Plane.supNorm u = Plane.supNorm v := by
    rintro u v ⟨W, hW⟩
    induction hW with
    | nil => rfl
    | cons hl _ ih => exact (supNorm_eq_of_isLink_of_fresh_nil hN hl).trans ih
  have houter : (Plane.mk 1 1 : Plane) ∈ V(meshGraph N [] anchors) :=
    end_mem_vertexSet_meshGraph (R := (Plane.mk 1 1, Plane.mk (-1) 1))
      (outer_ringPieces_mem hN (by simp [ringPieces])) (Or.inl rfl)
  have hinner : (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹) : Plane) ∈ V(meshGraph N [] anchors) :=
    end_mem_vertexSet_meshGraph
      (R := (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹), Plane.mk (-(N : ℝ)⁻¹) ((N : ℝ)⁻¹)))
      (mem_meshSegments.2 (Or.inl ⟨(N : ℝ)⁻¹, inv_mem_meshRadii hN, by simp [ringPieces]⟩))
      (Or.inl rfl)
  have heq := hinv (hconn.reaches houter hinner)
  rw [supNorm_mk, supNorm_mk, abs_one, max_self, abs_of_nonneg (inv_cast_pos hN).le,
    max_self] at heq
  exact absurd heq.symm (ne_of_lt (inv_cast_lt_one hN))
theorem not_isTwoConnected_squareMesh_of_fresh_nil (δ : ℝ) (anchors : List Plane) :
    ¬ (squareMesh δ [] anchors).IsTwoConnected := fun h =>
  not_connected_meshGraph_of_fresh_nil (two_le_meshCount δ) anchors h.connected
end Schoenflies
namespace Graph
variable {α β : Type*} {G : Graph α β}
theorem IsPath.append_of_disjoint : ∀ {u v : α} {W₁ : List β}, G.IsPath u W₁ v →
    ∀ {w : α} {W₂ : List β}, G.IsPath v W₂ w →
      (∀ x ∈ G.walkVertices u W₁, x ∈ G.walkVertices v W₂ → x = v) →
      G.IsPath u (W₁ ++ W₂) w := by
  intro u v W₁ h₁
  induction h₁ with
  | nil hx => intro w W₂ h₂ _; simpa using h₂
  | @cons u₀ w₀ v₀ e W hl hW hfresh ih =>
    intro w W₂ h₂ hdisj
    refine IsPath.cons hl (ih h₂ fun x hx hx2 =>
      hdisj x (mem_walkVertices_cons_of_mem hl hx) hx2) ?_
    intro hmem
    rw [walkVertices] at hmem
    simp only [List.append_eq, coveredVertices_append, Set.mem_insert_iff,
      Set.mem_union] at hmem
    rcases hmem with hu | hcov
    · exact hfresh (hu ▸ mem_walkVertices_self)
    rcases hcov with hcov | hcov
    · exact hfresh (mem_walkVertices_of_mem_covered hcov)
    ·
      have : u₀ = v₀ :=
        hdisj u₀ mem_walkVertices_self (mem_walkVertices_of_mem_covered hcov)
      exact absurd (IsPath.eq_nil_of_eq (this ▸ IsPath.cons hl hW hfresh)) (by simp)
theorem IsPath.cons_cases {u v : α} {e : β} {W : List β} (h : G.IsPath u (e :: W) v) :
    ∃ w, G.IsLink e u w ∧ G.IsPath w W v ∧ u ∉ G.walkVertices w W := by
  cases h with
  | cons hl hW hfresh => exact ⟨_, hl, hW, hfresh⟩
end Graph
namespace Schoenflies
public def SubdividesToPath (pieces : List Piece) (points : List Plane) : Prop :=
  ∀ P ∈ pieces, P.Nondeg → ∃ W : List Piece,
    (overlayGraph pieces points).IsPath P.1 W P.2 ∧
      ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg)
theorem walkVertices_subset_of_edges {pieces : List Piece} {points : List Plane}
    {A : Set Plane} {u : Plane} {W : List Piece} (hu : u ∈ A) (hW : ∀ Q ∈ W, Q.seg ⊆ A)
    {x : Plane} (hx : x ∈ (overlayGraph pieces points).walkVertices u W) : x ∈ A := by
  rcases Graph.mem_walkVertices_iff.1 hx with rfl | ⟨Q, hQ, hinc⟩
  · exact hu
  · obtain ⟨y, -, hends⟩ := hinc
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hW Q hQ (left_mem_segment ℝ _ _), hW Q hQ (right_mem_segment ℝ _ _)]
theorem edgesCover_eq_seg {pieces : List Piece} {points : List Plane} {P : Piece}
    (hP : P ∈ pieces) {W : List Piece}
    (hW : ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg)) :
    Graph.edgesCover segmentDrawing W = P.seg := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact ((hW Q).1 hQ).2 hzQ
  · intro z hz
    obtain ⟨Q, hQ, hzQ, hsub⟩ := subdivide_covers_source points pieces P hP z hz
    refine Graph.mem_edgesCover ((hW (orientPiece Q)).2
      ⟨mem_overlayPieces.2 ⟨Q, hQ, rfl⟩, by rwa [orientPiece_seg]⟩) ?_
    rw [edgeArc_segmentDrawing, orientPiece_seg]
    exact hzQ
public def sideT : Piece := (Plane.mk 1 1, Plane.mk (-1) 1)
public def sideL : Piece := (Plane.mk (-1) 1, Plane.mk (-1) (-1))
public def sideB : Piece := (Plane.mk (-1) (-1), Plane.mk 1 (-1))
public def sideR : Piece := (Plane.mk 1 (-1), Plane.mk 1 1)
theorem sideT_mem_ringPieces : sideT ∈ ringPieces 1 := by simp [ringPieces, sideT]
theorem sideL_mem_ringPieces : sideL ∈ ringPieces 1 := by simp [ringPieces, sideL]
theorem sideB_mem_ringPieces : sideB ∈ ringPieces 1 := by simp [ringPieces, sideB]
theorem sideR_mem_ringPieces : sideR ∈ ringPieces 1 := by simp [ringPieces, sideR]
theorem mem_sideT {x : Plane} (h : x ∈ sideT.seg) : x 1 = 1 := (mem_segment_horiz.1 h).1
theorem mem_sideB {x : Plane} (h : x ∈ sideB.seg) : x 1 = -1 := (mem_segment_horiz.1 h).1
theorem mem_sideL {x : Plane} (h : x ∈ sideL.seg) : x 0 = -1 := (mem_segment_vert.1 h).1
theorem mem_sideR {x : Plane} (h : x ∈ sideR.seg) : x 0 = 1 := (mem_segment_vert.1 h).1
theorem sideT_inter_sideL {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideL.seg) :
    x = Plane.mk (-1) 1 :=
  plane_eq_of_coords (by rw [mem_sideL h', Plane.mk_zero]) (by rw [mem_sideT h, Plane.mk_one])
theorem sideL_inter_sideB {x : Plane} (h : x ∈ sideL.seg) (h' : x ∈ sideB.seg) :
    x = Plane.mk (-1) (-1) :=
  plane_eq_of_coords (by rw [mem_sideL h, Plane.mk_zero]) (by rw [mem_sideB h', Plane.mk_one])
theorem sideB_inter_sideR {x : Plane} (h : x ∈ sideB.seg) (h' : x ∈ sideR.seg) :
    x = Plane.mk 1 (-1) :=
  plane_eq_of_coords (by rw [mem_sideR h', Plane.mk_zero]) (by rw [mem_sideB h, Plane.mk_one])
theorem sideT_inter_sideR {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideR.seg) :
    x = Plane.mk 1 1 :=
  plane_eq_of_coords (by rw [mem_sideR h', Plane.mk_zero]) (by rw [mem_sideT h, Plane.mk_one])
theorem sideT_disjoint_sideB {x : Plane} (h : x ∈ sideT.seg) (h' : x ∈ sideB.seg) : False := by
  have := (mem_sideT h).symm.trans (mem_sideB h'); norm_num at this
theorem sideL_disjoint_sideR {x : Plane} (h : x ∈ sideL.seg) (h' : x ∈ sideR.seg) : False := by
  have := (mem_sideL h).symm.trans (mem_sideR h'); norm_num at this
theorem sides_cover : sideT.seg ∪ sideL.seg ∪ sideB.seg ∪ sideR.seg = modelCurve := by
  rw [← ringSet_one, ← cover_ringPieces zero_le_one]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, sideT, sideL, sideB, sideR]
  ext z
  simp only [Set.mem_union]
  tauto
theorem side_seg_subset_modelCurve {P : Piece}
    (h : P = sideT ∨ P = sideL ∨ P = sideB ∨ P = sideR) : P.seg ⊆ modelCurve := by
  rw [← sides_cover]
  rcases h with rfl | rfl | rfl | rfl
  exacts [fun x hx => Or.inl (Or.inl (Or.inl hx)), fun x hx => Or.inl (Or.inl (Or.inr hx)),
    fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inr hx]
theorem meshGraph_outer_cycle {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors)) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve := by
  have hmemT := outer_ringPieces_mem (fresh := fresh) hN sideT_mem_ringPieces
  have hmemL := outer_ringPieces_mem (fresh := fresh) hN sideL_mem_ringPieces
  have hmemB := outer_ringPieces_mem (fresh := fresh) hN sideB_mem_ringPieces
  have hmemR := outer_ringPieces_mem (fresh := fresh) hN sideR_mem_ringPieces
  obtain ⟨WT, hpT, hcT⟩ := hsub _ hmemT (ringPieces_nondeg one_pos _ sideT_mem_ringPieces)
  obtain ⟨WL, hpL, hcL⟩ := hsub _ hmemL (ringPieces_nondeg one_pos _ sideL_mem_ringPieces)
  obtain ⟨WB, hpB, hcB⟩ := hsub _ hmemB (ringPieces_nondeg one_pos _ sideB_mem_ringPieces)
  obtain ⟨WR, hpR, hcR⟩ := hsub _ hmemR (ringPieces_nondeg one_pos _ sideR_mem_ringPieces)
  have hsegT : ∀ Q ∈ WT, Q.seg ⊆ sideT.seg := fun Q hQ => ((hcT Q).1 hQ).2
  have hsegL : ∀ Q ∈ WL, Q.seg ⊆ sideL.seg := fun Q hQ => ((hcL Q).1 hQ).2
  have hsegB : ∀ Q ∈ WB, Q.seg ⊆ sideB.seg := fun Q hQ => ((hcB Q).1 hQ).2
  have hsegR : ∀ Q ∈ WR, Q.seg ⊆ sideR.seg := fun Q hQ => ((hcR Q).1 hQ).2
  have hVT : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideT.1 WT, x ∈ sideT.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegT hx
  have hVL : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideL.1 WL, x ∈ sideL.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegL hx
  have hVB : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideB.1 WB, x ∈ sideB.seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegB hx
  have hp1 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 (WT ++ WL) sideL.2 :=
    hpT.append_of_disjoint hpL fun x hx hx2 => sideT_inter_sideL (hVT x hx) (hVL x hx2)
  have hV1 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      sideT.1 (WT ++ WL), x ∈ sideT.seg ∪ sideL.seg := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    exacts [(hsegT Q h).trans Set.subset_union_left, (hsegL Q h).trans Set.subset_union_right]
  have hp2 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 ((WT ++ WL) ++ WB) sideB.2 := by
    refine hp1.append_of_disjoint hpB fun x hx hx2 => ?_
    rcases hV1 x hx with h | h
    · exact absurd (sideT_disjoint_sideB h (hVB x hx2)) not_false
    · exact sideL_inter_sideB h (hVB x hx2)
  have hV2 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      sideT.1 ((WT ++ WL) ++ WB), x ∈ sideT.seg ∪ sideL.seg ∪ sideB.seg := by
    refine fun x hx => walkVertices_subset_of_edges
      (Or.inl (Or.inl (left_mem_segment ℝ _ _))) (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · rcases List.mem_append.1 h with h' | h'
      exacts [(hsegT Q h').trans (Set.subset_union_left.trans Set.subset_union_left),
        (hsegL Q h').trans (Set.subset_union_right.trans Set.subset_union_left)]
    · exact (hsegB Q h).trans Set.subset_union_right
  have hRne : sideR.1 ≠ sideR.2 := ringPieces_nondeg one_pos _ sideR_mem_ringPieces
  have hWRne : WR ≠ [] := by
    rintro rfl
    exact hRne hpR.isWalk.eq_of_nil
  obtain ⟨eR, L, hL⟩ := List.exists_cons_of_ne_nil
    (show WR.reverse ≠ [] by simpa using hWRne)
  have hpRrev := hpR.reverse
  rw [hL] at hpRrev
  obtain ⟨w, hlink, htail, hfr⟩ := hpRrev.cons_cases
  have heRmem : eR ∈ WR := by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_self ..
  have hLmem : ∀ Q ∈ L, Q ∈ WR := fun Q hQ => by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_of_mem _ hQ
  have hwR : w ∈ sideR.seg := by
    rcases hlink.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hsegR eR heRmem (right_mem_segment ℝ _ _),
      hsegR eR heRmem (left_mem_segment ℝ _ _)]
  have hVRtail : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices w L, x ∈ sideR.seg := fun x hx =>
    walkVertices_subset_of_edges hwR (fun Q hQ => hsegR Q (hLmem Q hQ)) hx
  have hrevV : (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices sideB.2 L.reverse
      = (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices w L :=
    htail.isWalk.reverse_walkVertices
  have hp3 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      sideT.1 (((WT ++ WL) ++ WB) ++ L.reverse) w := by
    refine hp2.append_of_disjoint htail.reverse fun x hx hx2 => ?_
    rw [hrevV] at hx2
    have hxR : x ∈ sideR.seg := hVRtail x hx2
    rcases hV2 x hx with (h | h) | h
    · refine absurd (show sideR.2 ∈ (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices w L from ?_) hfr
      rwa [show sideR.2 = x from (sideT_inter_sideR h hxR).symm]
    · exact absurd (sideL_disjoint_sideR h hxR) not_false
    · exact sideB_inter_sideR h hxR
  have hnondegR : eR.Nondeg :=
    meshGraph_edge_nondeg (anchors := anchors) hN hfresh ((hcR eR).1 heRmem).1
  have hnotT : eR ∉ WT := fun hmem => hnondegR (by
    have h1 := sideT_inter_sideR (hsegT eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := sideT_inter_sideR (hsegT eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotL : eR ∉ WL := fun hmem =>
    sideL_disjoint_sideR (hsegL eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
  have hnotB : eR ∉ WB := fun hmem => hnondegR (by
    have h1 := sideB_inter_sideR (hsegB eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := sideB_inter_sideR (hsegB eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotLrev : eR ∉ L.reverse := by
    have hnodup : (eR :: L).Nodup := hL ▸ hpR.reverse.nodup
    rw [List.mem_reverse]
    exact (List.nodup_cons.1 hnodup).1
  have hnotD : eR ∉ ((WT ++ WL) ++ WB) ++ L.reverse := by
    intro hmem
    rcases List.mem_append.1 hmem with h | h
    · rcases List.mem_append.1 h with h' | h'
      · rcases List.mem_append.1 h' with h'' | h''
        exacts [hnotT h'', hnotL h'']
      · exact hnotB h'
    · exact hnotLrev h
  have hmT : sideT.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inl rfl)
  have hmL : sideL.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inl rfl))
  have hmB : sideB.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inr (Or.inl rfl)))
  have hmR : sideR.seg ⊆ modelCurve := side_seg_subset_modelCurve (Or.inr (Or.inr (Or.inr rfl)))
  have hsegsAll : ∀ Q ∈ eR :: (((WT ++ WL) ++ WB) ++ L.reverse), Q.seg ⊆ modelCurve := by
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | h
    · exact (hsegR Q heRmem).trans hmR
    rcases List.mem_append.1 h with h' | h'
    · rcases List.mem_append.1 h' with h'' | h''
      · rcases List.mem_append.1 h'' with h3 | h3
        exacts [(hsegT Q h3).trans hmT, (hsegL Q h3).trans hmL]
      · exact (hsegB Q h'').trans hmB
    · exact (hsegR Q (hLmem Q (List.mem_reverse.1 h'))).trans hmR
  have hthird : sideT.2 ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices sideT.1 (((WT ++ WL) ++ WB) ++ L.reverse) :=
    Graph.walkVertices_mono
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)))
      hpT.isWalk.target_mem_walkVertices
  have hne₁ : sideT.2 ≠ sideT.1 := mk_ne_mk_of_fst (by norm_num)
  have hne₂ : sideT.2 ≠ w := by
    intro h
    have := mem_sideR (h ▸ hwR)
    rw [sideT, Plane.mk_zero] at this
    norm_num at this
  refine ⟨eR, sideT.1, w, sideT.2, ((WT ++ WL) ++ WB) ++ L.reverse,
    ⟨⟨hlink, hp3, hnotD⟩, hthird, hne₁, hne₂⟩, hsegsAll, ?_⟩
  have hcovT : Graph.edgesCover segmentDrawing WT = sideT.seg := edgesCover_eq_seg hmemT hcT
  have hcovL : Graph.edgesCover segmentDrawing WL = sideL.seg := edgesCover_eq_seg hmemL hcL
  have hcovB : Graph.edgesCover segmentDrawing WB = sideB.seg := edgesCover_eq_seg hmemB hcB
  have hcovR : Graph.edgesCover segmentDrawing WR = sideR.seg := edgesCover_eq_seg hmemR hcR
  refine subset_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact hsegsAll Q hQ hzQ
  · rw [← sides_cover] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · rw [← hcovT] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hQ)))) hzQ
    · rw [← hcovL] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hQ)))) hzQ
    · rw [← hcovB] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ hQ))) hzQ
    · rw [← hcovR] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      rw [← List.mem_reverse, hL] at hQ
      rcases List.mem_cons.1 hQ with rfl | hQ'
      · exact Graph.mem_edgesCover List.mem_cons_self hzQ
      · exact Graph.mem_edgesCover (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_reverse.2 hQ'))) hzQ
theorem squareMesh_outer_cycle_of_subdividesToPath {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments (meshCount δ) fresh)
      (meshPoints (meshCount δ) fresh anchors)) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (squareMesh δ fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  meshGraph_outer_cycle (two_le_meshCount δ) hfresh anchors hsub
theorem squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane)
    (hsub : SubdividesToPath (meshSegments (meshCount δ) fresh)
      (meshPoints (meshCount δ) fresh anchors)) :
    ∃ (e : Piece) (u : Plane) (D : List Piece),
      ((squareMesh δ fresh anchors).cycleGraph u e D).IsTwoConnected ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve := by
  obtain ⟨e, u, v, x, D, hlc, -, hcov⟩ :=
    squareMesh_outer_cycle_of_subdividesToPath hfresh δ anchors hsub
  exact ⟨e, u, D, Graph.IsLongCycle.isTwoConnected hlc, hcov⟩
end Schoenflies
end


-- === MOD: Schoenflies.LocalGrid ===
section
open Metric Set
open scoped Graph
namespace Schoenflies
theorem supDist_le_dist (x y : Plane) : Plane.supDist x y ≤ dist x y := by
  rw [dist_eq_norm]
  exact Plane.supNorm_le_norm _
theorem dist_le_of_mem_modelCurve {x y : Plane} (hx : x ∈ modelCurve) (hy : y ∈ modelCurve) :
    dist x y ≤ 2 * Real.sqrt 2 := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  calc dist x y ≤ Real.sqrt 2 * Plane.supNorm (x - y) := dist_le_sqrt_two_mul_supNorm x y
    _ ≤ Real.sqrt 2 * (Plane.supNorm x + Plane.supNorm y) :=
        mul_le_mul_of_nonneg_left (supNorm_sub_le x y) hsq.le
    _ = 2 * Real.sqrt 2 := by
        rw [show Plane.supNorm x = 1 from hx, show Plane.supNorm y = 1 from hy]; ring
theorem freshDense_of_four_sqrt_two_le {fresh : List Plane} {δ : ℝ}
    (hδ : 4 * Real.sqrt 2 ≤ δ) : FreshDense fresh δ := by
  intro A hA _ x hx y hy
  have := dist_le_of_mem_modelCurve (hA hx).1 (hA hy).1
  linarith
theorem freshDense_not_isTwoConnected (anchors : List Plane) :
    ∃ δ : ℝ, 0 < δ ∧ FreshDense [] δ ∧ ¬ (squareMesh δ [] anchors).IsTwoConnected := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  exact ⟨4 * Real.sqrt 2, by linarith, freshDense_of_four_sqrt_two_le le_rfl,
    not_isTwoConnected_squareMesh_of_fresh_nil _ _⟩
theorem two_le_dist_side {P : Piece} (h : P = sideT ∨ P = sideB) : (2 : ℝ) ≤ dist P.1 P.2 := by
  refine le_trans (le_of_eq ?_) (supDist_le_dist P.1 P.2)
  rcases h with rfl | rfl <;>
    · simp only [sideT, sideB, Plane.supDist, Plane.supNorm, Plane.sub_apply]
      norm_num
theorem exists_side_avoiding (fresh : List Plane) (hsub : ∀ z ∈ fresh, ∀ w ∈ fresh, z = w) :
    ∃ P : Piece, (P = sideT ∨ P = sideB) ∧ ∀ z ∈ fresh, z ∉ P.seg := by
  by_cases hex : ∃ z, z ∈ fresh
  · obtain ⟨z, hz⟩ := hex
    by_cases hzT : z ∈ sideT.seg
    · refine ⟨sideB, Or.inr rfl, fun w hw hwB => ?_⟩
      have : w = z := hsub w hw z hz
      subst this
      exact sideT_disjoint_sideB hzT hwB
    · exact ⟨sideT, Or.inl rfl, fun w hw hwT => hzT (by rwa [← hsub w hw z hz])⟩
  · push Not at hex
    exact ⟨sideT, Or.inl rfl, fun z hz _ => absurd hz (hex z)⟩
theorem exists_two_distinct_fresh_of_freshDense {fresh : List Plane} {δ : ℝ}
    (hdense : FreshDense fresh δ) (hδ : δ < 4) : ∃ z ∈ fresh, ∃ w ∈ fresh, z ≠ w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP, havoid⟩ := exists_side_avoiding fresh hcon
  have hseg : P.seg ⊆ modelCurve \ {x | x ∈ fresh} := by
    intro x hx
    refine ⟨side_seg_subset_modelCurve ?_ hx, fun hmem => havoid x hmem hx⟩
    rcases hP with rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
  have := hdense P.seg hseg (convex_segment P.1 P.2).isPreconnected
    P.1 (left_mem_segment ℝ _ _) P.2 (right_mem_segment ℝ _ _)
  have := two_le_dist_side hP
  linarith
theorem supNorm_eq_one_iff_of_isLink {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w)
    {anchors : List Plane} {z : Plane} (hz : z ∈ fresh) {P : Piece} {x y : Plane}
    (h : (meshGraph N fresh anchors).IsLink P x y) (hx : x ≠ z) (hy : y ≠ z) :
    (Plane.supNorm x = 1 ↔ Plane.supNorm y = 1) := by
  obtain ⟨R, hR, hRsub⟩ := meshGraph_edge_source h.1
  have hends : (x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1) := h.2
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨u, hu, rfl⟩
  ·
    have hring : P.seg ⊆ ringSet r :=
      hRsub.trans (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr)
    have h1 : Plane.supNorm P.1 = r := hring (left_mem_segment ℝ _ _)
    have h2 : Plane.supNorm P.2 = r := hring (right_mem_segment ℝ _ _)
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [by rw [h1, h2], by rw [h1, h2]]
  ·
    rw [hsub u hu z hz] at hRsub
    have hspoke : ∀ q ∈ (spokePiece N z).seg, Plane.supNorm q = 1 → q = z := by
      intro q hq hq1
      have : q ∈ (spokePiece N z).seg ∩ modelCurve := ⟨hq, hq1⟩
      rwa [spokePiece_inter_modelCurve hN (hfresh z hz)] at this
    have hne : ∀ q, (q = P.1 ∨ q = P.2) → q ≠ z → Plane.supNorm q ≠ 1 := by
      rintro q (rfl | rfl) hqz hq1
      exacts [hqz (hspoke _ (hRsub (left_mem_segment ℝ _ _)) hq1),
        hqz (hspoke _ (hRsub (right_mem_segment ℝ _ _)) hq1)]
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun hc => absurd hc (hne _ (Or.inl rfl) hx),
        fun hc => absurd hc (hne _ (Or.inr rfl) hy)⟩
    · exact ⟨fun hc => absurd hc (hne _ (Or.inr rfl) hx),
        fun hc => absurd hc (hne _ (Or.inl rfl) hy)⟩
theorem corner_mem_vertexSet_meshGraph {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane}
    {R : Piece} (hR : R ∈ ringPieces 1) : R.1 ∈ V(meshGraph N fresh anchors) :=
  end_mem_vertexSet_meshGraph (outer_ringPieces_mem hN hR) (Or.inl rfl)
theorem supNorm_corner_pp : Plane.supNorm (Plane.mk (1 : ℝ) (1 : ℝ)) = 1 := by
  simp [Plane.supNorm]
theorem supNorm_corner_mm : Plane.supNorm (Plane.mk (-1 : ℝ) (-1 : ℝ)) = 1 := by
  simp [Plane.supNorm]
theorem exists_outer_vertex_ne {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} (z : Plane) :
    ∃ c : Plane, c ∈ V(meshGraph N fresh anchors) ∧ Plane.supNorm c = 1 ∧ c ≠ z := by
  by_cases h : (Plane.mk (1 : ℝ) (1 : ℝ)) = z
  · refine ⟨Plane.mk (-1 : ℝ) (-1 : ℝ), corner_mem_vertexSet_meshGraph (fresh := fresh)
      (anchors := anchors) hN (R := (Plane.mk (-1) (-1), Plane.mk 1 (-1))) (by simp [ringPieces]),
      supNorm_corner_mm, ?_⟩
    rw [← h]
    exact mk_ne_mk_of_fst (by norm_num)
  · exact ⟨Plane.mk (1 : ℝ) (1 : ℝ), corner_mem_vertexSet_meshGraph (fresh := fresh)
      (anchors := anchors) hN (R := (Plane.mk 1 1, Plane.mk (-1) 1)) (by simp [ringPieces]),
      supNorm_corner_pp, h⟩
theorem exists_inner_vertex {N : ℕ} (hN : 2 ≤ N) {fresh anchors : List Plane} :
    ∃ c : Plane, c ∈ V(meshGraph N fresh anchors) ∧ Plane.supNorm c ≠ 1 := by
  refine ⟨Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹),
    end_mem_vertexSet_meshGraph
      (R := (Plane.mk ((N : ℝ)⁻¹) ((N : ℝ)⁻¹), Plane.mk (-(N : ℝ)⁻¹) ((N : ℝ)⁻¹)))
      (mem_meshSegments.2 (Or.inl ⟨(N : ℝ)⁻¹, inv_mem_meshRadii hN, by simp [ringPieces]⟩))
      (Or.inl rfl), ?_⟩
  rw [supNorm_mk, abs_of_nonneg (inv_cast_pos hN).le, max_self]
  exact ne_of_lt (inv_cast_lt_one hN)
theorem not_isTwoConnected_meshGraph_of_fresh_subsingleton {N : ℕ} (hN : 2 ≤ N)
    {fresh : List Plane} (hfresh : ∀ u ∈ fresh, u ∈ modelCurve)
    (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w) (anchors : List Plane) :
    ¬ (meshGraph N fresh anchors).IsTwoConnected := by
  by_cases hex : ∃ z, z ∈ fresh
  swap
  · push Not at hex
    obtain rfl : fresh = [] := List.eq_nil_iff_forall_not_mem.2 hex
    exact fun h => not_connected_meshGraph_of_fresh_nil hN anchors h.connected
  obtain ⟨z, hz⟩ := hex
  intro h2
  have hinv : ∀ {u v : Plane}, ((meshGraph N fresh anchors).deleteVerts {z}).Reaches u v →
      (Plane.supNorm u = 1 ↔ Plane.supNorm v = 1) := by
    rintro u v ⟨W, hW⟩
    induction hW with
    | nil => exact Iff.rfl
    | @cons a b c e W hl _ ih =>
      rw [Graph.deleteVerts_isLink] at hl
      exact (supNorm_eq_one_iff_of_isLink hN hfresh hsub hz hl.1
        (by simpa using hl.2.1) (by simpa using hl.2.2)).trans ih
  obtain ⟨c, hcV, hc1, hcz⟩ := exists_outer_vertex_ne (fresh := fresh) (anchors := anchors) hN z
  obtain ⟨d, hdV, hd1⟩ := exists_inner_vertex (fresh := fresh) (anchors := anchors) hN
  have hdz : d ≠ z := by
    rintro rfl
    exact hd1 (hfresh d hz)
  have := hinv ((h2.deleteVerts_connected' z).reaches
    (Graph.mem_deleteVerts_singleton_of_ne hcV hcz)
    (Graph.mem_deleteVerts_singleton_of_ne hdV hdz))
  exact hd1 (this.1 hc1)
theorem not_isTwoConnected_squareMesh_of_fresh_subsingleton {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (hsub : ∀ u ∈ fresh, ∀ w ∈ fresh, u = w)
    (δ : ℝ) (anchors : List Plane) : ¬ (squareMesh δ fresh anchors).IsTwoConnected :=
  not_isTwoConnected_meshGraph_of_fresh_subsingleton (two_le_meshCount δ) hfresh hsub anchors
end Schoenflies
namespace Graph
variable {α β : Type*} {H K : Graph α β}
theorem Connected.of_spanning_le (hH : H.Connected) (hHK : H ≤ K) (hV : V(K) ⊆ V(H)) :
    K.Connected := by
  obtain ⟨u, hu⟩ := hH.nonempty
  exact Connected.of_hub (hHK.vertexSet_mono hu) fun x hx => (hH.reaches hu (hV hx)).mono hHK
theorem IsTwoConnected.of_le_of_vertexSet_subset (hH : H.IsTwoConnected) (hHK : H ≤ K)
    (hV : V(K) ⊆ V(H)) : K.IsTwoConnected where
  hasThreeVertices := hH.hasThreeVertices.mono hHK.vertexSet_mono
  connected := hH.connected.of_spanning_le hHK hV
  deleteVerts_connected := fun x _ =>
    (hH.deleteVerts_connected' x).of_spanning_le (deleteVerts_mono hHK _) (by
      simp only [vertexSet_deleteVerts]
      exact Set.sdiff_subset_sdiff_left hV)
end Graph
namespace Schoenflies
public noncomputable def uniformCoord (a h : ℝ) (i : ℕ) : ℝ := a + i * h
@[simp] theorem uniformCoord_zero (a h : ℝ) : uniformCoord a h 0 = a := by
  simp [uniformCoord]
theorem uniformCoord_strictMono {h : ℝ} (hh : 0 < h) (a : ℝ) :
    StrictMono (uniformCoord a h) := by
  intro i j hij
  have hlt : (i : ℝ) < j := by exact_mod_cast hij
  have := mul_lt_mul_of_pos_right hlt hh
  simp only [uniformCoord]
  linarith
theorem uniformCoord_le {h : ℝ} (hh : 0 < h) (a : ℝ) {i j : ℕ} (hij : i ≤ j) :
    uniformCoord a h i ≤ uniformCoord a h j := (uniformCoord_strictMono hh a).monotone hij
theorem abs_sub_lt_of_avoiding {a h : ℝ} (hh : 0 < h) {k : ℕ} {I : Set ℝ}
    (hI : IsPreconnected I) (hIsub : I ⊆ Set.Icc a (a + k * h))
    (havoid : ∀ i ≤ k, uniformCoord a h i ∉ I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |x - y| < h := by
  have key : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → v - u < h := by
    intro u hu v hv huv
    by_contra hcon
    push Not at hcon
    have hua : a ≤ u := (hIsub hu).1
    have hq0 : 0 ≤ (u - a) / h := div_nonneg (by linarith) hh.le
    set i : ℕ := ⌈(u - a) / h⌉₊ with hi
    have hile : (u - a) / h ≤ (i : ℝ) := Nat.le_ceil _
    have hilt : (i : ℝ) < (u - a) / h + 1 := Nat.ceil_lt_add_one hq0
    have hcu : u ≤ uniformCoord a h i := by
      have := (div_le_iff₀ hh).1 hile
      simp only [uniformCoord]; linarith
    have hcv : uniformCoord a h i ≤ v := by
      have : (i : ℝ) * h < (u - a) + h := by
        have := mul_lt_mul_of_pos_right hilt hh
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hh), one_mul] at this
        linarith
      simp only [uniformCoord]; linarith
    have hik : i ≤ k := by
      have hvk : v ≤ a + k * h := (hIsub hv).2
      have : (i : ℝ) * h ≤ (k : ℝ) * h := by
        simp only [uniformCoord] at hcv; linarith
      have : (i : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right this hh
      exact_mod_cast this
    exact havoid i hik (hI.Icc_subset hu hv (Set.mem_Icc.2 ⟨hcu, hcv⟩))
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key x hx y hy hxy
  · rw [abs_of_nonneg (by linarith)]
    exact key y hy x hx hxy
variable {p : Plane} {s ε : ℝ} {k : ℕ}
public noncomputable def localGridX (p : Plane) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  uniformCoord (p 0 - s) (2 * s / k)
public noncomputable def localGridY (p : Plane) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  uniformCoord (p 1 - s) (2 * s / k)
public noncomputable def localGridEdges (p : Plane) (s : ℝ) (k : ℕ) : List Piece :=
  gridEdges (localGridX p s k) (localGridY p s k) k k
public noncomputable def localGrid (p : Plane) (s : ℝ) (k : ℕ) : Graph Plane Piece :=
  gridGraph (localGridX p s k) (localGridY p s k) k k
theorem localGrid_eq (p : Plane) (s : ℝ) (k : ℕ) :
    localGrid p s k = pieceListGraph (localGridEdges p s k) := rfl
theorem localGrid_step_pos (hs : 0 < s) (hk : 1 ≤ k) : 0 < 2 * s / (k : ℝ) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity
theorem localGridX_strictMono (hs : 0 < s) (hk : 1 ≤ k) :
    StrictMono (localGridX p s k) := uniformCoord_strictMono (localGrid_step_pos hs hk) _
theorem localGridY_strictMono (hs : 0 < s) (hk : 1 ≤ k) :
    StrictMono (localGridY p s k) := uniformCoord_strictMono (localGrid_step_pos hs hk) _
@[simp] theorem localGridX_zero (p : Plane) (s : ℝ) (k : ℕ) :
    localGridX p s k 0 = p 0 - s := uniformCoord_zero _ _
@[simp] theorem localGridY_zero (p : Plane) (s : ℝ) (k : ℕ) :
    localGridY p s k 0 = p 1 - s := uniformCoord_zero _ _
theorem localGridX_last (hk : 1 ≤ k) : localGridX p s k k = p 0 + s := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact ne_of_gt this
  simp only [localGridX, uniformCoord]
  field_simp
  ring
theorem localGridY_last (hk : 1 ≤ k) : localGridY p s k k = p 1 + s := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact ne_of_gt this
  simp only [localGridY, uniformCoord]
  field_simp
  ring
theorem localGrid_isTwoConnected (hs : 0 < s) (hk : 1 ≤ k) :
    (localGrid p s k).IsTwoConnected :=
  gridGraph_isTwoConnected hk hk
    (fun i _ => ne_of_lt ((localGridX_strictMono hs hk) (Nat.lt_succ_self i)))
    (fun j _ => ne_of_lt ((localGridY_strictMono hs hk) (Nat.lt_succ_self j)))
theorem localGrid_subdivide_isTwoConnected (hs : 0 < s) (hk : 1 ≤ k) (points : List Plane) :
    (pieceListGraph (subdivide (localGridEdges p s k) points)).IsTwoConnected :=
  gridGraph_subdivide_isTwoConnected ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk points
theorem localGrid_isDrawing (hs : 0 < s) (hk : 1 ≤ k) :
    Graph.IsDrawing (localGrid p s k) segmentDrawing :=
  gridGraph_isDrawing ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk
theorem localGrid_outer_cycle (hs : 0 < s) (hk : 1 ≤ k) :
    (localGrid p s k).IsCycleThrough
        (gridBoundaryLast (localGridX p s k) (localGridY p s k) k k)
        (gridBoundaryPt (localGridX p s k) (localGridY p s k) k k 0)
        (gridBoundaryPt (localGridX p s k) (localGridY p s k) k k (2 * k + 2 * k - 1))
        (gridBoundaryDetour (localGridX p s k) (localGridY p s k) k k) ∧
      Graph.edgesCover segmentDrawing
          (gridBoundaryLast (localGridX p s k) (localGridY p s k) k k ::
            gridBoundaryDetour (localGridX p s k) (localGridY p s k) k k)
        = (segment ℝ (Plane.mk (p 0 - s) (p 1 - s)) (Plane.mk (p 0 + s) (p 1 - s)) ∪
            segment ℝ (Plane.mk (p 0 + s) (p 1 - s)) (Plane.mk (p 0 + s) (p 1 + s))) ∪
          (segment ℝ (Plane.mk (p 0 - s) (p 1 + s)) (Plane.mk (p 0 + s) (p 1 + s)) ∪
            segment ℝ (Plane.mk (p 0 - s) (p 1 - s)) (Plane.mk (p 0 - s) (p 1 + s))) := by
  have hxmono : ∀ i, i < k → localGridX p s k i ≤ localGridX p s k (i + 1) :=
    fun i _ => (localGridX_strictMono hs hk).monotone (Nat.le_succ i)
  have hymono : ∀ j, j < k → localGridY p s k j ≤ localGridY p s k (j + 1) :=
    fun j _ => (localGridY_strictMono hs hk).monotone (Nat.le_succ j)
  refine ⟨gridGraph_isCycleThrough_boundary hk hk
    (((localGridX_strictMono hs hk).strictMonoOn _).injOn)
    (((localGridY_strictMono hs hk).strictMonoOn _).injOn), ?_⟩
  rw [edgesCover_gridBoundary hk hk hxmono hymono]
  simp only [gridPt, localGridX_zero, localGridY_zero, localGridX_last hk, localGridY_last hk]
public def localGridCell (p : Plane) (s : ℝ) (k i j : ℕ) : Set Plane :=
  {z | z 0 ∈ Set.Icc (localGridX p s k i) (localGridX p s k (i + 1)) ∧
    z 1 ∈ Set.Icc (localGridY p s k j) (localGridY p s k (j + 1))}
theorem dist_le_of_supNorm_bounds {x y : Plane} {c : ℝ} (h0 : |x 0 - y 0| ≤ c)
    (h1 : |x 1 - y 1| ≤ c) : dist x y ≤ Real.sqrt 2 * c := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine le_trans (dist_le_sqrt_two_mul_supNorm x y) (mul_le_mul_of_nonneg_left ?_ hsq.le)
  simp only [Plane.supNorm, Plane.sub_apply]
  exact max_le h0 h1
theorem dist_lt_of_supNorm_bounds {x y : Plane} {c : ℝ} (h0 : |x 0 - y 0| < c)
    (h1 : |x 1 - y 1| < c) : dist x y < Real.sqrt 2 * c := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine lt_of_le_of_lt (dist_le_sqrt_two_mul_supNorm x y) (mul_lt_mul_of_pos_left ?_ hsq)
  simp only [Plane.supNorm, Plane.sub_apply]
  exact max_lt h0 h1
theorem dist_le_of_mem_localGridCell {i j : ℕ} {x y : Plane}
    (hx : x ∈ localGridCell p s k i j) (hy : y ∈ localGridCell p s k i j) :
    dist x y ≤ Real.sqrt 2 * (2 * s / k) := by
  have hstep : localGridX p s k (i + 1) - localGridX p s k i = 2 * s / k := by
    simp only [localGridX, uniformCoord]; push_cast; ring
  have hstep' : localGridY p s k (j + 1) - localGridY p s k j = 2 * s / k := by
    simp only [localGridY, uniformCoord]; push_cast; ring
  refine dist_le_of_supNorm_bounds ?_ ?_
  · rw [abs_le]
    constructor <;> [linarith [hx.1.1, hy.1.2]; linarith [hx.1.2, hy.1.1]]
  · rw [abs_le]
    constructor <;> [linarith [hx.2.1, hy.2.2]; linarith [hx.2.2, hy.2.1]]
theorem mem_cover_of_coord_eq (hs : 0 < s) (hk : 1 ≤ k) {z : Plane} {i : ℕ} (hi : i ≤ k)
    (hz : z ∈ Plane.closedSquare p s) (hz0 : z 0 = localGridX p s k i) :
    z ∈ cover (localGridEdges p s k) := by
  have hymono : ∀ j, j < k → localGridY p s k j ≤ localGridY p s k (j + 1) :=
    fun j _ => (localGridY_strictMono hs hk).monotone (Nat.le_succ j)
  have hbounds := Plane.closedSquare_eq_inter p s ▸ hz
  obtain ⟨-, h3, h4⟩ : _ ∧ (p 1 - s ≤ z 1) ∧ (z 1 ≤ p 1 + s) := hbounds
  have hmem : z ∈ segment ℝ (gridPt (localGridX p s k) (localGridY p s k) i 0)
      (gridPt (localGridX p s k) (localGridY p s k) i k) := by
    refine mem_segment_vert.2 ⟨hz0, ?_⟩
    rw [segment_eq_Icc ((localGridY_strictMono hs hk).monotone (Nat.zero_le k))]
    rw [localGridY_zero, localGridY_last hk]
    exact ⟨h3, h4⟩
  rw [← iUnion_gridVEdge_seg hk hymono i] at hmem
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hmem
  obtain ⟨j, hj, hzj⟩ := hmem
  exact mem_cover_iff.2 ⟨_, gridVEdge_mem_gridEdges hi hj hk, hzj⟩
theorem mem_cover_of_coord_eq' (hs : 0 < s) (hk : 1 ≤ k) {z : Plane} {j : ℕ} (hj : j ≤ k)
    (hz : z ∈ Plane.closedSquare p s) (hz1 : z 1 = localGridY p s k j) :
    z ∈ cover (localGridEdges p s k) := by
  have hxmono : ∀ i, i < k → localGridX p s k i ≤ localGridX p s k (i + 1) :=
    fun i _ => (localGridX_strictMono hs hk).monotone (Nat.le_succ i)
  have hbounds := Plane.closedSquare_eq_inter p s ▸ hz
  obtain ⟨⟨h1, h2⟩, -⟩ : ((p 0 - s ≤ z 0) ∧ (z 0 ≤ p 0 + s)) ∧ _ := hbounds
  have hmem : z ∈ segment ℝ (gridPt (localGridX p s k) (localGridY p s k) 0 j)
      (gridPt (localGridX p s k) (localGridY p s k) k j) := by
    refine mem_segment_horiz.2 ⟨hz1, ?_⟩
    rw [segment_eq_Icc ((localGridX_strictMono hs hk).monotone (Nat.zero_le k))]
    rw [localGridX_zero, localGridX_last hk]
    exact ⟨h1, h2⟩
  rw [← iUnion_gridHEdge_seg hk hxmono j] at hmem
  simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hmem
  obtain ⟨i, hi, hzi⟩ := hmem
  exact mem_cover_iff.2 ⟨_, gridHEdge_mem_gridEdges hi hj hk, hzi⟩
theorem dist_lt_of_avoiding_localGrid (hs : 0 < s) (hk : 1 ≤ k) {F : Set Plane}
    (hF : IsPreconnected F) (hFW : F ⊆ Plane.closedSquare p s)
    (havoid : ∀ z ∈ F, z ∉ cover (localGridEdges p s k)) {x y : Plane}
    (hx : x ∈ F) (hy : y ∈ F) : dist x y < Real.sqrt 2 * (2 * s / k) := by
  have hstep := localGrid_step_pos hs hk
  have hcoord : ∀ (m : Fin 2) (a : ℝ), (∀ i ≤ k, uniformCoord a (2 * s / k) i ∉
      ((fun z : Plane => z m) '' F)) →
      (∀ z ∈ F, a ≤ z m ∧ z m ≤ a + k * (2 * s / k)) →
      |x m - y m| < 2 * s / k := by
    intro m a havd hbd
    refine abs_sub_lt_of_avoiding hstep (hF.image _ (Plane.continuous_coord m).continuousOn)
      ?_ havd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_Icc.2 (hbd z hz)
  have hbdX : ∀ z ∈ F, (p 0 - s) ≤ z 0 ∧ z 0 ≤ (p 0 - s) + k * (2 * s / k) := by
    intro z hz
    have hbounds := Plane.closedSquare_eq_inter p s ▸ hFW hz
    obtain ⟨⟨h1, h2⟩, -⟩ : ((p 0 - s ≤ z 0) ∧ (z 0 ≤ p 0 + s)) ∧ _ := hbounds
    refine ⟨h1, ?_⟩
    have := localGridX_last (p := p) (s := s) hk
    simp only [localGridX, uniformCoord] at this
    linarith
  have hbdY : ∀ z ∈ F, (p 1 - s) ≤ z 1 ∧ z 1 ≤ (p 1 - s) + k * (2 * s / k) := by
    intro z hz
    have hbounds := Plane.closedSquare_eq_inter p s ▸ hFW hz
    obtain ⟨-, h3, h4⟩ : _ ∧ (p 1 - s ≤ z 1) ∧ (z 1 ≤ p 1 + s) := hbounds
    refine ⟨h3, ?_⟩
    have := localGridY_last (p := p) (s := s) hk
    simp only [localGridY, uniformCoord] at this
    linarith
  refine dist_lt_of_supNorm_bounds (hcoord 0 (p 0 - s) ?_ hbdX) (hcoord 1 (p 1 - s) ?_ hbdY)
  · rintro i hi ⟨z, hz, hzeq⟩
    exact havoid z hz (mem_cover_of_coord_eq hs hk hi (hFW hz)
      (by simpa [localGridX] using hzeq))
  · rintro j hj ⟨z, hz, hzeq⟩
    exact havoid z hz (mem_cover_of_coord_eq' hs hk hj (hFW hz)
      (by simpa [localGridY] using hzeq))
public noncomputable def localGridCount (s ε : ℝ) : ℕ := max 1 (⌈2 * Real.sqrt 2 * s / ε⌉₊ + 1)
theorem one_le_localGridCount (s ε : ℝ) : 1 ≤ localGridCount s ε := le_max_left _ _
theorem localGridCount_spec (hε : 0 < ε) :
    Real.sqrt 2 * (2 * s / (localGridCount s ε : ℕ)) < ε := by
  have hN : (1 : ℝ) ≤ (localGridCount s ε : ℕ) := by
    exact_mod_cast one_le_localGridCount s ε
  have hN0 : (0 : ℝ) < (localGridCount s ε : ℕ) := by linarith
  have h1 : 2 * Real.sqrt 2 * s / ε < ((localGridCount s ε : ℕ) : ℝ) := by
    calc 2 * Real.sqrt 2 * s / ε ≤ (⌈2 * Real.sqrt 2 * s / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈2 * Real.sqrt 2 * s / ε⌉₊ : ℝ) + 1 := by linarith
      _ ≤ ((localGridCount s ε : ℕ) : ℝ) := by
          exact_mod_cast le_max_right 1 (⌈2 * Real.sqrt 2 * s / ε⌉₊ + 1)
  rw [div_lt_iff₀ hε] at h1
  rw [mul_div_assoc', div_lt_iff₀ hN0]
  linarith
theorem localGrid_fine (hs : 0 < s) (hε : 0 < ε) :
    (localGrid p s (localGridCount s ε)).IsTwoConnected ∧
      Graph.IsDrawing (localGrid p s (localGridCount s ε)) segmentDrawing ∧
      ∀ i j : ℕ, ∀ x ∈ localGridCell p s (localGridCount s ε) i j,
        ∀ y ∈ localGridCell p s (localGridCount s ε) i j, dist x y < ε := by
  have hk := one_le_localGridCount s ε
  refine ⟨localGrid_isTwoConnected hs hk, localGrid_isDrawing hs hk, fun i j x hx y hy => ?_⟩
  exact lt_of_le_of_lt (dist_le_of_mem_localGridCell hx hy) (localGridCount_spec hε)
end Schoenflies
end


-- === MOD: Schoenflies.GridAttach ===
section
open Metric Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G H : Graph α β} {u v x y : α} {e : β} {X : Set α}
public def SameLinks (G H : Graph α β) : Prop :=
  V(G) = V(H) ∧ ∀ x y, (∃ e, G.IsLink e x y) ↔ (∃ e, H.IsLink e x y)
namespace SameLinks
theorem refl (G : Graph α β) : SameLinks G G := ⟨rfl, fun _ _ => Iff.rfl⟩
theorem symm (h : SameLinks G H) : SameLinks H G := ⟨h.1.symm, fun x y => (h.2 x y).symm⟩
theorem vertexSet (h : SameLinks G H) : V(G) = V(H) := h.1
theorem deleteVerts (h : SameLinks G H) (X : Set α) :
    SameLinks (G.deleteVerts X) (H.deleteVerts X) := by
  refine ⟨by rw [vertexSet_deleteVerts, vertexSet_deleteVerts, h.1], fun x y => ?_⟩
  constructor
  · rintro ⟨e, he⟩
    rw [deleteVerts_isLink _ _] at he
    obtain ⟨f, hf⟩ := (h.2 x y).1 ⟨e, he.1⟩
    exact ⟨f, (deleteVerts_isLink _ _).2 ⟨hf, he.2.1, he.2.2⟩⟩
  · rintro ⟨e, he⟩
    rw [deleteVerts_isLink _ _] at he
    obtain ⟨f, hf⟩ := (h.2 x y).2 ⟨e, he.1⟩
    exact ⟨f, (deleteVerts_isLink _ _).2 ⟨hf, he.2.1, he.2.2⟩⟩
end SameLinks
theorem Reaches.sameLinks (h : SameLinks G H) (hr : G.Reaches u v) : H.Reaches u v := by
  obtain ⟨W, hW⟩ := hr
  induction hW with
  | nil hz => exact Reaches.refl (h.1 ▸ hz)
  | @cons p w q g R hl _ ih =>
    obtain ⟨f, hf⟩ := (h.2 p w).1 ⟨g, hl⟩
    exact (Reaches.of_isLink hf).trans ih
theorem Connected.sameLinks (h : SameLinks G H) (hG : G.Connected) : H.Connected := by
  obtain ⟨z, hz⟩ := hG.nonempty
  exact Connected.of_hub (h.1 ▸ hz) fun w hw =>
    (hG.reaches hz (h.1 ▸ hw : w ∈ V(G))).sameLinks h
theorem HasThreeVertices.sameLinks (h : SameLinks G H) (hG : G.HasThreeVertices) :
    H.HasThreeVertices := hG.mono (le_of_eq h.1)
theorem IsTwoConnected.sameLinks (h : SameLinks G H) (hG : G.IsTwoConnected) :
    H.IsTwoConnected where
  hasThreeVertices := hG.hasThreeVertices.sameLinks h
  connected := hG.connected.sameLinks h
  deleteVerts_connected := fun z _ =>
    (hG.deleteVerts_connected' z).sameLinks (h.deleteVerts {z})
end Graph
namespace Schoenflies
theorem overlayGraph_eq_pieceListGraph (pieces : List Piece) (points : List Plane) :
    overlayGraph pieces points = pieceListGraph (overlayPieces pieces points) := rfl
theorem orientPiece_link_iff (P : Piece) (x y : Plane) :
    ((x = (orientPiece P).1 ∧ y = (orientPiece P).2) ∨
        (x = (orientPiece P).2 ∧ y = (orientPiece P).1)) ↔
      ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := by
  by_cases h : Precedes P.1 P.2
  · rw [orientPiece_of_precedes h]
  · rw [orientPiece_of_not_precedes h]; exact or_comm
theorem sameLinks_overlayGraph (pieces : List Piece) (points : List Plane) :
    Graph.SameLinks (pieceListGraph (subdivide pieces points)) (overlayGraph pieces points) := by
  constructor
  · ext v
    simp only [pieceListGraph_vertexSet, overlayGraph_vertexSet, endSet, mem_setOf_eq]
    constructor
    · rintro ⟨P, hP, hv⟩
      exact ⟨orientPiece P, mem_overlayPieces.2 ⟨P, hP, rfl⟩, (orientPiece_ends P v).2 hv⟩
    · rintro ⟨P, hP, hv⟩
      obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
      exact ⟨Q, hQ, (orientPiece_ends Q v).1 hv⟩
  · intro x y
    simp only [pieceListGraph_isLink, overlayGraph_isLink]
    constructor
    · rintro ⟨P, hP, hxy⟩
      exact ⟨orientPiece P, mem_overlayPieces.2 ⟨P, hP, rfl⟩,
        (orientPiece_link_iff P x y).2 hxy⟩
    · rintro ⟨P, hP, hxy⟩
      obtain ⟨Q, hQ, rfl⟩ := mem_overlayPieces.1 hP
      exact ⟨Q, hQ, (orientPiece_link_iff Q x y).1 hxy⟩
theorem overlayGraph_isTwoConnected {pieces : List Piece} {points : List Plane}
    (h : (pieceListGraph (subdivide pieces points)).IsTwoConnected) :
    (overlayGraph pieces points).IsTwoConnected :=
  h.sameLinks (sameLinks_overlayGraph pieces points)
theorem overlayGraph_isTwoConnected_of_cleanCut {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hclean : ∀ q ∈ points, CleanCut pieces q)
    (h : (pieceListGraph pieces).IsTwoConnected) :
    (overlayGraph pieces points).IsTwoConnected :=
  overlayGraph_isTwoConnected (pieceListGraph_subdivide_isTwoConnected points pieces hnd hclean h)
theorem splitAllAt_append (q : Plane) (l l' : List Piece) :
    splitAllAt q (l ++ l') = splitAllAt q l ++ splitAllAt q l' := by
  simp [splitAllAt, List.flatMap_append]
theorem subdivide_append (points : List Plane) : ∀ l l' : List Piece,
    subdivide (l ++ l') points = subdivide l points ++ subdivide l' points := by
  induction points with
  | nil => intro l l'; rfl
  | cons q qs ih => intro l l'; rw [subdivide_cons, splitAllAt_append, ih, subdivide_cons,
      subdivide_cons]
theorem endSet_subset_append_left {l l' : List Piece} : endSet l ⊆ endSet (l ++ l') := by
  rintro v ⟨P, hP, hv⟩
  exact ⟨P, List.mem_append_left _ hP, hv⟩
theorem mem_endSet_subdivide_of_mem_cover {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) {x : Plane} (hxp : x ∈ points) (hx : x ∈ cover pieces) :
    x ∈ endSet (subdivide pieces points) := by
  rw [← subdivide_cover pieces points] at hx
  obtain ⟨P, hP, hxP⟩ := mem_cover_iff.1 hx
  refine ⟨P, hP, ?_⟩
  by_contra hcon
  push Not at hcon
  exact subdivide_avoids points hnd x hxp P hP
    (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hxP)
theorem overlayGraph_append_isTwoConnected {l l' : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ l, P.Nondeg) (hnd' : ∀ P ∈ l', P.Nondeg)
    (hl : (pieceListGraph (subdivide l points)).IsTwoConnected)
    (hl' : (pieceListGraph (subdivide l' points)).IsTwoConnected)
    {a b : Plane} (hab : a ≠ b) (ha : a ∈ points) (hb : b ∈ points)
    (hal : a ∈ cover l) (hbl : b ∈ cover l) (hal' : a ∈ cover l') (hbl' : b ∈ cover l') :
    (overlayGraph (l ++ l') points).IsTwoConnected := by
  refine overlayGraph_isTwoConnected ?_
  rw [subdivide_append, ← pieceListGraph_union]
  exact hl.union (pieceListGraph_compatible _ _) hl' hab
    (mem_endSet_subdivide_of_mem_cover hnd ha hal)
    (mem_endSet_subdivide_of_mem_cover hnd' ha hal')
    (mem_endSet_subdivide_of_mem_cover hnd hb hbl)
    (mem_endSet_subdivide_of_mem_cover hnd' hb hbl')
variable {F : Set Plane} {a b y : Plane}
theorem exists_crosscut (hab : a ≠ b) (hFopen : IsOpen F) (hFbdd : Bornology.IsBounded F)
    (hy : y ∈ Plane.line a b ∩ F) :
    ∃ q₀ q₁ : Plane, q₀ ≠ q₁ ∧ q₀ ∈ frontier F ∧ q₁ ∈ frontier F ∧
      openSegment ℝ q₀ q₁ ⊆ F ∧ y ∈ openSegment ℝ q₀ q₁ ∧
      ∀ S : Set Plane, IsPreconnected S → S ⊆ Plane.line a b ∩ F → y ∈ S →
        S ⊆ openSegment ℝ q₀ q₁ := by
  obtain ⟨q₀, q₁, hne, -, -, hcomp, -, h0, h1⟩ :=
    Plane.exists_openSegment_eq_connectedComponentIn hab hFopen hFbdd hy
  refine ⟨q₀, q₁, hne, h0, h1, ?_, ?_, ?_⟩
  · rw [← hcomp]
    exact fun z hz => (connectedComponentIn_subset _ _ hz).2
  · rw [← hcomp]
    exact mem_connectedComponentIn hy
  · intro S hS hSsub hyS
    rw [← hcomp]
    exact hS.subset_connectedComponentIn hyS hSsub
theorem frontier_face_subset_pointSet {β : Type*} {G : Graph Plane β} [G.Finite]
    {drawing : β → ℝ → Plane} (h : Graph.IsDrawing G drawing) (base : Plane) :
    frontier (Graph.face G drawing base) ⊆ Graph.pointSet G drawing :=
  Plane.frontier_connectedComponentIn_compl_subset h.isClosed_pointSet base
theorem isPathGraph_single {q₀ q₁ : Plane} (hne : q₀ ≠ q₁) :
    (pieceListGraph [(q₀, q₁)]).IsPathGraph q₀ [(q₀, q₁)] q₁ where
  isPath := .single (pieceListGraph_isLink_self (by simp)) hne
  edgeSet_eq := rfl
  vertexSet_eq := by
    have hmem : ((q₀, q₁) : Piece) ∈ [((q₀, q₁) : Piece)] := List.mem_singleton_self _
    ext x
    constructor
    · rintro ⟨P, hP, hx⟩
      rw [List.mem_singleton] at hP
      subst hP
      simp only [Graph.walkVertices, mem_insert_iff, Graph.coveredVertices, mem_setOf_eq]
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(q₀, q₁), hmem, pieceListGraph_inc hmem (Or.inr h)⟩
    · intro hx
      simp only [Graph.walkVertices, mem_insert_iff, Graph.coveredVertices, mem_setOf_eq] at hx
      rcases hx with h | ⟨e, he, hinc⟩
      · exact ⟨(q₀, q₁), hmem, Or.inl h⟩
      · rw [List.mem_singleton] at he
        subst he
        obtain ⟨-, hx'⟩ := pieceListGraph_inc_iff.1 hinc
        exact ⟨(q₀, q₁), hmem, hx'⟩
theorem pieceListGraph_append_crosscut {l : List Piece} {q₀ q₁ : Plane}
    (hl : (pieceListGraph l).IsTwoConnected) (hne : q₀ ≠ q₁)
    (h0 : q₀ ∈ endSet l) (h1 : q₁ ∈ endSet l) :
    (pieceListGraph (l ++ [(q₀, q₁)])).IsTwoConnected := by
  rw [← pieceListGraph_union]
  exact hl.ear (pieceListGraph_compatible _ _) (isPathGraph_single hne) hne h0 h1
theorem isConnected_union_joins {A : Set Plane} {r₀ : Plane} (hr₀ : r₀ ∈ A)
    {reps : List Plane} {T : Plane → Set Plane}
    (hTconn : ∀ r ∈ reps, IsPreconnected (T r))
    (hThub : ∀ r ∈ reps, r₀ ∈ T r) (hTrep : ∀ r ∈ reps, r ∈ T r)
    (hcover : ∀ z ∈ A, ∃ r ∈ reps, ∃ S : Set Plane,
      S ⊆ A ∧ IsPreconnected S ∧ z ∈ S ∧ r ∈ S) :
    IsConnected (A ∪ ⋃ r ∈ reps, T r) := by
  have hmem : r₀ ∈ A ∪ ⋃ r ∈ reps, T r := Or.inl hr₀
  refine ⟨⟨r₀, hmem⟩, isPreconnected_of_forall r₀ ?_⟩
  rintro z (hz | hz)
  ·
    obtain ⟨r, hr, S, hSA, hSconn, hzS, hrS⟩ := hcover z hz
    refine ⟨S ∪ T r, ?_, Or.inr (hThub r hr), Or.inl hzS,
      hSconn.union' ⟨r, hrS, hTrep r hr⟩ (hTconn r hr)⟩
    exact union_subset (hSA.trans subset_union_left)
      (fun w hw => Or.inr (mem_biUnion hr hw))
  ·
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨r, hr, hzT⟩ := hz
    exact ⟨T r, fun w hw => Or.inr (mem_biUnion hr hw), hThub r hr, hzT, hTconn r hr⟩
public noncomputable def attachPoints (pieces : List Piece) (extra : List Plane) : List Plane :=
  extra ++ (exists_cut_points pieces).choose
theorem mem_attachPoints_of_mem {pieces : List Piece} {extra : List Plane} {x : Plane}
    (hx : x ∈ extra) : x ∈ attachPoints pieces extra := List.mem_append_left _ hx
theorem attachPoints_endsAreCut (pieces : List Piece) (extra : List Plane) :
    EndsAreCut pieces (attachPoints pieces extra) :=
  (exists_cut_points pieces).choose_spec.1.mono (List.subset_append_right _ _)
theorem attachPoints_meetsAreCut (pieces : List Piece) (extra : List Plane) :
    MeetsAreCut pieces (attachPoints pieces extra) :=
  (exists_cut_points pieces).choose_spec.2.mono (List.subset_append_right _ _)
public noncomputable def attachGraph (pieces : List Piece) (extra : List Plane) : Graph Plane Piece :=
  overlayGraph pieces (attachPoints pieces extra)
public instance attachGraph_finite (pieces : List Piece) (extra : List Plane) :
    Graph.Finite (attachGraph pieces extra) := overlayGraph_finite _ _
theorem attachGraph_isDrawing {pieces : List Piece} (hnd : ∀ P ∈ pieces, P.Nondeg)
    (extra : List Plane) : Graph.IsDrawing (attachGraph pieces extra) segmentDrawing :=
  overlayGraph_isDrawing _ _ hnd (attachPoints_endsAreCut _ _) (attachPoints_meetsAreCut _ _)
@[simp] theorem attachGraph_pointSet (pieces : List Piece) (extra : List Plane) :
    Graph.pointSet (attachGraph pieces extra) segmentDrawing = cover pieces :=
  overlayGraph_pointSet _ _
theorem attachGraph_isTwoConnected {l l' : List Piece} {extra : List Plane}
    (hnd : ∀ P ∈ l, P.Nondeg) (hnd' : ∀ P ∈ l', P.Nondeg)
    (hl : (pieceListGraph (subdivide l (attachPoints (l ++ l') extra))).IsTwoConnected)
    (hl' : (pieceListGraph (subdivide l' (attachPoints (l ++ l') extra))).IsTwoConnected)
    {a b : Plane} (hab : a ≠ b) (ha : a ∈ extra) (hb : b ∈ extra)
    (hal : a ∈ cover l) (hbl : b ∈ cover l) (hal' : a ∈ cover l') (hbl' : b ∈ cover l') :
    (attachGraph (l ++ l') extra).IsTwoConnected :=
  overlayGraph_append_isTwoConnected hnd hnd' hl hl' hab
    (mem_attachPoints_of_mem ha) (mem_attachPoints_of_mem hb) hal hbl hal' hbl'
theorem isConnected_cover_diff_of_joins {l : List Piece} {C : Set Plane} {r₀ : Plane}
    {reps : List Plane} {J : Plane → List Piece} (hr₀ : r₀ ∈ cover l \ C)
    (hJconn : ∀ r ∈ reps, IsPreconnected (cover (J r)))
    (hJhub : ∀ r ∈ reps, r₀ ∈ cover (J r)) (hJrep : ∀ r ∈ reps, r ∈ cover (J r))
    (hJC : ∀ r ∈ reps, ∀ z ∈ cover (J r), z ∉ C)
    (hcov : ∀ z ∈ cover l \ C, ∃ r ∈ reps, ∃ S : Set Plane,
      S ⊆ cover l \ C ∧ IsPreconnected S ∧ z ∈ S ∧ r ∈ S) :
    IsConnected (cover (l ++ reps.flatMap J) \ C) := by
  have hEq : cover (l ++ reps.flatMap J) \ C = (cover l \ C) ∪ ⋃ r ∈ reps, cover (J r) := by
    rw [cover_append, cover_flatMap']
    ext z
    simp only [Set.mem_sdiff, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz | ⟨r, hr, hz⟩, hzC⟩
      · exact Or.inl ⟨hz, hzC⟩
      · exact Or.inr ⟨r, hr, hz⟩
    · rintro (⟨hz, hzC⟩ | ⟨r, hr, hz⟩)
      · exact ⟨Or.inl hz, hzC⟩
      · exact ⟨Or.inr ⟨r, hr, hz⟩, hJC r hr z hz⟩
  rw [hEq]
  exact isConnected_union_joins hr₀ hJconn hJhub hJrep hcov
theorem localGridEdges_nondeg {p : Plane} {s : ℝ} {k : ℕ} (hs : 0 < s) (hk : 1 ≤ k) :
    ∀ P ∈ localGridEdges p s k, P.Nondeg := fun _ hP =>
  gridEdges_nondeg ((localGridX_strictMono hs hk).strictMonoOn _)
    ((localGridY_strictMono hs hk).strictMonoOn _) hk hk hP
theorem localGrid_subset_attachGraph_pointSet {p : Plane} {s : ℝ} {k : ℕ} (l : List Piece)
    (extra : List Plane) :
    cover (localGridEdges p s k) ⊆
      Graph.pointSet (attachGraph (l ++ localGridEdges p s k) extra) segmentDrawing := by
  rw [attachGraph_pointSet, cover_append]
  exact subset_union_right
theorem attachGraph_localGridCell_diam {p : Plane} {s ε : ℝ} (hε : 0 < ε) (i j : ℕ)
    {x y : Plane} (hx : x ∈ localGridCell p s (localGridCount s ε) i j)
    (hy : y ∈ localGridCell p s (localGridCount s ε) i j) : dist x y < ε :=
  lt_of_le_of_lt (dist_le_of_mem_localGridCell hx hy) (localGridCount_spec hε)
theorem seg_subset_crosscut {q₀ q₁ : Plane} {J : Piece}
    (hswallow : ∀ S : Set Plane, IsPreconnected S → S ⊆ Plane.line a b ∩ F → y ∈ S →
      S ⊆ openSegment ℝ q₀ q₁)
    (hJline : J.interior ⊆ Plane.line a b ∩ F) (hy : y ∈ J.interior) :
    J.seg ⊆ segment ℝ q₀ q₁ := by
  have h1 : J.interior ⊆ openSegment ℝ q₀ q₁ :=
    hswallow _ (convex_openSegment _ _).isPreconnected hJline hy
  calc J.seg = closure J.interior := (closure_openSegment _ _).symm
    _ ⊆ closure (openSegment ℝ q₀ q₁) := closure_mono h1
    _ = segment ℝ q₀ q₁ := closure_openSegment _ _
theorem mem_cover_append_crosscut {l : List Piece} {q₀ q₁ z : Plane}
    (hz : z ∈ segment ℝ q₀ q₁) : z ∈ cover (l ++ [(q₀, q₁)]) := by
  rw [cover_append]
  exact Or.inr (mem_cover_iff.2 ⟨(q₀, q₁), List.mem_singleton_self _, hz⟩)
theorem left_mem_cover {l : List Piece} {P : Piece} (hP : P ∈ l) : P.1 ∈ cover l :=
  mem_cover_iff.2 ⟨P, hP, left_mem_segment ℝ _ _⟩
theorem right_mem_cover {l : List Piece} {P : Piece} (hP : P ∈ l) : P.2 ∈ cover l :=
  mem_cover_iff.2 ⟨P, hP, right_mem_segment ℝ _ _⟩
theorem two_common_of_crosscut {l l' : List Piece} {q₀ q₁ : Plane} {J : Piece}
    (hJ : J ∈ l') (hJnd : J.Nondeg)
    (hswallow : ∀ S : Set Plane, IsPreconnected S → S ⊆ Plane.line a b ∩ F → y ∈ S →
      S ⊆ openSegment ℝ q₀ q₁)
    (hJline : J.interior ⊆ Plane.line a b ∩ F) (hy : y ∈ J.interior) :
    J.1 ≠ J.2 ∧ J.1 ∈ cover (l ++ [(q₀, q₁)]) ∧ J.2 ∈ cover (l ++ [(q₀, q₁)]) ∧
      J.1 ∈ cover l' ∧ J.2 ∈ cover l' := by
  have hsub := seg_subset_crosscut hswallow hJline hy
  exact ⟨hJnd, mem_cover_append_crosscut (hsub (left_mem_segment ℝ _ _)),
    mem_cover_append_crosscut (hsub (right_mem_segment ℝ _ _)),
    left_mem_cover hJ, right_mem_cover hJ⟩
theorem cover_swap (l₁ l₂ l₃ : List Piece) :
    cover ((l₁ ++ l₂) ++ l₃) = cover ((l₁ ++ l₃) ++ l₂) := by
  simp only [cover_append]
  ac_rfl
public noncomputable def gridAttachPieces (gsegs : List Piece) (reps : List Plane)
    (Jarc : Plane → List Piece) (p : Plane) (s ε : ℝ) : List Piece :=
  (gsegs ++ reps.flatMap Jarc) ++ localGridEdges p s (localGridCount s ε)
public noncomputable def gridAttachGraph (gsegs : List Piece) (reps : List Plane)
    (Jarc : Plane → List Piece) (p : Plane) (s ε : ℝ) (extra : List Plane) : Graph Plane Piece :=
  attachGraph (gridAttachPieces gsegs reps Jarc p s ε) extra
variable {gsegs : List Piece} {reps : List Plane} {Jarc : Plane → List Piece} {p : Plane}
  {s ε : ℝ} {extra : List Plane} {C : Set Plane} {r₀ : Plane}
public instance gridAttachGraph_finite (gsegs : List Piece) (reps : List Plane)
    (Jarc : Plane → List Piece) (p : Plane) (s ε : ℝ) (extra : List Plane) :
    Graph.Finite (gridAttachGraph gsegs reps Jarc p s ε extra) := attachGraph_finite _ _
theorem gridAttachPieces_nondeg (hs : 0 < s)
    (hg : ∀ P ∈ gsegs, P.Nondeg) (hj : ∀ P ∈ reps.flatMap Jarc, P.Nondeg) :
    ∀ P ∈ gridAttachPieces gsegs reps Jarc p s ε, P.Nondeg := by
  intro P hP
  rcases List.mem_append.1 hP with hP' | hP'
  · rcases List.mem_append.1 hP' with hP'' | hP''
    exacts [hg P hP'', hj P hP'']
  · exact localGridEdges_nondeg hs (one_le_localGridCount s ε) P hP'
theorem gridAttachGraph_isDrawing (hs : 0 < s)
    (hg : ∀ P ∈ gsegs, P.Nondeg) (hj : ∀ P ∈ reps.flatMap Jarc, P.Nondeg) :
    Graph.IsDrawing (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing :=
  attachGraph_isDrawing (gridAttachPieces_nondeg hs hg hj) extra
@[simp] theorem gridAttachGraph_pointSet :
    Graph.pointSet (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing =
      cover (gridAttachPieces gsegs reps Jarc p s ε) := attachGraph_pointSet _ _
theorem localGrid_subset_gridAttachGraph :
    cover (localGridEdges p s (localGridCount s ε)) ⊆
      Graph.pointSet (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing := by
  rw [gridAttachGraph_pointSet, gridAttachPieces, cover_append]
  exact subset_union_right
theorem gridAttachGraph_isTwoConnected (hs : 0 < s)
    (hg : ∀ P ∈ gsegs, P.Nondeg) (hj : ∀ P ∈ reps.flatMap Jarc, P.Nondeg)
    (hΓ : (pieceListGraph (subdivide (gsegs ++ reps.flatMap Jarc)
      (attachPoints (gridAttachPieces gsegs reps Jarc p s ε) extra))).IsTwoConnected)
    (hK : (pieceListGraph (subdivide (localGridEdges p s (localGridCount s ε))
      (attachPoints (gridAttachPieces gsegs reps Jarc p s ε) extra))).IsTwoConnected)
    {a b : Plane} (hab : a ≠ b) (ha : a ∈ extra) (hb : b ∈ extra)
    (haΓ : a ∈ cover (gsegs ++ reps.flatMap Jarc))
    (hbΓ : b ∈ cover (gsegs ++ reps.flatMap Jarc))
    (haK : a ∈ cover (localGridEdges p s (localGridCount s ε)))
    (hbK : b ∈ cover (localGridEdges p s (localGridCount s ε))) :
    (gridAttachGraph gsegs reps Jarc p s ε extra).IsTwoConnected := by
  refine attachGraph_isTwoConnected (fun P hP => ?_)
    (localGridEdges_nondeg hs (one_le_localGridCount s ε)) hΓ hK hab ha hb haΓ hbΓ haK hbK
  rcases List.mem_append.1 hP with hP' | hP'
  exacts [hg P hP', hj P hP']
theorem gridAttachGraph_isConnected_diff
    (hr₀ : r₀ ∈ cover (gsegs ++ localGridEdges p s (localGridCount s ε)) \ C)
    (hJconn : ∀ r ∈ reps, IsPreconnected (cover (Jarc r)))
    (hJhub : ∀ r ∈ reps, r₀ ∈ cover (Jarc r)) (hJrep : ∀ r ∈ reps, r ∈ cover (Jarc r))
    (hJC : ∀ r ∈ reps, ∀ z ∈ cover (Jarc r), z ∉ C)
    (hcov : ∀ z ∈ cover (gsegs ++ localGridEdges p s (localGridCount s ε)) \ C,
      ∃ r ∈ reps, ∃ S : Set Plane, S ⊆ cover (gsegs ++ localGridEdges p s (localGridCount s ε)) \ C
        ∧ IsPreconnected S ∧ z ∈ S ∧ r ∈ S) :
    IsConnected
      (Graph.pointSet (gridAttachGraph gsegs reps Jarc p s ε extra) segmentDrawing \ C) := by
  rw [gridAttachGraph_pointSet, gridAttachPieces, cover_swap]
  exact isConnected_cover_diff_of_joins hr₀ hJconn hJhub hJrep hJC hcov
end Schoenflies
end

-- === MOD: Schoenflies.SquareMeshClosed ===
section
open Metric Set
open scoped Graph
namespace Schoenflies
theorem subdividesToPath_of_overlay {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) : SubdividesToPath pieces points := by
  intro P hP hPnd
  obtain ⟨W, hW, hinc⟩ := exists_incWalk_insideEdges hnd hEnds hMeets hP hPnd
  exact ⟨W, hinc.isPath, hW⟩
theorem meshSubdividesToPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) :
    SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors) :=
  subdividesToPath_of_overlay (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors)
theorem meshGraph_outer_cycle_of_mem_modelCurve {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  meshGraph_outer_cycle hN hfresh anchors (meshSubdividesToPath hN hfresh anchors)
theorem squareMesh_outer_cycle {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (squareMesh δ fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  squareMesh_outer_cycle_of_subdividesToPath hfresh δ anchors
    (meshSubdividesToPath (two_le_meshCount δ) hfresh anchors)
theorem exists_squareMesh_outerCycleGraph_isTwoConnected {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ∃ (e : Piece) (u : Plane) (D : List Piece),
      ((squareMesh δ fresh anchors).cycleGraph u e D).IsTwoConnected ∧
        Graph.edgesCover segmentDrawing (e :: D) = modelCurve :=
  squareMesh_outer_cycleGraph_isTwoConnected_of_subdividesToPath hfresh δ anchors
    (meshSubdividesToPath (two_le_meshCount δ) hfresh anchors)
open scoped Classical in
public noncomputable def outerCycleData (δ : ℝ) (fresh anchors : List Plane) :
    Piece × Plane × Plane × Plane × List Piece :=
  if h : ∃ t : Piece × Plane × Plane × Plane × List Piece,
      (squareMesh δ fresh anchors).IsLongCycle t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 ∧
        (∀ Q ∈ t.1 :: t.2.2.2.2, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (t.1 :: t.2.2.2.2) = modelCurve
    then h.choose else ((0, 0), 0, 0, 0, [])
public noncomputable def outerCycleEdge (δ : ℝ) (fresh anchors : List Plane) : Piece :=
  (outerCycleData δ fresh anchors).1
public noncomputable def outerCycleStart (δ : ℝ) (fresh anchors : List Plane) : Plane :=
  (outerCycleData δ fresh anchors).2.1
public noncomputable def outerCycleEnd (δ : ℝ) (fresh anchors : List Plane) : Plane :=
  (outerCycleData δ fresh anchors).2.2.1
public noncomputable def outerCycleThird (δ : ℝ) (fresh anchors : List Plane) : Plane :=
  (outerCycleData δ fresh anchors).2.2.2.1
public noncomputable def outerCycleDetour (δ : ℝ) (fresh anchors : List Plane) : List Piece :=
  (outerCycleData δ fresh anchors).2.2.2.2
theorem outerCycleData_spec {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (δ : ℝ) (anchors : List Plane) :
    (squareMesh δ fresh anchors).IsLongCycle (outerCycleEdge δ fresh anchors)
        (outerCycleStart δ fresh anchors) (outerCycleEnd δ fresh anchors)
        (outerCycleDetour δ fresh anchors) (outerCycleThird δ fresh anchors) ∧
      (∀ Q ∈ outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors,
        Q.seg ⊆ modelCurve) ∧
      Graph.edgesCover segmentDrawing
        (outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors) = modelCurve := by
  classical
  have h : ∃ t : Piece × Plane × Plane × Plane × List Piece,
      (squareMesh δ fresh anchors).IsLongCycle t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 ∧
        (∀ Q ∈ t.1 :: t.2.2.2.2, Q.seg ⊆ modelCurve) ∧
        Graph.edgesCover segmentDrawing (t.1 :: t.2.2.2.2) = modelCurve := by
    obtain ⟨e, u, v, x, D, h₁, h₂, h₃⟩ := squareMesh_outer_cycle hfresh δ anchors
    exact ⟨(e, u, v, x, D), h₁, h₂, h₃⟩
  have hd : outerCycleData δ fresh anchors = h.choose := dif_pos h
  simpa [outerCycleEdge, outerCycleStart, outerCycleEnd, outerCycleThird, outerCycleDetour, hd]
    using h.choose_spec
theorem squareMesh_isLongCycle_outerCycle {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    (squareMesh δ fresh anchors).IsLongCycle (outerCycleEdge δ fresh anchors)
      (outerCycleStart δ fresh anchors) (outerCycleEnd δ fresh anchors)
      (outerCycleDetour δ fresh anchors) (outerCycleThird δ fresh anchors) :=
  (outerCycleData_spec hfresh δ anchors).1
theorem squareMesh_outerCycle_subset_modelCurve {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ∀ Q ∈ outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors,
      Q.seg ⊆ modelCurve :=
  (outerCycleData_spec hfresh δ anchors).2.1
theorem squareMesh_outerCycle_edgesCover {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    Graph.edgesCover segmentDrawing
      (outerCycleEdge δ fresh anchors :: outerCycleDetour δ fresh anchors) = modelCurve :=
  (outerCycleData_spec hfresh δ anchors).2.2
theorem squareMesh_outerCycleGraph_isTwoConnected {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (δ : ℝ) (anchors : List Plane) :
    ((squareMesh δ fresh anchors).cycleGraph (outerCycleStart δ fresh anchors)
      (outerCycleEdge δ fresh anchors) (outerCycleDetour δ fresh anchors)).IsTwoConnected :=
  (squareMesh_isLongCycle_outerCycle hfresh δ anchors).isTwoConnected
public def rsideT (r : ℝ) : Piece := (Plane.mk r r, Plane.mk (-r) r)
public def rsideL (r : ℝ) : Piece := (Plane.mk (-r) r, Plane.mk (-r) (-r))
public def rsideB (r : ℝ) : Piece := (Plane.mk (-r) (-r), Plane.mk r (-r))
public def rsideR (r : ℝ) : Piece := (Plane.mk r (-r), Plane.mk r r)
theorem rsideT_one : rsideT 1 = sideT := rfl
theorem rsideL_one : rsideL 1 = sideL := rfl
theorem rsideB_one : rsideB 1 = sideB := rfl
theorem rsideR_one : rsideR 1 = sideR := rfl
theorem rsideT_mem_ringPieces (r : ℝ) : rsideT r ∈ ringPieces r := by
  simp [ringPieces, rsideT]
theorem rsideL_mem_ringPieces (r : ℝ) : rsideL r ∈ ringPieces r := by
  simp [ringPieces, rsideL]
theorem rsideB_mem_ringPieces (r : ℝ) : rsideB r ∈ ringPieces r := by
  simp [ringPieces, rsideB]
theorem rsideR_mem_ringPieces (r : ℝ) : rsideR r ∈ ringPieces r := by
  simp [ringPieces, rsideR]
theorem mem_rsideT {r : ℝ} {x : Plane} (h : x ∈ (rsideT r).seg) : x 1 = r :=
  (mem_segment_horiz.1 h).1
theorem mem_rsideB {r : ℝ} {x : Plane} (h : x ∈ (rsideB r).seg) : x 1 = -r :=
  (mem_segment_horiz.1 h).1
theorem mem_rsideL {r : ℝ} {x : Plane} (h : x ∈ (rsideL r).seg) : x 0 = -r :=
  (mem_segment_vert.1 h).1
theorem mem_rsideR {r : ℝ} {x : Plane} (h : x ∈ (rsideR r).seg) : x 0 = r :=
  (mem_segment_vert.1 h).1
theorem rsideT_inter_rsideL {r : ℝ} {x : Plane} (h : x ∈ (rsideT r).seg)
    (h' : x ∈ (rsideL r).seg) : x = Plane.mk (-r) r :=
  plane_eq_of_coords (by rw [mem_rsideL h', Plane.mk_zero]) (by rw [mem_rsideT h, Plane.mk_one])
theorem rsideL_inter_rsideB {r : ℝ} {x : Plane} (h : x ∈ (rsideL r).seg)
    (h' : x ∈ (rsideB r).seg) : x = Plane.mk (-r) (-r) :=
  plane_eq_of_coords (by rw [mem_rsideL h, Plane.mk_zero]) (by rw [mem_rsideB h', Plane.mk_one])
theorem rsideB_inter_rsideR {r : ℝ} {x : Plane} (h : x ∈ (rsideB r).seg)
    (h' : x ∈ (rsideR r).seg) : x = Plane.mk r (-r) :=
  plane_eq_of_coords (by rw [mem_rsideR h', Plane.mk_zero]) (by rw [mem_rsideB h, Plane.mk_one])
theorem rsideT_inter_rsideR {r : ℝ} {x : Plane} (h : x ∈ (rsideT r).seg)
    (h' : x ∈ (rsideR r).seg) : x = Plane.mk r r :=
  plane_eq_of_coords (by rw [mem_rsideR h', Plane.mk_zero]) (by rw [mem_rsideT h, Plane.mk_one])
theorem rsideT_disjoint_rsideB {r : ℝ} (hr : 0 < r) {x : Plane} (h : x ∈ (rsideT r).seg)
    (h' : x ∈ (rsideB r).seg) : False := by
  have := (mem_rsideT h).symm.trans (mem_rsideB h'); linarith
theorem rsideL_disjoint_rsideR {r : ℝ} (hr : 0 < r) {x : Plane} (h : x ∈ (rsideL r).seg)
    (h' : x ∈ (rsideR r).seg) : False := by
  have := (mem_rsideL h).symm.trans (mem_rsideR h'); linarith
theorem rsides_cover {r : ℝ} (hr : 0 ≤ r) :
    (rsideT r).seg ∪ (rsideL r).seg ∪ (rsideB r).seg ∪ (rsideR r).seg = ringSet r := by
  rw [← cover_ringPieces hr]
  simp only [ringPieces, cover_cons, cover_nil, Set.union_empty, rsideT, rsideL, rsideB, rsideR]
  ext z
  simp only [Set.mem_union]
  tauto
theorem rside_seg_subset_ringSet {r : ℝ} (hr : 0 ≤ r) {P : Piece}
    (h : P = rsideT r ∨ P = rsideL r ∨ P = rsideB r ∨ P = rsideR r) : P.seg ⊆ ringSet r := by
  rw [← rsides_cover hr]
  rcases h with rfl | rfl | rfl | rfl
  exacts [fun x hx => Or.inl (Or.inl (Or.inl hx)), fun x hx => Or.inl (Or.inl (Or.inr hx)),
    fun x hx => Or.inl (Or.inr hx), fun x hx => Or.inr hx]
theorem ring_ringPieces_mem {N : ℕ} {fresh : List Plane} {r : ℝ} (hr : r ∈ meshRadii N)
    {R : Piece} (hR : R ∈ ringPieces r) : R ∈ meshSegments N fresh :=
  mem_meshSegments.2 (Or.inl ⟨r, hr, hR⟩)
theorem meshGraph_ring_cycle {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) {r : ℝ}
    (hr : r ∈ meshRadii N) :
    ∃ (e : Piece) (u v x : Plane) (D : List Piece),
      (meshGraph N fresh anchors).IsLongCycle e u v D x ∧
        (∀ Q ∈ e :: D, Q.seg ⊆ ringSet r) ∧
        Graph.edgesCover segmentDrawing (e :: D) = ringSet r := by
  have hrpos : 0 < r := meshRadii_pos hN hr
  have hsub : SubdividesToPath (meshSegments N fresh) (meshPoints N fresh anchors) :=
    meshSubdividesToPath hN hfresh anchors
  have hmemT := ring_ringPieces_mem (fresh := fresh) hr (rsideT_mem_ringPieces r)
  have hmemL := ring_ringPieces_mem (fresh := fresh) hr (rsideL_mem_ringPieces r)
  have hmemB := ring_ringPieces_mem (fresh := fresh) hr (rsideB_mem_ringPieces r)
  have hmemR := ring_ringPieces_mem (fresh := fresh) hr (rsideR_mem_ringPieces r)
  obtain ⟨WT, hpT, hcT⟩ := hsub _ hmemT (ringPieces_nondeg hrpos _ (rsideT_mem_ringPieces r))
  obtain ⟨WL, hpL, hcL⟩ := hsub _ hmemL (ringPieces_nondeg hrpos _ (rsideL_mem_ringPieces r))
  obtain ⟨WB, hpB, hcB⟩ := hsub _ hmemB (ringPieces_nondeg hrpos _ (rsideB_mem_ringPieces r))
  obtain ⟨WR, hpR, hcR⟩ := hsub _ hmemR (ringPieces_nondeg hrpos _ (rsideR_mem_ringPieces r))
  have hsegT : ∀ Q ∈ WT, Q.seg ⊆ (rsideT r).seg := fun Q hQ => ((hcT Q).1 hQ).2
  have hsegL : ∀ Q ∈ WL, Q.seg ⊆ (rsideL r).seg := fun Q hQ => ((hcL Q).1 hQ).2
  have hsegB : ∀ Q ∈ WB, Q.seg ⊆ (rsideB r).seg := fun Q hQ => ((hcB Q).1 hQ).2
  have hsegR : ∀ Q ∈ WR, Q.seg ⊆ (rsideR r).seg := fun Q hQ => ((hcR Q).1 hQ).2
  have hVT : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideT r).1 WT,
      x ∈ (rsideT r).seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegT hx
  have hVL : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideL r).1 WL,
      x ∈ (rsideL r).seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegL hx
  have hVB : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideB r).1 WB,
      x ∈ (rsideB r).seg := fun x hx =>
    walkVertices_subset_of_edges (left_mem_segment ℝ _ _) hsegB hx
  have hp1 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      (rsideT r).1 (WT ++ WL) (rsideL r).2 :=
    hpT.append_of_disjoint hpL fun x hx hx2 => rsideT_inter_rsideL (hVT x hx) (hVL x hx2)
  have hV1 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      (rsideT r).1 (WT ++ WL), x ∈ (rsideT r).seg ∪ (rsideL r).seg := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    exacts [(hsegT Q h).trans Set.subset_union_left, (hsegL Q h).trans Set.subset_union_right]
  have hp2 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      (rsideT r).1 ((WT ++ WL) ++ WB) (rsideB r).2 := by
    refine hp1.append_of_disjoint hpB fun x hx hx2 => ?_
    rcases hV1 x hx with h | h
    · exact absurd (rsideT_disjoint_rsideB hrpos h (hVB x hx2)) not_false
    · exact rsideL_inter_rsideB h (hVB x hx2)
  have hV2 : ∀ x ∈ (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices
      (rsideT r).1 ((WT ++ WL) ++ WB),
      x ∈ (rsideT r).seg ∪ (rsideL r).seg ∪ (rsideB r).seg := by
    refine fun x hx => walkVertices_subset_of_edges
      (Or.inl (Or.inl (left_mem_segment ℝ _ _))) (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · rcases List.mem_append.1 h with h' | h'
      exacts [(hsegT Q h').trans (Set.subset_union_left.trans Set.subset_union_left),
        (hsegL Q h').trans (Set.subset_union_right.trans Set.subset_union_left)]
    · exact (hsegB Q h).trans Set.subset_union_right
  have hRne : (rsideR r).1 ≠ (rsideR r).2 := ringPieces_nondeg hrpos _ (rsideR_mem_ringPieces r)
  have hWRne : WR ≠ [] := by
    rintro rfl
    exact hRne hpR.isWalk.eq_of_nil
  obtain ⟨eR, L, hL⟩ := List.exists_cons_of_ne_nil
    (show WR.reverse ≠ [] by simpa using hWRne)
  have hpRrev := hpR.reverse
  rw [hL] at hpRrev
  obtain ⟨w, hlink, htail, hfr⟩ := hpRrev.cons_cases
  have heRmem : eR ∈ WR := by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_self ..
  have hLmem : ∀ Q ∈ L, Q ∈ WR := fun Q hQ => by
    rw [← List.mem_reverse, hL]; exact List.mem_cons_of_mem _ hQ
  have hwR : w ∈ (rsideR r).seg := by
    rcases hlink.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hsegR eR heRmem (right_mem_segment ℝ _ _),
      hsegR eR heRmem (left_mem_segment ℝ _ _)]
  have hVRtail : ∀ x ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices w L, x ∈ (rsideR r).seg := fun x hx =>
    walkVertices_subset_of_edges hwR (fun Q hQ => hsegR Q (hLmem Q hQ)) hx
  have hrevV : (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices (rsideB r).2 L.reverse
      = (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).walkVertices w L :=
    htail.isWalk.reverse_walkVertices
  have hp3 : (overlayGraph (meshSegments N fresh) (meshPoints N fresh anchors)).IsPath
      (rsideT r).1 (((WT ++ WL) ++ WB) ++ L.reverse) w := by
    refine hp2.append_of_disjoint htail.reverse fun x hx hx2 => ?_
    rw [hrevV] at hx2
    have hxR : x ∈ (rsideR r).seg := hVRtail x hx2
    rcases hV2 x hx with (h | h) | h
    · refine absurd (show (rsideR r).2 ∈ (overlayGraph (meshSegments N fresh)
        (meshPoints N fresh anchors)).walkVertices w L from ?_) hfr
      rwa [show (rsideR r).2 = x from (rsideT_inter_rsideR h hxR).symm]
    · exact absurd (rsideL_disjoint_rsideR hrpos h hxR) not_false
    · exact rsideB_inter_rsideR h hxR
  have hnondegR : eR.Nondeg :=
    meshGraph_edge_nondeg (anchors := anchors) hN hfresh ((hcR eR).1 heRmem).1
  have hnotT : eR ∉ WT := fun hmem => hnondegR (by
    have h1 := rsideT_inter_rsideR (hsegT eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := rsideT_inter_rsideR (hsegT eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotL : eR ∉ WL := fun hmem =>
    rsideL_disjoint_rsideR hrpos (hsegL eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
  have hnotB : eR ∉ WB := fun hmem => hnondegR (by
    have h1 := rsideB_inter_rsideR (hsegB eR hmem (left_mem_segment ℝ _ _))
      (hsegR eR heRmem (left_mem_segment ℝ _ _))
    have h2 := rsideB_inter_rsideR (hsegB eR hmem (right_mem_segment ℝ _ _))
      (hsegR eR heRmem (right_mem_segment ℝ _ _))
    exact h1.trans h2.symm)
  have hnotLrev : eR ∉ L.reverse := by
    have hnodup : (eR :: L).Nodup := hL ▸ hpR.reverse.nodup
    rw [List.mem_reverse]
    exact (List.nodup_cons.1 hnodup).1
  have hnotD : eR ∉ ((WT ++ WL) ++ WB) ++ L.reverse := by
    intro hmem
    rcases List.mem_append.1 hmem with h | h
    · rcases List.mem_append.1 h with h' | h'
      · rcases List.mem_append.1 h' with h'' | h''
        exacts [hnotT h'', hnotL h'']
      · exact hnotB h'
    · exact hnotLrev h
  have hmT : (rsideT r).seg ⊆ ringSet r := rside_seg_subset_ringSet hrpos.le (Or.inl rfl)
  have hmL : (rsideL r).seg ⊆ ringSet r :=
    rside_seg_subset_ringSet hrpos.le (Or.inr (Or.inl rfl))
  have hmB : (rsideB r).seg ⊆ ringSet r :=
    rside_seg_subset_ringSet hrpos.le (Or.inr (Or.inr (Or.inl rfl)))
  have hmR : (rsideR r).seg ⊆ ringSet r :=
    rside_seg_subset_ringSet hrpos.le (Or.inr (Or.inr (Or.inr rfl)))
  have hsegsAll : ∀ Q ∈ eR :: (((WT ++ WL) ++ WB) ++ L.reverse), Q.seg ⊆ ringSet r := by
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | h
    · exact (hsegR Q heRmem).trans hmR
    rcases List.mem_append.1 h with h' | h'
    · rcases List.mem_append.1 h' with h'' | h''
      · rcases List.mem_append.1 h'' with h3 | h3
        exacts [(hsegT Q h3).trans hmT, (hsegL Q h3).trans hmL]
      · exact (hsegB Q h'').trans hmB
    · exact (hsegR Q (hLmem Q (List.mem_reverse.1 h'))).trans hmR
  have hthird : (rsideT r).2 ∈ (overlayGraph (meshSegments N fresh)
      (meshPoints N fresh anchors)).walkVertices (rsideT r).1
        (((WT ++ WL) ++ WB) ++ L.reverse) :=
    Graph.walkVertices_mono
      (List.Subset.trans (List.subset_append_left _ _)
        (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)))
      hpT.isWalk.target_mem_walkVertices
  have hne₁ : (rsideT r).2 ≠ (rsideT r).1 :=
    mk_ne_mk_of_fst (by intro h; linarith)
  have hne₂ : (rsideT r).2 ≠ w := by
    intro h
    have hw := mem_rsideR (h ▸ hwR)
    rw [rsideT, Plane.mk_zero] at hw
    linarith
  refine ⟨eR, (rsideT r).1, w, (rsideT r).2, ((WT ++ WL) ++ WB) ++ L.reverse,
    ⟨⟨hlink, hp3, hnotD⟩, hthird, hne₁, hne₂⟩, hsegsAll, ?_⟩
  have hcovT : Graph.edgesCover segmentDrawing WT = (rsideT r).seg := edgesCover_eq_seg hmemT hcT
  have hcovL : Graph.edgesCover segmentDrawing WL = (rsideL r).seg := edgesCover_eq_seg hmemL hcL
  have hcovB : Graph.edgesCover segmentDrawing WB = (rsideB r).seg := edgesCover_eq_seg hmemB hcB
  have hcovR : Graph.edgesCover segmentDrawing WR = (rsideR r).seg := edgesCover_eq_seg hmemR hcR
  refine subset_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
    rw [edgeArc_segmentDrawing] at hzQ
    exact hsegsAll Q hQ hzQ
  · rw [← rsides_cover hrpos.le] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · rw [← hcovT] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hQ)))) hzQ
    · rw [← hcovL] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hQ)))) hzQ
    · rw [← hcovB] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      exact Graph.mem_edgesCover (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ hQ))) hzQ
    · rw [← hcovR] at hz
      obtain ⟨Q, hQ, hzQ⟩ := Graph.mem_edgesCover_iff.1 hz
      rw [← List.mem_reverse, hL] at hQ
      rcases List.mem_cons.1 hQ with rfl | hQ'
      · exact Graph.mem_edgesCover List.mem_cons_self hzQ
      · exact Graph.mem_edgesCover (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_reverse.2 hQ'))) hzQ
theorem squarePieces_zero (r : ℝ) : squarePieces 0 r = ringPieces r := by
  simp [squarePieces, ringPieces, Plane.sqNE, Plane.sqNW, Plane.sqSW, Plane.sqSE]
theorem frontier_closedSquare_zero {r : ℝ} (hr : 0 ≤ r) :
    frontier (Plane.closedSquare 0 r) = ringSet r := by
  rw [← cover_squarePieces 0 hr, squarePieces_zero, cover_ringPieces hr]
public noncomputable def ringGraph (N : ℕ) (fresh anchors : List Plane) (r : ℝ) : Graph Plane Piece :=
  squareGraph (meshSegments N fresh) (meshPoints N fresh anchors) 0 r
theorem ringGraph_le (N : ℕ) (fresh anchors : List Plane) (r : ℝ) :
    ringGraph N fresh anchors r ≤ meshGraph N fresh anchors :=
  squareGraph_le
theorem squarePieces_zero_subset_meshSegments {N : ℕ} {fresh : List Plane} {r : ℝ}
    (hr : r ∈ meshRadii N) : ∀ P ∈ squarePieces 0 r, P ∈ meshSegments N fresh := by
  rw [squarePieces_zero]
  exact fun P hP => ring_ringPieces_mem hr hP
theorem ringGraph_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (anchors : List Plane) {r : ℝ}
    (hr : r ∈ meshRadii N) : (ringGraph N fresh anchors r).IsTwoConnected :=
  squareGraph_isTwoConnected (meshSegments_nondeg hN hfresh)
    (meshPoints_endsAreCut N fresh anchors) (meshPoints_meetsAreCut N fresh anchors)
    (meshRadii_pos hN hr) (squarePieces_zero_subset_meshSegments hr)
theorem mem_vertexSet_ringGraph {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) {anchors : List Plane} {r : ℝ}
    (hr : r ∈ meshRadii N) {y : Plane} (hy : y ∈ meshPoints N fresh anchors)
    (hyr : y ∈ ringSet r) : y ∈ V(ringGraph N fresh anchors r) :=
  mem_vertexSet_squareGraph (meshSegments_nondeg hN hfresh) (meshRadii_pos hN hr).le
    (squarePieces_zero_subset_meshSegments hr) hy
    (by rw [frontier_closedSquare_zero (meshRadii_pos hN hr).le]; exact hyr)
theorem inv_le_of_mem_meshRadii {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ meshRadii N) :
    ((N : ℝ)⁻¹) ≤ r := by
  obtain ⟨j, -, rfl⟩ := mem_meshRadii.1 hr
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le two_pos hN
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right hN0]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith
theorem spokePiece_inter_ringSet {N : ℕ} (hN : 2 ≤ N) {z : Plane} (hz : z ∈ modelCurve)
    {r : ℝ} (hr : r ∈ meshRadii N) : (spokePiece N z).seg ∩ ringSet r = {r • z} := by
  have hrpos : 0 < r := meshRadii_pos hN hr
  ext x
  rw [spokePiece_seg hN]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hx⟩
    have : t = r := by
      rw [← supNorm_smul_of_mem_modelCurve (le_trans (inv_cast_pos hN).le ht.1) hz]
      exact hx
    simp [this]
  · rintro rfl
    exact ⟨⟨r, ⟨inv_le_of_mem_meshRadii hN hr, meshRadii_le_one hN hr⟩, rfl⟩,
      supNorm_smul_of_mem_modelCurve hrpos.le hz⟩
theorem smul_mem_ringSet {r : ℝ} (hr : 0 ≤ r) {z : Plane} (hz : z ∈ modelCurve) :
    r • z ∈ ringSet r := supNorm_smul_of_mem_modelCurve hr hz
theorem smul_mem_meshPoints {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) : r • z ∈ meshPoints N fresh anchors := by
  have hzm : z ∈ modelCurve := hfresh z hz
  have hrpos : 0 < r := meshRadii_pos hN hr
  have hmemring : r • z ∈ cover (ringPieces r) := by
    rw [cover_ringPieces hrpos.le]; exact smul_mem_ringSet hrpos.le hzm
  obtain ⟨Q, hQ, hxQ⟩ := mem_cover_iff.1 hmemring
  set P : Piece := spokePiece N z with hP
  have hPmem : P ∈ meshSegments N fresh := spokePiece_mem_meshSegments hz
  have hQmem : Q ∈ meshSegments N fresh := ring_ringPieces_mem hr hQ
  have hQring : Q.seg ⊆ ringSet r := ringPieces_seg_subset hrpos.le hQ
  have hPQ : P ≠ Q := by
    intro h
    have h1 : Plane.supNorm z = r := hQring (h ▸ left_mem_segment ℝ P.1 P.2)
    have h2 : Plane.supNorm (((N : ℝ)⁻¹) • z) = r := hQring (h ▸ right_mem_segment ℝ P.1 P.2)
    rw [supNorm_smul_of_mem_modelCurve (inv_cast_pos hN).le hzm] at h2
    rw [show Plane.supNorm z = 1 from hzm] at h1
    exact absurd (h2.trans h1.symm) (ne_of_lt (inv_cast_lt_one hN))
  have hmeetsub : meetOf P Q ⊆ {r • z} := by
    rw [← spokePiece_inter_ringSet hN hzm hr]
    exact fun x hx => ⟨hx.1, hQring hx.2⟩
  have hmeetmem : r • z ∈ meetOf P Q :=
    ⟨((spokePiece_inter_ringSet hN hzm hr).symm ▸ rfl : r • z ∈ (spokePiece N z).seg ∩ ringSet r).1,
      hxQ⟩
  obtain ⟨u, v, huv, hu, -⟩ :=
    meshPoints_meetsAreCut N fresh anchors P hPmem Q hQmem hPQ ⟨_, hmeetmem⟩
  have : u = r • z := hmeetsub (huv ▸ left_mem_segment ℝ u v)
  exact this ▸ hu
theorem smul_mem_vertexSet_ringGraph {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) : r • z ∈ V(ringGraph N fresh anchors r) :=
  mem_vertexSet_ringGraph hN hfresh hr (smul_mem_meshPoints hN hfresh anchors hz hr)
    (smul_mem_ringSet (meshRadii_pos hN hr).le (hfresh z hz))
theorem smul_ne_smul {r : ℝ} (hr : r ≠ 0) {z w : Plane} (hzw : z ≠ w) : r • z ≠ r • w := by
  intro h
  exact hzw (smul_right_injective Plane hr h)
theorem mem_walkVertices_of_mem_points {pieces : List Piece} {points : List Plane}
    (hnd : ∀ P ∈ pieces, P.Nondeg) {P : Piece} (hP : P ∈ pieces) {W : List Piece}
    (hW : ∀ Q, Q ∈ W ↔ (Q ∈ E(overlayGraph pieces points) ∧ Q.seg ⊆ P.seg))
    {q : Plane} (hq : q ∈ points) (hqP : q ∈ P.seg) :
    q ∈ (overlayGraph pieces points).walkVertices P.1 W := by
  have hcov : Graph.edgesCover segmentDrawing W = P.seg := edgesCover_eq_seg hP hW
  rw [← hcov] at hqP
  obtain ⟨Q, hQ, hqQ⟩ := Graph.mem_edgesCover_iff.1 hqP
  rw [edgeArc_segmentDrawing] at hqQ
  have hQmem : Q ∈ overlayPieces pieces points := ((hW Q).1 hQ).1
  have hint : q ∉ Q.interior := overlayPieces_avoids hnd q hq Q hQmem
  have hend : q = Q.1 ∨ q = Q.2 := by
    by_contra hcon
    push Not at hcon
    exact hint (mem_openSegment_of_ne_left_right (Ne.symm hcon.1) (Ne.symm hcon.2) hqQ)
  exact Graph.mem_walkVertices_of_mem_covered
    (Graph.mem_coveredVertices hQ (overlayGraph_inc hQmem hend))
open scoped Classical in
public noncomputable def spokeWalk (N : ℕ) (fresh anchors : List Plane) (z : Plane) : List Piece :=
  if h : ∃ W : List Piece,
      (meshGraph N fresh anchors).IsPath z W (((N : ℝ)⁻¹) • z) ∧
        ∀ Q, Q ∈ W ↔ (Q ∈ E(meshGraph N fresh anchors) ∧ Q.seg ⊆ (spokePiece N z).seg)
    then h.choose else []
theorem spokeWalk_spec {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    (meshGraph N fresh anchors).IsPath z (spokeWalk N fresh anchors z) (((N : ℝ)⁻¹) • z) ∧
      ∀ Q, Q ∈ spokeWalk N fresh anchors z ↔
        (Q ∈ E(meshGraph N fresh anchors) ∧ Q.seg ⊆ (spokePiece N z).seg) := by
  classical
  have h : ∃ W : List Piece,
      (meshGraph N fresh anchors).IsPath z W (((N : ℝ)⁻¹) • z) ∧
        ∀ Q, Q ∈ W ↔ (Q ∈ E(meshGraph N fresh anchors) ∧ Q.seg ⊆ (spokePiece N z).seg) :=
    meshSubdividesToPath hN hfresh anchors _ (spokePiece_mem_meshSegments hz)
      (spokePiece_nondeg hN (hfresh z hz))
  rw [spokeWalk, dif_pos h]
  exact h.choose_spec
theorem spokeWalk_isPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh) :
    (meshGraph N fresh anchors).IsPath z (spokeWalk N fresh anchors z) (((N : ℝ)⁻¹) • z) :=
  (spokeWalk_spec hN hfresh anchors hz).1
theorem spokeWalk_seg_subset {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {Q : Piece} (hQ : Q ∈ spokeWalk N fresh anchors z) : Q.seg ⊆ (spokePiece N z).seg :=
  (((spokeWalk_spec hN hfresh anchors hz).2 Q).1 hQ).2
theorem smul_mem_walkVertices_spokeWalk {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) :
    r • z ∈ (meshGraph N fresh anchors).walkVertices z (spokeWalk N fresh anchors z) := by
  have hmem : r • z ∈ (spokePiece N z).seg :=
    ((spokePiece_inter_ringSet hN (hfresh z hz) hr).symm.subset rfl).1
  exact mem_walkVertices_of_mem_points (meshSegments_nondeg hN hfresh)
    (spokePiece_mem_meshSegments hz) (spokeWalk_spec hN hfresh anchors hz).2
    (smul_mem_meshPoints hN hfresh anchors hz hr) hmem
theorem walkVertices_spokeWalk_subset {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z : Plane} (hz : z ∈ fresh)
    {x : Plane}
    (hx : x ∈ (meshGraph N fresh anchors).walkVertices z (spokeWalk N fresh anchors z)) :
    x ∈ (spokePiece N z).seg :=
  walkVertices_subset_of_edges (left_mem_segment ℝ _ _)
    (fun _ hQ => spokeWalk_seg_subset hN hfresh anchors hz hQ) hx
theorem spokePiece_disjoint {N : ℕ} (hN : 2 ≤ N) {z w : Plane} (hz : z ∈ modelCurve)
    (hw : w ∈ modelCurve) (hzw : z ≠ w) {x : Plane} (hxz : x ∈ (spokePiece N z).seg)
    (hxw : x ∈ (spokePiece N w).seg) : False := by
  rw [spokePiece_seg hN] at hxz hxw
  obtain ⟨t, ht, hxt⟩ := hxz
  obtain ⟨s, hs, hxs⟩ := hxw
  have hxt' : t • z = x := hxt
  have hxs' : s • w = x := hxs
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (inv_cast_pos hN) ht.1
  have hspos : (0 : ℝ) ≤ s := le_trans (inv_cast_pos hN).le hs.1
  have h1 : Plane.supNorm x = t := by
    rw [← hxt']; exact supNorm_smul_of_mem_modelCurve htpos.le hz
  have h2 : Plane.supNorm x = s := by
    rw [← hxs']; exact supNorm_smul_of_mem_modelCurve hspos hw
  rw [show s = t from by rw [← h2, h1]] at hxs'
  exact hzw (smul_right_injective Plane (ne_of_gt htpos) (hxt'.trans hxs'.symm))
theorem ringGraph_edge_seg_subset {N : ℕ} {fresh anchors : List Plane} {r : ℝ} (hr : 0 ≤ r)
    {Q : Piece} (hQ : Q ∈ E(ringGraph N fresh anchors r)) : Q.seg ⊆ ringSet r := by
  rw [← frontier_closedSquare_zero hr]
  exact (mem_edgeSet_squareGraph_iff.1 hQ).2
open scoped Classical in
public noncomputable def ringArc (N : ℕ) (fresh anchors : List Plane) (r : ℝ) (a b : Plane) :
    List Piece :=
  if h : ∃ P : List Piece, (ringGraph N fresh anchors r).IsPath a P b then h.choose else []
theorem ringArc_isPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {r : ℝ}
    (hr : r ∈ meshRadii N) {a b : Plane} (ha : a ∈ V(ringGraph N fresh anchors r))
    (hb : b ∈ V(ringGraph N fresh anchors r)) :
    (ringGraph N fresh anchors r).IsPath a (ringArc N fresh anchors r a b) b := by
  classical
  have h : ∃ P : List Piece, (ringGraph N fresh anchors r).IsPath a P b :=
    (ringGraph_isTwoConnected hN hfresh anchors hr).connected.exists_isPath ha hb
  rw [ringArc, dif_pos h]
  exact h.choose_spec
public noncomputable def meshEar (N : ℕ) (fresh anchors : List Plane) (z w : Plane) : List Piece :=
  spokeWalk N fresh anchors z ++
    ringArc N fresh anchors ((N : ℝ)⁻¹) (((N : ℝ)⁻¹) • z) (((N : ℝ)⁻¹) • w) ++
    (spokeWalk N fresh anchors w).reverse
theorem meshEar_isPath {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshGraph N fresh anchors).IsPath z (meshEar N fresh anchors z w) w := by
  set G := meshGraph N fresh anchors with hG
  set rmin : ℝ := ((N : ℝ)⁻¹) with hrmin
  have hrm : rmin ∈ meshRadii N := inv_mem_meshRadii hN
  have hrmpos : 0 < rmin := inv_cast_pos hN
  have hzm : z ∈ modelCurve := hfresh z hz
  have hwm : w ∈ modelCurve := hfresh w hw
  have hP1 : G.IsPath z (spokeWalk N fresh anchors z) (rmin • z) :=
    spokeWalk_isPath hN hfresh anchors hz
  have hP3 : G.IsPath (rmin • w) (spokeWalk N fresh anchors w).reverse w :=
    (spokeWalk_isPath hN hfresh anchors hw).reverse
  have harc := ringArc_isPath hN hfresh anchors hrm
    (smul_mem_vertexSet_ringGraph hN hfresh anchors hz hrm)
    (smul_mem_vertexSet_ringGraph hN hfresh anchors hw hrm)
  have hP2 : G.IsPath (rmin • z) (ringArc N fresh anchors rmin (rmin • z) (rmin • w))
      (rmin • w) := harc.mono (ringGraph_le N fresh anchors rmin)
  have harcseg : ∀ Q ∈ ringArc N fresh anchors rmin (rmin • z) (rmin • w), Q.seg ⊆ ringSet rmin :=
    fun Q hQ => ringGraph_edge_seg_subset hrmpos.le (harc.isWalk.edgeSet_subset Q hQ)
  have hV2 : ∀ x ∈ G.walkVertices (rmin • z)
      (ringArc N fresh anchors rmin (rmin • z) (rmin • w)), x ∈ ringSet rmin :=
    fun x hx => walkVertices_subset_of_edges (smul_mem_ringSet hrmpos.le hzm) harcseg hx
  have hV3 : ∀ x ∈ G.walkVertices (rmin • w) (spokeWalk N fresh anchors w).reverse,
      x ∈ (spokePiece N w).seg := by
    refine fun x hx => walkVertices_subset_of_edges ?_ (fun Q hQ =>
      spokeWalk_seg_subset hN hfresh anchors hw (List.mem_reverse.1 hQ)) hx
    exact ((spokePiece_inter_ringSet hN hwm hrm).symm.subset rfl).1
  have hp1 : G.IsPath z (spokeWalk N fresh anchors z ++
      ringArc N fresh anchors rmin (rmin • z) (rmin • w)) (rmin • w) := by
    refine hP1.append_of_disjoint hP2 fun x hx hx2 => ?_
    have hxs : x ∈ (spokePiece N z).seg :=
      walkVertices_spokeWalk_subset hN hfresh anchors hz hx
    have := (spokePiece_inter_ringSet hN hzm hrm).subset ⟨hxs, hV2 x hx2⟩
    exact this
  have hV1 : ∀ x ∈ G.walkVertices z (spokeWalk N fresh anchors z ++
      ringArc N fresh anchors rmin (rmin • z) (rmin • w)),
      x ∈ (spokePiece N z).seg ∪ ringSet rmin := by
    refine fun x hx => walkVertices_subset_of_edges (Or.inl (left_mem_segment ℝ _ _))
      (fun Q hQ => ?_) hx
    rcases List.mem_append.1 hQ with h | h
    · exact (spokeWalk_seg_subset hN hfresh anchors hz h).trans Set.subset_union_left
    · exact (harcseg Q h).trans Set.subset_union_right
  refine hp1.append_of_disjoint hP3 fun x hx hx2 => ?_
  have hxw : x ∈ (spokePiece N w).seg := hV3 x hx2
  rcases hV1 x hx with h | h
  · exact absurd (spokePiece_disjoint hN hzm hwm hzw h hxw) not_false
  · exact (spokePiece_inter_ringSet hN hwm hrm).subset ⟨hxw, h⟩
public noncomputable def spokeGraph (N : ℕ) (fresh anchors : List Plane) (u : Plane) :
    Graph Plane Piece :=
  (meshGraph N fresh anchors).pathGraphOf u (spokeWalk N fresh anchors u)
theorem spokeGraph_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {u : Plane} (hu : u ∈ fresh) :
    spokeGraph N fresh anchors u ≤ meshGraph N fresh anchors :=
  Graph.pathGraphOf_le (spokeWalk_isPath hN hfresh anchors hu).isWalk
theorem smul_ne_self {N : ℕ} (hN : 2 ≤ N) {u : Plane} (hu : u ∈ modelCurve) {r : ℝ}
    (hr : r ∈ meshRadii N) (hr1 : r ≠ 1) : r • u ≠ u := by
  intro h
  have h1 : Plane.supNorm (r • u) = r :=
    supNorm_smul_of_mem_modelCurve (meshRadii_pos hN hr).le hu
  rw [h, show Plane.supNorm u = 1 from hu] at h1
  exact hr1 h1.symm
theorem smul_mem_coveredVertices_spokeWalk {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {u : Plane} (hu : u ∈ fresh)
    {r : ℝ} (hr : r ∈ meshRadii N) (hr1 : r ≠ 1) :
    r • u ∈ (meshGraph N fresh anchors).coveredVertices (spokeWalk N fresh anchors u) := by
  rcases Graph.mem_walkVertices_iff.1
    (smul_mem_walkVertices_spokeWalk hN hfresh anchors hu hr) with h | h
  · exact absurd h (smul_ne_self hN (hfresh u hu) hr hr1)
  · exact h
public noncomputable def meshCore (N : ℕ) (fresh anchors : List Plane) (z w : Plane) :
    Graph Plane Piece :=
  ((ringGraph N fresh anchors 1).union
      ((meshGraph N fresh anchors).pathGraphOf z (meshEar N fresh anchors z w))).union
    (ringGraph N fresh anchors ((N : ℝ)⁻¹))
theorem meshCore_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    meshCore N fresh anchors z w ≤ meshGraph N fresh anchors :=
  Graph.union_le
    (Graph.union_le (ringGraph_le N fresh anchors 1)
      (Graph.pathGraphOf_le (meshEar_isPath hN hfresh anchors hz hw hzw).isWalk))
    (ringGraph_le N fresh anchors _)
theorem mem_vertexSet_ringGraph_one {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {u : Plane} (hu : u ∈ fresh) :
    u ∈ V(ringGraph N fresh anchors 1) := by
  have := smul_mem_vertexSet_ringGraph hN hfresh anchors hu (one_mem_meshRadii hN)
  rwa [one_smul] at this
theorem meshCore_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ u ∈ fresh, u ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshCore N fresh anchors z w).IsTwoConnected := by
  set G := meshGraph N fresh anchors with hG
  set rmin : ℝ := ((N : ℝ)⁻¹) with hrmin
  have hrm : rmin ∈ meshRadii N := inv_mem_meshRadii hN
  have hear := meshEar_isPath hN hfresh anchors hz hw hzw
  have hearle : G.pathGraphOf z (meshEar N fresh anchors z w) ≤ G :=
    Graph.pathGraphOf_le hear.isWalk
  have h1 : ((ringGraph N fresh anchors 1).union
      (G.pathGraphOf z (meshEar N fresh anchors z w))).IsTwoConnected :=
    (ringGraph_isTwoConnected hN hfresh anchors (one_mem_meshRadii hN)).ear
      (Graph.Compatible.of_le_le (ringGraph_le N fresh anchors 1) hearle)
      hear.isPathGraph_pathGraphOf hzw
      (mem_vertexSet_ringGraph_one hN hfresh anchors hz)
      (mem_vertexSet_ringGraph_one hN hfresh anchors hw)
  have hrne : rmin ≠ 1 := (inv_cast_lt_one hN).ne
  have hmemz : rmin • z ∈ V(G.pathGraphOf z (meshEar N fresh anchors z w)) :=
    Graph.mem_walkVertices_of_mem_covered (Graph.coveredVertices_mono
      (fun _ hQ => List.mem_append_left _ (List.mem_append_left _ hQ))
      (smul_mem_coveredVertices_spokeWalk hN hfresh anchors hz hrm hrne))
  have hmemw : rmin • w ∈ V(G.pathGraphOf z (meshEar N fresh anchors z w)) :=
    Graph.mem_walkVertices_of_mem_covered (Graph.coveredVertices_mono
      (fun _ hQ => List.mem_append_right _ (List.mem_reverse.2 hQ))
      (smul_mem_coveredVertices_spokeWalk hN hfresh anchors hw hrm hrne))
  exact h1.union (Graph.Compatible.of_le_le
      (Graph.union_le (ringGraph_le N fresh anchors 1) hearle) (ringGraph_le N fresh anchors rmin))
    (ringGraph_isTwoConnected hN hfresh anchors hrm)
    (smul_ne_smul (ne_of_gt (inv_cast_pos hN)) hzw)
    (Or.inr hmemz) (smul_mem_vertexSet_ringGraph hN hfresh anchors hz hrm)
    (Or.inr hmemw) (smul_mem_vertexSet_ringGraph hN hfresh anchors hw hrm)
theorem smul_mem_walkVertices_meshEar {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) {r : ℝ} (hr : r ∈ meshRadii N) :
    r • z ∈ (meshGraph N fresh anchors).walkVertices z (meshEar N fresh anchors z w) ∧
      r • w ∈ (meshGraph N fresh anchors).walkVertices z (meshEar N fresh anchors z w) := by
  have hear := meshEar_isPath hN hfresh anchors hz hw hzw
  constructor
  · exact Graph.walkVertices_mono
      (fun _ hQ => List.mem_append_left _ (List.mem_append_left _ hQ))
      (smul_mem_walkVertices_spokeWalk hN hfresh anchors hz hr)
  · by_cases h1 : r = 1
    · rw [h1, one_smul]; exact hear.isWalk.target_mem_walkVertices
    · exact Graph.mem_walkVertices_of_mem_covered (Graph.coveredVertices_mono
        (fun _ hQ => List.mem_append_right _ (List.mem_reverse.2 hQ))
        (smul_mem_coveredVertices_spokeWalk hN hfresh anchors hw hr h1))
public noncomputable def attachRings (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece) :
    List ℝ → Graph Plane Piece
  | [] => K
  | r :: rs => (attachRings N fresh anchors K rs).union (ringGraph N fresh anchors r)
public noncomputable def attachSpokes (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece) :
    List Plane → Graph Plane Piece
  | [] => K
  | u :: us => (attachSpokes N fresh anchors K us).union (spokeGraph N fresh anchors u)
theorem le_attachRings (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece)
    (l : List ℝ) : K ≤ attachRings N fresh anchors K l := by
  induction l with
  | nil => exact le_refl K
  | cons r rs ih => exact ih.trans (Graph.left_le_union _ _)
theorem le_attachSpokes (N : ℕ) (fresh anchors : List Plane) (K : Graph Plane Piece)
    (l : List Plane) : K ≤ attachSpokes N fresh anchors K l := by
  induction l with
  | nil => exact le_refl K
  | cons u us ih => exact ih.trans (Graph.left_le_union _ _)
theorem attachRings_le {N : ℕ} {fresh anchors : List Plane} {K : Graph Plane Piece}
    (hK : K ≤ meshGraph N fresh anchors) (l : List ℝ) :
    attachRings N fresh anchors K l ≤ meshGraph N fresh anchors := by
  induction l with
  | nil => exact hK
  | cons r rs ih => exact Graph.union_le ih (ringGraph_le _ _ _ _)
theorem attachSpokes_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) {anchors : List Plane} {K : Graph Plane Piece}
    (hK : K ≤ meshGraph N fresh anchors) {l : List Plane} (hl : ∀ u ∈ l, u ∈ fresh) :
    attachSpokes N fresh anchors K l ≤ meshGraph N fresh anchors := by
  induction l with
  | nil => exact hK
  | cons u us ih =>
    exact Graph.union_le (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (spokeGraph_le hN hfresh anchors (hl u List.mem_cons_self))
theorem ringGraph_le_attachRings {N : ℕ} {fresh anchors : List Plane} {K : Graph Plane Piece}
    (hK : K ≤ meshGraph N fresh anchors) {l : List ℝ} {r : ℝ} (hr : r ∈ l) :
    ringGraph N fresh anchors r ≤ attachRings N fresh anchors K l := by
  induction l with
  | nil => exact absurd hr (List.not_mem_nil)
  | cons r' rs ih =>
    rcases List.mem_cons.1 hr with rfl | h
    · exact (Graph.Compatible.of_le_le (attachRings_le hK rs)
        (ringGraph_le N fresh anchors r)).right_le_union
    · exact (ih h).trans (Graph.left_le_union _ _)
theorem spokeGraph_le_attachSpokes {N : ℕ} {fresh anchors : List Plane}
    {K : Graph Plane Piece} (hK : K ≤ meshGraph N fresh anchors) {l : List Plane} {u : Plane}
    (hN : 2 ≤ N) (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (hl : ∀ x ∈ l, x ∈ fresh)
    (hu : u ∈ l) : spokeGraph N fresh anchors u ≤ attachSpokes N fresh anchors K l := by
  induction l with
  | nil => exact absurd hu (List.not_mem_nil)
  | cons u' us ih =>
    rcases List.mem_cons.1 hu with rfl | h
    · exact (Graph.Compatible.of_le_le
        (attachSpokes_le hN hfresh hK fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (spokeGraph_le hN hfresh anchors (hl u List.mem_cons_self))).right_le_union
    · exact (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h).trans (Graph.left_le_union _ _)
theorem attachRings_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) {anchors : List Plane} {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) {K : Graph Plane Piece}
    (hK : K.IsTwoConnected) (hKle : K ≤ meshGraph N fresh anchors)
    (hzK : ∀ r ∈ meshRadii N, r • z ∈ V(K)) (hwK : ∀ r ∈ meshRadii N, r • w ∈ V(K))
    {l : List ℝ} (hl : ∀ r ∈ l, r ∈ meshRadii N) :
    (attachRings N fresh anchors K l).IsTwoConnected := by
  induction l with
  | nil => exact hK
  | cons r rs ih =>
    have hrm : r ∈ meshRadii N := hl r List.mem_cons_self
    have hacc := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmono := (le_attachRings N fresh anchors K rs).vertexSet_mono
    exact hacc.union (Graph.Compatible.of_le_le
        (attachRings_le hKle rs) (ringGraph_le N fresh anchors r))
      (ringGraph_isTwoConnected hN hfresh anchors hrm)
      (smul_ne_smul (ne_of_gt (meshRadii_pos hN hrm)) hzw)
      (hmono (hzK r hrm)) (smul_mem_vertexSet_ringGraph hN hfresh anchors hz hrm)
      (hmono (hwK r hrm)) (smul_mem_vertexSet_ringGraph hN hfresh anchors hw hrm)
theorem attachSpokes_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) {anchors : List Plane} {K : Graph Plane Piece}
    (hK : K.IsTwoConnected) (hKle : K ≤ meshGraph N fresh anchors)
    (houter : ∀ u ∈ fresh, u ∈ V(K)) (hinner : ∀ u ∈ fresh, ((N : ℝ)⁻¹) • u ∈ V(K))
    {l : List Plane} (hl : ∀ u ∈ l, u ∈ fresh) :
    (attachSpokes N fresh anchors K l).IsTwoConnected := by
  induction l with
  | nil => exact hK
  | cons u us ih =>
    have hu : u ∈ fresh := hl u List.mem_cons_self
    have hacc := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmono := (le_attachSpokes N fresh anchors K us).vertexSet_mono
    refine hacc.ear (Graph.Compatible.of_le_le
        (attachSpokes_le hN hfresh hKle fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (spokeGraph_le hN hfresh anchors hu))
      (spokeWalk_isPath hN hfresh anchors hu).isPathGraph_pathGraphOf ?_
      (hmono (houter u hu)) (hmono (hinner u hu))
    exact fun h => smul_ne_self hN (hfresh u hu) (inv_mem_meshRadii hN)
      (inv_cast_lt_one hN).ne h.symm
public noncomputable def meshAssembly (N : ℕ) (fresh anchors : List Plane) (z w : Plane) :
    Graph Plane Piece :=
  attachSpokes N fresh anchors
    (attachRings N fresh anchors (meshCore N fresh anchors z w) (meshRadii N)) fresh
theorem meshAssembly_le {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    meshAssembly N fresh anchors z w ≤ meshGraph N fresh anchors :=
  attachSpokes_le hN hfresh
    (attachRings_le (meshCore_le hN hfresh anchors hz hw hzw) (meshRadii N)) fun _ hx => hx
theorem meshAssembly_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshAssembly N fresh anchors z w).IsTwoConnected := by
  have hcore := meshCore_isTwoConnected hN hfresh anchors hz hw hzw
  have hcorele := meshCore_le hN hfresh anchors hz hw hzw
  have hzK : ∀ r ∈ meshRadii N, r • z ∈ V(meshCore N fresh anchors z w) := fun r hr =>
    Or.inl (Or.inr (smul_mem_walkVertices_meshEar hN hfresh anchors hz hw hzw hr).1)
  have hwK : ∀ r ∈ meshRadii N, r • w ∈ V(meshCore N fresh anchors z w) := fun r hr =>
    Or.inl (Or.inr (smul_mem_walkVertices_meshEar hN hfresh anchors hz hw hzw hr).2)
  have hrings := attachRings_isTwoConnected hN hfresh hz hw hzw hcore hcorele hzK hwK
    (l := meshRadii N) fun _ hx => hx
  refine attachSpokes_isTwoConnected hN hfresh hrings
    (attachRings_le hcorele (meshRadii N)) ?_ ?_ fun _ hx => hx
  · exact fun u hu => (le_attachRings N fresh anchors _ (meshRadii N)).vertexSet_mono
      (Or.inl (Or.inl (mem_vertexSet_ringGraph_one hN hfresh anchors hu)))
  · exact fun u hu => (le_attachRings N fresh anchors _ (meshRadii N)).vertexSet_mono
      (Or.inr (smul_mem_vertexSet_ringGraph hN hfresh anchors hu (inv_mem_meshRadii hN)))
theorem vertexSet_meshGraph_subset_meshAssembly {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    V(meshGraph N fresh anchors) ⊆ V(meshAssembly N fresh anchors z w) := by
  have hcorele := meshCore_le hN hfresh anchors hz hw hzw
  intro v hv
  obtain ⟨Q, hQ, hvQ⟩ := meshGraph_mem_vertexSet.1 hv
  obtain ⟨R, hR, hsub⟩ := meshGraph_edge_source hQ
  have hvseg : v ∈ Q.seg := by
    rcases hvQ with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hvR : v ∈ R.seg := hsub hvseg
  have hvp : v ∈ meshPoints N fresh anchors :=
    overlayPieces_ends_cut (meshPoints_endsAreCut N fresh anchors) Q hQ v hvQ
  rcases mem_meshSegments.1 hR with ⟨r, hr, hRr⟩ | ⟨u, hu, rfl⟩
  ·
    have hvring : v ∈ V(ringGraph N fresh anchors r) :=
      mem_vertexSet_ringGraph hN hfresh hr hvp
        (ringPieces_seg_subset (meshRadii_pos hN hr).le hRr hvR)
    exact (le_attachSpokes N fresh anchors _ fresh).vertexSet_mono
      ((ringGraph_le_attachRings hcorele hr).vertexSet_mono hvring)
  ·
    have hvwalk : v ∈ (meshGraph N fresh anchors).walkVertices u (spokeWalk N fresh anchors u) :=
      mem_walkVertices_of_mem_points (meshSegments_nondeg hN hfresh)
        (spokePiece_mem_meshSegments hu) (spokeWalk_spec hN hfresh anchors hu).2 hvp hvR
    exact (spokeGraph_le_attachSpokes (l := fresh)
      (attachRings_le hcorele (meshRadii N)) hN hfresh (fun _ hx => hx) hu).vertexSet_mono hvwalk
theorem meshGraph_isTwoConnected {N : ℕ} (hN : 2 ≤ N) {fresh : List Plane}
    (hfresh : ∀ x ∈ fresh, x ∈ modelCurve) (anchors : List Plane) {z w : Plane}
    (hz : z ∈ fresh) (hw : w ∈ fresh) (hzw : z ≠ w) :
    (meshGraph N fresh anchors).IsTwoConnected :=
  (meshAssembly_isTwoConnected hN hfresh anchors hz hw hzw).of_le_of_vertexSet_subset
    (meshAssembly_le hN hfresh anchors hz hw hzw)
    (vertexSet_meshGraph_subset_meshAssembly hN hfresh anchors hz hw hzw)
theorem squareMesh_isTwoConnected {fresh : List Plane} (hfresh : ∀ x ∈ fresh, x ∈ modelCurve)
    {δ : ℝ} (hdense : FreshDense fresh δ) (hδ : δ < 4) (anchors : List Plane) :
    (squareMesh δ fresh anchors).IsTwoConnected := by
  obtain ⟨z, hz, w, hw, hzw⟩ := exists_two_distinct_fresh_of_freshDense hdense hδ
  exact meshGraph_isTwoConnected (two_le_meshCount δ) hfresh anchors hz hw hzw
end Schoenflies
end


-- === MOD: Schoenflies.FiniteTransferTargetMesh ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
variable {S₀ : CellStructure Piece} {srcOuter srcDom tgtDom : Set Plane}
theorem squareMesh_nonouter_incident_eq
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) {z : Plane} (hz : z ∈ modelCurve) {P Q : Piece}
    (hP : P ∈ E(squareMesh delta fresh anchors))
    (hQ : Q ∈ E(squareMesh delta fresh anchors))
    (hPinc : (squareMesh delta fresh anchors).Inc P z)
    (hQinc : (squareMesh delta fresh anchors).Inc Q z)
    (hPnot : ¬ edgeArc segmentDrawing P ⊆ modelCurve)
    (hQnot : ¬ edgeArc segmentDrawing Q ⊆ modelCurve) :
    P = Q := by
  have hdraw := squareMesh_isDrawing hfresh delta anchors
  have endpoint_data : ∀ {R : Piece}, R ∈ E(squareMesh delta fresh anchors) →
      (squareMesh delta fresh anchors).Inc R z →
      ¬ edgeArc segmentDrawing R ⊆ modelCurve →
      R ∈ E(squareMesh delta fresh anchors) ∧
        (z = R.1 ∨ z = R.2) ∧ ¬ R.seg ⊆ modelCurve ∧ z ∈ fresh := by
    intro R hR hRinc hRnot
    have hzArc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hRinc
    have hzSeg : z ∈ R.seg := by
      rwa [edgeArc_segmentDrawing] at hzArc
    have hmeet : (R.seg ∩ modelCurve).Nonempty := ⟨z, hzSeg, hz⟩
    have hRnotSeg : ¬ R.seg ⊆ modelCurve := by
      simpa only [edgeArc_segmentDrawing] using hRnot
    obtain ⟨w, hwFresh, hinter, hwEnd, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hR hmeet hRnotSeg
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hinter ▸ ⟨hzSeg, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    exact ⟨hR, hzw ▸ hwEnd, hRnotSeg, hzw ▸ hwFresh⟩
  have hPd := endpoint_data hP hPinc hPnot
  have hQd := endpoint_data hQ hQinc hQnot
  obtain ⟨R, hR, huniq⟩ :=
    squareMesh_unique_inner_edge hfresh delta anchors hPd.2.2.2
  exact (huniq P ⟨hPd.1, hPd.2.1, hPd.2.2.1⟩).trans
    (huniq Q ⟨hQd.1, hQd.2.1, hQd.2.2.1⟩).symm
theorem nonouterIncidenceUniqueAtBoundary_squareMesh
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) :
    NonouterIncidenceUniqueAtBoundary
      (squareMesh delta fresh anchors) segmentDrawing modelCurve := by
  intro z P Q hz hP hQ hPinc hQinc hPnot hQnot
  exact squareMesh_nonouter_incident_eq hfresh delta hz hP hQ hPinc hQinc hPnot hQnot
theorem exists_finiteGraph_edgeRelabeling_avoiding
    {β : Type*} (γ : Type*) [Infinite γ] (H : Graph Plane β) [H.Finite]
    (used : Set γ) (hused : used.Finite) :
    ∃ name : β → γ, InjOn name E(H) ∧ ∀ e ∈ E(H), name e ∉ used := by
  classical
  obtain ⟨freshName, hfreshName, havoid⟩ :=
    exists_injective_avoiding used hused E(H)
  let fallback : γ := Classical.choice (inferInstance : Nonempty γ)
  let name : β → γ := fun e =>
    if he : e ∈ E(H) then freshName ⟨e, he⟩ else fallback
  refine ⟨name, ?_, ?_⟩
  · intro e he g hg heg
    have hnames : freshName (⟨e, he⟩ : E(H)) = freshName ⟨g, hg⟩ := by
      dsimp only [name] at heg
      rw [dif_pos he, dif_pos hg] at heg
      exact heg
    exact congrArg Subtype.val (hfreshName hnames)
  · intro e he
    dsimp only [name]
    rw [dif_pos he]
    exact havoid (⟨e, he⟩ : E(H))
theorem exists_squareMesh_edgeRelabeling_avoiding (γ : Type*) [Infinite γ]
    (delta : ℝ) (fresh anchors : List Plane) (used : Set γ) (hused : used.Finite) :
    ∃ name : Piece → γ, InjOn name E(squareMesh delta fresh anchors) ∧
      ∀ e ∈ E(squareMesh delta fresh anchors), name e ∉ used :=
  exists_finiteGraph_edgeRelabeling_avoiding γ (squareMesh delta fresh anchors) used hused
theorem squareMesh_relabelEdges_finite {γ : Type*}
    (delta : ℝ) (fresh anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(squareMesh delta fresh anchors)) :
    ((squareMesh delta fresh anchors).relabelEdges name hname).Finite :=
  Graph.Finite.relabelEdges hname
theorem squareMesh_relabelEdges_isDrawing {γ : Type*}
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (name : Piece → γ)
    (hname : InjOn name E(squareMesh delta fresh anchors)) :
    Graph.IsDrawing ((squareMesh delta fresh anchors).relabelEdges name hname)
      ((squareMesh delta fresh anchors).relabelDrawing name segmentDrawing) :=
  (squareMesh_isDrawing hfresh delta anchors).relabelEdges hname
theorem squareMesh_pointSet_relabelEdges {γ : Type*}
    (delta : ℝ) (fresh anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(squareMesh delta fresh anchors)) :
    Graph.pointSet ((squareMesh delta fresh anchors).relabelEdges name hname)
        ((squareMesh delta fresh anchors).relabelDrawing name segmentDrawing) =
      Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing :=
  Graph.pointSet_relabelEdges hname
theorem squareMesh_relabelEdges_isTwoConnected {γ : Type*}
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (name : Piece → γ) (hname : InjOn name E(squareMesh delta fresh anchors)) :
    ((squareMesh delta fresh anchors).relabelEdges name hname).IsTwoConnected :=
  (squareMesh_isTwoConnected hfresh hdense hdelta anchors).relabelEdges hname
theorem squareMesh_edge_dichotomy
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) {dom : Set Plane}
    (hpointSet : Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing ⊆ dom) :
    ∀ ⦃f⦄, f ∈ E(squareMesh delta fresh anchors) →
      edgeArc segmentDrawing f ⊆ modelCurve ∨
        (IsPolygonal (edgeArc segmentDrawing f) ∧
          edgeArc segmentDrawing f \ V(squareMesh delta fresh anchors) ⊆
            dom \ modelCurve) := by
  intro f hf
  by_cases hout : edgeArc segmentDrawing f ⊆ modelCurve
  · exact Or.inl hout
  · refine Or.inr ⟨?_, ?_⟩
    · rw [edgeArc_segmentDrawing]
      exact isPolygonal_segment _ _
    · intro x hx
      refine ⟨hpointSet (Graph.edgeArc_subset_pointSet hf hx.1), ?_⟩
      intro hxOuter
      have hxSeg : x ∈ f.seg := by
        rw [← edgeArc_segmentDrawing]
        exact hx.1
      have hnotSeg : ¬ f.seg ⊆ modelCurve := by
        simpa only [edgeArc_segmentDrawing] using hout
      obtain ⟨z, -, hinter, hzEnd, -⟩ :=
        squareMesh_inner_edge_at_fresh hfresh delta hf ⟨x, hxSeg, hxOuter⟩ hnotSeg
      have hxz : x = z := by
        have : x ∈ ({z} : Set Plane) := hinter ▸ ⟨hxSeg, hxOuter⟩
        simpa only [Set.mem_singleton_iff] using this
      obtain ⟨-, -, hlink⟩ := (squareMesh_isDrawing hfresh delta anchors).edge_param hf
      apply hx.2
      rw [hxz]
      rcases hzEnd with rfl | rfl
      · simpa [segmentDrawing] using hlink.left_mem
      · simpa [segmentDrawing] using hlink.right_mem
theorem isSourceExtension_relabelledSquareMesh
    {γ : Type*} {Sbase : CellStructure γ}
    {srcOuter srcDom tgtDom : Set Plane}
    (P : GeneratedPair Sbase srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (name : Piece → γ) (hname : InjOn name E(squareMesh delta fresh anchors))
    (hvertices : V(P.tgt.graph) ⊆ V(squareMesh delta fresh anchors))
    (hskeleton : P.tgt.skeletonSet ⊆
      Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing)
    (hedge : ∀ ⦃e : γ⦄, e ∈ E(P.str.skel) → ∀ ⦃f : Piece⦄,
      f ∈ E(squareMesh delta fresh anchors) →
      (edgeArc segmentDrawing f ∩
        (P.tgt.cell e \ V(squareMesh delta fresh anchors))).Nonempty →
      edgeArc segmentDrawing f ⊆ edgeArc P.tgt.drawing e)
    (hpointSet : Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing ⊆ tgtDom)
    (hdichotomy : ∀ ⦃f⦄, f ∈ E(squareMesh delta fresh anchors) →
      edgeArc segmentDrawing f ⊆ modelCurve ∨
        (IsPolygonal (edgeArc segmentDrawing f) ∧
          edgeArc segmentDrawing f \ V(squareMesh delta fresh anchors) ⊆
            tgtDom \ modelCurve))
    (hconnected : IsConnected
      (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \ modelCurve)) :
    IsSourceExtension P.tgt modelCurve tgtDom
      ((squareMesh delta fresh anchors).relabelEdges name hname)
      ((squareMesh delta fresh anchors).relabelDrawing name segmentDrawing) where
  finite := squareMesh_relabelEdges_finite delta fresh anchors name hname
  isDrawing := squareMesh_relabelEdges_isDrawing hfresh delta name hname
  isTwoConnected := squareMesh_relabelEdges_isTwoConnected hfresh hdense hdelta name hname
  vertexSet_subset := by
    rw [Graph.vertexSet_relabelEdges]
    exact hvertices
  skeletonSet_subset := by
    rw [squareMesh_pointSet_relabelEdges]
    exact hskeleton
  edge_subset := by
    intro e he d hd hmeet
    obtain ⟨f, hf, rfl⟩ := hd
    rw [Graph.edgeArc_relabelDrawing hname hf, Graph.vertexSet_relabelEdges] at hmeet
    rw [Graph.edgeArc_relabelDrawing hname hf]
    exact hedge he hf hmeet
  pointSet_subset := by
    rw [squareMesh_pointSet_relabelEdges]
    exact hpointSet
  edge_dichotomy := by
    intro d hd
    obtain ⟨f, hf, rfl⟩ := hd
    rw [Graph.edgeArc_relabelDrawing hname hf, Graph.vertexSet_relabelEdges]
    exact hdichotomy hf
  isConnected := by
    rw [squareMesh_pointSet_relabelEdges]
    exact hconnected
theorem isSourceExtension_relabelledSquareMesh_closedSquare
    {γ : Type*} {Sbase : CellStructure γ} {srcOuter srcDom : Set Plane}
    (P : GeneratedPair Sbase srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (name : Piece → γ) (hname : InjOn name E(squareMesh delta fresh anchors))
    (hvertices : V(P.tgt.graph) ⊆ V(squareMesh delta fresh anchors))
    (hskeleton : P.tgt.skeletonSet ⊆
      Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing)
    (hedge : ∀ ⦃e : γ⦄, e ∈ E(P.str.skel) → ∀ ⦃f : Piece⦄,
      f ∈ E(squareMesh delta fresh anchors) →
      (edgeArc segmentDrawing f ∩
        (P.tgt.cell e \ V(squareMesh delta fresh anchors))).Nonempty →
      edgeArc segmentDrawing f ⊆ edgeArc P.tgt.drawing e) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((squareMesh delta fresh anchors).relabelEdges name hname)
      ((squareMesh delta fresh anchors).relabelDrawing name segmentDrawing) := by
  have hpoint := squareMesh_pointSet_subset hfresh delta anchors
  obtain ⟨z, hz, -, -, -⟩ := exists_two_distinct_fresh_of_freshDense hdense hdelta
  exact isSourceExtension_relabelledSquareMesh P hfresh hdense hdelta name hname
    hvertices hskeleton hedge hpoint (squareMesh_edge_dichotomy hfresh delta hpoint)
    (squareMesh_isConnected_diff hfresh delta anchors hz)
theorem targetBoundaryAnchored_squareMesh
    {γ : Type*} {Sbase : CellStructure γ}
    (P : GeneratedPair Sbase srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ) :
    TargetBoundaryAnchored P (squareMesh delta fresh anchors) segmentDrawing := by
  intro f y hf hinc hy hnot
  have hdraw := squareMesh_isDrawing hfresh delta anchors
  obtain ⟨z, hlink⟩ := hinc
  have hyArc : y ∈ edgeArc segmentDrawing f :=
    (hdraw.edge_isArcBetween hlink).left_mem
  have hySeg : y ∈ f.seg := by
    rwa [edgeArc_segmentDrawing] at hyArc
  have hmeet : (f.seg ∩ modelCurve).Nonempty := ⟨y, hySeg, hy⟩
  have hnotSeg : ¬ f.seg ⊆ modelCurve := by
    simpa only [edgeArc_segmentDrawing] using hnot
  obtain ⟨w, hw, hinter, -, -⟩ :=
    squareMesh_inner_edge_at_fresh hfresh delta hf hmeet hnotSeg
  have hyw : y = w := by
    have : y ∈ ({w} : Set Plane) := hinter ▸ ⟨hySeg, hy⟩
    simpa only [Set.mem_singleton_iff] using this
  rw [hyw]
  exact hstrong w hw
theorem targetEarEndpointsOuterOnly_squareMesh
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ)
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      (squareMesh delta fresh anchors) segmentDrawing)
    {B : Graph Plane Piece} {a b : Plane} {D : List Piece} {par : Piece → Piece}
    (hBH : B ≤ squareMesh delta fresh anchors)
    (hpath : (squareMesh delta fresh anchors).IsPath a D b) (hab : a ≠ b)
    (haB : a ∈ V(B)) (hbB : b ∈ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B))
    {T : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom}
    (hT : IsTargetPartialTransferOf T P B segmentDrawing par)
    (w : TargetSideEarStepData T B (squareMesh delta fresh anchors)
      segmentDrawing a b D) :
    (T.src.pos w.splitData.source ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.source) ∧
    (T.src.pos w.splitData.target ∈ srcOuter →
      T.str.OuterOnlyAt w.splitData.target) := by
  exact targetEarEndpointsOuterOnly_of_nonouterIncidenceUnique P hH
    (nonouterIncidenceUniqueAtBoundary_squareMesh hfresh delta)
    hBH hpath hab haB hbB hnew hT w
theorem targetEarFreshCombinatorics_squareMesh_of_outerIncidenceAtMostTwo
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ)
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      (squareMesh delta fresh anchors) segmentDrawing)
    (htwo : ∀ (S : CellStructure Piece), GeneratedStructure S₀ S →
      S.OuterIncidenceAtMostTwoEverywhere) :
    TargetEarFreshCombinatorics P (squareMesh delta fresh anchors) segmentDrawing := by
  intro B a b D hB hBH hpath hab haB hbB hint hnew T par hT w
  obtain ⟨hsourceOuterOnly, htargetOuterOnly⟩ :=
    targetEarEndpointsOuterOnly_squareMesh P hfresh delta hH hBH hpath hab
      haB hbB hnew hT w
  let d := w.splitData
  have hsourceSub : T.str.sub d.source d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.source_mem_cells₁))
  have htargetSub : T.str.sub d.target d.face :=
    d.sub_face.2 (Or.inr (Or.inl d.target_mem_cells₁))
  have htwoT := htwo T.str T.generated
  constructor
  · intro hx
    have houter : T.str.OuterOnlyAt d.source := hsourceOuterOnly hx
    exact ⟨T.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt d.source_mem_skel houter,
      T.unique_source_face_of_outerOnly d.source_mem_skel d.face_mem hsourceSub
        houter (htwoT d.source)⟩
  · intro hx
    have houter : T.str.OuterOnlyAt d.target := htargetOuterOnly hx
    exact ⟨T.source_pos_notMem_nonboundaryGraph_of_outerOnlyAt d.target_mem_skel houter,
      T.unique_source_face_of_outerOnly d.target_mem_skel d.face_mem htargetSub
        houter (htwoT d.target)⟩
theorem targetEarFreshCombinatorics_squareMesh_of_outerCycle
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ)
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      (squareMesh delta fresh anchors) segmentDrawing)
    (hcycle : S₀.OuterEdgesFormCycle) :
    TargetEarFreshCombinatorics P (squareMesh delta fresh anchors) segmentDrawing :=
  targetEarFreshCombinatorics_squareMesh_of_outerIncidenceAtMostTwo
    P hfresh delta hH fun _ h => h.outerIncidenceAtMostTwoEverywhere hcycle
theorem finite_transfer_toward_source_squareMesh
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ)
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      (squareMesh delta fresh anchors) segmentDrawing)
    (hcomb : TargetEarFreshCombinatorics P
      (squareMesh delta fresh anchors) segmentDrawing) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom) (par : Piece → Piece),
      IsTargetTransferOf T P (squareMesh delta fresh anchors) segmentDrawing par :=
  finite_transfer_toward_source_of_boundaryAnchored hH
    (targetBoundaryAnchored_squareMesh P hfresh hstrong delta) hcomb
theorem finite_transfer_toward_source_squareMesh_of_outerIncidenceAtMostTwo
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ)
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      (squareMesh delta fresh anchors) segmentDrawing)
    (htwo : ∀ (S : CellStructure Piece), GeneratedStructure S₀ S →
      S.OuterIncidenceAtMostTwoEverywhere) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom) (par : Piece → Piece),
      IsTargetTransferOf T P (squareMesh delta fresh anchors) segmentDrawing par :=
  finite_transfer_toward_source_squareMesh P hfresh hstrong delta hH
    (targetEarFreshCombinatorics_squareMesh_of_outerIncidenceAtMostTwo
      P hfresh delta hH htwo)
theorem finite_transfer_toward_source_squareMesh_of_outerCycle
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ)
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      (squareMesh delta fresh anchors) segmentDrawing)
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom modelCurve tgtDom) (par : Piece → Piece),
      IsTargetTransferOf T P (squareMesh delta fresh anchors) segmentDrawing par :=
  finite_transfer_toward_source_squareMesh P hfresh hstrong delta hH
    (targetEarFreshCombinatorics_squareMesh_of_outerCycle P hfresh delta hH hcycle)
theorem finite_transfer_toward_source_relabelledSquareMesh_of_outerCycle
    {γ : Type*} [Infinite γ] {Sbase : CellStructure γ}
    (P : GeneratedPair Sbase srcOuter srcDom modelCurve tgtDom)
    {fresh anchors : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ) (name : Piece → γ)
    (hname : InjOn name E(squareMesh delta fresh anchors))
    (hH : IsSourceExtension P.tgt modelCurve tgtDom
      ((squareMesh delta fresh anchors).relabelEdges name hname)
      ((squareMesh delta fresh anchors).relabelDrawing name segmentDrawing))
    (hcycle : Sbase.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair Sbase srcOuter srcDom modelCurve tgtDom) (par : γ → γ),
      IsTargetTransferOf T P
        ((squareMesh delta fresh anchors).relabelEdges name hname)
        ((squareMesh delta fresh anchors).relabelDrawing name segmentDrawing) par :=
  finite_transfer_toward_source_of_boundaryGeometry hH
    (TargetBoundaryAnchored.relabelEdges
      (targetBoundaryAnchored_squareMesh (anchors := anchors) P hfresh hstrong delta) hname)
    (NonouterIncidenceUniqueAtBoundary.relabelEdges
      (nonouterIncidenceUniqueAtBoundary_squareMesh (anchors := anchors) hfresh delta) hname)
    hcycle
end Schoenflies
end


-- === MOD: Schoenflies.TargetOverlay ===
section
open Set
open scoped Graph
namespace Schoenflies
open Graph
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
public structure TargetSegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) where
  pieces : List Piece
  nondeg : ∀ Q ∈ pieces, Q.Nondeg
  cover_eq : cover pieces = P.tgt.skeletonSet
  source : ∀ Q ∈ pieces, ∃ e ∈ E(P.str.skel), Q.seg ⊆ edgeArc P.tgt.drawing e
namespace GeneratedPair
theorem exists_targetSegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    Nonempty (TargetSegmentCover P) := by
  letI : Graph.Finite P.tgt.graph :=
    CellStructure.Realization.finite_graph P.tgt
  have hincident : ∀ z ∈ V(P.tgt.graph), ∃ e, P.tgt.graph.Inc e z := by
    intro z hz
    obtain ⟨w, hw, hwz, -⟩ :=
      P.tgt_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne z z
    obtain ⟨D, hD⟩ :=
      (P.tgt_isWeaklyAdmissible.isTwoConnected.connected.reaches hz hw).exists_isPath
    obtain ⟨e, -, hinc⟩ := hD.isWalk.exists_inc_source
      (hD.ne_nil (Ne.symm hwz))
    exact ⟨e, hinc⟩
  have hpoly : ∀ e ∈ E(P.tgt.graph), IsPolygonal (edgeArc P.tgt.drawing e) := by
    intro e he
    apply P.tgt_isPolygonal
    rwa [P.tgt.edgeSet_graph] at he
  obtain ⟨pieces, hnd, hcover, hsource⟩ :=
    P.tgt.isDrawing.exists_segmentCover (G := P.tgt.graph) hpoly hincident
  refine ⟨⟨pieces, hnd, hcover, ?_⟩⟩
  intro Q hQ
  obtain ⟨e, he, hsub⟩ := hsource Q hQ
  exact ⟨e, by rwa [P.tgt.edgeSet_graph] at he, hsub⟩
end GeneratedPair
namespace TargetSegmentCover
variable {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}
public noncomputable def squareMeshPieces (delta : ℝ) (fresh anchors : List Plane) : List Piece :=
  (squareMesh delta fresh anchors).edgeFinset.toList
@[simp] theorem mem_squareMeshPieces {delta : ℝ} {fresh anchors : List Plane} {R : Piece} :
    R ∈ squareMeshPieces delta fresh anchors ↔ R ∈ E(squareMesh delta fresh anchors) := by
  simp [squareMeshPieces, Graph.mem_edgeFinset]
theorem cover_squareMeshPieces (delta : ℝ) (fresh anchors : List Plane) :
    cover (squareMeshPieces delta fresh anchors) =
      Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := mem_cover_iff.1 hx
    exact Or.inr (Set.mem_iUnion₂_of_mem (mem_squareMeshPieces.1 hR) (by
      rwa [edgeArc_segmentDrawing]))
  · intro hx
    rcases hx with hxV | hxE
    · obtain ⟨R, hR, hxR⟩ := meshGraph_mem_vertexSet.1 hxV
      exact mem_cover_iff.2 ⟨R, mem_squareMeshPieces.2 hR, by
        rcases hxR with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩
    · obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 hxE
      exact mem_cover_iff.2 ⟨R, mem_squareMeshPieces.2 hR, by
        rwa [← edgeArc_segmentDrawing]⟩
public noncomputable def meshPieces (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) : List Piece :=
  Q.pieces ++ squareMeshPieces delta fresh anchors
public noncomputable def meshOverlay (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) : Graph Plane Piece :=
  attachGraph (Q.meshPieces delta fresh anchors)
    (anchors ++ P.tgt.graph.vertexFinset.toList)
public instance meshOverlay_finite (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) : (Q.meshOverlay delta fresh anchors).Finite :=
  attachGraph_finite _ _
theorem meshPieces_nondeg (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve) (delta : ℝ)
    (anchors : List Plane) :
    ∀ R ∈ Q.meshPieces delta fresh anchors, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact Q.nondeg R hR
  · exact meshGraph_edge_nondeg (two_le_meshCount delta) hfresh
      (mem_squareMeshPieces.1 hR)
theorem meshOverlay_isDrawing (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    Graph.IsDrawing (Q.meshOverlay delta fresh anchors) segmentDrawing :=
  attachGraph_isDrawing (Q.meshPieces_nondeg hfresh delta anchors) _
theorem meshOverlay_pointSet (Q : TargetSegmentCover P)
    (delta : ℝ) (fresh anchors : List Plane) :
    Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing =
      P.tgt.skeletonSet ∪
        Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing := by
  rw [meshOverlay, attachGraph_pointSet, meshPieces, cover_append, Q.cover_eq,
    cover_squareMeshPieces]
theorem targetSkeleton_subset_meshOverlay (Q : TargetSegmentCover P)
    (delta : ℝ) (fresh anchors : List Plane) :
    P.tgt.skeletonSet ⊆
      Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing := by
  rw [Q.meshOverlay_pointSet]
  exact subset_union_left
theorem squareMesh_subset_meshOverlay (Q : TargetSegmentCover P)
    (delta : ℝ) (fresh anchors : List Plane) :
    Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing ⊆
      Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing := by
  rw [Q.meshOverlay_pointSet]
  exact subset_union_right
theorem targetVertices_subset_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    V(P.tgt.graph) ⊆ V(Q.meshOverlay delta fresh anchors) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.meshPieces_nondeg hfresh delta anchors)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right anchors (by
      rw [Finset.mem_toList, mem_vertexFinset]
      exact hx)
  · rw [meshPieces, cover_append, Q.cover_eq]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)
theorem squareMeshVertices_subset_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    V(squareMesh delta fresh anchors) ⊆ V(Q.meshOverlay delta fresh anchors) := by
  intro x hx
  obtain ⟨R, hR, hxR⟩ := meshGraph_mem_vertexSet.1 hx
  change x ∈ V(overlayGraph (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.meshPieces_nondeg hfresh delta anchors)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right Q.pieces (mem_squareMeshPieces.2 hR)) x hxR
  · exact mem_cover_iff.2 ⟨R,
      List.mem_append_right Q.pieces (mem_squareMeshPieces.2 hR), by
        rcases hxR with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩
theorem meshOverlay_edge_source (Q : TargetSegmentCover P)
    {delta : ℝ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ E(Q.meshOverlay delta fresh anchors)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ meshSegments (meshCount delta) fresh, R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · obtain ⟨B, hB, hAB⟩ := meshGraph_edge_source (mem_squareMeshPieces.1 hA)
    exact Or.inr ⟨B, hB, hsub.trans hAB⟩
theorem meshOverlay_edge_source_squareMesh (Q : TargetSegmentCover P)
    {delta : ℝ} {fresh anchors : List Plane} {R : Piece}
    (hR : R ∈ E(Q.meshOverlay delta fresh anchors)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ E(squareMesh delta fresh anchors), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · exact Or.inr ⟨A, mem_squareMeshPieces.1 hA, hsub⟩
theorem segments_from_common_end_comparable {z a r s : Plane} (hza : z ≠ a)
    (hr : r ∈ segment ℝ z a) (hs : s ∈ segment ℝ z a) :
    segment ℝ z r ⊆ segment ℝ z s ∨ segment ℝ z s ⊆ segment ℝ z r := by
  rcases le_total (dist z r) (dist z s) with hrs | hsr
  · apply Or.inl
    apply (convex_segment z s).segment_subset (left_mem_segment ℝ z s)
    exact mem_segment_of_dist_le hza (left_mem_segment ℝ z a) hs hr
      (by simp) hrs
  · apply Or.inr
    apply (convex_segment z r).segment_subset (left_mem_segment ℝ z r)
    exact mem_segment_of_dist_le hza (left_mem_segment ℝ z a) hr hs
      (by simp) hsr
theorem piece_segments_comparable_of_common_source_end
    {A R S : Piece} {z : Plane} (hA : A.Nondeg)
    (hzA : z = A.1 ∨ z = A.2) (hRA : R.seg ⊆ A.seg) (hSA : S.seg ⊆ A.seg)
    (hzR : z = R.1 ∨ z = R.2) (hzS : z = S.1 ∨ z = S.2) :
    R.seg ⊆ S.seg ∨ S.seg ⊆ R.seg := by
  obtain ⟨a, hAseg, hza⟩ : ∃ a, A.seg = segment ℝ z a ∧ z ≠ a := by
    rcases hzA with hzA | hzA
    · refine ⟨A.2, ?_, ?_⟩
      · simp only [Piece.seg, hzA]
      · intro h
        exact hA (hzA.symm.trans h)
    · refine ⟨A.1, ?_, ?_⟩
      · simp only [Piece.seg, hzA, segment_symm]
      · intro h
        exact hA (h.symm.trans hzA)
  obtain ⟨r, hRseg, hrA⟩ : ∃ r, R.seg = segment ℝ z r ∧ r ∈ A.seg := by
    rcases hzR with hzR | hzR
    · exact ⟨R.2, by simp only [Piece.seg, hzR],
        hRA (right_mem_segment ℝ R.1 R.2)⟩
    · exact ⟨R.1, by simp only [Piece.seg, hzR, segment_symm],
        hRA (left_mem_segment ℝ R.1 R.2)⟩
  obtain ⟨s, hSseg, hsA⟩ : ∃ s, S.seg = segment ℝ z s ∧ s ∈ A.seg := by
    rcases hzS with hzS | hzS
    · exact ⟨S.2, by simp only [Piece.seg, hzS],
        hSA (right_mem_segment ℝ S.1 S.2)⟩
    · exact ⟨S.1, by simp only [Piece.seg, hzS, segment_symm],
        hSA (left_mem_segment ℝ S.1 S.2)⟩
  rw [hRseg, hSseg]
  exact segments_from_common_end_comparable hza (hAseg ▸ hrA) (hAseg ▸ hsA)
theorem meshOverlay_edge_subset (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    ∀ ⦃e⦄, e ∈ E(P.str.skel) → ∀ ⦃R : Piece⦄,
      R ∈ E(Q.meshOverlay delta fresh anchors) →
      (edgeArc segmentDrawing R ∩
        (P.tgt.cell e \ V(Q.meshOverlay delta fresh anchors))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc P.tgt.drawing e := by
  intro e he R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ edgeArc P.tgt.drawing e := by
    rw [P.tgt.cell_edge hab] at hzCell
    exact hzCell.1
  have hznotOldVertex : z ∉ V(P.tgt.graph) := by
    intro hzV
    rcases P.tgt.isDrawing.vertex_mem_edgeArc (hab.map P.tgt.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.tgt.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.tgt.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have hzSkeleton : z ∈ P.tgt.skeletonSet :=
    P.tgt.cell_subset_skeletonSet (Or.inr he) hzCell
  have hzCover : z ∈ cover Q.pieces := by
    rw [Q.cover_eq]
    exact hzSkeleton
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, hAg⟩ := Q.source A hA
  have hzg : z ∈ edgeArc P.tgt.drawing g := hAg hzA
  have heg : e = g := P.tgt.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ edgeArc P.tgt.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.meshPieces delta fresh anchors)
        (anchors ++ P.tgt.graph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_left _ hA) hzA
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.meshOverlay_isDrawing hfresh delta anchors).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold
theorem target_isPlaneSubdivisionExtension (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    IsPlaneSubdivisionExtension P.tgt.graph P.tgt.drawing
      (Q.meshOverlay delta fresh anchors) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := P.tgt.isDrawing
  isDrawing := Q.meshOverlay_isDrawing hfresh delta anchors
  vertexSet_subset := Q.targetVertices_subset_meshOverlay hfresh delta anchors
  pointSet_subset := by
    change P.tgt.skeletonSet ⊆ _
    exact Q.targetSkeleton_subset_meshOverlay delta fresh anchors
  edge_subset := by
    intro e he R hR hmeet
    have heS : e ∈ E(P.str.skel) := by
      rwa [P.tgt.edgeSet_graph] at he
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heS
    apply Q.meshOverlay_edge_subset hfresh delta anchors heS hR
    obtain ⟨z, hzR, hze, hznot⟩ := hmeet
    refine ⟨z, hzR, ?_, hznot⟩
    rw [P.tgt.cell_edge hab]
    refine ⟨hze, ?_⟩
    intro hzEnds
    rcases hzEnds with hza | hzb
    · apply hznot
      rw [hza]
      exact Q.targetVertices_subset_meshOverlay hfresh delta anchors (by
        rw [P.tgt.vertexSet_graph]
        exact ⟨a, hab.left_mem, rfl⟩)
    · apply hznot
      rw [hzb]
      exact Q.targetVertices_subset_meshOverlay hfresh delta anchors (by
        rw [P.tgt.vertexSet_graph]
        exact ⟨b, hab.right_mem, rfl⟩)
theorem squareMesh_isPlaneSubdivisionExtension (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    IsPlaneSubdivisionExtension (squareMesh delta fresh anchors) segmentDrawing
      (Q.meshOverlay delta fresh anchors) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := squareMesh_isDrawing hfresh delta anchors
  isDrawing := Q.meshOverlay_isDrawing hfresh delta anchors
  vertexSet_subset := Q.squareMeshVertices_subset_meshOverlay hfresh delta anchors
  pointSet_subset := Q.squareMesh_subset_meshOverlay delta fresh anchors
  edge_subset := by
    intro e he R hR hmeet
    obtain ⟨z, hzR, hze, hznot⟩ := hmeet
    obtain ⟨R', hR', hzR', hR'e⟩ :=
      exists_overlayPiece_mem_subset
        (points := attachPoints (Q.meshPieces delta fresh anchors)
          (anchors ++ P.tgt.graph.vertexFinset.toList))
        (P₀ := e) (List.mem_append_right Q.pieces (mem_squareMeshPieces.2 he))
        (by rwa [edgeArc_segmentDrawing] at hze)
    have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
      rwa [edgeArc_segmentDrawing]
    have hRR' : R = R' :=
      (Q.meshOverlay_isDrawing hfresh delta anchors).unique_edge_at
        hR hR' hznot hzR hzR'Arc
    rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
    exact hR'e
theorem targetTrace_isTwoConnected (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    (Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
      P.tgt.skeletonSet).IsTwoConnected :=
  (Q.target_isPlaneSubdivisionExtension hfresh delta anchors).trace_isTwoConnected
    P.tgt_isWeaklyAdmissible.isTwoConnected
theorem squareMeshTrace_isTwoConnected (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (anchors : List Plane) :
    (Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
      (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing)).IsTwoConnected :=
  (Q.squareMesh_isPlaneSubdivisionExtension hfresh delta anchors).trace_isTwoConnected
    (squareMesh_isTwoConnected hfresh hdense hdelta anchors)
theorem meshOverlay_isTwoConnected (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (anchors : List Plane) :
    (Q.meshOverlay delta fresh anchors).IsTwoConnected := by
  let T := Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
    P.tgt.skeletonSet
  let M := Graph.traceGraph (Q.meshOverlay delta fresh anchors) segmentDrawing
    (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing)
  have hT2 : T.IsTwoConnected := Q.targetTrace_isTwoConnected hfresh delta anchors
  have hM2 : M.IsTwoConnected :=
    Q.squareMeshTrace_isTwoConnected hfresh hdense hdelta anchors
  obtain ⟨z, hz, w, hw, hzw⟩ := exists_two_distinct_fresh_of_freshDense hdense hdelta
  have hzSquare : z ∈ V(squareMesh delta fresh anchors) :=
    end_mem_vertexSet_meshGraph (spokePiece_mem_meshSegments hz) (Or.inl rfl)
  have hwSquare : w ∈ V(squareMesh delta fresh anchors) :=
    end_mem_vertexSet_meshGraph (spokePiece_mem_meshSegments hw) (Or.inl rfl)
  have hzOverlay : z ∈ V(Q.meshOverlay delta fresh anchors) :=
    Q.squareMeshVertices_subset_meshOverlay hfresh delta anchors
      hzSquare
  have hwOverlay : w ∈ V(Q.meshOverlay delta fresh anchors) :=
    Q.squareMeshVertices_subset_meshOverlay hfresh delta anchors
      hwSquare
  have hzTarget : z ∈ P.tgt.skeletonSet := by
    apply P.tgt.outerSet_subset_skeletonSet
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hfresh z hz
  have hwTarget : w ∈ P.tgt.skeletonSet := by
    apply P.tgt.outerSet_subset_skeletonSet
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hfresh w hw
  have hzMesh : z ∈ Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing :=
    Graph.vertexSet_subset_pointSet hzSquare
  have hwMesh : w ∈ Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing :=
    Graph.vertexSet_subset_pointSet hwSquare
  have hzT : z ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hzOverlay, hzTarget⟩
  have hwT : w ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hwOverlay, hwTarget⟩
  have hzM : z ∈ V(M) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hzOverlay, hzMesh⟩
  have hwM : w ∈ V(M) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hwOverlay, hwMesh⟩
  have hcompat : T.Compatible M :=
    Graph.Compatible.of_le_le (Graph.traceGraph_le _) (Graph.traceGraph_le _)
  have hU2 : (T.union M).IsTwoConnected :=
    hT2.union hcompat hM2 hzw hzT hzM hwT hwM
  apply hU2.of_le_of_vertexSet_subset
    (Graph.union_le (Graph.traceGraph_le _) (Graph.traceGraph_le _))
  intro x hx
  rw [Graph.vertexSet_union]
  have hxPoint : x ∈ Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing :=
    Graph.vertexSet_subset_pointSet hx
  rw [Q.meshOverlay_pointSet] at hxPoint
  rcases hxPoint with hxTarget | hxMesh
  · exact Or.inl (by rw [Graph.traceGraph_vertexSet]; exact ⟨hx, hxTarget⟩)
  · exact Or.inr (by rw [Graph.traceGraph_vertexSet]; exact ⟨hx, hxMesh⟩)
theorem meshOverlay_pointSet_subset (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing ⊆
      Plane.closedSquare 0 1 := by
  rw [Q.meshOverlay_pointSet]
  exact Set.union_subset P.tgt_isWeaklyAdmissible.skeletonSet_subset
    (squareMesh_pointSet_subset hfresh delta anchors)
theorem meshOverlay_edge_dichotomy (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) :
    ∀ ⦃R⦄, R ∈ E(Q.meshOverlay delta fresh anchors) →
      edgeArc segmentDrawing R ⊆ modelCurve ∨
        (IsPolygonal (edgeArc segmentDrawing R) ∧
          edgeArc segmentDrawing R \ V(Q.meshOverlay delta fresh anchors) ⊆
            Plane.closedSquare 0 1 \ modelCurve) := by
  intro R hR
  by_cases houter : edgeArc segmentDrawing R ⊆ modelCurve
  · exact Or.inl houter
  · refine Or.inr ⟨?_, ?_⟩
    · rw [edgeArc_segmentDrawing]
      exact isPolygonal_segment _ _
    · intro x hx
      refine ⟨Q.meshOverlay_pointSet_subset hfresh delta anchors
        (Graph.edgeArc_subset_pointSet hR hx.1), ?_⟩
      intro hxOuter
      have hxMeshOuter :
          x ∈ ⋃ A ∈ outerEdges (meshCount delta) fresh anchors, A.seg := by
        rw [squareMesh_cover_outerEdges]
        exact hxOuter
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 hxMeshOuter
      obtain ⟨R', hR', hxR', hR'A⟩ :=
        exists_overlayPiece_mem_subset
          (points := attachPoints (Q.meshPieces delta fresh anchors)
            (anchors ++ P.tgt.graph.vertexFinset.toList))
          (P₀ := A) (List.mem_append_right Q.pieces
            (mem_squareMeshPieces.2 hA.1)) hxA
      have hxR'Arc : x ∈ edgeArc segmentDrawing R' := by
        rwa [edgeArc_segmentDrawing]
      have hRR' : R = R' :=
        (Q.meshOverlay_isDrawing hfresh delta anchors).unique_edge_at
          hR hR' hx.2 hx.1 hxR'Arc
      apply houter
      rw [hRR', edgeArc_segmentDrawing]
      exact hR'A.trans hA.2
theorem newTargetBoundaryAnchored_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ) (anchors : List Plane) :
    NewTargetBoundaryAnchored P P.tgt.skeletonSet
      (Q.meshOverlay delta fresh anchors) segmentDrawing := by
  intro B hBH hbase R z hR hRnew hinc hz hnot
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hinc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  rcases Q.meshOverlay_edge_source_squareMesh hR with hOld | hMesh
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase : edgeArc segmentDrawing R ⊆ P.tgt.skeletonSet := by
      rw [edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hRnew (edge_mem_of_edgeArc_subset_pointSet hdraw hBH hR
      (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hinter, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hinter ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    rw [hzw]
    exact hstrong w hwFresh
public def FreshAvoidsTargetNonouterEdges
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (fresh : List Plane) : Prop :=
  ∀ z ∈ fresh, ∀ e ∈ E(P.str.skel), e ∉ E(P.str.outerGraph) →
    z ∉ edgeArc P.tgt.drawing e
theorem mem_targetVertex_of_mem_nonouter_edgeArc_modelCurve
    {e : γ} (he : e ∈ E(P.str.skel)) (heNotOuter : e ∉ E(P.str.outerGraph))
    {z : Plane} (hze : z ∈ edgeArc P.tgt.drawing e) (hz : z ∈ modelCurve) :
    z ∈ V(P.tgt.graph) := by
  have hzOuter : z ∈ P.tgt.outerSet := by
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hz
  rcases hzOuter with hzV | hzE
  · exact (P.str.outerGraph_le.map P.tgt.pos).vertexSet_mono hzV
  · obtain ⟨f, hfOuter, hzf⟩ := Set.mem_iUnion₂.1 hzE
    have hf : f ∈ E(P.str.outerGraph) := by
      rwa [Graph.edgeSet_map] at hfOuter
    have heTgt : e ∈ E(P.tgt.graph) := by rwa [P.tgt.edgeSet_graph]
    have hfTgt : f ∈ E(P.tgt.graph) := by
      rw [P.tgt.edgeSet_graph]
      exact P.str.outerGraph_le.edgeSet_mono hf
    exact (P.tgt.isDrawing.edge_inter heTgt hfTgt
      (fun hef => heNotOuter (hef ▸ hf)) hze hzf).1
theorem freshAvoidsTargetNonouterEdges_of_avoids_targetVertices
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (havoid : ∀ z ∈ fresh, z ∉ V(P.tgt.graph)) :
    FreshAvoidsTargetNonouterEdges P fresh := by
  intro z hzFresh e he heNotOuter hze
  exact havoid z hzFresh
    (mem_targetVertex_of_mem_nonouter_edgeArc_modelCurve he heNotOuter hze
      (hfresh z hzFresh))
theorem meshOverlay_inc_endpoint (Q : TargetSegmentCover P)
    {delta : ℝ} {fresh anchors : List Plane} {R : Piece} {z : Plane}
    (hinc : (Q.meshOverlay delta fresh anchors).Inc R z) :
    z = R.1 ∨ z = R.2 := by
  obtain ⟨w, hw⟩ := hinc
  change (overlayGraph (Q.meshPieces delta fresh anchors)
    (attachPoints (Q.meshPieces delta fresh anchors)
      (anchors ++ P.tgt.graph.vertexFinset.toList))).IsLink R z w at hw
  rcases (overlayGraph_isLink.1 hw).2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
theorem meshOverlay_mesh_edges_eq_at_boundary (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) {z : Plane} (hz : z ∈ modelCurve)
    {R S : Piece} (hR : R ∈ E(Q.meshOverlay delta fresh anchors))
    (hS : S ∈ E(Q.meshOverlay delta fresh anchors))
    (hRinc : (Q.meshOverlay delta fresh anchors).Inc R z)
    (hSinc : (Q.meshOverlay delta fresh anchors).Inc S z)
    (hRnot : ¬ edgeArc segmentDrawing R ⊆ modelCurve)
    (hSnot : ¬ edgeArc segmentDrawing S ⊆ modelCurve)
    {A C : Piece} (hA : A ∈ E(squareMesh delta fresh anchors))
    (hC : C ∈ E(squareMesh delta fresh anchors))
    (hRA : R.seg ⊆ A.seg) (hSC : S.seg ⊆ C.seg) : R = S := by
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hRinc
  have hzSarc : z ∈ edgeArc segmentDrawing S := hdraw.inc_mem_edgeArc hSinc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  have hzSseg : z ∈ S.seg := by rwa [edgeArc_segmentDrawing] at hzSarc
  have hzA : z ∈ A.seg := hRA hzRseg
  have hzC : z ∈ C.seg := hSC hzSseg
  have hAnot : ¬ A.seg ⊆ modelCurve := by
    intro hAouter
    apply hRnot
    rw [edgeArc_segmentDrawing]
    exact hRA.trans hAouter
  have hCnot : ¬ C.seg ⊆ modelCurve := by
    intro hCouter
    apply hSnot
    rw [edgeArc_segmentDrawing]
    exact hSC.trans hCouter
  obtain ⟨w, hwFresh, hAw, hwA, -⟩ :=
    squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
  obtain ⟨v, hvFresh, hCv, hvC, -⟩ :=
    squareMesh_inner_edge_at_fresh hfresh delta hC ⟨z, hzC, hz⟩ hCnot
  have hzw : z = w := by
    have : z ∈ ({w} : Set Plane) := hAw ▸ ⟨hzA, hz⟩
    simpa only [Set.mem_singleton_iff] using this
  have hzv : z = v := by
    have : z ∈ ({v} : Set Plane) := hCv ▸ ⟨hzC, hz⟩
    simpa only [Set.mem_singleton_iff] using this
  have hzFresh : z ∈ fresh := hzw ▸ hwFresh
  have hzAend : z = A.1 ∨ z = A.2 := hzw ▸ hwA
  have hzCend : z = C.1 ∨ z = C.2 := hzv ▸ hvC
  obtain ⟨U, hU, huniq⟩ :=
    squareMesh_unique_inner_edge hfresh delta anchors hzFresh
  have hAU : A = U := huniq A ⟨hA, hzAend, hAnot⟩
  have hCU : C = U := huniq C ⟨hC, hzCend, hCnot⟩
  have hAC : A = C := hAU.trans hCU.symm
  have hSA : S.seg ⊆ A.seg := by rwa [hAC]
  have hcomp := piece_segments_comparable_of_common_source_end
    (meshGraph_edge_nondeg (two_le_meshCount delta) hfresh hA)
    hzAend hRA hSA (Q.meshOverlay_inc_endpoint hRinc)
      (Q.meshOverlay_inc_endpoint hSinc)
  rcases hcomp with hsub | hsub
  · exact eq_of_edgeArc_subset hdraw hR hS (by
      simpa only [edgeArc_segmentDrawing] using hsub)
  · exact (eq_of_edgeArc_subset hdraw hS hR (by
      simpa only [edgeArc_segmentDrawing] using hsub)).symm
theorem noNewNonouterIncidenceAtBoundary_meshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    (delta : ℝ) (anchors : List Plane) :
    NoNewNonouterIncidenceAtBoundary P.tgt.skeletonSet
      (Q.meshOverlay delta fresh anchors) segmentDrawing modelCurve := by
  intro B hBH hbase z R S hz hR hSB hRinc hSincB hRnot hSnot hRnew
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hS : S ∈ E(Q.meshOverlay delta fresh anchors) := hBH.edgeSet_mono hSB
  have hSinc : (Q.meshOverlay delta fresh anchors).Inc S z :=
    (hBH.inc_congr hSB).1 hSincB
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hRinc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  rcases Q.meshOverlay_edge_source_squareMesh hR with hROld | hRMesh
  · obtain ⟨A, hA, hRA⟩ := hROld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase : edgeArc segmentDrawing R ⊆ P.tgt.skeletonSet := by
      rw [edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hRnew (edge_mem_of_edgeArc_subset_pointSet hdraw hBH hR
      (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hRMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hRnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hAw, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hAw ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    have hzFresh : z ∈ fresh := hzw ▸ hwFresh
    rcases Q.meshOverlay_edge_source_squareMesh hS with hSOld | hSMesh
    · obtain ⟨C, hC, hSC⟩ := hSOld
      obtain ⟨e, he, hCe⟩ := Q.source C hC
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        apply hSnot
        rw [edgeArc_segmentDrawing]
        apply hSC.trans
        apply hCe.trans
        intro x hx
        rw [← P.tgt_isWeaklyAdmissible.outerSet_eq]
        exact Graph.edgeArc_subset_pointSet (by
          rw [Graph.edgeSet_map]
          exact heOuter) hx
      apply havoid z hzFresh e he heNotOuter
      apply hCe
      apply hSC
      have hzSarc : z ∈ edgeArc segmentDrawing S := hdraw.inc_mem_edgeArc hSinc
      rwa [edgeArc_segmentDrawing] at hzSarc
    · obtain ⟨C, hC, hSC⟩ := hSMesh
      have hRS : R = S := Q.meshOverlay_mesh_edges_eq_at_boundary hfresh delta anchors
        hz hR hS hRinc hSinc hRnot hSnot hA hC hRA hSC
      exact hRnew (hRS ▸ hSB)
theorem newTargetBoundaryAnchored_relabelledMeshOverlay (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) :
    NewTargetBoundaryAnchored P P.tgt.skeletonSet
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) := by
  intro B hBH hbase d z hd hdnew hinc hz hnot
  obtain ⟨R, hR, rfl⟩ := hd
  obtain ⟨R', hR', hR'name, hR'inc⟩ :=
    (Graph.relabelEdges_inc (Q.meshOverlay delta fresh anchors) name hname
      (name R) z).1 hinc
  have hR'R : R' = R := hname hR' hR hR'name
  subst R'
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hdrawRelabelled := hdraw.relabelEdges hname
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hR'inc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  have hRnot : ¬ edgeArc segmentDrawing R ⊆ modelCurve := by
    intro hsub
    apply hnot
    rwa [Graph.edgeArc_relabelDrawing hname hR]
  rcases Q.meshOverlay_edge_source_squareMesh hR with hOld | hMesh
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase :
        edgeArc ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing)
          (name R) ⊆ P.tgt.skeletonSet := by
      rw [Graph.edgeArc_relabelDrawing hname hR, edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hdnew (edge_mem_of_edgeArc_subset_pointSet hdrawRelabelled hBH
      ⟨R, hR, rfl⟩ (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hRnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hinter, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hinter ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    rw [hzw]
    exact hstrong w hwFresh
theorem noNewNonouterIncidenceAtBoundary_relabelledMeshOverlay
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) :
    NoNewNonouterIncidenceAtBoundary P.tgt.skeletonSet
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing)
      modelCurve := by
  intro B hBH hbase z d k hz hd hk hdinc hkinc hdnot hknot hdnew
  obtain ⟨R, hR, rfl⟩ := hd
  have hkH : k ∈ E((Q.meshOverlay delta fresh anchors).relabelEdges name hname) :=
    hBH.edgeSet_mono hk
  obtain ⟨S, hS, rfl⟩ := hkH
  obtain ⟨R', hR', hR'name, hR'inc⟩ :=
    (Graph.relabelEdges_inc (Q.meshOverlay delta fresh anchors) name hname
      (name R) z).1 hdinc
  have hR'R : R' = R := hname hR' hR hR'name
  subst R'
  have hSincRelabelled :
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname).Inc
        (name S) z := (hBH.inc_congr hk).1 hkinc
  obtain ⟨S', hS', hS'name, hS'inc⟩ :=
    (Graph.relabelEdges_inc (Q.meshOverlay delta fresh anchors) name hname
      (name S) z).1 hSincRelabelled
  have hS'S : S' = S := hname hS' hS hS'name
  subst S'
  have hdraw := Q.meshOverlay_isDrawing hfresh delta anchors
  have hdrawRelabelled := hdraw.relabelEdges hname
  have hRnot : ¬ edgeArc segmentDrawing R ⊆ modelCurve := by
    intro hsub
    apply hdnot
    rwa [Graph.edgeArc_relabelDrawing hname hR]
  have hSnot : ¬ edgeArc segmentDrawing S ⊆ modelCurve := by
    intro hsub
    apply hknot
    rwa [Graph.edgeArc_relabelDrawing hname hS]
  have hzRarc : z ∈ edgeArc segmentDrawing R := hdraw.inc_mem_edgeArc hR'inc
  have hzRseg : z ∈ R.seg := by rwa [edgeArc_segmentDrawing] at hzRarc
  rcases Q.meshOverlay_edge_source_squareMesh hR with hROld | hRMesh
  · obtain ⟨A, hA, hRA⟩ := hROld
    obtain ⟨e, he, hAe⟩ := Q.source A hA
    have hRbase :
        edgeArc ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing)
          (name R) ⊆ P.tgt.skeletonSet := by
      rw [Graph.edgeArc_relabelDrawing hname hR, edgeArc_segmentDrawing]
      exact hRA.trans (hAe.trans (Graph.edgeArc_subset_pointSet (by
        rw [P.tgt.edgeSet_graph]
        exact he)))
    exact (hdnew (edge_mem_of_edgeArc_subset_pointSet hdrawRelabelled hBH
      ⟨R, hR, rfl⟩ (hRbase.trans hbase))).elim
  · obtain ⟨A, hA, hRA⟩ := hRMesh
    have hzA : z ∈ A.seg := hRA hzRseg
    have hAnot : ¬ A.seg ⊆ modelCurve := by
      intro hAouter
      apply hRnot
      rw [edgeArc_segmentDrawing]
      exact hRA.trans hAouter
    obtain ⟨w, hwFresh, hAw, -, -⟩ :=
      squareMesh_inner_edge_at_fresh hfresh delta hA ⟨z, hzA, hz⟩ hAnot
    have hzw : z = w := by
      have : z ∈ ({w} : Set Plane) := hAw ▸ ⟨hzA, hz⟩
      simpa only [Set.mem_singleton_iff] using this
    have hzFresh : z ∈ fresh := hzw ▸ hwFresh
    rcases Q.meshOverlay_edge_source_squareMesh hS with hSOld | hSMesh
    · obtain ⟨C, hC, hSC⟩ := hSOld
      obtain ⟨e, he, hCe⟩ := Q.source C hC
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        apply hSnot
        rw [edgeArc_segmentDrawing]
        apply hSC.trans
        apply hCe.trans
        intro x hx
        rw [← P.tgt_isWeaklyAdmissible.outerSet_eq]
        exact Graph.edgeArc_subset_pointSet (by
          rw [Graph.edgeSet_map]
          exact heOuter) hx
      apply havoid z hzFresh e he heNotOuter
      apply hCe
      apply hSC
      have hzSarc : z ∈ edgeArc segmentDrawing S := hdraw.inc_mem_edgeArc hS'inc
      rwa [edgeArc_segmentDrawing] at hzSarc
    · obtain ⟨C, hC, hSC⟩ := hSMesh
      have hRS : R = S := Q.meshOverlay_mesh_edges_eq_at_boundary hfresh delta anchors
        hz hR hS hR'inc hS'inc hRnot hSnot hA hC hRA hSC
      exact hdnew (hRS ▸ hk)
public def OpenTargetLocallyWiderThan (P : GeneratedPair S₀ srcOuter srcDom modelCurve
    (Plane.closedSquare 0 1)) (delta : ℝ) : Prop :=
  ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
    ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
      IsPreconnected A ∧ z ∈ A ∧
        ∃ x ∈ A, ∃ y ∈ A, delta < dist x y
public structure FiniteOpenTargetCover
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) where
  pieces : List (Set Plane)
  covers : ∀ z ∈ P.tgt.skeletonSet \ modelCurve, ∃ A ∈ pieces, z ∈ A
  subset_open : ∀ A ∈ pieces, A ⊆ P.tgt.skeletonSet \ modelCurve
  preconnected : ∀ A ∈ pieces, IsPreconnected A
  nontrivial : ∀ A ∈ pieces, ∃ x ∈ A, ∃ y ∈ A, x ≠ y
theorem IsArcBetween.exists_two_mem_diff {A : Set Plane} {p q : Plane}
    (h : IsArcBetween A p q) :
    ∃ x ∈ A \ {p, q}, ∃ y ∈ A \ {p, q}, x ≠ y := by
  obtain ⟨f, -, hinj, himage, hzero, hone⟩ := h
  let x := f (1 / 3)
  let y := f (2 / 3)
  have hxI : (1 / 3 : ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hyI : (2 / 3 : ℝ) ∈ unitInterval := by norm_num [unitInterval]
  have hzeroI : (0 : ℝ) ∈ unitInterval := zero_mem_I
  have honeI : (1 : ℝ) ∈ unitInterval := one_mem_I
  have hxA : x ∈ A := by
    rw [← himage]
    exact ⟨1 / 3, hxI, rfl⟩
  have hyA : y ∈ A := by
    rw [← himage]
    exact ⟨2 / 3, hyI, rfl⟩
  have hxEnds : x ∉ ({p, q} : Set Plane) := by
    rintro (hxp | hxq)
    · have hfun : f (1 / 3) = f 0 := by
        calc f (1 / 3) = x := rfl
          _ = p := hxp
          _ = f 0 := hzero.symm
      have : (1 / 3 : ℝ) = 0 := hinj hxI hzeroI hfun
      norm_num at this
    · have hxq' : x = q := by simpa using hxq
      have hfun : f (1 / 3) = f 1 := by
        calc f (1 / 3) = x := rfl
          _ = q := hxq'
          _ = f 1 := hone.symm
      have : (1 / 3 : ℝ) = 1 := hinj hxI honeI hfun
      norm_num at this
  have hyEnds : y ∉ ({p, q} : Set Plane) := by
    rintro (hyp | hyq)
    · have hfun : f (2 / 3) = f 0 := by
        calc f (2 / 3) = y := rfl
          _ = p := hyp
          _ = f 0 := hzero.symm
      have : (2 / 3 : ℝ) = 0 := hinj hyI hzeroI hfun
      norm_num at this
    · have hyq' : y = q := by simpa using hyq
      have hfun : f (2 / 3) = f 1 := by
        calc f (2 / 3) = y := rfl
          _ = q := hyq'
          _ = f 1 := hone.symm
      have : (2 / 3 : ℝ) = 1 := hinj hyI honeI hfun
      norm_num at this
  refine ⟨x, ⟨hxA, hxEnds⟩, y, ⟨hyA, hyEnds⟩, ?_⟩
  intro hxy
  have : (1 / 3 : ℝ) = 2 / 3 := hinj hxI hyI hxy
  norm_num at this
public noncomputable def openTargetEdgePieces
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    List (Set Plane) := by
  classical
  letI : P.str.skel.Finite :=
    ⟨P.str.finite_vertexSet, P.str.finite_edgeSet⟩
  exact (P.str.skel.edgeFinset.filter fun e => e ∉ E(P.str.outerGraph)).toList.map
    fun e => edgeArc P.tgt.drawing e \ modelCurve
@[simp] theorem mem_openTargetEdgePieces
    {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}
    {A : Set Plane} :
    A ∈ openTargetEdgePieces P ↔
      ∃ e ∈ E(P.str.skel), e ∉ E(P.str.outerGraph) ∧
        A = edgeArc P.tgt.drawing e \ modelCurve := by
  letI : P.str.skel.Finite :=
    ⟨P.str.finite_vertexSet, P.str.finite_edgeSet⟩
  simp only [openTargetEdgePieces, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Graph.mem_edgeFinset]
  constructor
  · rintro ⟨e, ⟨he, hnot⟩, hEq⟩
    exact ⟨e, he, hnot, hEq.symm⟩
  · rintro ⟨e, he, hnot, hEq⟩
    exact ⟨e, ⟨he, hnot⟩, hEq.symm⟩
public noncomputable def finiteOpenTargetCover
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    FiniteOpenTargetCover P where
  pieces := openTargetEdgePieces P
  covers := by
    intro z hz
    have edge_mem_open : ∀ {e : γ}, e ∈ E(P.str.skel) →
        e ∉ E(P.str.outerGraph) → z ∈ edgeArc P.tgt.drawing e →
        ∃ A ∈ openTargetEdgePieces P, z ∈ A := by
      intro e he hnot hze
      refine ⟨edgeArc P.tgt.drawing e \ modelCurve,
        mem_openTargetEdgePieces.2 ⟨e, he, hnot, rfl⟩, hze, hz.2⟩
    rcases hz.1 with hzV | hzE
    · rw [P.tgt.vertexSet_graph] at hzV
      obtain ⟨v, hv, rfl⟩ := hzV
      have hvNotOuter : v ∉ V(P.str.outerGraph) := by
        intro hvOuter
        have hmem : P.tgt.pos v ∈ P.tgt.outerSet := Or.inl (by
          rw [Graph.vertexSet_map]
          exact ⟨v, hvOuter, rfl⟩)
        rw [P.tgt_isWeaklyAdmissible.outerSet_eq] at hmem
        exact hz.2 hmem
      obtain ⟨w, hw, hwv, -⟩ :=
        P.tgt_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne
          (P.tgt.pos v) (P.tgt.pos v)
      have hvReal : P.tgt.pos v ∈ V(P.tgt.graph) := by
        rw [P.tgt.vertexSet_graph]
        exact ⟨v, hv, rfl⟩
      obtain ⟨D, hD⟩ :=
        (P.tgt_isWeaklyAdmissible.isTwoConnected.connected.reaches hvReal hw).exists_isPath
      obtain ⟨e, -, hinc⟩ := hD.isWalk.exists_inc_source
        (hD.ne_nil (Ne.symm hwv))
      change (P.str.skel.map P.tgt.pos).Inc e (P.tgt.pos v) at hinc
      rw [Graph.map_inc] at hinc
      obtain ⟨a, hinca, hva⟩ := hinc
      have hav : v = a := P.tgt.injOn_pos hv hinca.vertex_mem hva
      have hincv : P.str.skel.Inc e v := by rwa [hav]
      obtain ⟨b, hab⟩ := hincv
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        have hlinkOuter := isLink_of_le_of_mem_edgeSet P.str.outerGraph_le heOuter hab
        exact hvNotOuter hlinkOuter.left_mem
      apply edge_mem_open hab.edge_mem heNotOuter
      have hArc := P.tgt.isDrawing.edge_isArcBetween (hab.map P.tgt.pos)
      exact hArc.left_mem
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
      have heS : e ∈ E(P.str.skel) := by rwa [P.tgt.edgeSet_graph] at he
      have heNotOuter : e ∉ E(P.str.outerGraph) := by
        intro heOuter
        have hmem : z ∈ P.tgt.outerSet := Or.inr (Set.mem_iUnion₂_of_mem (by
          rw [Graph.edgeSet_map]
          exact heOuter) hze)
        rw [P.tgt_isWeaklyAdmissible.outerSet_eq] at hmem
        exact hz.2 hmem
      exact edge_mem_open heS heNotOuter hze
  subset_open := by
    intro A hA
    obtain ⟨e, he, ⟨-, rfl⟩⟩ := mem_openTargetEdgePieces.1 hA
    exact Set.sdiff_subset_sdiff_left (Graph.edgeArc_subset_pointSet (by
      rwa [P.tgt.edgeSet_graph]))
  preconnected := by
    intro A hA
    obtain ⟨e, he, ⟨heNotOuter, rfl⟩⟩ := mem_openTargetEdgePieces.1 hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hArc := P.tgt.isDrawing.edge_isArcBetween (hab.map P.tgt.pos)
    have hcell : P.tgt.cell e =
        edgeArc P.tgt.drawing e \ {P.tgt.pos a, P.tgt.pos b} := P.tgt.cell_edge hab
    apply hArc.isPreconnected_diff.subset_closure
    · intro x hx
      have hxCell : x ∈ P.tgt.cell e := by
        rw [hcell]
        exact hx
      exact ⟨hx.1, (P.tgt_isWeaklyAdmissible.cell_subset he heNotOuter hxCell).2⟩
    · rw [Schoenflies.IsArcBetween.closure_diff_eq hArc]
      exact Set.sdiff_subset
  nontrivial := by
    intro A hA
    obtain ⟨e, he, ⟨heNotOuter, rfl⟩⟩ := mem_openTargetEdgePieces.1 hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hArc := P.tgt.isDrawing.edge_isArcBetween (hab.map P.tgt.pos)
    obtain ⟨x, hx, y, hy, hxy⟩ := IsArcBetween.exists_two_mem_diff hArc
    have hcell : P.tgt.cell e =
        edgeArc P.tgt.drawing e \ {P.tgt.pos a, P.tgt.pos b} := P.tgt.cell_edge hab
    have hsub : edgeArc P.tgt.drawing e \ {P.tgt.pos a, P.tgt.pos b} ⊆
        edgeArc P.tgt.drawing e \ modelCurve := by
      intro u hu
      have huCell : u ∈ P.tgt.cell e := by
        rw [hcell]
        exact hu
      exact ⟨hu.1, (P.tgt_isWeaklyAdmissible.cell_subset he heNotOuter huCell).2⟩
    exact ⟨x, hsub hx, y, hsub hy, hxy⟩
theorem exists_uniform_piece_width (pieces : List (Set Plane))
    (hnontrivial : ∀ A ∈ pieces, ∃ x ∈ A, ∃ y ∈ A, x ≠ y) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ A ∈ pieces, ∃ x ∈ A, ∃ y ∈ A, delta < dist x y := by
  induction pieces with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons A pieces ih =>
      have htail : ∀ B ∈ pieces, ∃ x ∈ B, ∃ y ∈ B, x ≠ y :=
        fun B hB => hnontrivial B (List.mem_cons_of_mem A hB)
      obtain ⟨delta, hdelta, hwide⟩ := ih htail
      obtain ⟨x, hx, y, hy, hxy⟩ := hnontrivial A (List.mem_cons_self ..)
      let epsilon := min (delta / 2) (dist x y / 2)
      have hdist : 0 < dist x y := dist_pos.2 hxy
      have hepsilon : 0 < epsilon := by
        dsimp only [epsilon]
        positivity
      refine ⟨epsilon, hepsilon, ?_⟩
      intro B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · refine ⟨x, hx, y, hy, ?_⟩
        dsimp only [epsilon]
        linarith [min_le_right (delta / 2) (dist x y / 2)]
      · obtain ⟨u, hu, v, hv, huv⟩ := hwide B hB
        refine ⟨u, hu, v, hv, ?_⟩
        dsimp only [epsilon]
        linarith [min_le_left (delta / 2) (dist x y / 2)]
theorem FiniteOpenTargetCover.exists_locallyWiderThan
    (C : FiniteOpenTargetCover P) :
    ∃ delta : ℝ, 0 < delta ∧ OpenTargetLocallyWiderThan P delta := by
  obtain ⟨delta, hdelta, hwide⟩ :=
    exists_uniform_piece_width C.pieces C.nontrivial
  refine ⟨delta, hdelta, ?_⟩
  intro z hz
  obtain ⟨A, hA, hzA⟩ := C.covers z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := hwide A hA
  exact ⟨A, C.subset_open A hA, C.preconnected A hA, hzA, x, hx, y, hy, hxy⟩
theorem OpenTargetLocallyWiderThan.mono
    {delta epsilon : ℝ} (h : OpenTargetLocallyWiderThan P delta)
    (hle : epsilon ≤ delta) : OpenTargetLocallyWiderThan P epsilon := by
  intro z hz
  obtain ⟨A, hA, hconn, hzA, x, hx, y, hy, hxy⟩ := h z hz
  exact ⟨A, hA, hconn, hzA, x, hx, y, hy, lt_of_le_of_lt hle hxy⟩
theorem exists_fine_openTarget_scale
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧ OpenTargetLocallyWiderThan P delta := by
  obtain ⟨delta, hdelta, hwide⟩ :=
    (finiteOpenTargetCover P).exists_locallyWiderThan
  let epsilon := min delta 1
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  exact ⟨epsilon, hepsilon, lt_of_le_of_lt (min_le_right delta 1) (by norm_num),
    hwide.mono (min_le_left delta 1)⟩
theorem exists_fine_openTarget_scale_lt
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧ delta < bound ∧
      OpenTargetLocallyWiderThan P delta := by
  obtain ⟨delta, hdelta, hwide⟩ :=
    (finiteOpenTargetCover P).exists_locallyWiderThan
  let epsilon := min delta (min 1 (bound / 2))
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  refine ⟨epsilon, hepsilon,
    lt_of_le_of_lt (min_le_of_right_le (min_le_left 1 (bound / 2))) (by norm_num),
    ?_, hwide.mono (min_le_left delta (min 1 (bound / 2)))⟩
  have hle : epsilon ≤ bound / 2 :=
    (min_le_right delta (min 1 (bound / 2))).trans (min_le_right 1 (bound / 2))
  linarith
theorem mesh_hits_openTarget_of_locallyWider
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    {fresh : List Plane}
    {delta : ℝ} (hdelta : 0 < delta) (hdense : FreshDense fresh delta)
    (hwide : OpenTargetLocallyWiderThan P delta) (anchors : List Plane) :
    ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty := by
  intro z hz
  obtain ⟨A, hA, hAconn, hzA, x, hxA, y, hyA, hxy⟩ := hwide z hz
  refine ⟨A, hA, hAconn, hzA, ?_⟩
  have hmeet :
      (A ∩ Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hempty
    have hdisj : ∀ u ∈ A, u ∉ cover (meshSegments (meshCount delta) fresh) := by
      intro u huA huMesh
      apply hempty u
      refine ⟨huA, ?_⟩
      rwa [squareMesh_pointSet]
    have hzOpen := hA hzA
    have hzlt : Plane.supNorm z < 1 := by
      refine lt_of_le_of_ne
        (mem_closedSquare_zero_one.1
          (P.tgt_isWeaklyAdmissible.skeletonSet_subset hzOpen.1)) ?_
      exact hzOpen.2
    obtain ⟨-, hdist⟩ := radial_diam_bound (two_le_meshCount delta)
      (meshCount_spec hdelta).le hdense hAconn hdisj hzA hzlt
    have hNpos : (0 : ℝ) < meshCount delta := by
      exact_mod_cast Nat.zero_lt_of_lt (two_le_meshCount delta)
    have hthin : Real.sqrt 2 / (meshCount delta : ℝ) < delta / 2 := by
      rw [div_lt_div_iff₀ hNpos two_pos]
      linarith [meshCount_spec hdelta]
    have := hdist x hxA y hyA
    linarith
  obtain ⟨u, huA, huMesh⟩ := hmeet
  exact ⟨u, huA, huMesh, (hA huA).2⟩
theorem meshOverlay_isConnected_diff_of_hits (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {z₀ : Plane} (hz₀ : z₀ ∈ fresh) (delta : ℝ) (anchors : List Plane)
    (hhit : ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty) :
    IsConnected
      (Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing \ modelCurve) := by
  let M := Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \ modelCurve
  have hM : IsConnected M := squareMesh_isConnected_diff hfresh delta anchors hz₀
  obtain ⟨r₀, hr₀⟩ := hM.nonempty
  have hunion : IsConnected ((P.tgt.skeletonSet \ modelCurve) ∪ M) := by
    refine ⟨⟨r₀, Or.inr hr₀⟩, isPreconnected_of_forall r₀ ?_⟩
    intro z hz
    rcases hz with hzOld | hzMesh
    · obtain ⟨A, hA, hAconn, hzA, w, hwA, hwM⟩ := hhit z hzOld
      refine ⟨A ∪ M, Set.union_subset (hA.trans subset_union_left) subset_union_right,
        Or.inr hr₀, Or.inl hzA, ?_⟩
      exact hAconn.union' ⟨w, hwA, hwM⟩ hM.isPreconnected
    · exact ⟨M, subset_union_right, hr₀, hzMesh, hM.isPreconnected⟩
  rw [Q.meshOverlay_pointSet]
  have heq :
      (P.tgt.skeletonSet ∪
          Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing) \ modelCurve =
        (P.tgt.skeletonSet \ modelCurve) ∪ M := by
    ext x
    constructor
    · rintro ⟨hxOld | hxMesh, hxOuter⟩
      · exact Or.inl ⟨hxOld, hxOuter⟩
      · exact Or.inr ⟨hxMesh, hxOuter⟩
    · rintro (⟨hxOld, hxOuter⟩ | ⟨hxMesh, hxOuter⟩)
      · exact ⟨Or.inl hxOld, hxOuter⟩
      · exact ⟨Or.inr hxMesh, hxOuter⟩
  rw [heq]
  exact hunion
theorem isSourceExtension_relabelledMeshOverlay
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (htwo : (Q.meshOverlay delta fresh anchors).IsTwoConnected)
    (hconnected : IsConnected
      (Graph.pointSet (Q.meshOverlay delta fresh anchors) segmentDrawing \ modelCurve)) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) where
  finite := Graph.Finite.relabelEdges hname
  isDrawing := (Q.meshOverlay_isDrawing hfresh delta anchors).relabelEdges hname
  isTwoConnected := htwo.relabelEdges hname
  vertexSet_subset := by
    rw [Graph.vertexSet_relabelEdges]
    exact Q.targetVertices_subset_meshOverlay hfresh delta anchors
  skeletonSet_subset := by
    rw [Graph.pointSet_relabelEdges hname]
    exact Q.targetSkeleton_subset_meshOverlay delta fresh anchors
  edge_subset := by
    intro e he d hd hmeet
    obtain ⟨R, hR, rfl⟩ := hd
    rw [Graph.edgeArc_relabelDrawing hname hR,
      Graph.vertexSet_relabelEdges] at hmeet
    rw [Graph.edgeArc_relabelDrawing hname hR]
    exact Q.meshOverlay_edge_subset hfresh delta anchors he hR hmeet
  pointSet_subset := by
    rw [Graph.pointSet_relabelEdges hname]
    exact Q.meshOverlay_pointSet_subset hfresh delta anchors
  edge_dichotomy := by
    intro d hd
    obtain ⟨R, hR, rfl⟩ := hd
    rw [Graph.edgeArc_relabelDrawing hname hR,
      Graph.vertexSet_relabelEdges]
    exact Q.meshOverlay_edge_dichotomy hfresh delta anchors hR
  isConnected := by
    rw [Graph.pointSet_relabelEdges hname]
    exact hconnected
theorem isSourceExtension_relabelledMeshOverlay_of_hits
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {z₀ : Plane} (hz₀ : z₀ ∈ fresh)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (htwo : (Q.meshOverlay delta fresh anchors).IsTwoConnected)
    (hhit : ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) :=
  Q.isSourceExtension_relabelledMeshOverlay hfresh delta anchors name hname htwo
    (Q.meshOverlay_isConnected_diff_of_hits hfresh hz₀ delta anchors hhit)
theorem isSourceExtension_relabelledMeshOverlay_of_dense_hits
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdense : FreshDense fresh delta) (hdelta : delta < 4)
    (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (hhit : ∀ z ∈ P.tgt.skeletonSet \ modelCurve,
      ∃ A : Set Plane, A ⊆ P.tgt.skeletonSet \ modelCurve ∧
        IsPreconnected A ∧ z ∈ A ∧
          (A ∩ (Graph.pointSet (squareMesh delta fresh anchors) segmentDrawing \
            modelCurve)).Nonempty) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) := by
  obtain ⟨z, hz, -, -, -⟩ := exists_two_distinct_fresh_of_freshDense hdense hdelta
  exact Q.isSourceExtension_relabelledMeshOverlay_of_hits hfresh hz delta anchors name hname
    (Q.meshOverlay_isTwoConnected hfresh hdense hdelta anchors) hhit
theorem isSourceExtension_relabelledMeshOverlay_of_locallyWider
    (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    {delta : ℝ} (hdelta : 0 < delta) (hdense : FreshDense fresh delta)
    (hdelta4 : delta < 4) (hwide : OpenTargetLocallyWiderThan P delta)
    (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) :
    IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) :=
  Q.isSourceExtension_relabelledMeshOverlay_of_dense_hits hfresh hdense hdelta4 anchors
    name hname (mesh_hits_openTarget_of_locallyWider P hdelta hdense hwide anchors)
theorem exists_scale_isSourceExtension_relabelledMeshOverlay
    (Q : TargetSegmentCover P) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧
      ∀ (fresh anchors : List Plane) (name : Piece → γ),
        (∀ z ∈ fresh, z ∈ modelCurve) → FreshDense fresh delta →
        (hname : InjOn name E(Q.meshOverlay delta fresh anchors)) →
        IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
          ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
          ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) := by
  obtain ⟨delta, hdelta, hdelta4, hwide⟩ := exists_fine_openTarget_scale P
  refine ⟨delta, hdelta, hdelta4, ?_⟩
  intro fresh anchors name hfresh hdense hname
  exact Q.isSourceExtension_relabelledMeshOverlay_of_locallyWider
    hfresh hdelta hdense hdelta4 hwide anchors name hname
theorem exists_meshOverlay_edgeRelabeling
    [Infinite γ] (Q : TargetSegmentCover P) (delta : ℝ)
    (fresh anchors : List Plane) :
    ∃ name : Piece → γ, InjOn name E(Q.meshOverlay delta fresh anchors) ∧
      ∀ e ∈ E(Q.meshOverlay delta fresh anchors), name e ∉ P.str.cells :=
  exists_finiteGraph_edgeRelabeling_avoiding γ (Q.meshOverlay delta fresh anchors)
    P.str.cells P.str.finite_cells
theorem finite_transfer_toward_source_relabelledMeshOverlay_of_outerCycle
    [Infinite γ] (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    (delta : ℝ) (anchors : List Plane) (name : Piece → γ)
    (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
    (hH : IsSourceExtension P.tgt modelCurve (Plane.closedSquare 0 1)
      ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
      ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing))
    (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
        (par : γ → γ),
      IsTargetTransferOf T P
        ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
        ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par :=
  finite_transfer_toward_source_of_relativeBoundaryGeometry hH
    (Q.newTargetBoundaryAnchored_relabelledMeshOverlay
      hfresh hstrong delta anchors name hname)
    (Q.noNewNonouterIncidenceAtBoundary_relabelledMeshOverlay
      hfresh havoid delta anchors name hname)
    hcycle
theorem exists_finite_transfer_toward_source_meshOverlay_of_locallyWider
    [Infinite γ] (Q : TargetSegmentCover P)
    {fresh : List Plane} (hfresh : ∀ z ∈ fresh, z ∈ modelCurve)
    (hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z))
    (havoid : FreshAvoidsTargetNonouterEdges P fresh)
    {delta : ℝ} (hdelta : 0 < delta) (hdense : FreshDense fresh delta)
    (hdelta4 : delta < 4) (hwide : OpenTargetLocallyWiderThan P delta)
    (anchors : List Plane) (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ (name : Piece → γ) (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
        (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
        (par : γ → γ),
      IsTargetTransferOf T P
        ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
        ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨name, hname, -⟩ := Q.exists_meshOverlay_edgeRelabeling delta fresh anchors
  have hH := Q.isSourceExtension_relabelledMeshOverlay_of_locallyWider
    hfresh hdelta hdense hdelta4 hwide anchors name hname
  obtain ⟨T, par, hT⟩ :=
    Q.finite_transfer_toward_source_relabelledMeshOverlay_of_outerCycle
      hfresh hstrong havoid delta anchors name hname hH hcycle
  exact ⟨name, hname, T, par, hT⟩
theorem exists_scale_finite_transfer_toward_source_meshOverlay
    [Infinite γ] (Q : TargetSegmentCover P) (hcycle : S₀.OuterEdgesFormCycle) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧
      ∀ (fresh anchors : List Plane),
        (∀ z ∈ fresh, z ∈ modelCurve) →
        (∀ z ∈ fresh,
          StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) →
        FreshAvoidsTargetNonouterEdges P fresh → FreshDense fresh delta →
        ∃ (name : Piece → γ)
            (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
            (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
            (par : γ → γ),
          IsTargetTransferOf T P
            ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
            ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, hwide⟩ := exists_fine_openTarget_scale P
  refine ⟨delta, hdelta, hdelta4, ?_⟩
  intro fresh anchors hfresh hstrong havoid hdense
  exact Q.exists_finite_transfer_toward_source_meshOverlay_of_locallyWider
    hfresh hstrong havoid hdelta hdense hdelta4 hwide anchors hcycle
theorem exists_scale_finite_transfer_toward_source_meshOverlay_lt
    [Infinite γ] (Q : TargetSegmentCover P) (hcycle : S₀.OuterEdgesFormCycle)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 4 ∧ delta < bound ∧
      ∀ (fresh anchors : List Plane),
        (∀ z ∈ fresh, z ∈ modelCurve) →
        (∀ z ∈ fresh,
          StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) →
        FreshAvoidsTargetNonouterEdges P fresh → FreshDense fresh delta →
        ∃ (name : Piece → γ)
            (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
            (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
            (par : γ → γ),
          IsTargetTransferOf T P
            ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
            ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, hdeltabound, hwide⟩ :=
    exists_fine_openTarget_scale_lt P hbound
  refine ⟨delta, hdelta, hdelta4, hdeltabound, ?_⟩
  intro fresh anchors hfresh hstrong havoid hdense
  exact Q.exists_finite_transfer_toward_source_meshOverlay_of_locallyWider
    hfresh hstrong havoid hdelta hdense hdelta4 hwide anchors hcycle
end TargetSegmentCover
end Schoenflies
end


-- === MOD: Schoenflies.FreshDenseSelection ===
section
open Metric Set Topology
open scoped Graph
namespace Schoenflies
theorem IsJordanCurve.subset_closure_sdiff_finite
    {C eligible forbidden : Set Plane} (hC : IsJordanCurve C)
    (heligible : eligible ⊆ C) (hdense : C ⊆ closure eligible)
    (hforbidden : forbidden.Finite) : C ⊆ closure (eligible \ forbidden) := by
  let eligible' : Set C := {x | x.1 ∈ eligible}
  let forbidden' : Set C := {x | x.1 ∈ forbidden}
  have heligibleImage : ((↑) : C → Plane) '' eligible' = eligible := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, heligible hx⟩, hx, rfl⟩
  have heligibleDense : Dense eligible' := by
    rw [Subtype.dense_iff, heligibleImage]
    exact hdense
  have hforbiddenFinite : forbidden'.Finite := by
    apply hforbidden.preimage
    exact Set.injOn_of_injective Subtype.val_injective
  letI : ConnectedSpace C := Subtype.connectedSpace hC.isConnected
  letI : Nontrivial C := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC.exists_ne
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  have hcleanDense : Dense (eligible' \ forbidden') :=
    heligibleDense.sdiff_finite hforbiddenFinite
  rw [Subtype.dense_iff] at hcleanDense
  have hcleanImage : ((↑) : C → Plane) '' (eligible' \ forbidden') =
      eligible \ forbidden := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyEligible, hyForbidden⟩, rfl⟩
      exact ⟨hyEligible, hyForbidden⟩
    · rintro ⟨hxEligible, hxForbidden⟩
      exact ⟨⟨x, heligible hxEligible⟩, ⟨hxEligible, hxForbidden⟩, rfl⟩
  rwa [hcleanImage] at hcleanDense
theorem exists_finite_freshDense_of_dense {eligible : Set Plane}
    (heligible : eligible ⊆ modelCurve) (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧ FreshDense fresh delta := by
  classical
  let farPairs : Set (Plane × Plane) :=
    modelCurve ×ˢ modelCurve ∩
      {q | delta / 2 ≤ dist q.1 q.2}
  have hfarClosed : IsClosed {q : Plane × Plane | delta / 2 ≤ dist q.1 q.2} :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hfarCompact : IsCompact farPairs :=
    (isCompact_modelCurve.prod isCompact_modelCurve).inter_right hfarClosed
  have hseparate : ∀ q : farPairs,
      ∃ a ∈ eligible, ∃ b ∈ eligible, ∃ A₁ A₂ : Set Plane,
        a ≠ b ∧ IsCutPair modelCurve a b A₁ A₂ ∧
          q.1.1 ∈ A₁ ∧ q.1.1 ∉ A₂ ∧ q.1.2 ∈ A₂ ∧ q.1.2 ∉ A₁ := by
    intro q
    have hqCurve : q.1.1 ∈ modelCurve ∧ q.1.2 ∈ modelCurve := q.2.1
    have hqne : q.1.1 ≠ q.1.2 := by
      intro h
      have hle := q.2.2
      change delta / 2 ≤ dist q.1.1 q.1.2 at hle
      rw [h, dist_self] at hle
      linarith
    exact exists_separating_anchors isJordanCurve_modelCurve heligible hdense
      hqCurve.1 hqCurve.2 hqne
  choose a haEligible b hbEligible A₁ A₂ hab hcut hxA₁ hxA₂ hyA₂ hyA₁ using hseparate
  let U : farPairs → Set (Plane × Plane) := fun q => (A₂ q)ᶜ ×ˢ (A₁ q)ᶜ
  have hUopen : ∀ q, IsOpen (U q) := by
    intro q
    exact hcut q |>.snd.isArc.isClosed.isOpen_compl.prod
      (hcut q |>.fst.isArc.isClosed.isOpen_compl)
  have hfarCover : farPairs ⊆ ⋃ q, U q := by
    intro q hq
    exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, hxA₂ ⟨q, hq⟩, hyA₁ ⟨q, hq⟩⟩
  obtain ⟨indices, hindices⟩ :=
    hfarCompact.elim_finite_subcover U hUopen hfarCover
  let fresh : List Plane := indices.toList.flatMap fun q => [a q, b q]
  refine ⟨fresh, ?_, ?_⟩
  · intro z hz
    obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with rfl | rfl
    · exact haEligible q
    · exact hbEligible q
  · intro S hS hSconn x hx y hy
    by_contra hxy
    have hxyFar : delta / 2 ≤ dist x y := le_of_not_ge hxy
    have hpair : (x, y) ∈ farPairs := by
      exact ⟨⟨(hS hx).1, (hS hy).1⟩, hxyFar⟩
    obtain ⟨q, hqIndices, hqU⟩ := Set.mem_iUnion₂.1 (hindices hpair)
    have hqList : q ∈ indices.toList := by simpa using hqIndices
    have haFresh : a q ∈ fresh := by
      apply List.mem_flatMap.2
      exact ⟨q, hqList, by simp⟩
    have hbFresh : b q ∈ fresh := by
      apply List.mem_flatMap.2
      exact ⟨q, hqList, by simp⟩
    have haNotS : a q ∉ S := by
      intro haS
      exact (hS haS).2 haFresh
    have hbNotS : b q ∉ S := by
      intro hbS
      exact (hS hbS).2 hbFresh
    have hScover : S ⊆ (A₂ q)ᶜ ∪ (A₁ q)ᶜ := by
      intro z hzS
      have hzCurve : z ∈ modelCurve := (hS hzS).1
      have hzUnion : z ∈ A₁ q ∪ A₂ q := by
        rw [hcut q |>.union_eq]
        exact hzCurve
      rcases hzUnion with hzA₁ | hzA₂
      · by_cases hzA₂ : z ∈ A₂ q
        · have hzEnds : z ∈ ({a q, b q} : Set Plane) := by
            rw [← hcut q |>.inter_eq]
            exact ⟨hzA₁, hzA₂⟩
          rcases hzEnds with rfl | rfl
          · exact (haNotS hzS).elim
          · exact (hbNotS hzS).elim
        · exact Or.inl hzA₂
      · by_cases hzA₁ : z ∈ A₁ q
        · have hzEnds : z ∈ ({a q, b q} : Set Plane) := by
            rw [← hcut q |>.inter_eq]
            exact ⟨hzA₁, hzA₂⟩
          rcases hzEnds with rfl | rfl
          · exact (haNotS hzS).elim
          · exact (hbNotS hzS).elim
        · exact Or.inr hzA₁
    have hxOpen : x ∈ (A₂ q)ᶜ := hqU.1
    have hyOpen : y ∈ (A₁ q)ᶜ := hqU.2
    obtain ⟨z, hzS, hzA₂, hzA₁⟩ := hSconn
      (A₂ q)ᶜ (A₁ q)ᶜ
      (hcut q |>.snd.isArc.isClosed.isOpen_compl)
      (hcut q |>.fst.isArc.isClosed.isOpen_compl) hScover
      ⟨x, hx, hxOpen⟩ ⟨y, hy, hyOpen⟩
    have hzUnion : z ∈ A₁ q ∪ A₂ q := by
      rw [hcut q |>.union_eq]
      exact (hS hzS).1
    exact hzUnion.elim hzA₁ hzA₂
public def FreshNet (fresh : List Plane) (delta : ℝ) : Prop :=
  ∀ x ∈ modelCurve, ∃ z ∈ fresh, dist x z < delta
theorem FreshDense.mono {fresh fresh' : List Plane} {delta : ℝ}
    (h : FreshDense fresh delta) (hsub : ∀ z ∈ fresh, z ∈ fresh') :
    FreshDense fresh' delta := by
  intro A hA hAconn x hx y hy
  apply h A _ hAconn x hx y hy
  intro z hz
  have hz' := hA hz
  exact ⟨hz'.1, fun hzf => hz'.2 (hsub z hzf)⟩
theorem FreshNet.mono {fresh fresh' : List Plane} {delta : ℝ}
    (h : FreshNet fresh delta) (hsub : ∀ z ∈ fresh, z ∈ fresh') :
    FreshNet fresh' delta := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := h x hx
  exact ⟨z, hsub z hz, hzx⟩
theorem exists_finite_freshNet_of_dense {eligible : Set Plane}
    (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧ FreshNet fresh delta := by
  let U : eligible → Set Plane := fun z => ball (z : Plane) delta
  have hcover : modelCurve ⊆ ⋃ z, U z := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 (hdense hx) delta hdelta
    apply Set.mem_iUnion.2
    refine ⟨⟨z, hz⟩, ?_⟩
    exact mem_ball.2 hzx
  obtain ⟨indices, hindices⟩ :=
    isCompact_modelCurve.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let fresh : List Plane := indices.toList.map Subtype.val
  refine ⟨fresh, ?_, ?_⟩
  · intro z hz
    change z ∈ indices.toList.map Subtype.val at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact w.property
  · intro x hx
    obtain ⟨z, hzi, hz⟩ := Set.mem_iUnion₂.1 (hindices hx)
    refine ⟨z, ?_, ?_⟩
    · apply List.mem_map.2
      exact ⟨z, by simpa using hzi, rfl⟩
    · exact mem_ball.1 hz
theorem exists_finite_freshDenseNet_of_dense {eligible : Set Plane}
    (heligible : eligible ⊆ modelCurve) (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧
      FreshDense fresh delta ∧ FreshNet fresh delta := by
  obtain ⟨dense, hdenseMem, hdenseProp⟩ :=
    exists_finite_freshDense_of_dense heligible hdense hdelta
  obtain ⟨net, hnetMem, hnetProp⟩ :=
    exists_finite_freshNet_of_dense hdense hdelta
  refine ⟨dense ++ net, ?_, hdenseProp.mono ?_, hnetProp.mono ?_⟩
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hdenseMem z hz
    · exact hnetMem z hz
  · exact fun z hz => List.mem_append_left _ hz
  · exact fun z hz => List.mem_append_right _ hz
namespace TargetSegmentCover
variable {γ : Type*} {S₀ : CellStructure γ} {srcOuter srcDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}
public def accessibleSourceBoundary
    (_P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    Set Plane :=
  {x | x ∈ srcOuter ∧ StronglyAccessible (srcDom \ srcOuter) x}
public def accessibleTargetBoundary
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    Set Plane :=
  {z | z ∈ modelCurve ∧
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)}
theorem accessibleTargetBoundary_dense_of_source
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (hsource : srcOuter ⊆ closure (accessibleSourceBoundary P)) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) := by
  intro z hzCurve
  rw [Metric.mem_closure_iff]
  intro epsilon hepsilon
  have hzTgtOuter : z ∈ P.tgt.outerSet := by
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hzCurve
  have hzTgtSkeleton : z ∈ P.tgt.skeletonSet :=
    P.tgt.outerSet_subset_skeletonSet hzTgtOuter
  have hxSrcOuterSet : P.homeo.invFun z ∈ P.src.outerSet := by
    rw [← P.homeo.symm.image_outerSet]
    exact ⟨z, hzTgtOuter, rfl⟩
  have hxSrcOuter : P.homeo.invFun z ∈ srcOuter := by
    exact (Set.ext_iff.mp P.src_isWeaklyAdmissible.outerSet_eq _).mp
      hxSrcOuterSet
  have hxSrcSkeleton : P.homeo.invFun z ∈ P.src.skeletonSet :=
    P.src.outerSet_subset_skeletonSet hxSrcOuterSet
  have hright : P.homeo.toFun (P.homeo.invFun z) = z :=
    P.homeo.rightInvOn hzTgtSkeleton
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousWithinAt_iff.1
    (P.homeo.continuousOn_toFun _ hxSrcSkeleton) epsilon hepsilon
  obtain ⟨x, hxAccessible, hxdist⟩ :=
    Metric.mem_closure_iff.1 (hsource hxSrcOuter) delta hdelta
  have hxSrcOuterSet' : x ∈ P.src.outerSet := by
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hxAccessible.1
  have hxSrcSkeleton' : x ∈ P.src.skeletonSet :=
    P.src.outerSet_subset_skeletonSet hxSrcOuterSet'
  have hxTgtOuter : P.homeo.toFun x ∈ P.tgt.outerSet := by
    rw [← P.homeo.image_outerSet]
    exact ⟨x, hxSrcOuterSet', rfl⟩
  have hxCurve : P.homeo.toFun x ∈ modelCurve := by
    exact (Set.ext_iff.mp P.tgt_isWeaklyAdmissible.outerSet_eq _).mp
      hxTgtOuter
  have hleft : P.homeo.invFun (P.homeo.toFun x) = x :=
    P.homeo.leftInvOn hxSrcSkeleton'
  refine ⟨P.homeo.toFun x, ⟨hxCurve, ?_⟩, ?_⟩
  · rw [hleft]
    exact hxAccessible.2
  · have := hclose hxSrcSkeleton' (by rwa [dist_comm])
    rwa [hright, dist_comm] at this
theorem accessibleTargetBoundary_dense_of_region
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating srcOuter)
    (hregion : IsRegionOf srcOuter (srcDom \ srcOuter)) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) :=
  accessibleTargetBoundary_dense_of_source P (tangent_dense hsep hregion)
theorem accessibleTargetBoundary_dense_inside
    {C : Set Plane}
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating C) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) := by
  apply accessibleTargetBoundary_dense_of_region P hsep
  rw [union_inside_sdiff]
  exact IsRegionOf.inside C
theorem exists_clean_freshDense_of_accessibleTargetBoundary_dense
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane,
      (∀ z ∈ fresh, z ∈ modelCurve) ∧
      (∀ z ∈ fresh,
        StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) ∧
      FreshAvoidsTargetNonouterEdges P fresh ∧ FreshDense fresh delta ∧
      FreshNet fresh delta := by
  letI : Graph.Finite P.tgt.graph :=
    CellStructure.Realization.finite_graph P.tgt
  have haccessibleSubset : accessibleTargetBoundary P ⊆ modelCurve :=
    fun _ hz => hz.1
  have hcleanDense : modelCurve ⊆
      closure (accessibleTargetBoundary P \ V(P.tgt.graph)) :=
    isJordanCurve_modelCurve.subset_closure_sdiff_finite
      haccessibleSubset haccessible (Graph.finite_vertexSet (G := P.tgt.graph))
  obtain ⟨fresh, hfreshClean, hdense, hnet⟩ := exists_finite_freshDenseNet_of_dense
    (Set.sdiff_subset.trans haccessibleSubset) hcleanDense hdelta
  have hfresh : ∀ z ∈ fresh, z ∈ modelCurve := by
    intro z hz
    exact (hfreshClean z hz).1.1
  have hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z) := by
    intro z hz
    exact (hfreshClean z hz).1.2
  have havoidVertices : ∀ z ∈ fresh, z ∉ V(P.tgt.graph) := by
    intro z hz
    exact (hfreshClean z hz).2
  exact ⟨fresh, hfresh, hstrong,
    freshAvoidsTargetNonouterEdges_of_avoids_targetVertices hfresh havoidVertices,
    hdense, hnet⟩
theorem exists_finite_transfer_toward_source_meshOverlay_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    ∃ (delta : ℝ) (fresh : List Plane),
      0 < delta ∧ delta < 4 ∧
      (∀ z ∈ fresh, z ∈ modelCurve) ∧
      (∀ z ∈ fresh,
        StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) ∧
      FreshAvoidsTargetNonouterEdges P fresh ∧ FreshDense fresh delta ∧
      FreshNet fresh delta ∧
      ∃ (name : Piece → γ) (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
          (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
          (par : γ → γ),
        IsTargetTransferOf T P
          ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
          ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, htransfer⟩ :=
    Q.exists_scale_finite_transfer_toward_source_meshOverlay hcycle
  obtain ⟨fresh, hfresh, hstrong, havoid, hdense, hnet⟩ :=
    exists_clean_freshDense_of_accessibleTargetBoundary_dense
      P haccessible hdelta
  obtain ⟨name, hname, T, par, hT⟩ :=
    htransfer fresh anchors hfresh hstrong havoid hdense
  exact ⟨delta, fresh, hdelta, hdelta4, hfresh, hstrong, havoid, hdense, hnet,
    name, hname, T, par, hT⟩
public structure MeshOverlayTransferData (Q : TargetSegmentCover P) (anchors : List Plane) where
  delta : ℝ
  fresh : List Plane
  delta_pos : 0 < delta
  delta_lt_four : delta < 4
  fresh_mem : ∀ z ∈ fresh, z ∈ modelCurve
  fresh_accessible : ∀ z ∈ fresh,
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)
  fresh_avoids : FreshAvoidsTargetNonouterEdges P fresh
  fresh_dense : FreshDense fresh delta
  fresh_net : FreshNet fresh delta
  name : Piece → γ
  name_inj : InjOn name E(Q.meshOverlay delta fresh anchors)
  pair : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)
  parent : γ → γ
  transfer : IsTargetTransferOf pair P
    ((Q.meshOverlay delta fresh anchors).relabelEdges name name_inj)
    ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) parent
theorem nonempty_meshOverlayTransferData_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    Nonempty (MeshOverlayTransferData Q anchors) := by
  obtain ⟨delta, fresh, hdelta, hdelta4, hfresh, hstrong, havoid, hdense, hnet,
      name, hname, T, par, hT⟩ :=
    Q.exists_finite_transfer_toward_source_meshOverlay_of_accessibleBoundary_dense
      haccessible hcycle anchors
  exact ⟨{
    delta := delta
    fresh := fresh
    delta_pos := hdelta
    delta_lt_four := hdelta4
    fresh_mem := hfresh
    fresh_accessible := hstrong
    fresh_avoids := havoid
    fresh_dense := hdense
    fresh_net := hnet
    name := name
    name_inj := hname
    pair := T
    parent := par
    transfer := hT }⟩
theorem nonempty_meshOverlayTransferData_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
    (Q : TargetSegmentCover P) (hsep : IsSeparating C)
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    Nonempty (MeshOverlayTransferData Q anchors) :=
  nonempty_meshOverlayTransferData_of_accessibleBoundary_dense Q
    (accessibleTargetBoundary_dense_inside P hsep) hcycle anchors
theorem exists_meshOverlayTransferData_lt_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ w : MeshOverlayTransferData Q anchors, w.delta < bound := by
  obtain ⟨delta, hdelta, hdelta4, hdeltabound, htransfer⟩ :=
    Q.exists_scale_finite_transfer_toward_source_meshOverlay_lt hcycle hbound
  obtain ⟨fresh, hfresh, hstrong, havoid, hdense, hnet⟩ :=
    exists_clean_freshDense_of_accessibleTargetBoundary_dense
      P haccessible hdelta
  obtain ⟨name, hname, T, par, hT⟩ :=
    htransfer fresh anchors hfresh hstrong havoid hdense
  exact ⟨{
    delta := delta
    fresh := fresh
    delta_pos := hdelta
    delta_lt_four := hdelta4
    fresh_mem := hfresh
    fresh_accessible := hstrong
    fresh_avoids := havoid
    fresh_dense := hdense
    fresh_net := hnet
    name := name
    name_inj := hname
    pair := T
    parent := par
    transfer := hT }, hdeltabound⟩
theorem exists_meshOverlayTransferData_lt_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
    (Q : TargetSegmentCover P) (hsep : IsSeparating C)
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ w : MeshOverlayTransferData Q anchors, w.delta < bound :=
  exists_meshOverlayTransferData_lt_of_accessibleBoundary_dense Q
    (accessibleTargetBoundary_dense_inside P hsep) hcycle anchors hbound
namespace MeshOverlayTransferData
variable {Q : TargetSegmentCover P} {anchors : List Plane}
theorem diam_closure_targetFace_lt (w : MeshOverlayTransferData Q anchors)
    {F : γ} (hF : F ∈ w.pair.str.faces) :
    Metric.diam (closure (w.pair.tgt.cell F)) < w.delta := by
  obtain ⟨z, hz⟩ := w.pair.tgt_isFaceJordan.nonempty hF
  have hzOpen : z ∈ Plane.openSquare 0 1 := by
    have hzInterior := w.pair.tgt_face_subset_interior hF hz
    rwa [closedSquare_sdiff_modelCurve] at hzInterior
  have hmeshSkel :
      Graph.pointSet (squareMesh w.delta w.fresh anchors) segmentDrawing ⊆
        w.pair.tgt.skeletonSet := by
    rw [w.transfer.skeletonSet_eq, Graph.pointSet_relabelEdges]
    exact Q.squareMesh_subset_meshOverlay w.delta w.fresh anchors
  have hcellExterior : w.pair.tgt.cell F ⊆
      Graph.exterior (squareMesh w.delta w.fresh anchors) segmentDrawing := by
    intro x hxCell hxMesh
    exact Set.disjoint_left.1
      (w.pair.tgt.disjoint_cell_skeletonSet w.pair.tgt_isCellDecomposition hF)
      hxCell (hmeshSkel hxMesh)
  have hzExterior :
      z ∈ Graph.exterior (squareMesh w.delta w.fresh anchors) segmentDrawing :=
    hcellExterior hz
  have hcellFace : w.pair.tgt.cell F ⊆
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z :=
    (w.pair.tgt_isFaceJordan.isConnected hF).isPreconnected.subset_connectedComponentIn
      hz hcellExterior
  have hfaceCurveCompl :
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z ⊆ modelCurveᶜ := by
    intro x hxFace hxCurve
    exact Graph.face_subset_exterior _ _ _ hxFace
      (modelCurve_subset_squareMesh_pointSet w.delta w.fresh anchors hxCurve)
  have hfaceOpen :
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z ⊆
        Plane.openSquare 0 1 := by
    have hcomp := (Graph.isConnected_face hzExterior).isPreconnected.subset_connectedComponentIn
      (Graph.mem_face hzExterior) hfaceCurveCompl
    rw [modelCurve_eq_frontier,
      connectedComponentIn_compl_frontier_closedSquare hzOpen] at hcomp
    exact hcomp
  have hfaceBounded : Bornology.IsBounded
      (Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z) :=
    (Plane.isBounded_closedSquare 0 1).subset
      (hfaceOpen.trans (Plane.openSquare_subset_closedSquare 0 1))
  have hsmall := squareMesh_face_small w.fresh_mem w.delta_pos w.fresh_dense
    hzExterior hfaceBounded
  calc
    Metric.diam (closure (w.pair.tgt.cell F)) =
        Metric.diam (w.pair.tgt.cell F) := Metric.diam_closure _
    _ ≤ Metric.diam
        (Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z) :=
      Metric.diam_mono hcellFace hfaceBounded
    _ < w.delta := hsmall.2
theorem diam_targetStar_lt (w : MeshOverlayTransferData Q anchors)
    {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    Metric.diam (w.pair.tgt.star σ) < 2 * w.delta :=
  w.pair.tgt_isCellDecomposition.diam_star_lt w.pair.str_combInvariants
    (Plane.isBounded_closedSquare 0 1) hσ
    (fun _ hF _ => w.diam_closure_targetFace_lt hF)
end MeshOverlayTransferData
end TargetSegmentCover
end Schoenflies
end


-- === MOD: Schoenflies.StageTransition ===
section
open Set
namespace Schoenflies
variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
public structure StageTransition
    (T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (par : γ → γ) : Prop where
  refines_src : T.src.Refines P.src par
  refines_tgt : T.tgt.Refines P.tgt par
  sourceSkeletonSet_subset : P.src.skeletonSet ⊆ T.src.skeletonSet
  homeo_eqOn : Set.EqOn T.homeo.toFun P.homeo.toFun P.src.skeletonSet
namespace StageTransition
variable {P Q T : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
  {par₁ par₂ : γ → γ}
theorem targetSkeletonSet_subset {par : γ → γ}
    (h : StageTransition T P par) : P.tgt.skeletonSet ⊆ T.tgt.skeletonSet := by
  rw [← P.homeo.image_skeletonSet, ← T.homeo.image_skeletonSet]
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h.sourceSkeletonSet_subset hx, h.homeo_eqOn hx⟩
theorem trans (h₂ : StageTransition T Q par₂) (h₁ : StageTransition Q P par₁) :
    StageTransition T P (par₁ ∘ par₂) where
  refines_src := h₂.refines_src.trans h₁.refines_src
  refines_tgt := h₂.refines_tgt.trans h₁.refines_tgt
  sourceSkeletonSet_subset :=
    h₁.sourceSkeletonSet_subset.trans h₂.sourceSkeletonSet_subset
  homeo_eqOn := by
    intro x hx
    calc
      T.homeo.toFun x = Q.homeo.toFun x :=
        h₂.homeo_eqOn (h₁.sourceSkeletonSet_subset hx)
      _ = P.homeo.toFun x := h₁.homeo_eqOn hx
end StageTransition
theorem IsPartialTransferOf.stageTransition
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (h : IsPartialTransferOf T P B Hdraw par) : StageTransition T P par where
  refines_src := h.refines_src
  refines_tgt := h.refines_tgt
  sourceSkeletonSet_subset := h.sourceSkeletonSet_subset
  homeo_eqOn := h.homeo_eqOn
theorem IsTargetPartialTransferOf.stageTransition
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {B : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (h : IsTargetPartialTransferOf T P B Hdraw par) : StageTransition T P par where
  refines_src := h.refines_src
  refines_tgt := h.refines_tgt
  sourceSkeletonSet_subset := h.sourceSkeletonSet_subset
  homeo_eqOn := h.homeo_eqOn
theorem IsTransferOf.stageTransition
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (h : IsTransferOf T P H Hdraw par) : StageTransition T P par :=
  h.toIsPartialTransferOf.stageTransition
theorem IsTargetTransferOf.stageTransition
    {T P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane} {par : γ → γ}
    (h : IsTargetTransferOf T P H Hdraw par) : StageTransition T P par :=
  h.toIsTargetPartialTransferOf.stageTransition
end Schoenflies
end


namespace OAI.CD_SM
open scoped Classical Topology
public def m5 : Prop := Schoenflies.ringSet 1 = Schoenflies.modelCurve
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m5
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 => h a0 a1 a2 a3 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1
end
