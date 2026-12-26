import OMAReductions.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from yizhizhangxiu/mo-510489 (d463e05d) & alonamaloh/schoenflies-lean (05a43d29); see mo-510489.R3. -/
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

-- === MOD: Mo510489.SchoenfliesBridge ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
private theorem isJordanCurve_of_sphereHomeomorph {C : Set Plane}
    (e : (sphere (0 : Plane) 1) ≃ₜ C) : Schoenflies.IsJordanCurve C := by
  obtain ⟨γ, hc, hl, hi, hC⟩ := exists_simpleLoop_of_sphereHomeomorph e
  exact ⟨γ, ⟨hc, hl, hi⟩, hC⟩
theorem polygonSphereExtension_of_schoenflies : PolygonSphereExtension := by
  intro C e
  have hS := isJordanCurve_of_sphereHomeomorph (Homeomorph.refl (sphere (0 : Plane) 1))
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph hS
    (isJordanCurve_of_sphereHomeomorph e) e
  refine ⟨F, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    have he : e x = ⟨y, hy⟩ := e.apply_symm_apply _
    exact ⟨x.val, x.property, (hF x).trans (congrArg Subtype.val he)⟩
theorem jordanEnclosure_of_schoenflies {U : Set Plane} (ho : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) : JordanEnclosure U :=
  jordanEnclosure_of_sphere_extension polygonSphereExtension_of_schoenflies ho hs
theorem JordanPolygon.exists_planeHomeomorph_image_ball {P : Set Plane} (hp : JordanPolygon P) :
    ∃ F : Plane ≃ₜ Plane, F '' ball (0 : Plane) 1 = P := by
  obtain ⟨ho, hb, hs, γ, _, _, _, _, _, _, hc, hi, he, hF, _⟩ := hp
  let e := simpleLoopHomeomorph hc hi he
  have hfront : (sphere (0 : Plane) 1) ≃ₜ frontier P :=
    (planeUnitSphereHomeomorph.trans (AddCircle.homeomorphCircle one_ne_zero).symm).trans
      (e.trans (Homeomorph.setCongr hF))
  obtain ⟨F, h⟩ := polygonSphereExtension_of_schoenflies hfront
  exact ⟨F, image_ball_of_sphere_extension ho hb.isCompact_closure hs.1 F h⟩
theorem exists_jordan_polygon_exhaustion {U : Set Plane} (ho : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) :
    ∃ P : ℕ → Set Plane, (∀ n, JordanPolygon (P n) ∧ IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U :=
  exists_nested_jordan_polygons_of_enclosure ho hs (jordanEnclosure_of_schoenflies ho hs)
theorem crosscutDecomposition_of_normalized_bishop (bishop : NormalizedBishopPolygonInput) :
    CrosscutDecomposition :=
  crosscutDecomposition_of_sphere_extension_and_bishop polygonSphereExtension_of_schoenflies bishop
end Mo510489
end

-- === MOD: Mo510489.BishopDiskModelReduction ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private theorem uniformPath_in_larger_domain {G W : Set Plane} (hsub : G ⊆ W)
    {A B : ℝ≥0} (hA : 0 < A) (hAB : A ≤ B) {x y : Plane} (h : UniformPath G A x y) :
    UniformPath W B x y := by
  obtain ⟨γ,⟨hc,hm,hx,hy⟩,hlip,hclear⟩ := h
  refine ⟨γ,⟨hc,hm.mono_right hsub,hx,hy⟩,hlip.weaken (by
    change (A:ℝ) * dist x y ≤ (B:ℝ) * dist x y
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAB) dist_nonneg),?_⟩
  intro t ht z hz
  apply le_trans _ (hclear t ht z (fun h => hz (hsub h)))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left dist_nonneg (by exact_mod_cast hA)
    (by exact_mod_cast hAB)) (le_min ht.1.le (sub_nonneg.mpr ht.2.le))
theorem separation_and_paths_of_disk_models {P : Set Plane} (hP : IsOpen P) {C : Set Curve}
    (hcross : ∀ γ ∈ C, IsCrosscut P γ)
    (hdis : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η))
    (hloc : LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val))
    {D : ℝ≥0} (hmodels : ∀ w ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0),
      0 < L ∧ 0 < J ∧ LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
      F '' ball 0 1 = connectedComponentIn (remainder P C) w) :
    CutSeparation P C (1 / (1 + D)) ∧
      ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) → UniformPath (remainder P C) (2*D) x y := by
  constructor
  · apply cutSeparation_of_boundedTurning_frontiers hP hcross hdis hloc D.coe_nonneg
    intro w hw F₀ a ha b hb
    obtain ⟨F,L,J,_,_,hL,hJ,hD,hF⟩ := hmodels w hw
    change a ∈ frontier (connectedComponentIn (remainder P C) w) at ha
    change b ∈ frontier (connectedComponentIn (remainder P C) w) at hb
    rw [← hF] at ha hb
    obtain ⟨S,hS,hconn,haS,hbS,hbound⟩ := boundedTurning_frontier_of_disk_model F hL hJ ha hb
    have hSF : S ⊆ F₀ := by
      change S ⊆ frontier (connectedComponentIn (remainder P C) w)
      rwa [← hF]
    refine ⟨S,hSF,hconn,haS,hbS,hbound.trans (closedBall_subset_closedBall ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) dist_nonneg
  · rintro x y ⟨γ,hc,hm,hx,hy⟩
    have h₀ : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
    have h₁ : (1:ℝ) ∈ interval := ⟨zero_le_one,le_rfl⟩
    have hxW : x ∈ remainder P C := hx ▸ hm h₀
    have hxI : x ∈ γ '' interval := ⟨0,h₀,hx⟩
    have hyI : y ∈ γ '' interval := ⟨1,h₁,hy⟩
    have hsubset := (isPreconnected_Icc.image γ hc).subset_connectedComponentIn hxI hm.image_subset
    obtain ⟨F,L,J,hLp,hJp,hL,hJ,hD,hF⟩ := hmodels x hxW
    have hp := uniformPath_bilipschitz_disk F hLp hJp hL hJ (hF.symm ▸ hsubset hxI) (hF.symm ▸ hsubset hyI)
    have hconst : 2 * L * J ≤ 2 * D := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    rw [hF] at hp
    exact uniformPath_in_larger_domain (connectedComponentIn_subset _ _) (by positivity) hconst hp
theorem crosscutDecomposition_of_polygon_disk_models {D : ℝ≥0} (hD : 1 ≤ D)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hpoly : ∀ P : Set Plane, JordanPolygon P → ∃ C : Set Curve,
      (∀ γ ∈ C, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ M κ)) ∧
      (∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η)) ∧
      LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
      ∀ w ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧
        LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
        F '' ball 0 1 = connectedComponentIn (remainder P C) w) : CrosscutDecomposition := by
  apply crosscutDecomposition_of_normalized_bishop
  refine ⟨2*D,1/(1+(D:ℝ)),M,κ,by linarith,by positivity,hM,hκ,fun P hp => ?_⟩
  obtain ⟨C,hcut,hdis,hloc,hmodels⟩ := hpoly P hp
  exact ⟨C,hcut,separation_and_paths_of_disk_models hp.1 (fun _ h => (hcut _ h).1) hdis hloc hmodels⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopMobius ===
section
namespace Mo510489
open Set Complex
open scoped ComplexConjugate
noncomputable section
public def bishopMobius (x q z : ℂ) : ℂ :=
  -Complex.I * (((z - x) + (q - x)) / (z - q))
theorem bishopMobius_im (x q z : ℂ) :
    (bishopMobius x q z).im = (‖q - x‖ ^ 2 - ‖z - x‖ ^ 2) / ‖z - q‖ ^ 2 := by
  rw [bishopMobius, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_zero, zero_mul, zero_add, neg_mul, one_mul, Complex.div_re,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring
theorem bishopMobius_im_pos_iff {x q z : ℂ} (hz : z ≠ q) :
    0 < (bishopMobius x q z).im ↔ ‖z - x‖ < ‖q - x‖ := by
  rw [bishopMobius_im, div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))),
    sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
theorem bishopMobius_im_eq_zero_iff {x q z : ℂ} (hz : z ≠ q) :
    (bishopMobius x q z).im = 0 ↔ ‖z - x‖ = ‖q - x‖ := by
  rw [bishopMobius_im, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))),
    sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm]
theorem bishopMobius_eq_inv {x q z : ℂ} (hz : z ≠ q) :
    bishopMobius x q z = -Complex.I - (2 * Complex.I * (q - x)) * (z - q)⁻¹ := by
  unfold bishopMobius
  field_simp [sub_ne_zero.mpr hz]
  ring
private theorem bishopMobius_add_I {x q z : ℂ} (hz : z ≠ q) :
    bishopMobius x q z + Complex.I = -(2 * Complex.I * (q - x)) / (z - q) := by
  rw [bishopMobius_eq_inv hz, div_eq_mul_inv]
  ring
public def bishopMobiusInverse (x q w : ℂ) : ℂ := q - (2 * Complex.I * (q - x)) / (w + Complex.I)
theorem bishopMobiusInverse_ne_pole {x q w : ℂ} (hq : q ≠ x) (hw : w ≠ -Complex.I) :
    bishopMobiusInverse x q w ≠ q := by
  have hW : w + Complex.I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  have hC : 2 * Complex.I * (q - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  intro h
  exact (div_ne_zero hC hW) (sub_eq_self.mp h)
theorem bishopMobiusInverse_bishopMobius {x q z : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    bishopMobiusInverse x q (bishopMobius x q z) = z := by
  have hC : 2 * Complex.I * (q - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  unfold bishopMobiusInverse
  rw [bishopMobius_add_I hz]
  field_simp [hC, sub_ne_zero.mpr hz]
  ring
theorem bishopMobius_bishopMobiusInverse {x q w : ℂ} (hq : q ≠ x) (hw : w ≠ -Complex.I) :
    bishopMobius x q (bishopMobiusInverse x q w) = w := by
  have hW : w + Complex.I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  have hC : 2 * Complex.I * (q - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  apply add_right_cancel (b := Complex.I)
  rw [bishopMobius_add_I (bishopMobiusInverse_ne_pole hq hw), bishopMobiusInverse]
  field_simp [hC, hW]
  ring
theorem bishopMobius_image_ball {x q : ℂ} (hq : q ≠ x) :
    bishopMobius x q '' Metric.ball x ‖q - x‖ = {w | 0 < w.im} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hp : z ≠ q := by
      intro he
      have h := Metric.mem_ball.mp hz
      rw [he, dist_eq_norm] at h
      exact (lt_irrefl _ h)
    exact (bishopMobius_im_pos_iff hp).mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  · intro hw
    have hne : w ≠ -Complex.I := by
      change 0 < w.im at hw
      rintro rfl
      norm_num at hw
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hne
    refine ⟨z, Metric.mem_ball.mpr ?_, he⟩
    rw [dist_eq_norm, ← bishopMobius_im_pos_iff (bishopMobiusInverse_ne_pole hq hne), he]
    exact hw
theorem bishopMobius_image_sphere_sdiff_pole {x q : ℂ} (hq : q ≠ x) :
    bishopMobius x q '' (Metric.sphere x ‖q - x‖ \ {q}) = {w | w.im = 0} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzne⟩, rfl⟩
    exact (bishopMobius_im_eq_zero_iff hzne).mpr (by simpa [Metric.mem_sphere, dist_eq_norm] using hz)
  · intro hw
    have hne : w ≠ -Complex.I := by
      change w.im = 0 at hw
      rintro rfl
      norm_num at hw
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hne
    have hz : z ≠ q := bishopMobiusInverse_ne_pole hq hne
    have hs : z ∈ Metric.sphere x ‖q - x‖ := by
      rw [Metric.mem_sphere, dist_eq_norm, ← bishopMobius_im_eq_zero_iff hz, he]
      exact hw
    exact ⟨z, ⟨hs, hz⟩, he⟩
theorem dist_bishopMobius {x q z w : ℂ} (hz : z ≠ q) (hw : w ≠ q) :
    dist (bishopMobius x q z) (bishopMobius x q w) =
      2 * ‖q - x‖ * dist z w / (dist z q * dist w q) := by
  have he : bishopMobius x q z - bishopMobius x q w =
      (2 * Complex.I * (q - x)) * (z - w) / ((z - q) * (w - q)) := by
    rw [bishopMobius_eq_inv hz, bishopMobius_eq_inv hw]
    field_simp [sub_ne_zero.mpr hz, sub_ne_zero.mpr hw]
    ring
  rw [dist_eq_norm, he, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_two, Complex.norm_I, mul_one]
  simp only [dist_eq_norm]
theorem dist_bishopMobius_le_of_awayFromPole {x q z w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ dist z q) (hw : δ ≤ dist w q) :
    dist (bishopMobius x q z) (bishopMobius x q w) ≤ (2 * ‖q - x‖ / δ ^ 2) * dist z w := by
  have hdz := hδ.trans_le hz
  have hdw := hδ.trans_le hw
  rw [dist_bishopMobius (dist_pos.mp hdz) (dist_pos.mp hdw), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ)
  simpa only [pow_two] using mul_le_mul hz hw hδ.le hdz.le
public def bishopMobiusDeriv (x q z : ℂ) : ℂ := (2 * Complex.I * (q - x)) / (z - q) ^ 2
theorem hasDerivAt_bishopMobius {x q z : ℂ} (hz : z ≠ q) :
    HasDerivAt (bishopMobius x q) (bishopMobiusDeriv x q z) z := by
  have hd : HasDerivAt (fun w : ℂ => w - q) 1 z := (hasDerivAt_id z).sub_const q
  have hi := hd.inv (sub_ne_zero.mpr hz)
  have hf := (hi.const_mul (2 * Complex.I * (q - x))).const_sub (-Complex.I)
  have hf' : HasDerivAt (fun w : ℂ => -Complex.I - (2 * Complex.I * (q - x)) * (w - q)⁻¹)
      (bishopMobiusDeriv x q z) z := by
    convert! hf using 1
    simp [bishopMobiusDeriv, div_eq_mul_inv]
  apply hf'.congr_of_eventuallyEq
  have hnb : ∀ᶠ w in nhds z, w ∈ ({q} : Set ℂ)ᶜ :=
    isClosed_singleton.isOpen_compl.mem_nhds hz
  exact hnb.mono fun _ hw => bishopMobius_eq_inv hw
theorem bishopMobiusDeriv_ne_zero {x q z : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    bishopMobiusDeriv x q z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq))
    (pow_ne_zero _ (sub_ne_zero.mpr hz))
theorem norm_bishopMobiusDeriv (x q z : ℂ) :
    ‖bishopMobiusDeriv x q z‖ = 2 * ‖q - x‖ / ‖z - q‖ ^ 2 := by
  simp [bishopMobiusDeriv, norm_pow]
theorem hasDerivAt_bishopMobius_curve {γ : ℝ → ℂ} {t : ℝ} {v x q : ℂ}
    (hγ : HasDerivAt γ v t) (ht : γ t ≠ q) :
    HasDerivAt (fun s => bishopMobius x q (γ s)) (bishopMobiusDeriv x q (γ t) * v) t := by
  have h := ((hasDerivAt_bishopMobius (x := x) ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  convert! h using 1
  rw [mul_comm]
  rfl
theorem hasDerivAt_bishopMobiusInverse_curve {γ : ℝ → ℂ} {t : ℝ} {v x q : ℂ}
    (hγ : HasDerivAt γ v t) (ht : γ t ≠ -Complex.I) :
    HasDerivAt (fun s => bishopMobiusInverse x q (γ s))
      (((2 * Complex.I * (q - x)) / (γ t + Complex.I) ^ 2) * v) t := by
  let C : ℂ := 2 * Complex.I * (q - x)
  have hW : γ t + Complex.I ≠ 0 := fun h => ht (eq_neg_of_add_eq_zero_left h)
  have hs : HasDerivAt (fun w : ℂ => w + Complex.I) 1 (γ t) := (hasDerivAt_id _).add_const _
  have hf : HasDerivAt (bishopMobiusInverse x q) (C / (γ t + Complex.I) ^ 2) (γ t) := by
    convert! ((hs.inv hW).const_mul C).const_sub q using 1
    simp [div_eq_mul_inv]
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  convert! h using 1
  rw [mul_comm]
  rfl
theorem bishopMobius_tangent_ratio {x q z v w : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    (bishopMobiusDeriv x q z * v) / (bishopMobiusDeriv x q z * w) = v / w := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [bishopMobiusDeriv_ne_zero hq hz, hw]
public def bishopTangentSine (x q z v : ℂ) : ℝ :=
  |(bishopMobiusDeriv x q z * v).im| / ‖bishopMobiusDeriv x q z * v‖
theorem bishopTangentSine_mem_Icc (x q z v : ℂ) : bishopTangentSine x q z v ∈ Icc 0 1 := by
  let w := bishopMobiusDeriv x q z * v
  change |w.im| / ‖w‖ ∈ Icc 0 1
  refine ⟨div_nonneg (abs_nonneg _) (norm_nonneg _), ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · exact (div_le_one (norm_pos_iff.mpr hw)).mpr (Complex.abs_im_le_norm w)
theorem bishopTangentSine_neg (x q z v : ℂ) :
    bishopTangentSine x q z (-v) = bishopTangentSine x q z v := by
  rw [bishopTangentSine, bishopTangentSine, mul_neg, Complex.neg_im, abs_neg, norm_neg]
private theorem bishopMobiusDeriv_radius_re_eq_zero {x q z : ℂ} (hz : z ≠ q)
    (hs : ‖z - x‖ = ‖q - x‖) : (bishopMobiusDeriv x q z * (z - x)).re = 0 := by
  let a := z - x
  let b := q - x
  let u := z - q
  have hu : u ≠ 0 := sub_ne_zero.mpr hz
  have hdiff : u = a - b := by dsimp [u, a, b]; ring
  have hab : a * conj a = b * conj b := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.sq_norm, ← Complex.sq_norm, hs]
  have hprod : a * b * (normSq u : ℂ) = -(normSq a : ℂ) * u ^ 2 := by
    calc
      _ = a * b * (u * conj u) := by rw [Complex.mul_conj]
      _ = u * (b * (a * conj a) - a * (b * conj b)) := by
        rw [hdiff, map_sub]
        ring
      _ = _ := by rw [← hab, Complex.mul_conj, hdiff]; ring
  have hn : normSq u ≠ 0 := fun h => hu (Complex.normSq_eq_zero.mp h)
  have hval : bishopMobiusDeriv x q z * (z - x) =
      (((-(2 * normSq a) / normSq u : ℝ) : ℂ)) * Complex.I := by
    change (2 * Complex.I * b) / u ^ 2 * a = _
    have hn' : (normSq u : ℂ) ≠ 0 := by exact_mod_cast hn
    calc
      _ = 2 * Complex.I * (a * b * (normSq u : ℂ)) / (u ^ 2 * (normSq u : ℂ)) := by
        field_simp [hu, hn']
      _ = _ := by
        rw [hprod]
        push_cast
        field_simp [hu, hn']
  rw [hval, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring
private theorem abs_div_re_div_norm_of_re_eq_zero {w n : ℂ} (hn : n ≠ 0) (he : n.re = 0) :
    |(w / n).re| / ‖w / n‖ = |w.im| / ‖w‖ := by
  have hnorm : ‖n‖ = |n.im| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, he, zero_mul, zero_add, sq_abs, pow_two]
  have hnpos := norm_pos_iff.mpr hn
  rw [Complex.div_re, he, mul_zero, zero_div, zero_add, abs_div, abs_mul,
    abs_of_nonneg (Complex.normSq_nonneg _), norm_div, Complex.normSq_eq_norm_sq, ← hnorm]
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [hnpos.ne', norm_ne_zero_iff.mpr hw]
theorem bishopTangentSine_eq_radialProjection {x q z v : ℂ} (hq : q ≠ x) (hz : z ≠ q)
    (hs : ‖z - x‖ = ‖q - x‖) :
    bishopTangentSine x q z v = |(v * conj (z - x)).re| / (‖v‖ * ‖z - x‖) := by
  let a := z - x
  let L := bishopMobiusDeriv x q z
  have ha : 0 < ‖a‖ := hs.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hLn := mul_ne_zero (bishopMobiusDeriv_ne_zero hq hz) (norm_ne_zero_iff.mp ha.ne')
  have hre := bishopMobiusDeriv_radius_re_eq_zero hz hs
  have hangle := abs_div_re_div_norm_of_re_eq_zero (w := L * v) hLn hre
  rw [bishopMobius_tangent_ratio (v := v) (w := a) hq hz] at hangle
  change _ / _ = bishopTangentSine x q z v at hangle
  rw [← hangle, Complex.div_re, ← add_div, abs_div, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, norm_div]
  have he : v.re * a.re + v.im * a.im = (v * conj a).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [he]
  by_cases hv : v = 0
  · simp [hv, a]
  · change |(v * conj a).re| / ‖a‖ ^ 2 / (‖v‖ / ‖a‖) = |(v * conj a).re| / (‖v‖ * ‖a‖)
    field_simp [ha.ne', norm_ne_zero_iff.mpr hv]
theorem continuousOn_bishopTangentSine :
    ContinuousOn (fun p : ℂ × ℂ × ℂ × ℂ => bishopTangentSine p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : ℂ × ℂ × ℂ × ℂ | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0} := by
  let S : Set (ℂ × ℂ × ℂ × ℂ) := {p | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0}
  let T (p : ℂ × ℂ × ℂ × ℂ) := bishopMobiusDeriv p.1 p.2.1 p.2.2.1 * p.2.2.2
  have hT : ContinuousOn T S := by
    unfold T bishopMobiusDeriv
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).mul (by fun_prop)
    exact fun p hp => pow_ne_zero _ (sub_ne_zero.mpr hp.2.1)
  have hne : ∀ p ∈ S, ‖T p‖ ≠ 0 := fun p hp =>
    norm_ne_zero_iff.mpr (mul_ne_zero (bishopMobiusDeriv_ne_zero hp.1 hp.2.1) hp.2.2)
  exact ((Complex.continuous_im.comp_continuousOn hT).abs).div hT.norm hne
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisSegments ===
section
namespace Mo510489
open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489
noncomputable section
public def edgeProjectionParam (x a b : Plane) : ℝ :=
  ⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2
public def closestOnEdge (x a b : Plane) : Plane :=
  AffineMap.lineMap a b (max 0 (min 1 (edgeProjectionParam x a b)))
private theorem clampedParameter_mem (u : ℝ) : max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem closestOnEdge_mem (x a b : Plane) : closestOnEdge x a b ∈ segment ℝ a b :=
  lineMap_mem_segment ℝ a b (clampedParameter_mem _)
theorem lipschitzWith_closestOnEdge (a b : Plane) :
    LipschitzWith 1 (fun x => closestOnEdge x a b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [lipschitzWith_iff_dist_le_mul]
    simp [closestOnEdge, AffineMap.lineMap_same, dist_nonneg]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul]
    let u := edgeProjectionParam x a b
    let v := edgeProjectionParam y a b
    have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
    have hproj : |(projIcc (0 : ℝ) 1 zero_le_one u : ℝ) - projIcc 0 1 zero_le_one v| ≤
        |u - v| := abs_projIcc_sub_projIcc zero_le_one
    have hparam : |u - v| ≤ ‖x - y‖ / ‖b - a‖ := by
      have he : u - v = ⟪x - y, b - a⟫_ℝ / ‖b - a‖ ^ 2 := by
        dsimp [u, v, edgeProjectionParam]
        rw [← sub_div, ← inner_sub_left]
        congr 2
        abel
      rw [he, abs_div, abs_of_pos (sq_pos_of_pos hn), pow_two, ← div_div]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ hn).mpr (abs_real_inner_le_norm _ _)) hn.le
    change dist (AffineMap.lineMap a b (max 0 (min 1 u)))
      (AffineMap.lineMap a b (max 0 (min 1 v))) ≤ _
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
      add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [← coe_projIcc 0 1 zero_le_one u, ← coe_projIcc 0 1 zero_le_one v]
    exact (mul_le_mul_of_nonneg_right (hproj.trans hparam) hn.le).trans_eq
      (by rw [div_mul_cancel₀ _ hn.ne', ← dist_eq_norm])
private theorem dist_lineMap_sq (x a b : Plane) (t : ℝ) :
    dist x (AffineMap.lineMap a b t) ^ 2 =
      ‖x - a‖ ^ 2 - 2 * t * ⟪x - a, b - a⟫_ℝ + t ^ 2 * ‖b - a‖ ^ 2 := by
  rw [dist_eq_norm, AffineMap.lineMap_apply_module']
  rw [show x - (t • (b - a) + a) = x - a - t • (b - a) by abel]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring
private theorem dist_lineMap_sq_completed {a b : Plane} (hab : a ≠ b) (x : Plane) (t : ℝ) :
    dist x (AffineMap.lineMap a b t) ^ 2 =
      (t - edgeProjectionParam x a b) ^ 2 * ‖b - a‖ ^ 2 +
        (‖x - a‖ ^ 2 - ⟪x - a, b - a⟫_ℝ ^ 2 / ‖b - a‖ ^ 2) := by
  rw [dist_lineMap_sq, edgeProjectionParam]
  have hv : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  field_simp [hv]
  ring
private theorem clampedParameter_strict_min (u t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ max 0 (min 1 u)) :
    (max 0 (min 1 u) - u) ^ 2 < (t - u) ^ 2 := by
  rcases le_or_gt u 0 with h0 | h0
  · have hc : max 0 (min 1 u) = 0 := by
      rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    rw [hc] at hne ⊢
    exact (sq_lt_sq₀ (by linarith) (by linarith [ht.1])).mpr
      (sub_lt_sub_right (lt_of_le_of_ne ht.1 hne.symm) u)
  · rcases le_or_gt 1 u with h1 | h1
    · have hc : max 0 (min 1 u) = 1 := by
        rw [min_eq_left h1, max_eq_right zero_le_one]
      rw [hc] at hne ⊢
      have hlt := lt_of_le_of_ne ht.2 hne
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (ht.2.trans h1))]
        linarith)
    · rw [min_eq_right h1.le, max_eq_right h0.le] at hne ⊢
      simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
theorem dist_closestOnEdge_lt {x a b y : Plane} (hy : y ∈ segment ℝ a b)
    (hne : y ≠ closestOnEdge x a b) : dist x (closestOnEdge x a b) < dist x y := by
  have hab : a ≠ b := by
    rintro rfl
    rw [segment_same] at hy
    exact hne (by simpa [closestOnEdge, AffineMap.lineMap_same] using hy)
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have htne : t ≠ max 0 (min 1 (edgeProjectionParam x a b)) := fun h =>
    hne (congrArg (AffineMap.lineMap a b) h)
  have hw : 0 < ‖b - a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [closestOnEdge, dist_lineMap_sq_completed hab, dist_lineMap_sq_completed hab]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right (clampedParameter_strict_min _ _ ht htne) hw) le_rfl
theorem dist_closestOnEdge_sq (x a b : Plane) :
    dist x (closestOnEdge x a b) ^ 2 =
      if edgeProjectionParam x a b ≤ 0 then dist x a ^ 2
      else if 1 ≤ edgeProjectionParam x a b then dist x b ^ 2
      else ‖x - a‖ ^ 2 - ⟪x - a, b - a⟫_ℝ ^ 2 / ‖b - a‖ ^ 2 := by
  by_cases hab : a = b
  · subst b
    simp [closestOnEdge, edgeProjectionParam, AffineMap.lineMap_same]
  unfold closestOnEdge
  split_ifs with hlo hhi
  · rw [min_eq_right (hlo.trans zero_le_one), max_eq_left hlo, AffineMap.lineMap_apply_zero]
  · rw [min_eq_left hhi, max_eq_right zero_le_one, AffineMap.lineMap_apply_one]
  · rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo),
      dist_lineMap_sq_completed hab]
    simp
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisPolygons ===
section
namespace Mo510489
open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489
noncomputable section
private theorem edgeProjectionParam_lineMap {a b : Plane} (hab : a ≠ b) (t : ℝ) :
    edgeProjectionParam (AffineMap.lineMap a b t) a b = t := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  rw [edgeProjectionParam, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ t (pow_ne_zero 2 hn)
private theorem image_eq_segment_of_mapsTo {γ : Curve} {l r : ℝ}
    (hlr : l ≤ r) (hc : ContinuousOn γ (Icc l r))
    (hmap : MapsTo γ (Icc l r) (segment ℝ (γ l) (γ r))) :
    γ '' Icc l r = segment ℝ (γ l) (γ r) := by
  apply subset_antisymm hmap.image_subset
  by_cases heq : γ l = γ r
  · rw [← heq, segment_same]
    exact singleton_subset_iff.mpr (mem_image_of_mem _ ⟨le_rfl, hlr⟩)
  let proj := fun z : Plane => edgeProjectionParam z (γ l) (γ r)
  have hcp : Continuous proj := by
    unfold proj edgeProjectionParam
    fun_prop
  have hp₀ : proj (γ l) = 0 := by
    simpa only [AffineMap.lineMap_apply_zero, proj] using edgeProjectionParam_lineMap heq 0
  have hp₁ : proj (γ r) = 1 := by
    simpa only [AffineMap.lineMap_apply_one, proj] using edgeProjectionParam_lineMap heq 1
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have him : Icc (proj (γ l)) (proj (γ r)) ⊆ (proj ∘ γ) '' Icc l r :=
    intermediate_value_Icc hlr (hcp.comp_continuousOn hc)
  rw [hp₀, hp₁] at him
  obtain ⟨t, ht, hts⟩ := him hs
  have hy := hmap ht
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨u, _, hu⟩ := hy
  change proj (γ t) = s at hts
  rw [← hu, show proj (AffineMap.lineMap (γ l) (γ r) u) = u from
    edgeProjectionParam_lineMap heq u] at hts
  exact ⟨t, ht, hu.symm.trans (congrArg (AffineMap.lineMap (γ l) (γ r)) hts)⟩
private theorem exists_edge_parameter_interval {m : ℕ} (hm : 0 < m)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {u : ℝ} (hu : u ∈ Icc (t 0) (t (Fin.last m))) :
    ∃ i : Fin m, u ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  let B := Finset.univ.filter (fun i : Fin (m + 1) => u ≤ t i)
  have hB : B.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩⟩
  let j := B.min' hB
  have hj : u ≤ t j := (Finset.mem_filter.mp (B.min'_mem hB)).2
  by_cases hz : j.val = 0
  · let i : Fin m := ⟨0, hm⟩
    have hzero : j = 0 := Fin.ext hz
    exact ⟨i, hu.1, (show u ≤ t 0 from hzero ▸ hj).trans (ht.monotone (Fin.zero_le _))⟩
  · let i : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hs : i.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    have hil : i.castSucc < j := by rw [← hs]; exact Fin.castSucc_lt_succ
    refine ⟨i, ?_, hs.symm ▸ hj⟩
    by_contra! hlt
    have hmem : i.castSucc ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
    exact hil.not_ge (B.min'_le _ hmem)
theorem JordanPolygon.exists_indexed_frontier_with_distinct_vertices {P : Set Plane}
    (hP : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane), 3 ≤ m ∧ v 0 = v (Fin.last m) ∧
      (frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) ∧
      (∀ i : Fin m, v i.castSucc ≠ v i.succ) ∧
      (∀ i j : Fin m, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ))) ∧
      Function.Injective (fun i : Fin m => v i.castSucc) := by
  obtain ⟨_, _, _, γ, m, t, hm, ht, h₀, h₁, hc, hinj, hl, hF, hs⟩ := hP
  let v := γ ∘ t
  have part (i : Fin m) :
      Icc (t i.castSucc) (t i.succ) ⊆ interval := by
    rw [interval, ← h₀, ← h₁]
    exact Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  have hseg (i : Fin m) :
      γ '' Icc (t i.castSucc) (t i.succ) = segment ℝ (v i.castSucc) (v i.succ) :=
    image_eq_segment_of_mapsTo (ht.monotone (Fin.castSucc_lt_succ (i := i)).le)
      (hc.mono (part i)) (hs i)
  have hne (i : Fin m) : v i.castSucc ≠ v i.succ := by
    intro he
    change γ (t i.castSucc) = γ (t i.succ) at he
    have hstart : t i.castSucc ∈ Ico (0 : ℝ) 1 := by
      rw [← h₀, ← h₁]
      exact ⟨ht.monotone (Fin.zero_le _), ht (by simpa only [Fin.lt_def, Fin.val_castSucc,
        Fin.val_last] using i.isLt)⟩
    by_cases hlast : i.succ = Fin.last m
    · rw [hlast, h₁, ← hl] at he
      have he0 := ht.injective ((hinj hstart ⟨le_rfl, zero_lt_one⟩ he).trans h₀.symm)
      have hia := congrArg Fin.val he0
      have hib := congrArg Fin.val hlast
      simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last] at hia hib
      omega
    · have hend : t i.succ ∈ Ico (0 : ℝ) 1 := by
        rw [← h₀, ← h₁]
        exact ⟨ht.monotone (Fin.zero_le _), ht (lt_of_le_of_ne (Fin.le_last _) hlast)⟩
      exact (Fin.castSucc_lt_succ (i := i)).ne (ht.injective (hinj hstart hend he))
  refine ⟨m, v, hm, ?_, ?_, hne, ?_, ?_⟩
  · simpa [v, h₀, h₁] using hl
  · rw [← hF]
    apply subset_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨i, hi⟩ := exists_edge_parameter_interval (by omega) ht
        (show u ∈ Icc (t 0) (t (Fin.last m)) by simpa [interval, h₀, h₁] using hu)
      exact mem_iUnion.mpr ⟨i, hseg i ▸ mem_image_of_mem γ hi⟩
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact image_mono (part i) ((hseg i).symm ▸ hi)
  · intro i j hij
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, hu, huz⟩ := (hseg i).symm ▸ openSegment_subset_segment ℝ _ _ hz
    obtain ⟨w, hw, hwz⟩ := (hseg j).symm ▸ hz'
    have hu₀ : t i.castSucc < u := lt_of_le_of_ne hu.1 (by
      intro he
      rw [← he] at huz
      exact hne i (left_mem_openSegment_iff.mp (huz ▸ hz)))
    have hu₁ : u < t i.succ := lt_of_le_of_ne hu.2 (by
      intro he
      rw [he] at huz
      exact hne i (right_mem_openSegment_iff.mp (huz ▸ hz)))
    have hUI : u ∈ Ico (0 : ℝ) 1 := ⟨(part i hu).1, hu₁.trans_le (h₁ ▸ ht.monotone (Fin.le_last _))⟩
    rcases lt_or_eq_of_le (part j hw).2 with hw1 | hw1
    · have he := hinj hUI ⟨(part j hw).1, hw1⟩ (huz.trans hwz.symm)
      rcases lt_or_gt_of_ne hij with hj | hj
      · have hab : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact Nat.succ_le_of_lt hj
        exact (hu₁.trans_le ((ht.monotone hab).trans hw.1)).ne he
      · have hab : j.succ ≤ i.castSucc := by
          change j.val + 1 ≤ i.val
          exact Nat.succ_le_of_lt hj
        exact ((hw.2.trans (ht.monotone hab)).trans_lt hu₀).ne he.symm
    · have hzw : z = γ 1 := by rw [← hw1]; exact hwz.symm
      have he := hinj hUI ⟨le_rfl, zero_lt_one⟩ (huz.trans (hzw.trans hl.symm))
      have hstart : 0 ≤ t i.castSucc := h₀ ▸ ht.monotone (Fin.zero_le _)
      exact (hstart.trans_lt hu₀).ne he.symm
  · intro i j he
    have hmem (k : Fin m) : t k.castSucc ∈ Ico (0 : ℝ) 1 := by
      rw [← h₀, ← h₁]
      exact ⟨ht.monotone (Fin.zero_le _), ht (by change k.val < m; exact k.isLt)⟩
    exact Fin.castSucc_injective _ (ht.injective (hinj (hmem i) (hmem j) he))
theorem JordanPolygon.exists_indexed_frontier {P : Set Plane} (hP : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane), 3 ≤ m ∧ v 0 = v (Fin.last m) ∧
      (frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) ∧
      (∀ i : Fin m, v i.castSucc ≠ v i.succ) ∧
      ∀ i j : Fin m, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)) := by
  obtain ⟨m, v, hm, hcycle, hF, hne, hdis, _⟩ := hP.exists_indexed_frontier_with_distinct_vertices
  exact ⟨m, v, hm, hcycle, hF, hne, hdis⟩
theorem medialContact_eq_closestOnEdge {P : Set Plane} (ho : IsOpen P)
    {x y a b : Plane} (hy : y ∈ medialContacts P x)
    (hedge : segment ℝ a b ⊆ frontier P) (hyedge : y ∈ segment ℝ a b) :
    y = closestOnEdge x a b := by
  by_contra hne
  have hnear := dist_closestOnEdge_lt hyedge hne
  have hz : closestOnEdge x a b ∈ Pᶜ := fun hP =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) (hedge (closestOnEdge_mem _ _ _)) hP
  have hbound : clearance P x ≤ dist x (closestOnEdge x a b) := infDist_le_dist_of_mem hz
  have hy' : dist x y = clearance P x := (dist_comm x y).trans (mem_sphere.mp hy.2)
  exact (hnear.trans_le hy'.le).not_ge hbound
theorem medialContacts_finite_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) (x : Plane) :
    (medialContacts P x).Finite ∧ (medialContacts P x).ncard ≤ m := by
  classical
  let f (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
  have hsub : medialContacts P x ⊆ range f := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hy.1)
    refine ⟨i, (medialContact_eq_closestOnEdge ho hy ?_ hi).symm⟩
    rw [hF]
    exact fun z hz => mem_iUnion.mpr ⟨i, hz⟩
  refine ⟨(finite_range f).subset hsub, ?_⟩
  calc
    _ ≤ (range f).ncard := ncard_le_ncard hsub (finite_range f)
    _ = (Finset.univ.image f).card := by rw [← ncard_coe_finset]; simp
    _ ≤ m := by simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := f))
theorem medialAxis_exists_bisector_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ medialAxis P) :
    ∃ i j : Fin m, i ≠ j ∧
      closestOnEdge x (v i.castSucc) (v i.succ) ≠ closestOnEdge x (v j.castSucc) (v j.succ) ∧
      dist x (closestOnEdge x (v i.castSucc) (v i.succ)) =
        dist x (closestOnEdge x (v j.castSucc) (v j.succ)) := by
  obtain ⟨_, a, ha, b, hb, hab⟩ := hx
  have get_edge {y : Plane} (hy : y ∈ medialContacts P x) :
      ∃ i : Fin m, y = closestOnEdge x (v i.castSucc) (v i.succ) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hy.1)
    refine ⟨i, medialContact_eq_closestOnEdge ho hy ?_ hi⟩
    rw [hF]
    exact fun z hz => mem_iUnion.mpr ⟨i, hz⟩
  obtain ⟨i, hi⟩ := get_edge ha
  obtain ⟨j, hj⟩ := get_edge hb
  have h₁ : closestOnEdge x (v i.castSucc) (v i.succ) ≠
      closestOnEdge x (v j.castSucc) (v j.succ) := by
    rwa [← hi, ← hj]
  refine ⟨i, j, fun h => h₁ (by rw [h]), h₁, ?_⟩
  rw [← hi, ← hj, dist_comm x a, dist_comm x b, mem_sphere.mp ha.2, mem_sphere.mp hb.2]
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisMaximality ===
section
namespace Mo510489
open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489
noncomputable section
theorem dist_closestOnEdge_le {x a b y : Plane} (hy : y ∈ segment ℝ a b) :
    dist x (closestOnEdge x a b) ≤ dist x y := by
  by_cases h : y = closestOnEdge x a b
  · rw [h]
  · exact (dist_closestOnEdge_lt hy h).le
theorem inner_le_zero_of_closestOnEdge (x a b : Plane) {y : Plane}
    (hy : y ∈ segment ℝ a b) :
    ⟪x - closestOnEdge x a b, y - closestOnEdge x a b⟫_ℝ ≤ 0 := by
  let K := segment ℝ a b
  let z := closestOnEdge x a b
  have hz : z ∈ K := closestOnEdge_mem x a b
  have : Nonempty K := ⟨⟨z, hz⟩⟩
  have hmin : ‖x - z‖ = ⨅ w : K, ‖x - w.val‖ := by
    apply le_antisymm
    · refine le_ciInf (fun w => ?_)
      simpa only [dist_eq_norm] using dist_closestOnEdge_le (x := x) w.property
    · have hb : BddBelow (range (fun w : K => ‖x - w.val‖)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact norm_nonneg _
      exact ciInf_le hb ⟨z, hz⟩
  have hchar := norm_eq_iInf_iff_real_inner_le_zero (K := K) (u := x) (v := z)
    (convex_segment a b) hz
  exact hchar.mp hmin y hy
private theorem dist_radialMove_ge {x a z : Plane} {t : ℝ} (ht : 0 ≤ t)
    (hangle : ⟪x - a, z - a⟫_ℝ ≤ 0) :
    (1 + t) * dist x a ≤ dist (x + t • (x - a)) z := by
  have ht' : 0 ≤ 1 + t := by linarith
  rw [dist_eq_norm, dist_eq_norm]
  rw [show x + t • (x - a) - z = (1 + t) • (x - a) - (z - a) by
    rw [add_smul, one_smul]; abel]
  apply (sq_le_sq₀ (mul_nonneg ht' (norm_nonneg _)) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht' hangle, sq_nonneg ‖z - a‖]
theorem medialAxis_iff_maximal_ball_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    x ∈ medialAxis P ↔
      ∀ (c : Plane) (R : ℝ), ball x (clearance P x) ⊆ ball c R → ball c R ⊆ P →
        c = x ∧ R = clearance P x := by
  refine ⟨fun h c R => medialAxis_ball_maximal ho hproper h, ?_⟩
  intro hmax
  by_contra hnot
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  have har : dist x a = r := (dist_comm x a).trans (mem_sphere.mp ha.2)
  have huniq {b : Plane} (hb : b ∈ medialContacts P x) : b = a :=
    Classical.byContradiction fun hn => hnot ⟨hx, b, hb, a, ha, hn⟩
  let p (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
  have hpiece (i : Fin m) : segment ℝ (v i.castSucc) (v i.succ) ⊆ frontier P := by
    rw [hF]
    exact fun z hz => mem_iUnion.mpr ⟨i, hz⟩
  have hp (i : Fin m) : p i ∈ frontier P := hpiece i (closestOnEdge_mem _ _ _)
  have hpdist (i : Fin m) (hi : p i ≠ a) : r < dist x (p i) := by
    have hle : r ≤ dist x (p i) := infDist_le_dist_of_mem (fun hP =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) (hp i) hP)
    refine lt_of_le_of_ne hle (fun he => hi (huniq ⟨hp i, mem_sphere.mpr ?_⟩))
    exact (dist_comm (p i) x).trans he.symm
  let δ (i : Fin m) := if p i = a then 1 else (dist x (p i) - r) / (2 * r)
  classical
  let D : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := D.min' hD
  have hd : 0 < d := by
    rcases Finset.mem_insert.mp (D.min'_mem hD) with h | h
    · rw [show d = 1 from h]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [show d = δ i from hi.symm]
      change 0 < if p i = a then 1 else (dist x (p i) - r) / (2 * r)
      split_ifs with ha'
      · norm_num
      · exact div_pos (sub_pos.mpr (hpdist i ha')) (by positivity)
  have hd1 : d ≤ 1 := D.min'_le _ (Finset.mem_insert_self _ _)
  let t := d / 2
  have ht : 0 < t := half_pos hd
  have ht1 : t < 1 := (half_lt_self hd).trans_le hd1
  have htδ (i : Fin m) : t < δ i :=
    (half_lt_self hd).trans_le (D.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let c := x + t • (x - a)
  let R := (1 + t) * r
  have hcx : dist c x = t * r := by
    simp only [dist_eq_norm, c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [← dist_eq_norm, har]
  have hc : c ∈ P := ball_clearance_subset P x (mem_ball.mpr
    (hcx ▸ (mul_lt_of_lt_one_left hr ht1)))
  have hR : R ≤ clearance P c := by
    rw [clearance_eq_infDist_frontier ho hproper hc]
    apply (le_infDist ⟨a, ha.1⟩).mpr
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz)
    by_cases he : p i = a
    · have hang : ⟪x - a, z - a⟫_ℝ ≤ 0 := by
        simpa only [← he] using inner_le_zero_of_closestOnEdge x _ _ hi
      exact (by simpa only [R, c, har] using dist_radialMove_ge ht.le hang)
    · have hδ := htδ i
      change t < (if p i = a then 1 else (dist x (p i) - r) / (2 * r)) at hδ
      rw [if_neg he, lt_div_iff₀ (by positivity : 0 < 2 * r)] at hδ
      have hle := dist_closestOnEdge_le (x := x) hi
      have htri := dist_triangle x c z
      rw [dist_comm x c, hcx] at htri
      dsimp [p] at hδ
      dsimp [R]
      nlinarith only [hδ, htri, hle]
  have hlarge : ball c R ⊆ P :=
    (ball_subset_ball hR).trans (ball_clearance_subset P c)
  have hinc : ball x r ⊆ ball c R := by
    apply ball_subset_ball'
    rw [dist_comm x c, hcx]
    dsimp [R]
    ring_nf
    exact le_rfl
  have heq := (hmax c R hinc hlarge).2
  have hlt : r < R := by dsimp [R]; nlinarith only [mul_pos ht hr]
  exact hlt.ne heq.symm
theorem exists_medialDisk_extension_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hb : Bornology.IsBounded P) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    ∃ c ∈ medialAxis P, ball x (clearance P x) ⊆ ball c (clearance P c) := by
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  let S := closure P ∩ {y : Plane | dist x y + r ≤ clearance P y}
  have hcont : Continuous (clearance P) := continuous_infDist_pt Pᶜ
  have hS : IsCompact S := hb.isCompact_closure.inter_right
    (isClosed_le ((continuous_const.dist continuous_id).add continuous_const) hcont)
  have hxS : x ∈ S := ⟨subset_closure hx, by change dist x x + r ≤ r; simp⟩
  obtain ⟨c, hc, hmax⟩ := hS.exists_isMaxOn ⟨x, hxS⟩ hcont.continuousOn
  have hcpos : 0 < clearance P c := hr.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hc.2)
  have hcP : c ∈ P := ball_clearance_subset _ _ (mem_ball_self hcpos)
  refine ⟨c, (medialAxis_iff_maximal_ball_of_indexed_frontier ho hproper hF hcP).mpr ?_,
    ball_subset_ball' (add_comm (dist x c) r ▸ hc.2)⟩
  intro y R hcy hyP
  have hdist : dist c y + clearance P c ≤ R := dist_add_le_of_ball_subset hcpos hcy
  have hRp : 0 < R := hcpos.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hdist)
  have hy : y ∈ P := hyP (mem_ball_self hRp)
  obtain ⟨p, hp⟩ := medialContacts_nonempty hproper hy
  have hR : R ≤ clearance P y := by
    by_contra! hlt
    have hpP : p ∈ P := hyP (mem_ball.mpr ((mem_sphere.mp hp.2).trans_lt hlt))
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hp.1 hpP
  have hyS : y ∈ S := by
    refine ⟨subset_closure hy, ?_⟩
    have htri := dist_triangle x c y
    change dist x y + r ≤ clearance P y
    have h := hc.2
    change dist x c + r ≤ clearance P c at h
    linarith
  have hle : clearance P y ≤ clearance P c := hmax hyS
  have hd : dist c y = 0 := le_antisymm (by linarith) dist_nonneg
  exact ⟨(dist_eq_zero.mp hd).symm, le_antisymm (hR.trans hle) (by linarith [dist_nonneg (x := c) (y := y)])⟩
theorem exists_mem_medialDisk_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hb : Bornology.IsBounded P) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    ∃ c ∈ medialAxis P, x ∈ ball c (clearance P c) := by
  obtain ⟨c, hc, hsub⟩ := exists_medialDisk_extension_of_indexed_frontier ho hproper hb hF hx
  exact ⟨c, hc, hsub (mem_ball_self (clearance_pos ho hproper hx))⟩
theorem JordanPolygon.iUnion_medialDisks {P : Set Plane} (hp : JordanPolygon P) :
    (⋃ x ∈ medialAxis P, ball x (clearance P x)) = P := by
  obtain ⟨m, v, hm, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hproper : P ≠ univ := by
    intro h
    let i : Fin m := ⟨0, by omega⟩
    have hpt : v i.castSucc ∈ frontier P := hF.symm ▸
      mem_iUnion.mpr ⟨i, left_mem_segment ℝ (v i.castSucc) (v i.succ)⟩
    rw [h, frontier_univ] at hpt
    exact hpt
  apply subset_antisymm
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    obtain ⟨_, hx'⟩ := mem_iUnion.mp hx
    exact ball_clearance_subset P x hx'
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := exists_mem_medialDisk_of_indexed_frontier hp.1 hproper hp.2.1 hF hz
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hzx⟩⟩
theorem medialAxis_iff_minimal_edge_projections {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    let p (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
    x ∈ medialAxis P ↔
      ∃ i j : Fin m, p i ≠ p j ∧ dist x (p i) = dist x (p j) ∧
        ∀ k : Fin m, dist x (p i) ≤ dist x (p k) := by
  let p (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
  change x ∈ medialAxis P ↔ ∃ i j : Fin m, p i ≠ p j ∧
    dist x (p i) = dist x (p j) ∧ ∀ k : Fin m, dist x (p i) ≤ dist x (p k)
  have hsub (i : Fin m) : segment ℝ (v i.castSucc) (v i.succ) ⊆ frontier P := by
    rw [hF]
    exact fun _ hz => mem_iUnion.mpr ⟨i, hz⟩
  have hpf (i : Fin m) : p i ∈ frontier P := hsub i (closestOnEdge_mem _ _ _)
  have hr : clearance P x = infDist x (frontier P) := clearance_eq_infDist_frontier ho hproper hx
  have hmin (i : Fin m) : clearance P x ≤ dist x (p i) := hr.trans_le
    (infDist_le_dist_of_mem (hpf i))
  have choose_side {a : Plane} (ha : a ∈ medialContacts P x) :
      ∃ i, a = p i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ ha.1)
    exact ⟨i, medialContact_eq_closestOnEdge ho ha (hsub i) hi⟩
  constructor
  · rintro ⟨_, a, ha, b, hb, hab⟩
    obtain ⟨i, hi⟩ := choose_side ha
    obtain ⟨j, hj⟩ := choose_side hb
    have h₁ : dist x (p i) = clearance P x :=
      (congrArg (dist x) hi).symm.trans ((dist_comm x a).trans (mem_sphere.mp ha.2))
    have h₂ : dist x (p j) = clearance P x :=
      (congrArg (dist x) hj).symm.trans ((dist_comm x b).trans (mem_sphere.mp hb.2))
    exact ⟨i, j, fun h => hab (hi.trans (h.trans hj.symm)), h₁.trans h₂.symm,
      fun k => h₁.trans_le (hmin k)⟩
  · rintro ⟨i, j, hij, hd, hall⟩
    have h₁ : dist x (p i) ≤ clearance P x := by
      rw [hr, le_infDist ⟨p i, hpf i⟩]
      intro y hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hF ▸ hy)
      exact (hall k).trans (dist_closestOnEdge_le hk)
    have h₂ : dist x (p i) = clearance P x := h₁.antisymm (hmin i)
    exact ⟨hx, p i, ⟨hpf i, mem_sphere.mpr ((dist_comm _ _).trans h₂)⟩,
      p j, ⟨hpf j, mem_sphere.mpr ((dist_comm _ _).trans (hd.symm.trans h₂))⟩, hij⟩
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisClosed ===
section
namespace Mo510489
open Set Filter Metric
open scoped Topology InnerProductSpace
open OMA.S_mo_510489
noncomputable section
theorem continuous_closestOnEdge (a b : Plane) :
    Continuous (fun x => closestOnEdge x a b) := by
  unfold closestOnEdge edgeProjectionParam
  rw [show (fun x : Plane => AffineMap.lineMap a b
      (max 0 (min 1 (⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2)))) =
      (fun x : Plane => (max 0 (min 1 (⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2))) • (b - a) + a)
      from funext fun _ => AffineMap.lineMap_apply_module' _ _ _]
  fun_prop
private theorem inner_eq_zero_of_closestOnEdge_mem_open {x a b : Plane}
    (h : closestOnEdge x a b ∈ openSegment ℝ a b) :
    ⟪x - closestOnEdge x a b, b - a⟫_ℝ = 0 := by
  let p := closestOnEdge x a b
  change p ∈ openSegment ℝ a b at h
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t, ht, he⟩ := h
  have hp : p = t • (b - a) + a := by rw [← he, AffineMap.lineMap_apply_module']
  have ha : ⟪x - p, a - p⟫_ℝ ≤ 0 := inner_le_zero_of_closestOnEdge x a b (left_mem_segment ℝ _ _)
  have hb : ⟪x - p, b - p⟫_ℝ ≤ 0 := inner_le_zero_of_closestOnEdge x a b (right_mem_segment ℝ _ _)
  have hap : a - p = (-t) • (b - a) := by rw [hp, neg_smul]; abel
  have hbp : b - p = (1 - t) • (b - a) := by rw [hp, sub_smul, one_smul]; abel
  rw [hap, real_inner_smul_right] at ha
  rw [hbp, real_inner_smul_right] at hb
  exact le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr ht.2))
    (nonneg_of_mul_nonpos_right ha (neg_lt_zero.mpr ht.1))
private theorem exists_dir_smul_of_mem_segment {a b p q : Plane}
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) :
    ∃ s : ℝ, p - q = s • (b - a) := by
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨s, _, rfl⟩ := hp
  obtain ⟨t, _, rfl⟩ := hq
  exact ⟨s - t, by simp only [AffineMap.lineMap_apply_module', sub_smul]; abel⟩
private theorem eq_of_orthogonal_projections_of_same_line {x a b c d y p q : Plane}
    (hab : a ≠ b) (hk : d - c ∈ Submodule.span ℝ ({b - a} : Set Plane))
    (hya : y ∈ segment ℝ a b) (hyc : y ∈ segment ℝ c d)
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ c d)
    (hip : ⟪x - p, b - a⟫_ℝ = 0) (hiq : ⟪x - q, d - c⟫_ℝ = 0) (hcd : c ≠ d) :
    p = q := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hk
  obtain ⟨s, hs⟩ := exists_dir_smul_of_mem_segment hp hya
  obtain ⟨t, ht⟩ := exists_dir_smul_of_mem_segment hq hyc
  have hk0 : k ≠ 0 := fun he => sub_ne_zero.mpr hcd.symm (by simpa [he] using hk.symm)
  have hq' : ⟪x - q, b - a⟫_ℝ = 0 := by
    rw [← hk, real_inner_smul_right] at hiq
    exact (mul_eq_zero.mp hiq).resolve_left hk0
  have hdiff : p - q = (s - t * k) • (b - a) := by
    rw [show p - q = (p - y) - (q - y) by abel, hs, ht, ← hk, smul_smul, sub_smul]
  have horth : ⟪p - q, b - a⟫_ℝ = 0 := by
    rw [show p - q = (x - q) - (x - p) by abel, inner_sub_left, hq', hip, sub_zero]
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq] at horth
  have hcoef := (mul_eq_zero.mp horth).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)))
  exact sub_eq_zero.mp (by rw [hdiff, hcoef, zero_smul])
private theorem eventually_ne_endpoint_of_ne_limit {f : Plane → Plane} (hf : Continuous f)
    {x b : Plane} {A : Set Plane} (hne : f x ≠ b) :
    ∀ᶠ y in 𝓝[A] x, f y ≠ b := by
  have he : ∀ᶠ y in 𝓝 x, f y ∈ ({b} : Set Plane)ᶜ :=
    hf.continuousAt.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show f x ∈ ({b} : Set Plane)ᶜ from hne))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => h
theorem medialAxis_mem_of_mem_closure_of_indexed_frontier {P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    (hne : ∀ i : Fin m, v i.castSucc ≠ v i.succ)
    {x : Plane} (hxP : x ∈ P) (hx : x ∈ closure (medialAxis P)) :
    x ∈ medialAxis P := by
  let p (i : Fin m) (y : Plane) := closestOnEdge y (v i.castSucc) (v i.succ)
  let edge (i : Fin m) := segment ℝ (v i.castSucc) (v i.succ)
  let l := 𝓝[medialAxis P] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlim : Tendsto (fun y : Plane => y) l (𝓝 x) := nhdsWithin_le_nhds
  have hc (i : Fin m) : Continuous (p i) := continuous_closestOnEdge _ _
  have hmem (i : Fin m) (y : Plane) : p i y ∈ edge i := closestOnEdge_mem _ _ _
  have hpF (i : Fin m) (y : Plane) : p i y ∈ frontier P := hF.symm ▸ mem_iUnion.mpr ⟨i, hmem i y⟩
  have hc' : Continuous (clearance P) := continuous_infDist_pt Pᶜ
  have he : ∀ᶠ y in l, ∃ i j : Fin m, p i y ≠ p j y ∧
      dist y (p i y) = clearance P y ∧ dist y (p j y) = clearance P y := by
    have he : ∀ᶠ y in l, y ∈ medialAxis P := self_mem_nhdsWithin
    apply he.mono
    rintro y ⟨hy, a, ha, b, hb, hab⟩
    have lift {z : Plane} (hz : z ∈ medialContacts P y) : ∃ i, z = p i y := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz.1)
      refine ⟨i, medialContact_eq_closestOnEdge ho hz ?_ hi⟩
      exact fun z hz => hF.symm ▸ mem_iUnion.mpr ⟨i, hz⟩
    obtain ⟨i, hi⟩ := lift ha
    obtain ⟨j, hj⟩ := lift hb
    refine ⟨i, j, ?_, ?_, ?_⟩
    · rwa [← hi, ← hj]
    · rw [← hi, dist_comm]; exact mem_sphere.mp ha.2
    · rw [← hj, dist_comm]; exact mem_sphere.mp hb.2
  obtain ⟨i, hi'⟩ := frequently_exists.mp he.frequently
  obtain ⟨j, hf⟩ := frequently_exists.mp hi'
  have same_at_limit (k : Fin m)
      (hh : ∃ᶠ y in l, dist y (p k y) = clearance P y) :
      dist x (p k x) = clearance P x :=
    (isClosed_eq (continuous_id.dist (hc k)) hc').mem_of_frequently_of_tendsto hh hlim
  have hi := same_at_limit i (hf.mono fun _ h => h.2.1)
  have hj := same_at_limit j (hf.mono fun _ h => h.2.2)
  by_cases hab : p i x ≠ p j x
  · exact ⟨hxP, p i x, ⟨hpF i x, mem_sphere.mpr ((dist_comm _ _).trans hi)⟩,
      p j x, ⟨hpF j x, mem_sphere.mpr ((dist_comm _ _).trans hj)⟩, hab⟩
  · have hab := not_ne_iff.mp hab
    let a := p i x
    have hai : a ∈ edge i := hmem i x
    have haj : a ∈ edge j := by
      change p i x ∈ edge j
      rw [hab]
      exact hmem j x
    have hax : x ≠ a := by
      intro h
      have hr := clearance_pos ho hproper hxP
      change dist x a = clearance P x at hi
      rw [← h, dist_self] at hi
      linarith
    have no_overlap {y : Plane} (hneq : p i y ≠ p j y) (heq : dist y (p i y) = dist y (p j y)) :
        p i y ≠ a ∧ p j y ≠ a := by
      constructor
      · intro h
        rw [h] at heq
        exact (dist_closestOnEdge_lt haj (h.symm.trans_ne hneq)).ne heq.symm
      · intro h
        rw [h] at heq
        exact (dist_closestOnEdge_lt hai (h.symm.trans_ne hneq.symm)).ne heq
    have endpoint (k : Fin m) (q : Plane) (hq : q = v k.castSucc ∨ q = v k.succ)
        (hka : p k x = a) : ∀ᶠ y in l, p k y ≠ a → p k y ≠ q := by
      by_cases hq' : q = a
      · subst q
        exact Eventually.of_forall (fun _ h => h)
      · exact (eventually_ne_endpoint_of_ne_limit (A := medialAxis P) (hc k)
          (hka.trans_ne (Ne.symm hq'))).mono
          (fun _ h _ => h)
    have hop (k : Fin m) (hka : p k x = a) :
        ∀ᶠ y in l, p k y ≠ a → p k y ∈ openSegment ℝ (v k.castSucc) (v k.succ) := by
      filter_upwards [endpoint k _ (Or.inl rfl) hka, endpoint k _ (Or.inr rfl) hka] with y hleft hright hne'
      have h := hmem k y
      change p k y ∈ segment ℝ (v k.castSucc) (v k.succ) at h
      rw [← insert_endpoints_openSegment] at h
      exact (mem_insert_iff.mp ((mem_insert_iff.mp h).resolve_left (hleft hne'))).resolve_left (hright hne')
    have hfre : ∃ᶠ y in l,
        p i y ≠ p j y ∧ p i y ∈ openSegment ℝ (v i.castSucc) (v i.succ) ∧
          p j y ∈ openSegment ℝ (v j.castSucc) (v j.succ) := by
      refine ((hf.and_eventually (hop i rfl)).and_eventually (hop j hab.symm)).mono ?_
      rintro y ⟨⟨⟨h₀, h₁, h₂⟩, hl₁⟩, hl₂⟩
      have hn := no_overlap h₀ (h₁.trans h₂.symm)
      exact ⟨h₀, hl₁ hn.1, hl₂ hn.2⟩
    have ortho_at_limit (k : Fin m)
        (hh : ∃ᶠ y in l, p k y ∈ openSegment ℝ (v k.castSucc) (v k.succ)) :
        ⟪x - p k x, v k.succ - v k.castSucc⟫_ℝ = 0 := by
      have hcont : Continuous (fun y : Plane => ⟪y - p k y, v k.succ - v k.castSucc⟫_ℝ) := by
        fun_prop
      exact (isClosed_eq hcont continuous_const).mem_of_frequently_of_tendsto
        (hh.mono fun _ h => inner_eq_zero_of_closestOnEdge_mem_open h) hlim
    have hoi := ortho_at_limit i (hfre.mono fun _ h => h.2.1)
    have hoj := ortho_at_limit j (hfre.mono fun _ h => h.2.2)
    have hd : v j.succ - v j.castSucc ∈ Submodule.span ℝ ({v i.succ - v i.castSucc} : Set Plane) := by
      have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
      rw [← hab] at hoj
      exact Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
        (sub_ne_zero.mpr hax) (sub_ne_zero.mpr (hne i).symm) hoj hoi
    obtain ⟨y, hy, hiy, hjy⟩ := hfre.exists
    exact (hy (eq_of_orthogonal_projections_of_same_line (hne i) hd hai haj
      (hmem i y) (hmem j y) (inner_eq_zero_of_closestOnEdge_mem_open hiy)
      (inner_eq_zero_of_closestOnEdge_mem_open hjy) (hne j))).elim
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisRetraction ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
private theorem containing_ball_radial_form {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x c a : Plane} (hx : x ∈ P) (ha : a ∈ medialContacts P x)
    {R : ℝ} (hsub : ball x (clearance P x) ⊆ ball c R) (hP : ball c R ⊆ P) :
    ∃ t : ℝ, 0 ≤ t ∧ c = x + t • (x - a) ∧ R = (1 + t) * clearance P x := by
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  obtain ⟨hR, hvec⟩ := containing_ball_center_ray ho hproper hx ha hsub hP
  let t := ‖c - x‖ / r
  have hs : c - x = t • (x - a) := by
    apply smul_right_injective Plane hr.ne'
    change r • (c - x) = r • (t • (x - a))
    rw [smul_smul, mul_comm r t, show t * r = ‖c - x‖ from div_mul_cancel₀ _ hr.ne']
    exact hvec
  refine ⟨t, div_nonneg (norm_nonneg _) hr.le, ?_, ?_⟩
  · rw [← hs]; abel
  · change R = (1 + t) * r
    rw [hR, dist_eq_norm, add_mul, one_mul, show t * r = ‖c - x‖ from div_mul_cancel₀ _ hr.ne']
    ring
private theorem radial_ball_subset {x a : Plane} {r s t : ℝ}
    (har : ‖x - a‖ = r) (hst : s ≤ t) :
    ball (x + s • (x - a)) ((1 + s) * r) ⊆ ball (x + t • (x - a)) ((1 + t) * r) := by
  apply ball_subset_ball'
  rw [dist_comm, dist_eq_norm,
    show (x + t • (x - a)) - (x + s • (x - a)) = (t - s) • (x - a) by rw [sub_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), har]
  ring_nf
  exact le_rfl
theorem existsUnique_medialDisk_extension_of_indexed_frontier {P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) (hb : Bornology.IsBounded P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    ∃! c, c ∈ medialAxis P ∧ ball x (clearance P x) ⊆ ball c (clearance P c) := by
  obtain ⟨c, hc, hcx⟩ := exists_medialDisk_extension_of_indexed_frontier ho hproper hb hF hx
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx
  have har : ‖x - a‖ = clearance P x :=
    (dist_eq_norm x a).symm.trans ((dist_comm x a).trans (mem_sphere.mp ha.2))
  refine ⟨c, ⟨hc, hcx⟩, ?_⟩
  intro d hd
  obtain ⟨s, _, hcs, hrs⟩ := containing_ball_radial_form ho hproper hx ha hcx (ball_clearance_subset P c)
  obtain ⟨t, _, hdt, hrt⟩ := containing_ball_radial_form ho hproper hx ha hd.2 (ball_clearance_subset P d)
  rcases le_total s t with h | h
  · have hsub : ball c (clearance P c) ⊆ ball d (clearance P d) := by
      rw [hrs, hrt, hcs, hdt]
      exact radial_ball_subset har h
    exact (medialAxis_ball_maximal ho hproper hc hsub (ball_clearance_subset P d)).1
  · have hsub : ball d (clearance P d) ⊆ ball c (clearance P c) := by
      rw [hrs, hrt, hcs, hdt]
      exact radial_ball_subset har h
    exact (medialAxis_ball_maximal ho hproper hd.1 hsub (ball_clearance_subset P c)).1.symm
private theorem polygon_ne_univ {P : Set Plane} (hp : JordanPolygon P) : P ≠ univ := by
  obtain ⟨m, v, hm, _, hF, _, _⟩ := hp.exists_indexed_frontier
  intro h
  let i : Fin m := ⟨0, by omega⟩
  have hpt : v i.castSucc ∈ frontier P :=
    hF.symm ▸ mem_iUnion.mpr ⟨i, left_mem_segment ℝ (v i.castSucc) (v i.succ)⟩
  rw [h, frontier_univ] at hpt
  exact hpt
theorem JordanPolygon.exists_continuous_medialProjection {P : Set Plane} (hp : JordanPolygon P) :
    ∃ f : P → medialAxis P, Continuous f ∧
      ∀ x : P, ball x.val (clearance P x.val) ⊆ ball (f x).val (clearance P (f x).val) := by
  obtain ⟨_, _, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  have hproper := polygon_ne_univ hp
  have huniq (x : P) :=
    existsUnique_medialDisk_extension_of_indexed_frontier hp.1 hproper hp.2.1 hF x.property
  let f (x : P) : medialAxis P :=
    ⟨(huniq x).exists.choose, (huniq x).exists.choose_spec.1⟩
  have hsub (x : P) : ball x.val (clearance P x.val) ⊆
      ball (f x).val (clearance P (f x).val) := (huniq x).exists.choose_spec.2
  let A := closure P
  let g (x : P) : A := ⟨(f x).val, subset_closure (f x).property.1⟩
  let G : Set (P × A) := {z | z.2 = g z.1}
  have hGc : IsClosed G := by
    let T : Set (P × A) := {z | z.2.val ∈ closure (medialAxis P)} ∩
      {z | dist z.1.val z.2.val + clearance P z.1.val ≤ clearance P z.2.val}
    have hT : IsClosed T := by
      apply IsClosed.inter
      · exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_snd)
      · have h₁ : Continuous (fun z : P × A => z.1.val) := continuous_subtype_val.comp continuous_fst
        have h₂ : Continuous (fun z : P × A => z.2.val) := continuous_subtype_val.comp continuous_snd
        have hclear : Continuous (clearance P) := continuous_infDist_pt Pᶜ
        exact isClosed_le ((h₁.dist h₂).add (hclear.comp h₁)) (hclear.comp h₂)
    have heq : G = T := by
      ext z
      change z.2 = g z.1 ↔ z.2.val ∈ closure (medialAxis P) ∧
        dist z.1.val z.2.val + clearance P z.1.val ≤ clearance P z.2.val
      have hr : 0 < clearance P z.1.val := clearance_pos hp.1 hproper z.1.property
      constructor
      · intro he
        rw [he]
        exact ⟨subset_closure (f z.1).property, dist_add_le_of_ball_subset hr (hsub z.1)⟩
      · rintro ⟨hzcl, hzle⟩
        have hzpos : 0 < clearance P z.2.val :=
          hr.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hzle)
        have hzP : z.2.val ∈ P := ball_clearance_subset P _ (mem_ball_self hzpos)
        have hzaxis := medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hzP hzcl
        apply Subtype.ext
        exact (huniq z.1).unique
          ⟨hzaxis, ball_subset_ball' (by simpa only [add_comm] using hzle)⟩
          (huniq z.1).exists.choose_spec
    exact heq ▸ hT
  have : CompactSpace A := isCompact_iff_compactSpace.mp hp.2.1.isCompact_closure
  have hg : Continuous g := by
    rw [continuous_iff_isClosed]
    intro S hS
    have hpre : g ⁻¹' S = Prod.fst '' (G ∩ Prod.snd ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x, g x), ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨⟨y, z⟩, ⟨hz, hzs⟩, rfl⟩
        change z = g y at hz
        exact hz ▸ hzs
    rw [hpre]
    exact isClosedMap_fst_of_compactSpace _ (hGc.inter (hS.preimage continuous_snd))
  exact ⟨f, (continuous_subtype_val.comp hg).subtype_mk (fun x => (f x).property), hsub⟩
public noncomputable def JordanPolygon.medialAxisHomotopyEquiv {P : Set Plane} (hp : JordanPolygon P) :
    ContinuousMap.HomotopyEquiv P (medialAxis P) := by
  let f := hp.exists_continuous_medialProjection.choose
  have hf := hp.exists_continuous_medialProjection.choose_spec
  let g (x : medialAxis P) : P := ⟨x.val, x.property.1⟩
  have hproper := polygon_ne_univ hp
  have hfix (x : medialAxis P) : f (g x) = x := by
    apply Subtype.ext
    exact (medialAxis_ball_maximal hp.1 hproper x.property (hf.2 (g x))
      (ball_clearance_subset P (f (g x)).val)).1
  let H (z : unitInterval × P) : Plane := AffineMap.lineMap (f z.2).val z.2.val z.1.val
  have hH : Continuous H := by
    have hc : Continuous fun z : unitInterval × P => (f z.2).val :=
      continuous_subtype_val.comp (hf.1.comp continuous_snd)
    unfold H
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hHP (z : unitInterval × P) : H z ∈ P := by
    have hr : 0 < clearance P z.2.val := clearance_pos hp.1 hproper z.2.property
    have hbig := dist_add_le_of_ball_subset hr (hf.2 z.2)
    have hpos : 0 < clearance P (f z.2).val := hr.trans_le
      ((le_add_of_nonneg_left dist_nonneg).trans hbig)
    apply ball_clearance_subset P (f z.2).val
    apply (convex_ball _ _).segment_subset (mem_ball_self hpos) (hf.2 z.2 (mem_ball_self hr))
    exact lineMap_mem_segment ℝ _ _ z.1.property
  refine {
    toFun := ⟨f, hf.1⟩
    invFun := ⟨g, continuous_subtype_val.subtype_mk _⟩
    left_inv := ⟨{
      toFun := fun z => ⟨H z, hHP z⟩
      continuous_toFun := hH.subtype_mk hHP
      map_zero_left := fun x => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
      map_one_left := fun x => Subtype.ext (AffineMap.lineMap_apply_one _ _) }⟩
    right_inv := ?_ }
  have heq : (⟨f, hf.1⟩ : C(P, medialAxis P)).comp ⟨g, continuous_subtype_val.subtype_mk _⟩ =
      ContinuousMap.id (medialAxis P) := ContinuousMap.ext hfix
  exact heq.symm ▸ ContinuousMap.Homotopic.refl _
theorem JordanPolygon.isSimplyConnected_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    _root_.IsSimplyConnected (medialAxis P) :=
  hp.medialAxisHomotopyEquiv.simplyConnectedSpace_iff.mp (simplyConnected_of_registered hp.2.2.1)
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisNearProjection ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
theorem JordanPolygon.exists_nearArc_projection {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) :
    let S := sphere x (clearance P x) \ medialContacts P x
    ∃ (hproper : P ≠ univ) (f : S → overlappingMedialCenters P x),
      Continuous f ∧ (∀ z : S,
        z.val ∈ ball (f z).val (clearance P (f z).val) ∧
        overlapNearArc hp.1 hproper hx (f z) = connectedComponentIn S z.val) ∧
      ∀ (y : overlappingMedialCenters P x) (z : S), z.val ∈ ball y.val (clearance P y.val) →
        Joined y (f z) := by
  dsimp only
  let S := sphere x (clearance P x) \ medialContacts P x
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  have hr := clearance_pos hp.1 hproper hx.1
  have hSP : S ⊆ P := by
    intro z hz
    change z ∈ sphere x (clearance P x) \ medialContacts P x at hz
    rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr] at hz
    exact hz.2
  obtain ⟨g, hg, hcontain⟩ := hp.exists_continuous_medialProjection
  let f (z : S) : medialAxis P := g ⟨z.val, hSP z.property⟩
  have hf : Continuous f :=
    hg.comp (continuous_subtype_val.subtype_mk (fun z : S => hSP z.property))
  have hball (z : S) : z.val ∈ ball (f z).val (clearance P (f z).val) :=
    hcontain ⟨z.val, hSP z.property⟩ (mem_ball_self (clearance_pos hp.1 hproper (hSP z.property)))
  have hmem {y : Plane} (hy : y ∈ medialAxis P) (z : S)
      (hz : z.val ∈ ball y (clearance P y)) : y ∈ overlappingMedialCenters P x := by
    have hzx : dist x z.val = clearance P x :=
      (dist_comm _ _).trans (mem_sphere.mp z.property.1)
    refine ⟨hy, ?_, ?_⟩
    · intro he
      have h := mem_ball.mp (he.symm ▸ hz)
      exact h.not_ge (mem_sphere.mp z.property.1).ge
    · have h := dist_triangle x z.val y
      rw [hzx] at h
      exact h.trans_lt (add_lt_add_right (mem_ball.mp hz) _)
  let F (z : S) : overlappingMedialCenters P x := ⟨(f z).val, hmem (f z).property z (hball z)⟩
  refine ⟨hproper, F, (continuous_subtype_val.comp hf).subtype_mk _, ?_, ?_⟩
  · intro z
    refine ⟨hball z, ?_⟩
    have hy := (F z).property
    have huniq := existsUnique_nearArc_of_medialDisks_overlap hp.1 hproper hx hy.1 hy.2.1 hy.2.2
    exact huniq.unique (overlapNearArc_spec hp.1 hproper hx (F z))
      ⟨⟨z.val, z.property, rfl⟩, ⟨z.val, mem_connectedComponentIn z.property, hball z⟩⟩
  · intro y z hz
    let l : ℝ → Plane := AffineMap.lineMap y.val z.val
    have hd₀ (t : unitInterval) : dist (l t) y.val = t.val * dist y.val z.val := by
      change dist (AffineMap.lineMap y.val z.val (t.val : ℝ)) y.val = _
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    have hd₁ (t : unitInterval) : dist (l t) z.val = (1 - t.val) * dist y.val z.val := by
      change dist (AffineMap.lineMap y.val z.val (t.val : ℝ)) z.val = _
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    have hdist : dist y.val z.val < clearance P y.val := by rw [dist_comm]; exact mem_ball.mp hz
    have hin (t : unitInterval) : l t ∈ P := by
      apply ball_clearance_subset P y.val
      rw [mem_ball, hd₀]
      exact (mul_le_of_le_one_left dist_nonneg t.property.2).trans_lt hdist
    let p (t : unitInterval) : P := ⟨l t, hin t⟩
    have hc : Continuous p := ((lipschitzWith_lineMap (𝕜 := ℝ) y.val z.val).continuous.comp
      continuous_subtype_val).subtype_mk hin
    have hreach (t : unitInterval) : z.val ∈ ball (g (p t)).val (clearance P (g (p t)).val) := by
      apply hcontain (p t)
      have hd : clearance P y.val ≤ clearance P (l t) + dist y.val (l t) := infDist_le_infDist_add_dist
      rw [dist_comm y.val (l t), hd₀] at hd
      change dist z.val (l t) < clearance P (l t)
      rw [dist_comm, hd₁]
      linarith
    let path (t : unitInterval) : overlappingMedialCenters P x :=
      ⟨(g (p t)).val, hmem (g (p t)).property z (hreach t)⟩
    have hpath : Continuous path := (continuous_subtype_val.comp (hg.comp hc)).subtype_mk _
    refine ⟨⟨⟨path, hpath⟩, ?_, ?_⟩⟩
    · have hp₀ : p 0 = ⟨y.val, y.property.1.1⟩ := by apply Subtype.ext; simp [p, l]
      apply Subtype.ext
      change (g (p 0)).val = y.val
      have hg₀ := hcontain (p 0)
      rw [hp₀] at hg₀
      exact (medialAxis_ball_maximal hp.1 hproper y.property.1 hg₀ (ball_clearance_subset P _)).1
        |> (hp₀.symm ▸ ·)
    · have hp₁ : p 1 = ⟨z.val, hSP z.property⟩ := by apply Subtype.ext; simp [p, l]
      apply Subtype.ext
      change (g (p 1)).val = (g ⟨z.val, hSP z.property⟩).val
      rw [hp₁]
theorem JordanPolygon.connectedComponentIn_supportCircle_realized {P : Set Plane}
    (hp : JordanPolygon P) {x z : Plane} (hx : x ∈ medialAxis P)
    (hz : z ∈ sphere x (clearance P x) \ medialContacts P x) :
    ∃ (hproper : P ≠ univ) (y : overlappingMedialCenters P x),
      overlapNearArc hp.1 hproper hx y =
        connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) z := by
  obtain ⟨hproper, f, _, hf, _⟩ := hp.exists_nearArc_projection hx
  exact ⟨hproper, f ⟨z, hz⟩, (hf ⟨z, hz⟩).2⟩
theorem JordanPolygon.overlapNearArc_eq_iff_connectedComponent {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) :
    ∃ hproper : P ≠ univ, ∀ y₁ y₂ : overlappingMedialCenters P x,
      overlapNearArc hp.1 hproper hx y₁ = overlapNearArc hp.1 hproper hx y₂ ↔
        connectedComponent y₁ = connectedComponent y₂ := by
  let S := sphere x (clearance P x) \ medialContacts P x
  obtain ⟨hproper, f, hc, hf, hpath⟩ := hp.exists_nearArc_projection hx
  refine ⟨hproper, ?_⟩
  intro y₁ y₂
  let near := overlapNearArc hp.1 hproper hx
  have hl := isLocallyConstant_overlapNearArc hp.1 hproper hx
  constructor
  · intro he
    obtain ⟨⟨p, hpS, hpC⟩, z₁, hz₁, hz₁b⟩ := overlapNearArc_spec hp.1 hproper hx y₁
    obtain ⟨_, z₂, hz₂, hz₂b⟩ := overlapNearArc_spec hp.1 hproper hx y₂
    have hc₁ : z₁ ∈ connectedComponentIn S p := hpC ▸ hz₁
    have hc₂ : z₂ ∈ connectedComponentIn S p := hpC ▸ (he.symm ▸ hz₂)
    have hs₁ : z₁ ∈ S := connectedComponentIn_subset S p hc₁
    have hs₂ : z₂ ∈ S := connectedComponentIn_subset S p hc₂
    let a : S := ⟨z₁, hs₁⟩
    let b : S := ⟨z₂, hs₂⟩
    have hba : z₂ ∈ connectedComponentIn S z₁ := (connectedComponentIn_eq hc₁) ▸ hc₂
    rw [connectedComponentIn_eq_image hs₁] at hba
    obtain ⟨v, hv, hvz⟩ := hba
    have hvb : v = b := Subtype.ext hvz
    have hfb : f b ∈ connectedComponent (f a) :=
      hc.image_connectedComponent_subset a (mem_image_of_mem f (hvb ▸ hv))
    have ha' : f a ∈ connectedComponent y₁ := pathComponent_subset_component y₁ (hpath y₁ a hz₁b)
    have hb' : f b ∈ connectedComponent y₂ := pathComponent_subset_component y₂ (hpath y₂ b hz₂b)
    exact (connectedComponent_eq ha').trans ((connectedComponent_eq hfb).trans (connectedComponent_eq hb').symm)
  · intro he
    have hm : y₂ ∈ connectedComponent y₁ := he.symm ▸ mem_connectedComponent
    exact hl.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hm
end
end Mo510489
end

-- === MOD: Mo510489.MedialSpokes ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
public def medialSpokes (P : Set Plane) (x : Plane) : Set Plane :=
  ⋃ a ∈ medialContacts P x, segment ℝ x a
private theorem contact_notMem {P : Set Plane} (ho : IsOpen P) {y a : Plane}
    (ha : a ∈ medialContacts P y) : a ∉ P :=
  fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 h
theorem contact_and_mem_segment_of_ball_clearance_subset {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x y a : Plane} (hy : y ∈ P)
    (ha : a ∈ medialContacts P y) (hsub : ball y (clearance P y) ⊆ ball x (clearance P x)) :
    a ∈ medialContacts P x ∧ y ∈ segment ℝ x a := by
  have hR := (containing_ball_center_ray ho hproper hy ha hsub (ball_clearance_subset P x)).1
  have hya : dist y a = clearance P y := (dist_comm _ _).trans (mem_sphere.mp ha.2)
  have hle : clearance P x ≤ dist x a := infDist_le_dist_of_mem (contact_notMem ho ha)
  have he : dist x y + dist y a = dist x a := by
    apply le_antisymm
    · rwa [hya, ← hR]
    · exact dist_triangle _ _ _
  have haEq : dist a x = clearance P x := by rw [dist_comm a x, ← he, hya, hR]
  exact ⟨⟨ha.1, mem_sphere.mpr haEq⟩, mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp he)⟩
theorem ball_clearance_subset_of_mem_medialSpokes {P : Set Plane} (ho : IsOpen P)
    {x y : Plane} (hy : y ∈ medialSpokes P x) :
    ball y (clearance P y) ⊆ ball x (clearance P x) := by
  unfold medialSpokes at hy
  obtain ⟨a, ha, hseg⟩ := mem_iUnion₂.mp hy
  have he : dist x y + dist y a = dist x a := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hseg)
  have hxa : dist x a = clearance P x := (dist_comm _ _).trans (mem_sphere.mp ha.2)
  have hle : clearance P y ≤ dist y a := infDist_le_dist_of_mem (contact_notMem ho ha)
  apply ball_subset_ball'
  rw [dist_comm y x]
  linarith only [he, hxa, hle]
theorem medialProjection_val_eq_iff_mem_medialSpokes {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x : Plane} (hx : x ∈ medialAxis P)
    {f : P → medialAxis P}
    (hf : ∀ p : P, ball p.val (clearance P p.val) ⊆ ball (f p).val (clearance P (f p).val))
    (huniq : ∀ p : P, ∃! c, c ∈ medialAxis P ∧ ball p.val (clearance P p.val) ⊆ ball c (clearance P c))
    (y : P) : (f y).val = x ↔ y.val ∈ medialSpokes P x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := medialContacts_nonempty hproper y.property
    have hsub := hf y
    rw [h] at hsub
    obtain ⟨ha', hy⟩ := contact_and_mem_segment_of_ball_clearance_subset ho hproper y.property ha hsub
    exact mem_iUnion₂.mpr ⟨a, ha', hy⟩
  · intro hy
    exact (huniq y).unique ⟨(f y).property, hf y⟩ ⟨hx, ball_clearance_subset_of_mem_medialSpokes ho hy⟩
private theorem ball_subset_along_projection_segment {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {y c z : Plane} (hy : y ∈ P)
    (hsub : ball y (clearance P y) ⊆ ball c (clearance P c))
    (hz : z ∈ segment ℝ c y) :
    z ∈ P ∧ ball z (clearance P z) ⊆ ball c (clearance P c) := by
  have hr := clearance_pos ho hproper hy
  have hbig := dist_add_le_of_ball_subset hr hsub
  have hp : 0 < clearance P c := hr.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hbig)
  have hzP : z ∈ P := ball_clearance_subset P _
    ((convex_ball _ _).segment_subset (mem_ball_self hp) (hsub (mem_ball_self hr)) hz)
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hy
  obtain ⟨hac, hyc⟩ := contact_and_mem_segment_of_ball_clearance_subset ho hproper hy ha hsub
  have hza : z ∈ segment ℝ c a :=
    (convex_segment c a).segment_subset (left_mem_segment ℝ _ _) hyc hz
  exact ⟨hzP, ball_clearance_subset_of_mem_medialSpokes ho (mem_iUnion₂.mpr ⟨a, hac, hza⟩)⟩
theorem JordanPolygon.segment_medialProjection_subset_spokeComplement {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P)
    {f : P → medialAxis P}
    (hf : ∀ p : P, ball p.val (clearance P p.val) ⊆ ball (f p).val (clearance P (f p).val))
    (y : P) (hy : y.val ∉ medialSpokes P x) :
    segment ℝ (f y).val y.val ⊆ P \ medialSpokes P x := by
  have hproper : P ≠ univ := fun h =>
    hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  obtain ⟨m, a, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have huniq (p : P) :=
    existsUnique_medialDisk_extension_of_indexed_frontier hp.1 hproper hp.2.1 hF p.property
  intro z hz
  obtain ⟨hzP, hzB⟩ := ball_subset_along_projection_segment hp.1 hproper y.property (hf y) hz
  refine ⟨hzP, fun h => hy ?_⟩
  apply (medialProjection_val_eq_iff_mem_medialSpokes hp.1 hproper hx hf huniq y).mp
  exact (huniq ⟨z, hzP⟩).unique ⟨(f y).property, hzB⟩
    ⟨hx, ball_clearance_subset_of_mem_medialSpokes hp.1 h⟩
theorem JordanPolygon.medialSpokeComplementHomotopyEquiv {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(P \ medialSpokes P x) ↥(medialAxis P \ {x})) := by
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hp' : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  obtain ⟨m, a, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  let f := hp.exists_continuous_medialProjection.choose
  have hf := hp.exists_continuous_medialProjection.choose_spec
  have huniq (p : P) :=
    existsUnique_medialDisk_extension_of_indexed_frontier hp.1 hp' hp.2.1 hF p.property
  have hfib (p : P) : (f p).val = x ↔ p.val ∈ medialSpokes P x :=
    medialProjection_val_eq_iff_mem_medialSpokes hp.1 hp' hx hf.2 huniq p
  let incl (p : W) : P := ⟨p.val, p.property.1⟩
  let F (p : W) : M := ⟨(f (incl p)).val, (f (incl p)).property, fun h => p.property.2 ((hfib (incl p)).mp h)⟩
  have hW {y : Plane} (hy : y ∈ M) : y ∈ W := by
    refine ⟨hy.1.1, fun h => hy.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hp' hy.1 (ball_clearance_subset_of_mem_medialSpokes hp.1 h)
      (ball_clearance_subset P x)).1.symm
  let G (p : M) : W := ⟨p.val, hW p.property⟩
  have hFcont : Continuous F := (continuous_subtype_val.comp (hf.1.comp
    (continuous_subtype_val.subtype_mk (fun p : W => p.property.1)))).subtype_mk _
  have hGcont : Continuous G := continuous_subtype_val.subtype_mk _
  let H (z : unitInterval × W) : Plane := AffineMap.lineMap (F z.2).val z.2.val z.1.val
  have hH : Continuous H := by
    have hc : Continuous fun z : unitInterval × W => (F z.2).val :=
      continuous_subtype_val.comp (hFcont.comp continuous_snd)
    unfold H
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hHW (z : unitInterval × W) : H z ∈ W := by
    let y := incl z.2
    have h := ball_subset_along_projection_segment hp.1 hp' y.property (hf.2 y)
      (lineMap_mem_segment ℝ (f y).val y.val z.1.property)
    change H z ∈ P ∧ ball (H z) (clearance P (H z)) ⊆ ball (f y).val (clearance P (f y).val) at h
    refine ⟨h.1, ?_⟩
    intro hsp
    have he : (f y).val = x := (huniq ⟨H z, h.1⟩).unique
      ⟨(f y).property, h.2⟩ ⟨hx, ball_clearance_subset_of_mem_medialSpokes hp.1 hsp⟩
    exact (F z.2).property.2 he
  refine ⟨{
    toFun := ⟨F, hFcont⟩
    invFun := ⟨G, hGcont⟩
    left_inv := ⟨{
      toFun := fun z => ⟨H z, hHW z⟩
      continuous_toFun := hH.subtype_mk hHW
      map_zero_left := fun p => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
      map_one_left := fun p => Subtype.ext (AffineMap.lineMap_apply_one _ _) }⟩
    right_inv := ?_ }⟩
  have he : (⟨F, hFcont⟩ : C(W, M)).comp ⟨G, hGcont⟩ = ContinuousMap.id M := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    exact (medialAxis_ball_maximal hp.1 hp' p.property.1 (hf.2 (incl (G p)))
      (ball_clearance_subset P (F (G p)).val)).1
  exact he.symm ▸ ContinuousMap.Homotopic.refl _
end
end Mo510489
end

-- === MOD: Mo510489.SpokeSeparation ===
section
namespace Mo510489
open Set Metric Complex
open scoped Topology
open OMA.S_mo_510489
noncomputable section
private def spokeLog (x a : ℂ) (L : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.log ((z - x) / (z - a)) + L z
private theorem continuousOn_spokeLog {U : Set ℂ} {x a : ℂ} {L : ℂ → ℂ}
    (hL : ContinuousOn L U) (ha : a ∉ U) :
    ContinuousOn (spokeLog x a L) (U \ segment ℝ x a) := by
  unfold spokeLog
  apply ContinuousOn.add _ (hL.mono sdiff_subset)
  apply ContinuousOn.clog
  · exact (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn
      (fun z hz => sub_ne_zero.mpr (fun he => ha (he ▸ hz.1)))
  · intro z hz
    have h := edgeQuotient_mem_slitPlane (p := z) (a := a) (b := x) (t := 1)
      (by rw [segment_symm]; exact hz.2) ⟨zero_le_one, le_rfl⟩
    rw [AffineMap.lineMap_apply_one,
      show (x - z) / (a - z) = (z - x) / (z - a) from by
        rw [show x - z = -(z - x) by ring, show a - z = -(z - a) by ring, neg_div_neg_eq]] at h
    exact h
private theorem exp_spokeLog {U : Set ℂ} {x a : ℂ} {L : ℂ → ℂ} (ha : a ∉ U)
    (hL : ∀ z ∈ U, Complex.exp (L z) = z - a) {z : ℂ} (hz : z ∈ U \ segment ℝ x a) :
    Complex.exp (spokeLog x a L z) = z - x := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun he => ha (he ▸ hz.1))
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr (fun he => hz.2 (he.symm ▸ left_mem_segment ℝ x a))
  rw [spokeLog, Complex.exp_add, Complex.exp_log (div_ne_zero hzx hza), hL z hz.1, div_mul_cancel₀ _ hza]
private theorem abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  exact abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz),
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩
private theorem log_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log z + Complex.log w = Complex.log (z * w) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hm : w ≠ 0 := by intro h; simp [h] at hw
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos hz)
  have h' := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos hw)
  have he : Complex.exp (Complex.log z + Complex.log w) = z * w := by
    rw [Complex.exp_add, Complex.exp_log hn, Complex.exp_log hm]
  rw [← he, Complex.log_exp]
  · rw [Complex.add_im, Complex.log_im, Complex.log_im]
    linarith [h.1, h'.1]
  · rw [Complex.add_im, Complex.log_im, Complex.log_im]
    linarith [h.2, h'.2]
public def contactAngle (x a z : ℂ) : ℝ :=
  Complex.arg ((z - x) / (x - a))
private theorem circle_contact_ratios_re_pos {x a z : ℂ} {r : ℝ}
    (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) (hne : z ≠ a) :
    0 < ((z - x) / (z - a)).re ∧ 0 < ((z - a) / (x - a)).re := by
  let u := z - x
  let v := a - x
  have he : ‖u‖ = ‖v‖ := by
    change ‖z - x‖ = ‖a - x‖
    rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hz, mem_sphere.mp ha]
  have hne' : u ≠ v := fun h => hne (by dsimp [u, v] at h; linear_combination h)
  have hv : v ≠ 0 := by
    intro h
    have hu := norm_eq_zero.mp (he.trans (norm_eq_zero.mpr h))
    exact hne' (hu.trans h.symm)
  have huv : u - v ≠ 0 := sub_ne_zero.mpr hne'
  have h₁ : (u / (u - v)).re = 1 / 2 := by
    have hn := (Complex.normSq_pos.mpr huv).ne'
    rw [Complex.div_re, ← add_div, div_eq_iff hn]
    have hsq := congrArg (fun s : ℝ => s ^ 2) he
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq ⊢
    nlinarith only [hsq]
  have h₂ : (u / v).re < 1 := by
    have hnorm : ‖u / v‖ = 1 := by rw [norm_div, he, div_self (norm_ne_zero_iff.mpr hv)]
    have hone : u / v ≠ 1 := fun h => hne' ((div_eq_iff hv).mp h |>.trans (one_mul v))
    refine lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq hnorm) ?_
    intro heq
    apply hone
    have him := Complex.sq_norm_sub_sq_re (u / v)
    rw [hnorm, heq] at him
    have hzero : (u / v).im = 0 := by nlinarith
    exact Complex.ext heq hzero
  have hsub : z - a = u - v := by dsimp [u, v]; ring
  have hneg : x - a = -v := by dsimp [v]; ring
  rw [hsub, hneg]
  have hcalc : (u - v) / -v = 1 - u / v := by field_simp [hv]; ring
  rw [h₁, hcalc, Complex.sub_re, Complex.one_re]
  exact ⟨by norm_num, sub_pos.mpr h₂⟩
private theorem spokeLog_im_on_circle {U : Set ℂ} {x a z : ℂ} {r : ℝ} {L : ℂ → ℂ}
    (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) (hne : z ≠ a)
    (hseg : segment ℝ x z ⊆ U) (hL : ContinuousOn L U)
    (hexp : ∀ w ∈ U, Complex.exp (L w) = w - a) :
    (spokeLog x a L z).im = contactAngle x a z + (L x).im := by
  have hamiss : a ∉ U := by
    intro h
    exact Complex.exp_ne_zero (L a) (by rw [hexp a h, sub_self])
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hne
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (fun h => hamiss (h ▸ hseg (left_mem_segment ℝ _ _)))
  have hinc := edgeLog_eq_sub_of_continuous_log hL hexp hamiss hseg
  have heq : L z = Complex.log ((z - a) / (x - a)) + L x := by
    unfold edgeLog at hinc
    exact eq_add_of_sub_eq hinc.symm
  obtain ⟨h₁, h₂⟩ := circle_contact_ratios_re_pos ha hz hne
  have hp : ((z - x) / (z - a)) * ((z - a) / (x - a)) = (z - x) / (x - a) := by
    field_simp [hza, hxa]
  rw [spokeLog, heq, ← add_assoc, log_mul_of_re_pos h₁ h₂, hp, Complex.add_im, Complex.log_im]
  rfl
private theorem spokeLog_sub_eq_of_preconnected {U T : Set ℂ} {x a b p q : ℂ}
    {L M : ℂ → ℂ} (hT : IsPreconnected T)
    (hTa : T ⊆ U \ segment ℝ x a) (hTb : T ⊆ U \ segment ℝ x b)
    (ha : a ∉ U) (hb : b ∉ U) (hL : ContinuousOn L U) (hM : ContinuousOn M U)
    (heL : ∀ z ∈ U, Complex.exp (L z) = z - a)
    (heM : ∀ z ∈ U, Complex.exp (M z) = z - b) (hp : p ∈ T) (hq : q ∈ T) :
    spokeLog x a L q - spokeLog x b M q = spokeLog x a L p - spokeLog x b M p := by
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  let lift (z : T) := spokeLog x a L z.val - spokeLog x b M z.val
  let exp (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hc : Continuous lift :=
    (((continuousOn_spokeLog hL ha).mono hTa).sub
      ((continuousOn_spokeLog hM hb).mono hTb)).domRestrict
  have he (z : T) : Complex.exp (lift z) = 1 := by
    have hne : z.val - x ≠ 0 := sub_ne_zero.mpr
      (fun h => (hTa z.property).2 (h.symm ▸ left_mem_segment ℝ x a))
    dsimp only [lift]
    rw [Complex.exp_sub, exp_spokeLog ha heL (hTa z.property),
      exp_spokeLog hb heM (hTb z.property), div_self hne]
  have heq : exp ∘ lift = exp ∘ (fun _ : T => lift ⟨p, hp⟩) := by
    funext z
    exact Subtype.ext ((he z).trans (he ⟨p, hp⟩).symm)
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq ⟨p, hp⟩ rfl
  exact congrFun h ⟨q, hq⟩
public def anglePoint (x a : ℂ) (θ : ℝ) : ℂ :=
  x + (x - a) * Complex.exp ((θ : ℂ) * Complex.I)
theorem anglePoint_contactAngle {x a z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) :
    anglePoint x a (contactAngle x a z) = z := by
  have hxa : ‖x - a‖ = r := by rw [← dist_eq_norm, dist_comm, mem_sphere.mp ha]
  have hzx : ‖z - x‖ = r := by rw [← dist_eq_norm, mem_sphere.mp hz]
  have hn : x - a ≠ 0 := norm_ne_zero_iff.mp (hxa ▸ hr.ne')
  have hu : ‖(z - x) / (x - a)‖ = 1 := by rw [norm_div, hxa, hzx, div_self hr.ne']
  have he := Complex.norm_mul_exp_arg_mul_I ((z - x) / (x - a))
  rw [hu, Complex.ofReal_one, one_mul] at he
  rw [anglePoint, contactAngle, he, mul_comm (x - a), div_mul_cancel₀ _ hn]
  ring
theorem contactAngle_mem_Ioo {x a z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) (hne : z ≠ a) :
    contactAngle x a z ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
  intro he
  change contactAngle x a z = Real.pi at he
  have h := anglePoint_contactAngle hr ha hz
  rw [he, anglePoint, Complex.exp_pi_mul_I] at h
  exact hne (by linear_combination -h)
private theorem arg_exp_angle {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  have hi : (((θ : ℂ) * Complex.I)).im = θ := by simp [Complex.mul_im]
  have hl := Complex.log_exp (x := (θ : ℂ) * Complex.I) (by rw [hi]; exact hθ.1) (by
    rw [hi]; exact hθ.2.le)
  simpa only [Complex.log_im, hi] using congrArg Complex.im hl
private theorem anglePoint_mem_sphere {x a : ℂ} {r θ : ℝ} (ha : a ∈ sphere x r) :
    anglePoint x a θ ∈ sphere x r := by
  rw [mem_sphere, dist_eq_norm, anglePoint, add_sub_cancel_left, norm_mul,
    Complex.norm_exp, show (((θ : ℂ) * Complex.I)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one, ← dist_eq_norm, dist_comm, mem_sphere.mp ha]
private theorem contactAngle_anglePoint {x a : ℂ} {θ : ℝ} (hxa : x ≠ a)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) : contactAngle x a (anglePoint x a θ) = θ := by
  rw [contactAngle, anglePoint, add_sub_cancel_left, mul_comm (x - a),
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxa), arg_exp_angle hθ]
private theorem contactAngle_sub {x a b z : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hz : z ∈ sphere x r)
    (hba : b ≠ a) (hza : z ≠ a) :
    let θ := contactAngle x a z
    let β := contactAngle x a b
    (θ < β → θ - contactAngle x b z = β - Real.pi) ∧
      (β < θ → θ - contactAngle x b z = β + Real.pi) := by
  let θ := contactAngle x a z
  let β := contactAngle x a b
  change (θ < β → θ - contactAngle x b z = β - Real.pi) ∧
    (β < θ → θ - contactAngle x b z = β + Real.pi)
  have hθ := contactAngle_mem_Ioo hr ha hz hza
  have hβ := contactAngle_mem_Ioo hr ha hb hba
  change -Real.pi < θ ∧ θ < Real.pi at hθ
  change -Real.pi < β ∧ β < Real.pi at hβ
  have hxa : x - a ≠ 0 := by
    intro he
    have hd := mem_sphere.mp ha
    rw [← dist_comm, dist_eq_norm, he, norm_zero] at hd
    linarith
  have he : (z - x) / (x - b) = -Complex.exp (((θ - β : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [← anglePoint_contactAngle hr ha hz, ← anglePoint_contactAngle hr ha hb]
    change (anglePoint x a θ - x) / (x - anglePoint x a β) = _
    simp only [anglePoint, add_sub_cancel_left, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [Complex.ofReal_sub, sub_mul (↑θ : ℂ) (↑β : ℂ) I, Complex.exp_sub, div_neg]
    field_simp [hxa, Complex.exp_ne_zero]
  have hminus : Complex.exp ((-(Real.pi : ℂ)) * I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  constructor
  · intro h
    have hbound : θ - β + Real.pi ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1, hβ.2], by linarith⟩
    have he' : (z - x) / (x - b) = Complex.exp (((θ - β + Real.pi : ℝ) : ℂ) * I) := by
      rw [he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        mul_neg_one]
    rw [contactAngle, he', arg_exp_angle hbound]
    ring
  · intro h
    have hbound : θ - β - Real.pi ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith [hθ.2, hβ.1]⟩
    have he' : (z - x) / (x - b) = Complex.exp (((θ - β - Real.pi : ℝ) : ℂ) * I) := by
      rw [he, Complex.ofReal_sub (θ - β) Real.pi, sub_mul (↑(θ - β) : ℂ) (↑Real.pi : ℂ) I,
        sub_eq_add_neg (↑(θ - β) * I) (↑Real.pi * I), Complex.exp_add,
        ← neg_mul, hminus, mul_neg_one]
    rw [contactAngle, he', arg_exp_angle hbound]
    ring
private theorem segment_subset_of_ball_subset {U : Set ℂ} {x z : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : ball x r ⊆ U) (hz : z ∈ sphere x r) (hzU : z ∈ U) :
    segment ℝ x z ⊆ U := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · apply hball
    rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm,
      mem_sphere.mp hz]
    exact mul_lt_of_lt_one_left hr hlt
  · simpa using hzU
theorem circleGap_mem_connectedComponentIn_of_preconnected {U C T : Set ℂ}
    {x p q : ℂ} {r : ℝ} (hU : _root_.IsSimplyConnected U) (ho : IsOpen U) (hr : 0 < r)
    (hball : ball x r ⊆ U) (hC : C ⊆ sphere x r \ U) (hne : C.Nonempty)
    (hT : IsPreconnected T) (hsub : T ⊆ U \ ⋃ a ∈ C, segment ℝ x a)
    (hp : p ∈ T) (hq : q ∈ T) (hps : p ∈ sphere x r) (hqs : q ∈ sphere x r) :
    q ∈ connectedComponentIn (sphere x r \ C) p := by
  have hqU := (hsub hq).1
  have hqC : q ∉ C := fun h => (hC h).2 hqU
  obtain ⟨a, ha⟩ := hne
  have has := (hC ha).1
  have haU := (hC ha).2
  have hxa : x ≠ a := fun h => haU (h ▸ hball (mem_ball_self hr))
  obtain ⟨L, hL, heL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU ho
    (g := fun z : ℂ => z - a) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact haU (sub_eq_zero.mp he ▸ hz))
  have hsub' {a' : ℂ} (ha' : a' ∈ C) : T ⊆ U \ segment ℝ x a' :=
    fun z hz => ⟨(hsub hz).1, fun hz' => (hsub hz).2 (mem_iUnion₂.mpr ⟨a', ha', hz'⟩)⟩
  let θ := contactAngle x a p
  let φ := contactAngle x a q
  have hordered {p' q' : ℂ} (hp'T : p' ∈ T) (hq'T : q' ∈ T)
      (hp's : p' ∈ sphere x r) (hq's : q' ∈ sphere x r)
      (hle : contactAngle x a p' ≤ contactAngle x a q') :
      q' ∈ connectedComponentIn (sphere x r \ C) p' := by
    let θ' := contactAngle x a p'
    let φ' := contactAngle x a q'
    have hp'U := (hsub hp'T).1
    have hq'U := (hsub hq'T).1
    have hp'C : p' ∉ C := fun h => (hC h).2 hp'U
    have hq'C : q' ∉ C := fun h => (hC h).2 hq'U
    have hp'ne : p' ≠ a := fun h => hp'C (h.symm ▸ ha)
    have hq'ne : q' ≠ a := fun h => hq'C (h.symm ▸ ha)
    have hθ' := contactAngle_mem_Ioo hr has hp's hp'ne
    have hφ' := contactAngle_mem_Ioo hr has hq's hq'ne
    have hsθ : anglePoint x a θ' = p' := anglePoint_contactAngle hr has hp's
    have hsφ : anglePoint x a φ' = q' := anglePoint_contactAngle hr has hq's
    let S := anglePoint x a '' Icc θ' φ'
    have hS : IsPreconnected S := isPreconnected_Icc.image _ (by
      unfold anglePoint
      fun_prop)
    have hSsub : S ⊆ sphere x r \ C := by
      rintro z ⟨t, ht, rfl⟩
      refine ⟨anglePoint_mem_sphere has, ?_⟩
      intro hb
      let b := anglePoint x a t
      have hti : t ∈ Ioo (-Real.pi) Real.pi :=
        ⟨hθ'.1.trans_le ht.1, ht.2.trans_lt hφ'.2⟩
      have hβ : contactAngle x a b = t := contactAngle_anglePoint hxa hti
      have hba : b ≠ a := by
        intro he
        rw [he, contactAngle, show (a - x) / (x - a) = -1 by
          rw [show a - x = -(x - a) by ring, neg_div, div_self (sub_ne_zero.mpr hxa)],
          Complex.arg_neg_one] at hβ
        exact hti.2.ne hβ.symm
      have hltθ : θ' < t := lt_of_le_of_ne ht.1 (fun he => hp'C (by
        change anglePoint x a t ∈ C at hb
        rwa [← he, hsθ] at hb))
      have hltφ : t < φ' := lt_of_le_of_ne ht.2 (fun he => hq'C (by
        change anglePoint x a t ∈ C at hb
        rwa [he, hsφ] at hb))
      have hbs := (hC hb).1
      have hbU := (hC hb).2
      obtain ⟨M, hM, heM⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU ho
        (g := fun z : ℂ => z - b) (continuous_id.sub continuous_const).continuousOn (by
          rintro ⟨z, hz, he⟩
          apply hbU
          simpa only [sub_eq_zero.mp he] using hz)
      have hd := spokeLog_sub_eq_of_preconnected hT (hsub' ha) (hsub' hb)
        haU hbU hL hM heL heM hp'T hq'T
      have hi := congrArg Complex.im hd
      have hsegp := segment_subset_of_ball_subset hr hball hp's hp'U
      have hsegq := segment_subset_of_ball_subset hr hball hq's hq'U
      rw [Complex.sub_im, Complex.sub_im,
        spokeLog_im_on_circle has hq's hq'ne hsegq hL heL,
        spokeLog_im_on_circle hbs hq's (fun h => hq'C (h.symm ▸ hb)) hsegq hM heM,
        spokeLog_im_on_circle has hp's hp'ne hsegp hL heL,
        spokeLog_im_on_circle hbs hp's (fun h => hp'C (h.symm ▸ hb)) hsegp hM heM] at hi
      have hbefore := (contactAngle_sub hr has hbs hp's hba hp'ne).1 (by
        change θ' < contactAngle x a b
        rwa [hβ])
      have hafter := (contactAngle_sub hr has hbs hq's hba hq'ne).2 (by
        change contactAngle x a b < φ'
        rwa [hβ])
      linarith [Real.pi_pos]
    exact hS.subset_connectedComponentIn ⟨θ', left_mem_Icc.mpr hle, hsθ⟩ hSsub
      ⟨φ', right_mem_Icc.mpr hle, hsφ⟩
  rcases le_total θ φ with h | h
  · exact hordered hp hq hps hqs h
  · have hh := hordered hq hp hqs hps h
    rw [← connectedComponentIn_eq hh]
    exact mem_connectedComponentIn ⟨hqs, hqC⟩
theorem JordanPolygon.supportCircle_component_iff_spokeComplement {P : Set Plane}
    (hp : JordanPolygon P) {x p q : Plane} (hx : x ∈ medialAxis P)
    (hpS : p ∈ sphere x (clearance P x) \ medialContacts P x)
    (hqS : q ∈ sphere x (clearance P x) \ medialContacts P x) :
    q ∈ connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) p ↔
      q ∈ connectedComponentIn (P \ medialSpokes P x) p := by
  let r := clearance P x
  let C := medialContacts P x
  let S := sphere x r \ C
  let W := P \ medialSpokes P x
  have hproper : P ≠ univ := fun h =>
    hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  have hr := clearance_pos hp.1 hproper hx.1
  have hSW : S ⊆ W := by
    intro z hz
    have hzP : z ∈ P := by
      change z ∈ sphere x (clearance P x) \ medialContacts P x at hz
      rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr] at hz
      exact hz.2
    refine ⟨hzP, ?_⟩
    intro h
    obtain ⟨a, ha, hseg⟩ := mem_iUnion₂.mp h
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    have hati : dist a x = r := mem_sphere.mp ha.2
    have hdist := mem_sphere.mp hz.1
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm x a, hati] at hdist
    have h1 : t = 1 := (mul_left_inj' hr.ne').mp (by simpa using hdist)
    exact hz.2 (by simpa [h1] using ha)
  change q ∈ connectedComponentIn S p ↔ q ∈ connectedComponentIn W p
  refine ⟨fun h => connectedComponentIn_mono p hSW h, ?_⟩
  intro h
  let T := connectedComponentIn W p
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hpW := hSW hpS
  have hpT : p ∈ T := mem_connectedComponentIn hpW
  have hqT : q ∈ T := h
  have hT : T ⊆ W := connectedComponentIn_subset W p
  have hs (a b : Plane) : e '' segment ℝ a b = segment ℝ (e a) (e b) :=
    image_segment ℝ e.toLinearEquiv.toAffineEquiv.toAffineMap a b
  have hC : e '' C ⊆ sphere (e x) r \ e '' P := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sphere, e.isometry.dist_eq]
      exact mem_sphere.mp ha.2
    · rintro ⟨b, hb, he⟩
      exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha.1)
        (e.injective he ▸ hb)
  have hslit : e '' T ⊆ e '' P \ ⋃ a ∈ e '' C, segment ℝ (e x) a := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z, (hT hz).1, rfl⟩, ?_⟩
    rintro hsp
    obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := mem_iUnion₂.mp hsp
    rw [← hs] at hza
    obtain ⟨w, hw, he⟩ := hza
    exact (hT hz).2 (mem_iUnion₂.mpr ⟨a, ha, e.injective he ▸ hw⟩)
  have hgap := circleGap_mem_connectedComponentIn_of_preconnected
    ((e.toHomeomorph.isSimplyConnected_image (s := P)).mpr (simplyConnected_of_registered hp.2.2.1))
    (e.toHomeomorph.isOpenMap P hp.1) hr
    (by rw [← e.image_ball]; exact image_mono (ball_clearance_subset P x))
    hC ((medialContacts_nonempty hproper hx.1).image e)
    (isPreconnected_connectedComponentIn.image e e.continuous.continuousOn) hslit
    (mem_image_of_mem e hpT) (mem_image_of_mem e hqT)
    (by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp hpS.1)
    (by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp hqS.1)
  let K := connectedComponentIn (sphere (e x) r \ e '' C) (e p)
  have hKS : e.symm '' K ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzs := connectedComponentIn_subset _ _ hz
    refine ⟨?_, ?_⟩
    · rw [mem_sphere, ← e.isometry.dist_eq, e.apply_symm_apply]
      exact mem_sphere.mp hzs.1
    · intro hzC
      exact hzs.2 ⟨e.symm z, hzC, e.apply_symm_apply z⟩
  have hpK : e p ∈ K := mem_connectedComponentIn
    ⟨by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp hpS.1,
      fun ⟨a, ha, he⟩ => hpS.2 (e.injective he ▸ ha)⟩
  have hcomp : IsPreconnected (e.symm '' K) :=
    isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
  exact hcomp.subset_connectedComponentIn ⟨e p, hpK, e.symm_apply_apply p⟩ hKS
    ⟨e q, hgap, e.symm_apply_apply q⟩
theorem JordanPolygon.overlapNearArc_realized_in_spokeComponent {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : overlappingMedialCenters P x) :
    let S := sphere x (clearance P x) \ medialContacts P x
    let W := P \ medialSpokes P x
    ∃ z ∈ S, overlapNearArc hp.1 hproper hx y = connectedComponentIn S z ∧
      z ∈ connectedComponentIn W y.val := by
  let S := sphere x (clearance P x) \ medialContacts P x
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hMW : M ⊆ W := by
    intro y hy
    refine ⟨hy.1.1, fun h => hy.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hy.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  have hM (z : overlappingMedialCenters P x) : z.val ∈ M :=
    ⟨z.property.1, z.property.2.1.symm⟩
  obtain ⟨_, f, _, _, hf⟩ := hp.exists_nearArc_projection hx
  obtain ⟨g, _, hg⟩ := hp.exists_continuous_medialProjection
  have hr := clearance_pos hp.1 hproper hx.1
  obtain ⟨⟨p, hpS, he⟩, z, hzy, hzb⟩ := overlapNearArc_spec hp.1 hproper hx y
  have hzS : z ∈ S := connectedComponentIn_subset _ _ (he ▸ hzy)
  have hze := he.trans (connectedComponentIn_eq (he ▸ hzy))
  have hzP : z ∈ P := by
    change z ∈ sphere x (clearance P x) \ medialContacts P x at hzS
    rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr] at hzS
    exact hzS.2
  let pz : P := ⟨z, hzP⟩
  have hzb' : z ∈ ball (g pz).val (clearance P (g pz).val) :=
    hg pz (mem_ball_self (clearance_pos hp.1 hproper hzP))
  have hzx : dist x z = clearance P x := (dist_comm _ _).trans (mem_sphere.mp hzS.1)
  have hgx : x ≠ (g pz).val := by
    intro heq
    rw [← heq, mem_ball, dist_comm, hzx] at hzb'
    exact (lt_irrefl _) hzb'
  have hgd : dist x (g pz).val < clearance P x + clearance P (g pz).val :=
    (dist_triangle x z (g pz).val).trans_lt
      (by rw [hzx]; exact add_lt_add_right (mem_ball.mp hzb') _)
  let gz : overlappingMedialCenters P x := ⟨(g pz).val, (g pz).property, hgx, hgd⟩
  have hj : Joined y gz := (hf y ⟨z, hzS⟩ hzb).trans (hf gz ⟨z, hzS⟩ hzb').symm
  let γ : Path y gz := hj.somePath
  let A := range (fun t => (γ t).val)
  have hA : IsPreconnected A := isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  have hAW : A ⊆ W := by
    rintro _ ⟨t, rfl⟩
    exact hMW (hM (γ t))
  have hyA : y.val ∈ A := ⟨0, congrArg Subtype.val γ.source⟩
  have hgA : (g pz).val ∈ A := ⟨1, congrArg Subtype.val γ.target⟩
  have hzsp : z ∉ medialSpokes P x := by
    intro hsp
    have hzx' := ball_clearance_subset_of_mem_medialSpokes hp.1 hsp
      (mem_ball_self (clearance_pos hp.1 hproper hzP))
    exact (mem_ball.mp hzx').not_ge (mem_sphere.mp hzS.1).ge
  let B := segment ℝ (g pz).val z
  have hBW : B ⊆ W := hp.segment_medialProjection_subset_spokeComplement hx hg pz hzsp
  have hAB : IsPreconnected (A ∪ B) := hA.union (g pz).val hgA
    (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  exact ⟨z, hzS, hze, hAB.subset_connectedComponentIn (Or.inl hyA)
    (union_subset hAW hBW) (Or.inr (right_mem_segment ℝ _ _))⟩
theorem JordanPolygon.overlapNearArc_eq_iff_puncturedMedialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y₁ y₂ : overlappingMedialCenters P x) :
    overlapNearArc hp.1 hproper hx y₁ = overlapNearArc hp.1 hproper hx y₂ ↔
      y₂.val ∈ connectedComponentIn (medialAxis P \ {x}) y₁.val := by
  let S := sphere x (clearance P x) \ medialContacts P x
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hMW : M ⊆ W := by
    intro y hy
    refine ⟨hy.1.1, fun h => hy.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hy.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  have hM (y : overlappingMedialCenters P x) : y.val ∈ M :=
    ⟨y.property.1, y.property.2.1.symm⟩
  constructor
  · intro hn
    obtain ⟨_, hcomp⟩ := hp.overlapNearArc_eq_iff_connectedComponent hx
    have he := (hcomp y₁ y₂).mp hn
    have hs : Subtype.val '' (univ : Set (overlappingMedialCenters P x)) ⊆ M := by
      rintro _ ⟨y, _, rfl⟩
      exact hM y
    refine (isPreconnected_connectedComponent.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨y₁, mem_connectedComponent, rfl⟩ ?_ ⟨y₂, he ▸ mem_connectedComponent, rfl⟩
    exact (image_mono (subset_univ _)).trans hs
  · intro h
    obtain ⟨p, hpS, he₁, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper y₁
    obtain ⟨q, hqS, he₂, hqW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper y₂
    have hW := connectedComponentIn_mono y₁.val hMW h
    have hqp : q ∈ connectedComponentIn W p := by
      rw [← connectedComponentIn_eq hpW, connectedComponentIn_eq hW]
      exact hqW
    have hS := (hp.supportCircle_component_iff_spokeComplement hx hpS hqS).mpr hqp
    exact he₁.trans ((connectedComponentIn_eq hS).trans he₂.symm)
theorem JordanPolygon.existsUnique_nearArc_of_puncturedMedialPath {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    {f : ℝ → Plane} (hf : Continuous f) (hzero : f 0 = x)
    (hpath : MapsTo f (Ioc 0 1) (medialAxis P \ {x})) :
    ∃! C : Set Plane, ∃ y : overlappingMedialCenters P x,
      y.val ∈ connectedComponentIn (medialAxis P \ {x}) (f 1) ∧
      overlapNearArc hp.1 hproper hx y = C := by
  let r := clearance P x
  have hr := clearance_pos hp.1 hproper hx.1
  have ho : IsOpen {t : ℝ | dist x (f t) < r + clearance P (f t)} :=
    isOpen_lt (continuous_const.dist hf)
      (continuous_const.add ((continuous_infDist_pt Pᶜ).comp hf))
  have hzero' : (0 : ℝ) ∈ {t : ℝ | dist x (f t) < r + clearance P (f t)} := by
    change dist x (f 0) < r + clearance P (f 0)
    rw [hzero, dist_self]
    exact add_pos hr hr
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hzero')
  let t := min δ 1 / 2
  have htpos : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have htδ : t < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have ht1 : t ≤ 1 := (half_lt_self (lt_min hδ zero_lt_one)).le.trans (min_le_right _ _)
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨htpos, ht1⟩
  have htball : t ∈ ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_of_pos htpos] using htδ
  let y : overlappingMedialCenters P x :=
    ⟨f t, (hpath ht).1, (fun h => (hpath ht).2 h.symm), hd htball⟩
  have hy : y.val ∈ connectedComponentIn (medialAxis P \ {x}) (f 1) :=
    (isPreconnected_Ioc.image f hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f ⟨zero_lt_one, le_rfl⟩)
      (by rintro _ ⟨s, hs, rfl⟩; exact hpath hs) (mem_image_of_mem f ht)
  refine ⟨overlapNearArc hp.1 hproper hx y, ⟨y, hy, rfl⟩, ?_⟩
  rintro C ⟨z, hz, rfl⟩
  apply (hp.overlapNearArc_eq_iff_puncturedMedialComponent hx hproper z y).mpr
  rw [← connectedComponentIn_eq hz]
  exact hy
theorem isOpen_preimage_circleGap_component {U : Set ℂ} (ho : IsOpen U)
    {x a p : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ sphere x r) (haU : a ∉ U) :
    IsOpen ((Subtype.val : sphere x r → ℂ) ⁻¹' connectedComponentIn (sphere x r ∩ U) p) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hqU := (connectedComponentIn_subset _ _ hq).2
  have hqa : q.val ≠ a := fun h => haU (h ▸ hqU)
  have hxa : x - a ≠ 0 := by
    intro h
    have hd := mem_sphere.mp ha
    rw [dist_comm a x, dist_eq_norm, h, norm_zero] at hd
    exact hr.ne' hd.symm
  have hqx : q.val - x ≠ 0 := by
    intro h
    have hd := mem_sphere.mp q.property
    rw [dist_eq_norm, h, norm_zero] at hd
    exact hr.ne' hd.symm
  let θ := contactAngle x a q.val
  have hθ := contactAngle_mem_Ioo hr ha q.property hqa
  have hθq : anglePoint x a θ = q.val := anglePoint_contactAngle hr ha q.property
  have hc : Continuous (anglePoint x a) := by unfold anglePoint; fun_prop
  have hV : IsOpen (anglePoint x a ⁻¹' U) := ho.preimage hc
  have hθV : θ ∈ anglePoint x a ⁻¹' U := by
    change anglePoint x a θ ∈ U
    rwa [hθq]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hθV)
  let B := anglePoint x a '' ball θ ε
  have hB : IsPreconnected B :=
    (convex_ball _ _).isPreconnected.image _ hc.continuousOn
  have hBS : B ⊆ sphere x r ∩ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨anglePoint_mem_sphere ha, hsub ht⟩
  have hqB : q.val ∈ B := ⟨θ, mem_ball_self hε, hθq⟩
  have hca : ContinuousAt (contactAngle x a) q.val := by
    unfold contactAngle
    apply (Complex.continuousAt_arg _).comp
      (((continuous_id.sub continuous_const).div_const _).continuousAt)
    exact Complex.mem_slitPlane_iff_arg.mpr ⟨hθ.2.ne, div_ne_zero hqx hxa⟩
  have hnear : ∀ᶠ w : sphere x r in 𝓝 q, contactAngle x a w.val ∈ ball θ ε :=
    (hca.comp continuousAt_subtype_val) (isOpen_ball.mem_nhds (mem_ball_self hε))
  filter_upwards [hnear] with w hw
  change w.val ∈ connectedComponentIn (sphere x r ∩ U) p
  rw [connectedComponentIn_eq hq]
  exact hB.subset_connectedComponentIn hqB hBS
    ⟨contactAngle x a w.val, hw, anglePoint_contactAngle hr ha w.property⟩
theorem JordanPolygon.isCompact_supportCircle_sdiff_component {P : Set Plane}
    (hp : JordanPolygon P) {x p : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hpS : p ∈ sphere x (clearance P x) \ medialContacts P x) :
    IsCompact (sphere x (clearance P x) \
      connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) p) := by
  let r := clearance P x
  let e := Complex.orthonormalBasisOneI.repr.symm
  let S := sphere x r ∩ P
  let T := sphere (e x) r ∩ e '' P
  have hr := clearance_pos hp.1 hproper hx.1
  have hS : sphere x r \ medialContacts P x = S := (sphere_inter_eq_sdiff_medialContacts hp.1 hr).symm
  have hST : e '' S = T := by
    change e '' (sphere x r ∩ P) = T
    rw [image_inter e.injective, e.image_sphere]
  have he₁ : e '' connectedComponentIn S p ⊆ connectedComponentIn T (e p) := by
    rw [← hST]
    exact e.continuous.continuousOn.image_connectedComponentIn_subset (hS ▸ hpS)
  have he₂ : e.symm '' connectedComponentIn T (e p) ⊆ connectedComponentIn S p := by
    have hTS : e.symm '' T = S := by rw [← hST, ← image_comp]; simp
    have hep : e p ∈ T := hST ▸ mem_image_of_mem e (hS ▸ hpS)
    simpa only [hTS, e.symm_apply_apply] using
      e.symm.continuous.continuousOn.image_connectedComponentIn_subset hep
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx.1
  have haU : e a ∉ e '' P := by
    rintro ⟨b, hb, he⟩
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha.1 (e.injective he ▸ hb)
  have hopen := isOpen_preimage_circleGap_component (p := e p)
    (e.toHomeomorph.isOpenMap P hp.1) hr
    (by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp ha.2) haU
  let E (z : sphere x r) : sphere (e x) r :=
    ⟨e z.val, by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp z.property⟩
  have hE : Continuous E := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hopen' : IsOpen ((Subtype.val : sphere x r → Plane) ⁻¹' connectedComponentIn S p) := by
    convert hopen.preimage hE using 1
    ext z
    change z.val ∈ connectedComponentIn S p ↔ e z.val ∈ connectedComponentIn T (e p)
    exact ⟨fun h => he₁ (mem_image_of_mem e h),
      fun h => he₂ ⟨e z.val, h, e.symm_apply_apply _⟩⟩
  have := isCompact_iff_compactSpace.mp (isCompact_sphere x r)
  have hcompact := hopen'.isClosed_compl.isCompact.image
    (continuous_subtype_val : Continuous (Subtype.val : sphere x r → Plane))
  convert hcompact using 1
  rw [hS]
  ext z
  exact ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.property, hw⟩⟩
private theorem contactAngle_continuousOn_circle_sdiff {x a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) :
    ContinuousOn (contactAngle x a) (sphere x r \ {a}) := by
  have hne (z : ℂ) (hz : z ∈ sphere x r) : z - x ≠ 0 := by
    intro h
    have hd := mem_sphere.mp hz
    rw [dist_eq_norm, h, norm_zero] at hd
    exact hr.ne' hd.symm
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold contactAngle
  apply (Complex.continuousAt_arg _).comp
    (((continuous_id.sub continuous_const).div_const _).continuousAt)
  exact Complex.mem_slitPlane_iff_arg.mpr
    ⟨(contactAngle_mem_Ioo hr ha hz.1 hz.2).2.ne,
      div_ne_zero (hne z hz.1) (sub_ne_zero.mpr (sub_ne_zero.mp (hne a ha)).symm)⟩
private theorem anglePoint_pi (x a : ℂ) : anglePoint x a Real.pi = a := by
  rw [anglePoint, Complex.exp_pi_mul_I]
  ring
private theorem anglePoint_neg_pi (x a : ℂ) : anglePoint x a (-Real.pi) = a := by
  rw [anglePoint, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
    inv_neg, inv_one]
  ring
private theorem anglePoint_ne_anchor {x a : ℂ} (hxa : x ≠ a) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) : anglePoint x a t ≠ a := by
  intro h
  have he := contactAngle_anglePoint hxa ht
  rw [h, contactAngle, show (a - x) / (x - a) = -1 by
    rw [show a - x = -(x - a) by ring, neg_div, div_self (sub_ne_zero.mpr hxa)],
    Complex.arg_neg_one] at he
  exact ht.2.ne he.symm
private theorem circleGap_eq_anglePoint_image {C : Set ℂ} {x a b p : ℂ} {r : ℝ}
    (hr : 0 < r) (hC : C ⊆ sphere x r) (hfin : C.Finite)
    (ha : a ∈ C) (hb : b ∈ C) (hba : b ≠ a)
    (hp : p ∈ sphere x r \ C) :
    ∃ l u : ℝ, -Real.pi ≤ l ∧ l < u ∧ u ≤ Real.pi ∧ u - l < 2 * Real.pi ∧
      anglePoint x a l ∈ C ∧ anglePoint x a u ∈ C ∧
      connectedComponentIn (sphere x r \ C) p = anglePoint x a '' Ioo l u := by
  let θ := contactAngle x a p
  let D := contactAngle x a '' (C \ {a}) ∪ ({-Real.pi, Real.pi} : Set ℝ)
  have hθ := contactAngle_mem_Ioo hr (hC ha) hp.1 (fun h => hp.2 (h.symm ▸ ha))
  have hθD : θ ∉ D := by
    rintro (⟨z, hz, he⟩ | ht)
    · have hpz := anglePoint_contactAngle hr (hC ha) (hC hz.1)
      change contactAngle x a z = θ at he
      rw [he] at hpz
      have he' : p = z := (anglePoint_contactAngle hr (hC ha) hp.1).symm.trans hpz
      exact hp.2 (he'.symm ▸ hz.1)
    · rcases (show θ = -Real.pi ∨ θ = Real.pi from by simpa using ht) with h | h
      · exact hθ.1.ne h.symm
      · exact hθ.2.ne h
  have hD : D.Finite := ((hfin.subset sdiff_subset).image _).union (by simp)
  have hleft : -Real.pi ∈ D := Or.inr (by simp)
  have hright : Real.pi ∈ D := Or.inr (by simp)
  obtain ⟨l, hl⟩ := (hD.inter_of_left (Iic θ)).isCompact.exists_isGreatest
    ⟨-Real.pi, hleft, hθ.1.le⟩
  obtain ⟨u, hu⟩ := (hD.inter_of_left (Ici θ)).isCompact.exists_isLeast
    ⟨Real.pi, hright, hθ.2.le⟩
  have hlθ : l < θ := lt_of_le_of_ne hl.1.2 (fun h => hθD (h ▸ hl.1.1))
  have hθu : θ < u := lt_of_le_of_ne hu.1.2 (fun h => hθD (h.symm ▸ hu.1.1))
  have hlπ : -Real.pi ≤ l := hl.2 ⟨hleft, hθ.1.le⟩
  have huπ : u ≤ Real.pi := hu.2 ⟨hright, hθ.2.le⟩
  have hgap : Disjoint (Ioo l u) D := by
    rw [disjoint_left]
    intro t ht htD
    rcases le_total t θ with htθ | hθt
    · exact ht.1.not_ge (hl.2 ⟨htD, htθ⟩)
    · exact ht.2.not_ge (hu.2 ⟨htD, hθt⟩)
  have hwidth : u - l < 2 * Real.pi := by
    by_contra! hn
    have hle : l = -Real.pi := by linarith
    have hue : u = Real.pi := by linarith
    have hb' : contactAngle x a b ∈ Ioo l u := by
      rw [hle, hue]
      exact contactAngle_mem_Ioo hr (hC ha) (hC hb) hba
    exact disjoint_left.mp hgap hb' (Or.inl ⟨b, ⟨hb, hba⟩, rfl⟩)
  have hD_C : ∀ t ∈ D, anglePoint x a t ∈ C := by
    rintro t (⟨z, hz, rfl⟩ | ht)
    · rw [anglePoint_contactAngle hr (hC ha) (hC hz.1)]
      exact hz.1
    · rcases (show t = -Real.pi ∨ t = Real.pi from by simpa using ht) with rfl | rfl
      · rwa [anglePoint_neg_pi]
      · rwa [anglePoint_pi]
  refine ⟨l, u, hlπ, hlθ.trans hθu, huπ, hwidth, hD_C l hl.1.1, hD_C u hu.1.1, ?_⟩
  let K := connectedComponentIn (sphere x r \ C) p
  have hpK : p ∈ K := mem_connectedComponentIn hp
  have hKC : K ⊆ sphere x r \ C := connectedComponentIn_subset _ _
  have hKang : IsPreconnected (contactAngle x a '' K) :=
    isPreconnected_connectedComponentIn.image _
      ((contactAngle_continuousOn_circle_sdiff hr (hC ha)).mono
        (fun z hz => ⟨(hKC hz).1, fun h => (hKC hz).2 (h ▸ ha)⟩))
  have hKdis : Disjoint (contactAngle x a '' K) D := by
    rw [disjoint_left]
    rintro t ⟨z, hz, rfl⟩ ht
    have hc := hD_C _ ht
    rw [anglePoint_contactAngle hr (hC ha) (hKC hz).1] at hc
    exact (hKC hz).2 hc
  apply subset_antisymm
  · intro z hz
    have hz' : contactAngle x a z ∈ contactAngle x a '' K := mem_image_of_mem _ hz
    have hp' : θ ∈ contactAngle x a '' K := mem_image_of_mem _ hpK
    have hzθ : contactAngle x a z ∈ Ioo l u := by
      constructor
      · by_contra! h
        exact disjoint_left.mp hKdis (hKang.Icc_subset hz' hp' ⟨h, hlθ.le⟩) hl.1.1
      · by_contra! h
        exact disjoint_left.mp hKdis (hKang.Icc_subset hp' hz' ⟨hθu.le, h⟩) hu.1.1
    exact ⟨_, hzθ, anglePoint_contactAngle hr (hC ha) (hKC hz).1⟩
  · have hc : Continuous (anglePoint x a) := by unfold anglePoint; fun_prop
    apply (isPreconnected_Ioo.image _ hc.continuousOn).subset_connectedComponentIn
      ⟨θ, ⟨hlθ, hθu⟩, anglePoint_contactAngle hr (hC ha) hp.1⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨anglePoint_mem_sphere (hC ha), fun hz => ?_⟩
    have hxa : x ≠ a := by
      intro he
      have hd := mem_sphere.mp (hC ha)
      rw [he, dist_self] at hd
      exact hr.ne' hd.symm
    have htπ : t ∈ Ioo (-Real.pi) Real.pi := ⟨hlπ.trans_lt ht.1, ht.2.trans_le huπ⟩
    exact disjoint_left.mp hgap ht
      (Or.inl ⟨_, ⟨hz, anglePoint_ne_anchor hxa htπ⟩, contactAngle_anglePoint hxa htπ⟩)
public def supportCircleRotation (x m : ℂ) (t : ℝ) : ℂ := anglePoint x (x - (m - x)) t
theorem supportCircleRotation_apply (x m : ℂ) (t : ℝ) :
    supportCircleRotation x m t = x + (m - x) * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [supportCircleRotation, anglePoint, sub_sub_cancel]
theorem circleGap_exists_centered_rotation {C : Set ℂ} {x p : ℂ} {r : ℝ}
    (hr : 0 < r) (hC : C ⊆ sphere x r) (hfin : C.Finite)
    (htwo : ∃ a ∈ C, ∃ b ∈ C, b ≠ a) (hp : p ∈ sphere x r \ C) :
    ∃ m ∈ sphere x r, ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation x m
      connectedComponentIn (sphere x r \ C) p = f '' Ioo (-δ) δ ∧
      f (-δ) ∈ C ∧ f δ ∈ C ∧ f (-δ) ≠ f δ ∧ x - (m - x) ∉ f '' Icc (-δ) δ := by
  obtain ⟨a, ha, b, hb, hba⟩ := htwo
  obtain ⟨l, u, _, hlu, _, hwidth, hl, hu, he⟩ :=
    circleGap_eq_anglePoint_image hr hC hfin ha hb hba hp
  let s := (l + u) / 2
  let δ := (u - l) / 2
  let m := anglePoint x a s
  let f := supportCircleRotation x m
  have hm : m ∈ sphere x r := anglePoint_mem_sphere (hC ha)
  have hx : x ≠ m := by
    intro h
    have hd := mem_sphere.mp hm
    rw [← h, dist_self] at hd
    exact hr.ne' hd.symm
  have hδ : δ ∈ Ioo 0 Real.pi := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hf (t : ℝ) : f t = anglePoint x a (s + t) := by
    change supportCircleRotation x m t = _
    rw [supportCircleRotation_apply]
    simp only [m, anglePoint, add_sub_cancel_left, Complex.ofReal_add, add_mul,
      Complex.exp_add, mul_assoc]
  have hfl : f (-δ) = anglePoint x a l := by rw [hf, show s + -δ = l by dsimp [s, δ]; ring]
  have hfu : f δ = anglePoint x a u := by rw [hf, show s + δ = u by dsimp [s, δ]; ring]
  have hinj : InjOn f (Ioo (-Real.pi) Real.pi) := by
    intro t ht v hv heq
    have hxm : x ≠ x - (m - x) := by
      intro h
      apply hx
      linear_combination -h
    have he₁ := contactAngle_anglePoint hxm ht
    have he₂ := contactAngle_anglePoint hxm hv
    change anglePoint x (x - (m - x)) t = anglePoint x (x - (m - x)) v at heq
    exact he₁.symm.trans ((congrArg (contactAngle x (x - (m - x))) heq).trans he₂)
  have hneg : -δ ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_neg hδ.2, (neg_neg_of_pos hδ.1).trans Real.pi_pos⟩
  have hpos : δ ∈ Ioo (-Real.pi) Real.pi := ⟨(neg_lt_zero.mpr Real.pi_pos).trans hδ.1, hδ.2⟩
  have hlC : f (-δ) ∈ C := by rwa [hfl]
  have huC : f δ ∈ C := by rwa [hfu]
  refine ⟨m, hm, δ, hδ, ?_, hlC, huC, ?_, ?_⟩
  · rw [he]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - s, ⟨by dsimp [s, δ]; linarith [ht.1], by dsimp [s, δ]; linarith [ht.2]⟩,
        by change f (t - s) = _; rw [hf, show s + (t - s) = t by ring]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨s + t, ⟨by dsimp [s] at *; dsimp [δ] at ht; linarith [ht.1],
        by dsimp [s] at *; dsimp [δ] at ht; linarith [ht.2]⟩, (hf t).symm⟩
  · exact fun h => ((neg_neg_of_pos hδ.1).trans hδ.1).ne (hinj hneg hpos h)
  · rintro ⟨t, ht, hpole⟩
    apply anglePoint_ne_anchor (t := t) (x := x) (a := x - (m - x)) _ _ hpole
    · intro h
      apply hx
      linear_combination -h
    · exact ⟨hneg.1.trans_le ht.1, ht.2.trans_lt hpos.2⟩
theorem sphere_subset_closure_sdiff_finite {x : ℂ} {r : ℝ} {C : Set ℂ}
    (hr : 0 < r) (hC : C.Finite) : sphere x r ⊆ closure (sphere x r \ C) := by
  intro q hq
  let a := x - (q - x)
  let f := anglePoint x a
  have ha : a ∈ sphere x r := by
    change dist (x - (q - x)) x = r
    rw [dist_eq_norm, show x - (q - x) - x = -(q - x) by ring, norm_neg, ← dist_eq_norm]
    exact mem_sphere.mp hq
  have hxa : x ≠ a := by
    intro h
    have hd := mem_sphere.mp ha
    rw [← h, dist_self] at hd
    exact hr.ne' hd.symm
  have hf : Continuous f := by unfold f anglePoint; fun_prop
  have hf₀ : f 0 = q := by
    simp [f, anglePoint, a]
  rw [Metric.mem_closure_iff]
  intro ε hε
  let V := f ⁻¹' ball q ε
  have hV : IsOpen V := isOpen_ball.preimage hf
  have hzero : 0 ∈ V := by change f 0 ∈ ball q ε; rw [hf₀]; exact mem_ball_self hε
  obtain ⟨η, hη, hVη⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
  let J := Ioo 0 (min η Real.pi)
  have hJπ : J ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ h => ⟨(neg_lt_zero.mpr Real.pi_pos).trans h.1, h.2.trans_le (min_le_right _ _)⟩
  have hinj : InjOn f J := by
    intro t ht u hu h
    have h₁ := contactAngle_anglePoint hxa (hJπ ht)
    have h₂ := contactAngle_anglePoint hxa (hJπ hu)
    exact h₁.symm.trans ((congrArg (contactAngle x a) h).trans h₂)
  have hbad : (J ∩ f ⁻¹' C).Finite :=
    (hC.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)).of_finite_image (hinj.mono inter_subset_left)
  have hinf : J.Infinite := Ioo_infinite (lt_min hη Real.pi_pos)
  obtain ⟨t, ht, htbad⟩ := (hinf.sdiff hbad).nonempty
  have htV : t ∈ V := hVη (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left _ _))
  refine ⟨f t, ⟨anglePoint_mem_sphere ha, fun h => htbad ⟨ht, h⟩⟩, ?_⟩
  rw [dist_comm]
  exact mem_ball.mp htV
theorem circleFarArc_eq_anglePoint_image_of_two_contacts {x a b p : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hba : b ≠ a)
    (hp : p ∈ sphere x r \ ({a, b} : Set ℂ)) :
    let β := contactAngle x a b
    let θ := contactAngle x a p
    let f := anglePoint x a
    let F := sphere x r \ connectedComponentIn (sphere x r \ ({a, b} : Set ℂ)) p
    (θ < β → F = f '' Icc β Real.pi) ∧ (β < θ → F = f '' Icc (-Real.pi) β) := by
  let C : Set ℂ := {a, b}
  let S := sphere x r \ C
  let K := connectedComponentIn S p
  let β := contactAngle x a b
  let θ := contactAngle x a p
  let f := anglePoint x a
  have hβ : β ∈ Ioo (-Real.pi) Real.pi := contactAngle_mem_Ioo hr ha hb hba
  have hpa : p ≠ a := fun h => hp.2 (by simp [h])
  have hθ : θ ∈ Ioo (-Real.pi) Real.pi := contactAngle_mem_Ioo hr ha hp.1 hpa
  have hfb : f β = b := anglePoint_contactAngle hr ha hb
  have hfp : f θ = p := anglePoint_contactAngle hr ha hp.1
  have hxa : x ≠ a := by
    intro h
    have hd := mem_sphere.mp ha
    rw [h, dist_self] at hd
    exact hr.ne' hd.symm
  have hK : K ⊆ S := connectedComponentIn_subset _ _
  have hpc : θ ∈ contactAngle x a '' K := mem_image_of_mem _ (mem_connectedComponentIn hp)
  have hA : IsPreconnected (contactAngle x a '' K) :=
    isPreconnected_connectedComponentIn.image _
      ((contactAngle_continuousOn_circle_sdiff hr ha).mono (fun z hz =>
        ⟨(hK hz).1, fun h => (hK hz).2 (show z ∈ ({a, b} : Set ℂ) from
          Or.inl (mem_singleton_iff.mp h))⟩))
  have hβK : β ∉ contactAngle x a '' K := by
    rintro ⟨z, hz, h⟩
    have he := anglePoint_contactAngle hr ha (hK hz).1
    rw [h] at he
    exact (hK hz).2 (by rw [← he]; change f β ∈ C; rw [hfb]; simp [C])
  have hpre (J : Set ℝ) (hJ : J ⊆ Ioo (-Real.pi) Real.pi)
      (hnot : β ∉ J) : f '' J ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨anglePoint_mem_sphere ha, ?_⟩
    intro hm
    rcases (show f t = a ∨ f t = b by simpa [C] using hm) with he | he
    · exact anglePoint_ne_anchor hxa (hJ ht) he
    · have hh := contactAngle_anglePoint hxa (hJ ht)
      change contactAngle x a (f t) = t at hh
      rw [he] at hh
      exact hnot (by change contactAngle x a b ∈ J; rwa [hh])
  have hc : Continuous f := by unfold f anglePoint; fun_prop
  change (θ < β → sphere x r \ K = f '' Icc β Real.pi) ∧
    (β < θ → sphere x r \ K = f '' Icc (-Real.pi) β)
  constructor
  · intro hθβ
    have hKsign {z : ℂ} (hz : z ∈ K) : contactAngle x a z < β := by
      by_contra! h
      exact hβK (hA.Icc_subset hpc (mem_image_of_mem _ hz) ⟨hθβ.le, h⟩)
    have hnear : f '' Ioo (-Real.pi) β ⊆ K :=
      (isPreconnected_Ioo.image f hc.continuousOn).subset_connectedComponentIn
        ⟨θ, ⟨hθ.1, hθβ⟩, hfp⟩
        (hpre _ (fun _ ht => ⟨ht.1, ht.2.trans hβ.2⟩) (fun h => lt_irrefl β h.2))
    apply subset_antisymm
    · intro z hz
      by_cases hza : z = a
      · exact ⟨Real.pi, ⟨hβ.2.le, le_rfl⟩, (anglePoint_pi x a).trans hza.symm⟩
      · have hza' := contactAngle_mem_Ioo hr ha hz.1 hza
        have he := anglePoint_contactAngle hr ha hz.1
        have hge : β ≤ contactAngle x a z := le_of_not_gt fun h =>
          hz.2 (hnear ⟨_, ⟨hza'.1, h⟩, he⟩)
        exact ⟨_, ⟨hge, hza'.2.le⟩, he⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨anglePoint_mem_sphere ha, fun hk => ?_⟩
      rcases lt_or_eq_of_le ht.2 with h | rfl
      · have hs : t ∈ Ioo (-Real.pi) Real.pi := ⟨hβ.1.trans_le ht.1, h⟩
        exact (hKsign hk).not_ge ((contactAngle_anglePoint hxa hs).symm ▸ ht.1)
      · have hz := hK hk
        exact hz.2 (by change anglePoint x a Real.pi ∈ C; rw [anglePoint_pi]; simp [C])
  · intro hβθ
    have hKsign {z : ℂ} (hz : z ∈ K) : β < contactAngle x a z := by
      by_contra! h
      exact hβK (hA.Icc_subset (mem_image_of_mem _ hz) hpc ⟨h, hβθ.le⟩)
    have hnear : f '' Ioo β Real.pi ⊆ K :=
      (isPreconnected_Ioo.image f hc.continuousOn).subset_connectedComponentIn
        ⟨θ, ⟨hβθ, hθ.2⟩, hfp⟩
        (hpre _ (fun _ ht => ⟨hβ.1.trans ht.1, ht.2⟩) (fun h => lt_irrefl β h.1))
    apply subset_antisymm
    · intro z hz
      by_cases hza : z = a
      · exact ⟨-Real.pi, ⟨le_rfl, hβ.1.le⟩, (anglePoint_neg_pi x a).trans hza.symm⟩
      · have hza' := contactAngle_mem_Ioo hr ha hz.1 hza
        have he := anglePoint_contactAngle hr ha hz.1
        have hle : contactAngle x a z ≤ β := le_of_not_gt fun h =>
          hz.2 (hnear ⟨_, ⟨h, hza'.2⟩, he⟩)
        exact ⟨_, ⟨hza'.1.le, hle⟩, he⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨anglePoint_mem_sphere ha, fun hk => ?_⟩
      rcases lt_or_eq_of_le ht.1 with h | h
      · have hs : t ∈ Ioo (-Real.pi) Real.pi := ⟨h, ht.2.trans_lt hβ.2⟩
        exact (hKsign hk).not_ge ((contactAngle_anglePoint hxa hs).symm ▸ ht.2)
      · subst t
        have hz := hK hk
        exact hz.2 (by change anglePoint x a (-Real.pi) ∈ C; rw [anglePoint_neg_pi]; simp [C])
theorem continuousAt_contactAngle_triple {x a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hba : b ≠ a) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ => contactAngle p.1 p.2.1 p.2.2) (x, a, b) := by
  have hne {z : ℂ} (hz : z ∈ sphere x r) : z - x ≠ 0 := by
    intro he
    have hd := mem_sphere.mp hz
    rw [dist_eq_norm, he, norm_zero] at hd
    exact hr.ne' hd.symm
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hne ha)).symm
  have hs : (b - x) / (x - a) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨(contactAngle_mem_Ioo hr ha hb hba).2.ne, div_ne_zero (hne hb) hxa⟩
  have hc : ContinuousAt (fun p : ℂ × ℂ × ℂ => (p.2.2 - p.1) / (p.1 - p.2.1))
      (x, a, b) :=
    (continuous_snd.snd.sub continuous_fst).continuousAt.div
      (continuous_fst.sub continuous_snd.fst).continuousAt hxa
  have hh : ContinuousAt (Complex.arg ∘
      (fun p : ℂ × ℂ × ℂ => (p.2.2 - p.1) / (p.1 - p.2.1))) (x, a, b) :=
    (Complex.continuousAt_arg hs).comp_of_eq hc rfl
  exact hh
end
end Mo510489
end

-- === MOD: Mo510489.BishopNearArcSeparation ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem JordanPolygon.existsUnique_nearArc_of_medialCenter {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    ∃! C : Set Plane, ∃ z : overlappingMedialCenters P x,
      z.val ∈ connectedComponentIn (medialAxis P \ {x}) y ∧
      overlapNearArc hp.1 hproper hx z = C := by
  let := hp.isSimplyConnected_medialAxis.simplyConnectedSpace
  let a : medialAxis P := ⟨x, hx⟩
  let b : medialAxis P := ⟨y, hy.1⟩
  let γ : Path a b := PathConnectedSpace.somePath a b
  let η (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hη : Continuous η := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have hη₀ : η 0 = x := by
    dsimp only [η]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from projIcc_left _, γ.source]
  have hη₁ : η 1 = y := by
    dsimp only [η]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = 1 from projIcc_right _, γ.target]
  let T : Set ℝ := Icc 0 1 ∩ η ⁻¹' {x}
  have hc : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hη)
  obtain ⟨s, hs⟩ := hc.exists_isGreatest ⟨0, ⟨left_mem_Icc.mpr zero_le_one, hη₀⟩⟩
  have hs1 : s < 1 := lt_of_le_of_ne hs.1.1.2 (fun he => hy.2 (hη₁ ▸ (he ▸ hs.1.2)))
  let f (t : ℝ) := η (s + (1 - s) * t)
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = x := by simpa [f] using hs.1.2
  have hf₁ : f 1 = y := by
    change η (s + (1 - s) * 1) = y
    rw [show s + (1 - s) * 1 = 1 by ring, hη₁]
  have hpath : MapsTo f (Ioc 0 1) (medialAxis P \ {x}) := by
    intro t ht
    have hst : s < s + (1 - s) * t := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hs1) ht.1)
    have ht1 : s + (1 - s) * t ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr ht.2)]
    refine ⟨(γ (projIcc 0 1 zero_le_one _)).property, fun he => hst.not_ge (hs.2 ?_)⟩
    exact ⟨⟨hs.1.1.1.trans hst.le, ht1⟩, he⟩
  simpa only [hf₁] using hp.existsUnique_nearArc_of_puncturedMedialPath hx hproper hf hf₀ hpath
theorem medialSpokes_subset_closedBall (P : Set Plane) (x : Plane) :
    medialSpokes P x ⊆ closedBall x (clearance P x) := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
  exact (convex_closedBall _ _).segment_subset
    (mem_closedBall_self infDist_nonneg) (sphere_subset_closedBall ha.2) hza
private theorem mem_spokeComplement_of_clearance_le_dist {P : Set Plane} (ho : IsOpen P)
    {x z : Plane} (hz : z ∈ P) (hd : clearance P x ≤ dist z x) :
    z ∈ P \ medialSpokes P x := by
  refine ⟨hz, fun hs => ?_⟩
  have hball := ball_clearance_subset_of_mem_medialSpokes ho hs
  have hproper : P ≠ univ := by
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp hs
    intro h
    have hfront : a ∈ frontier P := ha.1
    simp [h] at hfront
  exact (mem_ball.mp (hball (mem_ball_self (clearance_pos ho hproper hz)))).not_ge hd
theorem first_supportCircle_hit_in_spokeComponent {P : Set Plane} (ho : IsOpen P)
    {x : Plane} (hr : 0 < clearance P x) {f : ℝ → Plane} (hf : Continuous f)
    (hP : MapsTo f (Icc 0 1) P) (h₀ : clearance P x ≤ dist (f 0) x) (h₁ : f 1 = x) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      f t ∈ sphere x (clearance P x) \ medialContacts P x ∧
      f t ∈ connectedComponentIn (P \ medialSpokes P x) (f 0) ∧
      ∀ s ∈ Ico 0 t, clearance P x < dist (f s) x := by
  let r := clearance P x
  let d (t : ℝ) := dist (f t) x
  have hd : Continuous d := hf.dist continuous_const
  have hd₁ : d 1 = 0 := by simp [d, h₁]
  let T : Set ℝ := Icc 0 1 ∩ d ⁻¹' {r}
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hd)
  have hne : T.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hd.continuousOn
      (show r ∈ Icc (d 1) (d 0) from ⟨by rw [hd₁]; exact hr.le, h₀⟩)
    exact ⟨t, ht, he⟩
  obtain ⟨t, ht⟩ := hT.exists_isLeast hne
  have hbefore : ∀ s ∈ Ico 0 t, r < d s := by
    intro s hs
    by_contra! hle
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hs.1 hd.continuousOn
      (show r ∈ Icc (d s) (d 0) from ⟨hle, h₀⟩)
    exact (hv.2.trans_lt hs.2).not_ge
      (ht.2 ⟨⟨hv.1, hv.2.trans (hs.2.le.trans ht.1.1.2)⟩, he⟩)
  have hsegment : f '' Icc 0 t ⊆ P \ medialSpokes P x := by
    rintro _ ⟨s, hs, rfl⟩
    apply mem_spokeComplement_of_clearance_le_dist ho (hP ⟨hs.1, hs.2.trans ht.1.1.2⟩)
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hbefore s ⟨hs.1, hlt⟩).le
    · exact heq.symm ▸ (show d t = r from ht.1.2).ge
  have htP := hP ht.1.1
  refine ⟨t, ht.1.1, ⟨mem_sphere.mpr ht.1.2, ?_⟩, ?_, hbefore⟩
  · intro h
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) h.1 htP
  · exact (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (left_mem_Icc.mpr ht.1.1.1)) hsegment
      (mem_image_of_mem f (right_mem_Icc.mpr ht.1.1.1))
theorem JordanPolygon.nearArc_separates_disjointMedialDisk {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hproper : P ≠ univ) (hy : y ∈ medialAxis P \ {x})
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y)))
    (z : overlappingMedialCenters P x)
    (hz : z.val ∈ connectedComponentIn (medialAxis P \ {x}) y)
    {f : ℝ → Plane} (hf : Continuous f) (hP : MapsTo f (Icc 0 1) P)
    (h₀ : f 0 ∈ ball y (clearance P y)) (h₁ : f 1 = x) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ overlapNearArc hp.1 hproper hx z ∧
      ∀ s ∈ Ico 0 t, clearance P x < dist (f s) x := by
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hMW : M ⊆ W := by
    intro w hw
    refine ⟨hw.1.1, fun h => hw.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hw.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  obtain ⟨p, hpS, he, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper z
  have hdist {w : Plane} (hw : w ∈ ball y (clearance P y)) : clearance P x ≤ dist w x :=
    le_of_not_gt fun h => disjoint_left.mp hdis (mem_ball.mpr h) hw
  have hball : ball y (clearance P y) ⊆ W := fun _ hw =>
    mem_spokeComplement_of_clearance_le_dist hp.1 (ball_clearance_subset P y hw) (hdist hw)
  have hstart : f 0 ∈ connectedComponentIn W y :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (clearance_pos hp.1 hproper hy.1.1)) hball h₀
  obtain ⟨t, ht, htS, htW, hbefore⟩ := first_supportCircle_hit_in_spokeComponent hp.1
    (clearance_pos hp.1 hproper hx.1) hf hP (hdist h₀) h₁
  have hzW := connectedComponentIn_mono y hMW hz
  have htcomp : f t ∈ connectedComponentIn W p := by
    rw [← connectedComponentIn_eq hpW, ← connectedComponentIn_eq hzW,
      connectedComponentIn_eq hstart]
    exact htW
  exact ⟨t, ht, he.symm ▸ (hp.supportCircle_component_iff_spokeComplement hx hpS htS).mpr htcomp,
    hbefore⟩
public def medialNearArc {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) : Set Plane :=
  Classical.choose (hp.existsUnique_nearArc_of_medialCenter hx hy hproper).exists
theorem medialNearArc_spec {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    ∃ z : overlappingMedialCenters P x,
      z.val ∈ connectedComponentIn (medialAxis P \ {x}) y ∧
      overlapNearArc hp.1 hproper hx z = medialNearArc hp hx hy hproper :=
  Classical.choose_spec (hp.existsUnique_nearArc_of_medialCenter hx hy hproper).exists
theorem medialNearArc_eq_overlapNearArc {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (z : overlappingMedialCenters P x)
    (hz : z.val ∈ medialAxis P \ {x}) :
    medialNearArc hp hx hz hproper = overlapNearArc hp.1 hproper hx z :=
  (hp.existsUnique_nearArc_of_medialCenter hx hz hproper).unique
    (medialNearArc_spec hp hx hz hproper) ⟨z, mem_connectedComponentIn hz, rfl⟩
theorem medialNearArc_first_hit_of_disjoint {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y)))
    {f : ℝ → Plane} (hf : Continuous f) (hP : MapsTo f (Icc 0 1) P)
    (h₀ : f 0 ∈ ball y (clearance P y)) (h₁ : f 1 = x) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ medialNearArc hp hx hy hproper ∧
      ∀ s ∈ Ico 0 t, clearance P x < dist (f s) x := by
  obtain ⟨z, hz, he⟩ := medialNearArc_spec hp hx hy hproper
  rw [← he]
  exact hp.nearArc_separates_disjointMedialDisk hx hproper hy hdis z hz hf hP h₀ h₁
theorem medialNearArc_eq_iff_puncturedMedialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y₁ y₂ : Plane} (hx : x ∈ medialAxis P)
    (hy₁ : y₁ ∈ medialAxis P \ {x}) (hy₂ : y₂ ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) :
    medialNearArc hp hx hy₁ hproper = medialNearArc hp hx hy₂ hproper ↔
      y₂ ∈ connectedComponentIn (medialAxis P \ {x}) y₁ := by
  obtain ⟨z₁, hz₁, he₁⟩ := medialNearArc_spec hp hx hy₁ hproper
  obtain ⟨z₂, hz₂, he₂⟩ := medialNearArc_spec hp hx hy₂ hproper
  rw [← he₁, ← he₂, hp.overlapNearArc_eq_iff_puncturedMedialComponent hx hproper]
  constructor
  · intro h
    rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq h, ← connectedComponentIn_eq hz₂]
    exact mem_connectedComponentIn hy₂
  · intro h
    rw [← connectedComponentIn_eq hz₁, connectedComponentIn_eq h]
    exact hz₂
public def medialFarArc {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) : Set Plane :=
  sphere x (clearance P x) \ medialNearArc hp hx hy hproper
theorem medialFarArc_compact_nonempty {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    IsCompact (medialFarArc hp hx hy hproper) ∧ (medialFarArc hp hx hy hproper).Nonempty := by
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨p, hpS, hpC⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  unfold medialFarArc
  rw [← he, hpC]
  refine ⟨hp.isCompact_supportCircle_sdiff_component hx hproper hpS, ?_⟩
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx.1
  exact ⟨a, ha.2, fun h => (connectedComponentIn_subset _ _ h).2 ha⟩
theorem exists_isMaxOn_bishopFarArcSine {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) {u q : ℂ} (hq : q ≠ u)
    (havoid : q ∉ Complex.orthonormalBasisOneI.repr.symm '' medialFarArc hp hx hy hproper) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ z ∈ medialFarArc hp hx hy hproper,
      IsMaxOn (fun w => bishopTangentSine u q (e w) (Complex.I * (e w - e x)))
        (medialFarArc hp hx hy hproper) z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F := medialFarArc hp hx hy hproper
  obtain ⟨hc, hne⟩ := medialFarArc_compact_nonempty hp hx hy hproper
  refine hc.exists_isMaxOn hne ?_
  have hdata : Continuous (fun w : Plane => (u, q, e w, Complex.I * (e w - e x))) :=
    continuous_const.prodMk (continuous_const.prodMk
      (e.continuous.prodMk (continuous_const.mul (e.continuous.sub continuous_const))))
  apply continuousOn_bishopTangentSine.comp hdata.continuousOn
  intro z hz
  refine ⟨hq, fun he => havoid ⟨z, hz, he⟩, mul_ne_zero Complex.I_ne_zero ?_⟩
  intro he
  have he' := e.injective (sub_eq_zero.mp he)
  have hd := mem_sphere.mp hz.1
  rw [he', dist_self] at hd
  exact (clearance_pos hp.1 hproper hx.1).ne' hd.symm
theorem mem_medialNearArc_of_disjoint_of_mem_closedBall {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y)))
    (hqP : q ∈ P) (hqS : q ∈ sphere x (clearance P x))
    (hqD : q ∈ closedBall y (clearance P y)) : q ∈ medialNearArc hp hx hy hproper := by
  let W := P \ medialSpokes P x
  have hrad := clearance_pos hp.1 hproper hy.1.1
  have hseg : segment ℝ y q ⊆ W := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hw : AffineMap.lineMap y q t ∈ ball y (clearance P y) := by
        rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hqD) ht.1).trans_lt
          (mul_lt_of_lt_one_left hrad hlt)
      exact mem_spokeComplement_of_clearance_le_dist hp.1 (ball_clearance_subset P y hw)
        (le_of_not_gt (fun h => disjoint_left.mp hdis (mem_ball.mpr h) hw))
    · rw [AffineMap.lineMap_apply_one]
      exact mem_spokeComplement_of_clearance_le_dist hp.1 hqP (mem_sphere.mp hqS).ge
  have hqW : q ∈ connectedComponentIn W y :=
    (convex_segment _ _).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
  obtain ⟨z, hz, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨p, hpS, hpA, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper z
  have hMW : medialAxis P \ {x} ⊆ W := by
    intro w hw
    refine ⟨hw.1.1, fun h => hw.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hw.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  have hzW := connectedComponentIn_mono y hMW hz
  have hqp : q ∈ connectedComponentIn W p := by
    rw [← connectedComponentIn_eq hpW, ← connectedComponentIn_eq hzW]
    exact hqW
  have hqS' : q ∈ sphere x (clearance P x) \ medialContacts P x :=
    ⟨hqS, fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 hqP⟩
  rw [← he, hpA]
  exact (hp.supportCircle_component_iff_spokeComplement hx hpS hqS').mpr hqp
theorem mem_medialNearArc_of_mem_closedBall {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hqP : q ∈ P) (hqS : q ∈ sphere x (clearance P x))
    (hqD : q ∈ closedBall y (clearance P y)) : q ∈ medialNearArc hp hx hy hproper := by
  have hr := clearance_pos hp.1 hproper hx.1
  have hs := clearance_pos hp.1 hproper hy.1.1
  rcases lt_or_ge (dist x y) (clearance P x + clearance P y) with hxy | hxy
  · have hne : x ≠ y := fun h => hy.2 h.symm
    let z : overlappingMedialCenters P x := ⟨y, hy.1, hne, hxy⟩
    rw [medialNearArc_eq_overlapNearArc hp hx hproper z hy]
    obtain ⟨⟨p, hpS, he⟩, w, hwN, hwD⟩ := overlapNearArc_spec hp.1 hproper hx z
    rw [he] at hwN ⊢
    let A := sphere x (clearance P x) ∩ ball y (clearance P y)
    let S := sphere x (clearance P x) \ medialContacts P x
    obtain ⟨h₃, h₂⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx hy.1 hne
    have hA : IsPreconnected A :=
      (isPathConnected_sphere_inter_ball hr hs hne hxy h₂ h₃).isConnected.isPreconnected
    have hcl : q ∈ closure A := by
      change q ∈ closure (sphere x (clearance P x) ∩ ball y (clearance P y))
      rw [closure_sphere_inter_ball hr hs hne hxy h₂ h₃]
      exact ⟨hqS, hqD⟩
    have hAS : A ⊆ S := by
      change A ⊆ sphere x (clearance P x) \ medialContacts P x
      rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr]
      exact inter_subset_inter_right _ (ball_clearance_subset P y)
    have hqS' : q ∈ S := by
      change q ∈ sphere x (clearance P x) \ medialContacts P x
      rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr]
      exact ⟨hqS, hqP⟩
    have hwA : w ∈ A := ⟨(connectedComponentIn_subset _ _ hwN).1, hwD⟩
    have hQA : IsPreconnected (insert q A) :=
      hA.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
    rw [connectedComponentIn_eq hwN]
    exact hQA.subset_connectedComponentIn (mem_insert_of_mem _ hwA)
      (insert_subset hqS' hAS) (mem_insert _ _)
  · exact mem_medialNearArc_of_disjoint_of_mem_closedBall hp hx hy hproper
      (ball_disjoint_ball hxy) hqP hqS hqD
end
end Mo510489
end

-- === MOD: Mo510489.BishopArcPole ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem exists_medialNearArc_rotation {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ ∧
      f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
      f (-δ) ≠ f δ ∧ e x - (m - e x) ∉ f '' Icc (-δ) δ := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let C := medialContacts P x
  let S := sphere x (clearance P x) \ C
  let T := sphere (e x) (clearance P x) \ e '' C
  have heS : e '' S = T := by
    change e '' (sphere x (clearance P x) \ C) = T
    rw [image_sdiff e.injective, e.image_sphere]
  have heT : e.symm '' T = S := by rw [← heS, ← image_comp]; simp
  obtain ⟨k, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin : C.Finite := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  have hC : e '' C ⊆ sphere (e x) (clearance P x) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp ha.2
  obtain ⟨a, ha, b, hb, hab⟩ := hx.2
  have htwo : ∃ a ∈ e '' C, ∃ b ∈ e '' C, b ≠ a :=
    ⟨e a, mem_image_of_mem _ ha, e b, mem_image_of_mem _ hb, fun h => hab (e.injective h).symm⟩
  obtain ⟨z, _, hz⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨p, hpS, he⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  have hpT : e p ∈ T := heS ▸ mem_image_of_mem e hpS
  have heK : e '' connectedComponentIn S p = connectedComponentIn T (e p) := by
    apply subset_antisymm
    · rw [← heS]
      exact e.continuous.continuousOn.image_connectedComponentIn_subset hpS
    · intro w hw
      have h := e.symm.continuous.continuousOn.image_connectedComponentIn_subset hpT
        (mem_image_of_mem e.symm hw)
      rw [heT, e.symm_apply_apply] at h
      exact ⟨e.symm w, h, e.apply_symm_apply w⟩
  obtain ⟨m, hm, δ, hδ, hgap, hl, hu, hne, hq⟩ := circleGap_exists_centered_rotation
    (clearance_pos hp.1 hproper hx.1) hC (hfin.image e) htwo hpT
  refine ⟨m, hm, δ, hδ, ?_, hl, hu, hne, hq⟩
  rw [← hz, he]
  exact heK.trans hgap
theorem antipodal_mem_supportCircle {x m : ℂ} {r : ℝ} (hm : m ∈ sphere x r) :
    x - (m - x) ∈ sphere x r := by
  rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_eq_norm]
  exact mem_sphere.mp hm
theorem bishopMobius_supportCircleRotation {x m : ℂ} (hm : m ≠ x) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    bishopMobius x (x - (m - x)) (supportCircleRotation x m t) =
      (Real.tan (t / 2) : ℂ) := by
  let d := m - x
  let h : ℂ := ((t / 2 : ℝ) : ℂ) * Complex.I
  let B := Complex.exp h
  let E := Complex.exp ((t : ℂ) * Complex.I)
  let c : ℂ := Real.cos (t / 2)
  let s : ℂ := Real.sin (t / 2)
  have hd : d ≠ 0 := sub_ne_zero.mpr hm
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hE : B * B = E := by
    change Complex.exp h * Complex.exp h = _
    rw [← Complex.exp_add]
    change Complex.exp (h + h) = Complex.exp ((t : ℂ) * Complex.I)
    congr 1
    unfold h
    push_cast
    ring
  have hBJ : B * Complex.exp (-h) = 1 := by
    change Complex.exp h * _ = _
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hBform : B = c + s * Complex.I := by
    change Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hJform : Complex.exp (-h) = c - s * Complex.I := by
    unfold h
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change c + (-s) * Complex.I = c - s * Complex.I
    ring
  have hminus : E - 1 = B * (2 * s * Complex.I) := calc
    E - 1 = B * (B - Complex.exp (-h)) := by rw [mul_sub, hE, hBJ]
    _ = _ := by rw [show B - Complex.exp (-h) = 2 * s * Complex.I by rw [hBform, hJform]; ring]
  have hplus : E + 1 = B * (2 * c) := calc
    E + 1 = B * (B + Complex.exp (-h)) := by rw [mul_add, hE, hBJ]
    _ = _ := by rw [show B + Complex.exp (-h) = 2 * c by rw [hBform, hJform]; ring]
  rw [bishopMobius, supportCircleRotation_apply, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  change -Complex.I * (((x + d * E - x) + (x - d - x)) / (x + d * E - (x - d))) = s / c
  rw [show (x + d * E - x) + (x - d - x) = d * (E - 1) by ring,
    show x + d * E - (x - d) = d * (E + 1) by ring, hminus, hplus]
  have he : d * (B * (2 * s * Complex.I)) / (d * (B * (2 * c))) = s * Complex.I / c := by
    field_simp [hd, hB, hc]
  rw [he, ← mul_div_assoc, mul_comm (-Complex.I) (s * Complex.I), mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, mul_one]
theorem bishopMobius_image_supportCircleRotation {x m : ℂ} (hm : m ≠ x)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    bishopMobius x (x - (m - x)) '' (supportCircleRotation x m '' Ioo (-δ) δ) =
      Complex.ofReal '' Ioo (-Real.tan (δ / 2)) (Real.tan (δ / 2)) := by
  let T := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hδsub : Icc (-δ / 2) (δ / 2) ⊆ T := by
    intro t ht
    exact ⟨by linarith [ht.1, hδ.2], by linarith [ht.2, hδ.2]⟩
  have hle : -δ / 2 ≤ δ / 2 := by linarith [hδ.1]
  have haT := hδsub (left_mem_Icc.mpr hle)
  have hbT := hδsub (right_mem_Icc.mpr hle)
  have htan : Real.tan (-δ / 2) = -Real.tan (δ / 2) := by rw [neg_div, Real.tan_neg]
  apply subset_antisymm
  · rintro w ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htT := hδsub (show t / 2 ∈ Icc (-δ / 2) (δ / 2) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have htπ : t ∈ Ioo (-Real.pi) Real.pi :=
      ⟨(neg_lt_neg hδ.2).trans ht.1, ht.2.trans hδ.2⟩
    refine ⟨Real.tan (t / 2), ⟨?_, ?_⟩, (bishopMobius_supportCircleRotation hm htπ).symm⟩
    · rw [← htan]
      exact Real.strictMonoOn_tan haT htT (by linarith [ht.1])
    · exact Real.strictMonoOn_tan htT hbT (by linarith [ht.2])
  · rintro w ⟨s, hs, rfl⟩
    have hc : ContinuousOn Real.tan (Icc (-δ / 2) (δ / 2)) :=
      Real.continuousOn_tan.mono (fun t ht => (Real.cos_pos_of_mem_Ioo (hδsub ht)).ne')
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc hle hc
      (show s ∈ Icc (Real.tan (-δ / 2)) (Real.tan (δ / 2)) from
        ⟨htan.symm ▸ hs.1.le, hs.2.le⟩)
    have hv₁ := lt_of_le_of_ne hv.1 (fun he' => hs.1.ne (by rw [← he, ← he', htan]))
    have hv₂ := lt_of_le_of_ne hv.2 (fun he' => hs.2.ne (by rw [← he, he']))
    have h2v : 2 * v ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have h2vπ : 2 * v ∈ Ioo (-Real.pi) Real.pi :=
      ⟨(neg_lt_neg hδ.2).trans h2v.1, h2v.2.trans hδ.2⟩
    refine ⟨_, mem_image_of_mem _ h2v, ?_⟩
    rw [bishopMobius_supportCircleRotation hm h2vπ, mul_div_cancel_left₀ _ two_ne_zero, he]
private theorem ofReal_image_symmetric_interval_div {k : ℝ} (hk : 0 < k) :
    (fun z : ℂ => z / (k : ℂ)) '' (Complex.ofReal '' Ioo (-k) k) =
      Complex.ofReal '' Ioo (-1) 1 := by
  apply subset_antisymm
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t / k, ⟨?_, ?_⟩, Complex.ofReal_div _ _⟩
    · apply (lt_div_iff₀ hk).mpr
      simpa using ht.1
    · apply (div_lt_iff₀ hk).mpr
      simpa using ht.2
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t * k ∈ Ioo (-k) k :=
      ⟨by simpa using mul_lt_mul_of_pos_right ht.1 hk,
        by simpa using mul_lt_mul_of_pos_right ht.2 hk⟩
    refine ⟨(↑(t * k) : ℂ), mem_image_of_mem Complex.ofReal ht', ?_⟩
    change (↑(t * k) : ℂ) / (k : ℂ) = (t : ℂ)
    rw [Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hk.ne')]
theorem exists_medialNearArc_mobius_normalization {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := e '' medialNearArc hp hx hy hproper
    ∃ q ∈ sphere (e x) (clearance P x), ∃ k : ℝ, 0 < k ∧ q ∉ closure N ∧
      (fun z => bishopMobius (e x) q z / (k : ℂ)) '' N = Complex.ofReal '' Ioo (-1) 1 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨m, hm, δ, hδ, hN, _, _, _, hq⟩ := exists_medialNearArc_rotation hp hx hy hproper
  let q := e x - (m - e x)
  let k := Real.tan (δ / 2)
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hδ.1])
    (by linarith [hδ.2])
  have hmc : m ≠ e x := by
    intro h
    have hd := mem_sphere.mp hm
    rw [h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hx.1).ne' hd.symm
  have hcont : Continuous (fun t : ℝ => supportCircleRotation (e x) m t) := by
    simp only [supportCircleRotation_apply]
    fun_prop
  refine ⟨q, antipodal_mem_supportCircle hm, k, hk, ?_, ?_⟩
  · rw [hN]
    exact fun h => hq (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hcont).isClosed h)
  · change ((fun z : ℂ => z / (k : ℂ)) ∘ bishopMobius (e x) q) ''
      (e '' medialNearArc hp hx hy hproper) = _
    rw [image_comp, hN, bishopMobius_image_supportCircleRotation hmc hδ]
    exact ofReal_image_symmetric_interval_div hk
theorem supportCirclePole_avoids_disjoint_medialDisk {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y))) {q : ℂ}
    (hqS : q ∈ sphere (Complex.orthonormalBasisOneI.repr.symm x) (clearance P x))
    (hqP : q ∈ Complex.orthonormalBasisOneI.repr.symm '' P)
    (hq : q ∉ Complex.orthonormalBasisOneI.repr.symm '' medialNearArc hp hx hy hproper) :
    q ∉ Complex.orthonormalBasisOneI.repr.symm '' closedBall y (clearance P y) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  rintro ⟨w, hw, rfl⟩
  obtain ⟨z, hz, he⟩ := hqP
  have hwP : w ∈ P := e.injective he ▸ hz
  have hwS : w ∈ sphere x (clearance P x) := by
    rw [mem_sphere, ← e.isometry.dist_eq]
    exact mem_sphere.mp hqS
  exact hq (mem_image_of_mem e
    (mem_medialNearArc_of_disjoint_of_mem_closedBall hp hx hy hproper hdis hwP hwS hw))
theorem exists_isMaxOn_bishopFarArcSine_of_disjoint {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y))) {q : ℂ}
    (hqS : q ∈ sphere (Complex.orthonormalBasisOneI.repr.symm x) (clearance P x))
    (hqP : q ∈ Complex.orthonormalBasisOneI.repr.symm '' P)
    (hq : q ∉ Complex.orthonormalBasisOneI.repr.symm '' medialNearArc hp hx hy hproper)
    (hx' : x ∈ medialAxis P \ {y}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ z ∈ medialFarArc hp hy.1 hx' hproper,
      IsMaxOn (fun w => bishopTangentSine (e x) q (e w) (Complex.I * (e w - e y)))
        (medialFarArc hp hy.1 hx' hproper) z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hne : q ≠ e x := by
    intro h
    have hd := mem_sphere.mp hqS
    rw [h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hx.1).ne' hd.symm
  have havoid := supportCirclePole_avoids_disjoint_medialDisk hp hx hy hproper hdis hqS hqP hq
  apply exists_isMaxOn_bishopFarArcSine hp hy.1 hx' hproper hne
  rintro ⟨w, hw, rfl⟩
  exact havoid ⟨w, sphere_subset_closedBall hw.1, rfl⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopActivePole ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem JordanPolygon.supportCircle_subset_closure_inter {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) :
    sphere x (clearance P x) ⊆ closure (sphere x (clearance P x) ∩ P) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let C := medialContacts P x
  let r := clearance P x
  obtain ⟨k, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1.image e
  have hr := clearance_pos hp.1 hproper hx.1
  intro q hq
  have hEq : e q ∈ sphere (e x) r := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp hq
  have hc := sphere_subset_closure_sdiff_finite hr hfin hEq
  have hT : sphere (e x) r \ e '' C = e '' (sphere x r \ C) := by
    rw [image_sdiff e.injective, e.image_sphere]
  have hInv : e.symm '' (sphere (e x) r \ e '' C) = sphere x r ∩ P := by
    rw [hT, ← image_comp]
    simpa only [LinearIsometryEquiv.symm_comp_self, image_id] using
      (sphere_inter_eq_sdiff_medialContacts hp.1 hr).symm
  rw [← hInv]
  exact image_closure_subset_closure_image e.symm.continuous
    ⟨e q, hc, e.symm_apply_apply q⟩
theorem JordanPolygon.pole_avoids_closedDisks_in_medialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere x (clearance P x)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hx hy hproper)
    {z : Plane} (hz : z ∈ connectedComponentIn (medialAxis P \ {x}) y) :
    q ∉ closedBall z (clearance P z) := by
  let hzM := connectedComponentIn_subset _ _ hz
  have he := (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hzM hproper).mpr hz
  exact fun h => hqN (he.symm ▸ mem_medialNearArc_of_mem_closedBall hp hx hzM hproper hqP hqS h)
theorem JordanPolygon.exists_nearby_pole_avoiding_medialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y q₀ : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hq₀ : q₀ ∈ sphere x (clearance P x))
    (havoid : q₀ ∉ closure (medialNearArc hp hx hy hproper)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ sphere x (clearance P x) ∩ P, dist q q₀ < ε ∧
      q ∉ closure (medialNearArc hp hx hy hproper) ∧
      ∀ z ∈ connectedComponentIn (medialAxis P \ {x}) y,
        q ∉ closedBall z (clearance P z) := by
  let V := (closure (medialNearArc hp hx hy hproper))ᶜ ∩ ball q₀ ε
  have hV : IsOpen V := isClosed_closure.isOpen_compl.inter isOpen_ball
  have hqV : q₀ ∈ V := ⟨havoid, mem_ball_self hε⟩
  have hcl := hp.supportCircle_subset_closure_inter hx hproper hq₀
  obtain ⟨q, hqV', hqS⟩ := mem_closure_iff.mp hcl V hV hqV
  exact ⟨q, hqS, mem_ball.mp hqV'.2, hqV'.1,
    fun z hz => hp.pole_avoids_closedDisks_in_medialComponent hx hy hproper
      hqS.1 hqS.2 (fun h => hqV'.1 (subset_closure h)) hz⟩
theorem JordanPolygon.exists_uniform_pole_clearance_of_isCompact {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere x (clearance P x)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hx hy hproper)
    {K : Set Plane} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKbranch : K ⊆ connectedComponentIn (medialAxis P \ {x}) y) :
    ∃ ε > 0, ∀ z ∈ K, ∀ w ∈ closedBall z (clearance P z), ε ≤ dist q w := by
  let g (z : Plane) := dist q z - clearance P z
  have hg : Continuous g := continuous_const.dist continuous_id |>.sub (continuous_infDist_pt _)
  obtain ⟨z₀, hz₀, hzmin⟩ := hK.exists_isMinOn hKne hg.continuousOn
  have hpos : 0 < g z₀ := by
    apply sub_pos.mpr
    exact lt_of_not_ge (fun h => hp.pole_avoids_closedDisks_in_medialComponent hx hy
      hproper hqS hqP hqN (hKbranch hz₀) (mem_closedBall.mpr h))
  refine ⟨g z₀, hpos, fun z hz w hw => (hzmin hz).trans ?_⟩
  have hd := dist_triangle q w z
  have hwr := mem_closedBall.mp hw
  change dist q z - clearance P z ≤ dist q w
  linarith
theorem continuousOn_bishopFarArcSine_sSup {x q : ℂ} (hq : q ≠ x)
    {I K : Set ℝ} (hK : IsCompact K) {z v : ℝ × ℝ → ℂ}
    (hz : ContinuousOn z (I ×ˢ K)) (hv : ContinuousOn v (I ×ˢ K))
    (hne : ∀ w ∈ I ×ˢ K, z w ≠ q ∧ v w ≠ 0) :
    ContinuousOn (fun t => sSup ((fun s => bishopTangentSine x q (z (t, s)) (v (t, s))) '' K)) I := by
  let f (t : I) (s : K) := bishopTangentSine x q (z (t.val, s.val)) (v (t.val, s.val))
  have hdata : ContinuousOn (fun w => (x, q, z w, v w)) (I ×ˢ K) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk (hz.prodMk hv))
  have hraw := continuousOn_bishopTangentSine.comp hdata (fun w hw => ⟨hq, hne w hw⟩)
  have hf : Continuous (Function.uncurry f) := by
    apply continuousOn_univ.mp
    exact hraw.comp (continuous_subtype_val.prodMap continuous_subtype_val).continuousOn
      (fun w _ => ⟨w.1.property, w.2.property⟩)
  let := isCompact_iff_compactSpace.mp hK
  have hc := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup (f := f) hf
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hc using 1
  funext t
  have he : (fun s => bishopTangentSine x q (z (t.val, s)) (v (t.val, s))) '' K =
      f t '' univ := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, trivial, rfl⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨s.val, s.property, rfl⟩
  exact congrArg sSup he
private theorem bishopMobius_image_rotated_arc_of_pole_off_closed_arc {x m q : ℂ}
    {r δ : ℝ} (hr : 0 < r) (hm : m ∈ sphere x r) (hq : q ∈ sphere x r)
    (hδ : δ ∈ Ioo 0 Real.pi)
    (havoid : q ∉ supportCircleRotation x m '' Icc (-δ) δ) :
    ∃ l u : ℝ, l < u ∧ bishopMobius x q '' (supportCircleRotation x m '' Ioo (-δ) δ) =
      Complex.ofReal '' Ioo l u := by
  let a := supportCircleRotation x m
  let g (t : ℝ) := (bishopMobius x q (a t)).re
  let J := Icc (-δ) δ
  have ha : Continuous a := by
    change Continuous (fun t => supportCircleRotation x m t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hqne : q ≠ x := by
    intro he
    have hd := mem_sphere.mp hq
    rw [he, dist_self] at hd
    exact hr.ne' hd.symm
  have hmne : m ≠ x := by
    intro he
    have hd := mem_sphere.mp hm
    rw [he, dist_self] at hd
    exact hr.ne' hd.symm
  have hs (t : ℝ) : a t ∈ sphere x r := by
    change supportCircleRotation x m t ∈ sphere x r
    rw [mem_sphere, dist_eq_norm, supportCircleRotation_apply, add_sub_cancel_left,
      norm_mul, Complex.norm_exp, show (((t : ℂ) * Complex.I)).re = 0 by simp [Complex.mul_re],
      Real.exp_zero, mul_one, ← dist_eq_norm]
    exact mem_sphere.mp hm
  have hpole {t : ℝ} (ht : t ∈ J) : a t ≠ q := fun h => havoid ⟨t, ht, h⟩
  have hreal {t : ℝ} (ht : t ∈ J) : ((g t : ℝ) : ℂ) = bishopMobius x q (a t) := by
    have he : ‖a t - x‖ = ‖q - x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp (hs t), mem_sphere.mp hq]
    exact Complex.ext rfl ((bishopMobius_im_eq_zero_iff (hpole ht)).mpr he).symm
  have hg : ContinuousOn g J := by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((hasDerivAt_bishopMobius (hpole ht)).continuousAt.comp ha.continuousAt)).continuousWithinAt
  have hJπ : J ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ ht => ⟨(neg_lt_neg hδ.2).trans_le ht.1, ht.2.trans_lt hδ.2⟩
  have hginj : InjOn g J := by
    intro t ht v hv he
    have heq := (hreal ht).symm.trans ((congrArg Complex.ofReal he).trans (hreal hv))
    have hav := congrArg (bishopMobiusInverse x q) heq
    rw [bishopMobiusInverse_bishopMobius hqne (hpole ht),
      bishopMobiusInverse_bishopMobius hqne (hpole hv)] at hav
    change supportCircleRotation x m t = supportCircleRotation x m v at hav
    have htan := congrArg (bishopMobius x (x - (m - x))) hav
    rw [bishopMobius_supportCircleRotation hmne (hJπ ht),
      bishopMobius_supportCircleRotation hmne (hJπ hv)] at htan
    have hhalf (s : ℝ) (hs : s ∈ J) : s / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(hJπ hs).1], by linarith [(hJπ hs).2]⟩
    have h := Real.strictMonoOn_tan.injOn (hhalf t ht) (hhalf v hv) (Complex.ofReal_injective htan)
    linarith
  have hspan : -δ < δ := by linarith [hδ.1]
  have himg : bishopMobius x q '' (a '' Ioo (-δ) δ) = Complex.ofReal '' (g '' Ioo (-δ) δ) := by
    ext w
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨g t, mem_image_of_mem g ht, hreal (Ioo_subset_Icc_self ht)⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨a t, mem_image_of_mem a ht, (hreal (Ioo_subset_Icc_self ht)).symm⟩
  rw [himg]
  rcases hg.strictMonoOn_of_injOn_Icc' hspan.le hginj with hm' | ha'
  · exact ⟨g (-δ), g δ, hm' (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan,
      congrArg (fun S => Complex.ofReal '' S) (hg.image_Ioo_of_strictMonoOn hspan.le hm')⟩
  · exact ⟨g δ, g (-δ), ha' (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan,
      congrArg (fun S => Complex.ofReal '' S) (hg.image_Ioo_of_strictAntiOn hspan.le ha')⟩
theorem bishopMobius_image_medialNearArc_of_pole_off_closure {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := e '' medialNearArc hp hx hy hproper
    ∀ q ∈ sphere (e x) (clearance P x), q ∉ closure N →
      ∃ l u : ℝ, l < u ∧ bishopMobius (e x) q '' N = Complex.ofReal '' Ioo l u := by
  dsimp only
  intro q hq havoid
  obtain ⟨m, hm, δ, hδ, hN, _, _, _, _⟩ := exists_medialNearArc_rotation hp hx hy hproper
  change _ at hN
  rw [hN] at havoid ⊢
  have hcont : Continuous (fun t : ℝ =>
      supportCircleRotation (Complex.orthonormalBasisOneI.repr.symm x) m t) := by
    simp only [supportCircleRotation_apply]
    fun_prop
  have hspan : -δ < δ := by linarith [hδ.1]
  apply bishopMobius_image_rotated_arc_of_pole_off_closed_arc
    (clearance_pos hp.1 hproper hx.1) hm hq hδ
  rw [← closure_Ioo hspan.ne]
  exact fun h => havoid (image_closure_subset_closure_image hcont h)
theorem exists_perturbed_medialNearArc_pole {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := e '' medialNearArc hp hx hy hproper
    ∃ q₀ ∈ sphere (e x) (clearance P x), ∀ ε > 0,
      ∃ q ∈ sphere (e x) (clearance P x) ∩ e '' P, dist q q₀ < ε ∧
        (∀ z ∈ connectedComponentIn (medialAxis P \ {x}) y,
          q ∉ e '' closedBall z (clearance P z)) ∧
        ∃ l u : ℝ, l < u ∧ bishopMobius (e x) q '' N = Complex.ofReal '' Ioo l u := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let A := medialNearArc hp hx hy hproper
  let N := e '' A
  obtain ⟨q₀, hq₀, _, _, hq₀N, _⟩ := exists_medialNearArc_mobius_normalization hp hx hy hproper
  have hq₀S : e.symm q₀ ∈ sphere x (clearance P x) := by
    rw [mem_sphere, ← e.isometry.dist_eq, e.apply_symm_apply]
    exact mem_sphere.mp hq₀
  have hq₀A : e.symm q₀ ∉ closure A := by
    intro h
    exact hq₀N (image_closure_subset_closure_image e.continuous
      ⟨e.symm q₀, h, e.apply_symm_apply q₀⟩)
  refine ⟨q₀, hq₀, fun ε hε => ?_⟩
  obtain ⟨q, hqS, hqclose, hqA, hqDis⟩ := hp.exists_nearby_pole_avoiding_medialComponent
    hx hy hproper hq₀S hq₀A hε
  have hqS' : e q ∈ sphere (e x) (clearance P x) := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp hqS.1
  have hqN : e q ∉ closure N := by
    intro h
    have himg : e.symm '' N = A := by
      change e.symm '' (e '' A) = A
      rw [← image_comp, e.symm_comp_self, image_id]
    apply hqA
    change q ∈ closure A
    rw [← himg]
    exact image_closure_subset_closure_image e.symm.continuous ⟨e q, h, e.symm_apply_apply q⟩
  have hdist : dist (e q) q₀ < ε := by
    rw [← e.apply_symm_apply q₀, e.isometry.dist_eq]
    exact hqclose
  refine ⟨e q, ⟨hqS', mem_image_of_mem e hqS.2⟩, hdist, ?_,
    bishopMobius_image_medialNearArc_of_pole_off_closure hp hx hy hproper (e q) hqS' hqN⟩
  rintro z hz ⟨w, hw, he⟩
  exact hqDis z hz (e.injective he ▸ hw)
end
end Mo510489
end

-- === MOD: Mo510489.BishopMovingFarArc ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem dist_medialContacts_le_of_same_edge {P : Set Plane} (ho : IsOpen P)
    {x y a b p q : Plane} (hp : p ∈ medialContacts P x) (hq : q ∈ medialContacts P y)
    (hedge : segment ℝ a b ⊆ frontier P)
    (hpe : p ∈ segment ℝ a b) (hqe : q ∈ segment ℝ a b) :
    dist p q ≤ dist x y := by
  rw [medialContact_eq_closestOnEdge ho hp hedge hpe,
    medialContact_eq_closestOnEdge ho hq hedge hqe]
  simpa using (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_closestOnEdge a b) x y)
private theorem JordanPolygon.puncturedMedial_subset_spokeComplement {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) (x : Plane) :
    medialAxis P \ {x} ⊆ P \ medialSpokes P x := by
  intro w hw
  refine ⟨hw.1.1, fun h => hw.2 ?_⟩
  exact (medialAxis_ball_maximal hp.1 hproper hw.1
    (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
theorem JordanPolygon.mem_medialNearArc_iff_spokeComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) \ medialContacts P x) :
    q ∈ medialNearArc hp hx hy hproper ↔
      q ∈ connectedComponentIn (P \ medialSpokes P x) y := by
  obtain ⟨z, hz, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨p, hpS, hep, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper z
  have hzW := connectedComponentIn_mono y (hp.puncturedMedial_subset_spokeComplement hproper x) hz
  rw [← he, hep, hp.supportCircle_component_iff_spokeComplement hx hpS hq,
    ← connectedComponentIn_eq hpW, ← connectedComponentIn_eq hzW]
theorem JordanPolygon.exists_medialContacts_subset_neighborhood {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃y a : Plane⦄, dist y x < δ → a ∈ medialContacts P y →
      ∃ b ∈ medialContacts P x, dist a b < ε := by
  let V := ⋃ b ∈ medialContacts P x, ball b ε
  have hV : IsOpen V := isOpen_biUnion (fun _ _ => isOpen_ball)
  let F := frontier P \ V
  have hF : IsCompact F := hp.2.1.isCompact_closure.of_isClosed_subset
    (isClosed_frontier.sdiff hV) (sdiff_subset.trans frontier_subset_closure)
  have hgap {a : Plane} (ha : a ∈ F) : clearance P x < dist a x := by
    have hna : a ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha.1 h
    have hle : clearance P x ≤ dist a x := by rw [dist_comm]; exact infDist_le_dist_of_mem hna
    refine lt_of_le_of_ne hle fun he => ha.2 ?_
    exact mem_iUnion₂.mpr ⟨a, ⟨ha.1, mem_sphere.mpr he.symm⟩, mem_ball_self hε⟩
  rcases eq_empty_or_nonempty F with hzero | hne
  · refine ⟨1, zero_lt_one, fun y a _ ha => ?_⟩
    have haV : a ∈ V := by
      by_contra h
      have hf : a ∈ F := ⟨ha.1, h⟩
      simp [hzero] at hf
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp haV
    exact ⟨b, hb, mem_ball.mp hab⟩
  · obtain ⟨a₀, ha₀, hmin⟩ := hF.exists_isMinOn hne
      (continuous_id.dist continuous_const).continuousOn
    let δ := (dist a₀ x - clearance P x) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (hgap ha₀))
    refine ⟨δ, hδ, fun y a hdist ha => ?_⟩
    have haV : a ∈ V := by
      by_contra h
      have hlow : dist a₀ x ≤ dist a x := hmin ⟨ha.1, h⟩
      have htri := dist_triangle a y x
      rw [mem_sphere.mp ha.2] at htri
      have hclear : clearance P y ≤ clearance P x + dist y x := infDist_le_infDist_add_dist
      dsimp [δ] at hdist
      linarith
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp haV
    exact ⟨b, hb, mem_ball.mp hab⟩
private theorem JordanPolygon.isClosed_medialSpokes {P : Set Plane} (hp : JordanPolygon P)
    (x : Plane) : IsClosed (medialSpokes P x) := by
  obtain ⟨k, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  apply (hfin.isCompact_biUnion fun b _ => ?_).isClosed
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (lipschitzWith_lineMap (𝕜 := ℝ) x b).continuous
private theorem dist_edge_lineMap_le {a b c d : Plane} {t ε : ℝ} (ht : t ∈ Icc 0 1)
    (hac : dist a c ≤ ε) (hbd : dist b d ≤ ε) :
    dist (AffineMap.lineMap a b t) (AffineMap.lineMap c d t) ≤ ε := by
  rw [dist_eq_norm] at hac hbd ⊢
  simp only [AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • b - ((1 - t) • c + t • d) =
      (1 - t) • (a - c) + t • (b - d) by simp [smul_sub]; abel]
  calc
    _ ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - d)‖ := norm_add_le _ _
    _ ≤ (1 - t) * ε + t * ε := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hbd ht.1)
    _ = _ := by ring
theorem JordanPolygon.exists_neighborhood_mem_medialNearArc {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hq : q ∈ medialNearArc hp hx hy hproper) :
    ∃ δ > 0, ∀ ⦃x' q' : Plane⦄ (hx' : x' ∈ medialAxis P)
      (hy' : y ∈ medialAxis P \ {x'}), dist x' x < δ → dist q' q < δ →
      q' ∈ sphere x' (clearance P x') → q' ∈ medialNearArc hp hx' hy' hproper := by
  let W := P \ medialSpokes P x
  let C := connectedComponentIn W y
  have hWo : IsOpen W := hp.1.sdiff (hp.isClosed_medialSpokes x)
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  have hqS : q ∈ sphere x (clearance P x) \ medialContacts P x := by
    obtain ⟨⟨p, _, hpN⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
    exact connectedComponentIn_subset _ _ (hpN ▸ he.symm ▸ hq)
  have hqC : q ∈ C := (hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hqS).mp hq
  have hyC : y ∈ C := mem_connectedComponentIn
    (hp.puncturedMedial_subset_spokeComplement hproper x hy)
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr
    (hp.puncturedMedial_subset_spokeComplement hproper x hy)
  have hCp := (hWo.connectedComponentIn.isConnected_iff_isPathConnected).mp hCc
  have hpath := hCp.joinedIn y hyC q hqC
  let γ : Path y q := hpath.somePath
  let K := range (fun t : unitInterval => γ t)
  have hK : IsCompact K := isCompact_range γ.continuous
  have hKW : K ⊆ W := by
    rintro v ⟨t, ht⟩
    change γ t = v at ht
    rw [← ht]
    exact connectedComponentIn_subset _ _ (hpath.somePath_mem t)
  have hqK : q ∈ K := ⟨1, γ.target⟩
  have hyK : y ∈ K := ⟨0, γ.source⟩
  have hWproper : W ≠ univ := fun he => hproper (univ_subset_iff.mp (he ▸ sdiff_subset))
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨q, hqK⟩
    (continuous_infDist_pt Wᶜ).continuousOn
  let ε := clearance W w / 3
  have hε : 0 < ε := div_pos (clearance_pos hWo hWproper (hKW hw)) (by norm_num)
  have hsafe {v k : Plane} (hk : k ∈ K) (hv : dist v k ≤ 2 * ε) : v ∈ W := by
    apply ball_clearance_subset W k
    have hlo : clearance W w ≤ clearance W k := hmin hk
    exact mem_ball.mpr (hv.trans_lt (by dsimp [ε] at *; linarith))
  obtain ⟨η, hη, hcontacts⟩ := hp.exists_medialContacts_subset_neighborhood (x := x) hε
  let δ := min ε η
  refine ⟨δ, lt_min hε hη, fun x' q' hx' hy' hx'd hq'd hq'S => ?_⟩
  let W' := P \ medialSpokes P x'
  let B := segment ℝ q q'
  have hB : B ⊆ closedBall q ε := (convex_closedBall _ _).segment_subset
    (mem_closedBall_self hε.le) (mem_closedBall.mpr (hq'd.le.trans (min_le_left _ _)))
  have hnew : K ∪ B ⊆ W' := by
    intro v hv
    have hclose : ∃ k ∈ K, dist v k ≤ ε := by
      rcases hv with hv | hv
      · exact ⟨v, hv, by simpa using hε.le⟩
      · exact ⟨q, hqK, mem_closedBall.mp (hB hv)⟩
    obtain ⟨k, hk, hvk⟩ := hclose
    refine ⟨(hsafe hk (by linarith)).1, fun hs => ?_⟩
    obtain ⟨a', ha', hseg⟩ := mem_iUnion₂.mp hs
    obtain ⟨a, ha, haa⟩ := hcontacts (hx'd.trans_le (min_le_right _ _)) ha'
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    have hd := dist_edge_lineMap_le ht (hx'd.le.trans (min_le_left _ _)) haa.le
    have hold : AffineMap.lineMap x a t ∈ W := hsafe hk (by
      have := (dist_triangle (AffineMap.lineMap x a t) (AffineMap.lineMap x' a' t) k)
      rw [dist_comm (AffineMap.lineMap x a t) (AffineMap.lineMap x' a' t)] at this
      linarith)
    exact hold.2 (mem_iUnion₂.mpr ⟨a, ha, lineMap_mem_segment ℝ x a ht⟩)
  have hKpre : IsPreconnected K := isPreconnected_range γ.continuous
  have hpre : IsPreconnected (K ∪ B) := hKpre.union q hqK
    (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  have hcomp := hpre.subset_connectedComponentIn (Or.inl hyK) hnew
    (Or.inr (right_mem_segment ℝ q q'))
  have hq'P : q' ∈ P := (hnew (Or.inr (right_mem_segment ℝ q q'))).1
  have hq'C : q' ∈ sphere x' (clearance P x') \ medialContacts P x' :=
    ⟨hq'S, fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 hq'P⟩
  exact (hp.mem_medialNearArc_iff_spokeComponent hx' hy' hproper hq'C).mpr hcomp
public def rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P) {y : Plane}
    (hy : y ∈ medialAxis P) (hproper : P ≠ univ) (x : ↥(medialAxis P \ {y})) : Set Plane :=
  medialFarArc hp x.property.1 ⟨hy, fun h => x.property.2 h.symm⟩ hproper
theorem isClosed_graph_rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ) :
    IsClosed {p : ↥(medialAxis P \ {y}) × Plane |
      p.2 ∈ rootMedialFarArc hp hy hproper p.1} := by
  let X := medialAxis P \ {y}
  let G : Set (X × Plane) := {p | p.2 ∈ rootMedialFarArc hp hy hproper p.1}
  change IsClosed G
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hpG
  by_cases hs : p.2 ∈ sphere p.1.val (clearance P p.1.val)
  · have hr : y ∈ medialAxis P \ {p.1.val} := ⟨hy, fun h => p.1.property.2 h.symm⟩
    have hN : p.2 ∈ medialNearArc hp p.1.property.1 hr hproper := by
      by_contra h
      exact hpG ⟨hs, h⟩
    obtain ⟨δ, hδ, hstable⟩ := hp.exists_neighborhood_mem_medialNearArc
      p.1.property.1 hr hproper hN
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ, hδ, fun w hw hwG => ?_⟩
    have hd : max (dist w.1 p.1) (dist w.2 p.2) < δ := mem_ball.mp hw
    have hw1 : dist w.1.val p.1.val < δ := (le_max_left _ _).trans_lt hd
    have hw2 : dist w.2 p.2 < δ := (le_max_right _ _).trans_lt hd
    exact hwG.2 (hstable w.1.property.1 ⟨hy, fun h => w.1.property.2 h.symm⟩
      hw1 hw2 hwG.1)
  · let V : Set (X × Plane) := {w | dist w.2 w.1.val ≠ clearance P w.1.val}
    have hV : IsOpen V := (isClosed_eq
      (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
      ((continuous_infDist_pt Pᶜ).comp (continuous_subtype_val.comp continuous_fst))).isOpen_compl
    exact Filter.mem_of_superset (hV.mem_nhds hs) fun w hw hwG => hw (mem_sphere.mp hwG.1)
theorem isClosed_superlevel_rootFarArcSineMax {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ) {q : ℂ}
    (hq : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (T : Set ↥(medialAxis P \ {y}))
    (havoid : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t.val) (κ : ℝ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let g (t : T) (w : Plane) := bishopTangentSine (e y) q (e w)
      (Complex.I * (e w - e t.val.val))
    IsClosed {t : T | κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val)} := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let Z := closure P
  let X := ↥(medialAxis P \ {y})
  let g (t : T) (w : Plane) := bishopTangentSine (e y) q (e w)
    (Complex.I * (e w - e t.val.val))
  let G : Set (T × Z) := {p | p.2.val ∈ rootMedialFarArc hp hy hproper p.1.val}
  let H : Set (T × Z) := G ∩ (fun p => g p.1 p.2.val) ⁻¹' Ici κ
  have hG : IsClosed G := by
    change IsClosed ((fun p : T × Z => (p.1.val, p.2.val)) ⁻¹'
      {p : X × Plane | p.2 ∈ rootMedialFarArc hp hy hproper p.1})
    exact (isClosed_graph_rootMedialFarArc hp hy hproper).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hGsub (t : T) {w : Plane} (hw : w ∈ rootMedialFarArc hp hy hproper t.val) : w ∈ Z := by
    have hr := clearance_pos hp.1 hproper t.val.property.1.1
    apply closure_mono (ball_clearance_subset P t.val.val)
    rw [closure_ball _ hr.ne']
    exact sphere_subset_closedBall hw.1
  have hz : Continuous (fun p : T × Z => e p.2.val) :=
    e.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : T × Z => e p.1.val.val) :=
    e.continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  have hdata : Continuous (fun p : T × Z => (e y, q, e p.2.val,
      Complex.I * (e p.2.val - e p.1.val.val))) :=
    continuous_const.prodMk (continuous_const.prodMk
      (hz.prodMk (continuous_const.mul (hz.sub ht))))
  have hg : ContinuousOn (fun p : T × Z => g p.1 p.2.val) G := by
    apply continuousOn_bishopTangentSine.comp hdata.continuousOn
    intro p hpG
    refine ⟨hq, fun h => havoid p.1 ⟨p.2.val, hpG, h⟩, mul_ne_zero Complex.I_ne_zero ?_⟩
    intro h
    have he := e.injective (sub_eq_zero.mp h)
    have hd := mem_sphere.mp hpG.1
    rw [he, dist_self] at hd
    exact (clearance_pos hp.1 hproper p.1.val.property.1.1).ne' hd.symm
  have hH : IsClosed H := hg.preimage_isClosed_of_isClosed hG isClosed_Ici
  let := isCompact_iff_compactSpace.mp hp.2.1.isCompact_closure
  have hclosed : IsClosed (Prod.fst '' H) := isClosedMap_fst_of_compactSpace H hH
  change IsClosed {t : T | κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val)}
  convert hclosed using 1
  ext t
  let ht := t.val.property.1
  have hy' : y ∈ medialAxis P \ {t.val.val} := ⟨hy, fun h => t.val.property.2 h.symm⟩
  obtain ⟨w, hw, hmax⟩ := exists_isMaxOn_bishopFarArcSine hp ht hy' hproper hq (havoid t)
  have hwF : w ∈ rootMedialFarArc hp hy hproper t.val := hw
  have hgreat : IsGreatest (g t '' rootMedialFarArc hp hy hproper t.val) (g t w) := by
    refine ⟨mem_image_of_mem _ hwF, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact hmax hw'
  change κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val) ↔ t ∈ Prod.fst '' H
  rw [hgreat.csSup_eq]
  constructor
  · intro h
    exact ⟨(t, ⟨w, hGsub t hwF⟩), ⟨hwF, h⟩, rfl⟩
  · rintro ⟨⟨_, w'⟩, ⟨hw', hk⟩, rfl⟩
    exact hk.trans (hmax hw')
theorem JordanPolygon.isClosed_superlevel_bishopAngle_on_medialComponent {P : Set Plane}
    (hp : JordanPolygon P) {y x q : Plane} (hy : y ∈ medialAxis P)
    (hx : x ∈ medialAxis P \ {y}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere y (clearance P y)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hy hx hproper) (κ : ℝ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let T : Set ↥(medialAxis P \ {y}) :=
      {t | t.val ∈ connectedComponentIn (medialAxis P \ {y}) x}
    let g (t : T) (w : Plane) := bishopTangentSine (e y) (e q) (e w)
      (Complex.I * (e w - e t.val.val))
    IsClosed {t : T | κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val)} := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let T : Set ↥(medialAxis P \ {y}) :=
    {t | t.val ∈ connectedComponentIn (medialAxis P \ {y}) x}
  have hqne : e q ≠ e y := by
    intro h
    have hd := mem_sphere.mp hqS
    rw [e.injective h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hy.1).ne' hd.symm
  apply isClosed_superlevel_rootFarArcSineMax hp hy hproper hqne T _ κ
  rintro t ⟨w, hw, he⟩
  have h := hp.pole_avoids_closedDisks_in_medialComponent hy hx hproper hqS hqP hqN
    t.property
  exact h (e.injective he ▸ sphere_subset_closedBall hw.1)
end
end Mo510489
end

-- === MOD: Mo510489.BishopFarArcParameters ===
section
namespace Mo510489
open Set Metric
open scoped Topology
open OMA.S_mo_510489 (Plane)
noncomputable section
private theorem medialNearArc_eq_component_of_mem {P : Set Plane} (hp : JordanPolygon P)
    {x y p : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hpN : p ∈ medialNearArc hp hx hy hproper) :
    medialNearArc hp hx hy hproper =
      connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) p := by
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨w, _, hw⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  rw [← he, hw] at hpN ⊢
  exact connectedComponentIn_eq hpN
private theorem continuousAt_contactAngle_comp {T : Type*} [TopologicalSpace T]
    {t : T} {x a b : T → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a t ∈ sphere (x t) r) (hb : b t ∈ sphere (x t) r) (hne : b t ≠ a t)
    (hx : ContinuousAt x t) (hca : ContinuousAt a t) (hcb : ContinuousAt b t) :
    ContinuousAt (fun s => contactAngle (x s) (a s) (b s)) t := by
  let f (s : T) := (x s, a s, b s)
  let g (w : ℂ × ℂ × ℂ) := contactAngle w.1 w.2.1 w.2.2
  have hf : ContinuousAt f t := hx.prodMk (hca.prodMk hcb)
  have hg : ContinuousAt g (f t) := continuousAt_contactAngle_triple hr ha hb hne
  change ContinuousAt (g ∘ f) t
  exact ContinuousAt.comp hg hf
set_option maxHeartbeats 600000 in
theorem exists_locally_continuous_rootFarArc_parameters {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    {a b : T → Plane} (ha : Continuous a) (hb : Continuous b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hab : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ l u : T → ℝ, Continuous l ∧ Continuous u ∧
      (∀ s t : T, |l s - l t| + |u s - u t| =
        |contactAngle (e s.val.val) (e (a s)) (e (b s)) -
          contactAngle (e t.val.val) (e (a t)) (e (b t))|) ∧
      ∀ᶠ t in 𝓝 t₀, l t ≤ u t ∧
        e '' rootMedialFarArc hp hy hproper t.val =
          anglePoint (e t.val.val) (e (a t)) '' Icc (l t) (u t) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c (t : T) := t.val.val
  let r (t : T) := clearance P (c t)
  have hc : Continuous c := continuous_subtype_val.comp continuous_subtype_val
  have hr : Continuous r := (continuous_infDist_pt Pᶜ).comp hc
  have hrpos (t : T) : 0 < r t := clearance_pos hp.1 hproper t.val.property.1.1
  have hcy (t : T) : y ∈ medialAxis P \ {c t} := ⟨hy, fun h => t.val.property.2 h.symm⟩
  let N (t : T) := medialNearArc hp t.val.property.1 (hcy t) hproper
  have hNs (t : T) {p : Plane} (hp' : p ∈ N t) :
      p ∈ sphere (c t) (r t) \ medialContacts P (c t) := by
    change p ∈ medialNearArc hp t.val.property.1 (hcy t) hproper at hp'
    have he := medialNearArc_eq_component_of_mem hp t.val.property.1 (hcy t) hproper hp'
    rw [he] at hp'
    exact connectedComponentIn_subset _ _ hp'
  obtain ⟨z, _, hz⟩ := medialNearArc_spec hp t₀.val.property.1 (hcy t₀) hproper
  obtain ⟨_, p, hpz, _⟩ := overlapNearArc_spec hp.1 hproper t₀.val.property.1 z
  have hpN : p ∈ N t₀ := by change p ∈ medialNearArc hp t₀.val.property.1 (hcy t₀) hproper; rwa [← hz]
  let w (t : T) := c t + (r t / r t₀) • (p - c t₀)
  have hw : Continuous w :=
    hc.add ((hr.div_const _).smul continuous_const)
  have hw₀ : w t₀ = p := by
    change c t₀ + (r t₀ / r t₀) • (p - c t₀) = p
    rw [div_self (hrpos t₀).ne', one_smul]
    abel
  have hws (t : T) : w t ∈ sphere (c t) (r t) := by
    have hnorm : ‖p - c t₀‖ = r t₀ := (dist_eq_norm _ _).symm.trans (mem_sphere.mp (hNs t₀ hpN).1)
    rw [mem_sphere, dist_eq_norm]
    change ‖c t + (r t / r t₀) • (p - c t₀) - c t‖ = r t
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (hrpos t) (hrpos t₀)), hnorm, div_mul_cancel₀ _ (hrpos t₀).ne']
  obtain ⟨ε, hε, hstable⟩ := hp.exists_neighborhood_mem_medialNearArc
    t₀.val.property.1 (hcy t₀) hproper hpN
  have hcε : ∀ᶠ t in 𝓝 t₀, dist (c t) (c t₀) < ε :=
    hc.continuousAt (Metric.ball_mem_nhds _ hε)
  have hwε : ∀ᶠ t in 𝓝 t₀, dist (w t) p < ε := by
    have h : ∀ᶠ t in 𝓝 t₀, w t ∈ ball (w t₀) ε :=
      hw.continuousAt (Metric.ball_mem_nhds (w t₀) hε)
    simpa only [Metric.mem_ball, hw₀] using h
  have hnear : ∀ᶠ t in 𝓝 t₀, w t ∈ N t := by
    filter_upwards [hcε, hwε] with t hct hwt
    exact hstable t.val.property.1 (hcy t) hct hwt (hws t)
  have hcircle (t : T) {p' : Plane} (h : p' ∈ sphere (c t) (r t)) :
      e p' ∈ sphere (e (c t)) (r t) := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp h
  have haS (t : T) : e (a t) ∈ sphere (e (c t)) (r t) := by
    apply hcircle t
    have h : a t ∈ medialContacts P (c t) := by
      change a t ∈ medialContacts P t.val.val
      rw [hcontacts]; simp
    exact h.2
  have hbS (t : T) : e (b t) ∈ sphere (e (c t)) (r t) := by
    apply hcircle t
    have h : b t ∈ medialContacts P (c t) := by
      change b t ∈ medialContacts P t.val.val
      rw [hcontacts]; simp
    exact h.2
  let β (t : T) := contactAngle (e (c t)) (e (a t)) (e (b t))
  let θ (t : T) := contactAngle (e (c t)) (e (a t)) (e (w t))
  have hβ : Continuous β := by
    rw [continuous_iff_continuousAt]
    intro t
    exact continuousAt_contactAngle_comp (x := e ∘ c) (a := e ∘ a) (b := e ∘ b)
      (hrpos t) (haS t) (hbS t) (fun h => hab t (e.injective h))
      (e.continuous.comp hc).continuousAt (e.continuous.comp ha).continuousAt
      (e.continuous.comp hb).continuousAt
  have hbase : w t₀ ∈ sphere (c t₀) (r t₀) \ ({a t₀, b t₀} : Set Plane) := by
    have hwN : w t₀ ∈ N t₀ := by rwa [hw₀]
    have h := hNs t₀ hwN
    change w t₀ ∈ sphere (c t₀) (r t₀) \ medialContacts P t₀.val.val at h
    rwa [hcontacts] at h
  have hθ : ContinuousAt θ t₀ := by
    exact continuousAt_contactAngle_comp (x := e ∘ c) (a := e ∘ a) (b := e ∘ w)
      (hrpos t₀) (haS t₀) (hcircle t₀ hbase.1)
      (fun h => hbase.2 (by simp [e.injective h]))
      (e.continuous.comp hc).continuousAt (e.continuous.comp ha).continuousAt
      (e.continuous.comp hw).continuousAt
  have hne : θ t₀ ≠ β t₀ := by
    intro h
    have h₁ := anglePoint_contactAngle (hrpos t₀) (haS t₀) (hcircle t₀ hbase.1)
    have h₂ := anglePoint_contactAngle (hrpos t₀) (haS t₀) (hbS t₀)
    change anglePoint (e (c t₀)) (e (a t₀)) (θ t₀) = _ at h₁
    change anglePoint (e (c t₀)) (e (a t₀)) (β t₀) = _ at h₂
    exact hbase.2 (by simp [e.injective (h₁.symm.trans ((congrArg _ h).trans h₂))])
  have hchart (t : T) (ht : w t ∈ N t) :
      (θ t < β t → e '' rootMedialFarArc hp hy hproper t.val =
        anglePoint (e (c t)) (e (a t)) '' Icc (β t) Real.pi) ∧
      (β t < θ t → e '' rootMedialFarArc hp hy hproper t.val =
        anglePoint (e (c t)) (e (a t)) '' Icc (-Real.pi) (β t)) := by
    have hws' := hNs t ht
    have hNS : N t = connectedComponentIn
      (sphere (c t) (r t) \ medialContacts P (c t)) (w t) :=
      medialNearArc_eq_component_of_mem hp t.val.property.1 (hcy t) hproper ht
    have himg : e '' (sphere (c t) (r t) \ medialContacts P (c t)) =
        sphere (e (c t)) (r t) \ ({e (a t), e (b t)} : Set ℂ) := by
      rw [image_sdiff e.injective, e.image_sphere]
      change sphere (e (c t)) (r t) \ e '' medialContacts P t.val.val = _
      rw [hcontacts, image_insert_eq, image_singleton]
    have heN : e '' N t = connectedComponentIn
        (sphere (e (c t)) (r t) \ ({e (a t), e (b t)} : Set ℂ)) (e (w t)) := by
      rw [hNS]
      exact (e.toHomeomorph.image_connectedComponentIn hws').trans (by
        change connectedComponentIn (e '' (sphere (c t) (r t) \ medialContacts P (c t)))
          (e (w t)) = _
        rw [himg])
    change (θ t < β t → e '' (sphere (c t) (r t) \ N t) = _) ∧
      (β t < θ t → e '' (sphere (c t) (r t) \ N t) = _)
    rw [image_sdiff e.injective, e.image_sphere, heN]
    exact circleFarArc_eq_anglePoint_image_of_two_contacts (hrpos t) (haS t) (hbS t)
      (fun h => hab t (e.injective h)) (himg ▸ mem_image_of_mem e hws')
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨β, fun _ => Real.pi, hβ, continuous_const, ?_, ?_⟩
    · intro s t
      change |β s - β t| + |Real.pi - Real.pi| = |β s - β t|
      simp
    have hs : ∀ᶠ t in 𝓝 t₀, θ t - β t ∈ Iio (0 : ℝ) :=
      (hθ.sub hβ.continuousAt) (Iio_mem_nhds (sub_neg.mpr h))
    filter_upwards [hnear, hs] with t ht hs
    exact ⟨(contactAngle_mem_Ioo (hrpos t) (haS t) (hbS t)
      (fun h => hab t (e.injective h))).2.le, (hchart t ht).1 (sub_neg.mp hs)⟩
  · refine ⟨fun _ => -Real.pi, β, continuous_const, hβ, ?_, ?_⟩
    · intro s t
      change |-Real.pi - (-Real.pi)| + |β s - β t| = |β s - β t|
      simp
    have hs : ∀ᶠ t in 𝓝 t₀, β t - θ t ∈ Iio (0 : ℝ) :=
      (hβ.continuousAt.sub hθ) (Iio_mem_nhds (sub_neg.mpr h))
    filter_upwards [hnear, hs] with t ht hs
    exact ⟨(contactAngle_mem_Ioo (hrpos t) (haS t) (hbS t)
      (fun h => hab t (e.injective h))).1.le, (hchart t ht).2 (sub_neg.mp hs)⟩
private theorem norm_exp_angle_sub_le (θ φ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ |θ - φ| := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp,
    show ((φ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re], Real.exp_zero, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
theorem dist_anglePoint_le (x a y b : ℂ) (θ φ : ℝ) :
    dist (anglePoint x a θ) (anglePoint y b φ) ≤
      2 * dist x y + dist a b + ‖y - b‖ * |θ - φ| := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let v := Complex.exp ((φ : ℂ) * Complex.I)
  rw [dist_eq_norm, dist_eq_norm x y, dist_eq_norm a b, anglePoint, anglePoint]
  change ‖x + (x - a) * u - (y + (y - b) * v)‖ ≤ _
  rw [show x + (x - a) * u - (y + (y - b) * v) =
    (x - y) + (((x - y) - (a - b)) * u + (y - b) * (u - v)) by ring]
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_exp, show ((θ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re],
      Real.exp_zero]
  calc
    _ ≤ ‖x - y‖ + ‖((x - y) - (a - b)) * u + (y - b) * (u - v)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + (‖(x - y) - (a - b)‖ + ‖y - b‖ * ‖u - v‖) := by
      apply add_le_add_right
      simpa only [norm_mul, hu, mul_one] using
        (norm_add_le (((x - y) - (a - b)) * u) ((y - b) * (u - v)))
    _ ≤ _ := by
      have h₁ := norm_sub_le (x - y) (a - b)
      have h₂ := mul_le_mul_of_nonneg_left (norm_exp_angle_sub_le θ φ) (norm_nonneg (y - b))
      change ‖y - b‖ * ‖u - v‖ ≤ _ at h₂
      linarith
theorem radius_mul_angle_sub_le (x a y b : ℂ) (θ φ : ℝ) (hθ : |θ-φ| ≤ Real.pi) :
    ‖y-b‖ * |θ-φ| ≤ Real.pi / 2 * (2 * dist x y + dist a b +
      dist (anglePoint x a θ) (anglePoint y b φ)) := by
  have hchord : |θ-φ| ≤ Real.pi / 2 *
      ‖Complex.exp ((θ : ℂ)*Complex.I) - Complex.exp ((φ : ℂ)*Complex.I)‖ := by
    have he : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp ((φ : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_exp,
      show ((φ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re], Real.exp_zero, one_mul]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : |(θ-φ)/2| ≤ Real.pi/2 := by rw [abs_div]; norm_num; linarith
    have hj := Real.mul_abs_le_abs_sin hh
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hj
    have hj' := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at hj'
    linarith
  have hd : ‖y-b‖ * ‖Complex.exp ((θ : ℂ)*Complex.I) - Complex.exp ((φ : ℂ)*Complex.I)‖ =
      dist (anglePoint y b θ) (anglePoint y b φ) := by
    rw [dist_eq_norm, anglePoint, anglePoint, ← norm_mul]
    congr 1
    ring
  have hm := dist_anglePoint_le x a y b θ θ
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hm
  have ht := dist_triangle (anglePoint y b θ) (anglePoint x a θ) (anglePoint y b φ)
  rw [dist_comm (anglePoint y b θ) (anglePoint x a θ)] at ht
  calc
    _ ≤ ‖y-b‖ * (Real.pi / 2 * _) := mul_le_mul_of_nonneg_left hchord (norm_nonneg _)
    _ = Real.pi / 2 * dist (anglePoint y b θ) (anglePoint y b φ) := by rw [← hd]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem dist_anglePoint_lineMap_le (x a y b : ℂ) (l u l' u' : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    dist (anglePoint x a (AffineMap.lineMap l u t)) (anglePoint y b (AffineMap.lineMap l' u' t)) ≤
      2 * dist x y + dist a b + ‖y - b‖ * (|l - l'| + |u - u'|) := by
  have hangle : |AffineMap.lineMap l u t - AffineMap.lineMap l' u' t| ≤ |l - l'| + |u - u'| := by
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    rw [show (1 - t) * l + t * u - ((1 - t) * l' + t * u') =
      (1 - t) * (l - l') + t * (u - u') by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1]))
      (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  exact (dist_anglePoint_le _ _ _ _ _ _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hangle (norm_nonneg _)) _)
private theorem contDiffAt_contactAngle_triple {x a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hba : b ≠ a) :
    ContDiffAt ℝ 1 (fun p : ℂ × ℂ × ℂ => contactAngle p.1 p.2.1 p.2.2) (x, a, b) := by
  have hne {z : ℂ} (hz : z ∈ sphere x r) : z - x ≠ 0 := by
    intro he
    have hd := mem_sphere.mp hz
    rw [dist_eq_norm, he, norm_zero] at hd
    exact hr.ne' hd.symm
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hne ha)).symm
  have hs : (b - x) / (x - a) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨(contactAngle_mem_Ioo hr ha hb hba).2.ne, div_ne_zero (hne hb) hxa⟩
  let f (p : ℂ × ℂ × ℂ) := (p.2.2 - p.1) / (p.1 - p.2.1)
  have hnum : ContDiff ℂ 1 (fun p : ℂ × ℂ × ℂ => p.2.2 - p.1) := by fun_prop
  have hden : ContDiff ℂ 1 (fun p : ℂ × ℂ × ℂ => p.1 - p.2.1) := by fun_prop
  have hf : ContDiffAt ℂ 1 f (x, a, b) := hnum.contDiffAt.div hden.contDiffAt hxa
  have hl : ContDiffAt ℂ 1 Complex.log (f (x, a, b)) :=
    (analyticAt_clog hs).contDiffAt
  have hlog : ContDiffAt ℝ 1 (Complex.log ∘ f) (x, a, b) :=
    (hl.comp (x, a, b) hf).restrict_scalars ℝ
  have him : ContDiffAt ℝ 1 (Complex.imCLM ∘ (Complex.log ∘ f)) (x, a, b) :=
    Complex.imCLM.contDiff.contDiffAt.comp (x, a, b) hlog
  convert him using 1
  funext w
  exact (Complex.log_im (f w)).symm
set_option maxHeartbeats 600000 in
theorem local_rootFarArc_matching_uniform {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    {a b : T → Plane} (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hab : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ w ∈ F s,
      ∃ w' ∈ F t, dist w w' ≤ (3 + 2 * Real.pi) * dist s t := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c (t : T) := t.val.val
  let r (t : T) := clearance P (c t)
  let β (s : T) := contactAngle (e (c s)) (e (a s)) (e (b s))
  obtain ⟨l, u, _, _, hends, hchart⟩ := exists_locally_continuous_rootFarArc_parameters
    hp hy hproper T t₀ ha.continuous hb.continuous hcontacts hab
  have hS (v : T) : e (a v) ∈ sphere (e (c v)) (r v) ∧ e (b v) ∈ sphere (e (c v)) (r v) := by
    have h₁ : a v ∈ medialContacts P (c v) := by rw [hcontacts]; simp
    have h₂ : b v ∈ medialContacts P (c v) := by rw [hcontacts]; simp
    simpa only [mem_sphere, e.isometry.dist_eq] using And.intro h₁.2 h₂.2
  have hr (v : T) : 0 < r v := clearance_pos hp.1 hproper v.val.property.1.1
  have hβ₀ : ContinuousAt β t₀ := continuousAt_contactAngle_comp (hr t₀)
    (hS t₀).1 (hS t₀).2 (fun h => hab t₀ (e.injective h))
    ((e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt)
    ((e.continuous.comp ha.continuous).continuousAt) ((e.continuous.comp hb.continuous).continuousAt)
  have hnear := Metric.tendsto_nhds.mp hβ₀ (Real.pi / 2) (half_pos Real.pi_pos)
  refine ⟨_, hchart.and hnear, fun s hs t ht w hw => ?_⟩
  have habs : |β s - β t| ≤ Real.pi := by
    have htri := dist_triangle_right (β s) (β t) (β t₀)
    have h₁ := hs.2
    have h₂ := ht.2
    rw [← Real.dist_eq]
    linarith
  have hβ := radius_mul_angle_sub_le (e (c s)) (e (a s)) (e (c t)) (e (a t)) (β s) (β t) habs
  have hend (v : T) : anglePoint (e (c v)) (e (a v)) (β v) = e (b v) :=
    anglePoint_contactAngle (hr v) (hS v).1 (hS v).2
  rw [hend, hend, e.isometry.dist_eq, e.isometry.dist_eq, e.isometry.dist_eq] at hβ
  have hb₂ : dist (b s) (b t) ≤ dist s t := by simpa using hb.dist_le_mul s t
  have ha₂ : dist (a s) (a t) ≤ dist s t := by simpa using ha.dist_le_mul s t
  change ‖e (c t) - e (a t)‖ * |β s - β t| ≤ Real.pi / 2 * (2 * dist s t + _ + _) at hβ
  change w ∈ e '' rootMedialFarArc hp hy hproper s.val at hw
  rw [hs.1.2] at hw
  obtain ⟨φ, hφ, rfl⟩ := hw
  rw [← segment_eq_Icc hs.1.1, segment_eq_image_lineMap] at hφ
  obtain ⟨v, hv, rfl⟩ := hφ
  let w' := anglePoint (e (c t)) (e (a t)) (AffineMap.lineMap (l t) (u t) v)
  have hw' : w' ∈ e '' rootMedialFarArc hp hy hproper t.val := by
    rw [ht.1.2, ← segment_eq_Icc ht.1.1]
    exact mem_image_of_mem _ (lineMap_mem_segment ℝ _ _ hv)
  have hrad : ‖e (c t) - e (a t)‖ = r t := by
    have h : a t ∈ medialContacts P t.val.val := by rw [hcontacts]; simp
    rw [← dist_eq_norm, e.isometry.dist_eq, dist_comm]
    exact mem_sphere.mp h.2
  have hd₁ : dist (e (a s)) (e (a t)) ≤ dist s t := by
    rw [e.isometry.dist_eq]
    simpa using ha.dist_le_mul s t
  have hm := dist_anglePoint_lineMap_le (e (c s)) (e (a s)) (e (c t)) (e (a t))
    (l s) (u s) (l t) (u t) hv
  rw [e.isometry.dist_eq (c s) (c t), hrad, hends] at hm
  change _ ≤ 2 * dist s t + dist (e (a s)) (e (a t)) + r t * |β s - β t| at hm
  refine ⟨w', hw', hm.trans ?_⟩
  rw [hrad] at hβ
  have hbound := mul_le_mul_of_nonneg_left (add_le_add ha₂ hb₂) Real.pi_pos.le
  nlinarith only [hd₁, hβ, hbound]
theorem exists_locally_lipschitz_rootFarArc_matching {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    {a b : T → Plane} (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hab : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ L > (0 : ℝ), ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ w ∈ F s,
      ∃ w' ∈ F t, dist w w' ≤ L * dist s t := by
  exact ⟨_, by positivity, local_rootFarArc_matching_uniform hp hy hproper T t₀ ha hb hcontacts hab⟩
theorem exists_locally_lipschitz_rootFarArc_matching_of_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ L > (0 : ℝ), ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ w ∈ F s,
      ∃ w' ∈ F t, dist w w' ≤ L * dist s t := by
  let c (t : T) : Plane := t.val.val
  have hc : LipschitzWith 1 c := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    change dist s t ≤ (1 : ℝ) * dist s t
    simp
  exact exists_locally_lipschitz_rootFarArc_matching hp hy hproper T t₀
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge a₁ a₂).comp hc)
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge b₁ b₂).comp hc)
    hcontacts hne
end
end Mo510489
end

-- === MOD: Mo510489.BishopStopping ===
section
namespace Mo510489
open Set
theorem exists_first_angle_threshold {g : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a < ε) (hb : ε ≤ g b) :
    ∃ t ∈ Ioc a b, g t = ε ∧ (∀ s ∈ Ico a t, g s < ε) ∧
      IsGreatest (g '' Icc a t) ε := by
  let F := Icc a b ∩ g ⁻¹' ({ε} : Set ℝ)
  have hF : IsCompact F := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hab hg ⟨ha.le, hb⟩
  obtain ⟨t, ht, hmin⟩ := hF.exists_isMinOn ⟨s, hs, he⟩ continuous_id.continuousOn
  have ht' : g t = ε := ht.2
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun he' => ha.ne (he'.symm ▸ ht'))
  have hbefore (s : ℝ) (hs' : s ∈ Ico a t) : g s < ε := by
    by_contra! h
    obtain ⟨w, hw, hwε⟩ := intermediate_value_Icc hs'.1
      (hg.mono (Icc_subset_Icc le_rfl (hs'.2.le.trans ht.1.2))) ⟨ha.le, h⟩
    have hFw : w ∈ F := ⟨⟨hw.1, (hw.2.trans hs'.2.le).trans ht.1.2⟩, hwε⟩
    exact (hw.2.trans_lt hs'.2).not_ge (hmin hFw)
  refine ⟨t, ⟨hat, ht.1.2⟩, ht', hbefore, ⟨⟨t, ⟨hat.le, le_rfl⟩, ht'⟩, ?_⟩⟩
  rintro _ ⟨s, hs', rfl⟩
  rcases lt_or_eq_of_le hs'.2 with h | rfl
  · exact (hbefore s ⟨hs'.1, h⟩).le
  · exact ht'.le
theorem exists_first_bishopTangentSine_threshold {x q : ℂ} (hq : q ≠ x)
    {z v : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hne : ∀ s ∈ Icc a b, z s ≠ q ∧ v s ≠ 0)
    (ha : bishopTangentSine x q (z a) (v a) < κ) (hb : κ ≤ bishopTangentSine x q (z b) (v b)) :
    ∃ t ∈ Ioc a b, bishopTangentSine x q (z t) (v t) = κ ∧
      (∀ s ∈ Ico a t, bishopTangentSine x q (z s) (v s) < κ) ∧
      IsGreatest ((fun s => bishopTangentSine x q (z s) (v s)) '' Icc a t) κ := by
  have hdata : ContinuousOn (fun s => (x, q, z s, v s)) (Icc a b) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk (hz.prodMk hv))
  have hc := continuousOn_bishopTangentSine.comp hdata (fun s hs => ⟨hq, hne s hs⟩)
  exact exists_first_angle_threshold hab hc ha hb
end Mo510489
end

-- === MOD: Mo510489.BishopAngleGrowth ===
section
namespace Mo510489
open Set Metric
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)
noncomputable section
private def signedCircularTangentSine (u q : ℂ) (p : ℂ × ℂ) : ℝ :=
  let v := bishopMobiusDeriv u q p.2 * (Complex.I * (p.2 - p.1))
  v.im / ‖v‖
private theorem contDiffAt_signedCircularTangentSine {u q : ℂ} (hqu : q ≠ u)
    {p : ℂ × ℂ} (hq : p.2 ≠ q) (hp : p.2 ≠ p.1) :
    ContDiffAt ℝ 1 (signedCircularTangentSine u q) p := by
  let D (s : ℂ × ℂ) := bishopMobiusDeriv u q s.2
  let V (s : ℂ × ℂ) := Complex.I * (s.2 - s.1)
  let W (s : ℂ × ℂ) := D s * V s
  have hD : ContDiffAt ℝ 1 D p := by
    have hnum : ContDiff ℂ 1 (fun _ : ℂ × ℂ => 2 * Complex.I * (q - u)) := contDiff_const
    have hden : ContDiff ℂ 1 (fun s : ℂ × ℂ => (s.2 - q) ^ 2) := by fun_prop
    have h : ContDiffAt ℂ 1 D p := hnum.contDiffAt.div hden.contDiffAt
      (pow_ne_zero 2 (sub_ne_zero.mpr hq))
    exact h.restrict_scalars ℝ
  have hV : ContDiff ℝ 1 V := by unfold V; fun_prop
  have hW : ContDiffAt ℝ 1 W p := hD.mul hV.contDiffAt
  have hne : W p ≠ 0 := mul_ne_zero (bishopMobiusDeriv_ne_zero hqu hq)
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hp))
  have him : ContDiffAt ℝ 1 (Complex.imCLM ∘ W) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p hW
  exact him.div (hW.norm ℝ hne) (norm_ne_zero_iff.mpr hne)
theorem exists_lipschitzOnWith_circularTangentSine {u q : ℂ} (hqu : q ≠ u)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (havoid : ∀ p ∈ K, p.2 ≠ q ∧ p.2 ≠ p.1) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun p => bishopTangentSine u q p.2 (Complex.I * (p.2 - p.1))) K := by
  have hloc : LocallyLipschitzOn K (signedCircularTangentSine u q) := by
    intro p hp
    obtain ⟨L, V, hV, hL⟩ := (contDiffAt_signedCircularTangentSine hqu
      (havoid p hp).1 (havoid p hp).2).exists_lipschitzOnWith
    exact ⟨L, V, nhdsWithin_le_nhds hV, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p hp p' hp'
  have he (s : ℂ × ℂ) : bishopTangentSine u q s.2 (Complex.I * (s.2 - s.1)) =
      |signedCircularTangentSine u q s| := by
    rw [bishopTangentSine, signedCircularTangentSine, abs_div, abs_of_nonneg (norm_nonneg _)]
  rw [he, he, Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hL.dist_le_mul p hp p' hp')
private theorem tangentSine_relative_error (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    abs (|a.im| / ‖a‖ - |b.im| / ‖b‖) ≤ 2 * ‖a-b‖ / ‖a‖ := by
  have hA := norm_pos_iff.mpr ha
  have hB := norm_pos_iff.mpr hb
  let k := |b.im| / ‖b‖
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) hB.le
  have hk' : k ≤ 1 := (div_le_one hB).mpr (Complex.abs_im_le_norm b)
  have hkb : k * ‖b‖ = |b.im| := div_mul_cancel₀ _ hB.ne'
  have hi : abs (|a.im| - |b.im|) ≤ ‖a-b‖ :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (Complex.abs_im_le_norm (a-b))
  have hn := abs_norm_sub_norm_le a b
  change abs (|a.im| / ‖a‖ - k) ≤ _
  rw [div_sub' hA.ne', abs_div, abs_of_pos hA]
  apply div_le_div_of_nonneg_right _ hA.le
  calc
    _ = |(|a.im| - |b.im|) + k * (‖b‖ - ‖a‖)| := by congr 1; linarith only [hkb]
    _ ≤ _ := abs_add_le ..
    _ ≤ 2 * ‖a-b‖ := by
      rw [abs_mul, abs_of_nonneg hk, abs_sub_comm ‖b‖ ‖a‖]
      linarith only [hi, hn, mul_le_mul_of_nonneg_right hk' (abs_nonneg (‖a‖ - ‖b‖))]
theorem bishopTangentSine_relative_error {x q z w v u : ℂ}
    (hx : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hv : v ≠ 0) (hu : u ≠ 0) :
    |bishopTangentSine x q z v - bishopTangentSine x q w u| ≤
      2 * ‖v - ((z-q)/(w-q))^2 * u‖ / ‖v‖ := by
  let D := bishopMobiusDeriv x q z
  have hD : D ≠ 0 := bishopMobiusDeriv_ne_zero hx hz
  have he : bishopMobiusDeriv x q w = D * ((z-q)/(w-q))^2 := by
    unfold D bishopMobiusDeriv
    field_simp [sub_ne_zero.mpr hz, sub_ne_zero.mpr hw]
  have h := tangentSine_relative_error (D*v) (bishopMobiusDeriv x q w*u)
    (mul_ne_zero hD hv) (mul_ne_zero (bishopMobiusDeriv_ne_zero hx hw) hu)
  apply h.trans
  rw [he, mul_assoc, ← mul_sub, norm_mul, norm_mul]
  exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr hD, norm_ne_zero_iff.mpr hv])
theorem bishopTangentSine_le_of_short_displacement {x q z w v u : ℂ}
    (hx : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hv : v ≠ 0) (hu : u ≠ 0)
    (hshort : ‖z-w‖ ≤ ‖w-q‖) :
    |bishopTangentSine x q z v - bishopTangentSine x q w u| ≤
      2 * (‖v-u‖ + 3 * (‖z-w‖ / ‖w-q‖) * ‖u‖) / ‖v‖ := by
  let r := (z-q)/(w-q)
  have hden := sub_ne_zero.mpr hw
  have he : r - 1 = (z-w)/(w-q) := by unfold r; field_simp; ring
  have hr : ‖r-1‖ = ‖z-w‖ / ‖w-q‖ := by rw [he, norm_div]
  have hsmall : ‖r-1‖ ≤ 1 := hr.trans_le ((div_le_one (norm_pos_iff.mpr hden)).mpr hshort)
  have hlarge : ‖r+1‖ ≤ 3 := by
    calc
      ‖r+1‖ = ‖(r-1)+2‖ := by ring_nf
      _ ≤ ‖r-1‖ + ‖(2 : ℂ)‖ := norm_add_le ..
      _ ≤ 3 := by rw [Complex.norm_two]; linarith
  have hfactor : ‖1-r^2‖ ≤ 3 * (‖z-w‖ / ‖w-q‖) := by
    rw [show 1-r^2 = -((r-1)*(r+1)) by ring, norm_neg, norm_mul, ← hr, mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)
  apply (bishopTangentSine_relative_error hx hz hw hv hu).trans
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ‖v-r^2*u‖ ≤ _
  rw [show v-r^2*u = (v-u)+(1-r^2)*u by ring]
  exact (norm_add_le ..).trans (by rw [norm_mul]; gcongr)
theorem circularTangentSine_le_of_short_displacement {x q z w c d : ℂ}
    (hx : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hc : z ≠ c) (hd : w ≠ d)
    (hshort : ‖z-w‖ ≤ ‖w-q‖) :
    |bishopTangentSine x q z (Complex.I*(z-c)) - bishopTangentSine x q w (Complex.I*(w-d))| ≤
      2 * ((‖z-w‖ + ‖c-d‖) + 3 * (‖z-w‖ / ‖w-q‖) * ‖w-d‖) / ‖z-c‖ := by
  have h := bishopTangentSine_le_of_short_displacement hx hz hw
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hc))
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hd)) hshort
  rw [← mul_sub, show z-c-(w-d) = (z-w)-(c-d) by ring] at h
  simp only [norm_mul, Complex.norm_I, one_mul] at h
  exact h.trans (by gcongr; exact norm_sub_le ..)
public def rootFarArcSineMax {P : Set Plane} (hp : JordanPolygon P) {y : Plane}
    (hy : y ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    (t : ↥(medialAxis P \ {y})) : ℝ :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  sSup ((fun w => bishopTangentSine (e y) q (e w)
    (Complex.I * (e w - e t.val))) '' rootMedialFarArc hp hy hproper t)
theorem rootFarArcSineMax_sub_le_of_arc_matching {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (s t : ↥(medialAxis P \ {y})) {q : ℂ} {η δ : ℝ}
    (hδ : 0 < δ) (hη : η ≤ δ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (v : ↥(medialAxis P \ {y})) := rootMedialFarArc hp hy hproper v
    q ≠ e y → q ∉ e '' F s → (∀ w ∈ e '' F t, δ ≤ dist w q) →
    (∀ z ∈ e '' F s, ∃ w ∈ e '' F t, dist z w ≤ η) →
    rootFarArcSineMax hp hy hproper q s - rootFarArcSineMax hp hy hproper q t ≤
      2 * ((η + dist s.val t.val) + 3 * (η / δ) * clearance P t.val) / clearance P s.val := by
  intro e F hq hs hg hm
  let g (v : ↥(medialAxis P \ {y})) (w : Plane) := bishopTangentSine (e y) q (e w)
    (Complex.I * (e w - e v.val))
  have hy' : y ∈ medialAxis P \ {s.val} := ⟨hy, fun h => s.property.2 h.symm⟩
  obtain ⟨z, hz, hzmax⟩ := exists_isMaxOn_bishopFarArcSine hp s.property.1 hy' hproper hq hs
  have hgreat : IsGreatest (g s '' F s) (g s z) := by
    refine ⟨mem_image_of_mem _ hz, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hzmax hw
  obtain ⟨_, ⟨w, hw, rfl⟩, hdist⟩ := hm (e z) (mem_image_of_mem _ hz)
  have hRad (v : ↥(medialAxis P \ {y})) {u : Plane} (hu : u ∈ F v) :
      ‖e u - e v.val‖ = clearance P v.val := by
    rw [← dist_eq_norm, e.isometry.dist_eq]
    exact mem_sphere.mp hu.1
  have hgap := hg (e w) (mem_image_of_mem e hw)
  have hne (v : ↥(medialAxis P \ {y})) {u : Plane} (hu : u ∈ F v) : e u ≠ e v.val := by
    apply sub_ne_zero.mp
    apply norm_pos_iff.mp
    rw [hRad v hu]
    exact clearance_pos hp.1 hproper v.property.1.1
  have h := circularTangentSine_le_of_short_displacement hq
    (fun he => hs ⟨z, hz, he⟩) (dist_pos.mp (hδ.trans_le hgap)) (hne s hz) (hne t hw)
    (by simpa only [dist_eq_norm] using hdist.trans (hη.trans hgap))
  rw [hRad s hz, hRad t hw, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    e.isometry.dist_eq (s.val) (t.val)] at h
  have hratio : dist (e z) (e w) / dist (e w) q ≤ η / δ :=
    div_le_div₀ (dist_nonneg.trans hdist) hdist hδ hgap
  have hle : g t w ≤ sSup (g t '' F t) := by
    apply le_csSup _ (mem_image_of_mem _ hw)
    refine ⟨1, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact (bishopTangentSine_mem_Icc ..).2
  change sSup (g s '' F s) - sSup (g t '' F t) ≤ _
  rw [hgreat.csSup_eq]
  apply (sub_le_sub_left hle (g s z)).trans
  apply (le_abs_self _).trans (h.trans ?_)
  gcongr <;> exact infDist_nonneg
theorem rootFarArcSineMax_sub_le_of_matching {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (s t : ↥(medialAxis P \ {y})) {q : ℂ} {η δ : ℝ}
    (hδ : 0 < δ) (hη : η ≤ δ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (v : ↥(medialAxis P \ {y})) := rootMedialFarArc hp hy hproper v
    q ≠ e y → q ∉ e '' F s → δ ≤ dist q (e t.val) - clearance P t.val →
    (∀ z ∈ e '' F s, ∃ w ∈ e '' F t, dist z w ≤ η) →
    rootFarArcSineMax hp hy hproper q s - rootFarArcSineMax hp hy hproper q t ≤
      2 * ((η + dist s.val t.val) + 3 * (η / δ) * clearance P t.val) / clearance P s.val := by
  intro e F hq hs hg hm
  apply rootFarArcSineMax_sub_le_of_arc_matching hp hy hproper s t hδ hη hq hs _ hm
  rintro _ ⟨w, hw, rfl⟩
  have h := dist_triangle q (e w) (e t.val)
  rw [dist_comm q (e w), e.isometry.dist_eq, mem_sphere.mp hw.1] at h
  linarith
theorem rootFarArcSineMax_mem_unit {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    (s : ↥(medialAxis P \ {y})) : rootFarArcSineMax hp hy hproper q s ∈ Icc 0 1 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let S := (fun w => bishopTangentSine (e y) q (e w) (Complex.I * (e w - e s.val))) '' rootMedialFarArc hp hy hproper s
  change sSup S ∈ _
  have hb : S ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨w, _, rfl⟩
    exact bishopTangentSine_mem_Icc ..
  rcases S.eq_empty_or_nonempty with he | ⟨w, hw⟩
  · simp [he]
  · exact ⟨(hb hw).1.trans (le_csSup (bddAbove_Icc.mono hb) hw),
      csSup_le ⟨w, hw⟩ fun v hv => (hb hv).2⟩
theorem rootFarArcSineMax_scaled_growth {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (s t : ↥(medialAxis P \ {y})) {q : ℂ} {D R : ℝ} (hR : 0 < R)
    (hrs : R ≤ clearance P s.val) (hd : dist s.val t.val ≤ D) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (v : ↥(medialAxis P \ {y})) := rootMedialFarArc hp hy hproper v
    q ≠ e y → q ∉ e '' F s → (∀ w ∈ e '' F t, R ≤ dist w q) →
    (∀ z ∈ e '' F s, ∃ w ∈ e '' F t, dist z w ≤ D) →
    rootFarArcSineMax hp hy hproper q s - rootFarArcSineMax hp hy hproper q t ≤ 16 * (D/R) := by
  intro e F hq hs hg hm
  by_cases hshort : D ≤ R
  · have hr : clearance P t.val ≤ clearance P s.val + dist s.val t.val := by
      rw [dist_comm]
      exact infDist_le_infDist_add_dist
    have h := rootFarArcSineMax_sub_le_of_arc_matching hp hy hproper s t hR hshort hq hs hg hm
    apply h.trans
    apply (div_le_iff₀ (hR.trans_le hrs)).mpr
    have hD := dist_nonneg.trans hd
    have he : D/R * R = D := div_mul_cancel₀ _ hR.ne'
    have h₁ := mul_le_mul_of_nonneg_left hrs (div_nonneg hD hR.le)
    have h₂ := mul_le_mul_of_nonneg_left (show clearance P t.val ≤ 2 * clearance P s.val by linarith)
      (div_nonneg hD hR.le)
    nlinarith only [he, h₁, h₂, hd]
  · have ha := (rootFarArcSineMax_mem_unit hp hy hproper q s).2
    have hb := (rootFarArcSineMax_mem_unit hp hy hproper q t).1
    have h := (one_le_div hR).mpr (le_of_not_ge hshort)
    linarith
theorem local_farArc_infDist_variation {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ,
      |infDist q (F s) - infDist q (F t)| ≤ (3 + 2 * Real.pi) * dist s t := by
  intro e F
  obtain ⟨V, hV, hm⟩ := local_rootFarArc_matching_uniform hp hy hproper T t₀ ha hb hcontacts hne
  have step {s t : T} (hs : s ∈ V) (ht : t ∈ V) (q : ℂ) :
      infDist q (F t) ≤ infDist q (F s) + (3 + 2 * Real.pi) * dist s t := by
    obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp s.val.property.1
      (show y ∈ medialAxis P \ {s.val.val} from ⟨hy, fun h => s.val.property.2 h.symm⟩) hproper
    obtain ⟨z, hz, he⟩ := (hc.image e.continuous).exists_infDist_eq_dist (hn.image e) q
    obtain ⟨w, hw, hd⟩ := hm s hs t ht z hz
    change infDist q (F s) = dist q z at he
    exact (infDist_le_dist_of_mem hw).trans ((dist_triangle q z w).trans (by rw [← he]; gcongr))
  refine ⟨V, hV, fun s hs t ht q => abs_le.mpr ?_⟩
  have h₁ := step hs ht q
  have h₂ := step ht hs q
  rw [dist_comm t s] at h₂
  constructor <;> linarith
theorem local_angle_gap_mul_farArc_scale_le {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ, q ≠ e y → q ∉ F s → q ∉ F t →
      let R := min (clearance P s.val.val) (infDist q (F t))
      0 < R ∧
        (rootFarArcSineMax hp hy hproper q s.val - rootFarArcSineMax hp hy hproper q t.val) *
          R ≤ 16 * (3 + 2 * Real.pi) * dist s t := by
  intro e F
  obtain ⟨V, hV, hm⟩ := local_rootFarArc_matching_uniform hp hy hproper T t₀ ha hb hcontacts hne
  refine ⟨V, hV, ?_⟩
  intro s hs t ht q hq hsafe hsafe' R
  obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp t.val.property.1
    (show y ∈ medialAxis P \ {t.val.val} from ⟨hy, fun h => t.val.property.2 h.symm⟩) hproper
  have hR : 0 < R := lt_min (clearance_pos hp.1 hproper s.val.property.1.1)
    (((hc.image e.continuous).isClosed.notMem_iff_infDist_pos (hn.image e)).mp hsafe')
  let D := (3 + 2 * Real.pi) * dist s t
  have hd : dist s.val.val t.val.val ≤ D := by
    change dist s t ≤ (3 + 2 * Real.pi) * dist s t
    nlinarith [mul_nonneg Real.pi_pos.le (dist_nonneg (x := s) (y := t)), dist_nonneg (x := s) (y := t)]
  have h := rootFarArcSineMax_scaled_growth hp hy hproper s.val t.val hR
    (min_le_left _ _) hd hq hsafe (fun w hw => (min_le_right _ _).trans
      (by rw [dist_comm]; exact infDist_le_dist_of_mem hw)) (hm s hs t ht)
  refine ⟨hR, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hR] at h
  simpa only [D, mul_assoc] using h
theorem local_abs_angle_gap_at_source_scale {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ, q ≠ e y → q ∉ F s →
      let R := min (clearance P s.val.val) (infDist q (F s))
      |rootFarArcSineMax hp hy hproper q s.val - rootFarArcSineMax hp hy hproper q t.val| *
        R ≤ 32 * (3 + 2 * Real.pi) * dist s t := by
  intro e F
  obtain ⟨U, hU, hdist⟩ := local_farArc_infDist_variation hp hy hproper T t₀ ha hb hcontacts hne
  obtain ⟨V, hV, hg⟩ := local_angle_gap_mul_farArc_scale_le hp hy hproper T t₀ ha hb hcontacts hne
  refine ⟨U ∩ V, Filter.inter_mem hU hV, ?_⟩
  intro s hs t ht q hq hsafe R
  let D := (3 + 2 * Real.pi) * dist s t
  let M (v : T) := rootFarArcSineMax hp hy hproper q v.val
  have hd : dist s t ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg Real.pi_pos.le (dist_nonneg (x := s) (y := t)), dist_nonneg (x := s) (y := t)]
  have hD := dist_nonneg.trans hd
  change |M s - M t| * R ≤ _
  suffices |M s - M t| * R ≤ 32 * D by simpa only [D, mul_assoc] using this
  by_cases hsmall : 2 * D < R
  · have hscale₁ : R ≤ clearance P s.val.val := min_le_left _ _
    have hscale₂ : R ≤ infDist q (F s) := min_le_right _ _
    have hgap := (abs_le.mp (hdist s hs.1 t ht.1 q)).2
    change infDist q (F s) - infDist q (F t) ≤ D at hgap
    have hrad : clearance P s.val.val ≤ clearance P t.val.val + dist s t :=
      infDist_le_infDist_add_dist
    have htsafe : q ∉ F t := by
      intro h
      have hz := infDist_le_dist_of_mem (x := q) h
      rw [dist_self] at hz
      linarith
    have h₁ := (hg s hs.2 t ht.2 q hq hsafe htsafe).2
    have h₂ := (hg t ht.2 s hs.2 q hq htsafe hsafe).2
    rw [dist_comm t s] at h₂
    change (M s - M t) * min _ _ ≤ _ at h₁
    change (M t - M s) * min _ _ ≤ _ at h₂
    have hst : R / 2 ≤ min (clearance P s.val.val) (infDist q (F t)) := le_min (by linarith) (by linarith)
    have hts : R / 2 ≤ min (clearance P t.val.val) (infDist q (F s)) := le_min (by linarith) (by linarith)
    dsimp [D]
    by_cases h : 0 ≤ M s - M t
    · rw [abs_of_nonneg h]
      nlinarith only [h₁, mul_le_mul_of_nonneg_left hst h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      nlinarith only [h₂, mul_le_mul_of_nonneg_left hts (show 0 ≤ M t - M s by linarith)]
  · have h₁ := rootFarArcSineMax_mem_unit hp hy hproper q s.val
    have h₂ := rootFarArcSineMax_mem_unit hp hy hproper q t.val
    have hab : |M s - M t| ≤ 1 := abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
    have hR : 0 ≤ R := le_min infDist_nonneg infDist_nonneg
    nlinarith only [mul_le_mul_of_nonneg_right hab hR, le_of_not_gt hsmall, hD]
theorem abs_sub_le_on_traversal {a b C : ℝ} (hab : a ≤ b) (f : Icc a b → ℝ)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∀ s ∈ U, ∀ t ∈ U,
      |f s - f t| ≤ C * dist (s : Icc a b) t) (v : Icc a b) :
    |f ⟨a, le_rfl, hab⟩ - f v| ≤ C * (v.val - a) := by
  choose V hV hbound using hlocal
  let lift (s : Icc a v.val) : Icc a b := ⟨s.val, s.property.1, s.property.2.trans v.property.2⟩
  have hc : Continuous lift := continuous_subtype_val.subtype_mk _
  let U (x : Icc a b) := lift ⁻¹' interior (V x)
  obtain ⟨t, ht, hmono, ⟨m, hm⟩, hcover⟩ := exists_monotone_Icc_subset_open_cover_Icc
    v.property.1 (c := U) (fun x => isOpen_interior.preimage hc)
    (fun z _ => mem_iUnion.mpr ⟨lift z, mem_interior_iff_mem_nhds.mpr (hV _)⟩)
  have hf (i : ℕ) : |f (lift (t 0)) - f (lift (t i))| ≤ C * ((t i).val - (t 0).val) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨j, hj⟩ := hcover i
      have hi := hmono (Nat.le_succ i)
      have h := hbound j _ (interior_subset (hj (left_mem_Icc.mpr hi))) _
        (interior_subset (hj (right_mem_Icc.mpr hi)))
      change _ ≤ C * dist (t i).val (t (i+1)).val at h
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (t i).val ≤ (t (i+1)).val from hi))] at h
      have htri := dist_triangle (f (lift (t 0))) (f (lift (t i))) (f (lift (t (i+1))))
      simp only [Real.dist_eq] at htri
      linarith only [ih, h, htri]
  have hzero : lift (t 0) = ⟨a, le_rfl, hab⟩ := Subtype.ext ht
  have hend : lift (t m) = v := Subtype.ext (hm m le_rfl)
  simpa only [hzero, hend, ht, hm m le_rfl] using hf m
theorem traversal_angle_gap_at_start_scale {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) {u v : ℝ} (huv : u ≤ v)
    {γ : Icc u v → T} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : Icc u v) := e '' rootMedialFarArc hp hy hproper (γ t).val
    let start : Icc u v := ⟨u, le_rfl, huv⟩
    let stop : Icc u v := ⟨v, huv, le_rfl⟩
    ∀ q : ℂ, q ≠ e y → q ∉ F start →
      let R := min (clearance P (γ start).val.val) (infDist q (F start))
      let M (t : Icc u v) := rootFarArcSineMax hp hy hproper q (γ t).val
      |M start - M stop| * R ≤ 64 * (3 + 2 * Real.pi) * K * (v-u) := by
  intro e F start stop q hq hsafe R M
  let L := 3 + 2 * Real.pi
  let B := L * K
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.pi_pos]
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hL) K.coe_nonneg
  have hBK : (K:ℝ) ≤ B := by simpa [B] using mul_le_mul_of_nonneg_right hL K.coe_nonneg
  have len : 0 ≤ v-u := sub_nonneg.mpr huv
  have hR : 0 ≤ R := le_min infDist_nonneg infDist_nonneg
  change _ ≤ 64 * L * K * (v-u)
  by_cases hshort : 2 * B * (v-u) < R
  · have hpos : 0 < R := lt_of_le_of_lt (by positivity) hshort
    have gap (t : Icc u v) : |infDist q (F start) - infDist q (F t)| ≤ B * (t.val-u) := by
      apply abs_sub_le_on_traversal huv (fun j => infDist q (F j)) _ t
      intro x
      obtain ⟨U, hU, h⟩ := local_farArc_infDist_variation hp hy hproper T (γ x) ha hb hcontacts hne
      refine ⟨γ ⁻¹' U, hγ.continuous.continuousAt hU, fun s hs t ht => ?_⟩
      exact (h _ hs _ ht q).trans (by dsimp [B]; rw [mul_assoc]; gcongr; exact hγ.dist_le_mul s t)
    have scale (t : Icc u v) :
        R/2 ≤ min (clearance P (γ t).val.val) (infDist q (F t)) := by
      have h₁ : R ≤ clearance P (γ start).val.val := min_le_left _ _
      have h₂ : R ≤ infDist q (F start) := min_le_right _ _
      have hr : clearance P (γ start).val.val ≤ clearance P (γ t).val.val + dist (γ start) (γ t) :=
        infDist_le_infDist_add_dist
      have hd := hγ.dist_le_mul start t
      change _ ≤ (K:ℝ) * dist u t.val at hd
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.1)] at hd
      have hg := (abs_le.mp (gap t)).2
      have hlen := mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 u) hB
      have hK := mul_le_mul_of_nonneg_right hBK (sub_nonneg.mpr t.property.1)
      apply le_min <;> linarith
    have hg : |M start - M stop| ≤ (64 * B / R) * (v-u) := by
      apply abs_sub_le_on_traversal huv M _ stop
      intro x
      obtain ⟨U, hU, h⟩ := local_abs_angle_gap_at_source_scale hp hy hproper T (γ x) ha hb hcontacts hne
      refine ⟨γ ⁻¹' U, hγ.continuous.continuousAt hU, fun s hs t ht => ?_⟩
      have hqs : q ∉ F s := by
        intro hm
        have hz := infDist_le_dist_of_mem (x := q) hm
        rw [dist_self] at hz
        linarith [(scale s).trans (min_le_right _ _)]
      have hloc := h _ hs _ ht q hq hqs
      have hscaled := mul_le_mul_of_nonneg_left (scale s) (abs_nonneg (M s - M t))
      change |M s - M t| * _ ≤ 32 * L * dist (γ s) (γ t) at hloc
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      have hd := mul_le_mul_of_nonneg_left (hγ.dist_le_mul s t) (show 0 ≤ 32*L by positivity)
      dsimp [B]
      nlinarith only [hscaled, hloc, hd]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at hg
    simpa only [B, mul_assoc] using hg
  · have hs := rootFarArcSineMax_mem_unit hp hy hproper q (γ start).val
    have ht := rootFarArcSineMax_mem_unit hp hy hproper q (γ stop).val
    have hab : |M start - M stop| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have hlarge := le_of_not_gt hshort
    have hlen := mul_nonneg hB len
    dsimp [B] at hlarge hlen
    nlinarith only [mul_le_mul_of_nonneg_right hab hR, hlarge, hlen]
theorem exists_local_rootFarArcSineMax_growth_of_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let L := 3 + 2 * Real.pi
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ,
      q ≠ e y → q ∉ e '' rootMedialFarArc hp hy hproper s.val →
      ∀ δ > (0 : ℝ), δ ≤ dist q (e t.val.val) - clearance P t.val.val →
      L * dist s t ≤ δ →
      rootFarArcSineMax hp hy hproper q s.val - rootFarArcSineMax hp hy hproper q t.val ≤
        (2 * ((L+1) + 3 * (L/δ) * clearance P t.val.val) / clearance P s.val.val) *
          dist s t := by
  intro e L
  let c (t : T) : Plane := t.val.val
  have hc : LipschitzWith 1 c := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    change dist s t ≤ (1 : ℝ) * dist s t
    simp
  obtain ⟨V, hV, hm⟩ := local_rootFarArc_matching_uniform hp hy hproper T t₀
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge a₁ a₂).comp hc)
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge b₁ b₂).comp hc)
    hcontacts hne
  refine ⟨V, hV, ?_⟩
  intro s hs t ht q hq havoid δ hδ hgap hshort
  apply (rootFarArcSineMax_sub_le_of_matching hp hy hproper s.val t.val hδ hshort
    hq havoid hgap (hm s hs t ht)).trans
  change 2 * (L * dist s t + dist s t + 3 * (L * dist s t / δ) * _) / _ ≤ _
  exact le_of_eq (by ring)
set_option maxHeartbeats 500000 in
theorem exists_locally_lipschitz_rootFarArcSineMax_of_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq₀ : clearance P t₀.val.val < dist q (Complex.orthonormalBasisOneI.repr.symm t₀.val.val)) :
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 t₀, LipschitzOnWith L
      (fun t : T => rootFarArcSineMax hp hy hproper q t.val) V := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c (t : T) : Plane := t.val.val
  let r (t : T) := clearance P (c t)
  let F (t : T) := rootMedialFarArc hp hy hproper t.val
  let g (t : T) (w : Plane) := bishopTangentSine (e y) q (e w) (Complex.I * (e w - e (c t)))
  let M (t : T) := rootFarArcSineMax hp hy hproper q t.val
  obtain ⟨L, hL, V, hV, hmatch⟩ := exists_locally_lipschitz_rootFarArc_matching_of_fixed_edges
    hp hy hproper T t₀ a₁ a₂ b₁ b₂ hcontacts hne
  have hr (t : T) : 0 < r t := clearance_pos hp.1 hproper t.val.property.1.1
  let δ := min (r t₀) (dist q (e (c t₀)) - r t₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (hr t₀) (sub_pos.mpr hq₀))
  have hδr : δ < r t₀ := (half_lt_self (lt_min (hr t₀) (sub_pos.mpr hq₀))).trans_le
    (min_le_left _ _)
  have hδq : δ < dist q (e (c t₀)) - r t₀ :=
    (half_lt_self (lt_min (hr t₀) (sub_pos.mpr hq₀))).trans_le (min_le_right _ _)
  have hc : Continuous c := continuous_subtype_val.comp continuous_subtype_val
  have hrc : Continuous r := (continuous_infDist_pt Pᶜ).comp hc
  have hrad : ∀ᶠ t in 𝓝 t₀, δ < r t := hrc.continuousAt (Ioi_mem_nhds hδr)
  have hgap : ∀ᶠ t in 𝓝 t₀, δ < dist q (e (c t)) - r t :=
    ((continuous_const.dist (e.continuous.comp hc)).sub hrc).continuousAt (Ioi_mem_nhds hδq)
  let U := V ∩ {t | δ < r t ∧ δ < dist q (e (c t)) - r t}
  have hU : U ∈ 𝓝 t₀ := by
    have hV' : ∀ᶠ t in 𝓝 t₀, t ∈ V := hV
    exact hV'.and (hrad.and hgap)
  have hqgap {t : T} (ht : t ∈ U) {w : Plane} (hw : w ∈ F t) : δ < dist (e w) q := by
    have htri := dist_triangle q (e w) (e (c t))
    rw [e.isometry.dist_eq, mem_sphere.mp hw.1, dist_comm q (e w)] at htri
    linarith [ht.2.2]
  let C := e '' closure P
  let K : Set (ℂ × ℂ) := (C ×ˢ C) ∩
    {p | δ ≤ dist p.2 q ∧ δ ≤ dist p.2 p.1}
  have hC : IsCompact C := hp.2.1.isCompact_closure.image e.continuous
  have hK : IsCompact K := (hC.prod hC).inter_right
    ((isClosed_le continuous_const (continuous_snd.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_snd.dist continuous_fst)))
  have hKavoid (p : ℂ × ℂ) (ht : p ∈ K) : p.2 ≠ q ∧ p.2 ≠ p.1 := by
    exact ⟨dist_pos.mp (hδ.trans_le ht.2.1), dist_pos.mp (hδ.trans_le ht.2.2)⟩
  obtain ⟨C₁, hC₁⟩ := exists_lipschitzOnWith_circularTangentSine hqu hK hKavoid
  have hKmem {t : T} (ht : t ∈ U) {w : Plane} (hw : w ∈ F t) : (e (c t), e w) ∈ K := by
    have hwP : w ∈ closure P := by
      apply closure_mono (ball_clearance_subset P (c t))
      rw [closure_ball _ (hr t).ne']
      exact sphere_subset_closedBall hw.1
    refine ⟨⟨mem_image_of_mem e (subset_closure t.val.property.1.1), mem_image_of_mem e hwP⟩,
      (hqgap ht hw).le, ?_⟩
    rw [e.isometry.dist_eq, mem_sphere.mp hw.1]
    exact ht.2.1.le
  have hmax {t : T} (ht : t ∈ U) : ∃ w ∈ F t, M t = g t w ∧ ∀ w' ∈ F t, g t w' ≤ M t := by
    have hy' : y ∈ medialAxis P \ {c t} := ⟨hy, fun h => t.val.property.2 h.symm⟩
    have hqno : q ∉ e '' F t := by
      rintro ⟨w, hw, he⟩
      have hd := hqgap ht hw
      rw [he, dist_self] at hd
      exact hδ.not_gt hd
    obtain ⟨w, hw, hwmax⟩ := exists_isMaxOn_bishopFarArcSine
      hp t.val.property.1 hy' hproper hqu hqno
    have he : IsGreatest (g t '' F t) (g t w) := by
      refine ⟨mem_image_of_mem _ hw, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hwmax hv
    refine ⟨w, hw, he.csSup_eq, fun v hv => ?_⟩
    change g t v ≤ sSup (g t '' F t)
    rw [he.csSup_eq]
    exact hwmax hv
  let D : ℝ≥0 := C₁ * ⟨max 1 L, (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)⟩
  have hstep {s t : T} (hs : s ∈ U) (ht : t ∈ U) : M s ≤ M t + (D : ℝ) * dist s t := by
    obtain ⟨w, hw, he, _⟩ := hmax hs
    obtain ⟨_, _, _, htmax⟩ := hmax ht
    obtain ⟨_, ⟨w', hw', rfl⟩, hdist⟩ :=
      hmatch s hs.1 t ht.1 (e w) (mem_image_of_mem e hw)
    have hb := hC₁.dist_le_mul (e (c s), e w) (hKmem hs hw)
      (e (c t), e w') (hKmem ht hw')
    change dist (g s w) (g t w') ≤ (C₁ : ℝ) *
      max (dist (e (c s)) (e (c t))) (dist (e w) (e w')) at hb
    rw [e.isometry.dist_eq] at hb
    have hpair : max (dist (c s) (c t)) (dist (e w) (e w')) ≤ max 1 L * dist s t := by
      apply max_le
      · change dist s t ≤ _
        exact (one_mul (dist s t)).symm.le.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    have hcD : (C₁ : ℝ) * (max 1 L * dist s t) = (D : ℝ) * dist s t := by
      change (C₁ : ℝ) * (max 1 L * dist s t) = ((C₁ : ℝ) * max 1 L) * dist s t
      ring
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hpair C₁.coe_nonneg)
    rw [hcD, Real.dist_eq] at hb'
    linarith [le_abs_self (g s w - g t w'), htmax w' hw']
  refine ⟨D, U, hU, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro s hs t ht
  change dist (M s) (M t) ≤ _
  rw [Real.dist_eq, abs_le]
  have hst := hstep hs ht
  have hts := hstep ht hs
  rw [dist_comm t s] at hts
  constructor <;> linarith
theorem lipschitzOnWith_runningAngleMax {g : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) :
    LipschitzOnWith L (fun t => sSup (g '' Icc a t)) (Icc a b) := by
  let A (t : ℝ) := sSup (g '' Icc a t)
  have hmax {t : ℝ} (ht : t ∈ Icc a b) : ∃ p ∈ Icc a t,
      A t = g p ∧ ∀ p' ∈ Icc a t, g p' ≤ A t := by
    obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn
      ⟨t, right_mem_Icc.mpr ht.1⟩
      (hg.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
    have he : IsGreatest (g '' Icc a t) (g p) := by
      refine ⟨mem_image_of_mem _ hp, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact h hw
    refine ⟨p, hp, he.csSup_eq, fun p' hp' => ?_⟩
    change g p' ≤ sSup (g '' Icc a t)
    rw [he.csSup_eq]
    exact h hp'
  have hmono {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      A s ≤ A t := by
    obtain ⟨p, hp, h, _⟩ := hmax hs
    obtain ⟨_, _, _, hm⟩ := hmax ht
    rw [h]
    exact hm p ⟨hp.1, hp.2.trans hst⟩
  have hstep {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      A t ≤ A s + (L : ℝ) * (t - s) := by
    obtain ⟨p, hp, h, _⟩ := hmax ht
    obtain ⟨_, _, _, hm⟩ := hmax hs
    rw [h]
    rcases le_total p s with hps | hsp
    · exact (hm p ⟨hp.1, hps⟩).trans (le_add_of_nonneg_right
        (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hst)))
    · have hdist := hg.dist_le_mul p ⟨hp.1, hp.2.trans ht.2⟩ s hs
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsp)] at hdist
      have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2 s) L.coe_nonneg
      have hgs := hm s (right_mem_Icc.mpr hs.1)
      linarith [le_abs_self (g p - g s)]
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro s hs t ht
  change dist (A s) (A t) ≤ _
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (hmono hs ht h))]
    nlinarith only [hstep hs ht h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (hmono ht hs h))]
    nlinarith only [hstep ht hs h]
theorem exists_first_angle_threshold_with_growth {g : ℝ → ℝ} {a b κ : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hg : LipschitzOnWith L g (Icc a b))
    (ha : g a < κ) (hb : κ ≤ g b) :
    ∃ t ∈ Ioc a b, g t = κ ∧ (∀ s ∈ Ico a t, g s < κ) ∧
      IsGreatest (g '' Icc a t) κ ∧ κ - g a ≤ (L : ℝ) * (t - a) := by
  obtain ⟨t, ht, h, hbefore, hmax⟩ := exists_first_angle_threshold hab hg.continuousOn ha hb
  have hd := hg.dist_le_mul t ⟨ht.1.le, ht.2⟩ a (left_mem_Icc.mpr hab)
  rw [Real.dist_eq, Real.dist_eq, h, abs_of_pos (sub_pos.mpr ha),
    abs_of_pos (sub_pos.mpr ht.1)] at hd
  exact ⟨t, ht, h, hbefore, hmax, hd⟩
theorem exists_lipschitzWith_rootFarArcSineMax_of_compact_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (hT : IsCompact T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t : T, clearance P t.val.val <
      dist q (Complex.orthonormalBasisOneI.repr.symm t.val.val)) :
    ∃ L : ℝ≥0, LipschitzWith L (fun t : T => rootFarArcSineMax hp hy hproper q t.val) := by
  let := isCompact_iff_compactSpace.mp hT
  have hloc : LocallyLipschitz (fun t : T => rootFarArcSineMax hp hy hproper q t.val) :=
    fun t => exists_locally_lipschitz_rootFarArcSineMax_of_fixed_edges hp hy hproper
      T t a₁ a₂ b₁ b₂ hcontacts hne hqu (hq t)
  obtain ⟨L, hL⟩ := (locallyLipschitzOn_univ.mpr hloc).exists_lipschitzOnWith_of_compact
    (isCompact_univ : IsCompact (univ : Set T))
  exact ⟨L, lipschitzOnWith_univ.mp hL⟩
theorem exists_first_rootFarArcSineMax_threshold_of_compact_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (hT : IsCompact T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t : T, clearance P t.val.val <
      dist q (Complex.orthonormalBasisOneI.repr.symm t.val.val))
    {a b κ : ℝ} (hab : a ≤ b) {γ : ℝ → T} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc a b))
    (ha : rootFarArcSineMax hp hy hproper q (γ a).val < κ)
    (hb : κ ≤ rootFarArcSineMax hp hy hproper q (γ b).val) :
    let g (t : ℝ) := rootFarArcSineMax hp hy hproper q (γ t).val
    ∃ L : ℝ≥0, ∃ t ∈ Ioc a b, g t = κ ∧
      (∀ s ∈ Ico a t, g s < κ) ∧ IsGreatest (g '' Icc a t) κ ∧
      κ - g a ≤ (L : ℝ) * (t - a) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_rootFarArcSineMax_of_compact_fixed_edges
    hp hy hproper T hT a₁ a₂ b₁ b₂ hcontacts hne hqu hq
  let g (t : ℝ) := rootFarArcSineMax hp hy hproper q (γ t).val
  have hg : LipschitzOnWith (L * K) g (Icc a b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    have h := (hL.dist_le_mul (γ s) (γ t)).trans
      (mul_le_mul_of_nonneg_left (hγ.dist_le_mul s hs t ht) L.coe_nonneg)
    simpa only [NNReal.coe_mul, mul_assoc] using h
  exact ⟨L * K, exists_first_angle_threshold_with_growth hab hg ha hb⟩
theorem JordanPolygon.exists_lipschitzWith_rootFarArcSineMax_on_compact_fixed_edges
    {P : Set Plane} (hp : JordanPolygon P) {y x q : Plane} (hy : y ∈ medialAxis P)
    (hx : x ∈ medialAxis P \ {y}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere y (clearance P y)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hy hx hproper)
    (T : Set ↥(medialAxis P \ {y})) (hT : IsCompact T)
    (hbranch : ∀ t : T, t.val.val ∈ connectedComponentIn (medialAxis P \ {y}) x)
    (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ L : ℝ≥0, LipschitzWith L (fun t : T => rootFarArcSineMax hp hy hproper (e q) t.val) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hqu : e q ≠ e y := by
    intro h
    have hd := mem_sphere.mp hqS
    rw [e.injective h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hy.1).ne' hd.symm
  refine exists_lipschitzWith_rootFarArcSineMax_of_compact_fixed_edges hp hy hproper
    T hT a₁ a₂ b₁ b₂ hcontacts hne hqu ?_
  intro t
  rw [e.isometry.dist_eq]
  exact lt_of_not_ge (fun h => hp.pole_avoids_closedDisks_in_medialComponent
    hy hx hproper hqS hqP hqN (hbranch t) (mem_closedBall.mpr h))
end
end Mo510489
end

-- === MOD: Mo510489.MedialContactTransitions ===
section
namespace Mo510489
open Set Metric
open scoped Topology InnerProductSpace
open OMA.S_mo_510489 (Plane)
noncomputable section
private theorem closestOnEdge_rev (x a b : Plane) :
    closestOnEdge x a b = closestOnEdge x b a := by
  by_contra h
  have ha := closestOnEdge_mem x a b
  have hb := closestOnEdge_mem x b a
  rw [segment_symm] at ha hb
  exact (dist_closestOnEdge_lt hb (fun he => h he.symm)).not_gt (dist_closestOnEdge_lt ha h)
private theorem closestOnEdge_eq_left_of_param_nonpos {x a b : Plane}
    (h : edgeProjectionParam x a b ≤ 0) : closestOnEdge x a b = a := by
  rw [closestOnEdge, min_eq_right (h.trans zero_le_one), max_eq_left h,
    AffineMap.lineMap_apply_zero]
private theorem param_nonpos_of_closestOnEdge_eq_left {x a b : Plane}
    (hab : a ≠ b) (h : closestOnEdge x a b = a) : edgeProjectionParam x a b ≤ 0 := by
  have hn : dist a b ≠ 0 := dist_ne_zero.mpr hab
  have hd : dist (closestOnEdge x a b) a = 0 := by rw [h, dist_self]
  rw [closestOnEdge, dist_lineMap_left, mul_eq_zero] at hd
  have ht := norm_eq_zero.mp (hd.resolve_right hn)
  exact le_of_not_gt (fun hp => (lt_min zero_lt_one hp).not_ge
    ((le_max_right 0 _).trans_eq ht))
private theorem closestOnEdge_normal {x a b : Plane} (hab : a ≠ b)
    (ha : closestOnEdge x a b ≠ a) (hb : closestOnEdge x a b ≠ b) :
    ⟪x - closestOnEdge x a b, b - a⟫_ℝ = 0 := by
  let t := edgeProjectionParam x a b
  have ht₀ : 0 < t := lt_of_not_ge (fun h => ha (closestOnEdge_eq_left_of_param_nonpos h))
  have ht₁ : t < 1 := lt_of_not_ge fun h => hb (by
    rw [closestOnEdge, min_eq_left h, max_eq_right zero_le_one, AffineMap.lineMap_apply_one])
  have hd : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  rw [closestOnEdge, min_eq_right ht₁.le, max_eq_right ht₀.le, AffineMap.lineMap_apply_module',
    show x - (t • (b - a) + a) = x - a - t • (b - a) by abel, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  change ⟪x - a, b - a⟫_ℝ - t * ‖b - a‖ ^ 2 = 0
  rw [show t * ‖b - a‖ ^ 2 = ⟪x - a, b - a⟫_ℝ from div_mul_cancel₀ _ hd, sub_self]
private theorem eventually_equal_contact_projections_of_shared_vertex
    {P : Set Plane} {x p a b : Plane} (hxp : x ≠ p) (hpa : p ≠ a) (hpb : p ≠ b)
    (ha : closestOnEdge x p a = p) (hb : closestOnEdge x p b = p) :
    ∀ᶠ y in 𝓝 x, closestOnEdge y p a ∈ medialContacts P y →
      closestOnEdge y p b ∈ medialContacts P y →
      closestOnEdge y p a = closestOnEdge y p b := by
  have hIfLeft {y : Plane} (hA : closestOnEdge y p a ∈ medialContacts P y)
      (hB : closestOnEdge y p b ∈ medialContacts P y) :
      (closestOnEdge y p a = p ∨ closestOnEdge y p b = p) →
        closestOnEdge y p a = closestOnEdge y p b := by
    intro h
    have hda : dist y (closestOnEdge y p a) = clearance P y :=
      (dist_comm _ _).trans (mem_sphere.mp hA.2)
    have hdb : dist y (closestOnEdge y p b) = clearance P y :=
      (dist_comm _ _).trans (mem_sphere.mp hB.2)
    rcases h with h | h
    · rw [h] at hda ⊢
      by_contra hh
      have ht := dist_closestOnEdge_lt (left_mem_segment ℝ p b) hh
      rw [hdb, hda] at ht
      exact (lt_irrefl _) ht
    · rw [h] at hdb ⊢
      by_contra hh
      have ht := dist_closestOnEdge_lt (left_mem_segment ℝ p a) (fun he => hh he.symm)
      rw [hda, hdb] at ht
      exact (lt_irrefl _) ht
  have ha₀ := param_nonpos_of_closestOnEdge_eq_left hpa ha
  have hb₀ := param_nonpos_of_closestOnEdge_eq_left hpb hb
  rcases lt_or_eq_of_le ha₀ with hlt | heA
  · have hc : Continuous (fun y : Plane => edgeProjectionParam y p a) := by
      unfold edgeProjectionParam
      fun_prop
    filter_upwards [hc.continuousAt (Iio_mem_nhds hlt)] with y hy hA hB
    exact hIfLeft hA hB (Or.inl (closestOnEdge_eq_left_of_param_nonpos hy.le))
  rcases lt_or_eq_of_le hb₀ with hlt | heB
  · have hc : Continuous (fun y : Plane => edgeProjectionParam y p b) := by
      unfold edgeProjectionParam
      fun_prop
    filter_upwards [hc.continuousAt (Iio_mem_nhds hlt)] with y hy hA hB
    exact hIfLeft hA hB (Or.inr (closestOnEdge_eq_left_of_param_nonpos hy.le))
  have haa : ⟪x - p, a - p⟫_ℝ = 0 := by
    unfold edgeProjectionParam at heA
    exact (div_eq_zero_iff.mp heA).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa.symm)))
  have hbb : ⟪x - p, b - p⟫_ℝ = 0 := by
    unfold edgeProjectionParam at heB
    exact (div_eq_zero_iff.mp heB).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpb.symm)))
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hpa.symm) hbb haa)
  have heva : ∀ᶠ y in 𝓝 x, closestOnEdge y p a ≠ a :=
    (lipschitzWith_closestOnEdge p a).continuous.continuousAt
      (isOpen_ne.mem_nhds (show closestOnEdge x p a ≠ a by rwa [ha]))
  have hevb : ∀ᶠ y in 𝓝 x, closestOnEdge y p b ≠ b :=
    (lipschitzWith_closestOnEdge p b).continuous.continuousAt
      (isOpen_ne.mem_nhds (show closestOnEdge x p b ≠ b by rwa [hb]))
  filter_upwards [heva, hevb] with y hya hyb hA hB
  by_cases hleft : closestOnEdge y p a = p ∨ closestOnEdge y p b = p
  · exact hIfLeft hA hB hleft
  push Not at hleft
  have hnA := closestOnEdge_normal hpa hleft.1 hya
  have hnB := closestOnEdge_normal hpb hleft.2 hyb
  have hkn : k ≠ 0 := by
    intro he
    rw [he, zero_smul] at hk
    exact hpb.symm (sub_eq_zero.mp hk.symm)
  rw [← hk, real_inner_smul_right, mul_eq_zero] at hnB
  have horth : ⟪closestOnEdge y p a - closestOnEdge y p b, a - p⟫_ℝ = 0 := by
    rw [show closestOnEdge y p a - closestOnEdge y p b =
      (y - closestOnEdge y p b) - (y - closestOnEdge y p a) by abel,
      inner_sub_left, hnB.resolve_left hkn, hnA, sub_self]
  let t := max 0 (min 1 (edgeProjectionParam y p a))
  let s := max 0 (min 1 (edgeProjectionParam y p b))
  have hdiff : closestOnEdge y p a - closestOnEdge y p b = (t - s * k) • (a - p) := by
    simp only [closestOnEdge, AffineMap.lineMap_apply_module']
    change (t • (a - p) + p) - (s • (b - p) + p) = _
    rw [← hk, smul_smul, sub_smul, add_sub_add_right_eq_sub]
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at horth
  have hnorm := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa.symm))
  exact sub_eq_zero.mp (by rw [hdiff, horth.resolve_right hnorm, zero_smul])
private theorem mem_endpoints_of_notMem_openSegment {a b p : Plane}
    (hp : p ∈ segment ℝ a b) (hpo : p ∉ openSegment ℝ a b) :
    p = a ∨ p = b := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  by_cases h₀ : t = 0
  · exact Or.inl (by rw [h₀, AffineMap.lineMap_apply_zero])
  by_cases h₁ : t = 1
  · exact Or.inr (by rw [h₁, AffineMap.lineMap_apply_one])
  exfalso
  apply hpo
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => h₀ h.symm), lt_of_le_of_ne ht.2 h₁⟩, rfl⟩
private theorem eventually_equal_contact_projections_of_disjoint_edges
    {P : Set Plane} (ho : IsOpen P) {x a b c d : Plane} (hx : x ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hedge : segment ℝ a b ⊆ frontier P)
    (hAB : Disjoint (openSegment ℝ a b) (segment ℝ c d))
    (hBA : Disjoint (openSegment ℝ c d) (segment ℝ a b))
    (he : closestOnEdge x a b = closestOnEdge x c d) :
    ∀ᶠ y in 𝓝 x, closestOnEdge y a b ∈ medialContacts P y →
      closestOnEdge y c d ∈ medialContacts P y →
      closestOnEdge y a b = closestOnEdge y c d := by
  let p := closestOnEdge x a b
  have hpA : p ∈ segment ℝ a b := closestOnEdge_mem _ _ _
  have hpB : p ∈ segment ℝ c d := by
    change closestOnEdge x a b ∈ segment ℝ c d
    rw [he]
    exact closestOnEdge_mem _ _ _
  have hxp : x ≠ p := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) (hedge hpA) (h ▸ hx)
  have hA := mem_endpoints_of_notMem_openSegment hpA
    (fun h => disjoint_left.mp hAB h hpB)
  have hB := mem_endpoints_of_notMem_openSegment hpB
    (fun h => disjoint_left.mp hBA h hpA)
  have orient {u v : Plane} (hne : u ≠ v) (he : p = u ∨ p = v) :
      ∃ w, p ≠ w ∧ ∀ y, closestOnEdge y u v = closestOnEdge y p w := by
    rcases he with h | h
    · exact ⟨v, h.symm ▸ hne, fun y => by rw [h]⟩
    · exact ⟨u, h.symm ▸ hne.symm, fun y => by rw [h]; exact closestOnEdge_rev y u v⟩
  obtain ⟨u, hpu, hu⟩ := orient hab hA
  obtain ⟨v, hpv, hv⟩ := orient hcd hB
  have h₁ : closestOnEdge x p u = p := (hu x).symm
  have h₂ : closestOnEdge x p v = p := (hv x).symm.trans he.symm
  filter_upwards [eventually_equal_contact_projections_of_shared_vertex
    (P := P) hxp hpu hpv h₁ h₂] with y hy
  simpa only [hu y, hv y] using hy
theorem JordanPolygon.exists_local_medialContact_separation {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ P) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ a ∈ medialContacts P y, ∀ b ∈ medialContacts P y,
      a ≠ b → ε ≤ dist a b := by
  classical
  obtain ⟨m, v, hm, _, hF, hneq, hdis⟩ := hp.exists_indexed_frontier
  let E (i : Fin m) := segment ℝ (v i.castSucc) (v i.succ)
  let f (i : Fin m) (y : Plane) := closestOnEdge y (v i.castSucc) (v i.succ)
  have hE (i : Fin m) : E i ⊆ frontier P := by
    rw [hF]
    exact subset_iUnion E i
  have hpos (ij : Fin m × Fin m) : ∃ ε > 0, ∀ᶠ y in 𝓝 x,
      f ij.1 y ∈ medialContacts P y → f ij.2 y ∈ medialContacts P y →
      f ij.1 y ≠ f ij.2 y → ε ≤ dist (f ij.1 y) (f ij.2 y) := by
    let i := ij.1
    let j := ij.2
    by_cases he : f i x = f j x
    · refine ⟨1, zero_lt_one, ?_⟩
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun y _ _ h => (h (congrArg (fun k => f k y) hij)).elim
      · have hev := eventually_equal_contact_projections_of_disjoint_edges hp.1 hx (hneq i)
          (hneq j) (hE i) (hdis i j hij) (hdis j i (fun h => hij h.symm)) he
        exact hev.mono fun y hy ha hb hn => (hn (hy ha hb)).elim
    · let ε := dist (f i x) (f j x) / 2
      have hd := dist_pos.mpr he
      have hf (k : Fin m) : Continuous (f k) :=
        (lipschitzWith_closestOnEdge (v k.castSucc) (v k.succ)).continuous
      have hc : Continuous (fun y => dist (f i y) (f j y)) := (hf i).dist (hf j)
      have hl : ∀ᶠ y in 𝓝 x, ε < dist (f i y) (f j y) :=
        hc.continuousAt (Ioi_mem_nhds (half_lt_self hd))
      exact ⟨ε, half_pos hd, hl.mono fun y hy _ _ _ => hy.le⟩
  choose ε hε hev using hpos
  have hmn : (range ε).Nonempty := ⟨ε (⟨0, by omega⟩, ⟨0, by omega⟩), mem_range_self _⟩
  obtain ⟨δ, hδ⟩ := (finite_range ε).isCompact.exists_isLeast hmn
  obtain ⟨ij, hδeq⟩ := hδ.1
  have hsv : ∀ᶠ y in 𝓝 x, ∀ ij : Fin m × Fin m,
      f ij.1 y ∈ medialContacts P y → f ij.2 y ∈ medialContacts P y →
      f ij.1 y ≠ f ij.2 y → ε ij ≤ dist (f ij.1 y) (f ij.2 y) := by
    classical
    exact (Filter.eventually_all_finite (Set.finite_univ : (univ : Set (Fin m × Fin m)).Finite)).mpr
      (fun ij _ => hev ij) |>.mono fun y hy ij => hy ij trivial
  refine ⟨δ, hδeq ▸ hε ij, ?_⟩
  filter_upwards [hsv] with y hy a ha b hb hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ ha.1)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hF ▸ hb.1)
  have hea : a = f i y := medialContact_eq_closestOnEdge hp.1 ha (hE i) hi
  have heb : b = f j y := medialContact_eq_closestOnEdge hp.1 hb (hE j) hj
  rw [hea, heb]
  exact (hδ.2 (mem_range_self (i, j))).trans
    (hy (i, j) (hea ▸ ha) (heb ▸ hb) (fun h => hne (hea.trans (h.trans heb.symm))))
theorem JordanPolygon.exists_continuous_two_contact_labels {P T : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ P) (hxT : x ∈ T)
    (htwo : ∀ y ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P y = {a, b}) :
    ∃ δ > 0, ∃ a b : ↥(T ∩ ball x δ) → Plane, Continuous a ∧ Continuous b ∧
      ∀ y, a y ≠ b y ∧ medialContacts P y.val = {a y, b y} := by
  classical
  obtain ⟨a₀, b₀, hab₀, hC₀⟩ := htwo x hxT
  obtain ⟨s, hs, hsep⟩ := hp.exists_local_medialContact_separation hx
  let ε := min (dist a₀ b₀) s / 4
  have hmin : 0 < min (dist a₀ b₀) s := lt_min (dist_pos.mpr hab₀) hs
  have hε : 0 < ε := div_pos hmin (by norm_num)
  have hsmall : 2 * ε < s := by
    have h := min_le_right (dist a₀ b₀) s
    dsimp [ε]
    linarith
  have hgap : 3 * ε < dist a₀ b₀ := by
    have h := min_le_left (dist a₀ b₀) s
    dsimp [ε]
    linarith
  obtain ⟨η, hη, hupper⟩ := hp.exists_medialContacts_subset_neighborhood (x := x) hε
  obtain ⟨η', hη', hlocal⟩ := Metric.mem_nhds_iff.mp hsep
  let δ := min η η'
  have hδ : 0 < δ := lt_min hη hη'
  let V := T ∩ ball x δ
  have hcollect (y : V) : ∃ a b : Plane,
      a ∈ ball a₀ ε ∧ b ∈ ball b₀ ε ∧ a ≠ b ∧ medialContacts P y.val = {a, b} := by
    obtain ⟨a, b, hab, he⟩ := htwo y.val y.property.1
    have ha : a ∈ medialContacts P y.val := by rw [he]; simp
    have hb : b ∈ medialContacts P y.val := by rw [he]; simp
    have hyη : dist y.val x < η := (mem_ball.mp y.property.2).trans_le (min_le_left _ _)
    have hyη' : y.val ∈ ball x η' :=
      mem_ball.mpr ((mem_ball.mp y.property.2).trans_le (min_le_right _ _))
    have habsep := hlocal hyη' a ha b hb hab
    have hchoose {z : Plane} (hz : z ∈ medialContacts P y.val) :
        z ∈ ball a₀ ε ∨ z ∈ ball b₀ ε := by
      obtain ⟨w, hw, hzw⟩ := hupper hyη hz
      rw [hC₀] at hw
      rcases (mem_insert_iff.mp hw) with rfl | hw
      · exact Or.inl (mem_ball.mpr hzw)
      · have hw' := mem_singleton_iff.mp hw
        exact Or.inr (mem_ball.mpr (hw' ▸ hzw))
    have hcannot {z : Plane} (ha : a ∈ ball z ε) (hb : b ∈ ball z ε) : False := by
      have htri := dist_triangle a z b
      rw [dist_comm z b] at htri
      linarith [mem_ball.mp ha, mem_ball.mp hb]
    rcases hchoose ha with ha | ha <;> rcases hchoose hb with hb | hb
    · exact (hcannot ha hb).elim
    · exact ⟨a, b, ha, hb, hab, he⟩
    · exact ⟨b, a, hb, ha, (fun h => hab h.symm), he.trans (pair_comm _ _)⟩
    · exact (hcannot ha hb).elim
  choose a b ha hb hne he using hcollect
  have hcross {u v : Plane} (hu : u ∈ ball a₀ ε) (hv : v ∈ ball b₀ ε) :
      ε ≤ dist u v := by
    have htri₁ := dist_triangle a₀ u b₀
    have htri₂ := dist_triangle u v b₀
    rw [dist_comm a₀ u] at htri₁
    linarith [mem_ball.mp hu, mem_ball.mp hv]
  refine ⟨δ, hδ, a, b, ?_, ?_, fun y => ⟨hne y, he y⟩⟩
  · rw [continuous_iff_continuousAt]
    intro y
    apply Metric.continuousAt_iff.mpr
    intro κ hκ
    obtain ⟨η, hη, hlocal⟩ := hp.exists_medialContacts_subset_neighborhood (x := y.val)
      (lt_min hκ hε)
    refine ⟨η, hη, fun z hz => ?_⟩
    have hzA : a z ∈ medialContacts P z.val := by rw [he]; simp
    obtain ⟨w, hw, hd⟩ := hlocal (show dist z.val y.val < η from hz) hzA
    rw [he] at hw
    rcases mem_insert_iff.mp hw with h | h
    · exact (h ▸ hd).trans_le (min_le_left _ _)
    · have hh := mem_singleton_iff.mp h
      have hd' : dist (a z) (b y) < ε := (hh ▸ hd).trans_le (min_le_right _ _)
      exact ((hcross (ha z) (hb y)).not_gt hd').elim
  · rw [continuous_iff_continuousAt]
    intro y
    apply Metric.continuousAt_iff.mpr
    intro κ hκ
    obtain ⟨η, hη, hlocal⟩ := hp.exists_medialContacts_subset_neighborhood (x := y.val)
      (lt_min hκ hε)
    refine ⟨η, hη, fun z hz => ?_⟩
    have hzB : b z ∈ medialContacts P z.val := by rw [he]; simp
    obtain ⟨w, hw, hd⟩ := hlocal (show dist z.val y.val < η from hz) hzB
    rw [he] at hw
    rcases mem_insert_iff.mp hw with h | h
    · have hd' : dist (b z) (a y) < ε := (h ▸ hd).trans_le (min_le_right _ _)
      rw [dist_comm] at hd'
      exact ((hcross (ha y) (hb z)).not_gt hd').elim
    · have hh := mem_singleton_iff.mp h
      exact (hh ▸ hd).trans_le (min_le_left _ _)
theorem exists_farArc_parameters_across_contact_switch {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y}))
    (t₀ : ↥(medialAxis P \ {y})) (ht₀ : t₀ ∈ T)
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ U ⊆ T, U ∈ 𝓝[T] t₀ ∧ ∃ u₀ : U, u₀.val = t₀ ∧
      ∃ a : U → Plane, ∃ l u : U → ℝ, Continuous a ∧ Continuous l ∧ Continuous u ∧
        ∀ᶠ t in 𝓝 u₀, l t ≤ u t ∧
          e '' rootMedialFarArc hp hy hproper t.val =
            anglePoint (e t.val.val) (e (a t)) '' Icc (l t) (u t) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let X := ↥(medialAxis P \ {y})
  let A : Set Plane := (Subtype.val : X → Plane) '' T
  have ha₀ : t₀.val ∈ A := mem_image_of_mem _ ht₀
  have htwo' : ∀ u ∈ A, ∃ a b : Plane, a ≠ b ∧ medialContacts P u = {a, b} := by
    rintro _ ⟨t, ht, rfl⟩
    exact htwo t ht
  obtain ⟨δ, hδ, a, b, ha, hb, hlabel⟩ := hp.exists_continuous_two_contact_labels
    t₀.property.1.1 ha₀ htwo'
  let U : Set X := T ∩ (Subtype.val : X → Plane) ⁻¹' ball t₀.val δ
  have hU : U ∈ 𝓝[T] t₀ := by
    exact inter_mem_nhdsWithin T
      (continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ hδ))
  let u₀ : U := ⟨t₀, ht₀, mem_ball_self hδ⟩
  let f (t : U) : ↥(A ∩ ball t₀.val δ) :=
    ⟨t.val.val, mem_image_of_mem _ t.property.1, t.property.2⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨l, u, hl, hu, _, hparams⟩ := exists_locally_continuous_rootFarArc_parameters hp hy
    hproper U u₀ (ha.comp hf) (hb.comp hf) (fun t => (hlabel (f t)).2)
    (fun t h => (hlabel (f t)).1 h.symm)
  exact ⟨U, inter_subset_left, hU, u₀, rfl, a ∘ f, l, u, ha.comp hf, hl, hu, hparams⟩
set_option maxHeartbeats 450000 in
theorem exists_continuousAt_rootFarArcSineMax_across_contact_switch {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : ↥(medialAxis P \ {y})) (ht₀ : t₀ ∈ T)
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b})
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t ∈ T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t) :
    ∃ U ⊆ T, U ∈ 𝓝[T] t₀ ∧ ∃ u₀ : U, u₀.val = t₀ ∧
      ContinuousAt (fun t : U => rootFarArcSineMax hp hy hproper q t.val) u₀ := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨U, hUT, hU, u₀, hu₀, a, l, u, ha, hl, hu, hparam⟩ :=
    exists_farArc_parameters_across_contact_switch hp hy hproper T t₀ ht₀ htwo
  let c (t : U) : Plane := t.val.val
  let F (t : U) := rootMedialFarArc hp hy hproper t.val
  let M (t : U) := rootFarArcSineMax hp hy hproper q t.val
  let g (t : U) (w : Plane) := bishopTangentSine (e y) q (e w) (Complex.I * (e w - e (c t)))
  have hc : Continuous c := continuous_subtype_val.comp continuous_subtype_val
  have hmax (t : U) : ∃ w ∈ F t, M t = g t w ∧ ∀ w' ∈ F t, g t w' ≤ M t := by
    have hy' : y ∈ medialAxis P \ {c t} := ⟨hy, fun h => t.val.property.2 h.symm⟩
    obtain ⟨w, hw, hm⟩ := exists_isMaxOn_bishopFarArcSine hp t.val.property.1 hy'
      hproper hqu (hq t.val (hUT t.property))
    have he : IsGreatest (g t '' F t) (g t w) := by
      refine ⟨mem_image_of_mem _ hw, ?_⟩
      rintro _ ⟨p, hp', rfl⟩
      exact hm hp'
    refine ⟨w, hw, he.csSup_eq, fun p hp' => ?_⟩
    change g t p ≤ sSup (g t '' F t)
    rw [he.csSup_eq]
    exact hm hp'
  refine ⟨U, hUT, hU, u₀, hu₀, ?_⟩
  change Filter.Tendsto M (𝓝 u₀) (𝓝 (M u₀))
  apply tendsto_order.mpr
  constructor
  · intro k hk
    obtain ⟨w, hw, he, _⟩ := hmax u₀
    obtain ⟨hlu, hF₀⟩ := hparam.self_of_nhds
    have hwE : e w ∈ anglePoint (e (c u₀)) (e (a u₀)) '' Icc (l u₀) (u u₀) := by
      rw [← hF₀]
      exact mem_image_of_mem e hw
    obtain ⟨θ, hθ, hew⟩ := hwE
    rw [← segment_eq_Icc hlu, segment_eq_image_lineMap] at hθ
    obtain ⟨s, hs, rfl⟩ := hθ
    let z (t : U) := anglePoint (e (c t)) (e (a t)) (AffineMap.lineMap (l t) (u t) s)
    have hz : Continuous z := by
      unfold z anglePoint
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      fun_prop
    have hz₀ : z u₀ = e w := hew
    let Q (t : U) := (e y, q, z t, Complex.I * (z t - e (c t)))
    have hQ : Continuous Q := continuous_const.prodMk (continuous_const.prodMk
      (hz.prodMk (continuous_const.mul (hz.sub (e.continuous.comp hc)))))
    let S : Set (ℂ × ℂ × ℂ × ℂ) :=
      {p | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0}
    have hS : IsOpen S :=
      (isClosed_eq continuous_snd.fst continuous_fst).isOpen_compl.inter
      ((isClosed_eq continuous_snd.snd.fst continuous_snd.fst).isOpen_compl.inter
        (isClosed_eq continuous_snd.snd.snd continuous_const).isOpen_compl)
    have hQ₀ : Q u₀ ∈ S := by
      change q ≠ e y ∧ z u₀ ≠ q ∧ Complex.I * (z u₀ - e (c u₀)) ≠ 0
      rw [hz₀]
      refine ⟨hqu, fun heq => hq u₀.val (hUT u₀.property) ⟨w, hw, heq⟩,
        mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)⟩
      intro heq
      have hd := mem_sphere.mp hw.1
      rw [e.injective heq, dist_self] at hd
      exact (clearance_pos hp.1 hproper u₀.val.property.1.1).ne' hd.symm
    let G (t : U) := bishopTangentSine (e y) q (z t) (Complex.I * (z t - e (c t)))
    have hG : ContinuousAt G u₀ := by
      change ContinuousAt ((fun p : ℂ × ℂ × ℂ × ℂ =>
        bishopTangentSine p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ Q) u₀
      exact ContinuousAt.comp
        (continuousOn_bishopTangentSine.continuousAt (hS.mem_nhds hQ₀)) hQ.continuousAt
    have hkG : k < G u₀ := by
      change k < bishopTangentSine (e y) q (z u₀) (Complex.I * (z u₀ - e (c u₀)))
      rw [hz₀]
      change k < g u₀ w
      rwa [← he]
    have hev : ∀ᶠ t in 𝓝 u₀, k < G t := hG (Ioi_mem_nhds hkG)
    filter_upwards [hparam, hev] with t ht hkt
    have hsample : z t ∈ e '' F t := by
      rw [ht.2, ← segment_eq_Icc ht.1]
      exact mem_image_of_mem _ (lineMap_mem_segment ℝ _ _ hs)
    obtain ⟨w', hw', he'⟩ := hsample
    obtain ⟨_, _, _, hupper⟩ := hmax t
    change k < bishopTangentSine (e y) q (z t) (Complex.I * (z t - e (c t))) at hkt
    rw [← he'] at hkt
    exact hkt.trans_le (hupper w' hw')
  · intro k hk
    have hclosed := isClosed_superlevel_rootFarArcSineMax hp hy hproper hqu U
      (fun t => hq t.val (hUT t.property)) k
    exact Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds (not_le.mpr hk))
      (fun t ht => lt_of_not_ge (show ¬ k ≤ M t from ht))
theorem continuousOn_rootFarArcSineMax_of_two_contacts {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y}))
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b})
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t ∈ T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t) :
    ContinuousOn (rootFarArcSineMax hp hy hproper q) T := by
  intro t₀ ht₀
  obtain ⟨U, _, hU, u₀, rfl, hc⟩ :=
    exists_continuousAt_rootFarArcSineMax_across_contact_switch hp hy hproper
      T t₀ ht₀ htwo hqu hq
  exact ((continuousWithinAt_iff_continuousAt_domRestrict
    (rootFarArcSineMax hp hy hproper q) u₀.property).mpr hc).mono_of_mem_nhdsWithin hU
theorem exists_first_rootFarArcSineMax_threshold_across_contact_switch
    {P : Set Plane} (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y}))
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b})
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t ∈ T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t)
    {a b κ : ℝ} (hab : a ≤ b) {γ : ℝ → ↥(medialAxis P \ {y})}
    (hγ : ContinuousOn γ (Icc a b)) (hγT : MapsTo γ (Icc a b) T)
    (ha : rootFarArcSineMax hp hy hproper q (γ a) < κ)
    (hb : κ ≤ rootFarArcSineMax hp hy hproper q (γ b)) :
    let g (t : ℝ) := rootFarArcSineMax hp hy hproper q (γ t)
    ∃ t ∈ Ioc a b, g t = κ ∧ (∀ s ∈ Ico a t, g s < κ) ∧
      IsGreatest (g '' Icc a t) κ :=
  exists_first_angle_threshold hab
    ((continuousOn_rootFarArcSineMax_of_two_contacts hp hy hproper T htwo hqu hq).comp hγ hγT)
    ha hb
end
end Mo510489
end

-- === MOD: Mo510489.BishopContactStopDistance ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem half_chord_le_dist_rotation_pole (x m : ℂ) {δ t : ℝ}
    (hδ : δ ≤ Real.pi) (ht : t ∈ Icc (-δ) δ) :
    dist (supportCircleRotation x m (-δ)) (supportCircleRotation x m δ) / 2 ≤
      dist (supportCircleRotation x m t) (x - (m - x)) := by
  let f := supportCircleRotation x m
  let q := x - (m - x)
  have hd (s : ℝ) : dist (f s) q =
      ‖m - x‖ * ‖Complex.exp ((s : ℂ) * Complex.I) + 1‖ := by
    rw [dist_eq_norm, ← norm_mul]
    congr 1
    dsimp only [f,q]
    rw [supportCircleRotation_apply]
    ring
  have hs (s : ℝ) : ‖Complex.exp ((s : ℂ) * Complex.I) + 1‖ ^ 2 =
      2 + 2 * Real.cos s := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.norm_exp]
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    norm_num
  have hcomp (s : ℝ) (he : Real.cos s = Real.cos δ) : dist (f s) q ≤ dist (f t) q := by
    rw [hd, hd]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hs, hs, he]
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hδ (abs_le.mpr ht)
    rw [Real.cos_abs] at h
    linarith
  have h := dist_triangle_right (f (-δ)) (f δ) q
  change dist (f (-δ)) (f δ) / 2 ≤ dist (f t) q
  linarith [hcomp (-δ) (Real.cos_neg _), hcomp δ rfl]
theorem rootFarArc_exists_nearArc_sample {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) (hclose : dist x y.val < clearance P x)
    {z : Plane} (hz : z ∈ rootMedialFarArc hp hx hproper y) :
    ∃ w ∈ closure (medialNearArc hp hx y.property hproper),
      w ∈ sphere x (clearance P x) ∧ dist z w ≤ 2 * dist x y.val := by
  let R := clearance P x
  let r := clearance P y.val
  have hpos := clearance_pos hp.1 hproper hx.1
  have hr := clearance_pos hp.1 hproper y.property.1.1
  have hzS : z ∈ sphere y.val r := hz.1
  have hout : R ≤ dist z x := by
    by_contra! h
    have hin : z ∈ ball x R := mem_ball.mpr h
    exact hz.2 (mem_medialNearArc_of_mem_closedBall hp y.property.1
      ⟨hx, fun he => y.property.2 he.symm⟩ hproper (ball_clearance_subset P x hin) hzS
      (ball_subset_closedBall hin))
  obtain ⟨w, hw, he⟩ := (convex_segment y.val z).isPreconnected.intermediate_value
    (left_mem_segment ℝ y.val z) (right_mem_segment ℝ y.val z)
    (f := fun v => dist v x) (continuous_id.dist continuous_const).continuousOn
    (show R ∈ Icc (dist y.val x) (dist z x) from
      ⟨by simpa only [dist_comm y.val x] using hclose.le, hout⟩)
  have hwS : w ∈ sphere x R := mem_sphere.mpr he
  have hsum := dist_add_dist_of_mem_segment hw
  rw [dist_comm y.val z, mem_sphere.mp hzS] at hsum
  have hdist := dist_triangle w y.val x
  change dist w x = R at he
  rw [he, dist_comm w y.val, dist_comm y.val x] at hdist
  obtain ⟨hrlt, hRlt⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx y.property.1
    (fun he => y.property.2 he.symm)
  have hcap : sphere x R ∩ ball y.val r ⊆ medialNearArc hp hx y.property hproper := by
    intro u hu
    exact mem_medialNearArc_of_mem_closedBall hp hx y.property hproper
      (ball_clearance_subset P y.val hu.2) hu.1 (ball_subset_closedBall hu.2)
  have hcl := closure_mono hcap
  rw [closure_sphere_inter_ball hpos hr (fun he => y.property.2 he.symm)
    (by linarith) hRlt hrlt] at hcl
  refine ⟨w, hcl ⟨hwS, mem_closedBall.mpr ?_⟩, hwS, ?_⟩
  · rw [dist_comm]
    linarith [show 0 ≤ dist w z from dist_nonneg]
  · rw [dist_comm]
    change r < R + dist x y.val at hrlt
    linarith
private theorem short_angle_bound {x y q z w : ℂ} {R r d h : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hR : 0 < R) (hr : 0 < r) (hd : 0 < d)
    (hh : 0 ≤ h) (hshort : 4*h < d) (hdR : d ≤ 2*R) (hRr : R ≤ r+h)
    (hrz : ‖z-y‖ = r) (hRw : ‖w-x‖ = R) (hRq : ‖q-x‖ = R)
    (hxy : ‖y-x‖ = h) (hzw : ‖z-w‖ ≤ 2*h) (hgap : d/2 ≤ ‖w-q‖) :
    bishopTangentSine x q z (Complex.I*(z-y)) ≤ 72*h/d := by
  have hp : 0 < ‖w-q‖ := by linarith
  have hwn : w ≠ q := sub_ne_zero.mp (norm_pos_iff.mp hp)
  have hzn : z ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hrz ▸ hr))
  have hcn : w ≠ x := sub_ne_zero.mp (norm_pos_iff.mp (hRw ▸ hR))
  have hbound := circularTangentSine_le_of_short_displacement hq hz hwn hzn hcn
    (hzw.trans (by linarith))
  have hzero : bishopTangentSine x q w (Complex.I*(w-x)) = 0 := by
    rw [bishopTangentSine_eq_radialProjection hq hwn (hRw.trans hRq.symm)]
    simp [Complex.mul_re, Complex.mul_im]
    ring_nf
    simp
  rw [hzero, sub_zero, abs_of_nonneg (bishopTangentSine_mem_Icc ..).1,
    hrz, hRw, hxy] at hbound
  have hratio : ‖z-w‖ / ‖w-q‖ ≤ (2*h)/(d/2) :=
    div_le_div₀ (by positivity) hzw (by positivity) hgap
  apply hbound.trans
  apply (div_le_iff₀ hr).mpr
  calc
    2 * ((‖z-w‖ + h) + 3 * (‖z-w‖ / ‖w-q‖) * R)
        ≤ 2 * ((2*h+h) + 3*((2*h)/(d/2))*R) := by gcongr
    _ ≤ (72*h/d)*r := by
      field_simp [hd.ne']
      have h₁ : h*d ≤ h*(2*R) := mul_le_mul_of_nonneg_left hdR hh
      have h₂ : h*R ≤ h*(2*r) := mul_le_mul_of_nonneg_left (by linarith) hh
      nlinarith only [h₁,h₂]
private theorem rootFarArcSineMax_mul_scale_le {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) {d : ℝ} (hd₀ : 0 ≤ d) (hdR : d ≤ 2*clearance P x) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ q ∈ sphere (e x) (clearance P x),
      (∀ w ∈ closure (medialNearArc hp hx y.property hproper), d/2 ≤ dist (e w) q) →
      rootFarArcSineMax hp hx hproper q y * d ≤ 72 * dist x y.val := by
  intro e q hqS hgap
  let h := dist x y.val
  let R := clearance P x
  let r := clearance P y.val
  have h₀ : 0 ≤ h := dist_nonneg
  have hsine := rootFarArcSineMax_mem_unit hp hx hproper q y
  by_cases hs : 4*h < d
  swap
  · exact (mul_le_mul_of_nonneg_right hsine.2 hd₀).trans (by change 1*d ≤ 72*h; linarith)
  have hd : 0 < d := by linarith
  have hr := clearance_pos hp.1 hproper y.property.1.1
  have hR := clearance_pos hp.1 hproper hx.1
  have hshort : h < R := by change d ≤ 2*R at hdR; linarith
  have hRq : ‖q-e x‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hqS
  have hq : q ≠ e x := sub_ne_zero.mp (norm_pos_iff.mp (hRq ▸ hR))
  have hRc : R ≤ r+h := by
    change clearance P x ≤ clearance P y.val + dist x y.val
    exact infDist_le_infDist_add_dist (s := Pᶜ) (x := x) (y := y.val)
  have hpoint (z : Plane) (hz : z ∈ rootMedialFarArc hp hx hproper y) :
      bishopTangentSine (e x) q (e z) (Complex.I*(e z-e y.val)) ≤ 72*h/d := by
    obtain ⟨w, hwN, hwS, hzw⟩ := rootFarArc_exists_nearArc_sample hp hx hproper y hshort hz
    have hg := hgap w hwN
    have hzq : e z ≠ q := by
      intro he
      have hv : dist (e w) q ≤ 2*h := by
        rw [← he, e.isometry.dist_eq, dist_comm]
        exact hzw
      linarith
    apply short_angle_bound hq hzq hR hr hd h₀ hs hdR hRc
    · rw [← dist_eq_norm, e.isometry.dist_eq]
      exact mem_sphere.mp hz.1
    · rw [← dist_eq_norm, e.isometry.dist_eq]
      exact mem_sphere.mp hwS
    · exact hRq
    · rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    · rw [← dist_eq_norm,e.isometry.dist_eq]
      exact hzw
    · rwa [← dist_eq_norm]
  change sSup (_ '' _) * d ≤ 72*h
  apply (le_div_iff₀ hd).mp
  apply csSup_le
  · exact (medialFarArc_compact_nonempty hp y.property.1
      ⟨hx, fun he => y.property.2 he.symm⟩ hproper).2.image _
  · rintro _ ⟨z,hz,rfl⟩
    exact hpoint z hz
private theorem rootFarArcSineMax_mul_shifted_scale_le {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ (m : ℂ) (δ : ℝ), m ∈ sphere (e x) (clearance P x) → δ ∈ Ioo 0 Real.pi →
      e '' medialNearArc hp hx y.property hproper =
        supportCircleRotation (e x) m '' Ioo (-δ) δ →
      let f := supportCircleRotation (e x) m
      let q₀ := e x - (m-e x)
      ∀ q ∈ sphere (e x) (clearance P x), ∀ d ≥ (0 : ℝ),
        d + 2 * dist q q₀ ≤ dist (f (-δ)) (f δ) →
        rootFarArcSineMax hp hx hproper q y * d ≤ 72 * dist x y.val := by
  intro e m δ hm hδ hN f q₀ q hq d hd hs
  let R := clearance P x
  have hnm : ‖m-e x‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hRf (t : ℝ) : dist (f t) (e x) = R := by
    change dist (supportCircleRotation _ _ _) _ = _
    simp [dist_eq_norm, supportCircleRotation_apply, Complex.norm_exp, Complex.mul_re, hnm]
  have htri := dist_triangle_right (f (-δ)) (f δ) (e x)
  rw [hRf,hRf] at htri
  have hqn : 0 ≤ dist q q₀ := dist_nonneg
  apply rootFarArcSineMax_mul_scale_le hp hx hproper y hd (by change d ≤ 2*R; linarith) q hq
  have hfc : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hlim : e '' closure (medialNearArc hp hx y.property hproper) ⊆ f '' Icc (-δ) δ := by
    apply (image_closure_subset_closure_image e.continuous).trans
    rw [hN]
    exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hfc).isClosed
  intro w hw
  obtain ⟨t,ht,het⟩ := hlim (mem_image_of_mem e hw)
  have hg := half_chord_le_dist_rotation_pole (e x) m hδ.2.le ht
  change dist (f (-δ)) (f δ) / 2 ≤ dist (f t) q₀ at hg
  rw [het] at hg
  linarith [dist_triangle (e w) q q₀]
theorem rootFarArcSineMax_mul_contact_chord_le {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ (m : ℂ) (δ : ℝ), m ∈ sphere (e x) (clearance P x) → δ ∈ Ioo 0 Real.pi →
      e '' medialNearArc hp hx y.property hproper =
        supportCircleRotation (e x) m '' Ioo (-δ) δ →
      let f := supportCircleRotation (e x) m
      let q := e x - (m-e x)
      rootFarArcSineMax hp hx hproper q y * dist (f (-δ)) (f δ) ≤
        72 * dist x y.val := by
  intro e m δ hm hδ hN f q
  apply rootFarArcSineMax_mul_shifted_scale_le hp hx hproper y m δ hm hδ hN q
    (antipodal_mem_supportCircle hm) _ dist_nonneg
  change dist (f (-δ)) (f δ) + 2 * dist q q ≤ dist (f (-δ)) (f δ)
  simp
theorem rootFarArcSineMax_mul_contact_chord_le_perturbed {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ (m : ℂ) (δ : ℝ), m ∈ sphere (e x) (clearance P x) → δ ∈ Ioo 0 Real.pi →
      e '' medialNearArc hp hx y.property hproper =
        supportCircleRotation (e x) m '' Ioo (-δ) δ →
      let f := supportCircleRotation (e x) m
      let q₀ := e x - (m-e x)
      ∀ q ∈ sphere (e x) (clearance P x), dist q q₀ ≤ dist (f (-δ)) (f δ)/8 →
        rootFarArcSineMax hp hx hproper q y * dist (f (-δ)) (f δ) ≤
          96 * dist x y.val := by
  intro e m δ hm hδ hN f q₀ q hq hclose
  let d := dist (f (-δ)) (f δ)
  have hd : 0 ≤ d := dist_nonneg
  have hbound := rootFarArcSineMax_mul_shifted_scale_le hp hx hproper y m δ hm hδ hN q hq
    (3*d/4) (by positivity) (by change 3*d/4 + 2*dist q q₀ ≤ d; linarith)
  change rootFarArcSineMax hp hx hproper q y * d ≤ 96 * dist x y.val
  linarith
theorem JordanPolygon.exists_branch_pole_with_contact_chord_bound {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := medialNearArc hp hx y.property hproper
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let d := dist (f (-δ)) (f δ)
      e '' N = f '' Ioo (-δ) δ ∧ f (-δ) ∈ e '' medialContacts P x ∧
      f δ ∈ e '' medialContacts P x ∧ f (-δ) ≠ f δ ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
        dist (e q) (e x - (m-e x)) < d/8 ∧ q ∉ closure N ∧
        (∃ l u : ℝ, l < u ∧ bishopMobius (e x) (e q) '' (e '' N) = Complex.ofReal '' Ioo l u) ∧
        ∀ z : ↥(medialAxis P \ {x}), z.val ∈ connectedComponentIn (medialAxis P \ {x}) y.val →
          q ∉ closedBall z.val (clearance P z.val) ∧
          rootFarArcSineMax hp hx hproper (e q) z * d ≤ 96 * dist x z.val := by
  intro e N
  obtain ⟨m,hm,δ,hδ,hN,hl,hu,hne,hanti⟩ := exists_medialNearArc_rotation hp hx y.property hproper
  let f := supportCircleRotation (e x) m
  let d := dist (f (-δ)) (f δ)
  let q₀ := e x - (m-e x)
  have hq₀S : e.symm q₀ ∈ sphere x (clearance P x) := by
    rw [mem_sphere, ← e.isometry.dist_eq, e.apply_symm_apply]
    exact mem_sphere.mp (antipodal_mem_supportCircle hm)
  have hc : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : closure (e '' N) ⊆ f '' Icc (-δ) δ := by
    change closure (e '' medialNearArc hp hx y.property hproper) ⊆ _
    rw [hN]
    exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hc).isClosed
  have hout : e.symm q₀ ∉ closure N := by
    intro h
    exact hanti (hcl (image_closure_subset_closure_image e.continuous
      ⟨e.symm q₀,h,e.apply_symm_apply q₀⟩))
  have hd : 0 < d := dist_pos.mpr hne
  obtain ⟨q,hq,hclose,hNq,hdis⟩ := hp.exists_nearby_pole_avoiding_medialComponent
    hx y.property hproper hq₀S hout (show 0 < d/8 by positivity)
  have hqS : e q ∈ sphere (e x) (clearance P x) := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp hq.1
  have hdist : dist (e q) q₀ < d/8 := by
    rw [← e.apply_symm_apply q₀, e.isometry.dist_eq]
    exact hclose
  have hav : e q ∉ closure (e '' N) := by
    intro h
    have hq' := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm h)
    rw [e.symm_apply_apply, ← image_comp, e.symm_comp_self, image_id] at hq'
    exact hNq hq'
  refine ⟨m,hm,δ,hδ,hN,hl,hu,hne,q,hq,hdist,hNq,
    bishopMobius_image_medialNearArc_of_pole_off_closure hp hx y.property hproper (e q) hqS hav,?_⟩
  intro z hz
  have heq := (medialNearArc_eq_iff_puncturedMedialComponent hp hx y.property z.property
    hproper).mpr hz
  exact ⟨hdis z.val hz,rootFarArcSineMax_mul_contact_chord_le_perturbed hp hx hproper z
    m δ hm hδ (heq ▸ hN) (e q) hqS hdist.le⟩
theorem JordanPolygon.exists_local_bishop_stop_distance {P : Set Plane}
    (hp : JordanPolygon P) {p : Plane} (hpP : p ∈ P) (hproper : P ≠ univ)
    {κ : ℝ} (hκ : 0 < κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ ε > 0, ∀ᶠ x in nhds p, ∀ (hx : x ∈ medialAxis P)
      (y : ↥(medialAxis P \ {x})),
      ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
        e '' medialNearArc hp hx y.property hproper =
          supportCircleRotation (e x) m '' Ioo (-δ) δ ∧
        ∀ z : ↥(medialAxis P \ {x}), z.val ∈ connectedComponentIn (medialAxis P \ {x}) y.val →
          κ ≤ rootFarArcSineMax hp hx hproper (e x - (m-e x)) z → ε ≤ dist x z.val := by
  intro e
  obtain ⟨s,hs,hloc⟩ := hp.exists_local_medialContact_separation hpP
  refine ⟨κ*s/72, by positivity, ?_⟩
  filter_upwards [hloc] with x hsep
  intro hx y
  obtain ⟨m,hm,δ,hδ,hN,ha,hb,hab,_⟩ :=
    exists_medialNearArc_rotation hp hx y.property hproper
  refine ⟨m,hm,δ,hδ,hN,?_⟩
  obtain ⟨a,ha,hea⟩ := ha
  obtain ⟨b,hb,heb⟩ := hb
  have hne : a ≠ b := by
    intro he
    apply hab
    exact hea.symm.trans ((congrArg e he).trans heb)
  have hchord := hsep a ha b hb hne
  rw [← e.isometry.dist_eq a b, hea, heb] at hchord
  intro z hbranch hstop
  have heq := (medialNearArc_eq_iff_puncturedMedialComponent hp hx y.property z.property
    hproper).mpr hbranch
  have h := rootFarArcSineMax_mul_contact_chord_le hp hx hproper z m δ hm hδ
    (heq ▸ hN)
  have hmul := mul_le_mul hstop hchord hs.le (rootFarArcSineMax_mem_unit hp hx hproper (e x - (m-e x)) z).1
  linarith
public def BishopStopAtParameters {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x}))
    (m : ℂ) (δ κ : ℝ) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f := supportCircleRotation (e x) m
  m ∈ sphere (e x) (clearance P x) ∧ δ ∈ Ioo 0 Real.pi ∧
    e '' medialNearArc hp hx y.property hproper = f '' Ioo (-δ) δ ∧
    f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
    f (-δ) ≠ f δ ∧ κ ≤ rootFarArcSineMax hp hx hproper (e x - (m-e x)) y
public def ContactChordStep (P : Set Plane) (κ C : ℝ) (x y : Plane) : Prop :=
  ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x,
    a ≠ b ∧ κ * dist a b ≤ C * dist x y
theorem contactChordStep_of_farArcSine_hit {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x}))
    {q a b : ℂ} {κ C : ℝ} :
    let e := Complex.orthonormalBasisOneI.repr.symm
    a ∈ e '' medialContacts P x → b ∈ e '' medialContacts P x → a ≠ b →
    κ ≤ rootFarArcSineMax hp hx hproper q y →
    rootFarArcSineMax hp hx hproper q y * dist a b ≤ C * dist x y.val →
    ContactChordStep P κ C x y.val := by
  intro e ⟨a',ha,hea⟩ ⟨b',hb,heb⟩ hab hhit hbound
  refine ⟨a',ha,b',hb,fun he => hab (hea.symm.trans ((congrArg e he).trans heb)),?_⟩
  rw [← e.isometry.dist_eq a' b',hea,heb]
  exact (mul_le_mul_of_nonneg_right hhit dist_nonneg).trans hbound
theorem notMem_of_tendsto_contact_chord_steps {P : Set Plane} (hp : JordanPolygon P)
    {x : ℕ → Plane} {κ C : ℝ} (hκ : 0 < κ)
    (hstep : ∀ n, ContactChordStep P κ C (x n) (x (n+1)))
    {p : Plane} (hlim : Filter.Tendsto x Filter.atTop (nhds p)) : p ∉ P := by
  intro hpP
  obtain ⟨s,hs,hloc⟩ := hp.exists_local_medialContact_separation hpP
  have hgap : ∀ᶠ n in Filter.atTop, κ*s ≤ C*dist (x n) (x (n+1)) := by
    filter_upwards [hlim.eventually hloc] with n hsep
    obtain ⟨a,ha,b,hb,hab,h⟩ := hstep n
    exact (mul_le_mul_of_nonneg_left (hsep a ha b hb hab) hκ.le).trans h
  have hnext : Filter.Tendsto (fun n => x (n+1)) Filter.atTop (nhds p) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hd : Filter.Tendsto (fun n => C * dist (x n) (x (n+1))) Filter.atTop (nhds 0) := by
    simpa only [dist_self,mul_zero] using (hlim.dist hnext).const_mul C
  exact (mul_pos hκ hs).not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hd hgap)
theorem notMem_of_tendsto_bishop_stops {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {x : ℕ → Plane} (hx : ∀ n, x n ∈ medialAxis P)
    (hne : ∀ n, x (n+1) ≠ x n) {m : ℕ → ℂ} {δ : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hstop : ∀ n, BishopStopAtParameters hp (hx n) hproper
      ⟨x (n+1),hx (n+1),hne n⟩ (m n) (δ n) κ)
    {p : Plane} (hlim : Filter.Tendsto x Filter.atTop (nhds p)) : p ∉ P := by
  apply notMem_of_tendsto_contact_chord_steps hp hκ (C := 72) _ hlim
  intro n
  obtain ⟨hm,hδ,hN,ha,hb,hab,hκn⟩ := hstop n
  let y : ↥(medialAxis P \ {x n}) := ⟨x (n+1),hx (n+1),hne n⟩
  have h := rootFarArcSineMax_mul_contact_chord_le hp (hx n) hproper y
    (m n) (δ n) hm hδ hN
  exact contactChordStep_of_farArcSine_hit hp (hx n) hproper y ha hb hab hκn h
theorem parameter_limit_notMem_of_bishop_stops {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {f : ℝ → Plane} {T : Set ℝ} {t : ℕ → ℝ}
    (hmono : Monotone t) (hbdd : BddAbove (range t)) (ht : ∀ n, t n ∈ T)
    (hf : ContinuousWithinAt f T (⨆ n, t n))
    (hx : ∀ n, f (t n) ∈ medialAxis P) (hne : ∀ n, f (t (n+1)) ≠ f (t n))
    {m : ℕ → ℂ} {δ : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hstop : ∀ n, BishopStopAtParameters hp (hx n) hproper
      ⟨f (t (n+1)),hx (n+1),hne n⟩ (m n) (δ n) κ) : f (⨆ n, t n) ∉ P := by
  apply notMem_of_tendsto_bishop_stops hp hproper hx hne hκ hstop
  exact hf.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_atTop_ciSup hmono hbdd, Filter.Eventually.of_forall ht⟩)
end
end Mo510489
end

-- === MOD: Mo510489.BishopArcLength ===
section
namespace Mo510489
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
open OMA.S_mo_510489
theorem turningArc_speed_le_of_sweep_gap (p : ArcParameters) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hsweep : |p.2.2| ≤ 2 * Real.pi - δ) :
    ‖p.2.1‖ ≤ (Real.pi ^ 2 / δ) * dist (planeTurningArc p 0) (planeTurningArc p 1) := by
  obtain ⟨a, v, w⟩ := p
  rw [planeTurningArc, planeTurningArc, Complex.orthonormalBasisOneI.repr.isometry.dist_eq,
    turningArc_zero, dist_comm a, dist_eq_norm]
  change |w| ≤ 2 * Real.pi - δ at hsweep
  change ‖v‖ ≤ (Real.pi ^ 2 / δ) * ‖turningArc (a, v, w) 1 - a‖
  have hπ := Real.pi_pos
  by_cases hw : w = 0
  · subst w
    simp only [turningArc_straight, Complex.ofReal_one, mul_one, add_sub_cancel_left]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact (le_div_iff₀ hδ).mpr (by nlinarith [Real.two_le_pi])
  have hd : ‖turningArc (a, v, w) 1 - a‖ = ‖v‖ / |w| * (2 * |Real.sin (w / 2)|) := by
    rw [turningArc_eq_exp hw]
    simp only [Complex.ofReal_one, mul_one, add_sub_cancel_left, norm_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul (2 : ℝ) (Real.sin (w / 2)), abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  let x := |w| / 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxπ : x ≤ Real.pi := by dsimp [x]; linarith
  have hs : |Real.sin (w / 2)| = Real.sin x := by
    by_cases h : 0 ≤ w
    · have he : x = w / 2 := by simp [x, abs_of_nonneg h]
      rw [← he, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
    · have he : w / 2 = -x := by dsimp [x]; rw [abs_of_neg (lt_of_not_ge h)]; ring
      rw [he, Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
  have hlower : δ / Real.pi ^ 2 * |w| ≤ 2 * |Real.sin (w / 2)| := by
    rw [hs]
    by_cases hl : x ≤ Real.pi / 2
    · have h := Real.mul_le_sin hx hl
      have hc : δ / Real.pi ^ 2 ≤ 1 / Real.pi := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hπ) hπ]
        nlinarith [mul_le_mul_of_nonneg_right hδπ hπ.le]
      calc
        δ / Real.pi ^ 2 * |w| ≤ 1 / Real.pi * |w| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = 2 / Real.pi * x := by dsimp [x]; ring
        _ ≤ 2 * Real.sin x := by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ]
    · have h := Real.mul_le_sin (show 0 ≤ Real.pi - x by linarith)
        (show Real.pi - x ≤ Real.pi / 2 by linarith [lt_of_not_ge hl])
      rw [Real.sin_pi_sub] at h
      have hgap : δ / 2 ≤ Real.pi - x := by dsimp [x]; linarith
      calc
        δ / Real.pi ^ 2 * |w| ≤ δ / Real.pi ^ 2 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (2 / Real.pi * (δ / 2)) := by field_simp
        _ ≤ 2 * Real.sin x := by
          linarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 / Real.pi by positivity)]
  rw [hd]
  have hwpos : 0 < |w| := abs_pos.mpr hw
  calc
    ‖v‖ = (Real.pi ^ 2 / δ) * (‖v‖ / |w| * (δ / Real.pi ^ 2 * |w|)) := by
      field_simp [hwpos.ne']
    _ ≤ (Real.pi ^ 2 / δ) * (‖v‖ / |w| * (2 * |Real.sin (w / 2)|)) := by
      gcongr
theorem lengthLE_turningArc_of_sweep_gap (p : ArcParameters) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hsweep : |p.2.2| ≤ 2 * Real.pi - δ) :
    LengthLE (planeTurningArc p)
      ((Real.pi ^ 2 / δ) * dist (planeTurningArc p 0) (planeTurningArc p 1)) :=
  lengthLE_of_turningArc_speed (fun _ _ => rfl) (turningArc_speed_le_of_sweep_gap p hδ hδπ hsweep)
theorem normalizedCut_planeTurningArc_of_sweep_gap {P : Set Plane} (p : ArcParameters)
    {c : Plane} {r κ δ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hsweep : |p.2.2| ≤ 2 * Real.pi - δ)
    (hne : planeTurningArc p 0 ≠ planeTurningArc p 1)
    (h₀ : planeTurningArc p 0 ∈ frontier P ∩ sphere c r)
    (h₁ : planeTurningArc p 1 ∈ frontier P ∩ sphere c r)
    (hball : ball c r ⊆ P) (hclosed : MapsTo (planeTurningArc p) interval (closedBall c r))
    (hangle : κ * ‖p.2.1‖ * r ≤
      |⟪Complex.orthonormalBasisOneI.repr p.2.1, planeTurningArc p 0 - c⟫_ℝ|) :
    IsCrosscut P (planeTurningArc p) ∧
      Nonempty (NormalizedCut P (planeTurningArc p) (Real.pi ^ 2 / δ) κ) := by
  rcases p with ⟨a, v, w⟩
  have hs : |w| ≤ 2 * Real.pi := hsweep.trans (sub_le_self _ hδ.le)
  refine ⟨isCrosscut_planeTurningArc hκ hr hs hne h₀.1 h₁.1 hball hclosed h₀.2 h₁.2 hangle, ⟨{
    params := (a, v, w)
    center := c
    radius := r
    parametrization := fun _ _ => rfl
    sweep := hs
    support := hball
    contained := hclosed
    first_mem := h₀.2
    last_mem := h₁.2
    speed := turningArc_speed_le_of_sweep_gap (a, v, w) hδ hδπ hsweep
    angle := hangle }⟩⟩
private theorem turningArc_dist_add (p : ArcParameters) (t h : ℝ) :
    dist (turningArc p t) (turningArc p (t + h)) =
      dist (turningArc p 0) (turningArc p h) := by
  rcases p with ⟨a, v, w⟩
  by_cases hw : w = 0
  · subst w
    rw [dist_eq_norm, dist_eq_norm, turningArc_straight, turningArc_straight,
      turningArc_straight, turningArc_straight]
    congr 1
    push_cast
    ring
  · let q := (w : ℂ) * Complex.I
    have hsum : q * ((t + h : ℝ) : ℂ) = q * (t : ℂ) + q * (h : ℂ) := by push_cast; ring
    have hf : turningArc (a, v, w) t - turningArc (a, v, w) (t + h) =
        Complex.exp (q * (t : ℂ)) * (turningArc (a, v, w) 0 - turningArc (a, v, w) h) := by
      rw [turningArc_eq_exp hw, turningArc_eq_exp hw, turningArc_zero, turningArc_eq_exp hw]
      change a + v / q * (Complex.exp (q * (t : ℂ)) - 1) -
        (a + v / q * (Complex.exp (q * ((t + h : ℝ) : ℂ)) - 1)) = _
      rw [hsum, Complex.exp_add]
      ring
    rw [dist_eq_norm, hf, norm_mul, Complex.norm_exp, dist_eq_norm]
    simp [q, Complex.mul_re]
theorem turningArc_speed_le_of_lengthLE {γ : Curve} {p : ArcParameters} {L : ℝ}
    (hγ : EqOn γ (planeTurningArc p) interval) (hL : LengthLE γ L) :
    ‖p.2.1‖ ≤ L := by
  let step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hpos (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  have hstep : Tendsto step atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within step
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hpos)
  have hderiv : HasDerivAt (turningArc p) p.2.1 0 := by
    simpa using hasDerivAt_turningArc p 0
  have hlim := (hderiv.tendsto_slope_zero_right.comp hstep).norm
  apply le_of_tendsto' hlim
  intro n
  let N : ℕ := n + 1
  have hN : 0 < (N : ℝ) := by positivity
  let t (i : Fin (N + 1)) := (i.val : ℝ) / N
  have ht : StrictMono t := fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) hN
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t (Fin.last N) = 1 := by simp [t, hN.ne']
  have htI (i : Fin (N + 1)) : t i ∈ interval :=
    ⟨ht0 ▸ ht.monotone (Fin.zero_le i), ht1 ▸ ht.monotone (Fin.le_last i)⟩
  have hmesh (i : Fin N) : t i.succ = t i.castSucc + step n := by
    simp only [t, step, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, N]
    ring
  have hchord (i : Fin N) : dist (γ (t i.castSucc)) (γ (t i.succ)) =
      dist (turningArc p 0) (turningArc p (step n)) := by
    rw [hγ (htI _), hγ (htI _), planeTurningArc, planeTurningArc,
      Complex.orthonormalBasisOneI.repr.isometry.dist_eq, hmesh, turningArc_dist_add]
  have hsum := hL N t ht ht0 ht1
  simp only [hchord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simp only [Function.comp_apply, zero_add]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n))]
  rw [dist_comm, dist_eq_norm] at hsum
  simpa [step, N] using hsum
theorem normalizedCut_of_supported_cut {P : Set Plane} {γ : Curve} {M κ : ℝ}
    (h : BishopSupportedCut P γ M κ) {p : ArcParameters}
    (hparam : EqOn γ (planeTurningArc p) interval) (hsweep : |p.2.2| ≤ 2 * Real.pi) :
    Nonempty (NormalizedCut P γ M κ) := by
  obtain ⟨S, hD, h₀, h₁, hin, _, hL, v, _, hv, hangle⟩ := h
  have ht₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  let e := Complex.orthonormalBasisOneI.repr
  have hderiv : HasDerivAt (turningArc p) p.2.1 0 := by
    simpa using hasDerivAt_turningArc p 0
  have hp' : HasDerivAt (planeTurningArc p) (e p.2.1) 0 :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hderiv
  have hγ' := hp'.hasDerivWithinAt.congr_of_mem hparam ht₀
  have hdiff : UniqueDiffWithinAt ℝ interval 0 := uniqueDiffOn_Icc_zero_one 0 ht₀
  have hv' : v = e p.2.1 := (hv.derivWithin hdiff).symm.trans (hγ'.derivWithin hdiff)
  have hang : κ * ‖p.2.1‖ * S.radius ≤ |⟪e p.2.1, γ 0 - S.center⟫_ℝ| := by
    simpa only [hv', e.norm_map] using hangle
  refine ⟨{
    params := p
    center := S.center
    radius := S.radius
    parametrization := hparam
    sweep := hsweep
    support := hD
    contained := ?_
    first_mem := h₀
    last_mem := h₁
    speed := turningArc_speed_le_of_lengthLE hparam hL
    angle := hang }⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht₀' | ht₀'
  · rw [← ht₀']
    exact sphere_subset_closedBall h₀
  rcases lt_or_eq_of_le ht.2 with ht₁' | ht₁'
  · exact ball_subset_closedBall (hin ⟨ht₀', ht₁'⟩)
  · rw [ht₁']
    exact sphere_subset_closedBall h₁
theorem exists_normalized_family_of_same_cutInteriors {P : Set Plane} {C : Set Curve}
    {b M κ : ℝ} (hsep : CutSeparation P C b)
    (h : ∀ γ ∈ C, ∃ σ, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ M κ) ∧
      cutInterior σ = cutInterior γ) :
    ∃ C' : Set Curve, (∀ σ ∈ C', IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ M κ)) ∧
      remainder P C' = remainder P C ∧ CutSeparation P C' b := by
  classical
  have hsub (γ : C) := h γ.val γ.property
  choose σ hσ hnorm him using hsub
  let C' := range σ
  have hunion : cutUnion C' = cutUnion C := by
    ext x
    simp only [cutUnion, C', mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, hx⟩
      exact ⟨γ.val, γ.property, him γ ▸ hx⟩
    · rintro ⟨γ, hγ, hx⟩
      exact ⟨σ ⟨γ, hγ⟩, ⟨⟨γ, hγ⟩, rfl⟩, (him ⟨γ, hγ⟩).symm ▸ hx⟩
  refine ⟨C', ?_, ?_, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨hσ γ, hnorm γ⟩
  · change P \ cutUnion C' = P \ cutUnion C
    rw [hunion]
  · rintro _ ⟨γ, rfl⟩ _ ⟨τ, rfl⟩ hne x hx y hy r hr hxball hyball
    have hne' : γ.val ≠ τ.val := fun he => hne (congrArg σ (Subtype.ext he))
    exact hsep γ.val γ.property τ.val τ.property hne' x (him γ ▸ hx) y
      (him τ ▸ hy) r hr hxball hyball
end Mo510489
end

namespace Mo510489.SM
open scoped Classical NNReal
public def m9 : Prop := ∀ {γ : OMA.S_mo_510489.Curve} {p : Mo510489.ArcParameters} {L : ℝ}, Set.EqOn γ (Mo510489.planeTurningArc p) OMA.S_mo_510489.interval → OMA.S_mo_510489.LengthLE γ L → ‖p.2.1‖ ≤ L
end Mo510489.SM

namespace OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := Mo510489.SM.m9
def H2 : Prop := Mo510489.SM.m1 → Mo510489.SM.m2 → Mo510489.SM.m3 → Mo510489.SM.m4 → Mo510489.SM.m5 → Mo510489.SM.m6 → Mo510489.SM.m7 → Mo510489.SM.m8 → Mo510489.SM.m9 → ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set OMA.S_mo_510489.Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U → ∃ cuts : Set OMA.S_mo_510489.Curve, cuts.Countable ∧ (∀ γ ∈ cuts, OMA.S_mo_510489.IsCrosscut U γ) ∧ (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η → Disjoint (γ '' Set.Ioo 0 1) (η '' Set.Ioo 0 1)) ∧ IsOpen (OMA.S_mo_510489.remainder U cuts) ∧ OMA.S_mo_510489.ComponentsQuasiconvex (OMA.S_mo_510489.remainder U cuts) C
theorem main : H1 → H2 → OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 => h a0 a1 a2 a3 a4 a5 a6 a7 hk
end OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
