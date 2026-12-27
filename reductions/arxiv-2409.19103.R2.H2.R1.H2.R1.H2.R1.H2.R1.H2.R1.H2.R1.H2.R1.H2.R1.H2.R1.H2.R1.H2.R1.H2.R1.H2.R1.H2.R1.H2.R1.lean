import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Transfer.SubordinateGraphCompletion ===
section
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_subordinate_geometric_completion_for_graphs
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
    (hcompat : OrderedGraphGridCompatibility R θ N (terminalRemainder π B D.H) σ)
    (Nbh : terminalRemainder π B D.H → Set Sphere)
    (hNbh : ∀ a, IsOpen (Nbh a)) (haNbh : ∀ a, a.val ∈ Nbh a) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ i j, Disjoint (closure (jordanInterior (D.H i))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) C) ∧
      π ⁻¹' B ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      C ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        (∃ k : ℕ, ∀ i : Fin n, i.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalGraphLevel (R i) (θ i) N l))) ∧
        ∃ a : terminalRemainder π B D.H, closure (jordanInterior (H j)) ⊆
          (fun z : ℂ => π (z : Sphere)) ⁻¹' Nbh a) := by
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
  obtain ⟨m, H, γ, hcover, hdisj, hcurves⟩ := exists_subordinate_filling_disks_of_compatible_graphs
    hsard hschoenflies G π hπ hclosed hsurj hr R hR σ a b θ
    upperPair upperPair_covers F hband hB hTD hA hAB hBA hW hAW hAinf
    (fun x hx => hBdef.symm ▸ (show π x ∈ π '' Gᶜ from ⟨x, hx, rfl⟩))
    hnoterm hfree hcompat Nbh hNbh haNbh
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


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskAtlasGeometricCompletion ===
section
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_mask_atlas_geometric_completion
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
    (hcompat : OrderedGraphGridCompatibility R θ N (terminalRemainder π B D.H) σ)
    (L : Fin n → Type*) (M : Fin n → Set Sphere) (hM : ∀ l, IsClosed (M l))
    (hboundary : ∀ l, frontier (M l) ⊆ Bᶜ)
    (singular : Fin n → S) (hflag : ∀ l, singular l ∈ F)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (hcover : ∀ l, M l \ {σ (singular l)} ⊆ ⋃ i, P l i) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ i j, Disjoint (closure (jordanInterior (D.H i))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) C) ∧
      π ⁻¹' B ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      C ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        (∃ k : ℕ, ∀ i : Fin n, i.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalGraphLevel (R i) (θ i) N l))) ∧
        ∀ l, Disjoint (closure (jordanInterior (H j)))
          ((fun z : ℂ => π (z : Sphere)) ⁻¹' M l) ∨
          ∃ i, closure (jordanInterior (H j)) ⊆
            (fun z : ℂ => π (z : Sphere)) ⁻¹' (interior (M l) ∩ P l i)) := by
  classical
  let : Fintype (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) := hfin.fintype
  have hBC : B ⊆ (π '' C)ᶜ := by
    rw [hBdef]
    exact (quotient_core_safe_open π hπ hC hCG hr).2.1
  have hpinf (s : gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) :
      σ s ≠ π OnePoint.infty := by
    intro heq
    exact hBC (hσB s) (heq ▸ (show π OnePoint.infty ∈ π '' C from
      ⟨OnePoint.infty, hinfty, rfl⟩))
  have hsingular (x : terminalRemainder π B D.H) (l : Fin n) :
      x.val ≠ σ (singular l) := by
    intro heq
    apply Set.disjoint_left.mp (D.remainder_avoids_indices hsurj hpinf) x.property
    exact ⟨⟨singular l, Or.inl (hflag l)⟩, heq.symm⟩
  have hlocal (x : terminalRemainder π B D.H) : ∃ V : Set Sphere,
      IsOpen V ∧ x.val ∈ V ∧ ∀ l,
        Disjoint V (M l) ∨ ∃ i, V ⊆ interior (M l) ∩ P l i :=
    exists_common_mask_branch_neighborhood L Bᶜ M hM hboundary
      (fun l => σ (singular l)) P hP hcover (by simpa using x.property.1) (hsingular x)
  choose V hV hxV hchoice using hlocal
  obtain ⟨m, H, γ, hHd, hDH, hHC, hcov, hCC, hCG', hcurves⟩ :=
    exists_subordinate_geometric_completion_for_graphs hsard hschoenflies
      G π hπ hclosed hsurj hr hB hBdef hTD hC hCG hinfty R hR σ hσB a b θ F
      hband hfin O D hDcore hfree hcompat V hV hxV
  refine ⟨m, H, γ, hHd, hDH, hHC, hcov, hCC, hCG', ?_⟩
  intro j
  obtain ⟨hj, he, hb, hg, hgrid, x, hx⟩ := hcurves j
  refine ⟨hj, he, hb, hg, hgrid, fun l => ?_⟩
  rcases hchoice x l with hd | ⟨i, hi⟩
  · left
    apply Set.disjoint_left.mpr
    intro z hz hm
    exact Set.disjoint_left.mp hd (hx hz) hm
  · exact Or.inr ⟨i, fun z hz => hi (hx hz)⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskAtlasGeometricAssembly ===
section
open Set Function Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
 theorem exists_mask_atlas_geometric_assembly
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (hG : IsOpen G) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    (C : Set Sphere) (hC : IsCompact C) (hCG : C ⊆ G) (hinfty : OnePoint.infty ∈ C)
    {n N : ℕ} {S : Type*}
    (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ l, IsClosed (R l))
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (a b : Fin n → S → ℝ) (θ : Fin n → ℝ) (Flag : Set S)
    (hband : ∀ l s, {t : UnitAddCircle | (σ s, t) ∈ R l} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a l s) (b l s))
    (hfin : (gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ).Finite)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    (U : S → Set Sphere) (v : S → Fin n → Sphere → ℝ) (M : S → Fin n → ℝ)
    (hbounded : ∀ s l x, x ∈ U s → |v s l x| ≤ M s l)
    (hphysical : ∀ s (z : ℂ), (z : Sphere) ∈ G → π (z : Sphere) ∈ O s →
      π (z : Sphere) ∈ U s)
    (active : S → Fin n → Prop)
    (hbudget : ∀ s l, active s l →
      limsup (v s l) (𝓝[U s] (σ s)) - liminf (v s l) (𝓝[U s] (σ s)) ≤ b l s - a l s)
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l,
      {t : UnitAddCircle | (x, t) ∈ R l}.Subsingleton)
    (hcompat : OrderedGraphGridCompatibility R θ N (π '' Gᶜ) σ)
    (L : Fin n → Type*) (Mask : Fin n → Set Sphere) (hMask : ∀ l, IsClosed (Mask l))
    (hboundary : ∀ l, frontier (Mask l) ⊆ (π '' Gᶜ)ᶜ)
    (singular : Fin n → S) (hflag : ∀ l, singular l ∈ Flag)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (hcover : ∀ l, Mask l \ {σ (singular l)} ⊆ ⋃ i, P l i) :
    ∃ (D : PhysicalTerminalDisks G π (π '' Gᶜ)
        (fun s : gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ => σ s)
        (fun s => O s))
      (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      (∀ s, Disjoint (closedTerminalCap (D.H s)) C) ∧
      C ⊆ openCompletedRegion D.H ∧
      (∀ (s : gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ) l,
        active s l → ∀ δ η : ℝ,
        ∀ x ∈ frontier (jordanInterior (D.H s)),
        ∀ y ∈ frontier (jordanInterior (D.H s)),
        |shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (x : Sphere))) -
          shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (y : Sphere)))| ≤
            (b l s - a l s) + 4 * reciprocalGridStep N) ∧
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ s j, Disjoint (closure (jordanInterior (D.H s))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (closedTerminalCap (H j)) C) ∧
      π ⁻¹' (π '' Gᶜ) ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      C ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ π '' Gᶜ) ∧
        (∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ r, reciprocalGraphLevel (R l) (θ l) N r))) ∧
        ∀ l, Disjoint (closure (jordanInterior (H j)))
          ((fun z : ℂ => π (z : Sphere)) ⁻¹' Mask l) ∨
          ∃ i, closure (jordanInterior (H j)) ⊆
            (fun z : ℂ => π (z : Sphere)) ⁻¹' (interior (Mask l) ∩ P l i)) := by
  let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
  let : Fintype A := hfin.fintype
  obtain ⟨D, hD, hCQ, hosc⟩ := exists_retained_physical_terminals_with_staircase_bound
    hsard hsch hG hC hCG hinfty π hπ hclosed hsurj hr hTD
    (fun s : A => σ s) (hσ.comp Subtype.val_injective) (fun s => hσB s)
    (fun s => O s) (fun s => hO s) (fun s => U s) (fun s => v s) (fun s => M s)
    (fun s => hbounded s) (fun s => hphysical s) (fun s => active s)
    (fun s l => b l s - a l s) (fun s => hbudget s) (reciprocalGridStep_pos N)
  obtain ⟨m, H, γ, hHd, hDH, hHC, hcover, hCC, hCG', hcurves⟩ :=
    exists_mask_atlas_geometric_completion hsard hsch G π hπ hclosed hsurj hr
      (hG.isClosed_compl.isCompact.image hπ).isClosed rfl hTD hC hCG hinfty
      R hR σ hσB a b θ Flag hband hfin (fun s => O s) D hD
      (fun x hx => hfree x hx.1) (fun x hx => hcompat x hx.1)
      L Mask hMask hboundary singular hflag P hP hcover
  exact ⟨D, m, H, γ, hD, hCQ, hosc, hHd, hDH, hHC, hcover, hCC, hCG', hcurves⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedGridPreparation ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem integral_maskedCircleWedges_eq_intersections
    {μ : Measure (ℝ × ℝ)} {n : ℕ}
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, MeasurableSet (M i))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, MemLp (circleGradient (f i)) 2 (μ.restrict (M i))) :
    (∫ z, maskedCircleWedges M f z ∂μ) =
      ∑ p : UpperPairs n, ∫ z in M (upperPair p).1 ∩ M (upperPair p).2,
        |planarWedge (circleGradient (f (upperPair p).1) z)
          (circleGradient (f (upperPair p).2) z)| ∂μ := by
  have hi (i : Fin n) : MemLp ((M i).indicator (circleGradient (f i))) 2 μ :=
    (memLp_indicator_iff_restrict (hM i)).mpr (hf i)
  unfold maskedCircleWedges
  rw [integral_finsetSum _ (fun p _ =>
    integrable_abs_planarWedge_of_memLp (hi (upperPair p).1) (hi (upperPair p).2))]
  apply sum_congr rfl
  intro p _
  exact integral_abs_wedge_indicators μ (hM _) (hM _) _ _
theorem exists_regular_masked_core_cutoff_and_grid
    (hsard : SmoothPlanarSard) {G K₀ : Set (ℝ × ℝ)}
    (hG : IsOpen G) (hGc : IsCompact Gᶜ) (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ G)
    {n : ℕ} {S : Type*} [Countable S]
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, MeasurableSet (M i))
    (hboundaryG : ∀ i, frontier (M i) ⊆ G)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, SmoothCircleOn (f i) (G ∩ interior (M i)))
    (hmf : ∀ i, Measurable (f i)) (hdf : ∀ i, Measurable (circleGradient (f i)))
    (hf2 : ∀ i, MemLp (circleGradient (f i)) 2 ((volume.restrict G).restrict (M i)))
    (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (P : ℕ → (Fin n → ℝ) → Prop) (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ (ψ : (ℝ × ℝ) → ℝ) (t : ℝ) (K : Set (ℝ × ℝ))
      (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ t ∈ Set.Ioo 0 1 ∧
      (∀ z, ψ z = t → fderiv ℝ ψ z ≠ 0) ∧ K = {z | ψ z ≤ t} ∧
      IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧ IsCompact (closure Kᶜ) ∧
      (∀ i, frontier (M i) ⊆ interior K) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ∈ Set.Icc 0 1) ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧ (∀ᶠ z in 𝓝ˢ Gᶜ, χ z = 1) ∧
      reciprocalGridStep N < ρ ∧ P N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, IntegrableOn (maskedCircleWedges M (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ)) (G \ K)) ∧
      ∃ᶠ k in atTop, (∫ z in G \ K, maskedCircleWedges M (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ) z) < η := by
  obtain ⟨ψ, t, K, χ, hψ, hψc, ht, hreg, hKeq, hK, hK₀K, hKG, hKc,
      hbd, hsmall, hχ, hχc, hχrange, hχzero, hχone, hχ2⟩ :=
    exists_regular_masked_core_and_cutoff hsard hG hGc hK₀ hK₀G M hM hboundaryG f hf2
      (η := η / 4) (div_pos hη (by norm_num))
  have hftail (i : Fin n) : MemLp (circleGradient (f i)) 2
      ((volume.restrict (G \ K)).restrict (M i)) :=
    (hf2 i).mono_measure (Measure.restrict_mono_measure
      (Measure.restrict_mono_set volume Set.sdiff_subset) (M i))
  have hsum : (∑ p : UpperPairs n, ∫ z in M (upperPair p).1 ∩ M (upperPair p).2,
      |planarWedge (circleGradient (f (upperPair p).1) z)
        (circleGradient (f (upperPair p).2) z)| ∂volume.restrict (G \ K)) < η / 4 := by
    rw [← integral_maskedCircleWedges_eq_intersections M hM f hftail]
    exact hsmall
  obtain ⟨N, θ, hN, hPθ, hfin, hcard, hvi, hgood⟩ :=
    exists_grid_for_actual_masked_circle_wedges hG hK.measurableSet M hM
      (fun i => (hbd i).trans interior_subset) f χ hf hmf hdf hftail hχ
      (measurable_planarGradient χ) (hχ2.mono_measure Measure.restrict_le_self)
      (fun z => (hχrange z).1) (fun z => (hχrange z).2)
      F hF a b hwidth hwidth2 P hP hη hρ hsum
  exact ⟨ψ, t, K, χ, N, θ, hψ, hψc, ht, hreg, hKeq, hK, hK₀K, hKG, hKc, hbd,
    hχ, hχc, hχrange, hχzero, hχone, hN, hPθ, hfin, hcard, hvi, hgood⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PreparedMaskAtlasGeometry ===
section
open Set Function Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
 theorem exists_prepared_mask_atlas_geometry
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (hG : IsOpen G) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    (hinfty : OnePoint.infty ∈ G)
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} {S : Type*} [Countable S]
    (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ l, IsClosed (R l))
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (a b : Fin n → S → ℝ) (Flag : Set S) (hFlag : Flag.Finite)
    (hwidth : ∀ l s, 0 ≤ b l s - a l s)
    (hwidth2 : ∀ l, Summable (fun s => (b l s - a l s) ^ 2))
    (hband : ∀ l s, {t : UnitAddCircle | (σ s, t) ∈ R l} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a l s) (b l s))
    (Mm : Fin n → Set (ℝ × ℝ)) (hMm : ∀ l, MeasurableSet (Mm l))
    (hMmB : ∀ l, frontier (Mm l) ⊆ realChartDomain G)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (realChartDomain G ∩ interior (Mm l)))
    (hmf : ∀ l, Measurable (f l)) (hdf : ∀ l, Measurable (circleGradient (f l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2 ((volume.restrict (realChartDomain G)).restrict (Mm l)))
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    (U : S → Set Sphere) (v : S → Fin n → Sphere → ℝ) (M : S → Fin n → ℝ)
    (hbounded : ∀ s l x, x ∈ U s → |v s l x| ≤ M s l)
    (hphysical : ∀ s (z : ℂ), (z : Sphere) ∈ G → π (z : Sphere) ∈ O s →
      π (z : Sphere) ∈ U s)
    (active : S → Fin n → Prop)
    (hbudget : ∀ s l, active s l →
      limsup (v s l) (𝓝[U s] (σ s)) - liminf (v s l) (𝓝[U s] (σ s)) ≤ b l s - a l s)
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l,
      {t : UnitAddCircle | (x, t) ∈ R l}.Subsingleton)
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (R j) R labels) = 0)
    (L : Fin n → Type*) (Mask : Fin n → Set Sphere) (hMask : ∀ l, IsClosed (Mask l))
    (hboundary : ∀ l, frontier (Mask l) ⊆ (π '' Gᶜ)ᶜ)
    (singular : Fin n → S) (hflag : ∀ l, singular l ∈ Flag)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (hcover : ∀ l, Mask l \ {σ (singular l)} ⊆ ⋃ i, P l i)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ (K : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ),
      IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ realChartDomain G ∧ IsCompact (closure Kᶜ) ∧
      (∀ l, frontier (Mm l) ⊆ interior K) ∧
      ContDiff ℝ ∞ χ ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧
      (∀ᶠ z in 𝓝ˢ (realChartDomain G)ᶜ, χ z = 1) ∧ reciprocalGridStep N < ρ ∧
      (gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, IntegrableOn (maskedCircleWedges Mm (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ)) (realChartDomain G \ K)) ∧
      (∃ᶠ k in atTop, (∫ z in realChartDomain G \ K, maskedCircleWedges Mm
        (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < η) ∧
    ∃ (D : PhysicalTerminalDisks G π (π '' Gᶜ)
        (fun s : gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ => σ s)
        (fun s => O s))
      (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      (∀ s, Disjoint (closedTerminalCap (D.H s)) (cutoffCore χ)) ∧
      cutoffCore χ ⊆ openCompletedRegion D.H ∧
      (∀ (s : gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ) l,
        active s l → ∀ δ η : ℝ,
        ∀ x ∈ frontier (jordanInterior (D.H s)),
        ∀ y ∈ frontier (jordanInterior (D.H s)),
        |shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (x : Sphere))) -
          shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (y : Sphere)))| ≤
            (b l s - a l s) + 4 * reciprocalGridStep N) ∧
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ s j, Disjoint (closure (jordanInterior (D.H s))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (closedTerminalCap (H j)) (cutoffCore χ)) ∧
      π ⁻¹' (π '' Gᶜ) ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      cutoffCore χ ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ π '' Gᶜ) ∧
        (∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ r, reciprocalGraphLevel (R l) (θ l) N r))) ∧
        ∀ l, Disjoint (closure (jordanInterior (H j)))
          ((fun z : ℂ => π (z : Sphere)) ⁻¹' Mask l) ∨
          ∃ i, closure (jordanInterior (H j)) ⊆
            (fun z : ℂ => π (z : Sphere)) ⁻¹' (interior (Mask l) ∩ P l i)) := by
  let Pgrid (N : ℕ) (θ : Fin n → ℝ) : Prop :=
    OrderedGraphGridCompatibility R θ N (π '' Gᶜ) σ
  obtain ⟨ψ, t, K, χ, N, θ, _, _, _, _, _, hK, hK₀K, hKG, hKc, hbd,
      hχ, _, _, hχzero, hχone, hN, hPgrid, hfin, hcard, hvi, hgood⟩ :=
    exists_regular_masked_core_cutoff_and_grid hsard (isOpen_realChartDomain hG)
      (isCompact_compl_realChartDomain hG hinfty) hK₀ hK₀G Mm hMm hMmB f hf hmf hdf hf2
      Flag hFlag a b hwidth hwidth2 Pgrid
      (fun N => ae_ordered_graph_grid_compatibility R (π '' Gᶜ) σ hcompat N) hη hρ
  obtain ⟨D, m, H, γ, hD, hCQ, hosc, hHd, hDH, hHC, hcov, hCC, hCG', hcurves⟩ :=
    exists_mask_atlas_geometric_assembly hsard hsch G hG π hπ hclosed hsurj hr hTD
      (cutoffCore χ) (isCompact_cutoffCore χ) (cutoffCore_subset_domain hinfty χ hχone)
      (infty_mem_cutoffCore χ) R hR σ hσ hσB a b θ Flag hband hfin O hO U v M
      hbounded hphysical active hbudget hfree hPgrid L Mask hMask hboundary singular hflag P hP hcover
  exact ⟨K, χ, N, θ, hK, hK₀K, hKG, hKc, hbd, hχ, hχzero, hχone, hN, hfin, hcard,
    hvi, hgood, D, m, H, γ, hD, hCQ, hosc, hHd, hDH, hHC, hcov, hCC, hCG', hcurves⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RealCapMaskNeighborhoods ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem closure_realJordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (realJordanInterior H) = Complex.equivRealProdCLM '' closure (jordanInterior H) :=
  (Complex.equivRealProdCLM.toHomeomorph.image_closure _).symm
 theorem exists_real_cap_mask_neighborhoods
    {I : Type*} {n : ℕ} (H : I → ℂ ≃ₜ ℂ)
    (q : ℂ → Sphere) (hq : Continuous q)
    (L : Fin n → Type*) (M : Fin n → Set Sphere) (hM : ∀ l, IsClosed (M l))
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l a, IsOpen (P l a))
    (hcap : ∀ i l, Disjoint (closure (jordanInterior (H i))) (q ⁻¹' M l) ∨
      ∃ a, closure (jordanInterior (H i)) ⊆ q ⁻¹' (interior (M l) ∩ P l a)) :
    ∃ N : I → Set (ℝ × ℝ),
      (∀ i, IsOpen (N i) ∧ frontier (realJordanInterior (H i)) ⊆ N i) ∧
      ∀ i l, Disjoint (N i) ((q ∘ Complex.equivRealProdCLM.symm) ⁻¹' M l) ∨
        ∃ a, N i ⊆ interior ((q ∘ Complex.equivRealProdCLM.symm) ⁻¹' M l) ∩
          ((q ∘ Complex.equivRealProdCLM.symm) ⁻¹' P l a) := by
  have hqr : Continuous (q ∘ Complex.equivRealProdCLM.symm) :=
    hq.comp Complex.equivRealProdCLM.symm.continuous
  have hlocal (i : I) : ∃ N : Set (ℝ × ℝ), IsOpen N ∧
      closure (realJordanInterior (H i)) ⊆ N ∧
      ∀ l, Disjoint N ((q ∘ Complex.equivRealProdCLM.symm) ⁻¹' M l) ∨
        ∃ a, N ⊆ interior ((q ∘ Complex.equivRealProdCLM.symm) ⁻¹' M l) ∩
          ((q ∘ Complex.equivRealProdCLM.symm) ⁻¹' P l a) := by
    apply exists_common_mask_branch_neighborhood_of_subset L _ _
      (fun l => (hM l).preimage hqr) _ (fun l a => (hP l a).preimage hqr)
    intro l
    rcases hcap i l with hd | ⟨a, ha⟩
    · left
      apply Set.disjoint_left.mpr
      intro p hp hm
      rw [closure_realJordanInterior] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact Set.disjoint_left.mp hd hz (by simpa only [mem_preimage, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply] using hm)
    · right
      refine ⟨a, ?_⟩
      intro p hp
      rw [closure_realJordanInterior] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      have hm := ha hz
      refine ⟨preimage_interior_subset_interior_preimage hqr ?_, ?_⟩
      · simpa only [mem_preimage, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hm.1
      · simpa only [mem_preimage, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hm.2
  choose N hN hCN hchoice using hlocal
  exact ⟨N, fun i => ⟨hN i, frontier_subset_closure.trans (hCN i)⟩, hchoice⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AssembledMaskedModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 public def physicalMask (π : Sphere → Sphere) (M : Set Sphere) : Set (ℝ × ℝ) :=
  realChartDomain (π ⁻¹' M)
 theorem exists_assembled_masked_model
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (G : Set Sphere) (hG : IsOpen G) (hinfty : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) {S : Type*} [Countable S]
    (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ l, IsClosed (R l))
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (a b : Fin n → S → ℝ) (Flag : Set S) (hFlag : Flag.Finite)
    (hwidth : ∀ l s, 0 ≤ b l s - a l s)
    (hwidth2 : ∀ l, Summable (fun s => (b l s - a l s) ^ 2))
    (hband : ∀ l s, {t : UnitAddCircle | (σ s, t) ∈ R l} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a l s) (b l s))
    (L : Fin n → Type*) (Mask : Fin n → Set Sphere) (hMask : ∀ l, IsClosed (Mask l))
    (hboundary : ∀ l, frontier (Mask l) ⊆ (π '' Gᶜ)ᶜ)
    (singular : Fin n → S) (hflag : ∀ l, singular l ∈ Flag)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (hcover : ∀ l, Mask l \ {σ (singular l)} ⊆ ⋃ i, P l i)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (realChartDomain G ∩ interior (physicalMask π (Mask l))))
    (hmf : ∀ l, Measurable (f l)) (hdf : ∀ l, Measurable (circleGradient (f l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2
      ((volume.restrict (realChartDomain G)).restrict (physicalMask π (Mask l))))
    (vp : ∀ l, L l → (ℝ × ℝ) → ℝ)
    (hvp : ∀ l i, ContDiffOn ℝ ∞ (vp l i)
      (realChartDomain G ∩ realChartDomain (π ⁻¹' P l i)))
    (hproj : ∀ l i x, x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' P l i) →
      (vp l i x : UnitAddCircle) = f l x)
    (hgraph : ∀ l x, x ∈ realChartDomain G ∩ interior (physicalMask π (Mask l)) →
      (π (Complex.equivRealProdCLM.symm x : Sphere), f l x) ∈ R l)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    (U : S → Set Sphere) (v : S → Fin n → Sphere → ℝ) (B : S → Fin n → ℝ)
    (hbounded : ∀ s l x, x ∈ U s → |v s l x| ≤ B s l)
    (hphysical : ∀ s (z : ℂ), (z : Sphere) ∈ G → π (z : Sphere) ∈ O s → π (z : Sphere) ∈ U s)
    (active : S → Fin n → Prop)
    (hbudget : ∀ s l, active s l →
      limsup (v s l) (𝓝[U s] (σ s)) - liminf (v s l) (𝓝[U s] (σ s)) ≤ b l s - a l s)
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l, {t : UnitAddCircle | (x, t) ∈ R l}.Subsingleton)
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (R j) R labels) = 0)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    ∃ (K : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ),
      let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
      A.Finite ∧ ∃ (D : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => σ s) (fun s => O s))
        (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ)
        (Q : MaskedModelData D.H H (realChartDomain G) K
          (fun l => physicalMask π (Mask l)) f χ N θ ε),
        k₀ ≤ Q.widthIndex ∧ IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ realChartDomain G ∧
        IsCompact (closure Kᶜ) ∧ sphericalCore K ⊆ openCompletedRegion D.H ∧
        (∀ l, frontier (physicalMask π (Mask l)) ⊆ interior K) ∧
        ContDiff ℝ ∞ χ ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧
        (∀ s, Disjoint (closedTerminalCap (D.H s)) (cutoffCore χ)) ∧
        (∀ s j, Disjoint (closure (jordanInterior (D.H s))) (closure (jordanInterior (H j)))) ∧
        reciprocalGridStep N < ρ ∧ reciprocalGridStep N * Real.sqrt (A.ncard : ℝ) < ε / 8 ∧
        ∀ (s : A) l, active s l → ∀ δ η : ℝ,
          ∀ x ∈ frontier (jordanInterior (D.H s)), ∀ y ∈ frontier (jordanInterior (D.H s)),
          |shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (x : Sphere))) -
            shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (y : Sphere)))| ≤
              b l s - a l s + 4 * reciprocalGridStep N := by
  classical
  let q : ℂ → Sphere := fun z => π (z : Sphere)
  let qr : (ℝ × ℝ) → Sphere := q ∘ Complex.equivRealProdCLM.symm
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hqr : Continuous qr := hq.comp Complex.equivRealProdCLM.symm.continuous
  let Mm : Fin n → Set (ℝ × ℝ) := fun l => physicalMask π (Mask l)
  have hMm (l : Fin n) : IsClosed (Mm l) := (hMask l).preimage hqr
  have hMmB (l : Fin n) : frontier (Mm l) ⊆ realChartDomain G := by
    intro x hx
    have hm := hqr.frontier_preimage_subset (Mask l) hx
    have hn := hboundary l hm
    change (Complex.equivRealProdCLM.symm x : Sphere) ∈ G
    by_contra hg
    exact hn ⟨(Complex.equivRealProdCLM.symm x : Sphere), hg, rfl⟩
  obtain ⟨K, χ, N, θ, hK, hK₀K, hKG, hKc, hbd, hχ, hχzero, hχone, hN, hfin, hcard,
      hvi, hgood, D, m, H, γ, hD, hCQ, hosc, hHd, hDH, hHC, hcov, _, _, hcurves⟩ :=
    exists_prepared_mask_atlas_geometry hsard hsch G hG π hπ hclosed hsurj hr hTD
      hinfty hK₀ hK₀G R hR σ hσ hσB a b Flag hFlag hwidth hwidth2 hband
      Mm (fun l => (hMm l).measurableSet) hMmB f hf hmf hdf hf2
      O hO U v B hbounded hphysical active hbudget hfree hcompat L Mask hMask hboundary
      singular hflag P hP hcover (div_pos hε (by norm_num : (0 : ℝ) < 8)) hρ
  let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
  let : Fintype A := hfin.fintype
  have hKQ : sphericalCore K ⊆ openCompletedRegion D.H :=
    (sphericalCore_subset_cutoffCore χ hχzero).trans hCQ
  have hbad : ∀ x ∈ Gᶜ, π x ∈ π '' Gᶜ := fun x hx => mem_image_of_mem π hx
  obtain ⟨Nbh, hNbh, hbranches⟩ := exists_real_cap_mask_neighborhoods H q hq L Mask hMask P hP
    (fun j => (hcurves j).2.2.2.2.2)
  have hbg := real_boundary_in_domain_and_plateau H χ
    (fun j z hz => ((hcurves j).2.2.2.1 z hz).1) hHC
  have hBG (j : Fin m) : frontier (realJordanInterior (H j)) ⊆ realChartDomain G := by
    rw [frontier_realJordanInterior]
    rintro x ⟨z, hz, rfl⟩
    exact (hbg j z hz).1
  have hBχ (j : Fin m) : frontier (realJordanInterior (H j)) ⊆ interior {x | χ x = 1} := by
    rw [frontier_realJordanInterior]
    rintro x ⟨z, hz, rfl⟩
    exact (hbg j z hz).2
  have hBK (j : Fin m) : Disjoint (frontier (realJordanInterior (H j))) K := by
    apply Set.disjoint_left.mpr
    intro x hx hk
    have h1 : χ x = 1 := (show x ∈ {x | χ x = 1} from interior_subset (hBχ j hx))
    have h0 := hχzero.self_of_nhdsSet x hk
    linarith
  have hgrid (j : Fin m) : ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (realJordanInterior (H j)))
        (qr ⁻¹' (⋃ r, reciprocalGraphLevel (R l) (θ l) N r)) := by
    obtain ⟨k, hk⟩ := (hcurves j).2.2.2.2.1
    refine ⟨k, fun l hl => ?_⟩
    apply Set.disjoint_left.mpr
    intro x hx hm
    rw [frontier_realJordanInterior] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact Set.disjoint_left.mp (hk l hl) hz (by
      simpa only [qr, q, Function.comp_apply, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hm)
  have h2 (l : Fin n) : MemLp (circleGradient (f l)) 2 (volume.restrict (realChartDomain G ∩ Mm l)) := by
    have hh := hf2 l
    change MemLp (circleGradient (f l)) 2 ((volume.restrict (realChartDomain G)).restrict (Mm l)) at hh
    simpa only [Measure.restrict_restrict (hMm l).measurableSet, inter_comm] using hh
  obtain ⟨f₀, heqM, heqK, k, F, r, g, V, φ, φi, hk, hF, hretain, hrpos, hg, hPD,
      hcore, hfar, htail, hlocal, hV, heq, hconf, hnorm, htrans, henergy⟩ :=
    principal_subordinate_graph_transfer (ε := ε) hcompact hfinite D.H D.disjoint_closures hn
      (fun j => realJordanInterior (H j)) (fun j => (realJordanInterior_geometry (H j)).1)
      (pairwise_disjoint_realJordan_closures H hHd)
      (fun j => (realJordanInterior_geometry (H j)).2.1)
      (fun j => (realJordanInterior_geometry (H j)).2.2) (isOpen_realChartDomain hG)
      hK hKc hKG hKQ (real_completedRegion_subset_extension D.H H G (π '' Gᶜ) π hbad hcov)
      (real_core_avoids_filling H (sphericalCore_subset_cutoffCore χ hχzero) hHC)
      Mm hMm hbd f hf h2 χ hχ hχzero L (fun l i => realChartDomain (π ⁻¹' P l i)) vp hvp hproj
      Nbh (fun j => (hNbh j).1) (fun j => (hNbh j).2) hbranches hBG hBK hBχ
      R qr hgraph N θ hgrid hvi (hgood.mono fun k hk => hk.trans (by linarith)) k₀
  let Q : MaskedModelData D.H H (realChartDomain G) K Mm f χ N θ ε := {
    widthIndex := k, base := f₀, base_mask := heqM, base_core := heqK,
    functions := F, filled := hF,
    extension_contains := real_completedRegion_subset_extension D.H H G (π '' Gᶜ) π hbad hcov,
    mask_boundary_core := hbd, retained := hretain, radius := r, radius_pos := hrpos,
    metric := g, metric_smooth := hg, metric_pos := hPD, metric_core := hcore, metric_far := hfar,
    tail := htail, localized := hlocal, domain := V, forward := φ, inverse := φi,
    circle_domain := hV, equivalence := heq, conformal_core := hconf, principal := hnorm,
    transported := htrans, transported_energy := henergy }
  exact ⟨K, χ, N, θ, hfin, D, m, H, Q, hk, hK, hK₀K, hKG, hKc, hKQ, hbd,
    hχ, hχzero, hD, hDH, hN, hcard, hosc⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MeasurableCircleGradient ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem circleFDeriv_eq_fixed_cut
    {f : (ℝ × ℝ) → UnitAddCircle} {x : ℝ × ℝ} (hf : ContinuousAt f x)
    {a : ℝ} (ha : f x ≠ (a : UnitAddCircle)) :
    circleFDeriv f x = fderiv ℝ (circleBranch f a) x := by
  apply fderiv_lifts_eq
    (continuous_subtype_val.continuousAt.comp
      ((AddCircle.continuousAt_equivIco _ _ (circleCut_ne f x)).comp hf))
    (continuous_subtype_val.continuousAt.comp
      ((AddCircle.continuousAt_equivIco _ _ ha).comp hf))
  exact Eventually.of_forall fun y => (coe_circleBranch f _ y).trans (coe_circleBranch f _ y).symm
 theorem circleFDeriv_eq_zero_of_not_continuousAt
    {f : (ℝ × ℝ) → UnitAddCircle} {x : ℝ × ℝ} (hf : ¬ContinuousAt f x) :
    circleFDeriv f x = 0 := by
  apply fderiv_zero_of_not_differentiableAt
  intro hd
  apply hf
  have hc := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hd.continuousAt
  exact hc.congr (Eventually.of_forall (coe_circleBranch f _))
 theorem measurable_circleFDeriv {f : (ℝ × ℝ) → UnitAddCircle} (hf : Measurable f) :
    Measurable (circleFDeriv f) := by
  let C : Set (ℝ × ℝ) := {x | ContinuousAt f x}
  let A : Set (ℝ × ℝ) := {x | f x ≠ (0 : UnitAddCircle)}
  have hC : MeasurableSet C := measurableSet_of_continuousAt f
  have hA : MeasurableSet A := hf (isClosed_singleton.measurableSet.compl)
  have hhalf : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro he
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    have hh : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hh).mp he
    norm_num at heq
  have heq : circleFDeriv f = C.piecewise
      (A.piecewise (fderiv ℝ (circleBranch f 0)) (fderiv ℝ (circleBranch f (1 / 2))))
      (fun _ => 0) := by
    funext x
    by_cases hc : x ∈ C
    · rw [piecewise_eq_of_mem C _ _ hc]
      by_cases ha : x ∈ A
      · rw [piecewise_eq_of_mem A _ _ ha]
        exact circleFDeriv_eq_fixed_cut hc ha
      · rw [piecewise_eq_of_notMem A _ _ ha]
        apply circleFDeriv_eq_fixed_cut hc
        simpa only [A, mem_ofPred_eq, not_not.mp ha] using hhalf
    · rw [piecewise_eq_of_notMem C _ _ hc]
      exact circleFDeriv_eq_zero_of_not_continuousAt hc
  rw [heq]
  exact ((measurable_fderiv ℝ _).piecewise hA (measurable_fderiv ℝ _)).piecewise hC measurable_const
 theorem measurable_circleGradient {f : (ℝ × ℝ) → UnitAddCircle} (hf : Measurable f) :
    Measurable (circleGradient f) :=
  (((ContinuousLinearMap.measurable_apply (1, 0)).comp (measurable_circleFDeriv hf)).prodMk
    ((ContinuousLinearMap.measurable_apply (0, 1)).comp (measurable_circleFDeriv hf)))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RealCircleRepresentative ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_real_circle_representative
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (w : EuclideanPlane → UnitAddCircle)
    (hw : SmoothCircleOn w (euclideanPlaneCoordinates ⁻¹' D))
    (henergy : ∀ i : Fin 2, MemLp (fun x => circleFDeriv w x (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D))) :
    ∃ f : (ℝ × ℝ) → UnitAddCircle, Measurable f ∧ Measurable (circleGradient f) ∧
      SmoothCircleOn f D ∧ MemLp (circleGradient f) 2 (volume.restrict D) ∧
      (∀ i : Fin 2, eLpNorm (fun p => circleFDeriv f p
          (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict D) =
        eLpNorm (fun x => circleFDeriv w x (EuclideanSpace.single i 1))
          2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D))) ∧
      ∀ p ∈ D, f p = w (euclideanPlaneCoordinates.symm p) := by
  let q := euclideanPlaneCoordinates.symm
  let f₁ := w ∘ q
  have hΩ := hD.preimage euclideanPlaneCoordinates.continuous
  have hqin (p : ℝ × ℝ) (hp : p ∈ D) : q p ∈ euclideanPlaneCoordinates ⁻¹' D := by
    simpa only [q, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp
  have hs : SmoothCircleOn f₁ D := by
    intro p hp a ha
    exact (hw (q p) (hqin p hp) a ha).comp p q.contDiff.contDiffAt
  have hpre : q ⁻¹' (euclideanPlaneCoordinates ⁻¹' D) = D := by ext p; simp [q]
  have hmp : MeasurePreserving q (volume.restrict D)
      (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) := by
    rw [← hpre]
    exact euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage hΩ.measurableSet
  have hpartial (i : Fin 2) (p : ℝ × ℝ) (hp : p ∈ D) :
      circleFDeriv f₁ p (if i = 0 then (1, 0) else (0, 1)) =
        circleFDeriv w (q p) (EuclideanSpace.single i 1) := by
    rw [circleFDeriv_comp hΩ hw q.differentiableAt (hqin p hp), q.fderiv]
    change circleFDeriv w (q p) (euclideanPlaneCoordinates.symm
      (if i = 0 then (1, 0) else (0, 1))) = _
    rw [euclideanPlaneCoordinates_symm_axis]
  let f : (ℝ × ℝ) → UnitAddCircle := D.piecewise f₁ (fun _ => 0)
  have heq (p : ℝ × ℝ) (hp : p ∈ D) : f =ᶠ[𝓝 p] f₁ := by
    filter_upwards [hD.mem_nhds hp] with x hx
    exact piecewise_eq_of_mem D _ _ hx
  have hmeas : Measurable f := hs.continuousOn.measurable_piecewise continuousOn_const hD.measurableSet
  have hsf : SmoothCircleOn f D := by
    apply smoothCircleOn_iff_local_lifts.mpr
    intro p hp
    obtain ⟨u, hu, hproj⟩ := smoothCircleOn_iff_local_lifts.mp hs p hp
    exact ⟨u, hu, hproj.trans (heq p hp).symm⟩
  have hder (i : Fin 2) : (fun p => circleFDeriv f p
      (if i = 0 then (1, 0) else (0, 1))) =ᵐ[volume.restrict D]
      (fun p => circleFDeriv w (q p) (EuclideanSpace.single i 1)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    have he := (heq p hp)
    have hf' : circleFDeriv f p = circleFDeriv f₁ p := by
      have hu : ContinuousAt (circleBranch f₁ (circleCut f₁ p)) p :=
        (hs p hp _ (circleCut_ne f₁ p)).continuousAt
      have hlift : (fun x => (circleBranch f₁ (circleCut f₁ p) x : UnitAddCircle)) =ᶠ[𝓝 p] f :=
        (show (fun x => (circleBranch f₁ (circleCut f₁ p) x : UnitAddCircle)) =ᶠ[𝓝 p] f₁ from
          Eventually.of_forall (coe_circleBranch f₁ _)).trans he.symm
      exact circleFDeriv_eq_lift
        ((hs.continuousOn.continuousAt (hD.mem_nhds hp)).congr he.symm) hu hlift
    rw [hf']
    exact hpartial i p hp
  have hi (i : Fin 2) : MemLp (fun p => circleFDeriv f p
      (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict D) :=
    ((henergy i).comp_measurePreserving hmp).ae_eq (hder i).symm
  refine ⟨f, hmeas, measurable_circleGradient hmeas, hsf,
    memLp_prod_iff.mpr ⟨hi 0, hi 1⟩, ?_, fun p hp => (heq p hp).self_of_nhds⟩
  intro i
  exact (eLpNorm_congr_ae (hder i)).trans
    (eLpNorm_comp_measurePreserving (g := fun x => circleFDeriv w x (EuclideanSpace.single i 1))
      (henergy i).aestronglyMeasurable hmp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanRealRepresentative ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem SmoothMeanPeriodData.euclidean_smooth
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} {b : Sphere} {π : Sphere → Sphere}
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π) :
    SmoothCircleOn Q.euclidean (planeSphere ⁻¹' (G ∩ π ⁻¹' S)) := by
  have heq : Q.physical ∘ complexPlaneCoordinates = Q.euclidean := by
    funext x
    rw [Q.physical_eq]
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [← heq]
  intro x hx a ha
  exact (Q.physical_smooth (complexPlaneCoordinates x) hx a ha).comp x
    complexPlaneCoordinates.contDiff.contDiffAt
 theorem SmoothMeanPeriodData.exists_real_representative
    (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} (hG : IsOpen G) (hS : IsOpen S) {b : Sphere}
    {π : Sphere → Sphere} (hπ : Continuous π)
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (henergy : ∀ i : Fin 2, MemLp (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
      2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S)))) :
    ∃ f : (ℝ × ℝ) → UnitAddCircle, Measurable f ∧ Measurable (circleGradient f) ∧
      SmoothCircleOn f (realChartDomain (G ∩ π ⁻¹' S)) ∧
      MemLp (circleGradient f) 2 (volume.restrict (realChartDomain (G ∩ π ⁻¹' S))) ∧
      (∀ i : Fin 2, eLpNorm (fun p => circleFDeriv f p
          (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (realChartDomain (G ∩ π ⁻¹' S))) =
        eLpNorm (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
          2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S)))) ∧
      ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        f (Complex.equivRealProdCLM z) = Q.physical z := by
  let D := realChartDomain (G ∩ π ⁻¹' S)
  have hD : IsOpen D := isOpen_realChartDomain (hG.inter (hS.preimage hπ))
  have hΩ : euclideanPlaneCoordinates ⁻¹' D = planeSphere ⁻¹' (G ∩ π ⁻¹' S) := rfl
  obtain ⟨f, hm, hdm, hs, hE, hn, hv⟩ := exists_real_circle_representative hD Q.euclidean
    (by rw [hΩ]; exact Q.euclidean_smooth hsch K hKS η F)
    (by rw [hΩ]; exact henergy)
  refine ⟨f, hm, hdm, hs, hE, ?_, ?_⟩
  · simpa only [hΩ] using hn
  · intro z hzG hzS
    have hzD : Complex.equivRealProdCLM z ∈ D := by
      simpa only [D, realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
        (show (z : Sphere) ∈ G ∩ π ⁻¹' S from ⟨hzG, hzS⟩)
    rw [hv _ hzD, Q.physical_eq]
    rfl
 theorem SmoothMeanPeriodData.real_branch_smooth
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} (hG : IsOpen G) {b : Sphere}
    {π : Sphere → Sphere} (hπ : Continuous π)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π) (i : Q.Index) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Q.branch i (π (Complex.equivRealProdCLM.symm p : Sphere)))
      (realChartDomain G ∩ realChartDomain (π ⁻¹' Q.patch i)) := by
  exact (Q.branch_physical_smooth hsch hsep K hK hKS η F hG hπ h0 h1 i).comp
    Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MeanMaskedPhysicalData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem SmoothMeanPeriodData.exists_masked_physical_data
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
    {G U S M : Set Sphere} (hG : IsOpen G) (hS : IsOpen S) (hM : IsClosed M)
    {b : Sphere} (hbU : b ∉ U) (hMS : M \ {b} ⊆ S)
    {π : Sphere → Sphere} (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (henergy : ∀ i : Fin 2, MemLp (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
      2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S)))) :
    ∃ f : (ℝ × ℝ) → UnitAddCircle, Measurable f ∧ Measurable (circleGradient f) ∧
      SmoothCircleOn f (realChartDomain G ∩ interior (physicalMask π M)) ∧
      MemLp (circleGradient f) 2 ((volume.restrict (realChartDomain G)).restrict (physicalMask π M)) ∧
      (∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        f (Complex.equivRealProdCLM z) = Q.physical z) ∧
      (∀ x ∈ realChartDomain G ∩ interior (physicalMask π M),
        (π (Complex.equivRealProdCLM.symm x : Sphere), f x) ∈
          periodBandGraph U M b Q.patch Q.branch) ∧
      (∀ i, ContDiffOn ℝ ∞
        (fun x : ℝ × ℝ => Q.branch i (π (Complex.equivRealProdCLM.symm x : Sphere)))
        (realChartDomain G ∩ realChartDomain (π ⁻¹' Q.patch i))) ∧
      (∀ i x, x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' Q.patch i) →
        (Q.branch i (π (Complex.equivRealProdCLM.symm x : Sphere)) : UnitAddCircle) = f x) ∧
      (∀ i : Fin 2, eLpNorm (fun p => circleFDeriv f p
          (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (realChartDomain (G ∩ π ⁻¹' S))) =
        eLpNorm (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
          2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S)))) := by
  obtain ⟨f, hmf, hdf, hsf, hEf, hn, hval⟩ :=
    Q.exists_real_representative hsch K hKS η F hG hS hπ henergy
  have hMSphysical (z : ℂ) (hzG : (z : Sphere) ∈ G) (hzM : π (z : Sphere) ∈ M) :
      π (z : Sphere) ∈ S := by
    apply hMS
    refine ⟨hzM, ?_⟩
    intro heq
    exact hbU (heq ▸ hPU z hzG)
  have hsub : realChartDomain G ∩ physicalMask π M ⊆ realChartDomain (G ∩ π ⁻¹' S) := by
    intro x hx
    exact ⟨hx.1, hMSphysical _ hx.1 hx.2⟩
  have hMm : MeasurableSet (physicalMask π M) :=
    ((hM.preimage hπ).preimage
      (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)).measurableSet
  have hE : MemLp (circleGradient f) 2
      ((volume.restrict (realChartDomain G)).restrict (physicalMask π M)) := by
    rw [Measure.restrict_restrict hMm, inter_comm]
    exact hEf.mono_measure (Measure.restrict_mono_set volume hsub)
  refine ⟨f, hmf, hdf, (fun x hx => hsf x (hsub ⟨hx.1, interior_subset hx.2⟩)),
    hE, hval, ?_, ?_, ?_, hn⟩
  · intro x hx
    have hzG : (Complex.equivRealProdCLM.symm x : Sphere) ∈ G := hx.1
    have hzM : π (Complex.equivRealProdCLM.symm x : Sphere) ∈ M :=
      (show x ∈ physicalMask π M from interior_subset hx.2)
    have hzS := hMSphysical _ hzG hzM
    have hv := hval _ hzG hzS
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hv
    rw [hv]
    exact Q.physical_mem_graph hsch K hKS η F hzG (hPU _ hzG) hzM hzS
  · exact fun i => Q.real_branch_smooth hsch hsep K hK hKS η F hG hπ h0 h1 i
  · intro i x hx
    have hzS := Q.patch_closure i (subset_closure hx.2)
    have hv := hval _ hx.1 hzS
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hv
    exact (Q.branch_physical_projection hsch hsep K hK hKS η F h0 h1 i hx.1 hx.2).trans hv.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ArcBoundaryMeasure ===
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
theorem centeredArcLaw_start_atomless (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)))
    (η : ProbabilityMeasure C(PathTime, Sphere))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, Sphere)),
      γ ∈ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K),
      pathHitProbability η x = 0) :
    NullSingletonClass (arcStartingAngleLaw (centeredArcLaw η F) : Measure UnitAddCircle) := by
  apply diskStartingAngleLaw_atomless
  · rw [centeredArcLaw, ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff F.continuous_postcomp.measurable.aemeasurable
      (measurableSet_eq_fun ((continuous_eval_const 0).norm.measurable) measurable_const)).mpr
    exact hη.mono fun _ h => (centeredJordanPath_mem K hb F hF h).2.1
  · intro z hz
    let x := centeredJordanBoundary K b (normalizedArgument z)
    have hx : x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K) :=
      centeredJordanBoundary_mem_frontier K hb _
    have he : centeredJordanCoordinate K b x = z := by
      rw [centeredJordanCoordinate_boundary K hb, standardCirclePoint_normalizedArgument hz]
    rw [← he, centeredArcLaw_hit K hb F hF η hη (frontier_subset_closure hx)]
    exact havoid x hx
public def arcBoundaryStieltjes (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)))
    (η : ProbabilityMeasure C(PathTime, Sphere))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, Sphere)),
      γ ∈ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K),
      pathHitProbability η x = 0) : StieltjesFunction ℝ := by
  letI := centeredArcLaw_start_atomless K hb F hF η hη havoid
  exact boundaryIndexStieltjes (arcStartingAngleLaw (centeredArcLaw η F))
theorem arcBoundaryStieltjes_unit_mass (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)))
    (η : ProbabilityMeasure C(PathTime, Sphere))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, Sphere)),
      γ ∈ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K),
      pathHitProbability η x = 0) (t : ℝ) :
    (arcBoundaryStieltjes K hb F hF η hη havoid).measure (Ioc t (t + 1)) = 1 := by
  let := centeredArcLaw_start_atomless K hb F hF η hη havoid
  exact boundaryIndexStieltjes_unit_mass _ t
theorem arcBoundaryStieltjes_integral (K : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate K b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)))
    (η : ProbabilityMeasure C(PathTime, Sphere))
    (hη : ∀ᵐ γ ∂(η : Measure C(PathTime, Sphere)),
      γ ∈ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior K) b)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K),
      pathHitProbability η x = 0) (φ : C(Sphere, ℝ)) :
    ∫ t in Ioc (0 : ℝ) 1, φ (centeredJordanBoundary K b (t : UnitAddCircle))
        ∂(arcBoundaryStieltjes K hb F hF η hη havoid).measure =
      ∫ γ, φ (γ 0) ∂(η : Measure C(PathTime, Sphere)) := by
  let := centeredArcLaw_start_atomless K hb F hF η hη havoid
  have hc := φ.continuous.comp (continuous_centeredJordanBoundary K hb)
  change ∫ t in Ioc (0 : ℝ) 1, φ (centeredJordanBoundary K b (t : UnitAddCircle))
      ∂(boundaryIndexStieltjes (arcStartingAngleLaw (centeredArcLaw η F))).measure = _
  rw [boundaryIndexStieltjes_integral, ProbabilityMeasure.toMeasure_map]
  have hreal : Continuous (fun t : ℝ => φ (centeredJordanBoundary K b (t : UnitAddCircle))) :=
    hc.comp (AddCircle.continuous_mk' (1 : ℝ))
  rw [integral_map measurable_unitCircleCut.aemeasurable hreal.aestronglyMeasurable]
  simp only [unitCircleCut, AddCircle.coe_equivIco]
  have hcircle : Continuous (fun θ => φ (centeredJordanBoundary K b θ)) := hc
  rw [arcStartingAngleLaw, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_arcStartingAngle.aemeasurable hcircle.aestronglyMeasurable]
  have hpath : Measurable (fun γ : C(PathTime, ℂ) =>
      φ (centeredJordanBoundary K b (normalizedArgument (γ 0)))) :=
    hcircle.measurable.comp measurable_arcStartingAngle
  rw [centeredArcLaw, ProbabilityMeasure.toMeasure_map,
    integral_map F.continuous_postcomp.measurable.aemeasurable hpath.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hη] with γ hγ
  change φ (centeredJordanBoundary K b (normalizedArgument (F (γ ⊥)))) = φ (γ ⊥)
  rw [hF (frontier_subset_closure hγ.2.1), centeredJordanBoundary_inverse K hb hγ.2.1]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanMarkedBands ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem SmoothMeanPeriodData.exists_marked_band
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (hMS : M \ {b} ⊆ S) (hbS : b ∉ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    {x : Sphere} (hx : x ∉ U) :
    ∃ lo hi : ℝ, 0 ≤ hi - lo ∧
      hi - lo ≤ (if x = b then 1 else (η : Measure A).real {γ | x ∈ range γ.val}) ∧
      {θ : UnitAddCircle | (x, θ) ∈ periodBandGraph U M b Q.patch Q.branch} ⊆
        ((↑) : ℝ → UnitAddCircle) '' Icc lo hi := by
  classical
  by_cases hxb : x = b
  · refine ⟨0, 1, by norm_num, by simp only [hxb, ite_true, sub_zero, le_refl], ?_⟩
    intro θ _
    refine ⟨unitCircleCut θ, ?_, ?_⟩
    · simpa only [unitCircleCut, zero_add, mem_Icc] using
        (show (0 : ℝ) ≤ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ∧
          (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ≤ 0 + 1 from
          ⟨(AddCircle.equivIco (1 : ℝ) 0 θ).property.1,
            (AddCircle.equivIco (1 : ℝ) 0 θ).property.2.le⟩)
    · simp only [unitCircleCut, AddCircle.coe_equivIco]
  by_cases hxM : x ∈ M
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (Q.cover (hMS ⟨hxM, hxb⟩))
    let lo := liminf (Q.branch i) (𝓝[U] x)
    let hi := limsup (Q.branch i) (𝓝[U] x)
    let : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp
      (show x ∈ closure U by rw [hdense.closure_eq]; trivial)
    have hbnd : ∀ᶠ y in 𝓝[U] x, -(Q.bound i) ≤ Q.branch i y ∧ Q.branch i y ≤ Q.bound i :=
      Eventually.of_forall (fun y => abs_le.mp (Q.bounded i y))
    have hle : lo ≤ hi := liminf_le_limsup
      (isBoundedUnder_of_eventually_le (hbnd.mono fun _ h => h.2))
      (isBoundedUnder_of_eventually_ge (hbnd.mono fun _ h => h.1))
    refine ⟨lo, hi, sub_nonneg.mpr hle, ?_, ?_⟩
    · simpa only [hxb, ite_false] using Q.branch_width_le_hit hsch hsep A K hK hKS η F f hf
        hmap hdense h0 h1 hF i ⟨hxM, hx⟩ hxi
    · have hcompat : ∀ i j y, y ∈ Q.patch i → y ∈ Q.patch j → ∀ θ,
          (y, θ) ∈ circleBandGraph U (Q.branch i) ↔
            (y, θ) ∈ circleBandGraph U (Q.branch j) := by
        intro i j y hyi hyj θ
        obtain ⟨k, hk⟩ := Q.transition i j y hyi hyj
        exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hk) θ).symm
      rw [periodBandGraph_fiber_on_patch U M b Q.patch Q.branch
        (fun i hi => hbS (Q.patch_closure i (subset_closure hi))) hcompat hxM hxi,
        circleBandGraph_fiber_eq_image_realFiber,
        intervalFiberHull_clusterGraph_eq_boundary_band
          (fun y _ => Q.bounded i y) (show x ∈ closure U by rw [hdense.closure_eq]; trivial)]
  · refine ⟨0, 0, by norm_num, ?_, ?_⟩
    · simp only [hxb, ite_false, sub_self]
      exact measureReal_nonneg
    · intro θ hθ
      exact (hxM hθ.1).elim
 theorem SmoothMeanPeriodData.exists_marked_band_family
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (hMS : M \ {b} ⊆ S) (hbS : b ∉ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U)
    (hend : ∀ γ : A, b ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2)) :
    ∃ lo hi : T → ℝ,
      (∀ s, 0 ≤ hi s - lo s) ∧
      (∀ s, hi s - lo s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      Summable (fun s => (hi s - lo s) ^ 2) ∧
      ∀ s, {θ : UnitAddCircle | (σ s, θ) ∈ periodBandGraph U M b Q.patch Q.branch} ⊆
        ((↑) : ℝ → UnitAddCircle) '' Icc (lo s) (hi s) := by
  classical
  choose lo hi hnon hbound hfiber using fun s =>
    Q.exists_marked_band hsch hsep A K hK hKS η F f hf hmap hdense hMS hbS h0 h1 hF (hσ s)
  have hhit : (η : Measure A).real {γ | b ∈ range γ.val} = 1 := by
    have heq : {γ : A | b ∈ range γ.val} = univ := eq_univ_of_forall hend
    simp only [heq, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hle (s : T) : hi s - lo s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val} := by
    by_cases hs : σ s = b
    · simpa only [hs, ite_true, hhit] using hbound s
    · simpa only [hs, ite_false] using hbound s
  refine ⟨lo, hi, hnon, hle, ?_, hfiber⟩
  exact Summable.of_nonneg_of_le (fun s => sq_nonneg _) (fun s =>
    (sq_le_sq₀ (hnon s) measureReal_nonneg).mpr (hle s)) hbudget
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanMarkedBranchBands ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem SmoothMeanPeriodData.exists_marked_branch_band
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (hMS : M \ {b} ⊆ S) (hbS : b ∉ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    {x : Sphere} (hx : x ∉ U) :
    ∃ lo hi : ℝ, 0 ≤ hi - lo ∧
      hi - lo ≤ (if x = b then 1 else (η : Measure A).real {γ | x ∈ range γ.val}) ∧
      {θ : UnitAddCircle | (x, θ) ∈ periodBandGraph U M b Q.patch Q.branch} ⊆
        ((↑) : ℝ → UnitAddCircle) '' Icc lo hi ∧
      (x ∈ M → x ≠ b → ∃ i : Q.Index, x ∈ Q.patch i ∧
        lo = liminf (Q.branch i) (𝓝[U] x) ∧ hi = limsup (Q.branch i) (𝓝[U] x)) := by
  classical
  by_cases hxb : x = b
  · refine ⟨0, 1, by norm_num, by simp only [hxb, ite_true, sub_zero, le_refl], ?_, ?_⟩
    intro θ _
    refine ⟨unitCircleCut θ, ?_, ?_⟩
    · simpa only [unitCircleCut, zero_add, mem_Icc] using
        (show (0 : ℝ) ≤ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ∧
          (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ≤ 0 + 1 from
          ⟨(AddCircle.equivIco (1 : ℝ) 0 θ).property.1,
            (AddCircle.equivIco (1 : ℝ) 0 θ).property.2.le⟩)
    · simp only [unitCircleCut, AddCircle.coe_equivIco]
    · intro _ hne
      exact (hne hxb).elim
  by_cases hxM : x ∈ M
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (Q.cover (hMS ⟨hxM, hxb⟩))
    let lo := liminf (Q.branch i) (𝓝[U] x)
    let hi := limsup (Q.branch i) (𝓝[U] x)
    let : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp
      (show x ∈ closure U by rw [hdense.closure_eq]; trivial)
    have hbnd : ∀ᶠ y in 𝓝[U] x, -(Q.bound i) ≤ Q.branch i y ∧ Q.branch i y ≤ Q.bound i :=
      Eventually.of_forall (fun y => abs_le.mp (Q.bounded i y))
    have hle : lo ≤ hi := liminf_le_limsup
      (isBoundedUnder_of_eventually_le (hbnd.mono fun _ h => h.2))
      (isBoundedUnder_of_eventually_ge (hbnd.mono fun _ h => h.1))
    refine ⟨lo, hi, sub_nonneg.mpr hle, ?_, ?_, ?_⟩
    · simpa only [hxb, ite_false] using Q.branch_width_le_hit hsch hsep A K hK hKS η F f hf
        hmap hdense h0 h1 hF i ⟨hxM, hx⟩ hxi
    · have hcompat : ∀ i j y, y ∈ Q.patch i → y ∈ Q.patch j → ∀ θ,
          (y, θ) ∈ circleBandGraph U (Q.branch i) ↔
            (y, θ) ∈ circleBandGraph U (Q.branch j) := by
        intro i j y hyi hyj θ
        obtain ⟨k, hk⟩ := Q.transition i j y hyi hyj
        exact (Set.ext_iff.mp (circleBand_fiber_eq_of_eventually_add_int hk) θ).symm
      rw [periodBandGraph_fiber_on_patch U M b Q.patch Q.branch
        (fun i hi => hbS (Q.patch_closure i (subset_closure hi))) hcompat hxM hxi,
        circleBandGraph_fiber_eq_image_realFiber,
        intervalFiberHull_clusterGraph_eq_boundary_band
          (fun y _ => Q.bounded i y) (show x ∈ closure U by rw [hdense.closure_eq]; trivial)]
    · exact fun _ _ => ⟨i, hxi, rfl, rfl⟩
  · refine ⟨0, 0, by norm_num, ?_, ?_, ?_⟩
    · simp only [hxb, ite_false, sub_self]
      exact measureReal_nonneg
    · intro θ hθ
      exact (hxM hθ.1).elim
    · exact fun h _ => (hxM h).elim
 theorem SmoothMeanPeriodData.exists_marked_branch_band_family
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hdense : Dense U) {b : Sphere} {π : Sphere → Sphere}
    (hMS : M \ {b} ⊆ S) (hbS : b ∉ S)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U)
    (hend : ∀ γ : A, b ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2)) :
    ∃ lo hi : T → ℝ,
      (∀ s, 0 ≤ hi s - lo s) ∧
      (∀ s, hi s - lo s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      Summable (fun s => (hi s - lo s) ^ 2) ∧
      (∀ s, {θ : UnitAddCircle | (σ s, θ) ∈ periodBandGraph U M b Q.patch Q.branch} ⊆
        ((↑) : ℝ → UnitAddCircle) '' Icc (lo s) (hi s)) ∧
      ∀ s, σ s ∈ M → σ s ≠ b → ∃ i : Q.Index, σ s ∈ Q.patch i ∧
        lo s = liminf (Q.branch i) (𝓝[U] (σ s)) ∧
        hi s = limsup (Q.branch i) (𝓝[U] (σ s)) := by
  classical
  choose lo hi hnon hbound hfiber hbranch using fun s =>
    Q.exists_marked_branch_band hsch hsep A K hK hKS η F f hf hmap hdense hMS hbS h0 h1 hF (hσ s)
  have hhit : (η : Measure A).real {γ | b ∈ range γ.val} = 1 := by
    have heq : {γ : A | b ∈ range γ.val} = univ := eq_univ_of_forall hend
    simp only [heq, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hle (s : T) : hi s - lo s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val} := by
    by_cases hs : σ s = b
    · simpa only [hs, ite_true, hhit] using hbound s
    · simpa only [hs, ite_false] using hbound s
  refine ⟨lo, hi, hnon, hle, ?_, hfiber, hbranch⟩
  exact Summable.of_nonneg_of_le (fun s => sq_nonneg _) (fun s =>
    (sq_le_sq₀ (hnon s) measureReal_nonneg).mpr (hle s)) hbudget
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MarkedBranchNeighborhoods ===
section
open Set Function Filter Classical
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_marked_branch_neighborhoods
    {n : ℕ} {S : Type*} (L : Fin n → Type*)
    (U : Set Sphere) (M : Fin n → Set Sphere) (hM : ∀ l, IsClosed (M l))
    (hboundary : ∀ l, frontier (M l) ⊆ U)
    (σ : S → Sphere) (hσ : ∀ s, σ s ∉ U) (singular : Fin n → Sphere)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (v : ∀ l, L l → Sphere → ℝ) (B : ∀ l, L l → ℝ)
    (hbound : ∀ l i x, |v l i x| ≤ B l i)
    (a b : Fin n → S → ℝ)
    (hband : ∀ s l, σ s ∈ M l → σ s ≠ singular l → ∃ i : L l,
      σ s ∈ P l i ∧ a l s = liminf (v l i) (𝓝[U] (σ s)) ∧
        b l s = limsup (v l i) (𝓝[U] (σ s))) :
    ∃ (N : S → Set Sphere) (u : S → Fin n → Sphere → ℝ) (C : S → Fin n → ℝ),
      (∀ s, IsOpen (N s) ∧ σ s ∈ N s) ∧
      (∀ s l, σ s ∈ M l → N s ⊆ interior (M l)) ∧
      (∀ s l, σ s ∉ M l → Disjoint (N s) (M l)) ∧
      (∀ s l x, |u s l x| ≤ C s l) ∧
      (∀ s l, σ s ∈ M l → σ s ≠ singular l → ∃ i : L l,
        N s ⊆ P l i ∧ u s l = v l i) ∧
      ∀ s l, σ s ∈ M l → σ s ≠ singular l →
        limsup (u s l) (𝓝[U ∩ N s] (σ s)) -
          liminf (u s l) (𝓝[U ∩ N s] (σ s)) = b l s - a l s := by
  let A (s : S) (l : Fin n) : Prop := σ s ∈ M l ∧ σ s ≠ singular l
  let idx (s : S) (l : Fin n) (h : A s l) : L l := Classical.choose (hband s l h.1 h.2)
  have hi (s : S) (l : Fin n) (h : A s l) :
      σ s ∈ P l (idx s l h) ∧ a l s = liminf (v l (idx s l h)) (𝓝[U] (σ s)) ∧
        b l s = limsup (v l (idx s l h)) (𝓝[U] (σ s)) := Classical.choose_spec (hband s l h.1 h.2)
  let V (s : S) (l : Fin n) : Set Sphere :=
    if h : A s l then interior (M l) ∩ P l (idx s l h)
    else if σ s ∈ M l then interior (M l) else (M l)ᶜ
  let N (s : S) : Set Sphere := ⋂ l, V s l
  let u (s : S) (l : Fin n) : Sphere → ℝ :=
    if h : A s l then v l (idx s l h) else fun _ => 0
  let C (s : S) (l : Fin n) : ℝ := if h : A s l then B l (idx s l h) else 0
  have hint (s : S) (l : Fin n) (hs : σ s ∈ M l) : σ s ∈ interior (M l) :=
    (mem_interior_iff_notMem_frontier hs).mpr (fun hb => hσ s (hboundary l hb))
  have hV (s : S) (l : Fin n) : IsOpen (V s l) ∧ σ s ∈ V s l := by
    by_cases h : A s l
    · simp only [V, dif_pos h]
      exact ⟨isOpen_interior.inter (hP l _), hint s l h.1, (hi s l h).1⟩
    · simp only [V, dif_neg h]
      by_cases hm : σ s ∈ M l
      · simp only [if_pos hm]
        exact ⟨isOpen_interior, hint s l hm⟩
      · simp only [if_neg hm]
        exact ⟨(hM l).isOpen_compl, hm⟩
  have hN (s : S) : IsOpen (N s) ∧ σ s ∈ N s :=
    ⟨isOpen_iInter_of_finite (fun l => (hV s l).1), mem_iInter.mpr (fun l => (hV s l).2)⟩
  have hsub (s : S) (l : Fin n) : N s ⊆ V s l := iInter_subset (V s) l
  refine ⟨N, u, C, hN, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l hm x hx
    have hxV := hsub s l hx
    by_cases h : A s l
    · have hx' : x ∈ interior (M l) ∩ P l (idx s l h) := by
        simpa only [V, dif_pos h] using hxV
      exact hx'.1
    · simpa only [V, dif_neg h, if_pos hm] using hxV
  · intro s l hm
    have ha : ¬A s l := fun h => hm h.1
    have hs : N s ⊆ (M l)ᶜ := by
      simpa only [V, dif_neg ha, if_neg hm] using hsub s l
    exact Set.disjoint_left.mpr (fun _ hx hxm => hs hx hxm)
  · intro s l x
    by_cases h : A s l
    · simpa only [u, C, dif_pos h] using hbound l (idx s l h) x
    · simp only [u, C, dif_neg h, abs_zero, le_refl]
  · intro s l hm hb
    let h : A s l := ⟨hm, hb⟩
    refine ⟨idx s l h, ?_, by simp only [u, dif_pos h]⟩
    intro x hx
    have hxV : x ∈ interior (M l) ∩ P l (idx s l h) := by
      simpa only [V, dif_pos h] using hsub s l hx
    exact hxV.2
  · intro s l hm hb
    let h : A s l := ⟨hm, hb⟩
    have hn : 𝓝[U ∩ N s] (σ s) = 𝓝[U] (σ s) :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds ((hN s).1.mem_nhds (hN s).2))
    rw [hn]
    simp only [u, dif_pos h]
    rw [← (hi s l h).2.1, ← (hi s l h).2.2]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MarkedPhysicalBranches ===
section
open Set Function Filter Classical
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem exists_marked_physical_branches
    {n : ℕ} {S : Type*} (L : Fin n → Type*)
    (U G : Set Sphere) (π : Sphere → Sphere)
    (M : Fin n → Set Sphere) (hM : ∀ l, IsClosed (M l))
    (hboundary : ∀ l, frontier (M l) ⊆ U)
    (σ : S → Sphere) (hσ : ∀ s, σ s ∉ U) (singular : Fin n → Sphere)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (v : ∀ l, L l → Sphere → ℝ) (B : ∀ l, L l → ℝ)
    (hbound : ∀ l i x, |v l i x| ≤ B l i)
    (a b : Fin n → S → ℝ)
    (hband : ∀ s l, σ s ∈ M l → σ s ≠ singular l → ∃ i : L l,
      σ s ∈ P l i ∧ a l s = liminf (v l i) (𝓝[U] (σ s)) ∧
        b l s = limsup (v l i) (𝓝[U] (σ s)))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hv : ∀ l i, ContDiffOn ℝ ∞
      (fun x : ℝ × ℝ => v l i (π (Complex.equivRealProdCLM.symm x : Sphere)))
      (realChartDomain G ∩ realChartDomain (π ⁻¹' P l i)))
    (hproj : ∀ l i x, x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' P l i) →
      (v l i (π (Complex.equivRealProdCLM.symm x : Sphere)) : UnitAddCircle) = f l x) :
    ∃ (N : S → Set Sphere) (u : S → Fin n → Sphere → ℝ) (C : S → Fin n → ℝ),
      (∀ s, IsOpen (N s) ∧ σ s ∈ N s) ∧
      (∀ s l, σ s ∈ M l → N s ⊆ interior (M l)) ∧
      (∀ s l, σ s ∉ M l → Disjoint (N s) (M l)) ∧
      (∀ s l x, |u s l x| ≤ C s l) ∧
      (∀ s l, σ s ∈ M l → σ s ≠ singular l →
        limsup (u s l) (𝓝[U ∩ N s] (σ s)) -
          liminf (u s l) (𝓝[U ∩ N s] (σ s)) = b l s - a l s) ∧
      (∀ s l, σ s ∈ M l → σ s ≠ singular l → ContDiffOn ℝ ∞
        (fun x : ℝ × ℝ => u s l (π (Complex.equivRealProdCLM.symm x : Sphere)))
        (realChartDomain G ∩ realChartDomain (π ⁻¹' N s))) ∧
      (∀ s l, σ s ∈ M l → σ s ≠ singular l → ∀ x,
        x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' N s) →
        (u s l (π (Complex.equivRealProdCLM.symm x : Sphere)) : UnitAddCircle) = f l x) := by
  obtain ⟨N, u, C, hN, hNM, hdisj, hb, hchosen, hwidth⟩ :=
    exists_marked_branch_neighborhoods L U M hM hboundary σ hσ singular P hP v B hbound a b hband
  refine ⟨N, u, C, hN, hNM, hdisj, hb, hwidth, ?_, ?_⟩
  · intro s l hs hne
    obtain ⟨i, hNP, hu⟩ := hchosen s l hs hne
    rw [hu]
    apply (hv l i).mono
    intro x hx
    exact ⟨hx.1, hNP hx.2⟩
  · intro s l hs hne x hx
    obtain ⟨i, hNP, hu⟩ := hchosen s l hs hne
    rw [hu]
    exact hproj l i x ⟨hx.1, hNP hx.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCoordinateData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure MaskedCoordinateData {T : Type*} (G U : Set Sphere)
    (π : Sphere → Sphere) (σ : T → Sphere) where
  graph : Set (Sphere × UnitAddCircle)
  graph_closed : IsClosed graph
  mask : Set Sphere
  mask_closed : IsClosed mask
  mask_frontier : frontier mask ⊆ U
  singular : T
  Index : Type
  patch : Index → Set Sphere
  patch_open : ∀ i, IsOpen (patch i)
  cover : mask \ {σ singular} ⊆ ⋃ i, patch i
  branch : Index → Sphere → ℝ
  bound : Index → ℝ
  branch_bounded : ∀ i x, |branch i x| ≤ bound i
  physical : (ℝ × ℝ) → UnitAddCircle
  measurable : Measurable physical
  gradient_measurable : Measurable (circleGradient physical)
  smooth : SmoothCircleOn physical (realChartDomain G ∩ interior (physicalMask π mask))
  energy : MemLp (circleGradient physical) 2
    ((volume.restrict (realChartDomain G)).restrict (physicalMask π mask))
  physical_graph : ∀ x ∈ realChartDomain G ∩ interior (physicalMask π mask),
    (π (Complex.equivRealProdCLM.symm x : Sphere), physical x) ∈ graph
  branch_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun x : ℝ × ℝ => branch i (π (Complex.equivRealProdCLM.symm x : Sphere)))
    (realChartDomain G ∩ realChartDomain (π ⁻¹' patch i))
  branch_projection : ∀ i x, x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' patch i) →
    (branch i (π (Complex.equivRealProdCLM.symm x : Sphere)) : UnitAddCircle) = physical x
  lower : T → ℝ
  upper : T → ℝ
  width_nonneg : ∀ s, 0 ≤ upper s - lower s
  width_summable : Summable (fun s => (upper s - lower s) ^ 2)
  marked_fiber : ∀ s, {t : UnitAddCircle | (σ s, t) ∈ graph} ⊆
    ((↑) : ℝ → UnitAddCircle) '' Icc (lower s) (upper s)
  marked_branch : ∀ s, σ s ∈ mask → σ s ≠ σ singular → ∃ i,
    σ s ∈ patch i ∧ lower s = liminf (branch i) (𝓝[U] (σ s)) ∧
      upper s = limsup (branch i) (𝓝[U] (σ s))
  free_fiber : ∀ x ∈ π '' Gᶜ, x ∉ range σ → {t : UnitAddCircle | (x, t) ∈ graph}.Subsingleton
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OrderedCoordinateExhaustion ===
section
open Set Function Filter
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_ordered_coordinate_exhaustion
    {C : Type*} [LinearOrder C] [Countable C] (real : ℕ → C) (hinj : Injective real) :
    ∃ (size : ℕ → ℕ) (label : ∀ n, Fin (size n) ↪o C)
      (slot : ∀ n, Fin (n + 1) → Fin (size n)),
      (∀ n, 0 < size n) ∧
      (∀ n, Injective (slot n)) ∧
      (∀ n j, label n (slot n j) = real j) ∧
      Monotone (fun n => range (label n)) ∧
      ∀ c, ∀ᶠ n in atTop, c ∈ range (label n) := by
  classical
  obtain ⟨F, hF, hmono, hcover⟩ := exists_increasing_finite_marks C
  let L (n : ℕ) : Finset C := (hF n).toFinset ∪ (Finset.range (n + 1)).image real
  let label (n : ℕ) : Fin (L n).card ↪o C := (L n).orderEmbOfFin rfl
  have hmem (n : ℕ) (j : Fin (n + 1)) : real j ∈ L n := by
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr j.isLt, rfl⟩)
  let slot (n : ℕ) (j : Fin (n + 1)) : Fin (L n).card :=
    ((L n).orderIsoOfFin rfl).symm ⟨real j, hmem n j⟩
  have hslot (n : ℕ) (j : Fin (n + 1)) : label n (slot n j) = real j :=
    congrArg Subtype.val (((L n).orderIsoOfFin rfl).apply_symm_apply ⟨real j, hmem n j⟩)
  have hrange (n : ℕ) : range (label n) = (L n : Set C) := (L n).range_orderEmbOfFin rfl
  refine ⟨fun n => (L n).card, label, slot, ?_, ?_, hslot, ?_, ?_⟩
  · intro n
    exact Finset.card_pos.mpr ⟨real 0, hmem n ⟨0, Nat.succ_pos n⟩⟩
  · intro n i j hij
    apply Fin.ext
    apply hinj
    exact (hslot n i).symm.trans ((congrArg (label n) hij).trans (hslot n j))
  · intro n m hnm
    change range (label n) ⊆ range (label m)
    rw [hrange, hrange]
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ ((hF m).mem_toFinset.mpr
        (hmono hnm ((hF n).mem_toFinset.mp hc)))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hnm 1)), rfl⟩)
  · intro c
    filter_upwards [hcover c] with n hn
    rw [hrange]
    exact Finset.mem_union_left _ ((hF n).mem_toFinset.mpr hn)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedModelTerminalBranches ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedModelData.terminal_branches
    {I J : Type*} [Fintype I] [Fintype J] {n N : ℕ}
    {T : I → ℂ ≃ₜ ℂ} {H : J → ℂ ≃ₜ ℂ}
    {G K : Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
    {f : Fin n → (ℝ × ℝ) → UnitAddCircle} {χ : (ℝ × ℝ) → ℝ}
    {θ : Fin n → ℝ} {ε : ℝ}
    (Q : MaskedModelData T H G K M f χ N θ ε)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O i)
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (S : Fin n → Finset I) (a : I → Fin n → ℝ)
    (hu : ∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (u i l) (O i))
    (hOM : ∀ l i, i ∈ S l → O i ⊆ M l)
    (hproj : ∀ l i, i ∈ S l → ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (ha : ∀ l i, i ∈ S l → 0 ≤ a i l)
    (hbound : ∀ l i, i ∈ S l → ∀ x ∈ frontier (jordanInterior (T i)),
      ∀ y ∈ frontier (jordanInterior (T i)),
      |shiftedStaircase (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ l)
          (u i l (Complex.equivRealProdCLM x)) -
        shiftedStaircase (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ l)
          (u i l (Complex.equivRealProdCLM y))| ≤ a i l + 4 * reciprocalGridStep N)
    {η : ℝ} (hsmall : reciprocalGridStep N * Real.sqrt (Fintype.card I : ℝ) < η) :
    ∃ w : I → Fin n → (ℝ × ℝ) → ℝ,
      (∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (w i l) (O i) ∧
        ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior (T i))), (w i l x : UnitAddCircle) = Q.functions l x) ∧
      ∀ l, Real.sqrt (∑ i ∈ S l,
        max (Metric.diam (w i l '' frontier (realJordanInterior (T i))) - a i l) 0 ^ 2) < 4 * η := by
  apply physical_masked_terminal_branches T H hTH O hO hTO M Q.base Q.functions χ u S a hu
    ?_ hχone N (staircaseWidth_pos (reciprocalGridStep_pos N) Q.widthIndex)
    (staircaseWidth_lt (reciprocalGridStep_pos N) Q.widthIndex) θ Q.filled ha hbound hsmall
  intro l i hi x hx
  exact (hproj l i hi x hx).trans ((Q.base_mask l).self_of_nhdsSet (hOM l i hi hx)).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.MarkedModelTerminalControl ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem marked_model_terminal_control
    {I J : Type*} [Fintype I] [Fintype J] {n N : ℕ}
    {G B : Set Sphere} (hG : IsOpen G) {π : Sphere → Sphere} (hπ : Continuous π)
    {p : I → Sphere} {O : I → Set Sphere}
    (D : PhysicalTerminalDisks G π B p O) (H : J → ℂ ≃ₜ ℂ)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (D.H i))) (closure (jordanInterior (H j))))
    {K : Set (ℝ × ℝ)} (Mask : Fin n → Set Sphere)
    {f : Fin n → (ℝ × ℝ) → UnitAddCircle} {χ : (ℝ × ℝ) → ℝ}
    {θ : Fin n → ℝ} {ε : ℝ}
    (Q : MaskedModelData D.H H (realChartDomain G) K (fun l => physicalMask π (Mask l)) f χ N θ ε)
    (hTC : ∀ i, Disjoint (closedTerminalCap (D.H i)) (cutoffCore χ))
    (V : I → Set Sphere) (hV : ∀ i, IsOpen (V i)) (hOV : ∀ i, O i ⊆ V i)
    (u : I → Fin n → Sphere → ℝ) (S : Fin n → Finset I) (a : I → Fin n → ℝ)
    (hVM : ∀ l i, i ∈ S l → V i ⊆ Mask l)
    (hu : ∀ l i, i ∈ S l → ContDiffOn ℝ ∞
      (fun x : ℝ × ℝ => u i l (π (Complex.equivRealProdCLM.symm x : Sphere)))
      (realChartDomain G ∩ realChartDomain (π ⁻¹' V i)))
    (hproj : ∀ l i, i ∈ S l → ∀ x,
      x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' V i) →
      (u i l (π (Complex.equivRealProdCLM.symm x : Sphere)) : UnitAddCircle) = f l x)
    (ha : ∀ l i, i ∈ S l → 0 ≤ a i l)
    (hbound : ∀ l i, i ∈ S l → ∀ x ∈ frontier (jordanInterior (D.H i)),
      ∀ y ∈ frontier (jordanInterior (D.H i)),
      |shiftedStaircase (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ l) (u i l (π (x : Sphere))) -
        shiftedStaircase (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ l) (u i l (π (y : Sphere)))| ≤
          a i l + 4 * reciprocalGridStep N)
    {η : ℝ} (hsmall : reciprocalGridStep N * Real.sqrt (Fintype.card I : ℝ) < η) :
    ∃ (E : I → Set (ℝ × ℝ)) (w : I → Fin n → (ℝ × ℝ) → ℝ),
      (∀ i, IsOpen (E i) ∧ frontier (realJordanInterior (D.H i)) ⊆ E i) ∧
      (∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (w i l) (E i) ∧
        ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior (D.H i))), (w i l x : UnitAddCircle) = Q.functions l x) ∧
      ∀ l, Real.sqrt (∑ i ∈ S l,
        max (Metric.diam (w i l '' frontier (realJordanInterior (D.H i))) - a i l) 0 ^ 2) < 4 * η := by
  let E (i : I) := (realChartDomain G ∩ realChartDomain (π ⁻¹' V i)) ∩ interior {x | χ x = 1}
  have hE (i : I) : IsOpen (E i) :=
    ((isOpen_realChartDomain hG).inter (isOpen_realChartDomain ((hV i).preimage hπ))).inter isOpen_interior
  have hDE (i : I) : frontier (realJordanInterior (D.H i)) ⊆ E i := by
    rw [frontier_realJordanInterior]
    rintro x ⟨z, hz, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
        (D.frontier_good i z hz).1
    · simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
        hOV i (D.closure_subset i (frontier_subset_closure hz))
    · exact boundary_in_one_plateau_of_disjoint_cutoffCore (D.H i) χ (hTC i) z hz
  obtain ⟨w, hw, hexcess⟩ := Q.terminal_branches hTH E hE hDE
    (fun i l x => u i l (π (Complex.equivRealProdCLM.symm x : Sphere))) S a
    (fun l i hi => (hu l i hi).mono inter_subset_left)
    (fun l i hi x hx => hVM l i hi hx.1.2)
    (fun l i hi x hx => hproj l i hi x hx.1)
    (fun i x hx => (show x ∈ {y | χ y = 1} from interior_subset hx.2)) ha
    (fun l i hi x hx y hy => by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hbound l i hi x hx y hy) hsmall
  exact ⟨E, w, fun i => ⟨hE i, hDE i⟩, hw, hexcess⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCoordinateModel ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_model_of_masked_coordinates
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    {G U : Set Sphere} (hG : IsOpen G) (hinfty : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) (hUB : U ⊆ (π '' Gᶜ)ᶜ)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) {S : Type*} [Countable S]
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (hσU : ∀ s, σ s ∉ U) (C : Fin n → MaskedCoordinateData G U π σ)
    (Flag : Set S) (hFlag : Flag.Finite) (hflag : ∀ l, (C l).singular ∈ Flag)
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (C j).graph (fun l => (C l).graph) labels) = 0)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    ∃ (K : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ),
      let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair
        (fun l => (C l).lower) (fun l => (C l).upper) θ
      A.Finite ∧ ∃ (D : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => σ s) (fun s => O s))
        (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ)
        (Q : MaskedModelData D.H H (realChartDomain G) K
          (fun l => physicalMask π (C l).mask) (fun l => (C l).physical) χ N θ ε),
        k₀ ≤ Q.widthIndex ∧ IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ realChartDomain G ∧
        IsCompact (closure Kᶜ) ∧ sphericalCore K ⊆ openCompletedRegion D.H ∧
        reciprocalGridStep N < ρ ∧
        ∃ (E : A → Set (ℝ × ℝ)) (w : A → Fin n → (ℝ × ℝ) → ℝ),
          (∀ s, IsOpen (E s) ∧ frontier (realJordanInterior (D.H s)) ⊆ E s) ∧
          (∀ l (s : A), σ s ∈ (C l).mask → σ s ≠ σ (C l).singular →
            ContDiffOn ℝ ∞ (w s l) (E s) ∧
              ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior (D.H s))),
                (w s l x : UnitAddCircle) = Q.functions l x) ∧
          ∀ l, Real.sqrt (∑' s : {s : A // σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular},
            max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
              ((C l).upper s - (C l).lower s)) 0 ^ 2) < ε := by
  obtain ⟨V, u, B, hV, hVM, _, hub, hwidth, hus, hup⟩ :=
    exists_marked_physical_branches (fun l => (C l).Index) U G π
      (fun l => (C l).mask) (fun l => (C l).mask_closed) (fun l => (C l).mask_frontier)
      σ hσU (fun l => σ (C l).singular) (fun l => (C l).patch) (fun l => (C l).patch_open)
      (fun l => (C l).branch) (fun l => (C l).bound) (fun l => (C l).branch_bounded)
      (fun l => (C l).lower) (fun l => (C l).upper) (fun s l => (C l).marked_branch s)
      (fun l => (C l).physical) (fun l => (C l).branch_smooth) (fun l => (C l).branch_projection)
  let O' (s : S) := O s ∩ V s
  have hO' (s : S) : O' s ∈ 𝓝 (σ s) := inter_mem (hO s) ((hV s).1.mem_nhds (hV s).2)
  let active (s : S) (l : Fin n) := σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular
  obtain ⟨K, χ, N, θ, hA, D, m, H, Q, hk, hK, hK₀K, hKG, hKc, hKQ,
      _, _, _, hTC, hTH, hN, hcard, hosc⟩ :=
    exists_assembled_masked_model hsard hsch hcompact hfinite G hG hinfty
      π hπ hclosed hsurj hr hTD hK₀ hK₀G hn (fun l => (C l).graph)
      (fun l => (C l).graph_closed) σ hσ hσB (fun l => (C l).lower)
      (fun l => (C l).upper) Flag hFlag (fun l => (C l).width_nonneg)
      (fun l => (C l).width_summable) (fun l => (C l).marked_fiber)
      (fun l => (C l).Index) (fun l => (C l).mask) (fun l => (C l).mask_closed)
      (fun l => ((C l).mask_frontier).trans hUB) (fun l => (C l).singular) hflag
      (fun l => (C l).patch) (fun l => (C l).patch_open) (fun l => (C l).cover)
      (fun l => (C l).physical) (fun l => (C l).smooth) (fun l => (C l).measurable)
      (fun l => (C l).gradient_measurable) (fun l => (C l).energy)
      (fun l i x => (C l).branch i (π (Complex.equivRealProdCLM.symm x : Sphere)))
      (fun l => (C l).branch_smooth) (fun l => (C l).branch_projection)
      (fun l => (C l).physical_graph) O' hO' (fun s => U ∩ V s) u B
      (fun s l x _ => hub s l x)
      (fun s z hzG hz => ⟨hPU z hzG, hz.2⟩) active
      (fun s l hs => (hwidth s l hs.1 hs.2).le)
      (fun x hx hfree l => (C l).free_fiber x hx hfree) hcompat hε hρ k₀
  let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair
    (fun l => (C l).lower) (fun l => (C l).upper) θ
  let : Fintype A := hA.fintype
  let selected (l : Fin n) : Finset A := Finset.univ.filter (fun s => active s l)
  obtain ⟨E, w, hE, hw, hexcess⟩ := marked_model_terminal_control hG hπ D H hTH
    (fun l => (C l).mask) Q hTC (fun s => V s) (fun s => (hV s).1)
    (fun s => inter_subset_right) (fun s => u s) selected
    (fun s l => (C l).upper s - (C l).lower s)
    (fun l s hs => (hVM s l (Finset.mem_filter.mp hs).2.1).trans interior_subset)
    (fun l s hs => hus s l (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2)
    (fun l s hs => hup s l (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2)
    (fun l s _ => (C l).width_nonneg s)
    (fun l s hs => hosc s l (Finset.mem_filter.mp hs).2 _ _)
    (by simpa only [A, Set.fintypeCard_eq_ncard] using hcard)
  let D' : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => σ s) (fun s => O s) :=
    { D with closure_subset := fun s z hz => (D.closure_subset s hz).1 }
  refine ⟨K, χ, N, θ, hA, D', m, H, Q, hk, hK, hK₀K, hKG, hKc, hKQ, hN,
    E, w, hE, ?_, ?_⟩
  · intro l s hs hn
    exact hw l s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hn⟩)
  · intro l
    have he : (∑' s : {s : A // σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular},
        max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
          ((C l).upper s - (C l).lower s)) 0 ^ 2) =
        ∑ s ∈ selected l, max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
          ((C l).upper s - (C l).lower s)) 0 ^ 2 := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype
        (p := fun s : A => σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular) (selected l)
        (by intro s; simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, active])
        (fun s => max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
          ((C l).upper s - (C l).lower s)) 0 ^ 2)).symm
    rw [he]
    exact (hexcess l).trans (by linarith)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCoordinateStage ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure MaskedCoordinateStage {S : Type*} {n : ℕ} {G U : Set Sphere}
    {π : Sphere → Sphere} {σ : S → Sphere} (C : Fin n → MaskedCoordinateData G U π σ)
    (Flag : Set S) (O : S → Set Sphere) (K₀ : Set (ℝ × ℝ)) (ε ρ : ℝ) (k₀ : ℕ) where
  indices : Set S
  indices_finite : indices.Finite
  flags : Flag ⊆ indices
  terminals : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : indices => σ s) (fun s => O s)
  fillCount : ℕ
  filling : Fin fillCount → ℂ ≃ₜ ℂ
  core : Set (ℝ × ℝ)
  core_closed : IsClosed core
  core_contains : K₀ ⊆ interior core
  core_source : core ⊆ realChartDomain G
  core_cocompact : IsCompact (closure coreᶜ)
  core_model : sphericalCore core ⊆ openCompletedRegion terminals.H
  cutoff : (ℝ × ℝ) → ℝ
  grid : ℕ
  offset : Fin n → ℝ
  small_grid : reciprocalGridStep grid < ρ
  model : MaskedModelData terminals.H filling (realChartDomain G) core
    (fun l => physicalMask π (C l).mask) (fun l => (C l).physical) cutoff grid offset ε
  late_width : k₀ ≤ model.widthIndex
  terminal_domain : indices → Set (ℝ × ℝ)
  terminal_branch : indices → Fin n → (ℝ × ℝ) → ℝ
  terminal_open : ∀ s, IsOpen (terminal_domain s)
  terminal_frontier : ∀ s, frontier (realJordanInterior (terminals.H s)) ⊆ terminal_domain s
  terminal_lift : ∀ l (s : indices), σ s ∈ (C l).mask → σ s ≠ σ (C l).singular →
    ContDiffOn ℝ ∞ (terminal_branch s l) (terminal_domain s) ∧
    ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior (terminals.H s))),
      (terminal_branch s l x : UnitAddCircle) = model.functions l x
  terminal_excess : ∀ l, Real.sqrt
    (∑' s : {s : indices // σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular},
      max (Metric.diam (terminal_branch s l '' frontier (realJordanInterior (terminals.H s))) -
        ((C l).upper s - (C l).lower s)) 0 ^ 2) < ε
theorem nonempty_masked_coordinate_stage
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    {G U : Set Sphere} (hG : IsOpen G) (hinfty : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) (hUB : U ⊆ (π '' Gᶜ)ᶜ)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) {S : Type*} [Countable S]
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (hσU : ∀ s, σ s ∉ U) (C : Fin n → MaskedCoordinateData G U π σ)
    (Flag : Set S) (hFlag : Flag.Finite) (hflag : ∀ l, (C l).singular ∈ Flag)
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (C j).graph (fun l => (C l).graph) labels) = 0)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    Nonempty (MaskedCoordinateStage C Flag O K₀ ε ρ k₀) := by
  obtain ⟨K, χ, N, θ, hA, D, m, H, Q, hk, hK, hK₀K, hKG, hKc, hKQ, hN,
      E, w, hE, hw, hexcess⟩ :=
    exists_model_of_masked_coordinates hsard hsch hcompact hfinite hG hinfty
      π hπ hclosed hsurj hr hTD hUB hPU hK₀ hK₀G hn σ hσ hσB hσU C Flag hFlag hflag
      hcompat O hO hε hρ k₀
  exact ⟨{
    indices := gridTerminalIndices Flag (reciprocalGridStep N) upperPair
      (fun l => (C l).lower) (fun l => (C l).upper) θ
    indices_finite := hA
    flags := fun _ hs => Or.inl hs
    terminals := D
    fillCount := m
    filling := H
    core := K
    core_closed := hK
    core_contains := hK₀K
    core_source := hKG
    core_cocompact := hKc
    core_model := hKQ
    cutoff := χ
    grid := N
    offset := θ
    small_grid := hN
    model := Q
    late_width := hk
    terminal_domain := E
    terminal_branch := w
    terminal_open := fun s => (hE s).1
    terminal_frontier := fun s => (hE s).2
    terminal_lift := hw
    terminal_excess := hexcess }⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelRealSubfamily ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure ModelRealSubfamily {J I A : Type*} {n N : ℕ}
    {T : J → ℂ ≃ₜ ℂ} {H : I → ℂ ≃ₜ ℂ} {G K : Set (ℝ × ℝ)}
    {M : Fin n → Set (ℝ × ℝ)} {f : Fin n → (ℝ × ℝ) → UnitAddCircle}
    {χ : (ℝ × ℝ) → ℝ} {θ : Fin n → ℝ} {ε : ℝ}
    (Q : MaskedModelData T H G K M f χ N θ ε)
    (ι : A → Fin n) (r : A → (ℝ × ℝ) → ℝ) where
  functions : A → (ℝ × ℝ) → ℝ
  filled : IsFilledCoordinateFamily (fun i => realJordanInterior (H i))
    (G ∪ ⋃ i, realJordanInterior (H i))
    (fun j => cutoffStaircase (r j) χ (shiftedStaircase (reciprocalGridStep N)
      (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ (ι j)))) functions
  extension_contains : realChartDomain (completedRegion T) ⊆ G ∪ ⋃ i, realJordanInterior (H i)
  projection : ∀ j x, (functions j x : UnitAddCircle) = Q.functions (ι j) x
  retained : ∀ᶠ x in 𝓝ˢ K, ∀ j, functions j x = r j x
  transported : ∀ j, ContDiffOn ℝ ∞ (functions j ∘ sphereRealMap Q.inverse)
    (realChartDomain Q.domain) ∧
    ∀ x ∈ realChartDomain (openCompletedRegion T),
      ((functions j ∘ sphereRealMap Q.inverse) ∘ sphereRealMap Q.forward) =ᶠ[𝓝 x] functions j
  transported_energy : ∀ j (s : Set (ℝ × ℝ)), MeasurableSet s →
    s ⊆ realChartDomain (openCompletedRegion T) →
    (∫ y in sphereRealMap Q.forward '' s,
      gradientEnergy (functions j ∘ sphereRealMap Q.inverse) (fun _ => 1) y) =
      ∫ x in s, gradientEnergy (functions j) Q.metric x
  metric_conformal : ∀ p ∈ openCompletedRegion T, IsMetricConformalAt Q.metric Q.forward p
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelRealEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {J I A : Type*} {n N : ℕ} {T : J → ℂ ≃ₜ ℂ} {H : I → ℂ ≃ₜ ℂ}
  {G K : Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
  {f : Fin n → (ℝ × ℝ) → UnitAddCircle} {χ : (ℝ × ℝ) → ℝ}
  {θ : Fin n → ℝ} {ε : ℝ} {Q : MaskedModelData T H G K M f χ N θ ε}
  {ι : A → Fin n} {r : A → (ℝ × ℝ) → ℝ}
theorem ModelRealSubfamily.gradient_eq (W : ModelRealSubfamily Q ι r)
    (hG : IsOpen G) (j : A) {x : ℝ × ℝ}
    (hx : x ∈ G ∪ ⋃ i, realJordanInterior (H i)) :
    circleGradient (Q.functions (ι j)) x = planarGradient (W.functions j) x := by
  have he : Q.functions (ι j) = fun y => (W.functions j y : UnitAddCircle) :=
    funext (fun y => (W.projection j y).symm)
  rw [he]
  exact circleGradient_coe_eq_planarGradient
    (hG.union (isOpen_iUnion fun i => (realJordanInterior_geometry (H i)).1)) (W.filled.1 j) hx
theorem ModelRealSubfamily.source_energy (W : ModelRealSubfamily Q ι r)
    (hG : IsOpen G) (hRM : ∀ j, M (ι j) = univ)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x)
    (j : A) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEK : E ⊆ K) :
    (∫ x in realChartDomain (completedRegion T) \ E, gradientEnergy (W.functions j) Q.metric x) <
      (∫ x in G \ E, gradientEnergy (r j) (fun x => sphericalMetricFactor x • 1) x) + ε := by
  have hF : (∫ x in realChartDomain (completedRegion T) \ E,
      gradientEnergy (W.functions j) Q.metric x) =
      ∫ x in realChartDomain (completedRegion T) \ E,
        fieldEnergy (circleGradient (Q.functions (ι j))) Q.metric x := by
    apply setIntegral_congr_fun ((isClosed_real_completedRegion T).measurableSet.diff hE)
    intro x hx
    change covectorEnergy _ _ = covectorEnergy _ _
    rw [W.gradient_eq hG j (W.extension_contains hx.1)]
  have hf : (∫ x in G \ E, fieldEnergy (circleGradient (f (ι j)))
      (fun x => sphericalMetricFactor x • 1) x) =
      ∫ x in G \ E, gradientEnergy (r j) (fun x => sphericalMetricFactor x • 1) x := by
    apply setIntegral_congr_fun (hG.measurableSet.diff hE)
    intro x hx
    have he : f (ι j) = fun y => (r j y : UnitAddCircle) := funext (fun y => (hrproj j y).symm)
    change covectorEnergy _ _ = covectorEnergy _ _
    rw [he, circleGradient_coe_eq_planarGradient hG (hr j) hx.1]
  have h := Q.localized (ι j) E hE hEK
  rw [hRM j, inter_univ, inter_univ, hf, ← hF] at h
  exact h
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MixedCoordinateStage ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure MixedCoordinateStage {S : Type*} {n m : ℕ} {G U : Set Sphere}
    {π : Sphere → Sphere} {σ : S → Sphere} (C : Fin n → MaskedCoordinateData G U π σ)
    (ι : Fin m → Fin n) (r : Fin m → (ℝ × ℝ) → ℝ)
    (Flag : Set S) (O : S → Set Sphere) (K₀ : Set (ℝ × ℝ)) (ε ρ : ℝ) (k₀ : ℕ)
    extends MaskedCoordinateStage C Flag O K₀ ε ρ k₀ where
  real : ModelRealSubfamily model ι r
  real_excess : ∀ j, Real.sqrt (∑' s : indices,
    max (terminalOscillation (terminals.H s) (real.functions j) -
      ((C (ι j)).upper s - (C (ι j)).lower s)) 0 ^ 2) < ε
variable {S : Type*} {n m : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {C : Fin n → MaskedCoordinateData G U π σ} {ι : Fin m → Fin n} {r : Fin m → (ℝ × ℝ) → ℝ}
  {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
public def MixedCoordinateStage.realStage
    (T : MixedCoordinateStage C ι r Flag O K₀ ε ρ k₀)
    (hG : IsOpen G) (hRM : ∀ j, (C (ι j)).mask = univ)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) (realChartDomain G))
    (hr2 : ∀ j, MemLp (planarGradient (r j)) 2 (volume.restrict (realChartDomain G)))
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = (C (ι j)).physical x) :
    RealTransferStage G π σ r (fun j => (C (ι j)).lower) (fun j => (C (ι j)).upper)
      Flag O K₀ ε := by
  classical
  letI : Fintype T.indices := T.indices_finite.fintype
  refine {
    indices := T.indices
    finite_indices := T.indices_finite
    flags := T.flags
    terminals := T.terminals
    core := T.core
    core_closed := T.core_closed
    core_contains := T.core_contains
    core_source := T.core_source
    core_cocompact := T.core_cocompact
    core_model := T.core_model
    functions := T.real.functions
    extension := realChartDomain G ∪ ⋃ i, realJordanInterior (T.filling i)
    extension_open := (isOpen_realChartDomain hG).union
      (isOpen_iUnion fun i => (realJordanInterior_geometry (T.filling i)).1)
    extension_contains := T.real.extension_contains
    functions_smooth := T.real.filled.1
    retained := T.real.retained
    radius := T.model.radius
    radius_pos := T.model.radius_pos
    metric := T.model.metric
    metric_smooth := T.model.metric_smooth
    metric_pos := T.model.metric_pos
    metric_core := T.model.metric_core
    metric_far := T.model.metric_far
    source_energy := fun j E hE hEK => T.real.source_energy (isOpen_realChartDomain hG)
      (fun j => by simp only [hRM, physicalMask, preimage_univ, realChartDomain]) hr hrproj j hE hEK
    excess := T.real_excess
    oscillation := ?_
    domain := T.model.domain
    forward := T.model.forward
    inverse := T.model.inverse
    circle_domain := T.model.circle_domain
    equivalence := T.model.equivalence
    conformal_core := T.model.conformal_core
    principal := T.model.principal
    metric_conformal := T.real.metric_conformal
    integrable := ?_
    transported_smooth := fun j => (T.real.transported j).1 }
  · intro j
    rw [tsum_fintype]
    apply (CircleDomainRigidity.sqrt_sum_sq_le_band_add_excess
      (fun s : T.indices => terminalOscillation (T.terminals.H s) (T.real.functions j))
      (fun s : T.indices => (C (ι j)).upper s - (C (ι j)).lower s)
      (fun _ => Metric.diam_nonneg) (fun s => (C (ι j)).width_nonneg s)).trans_lt
    apply add_lt_add_of_le_of_lt
    · exact CircleDomainRigidity.finite_label_band_norm_le (fun s : T.indices => (s : S))
        Subtype.val_injective (fun s => (C (ι j)).upper s - (C (ι j)).lower s)
        (C (ι j)).width_summable
    · simpa only [tsum_fintype] using T.real_excess j
  · intro j
    exact integrableOn_gradientEnergy_with_cofinite_core
      ((isOpen_realChartDomain hG).union (isOpen_iUnion fun i =>
        (realJordanInterior_geometry (T.filling i)).1))
      (isClosed_real_completedRegion T.terminals.H) T.real.extension_contains
      T.core_closed T.core_cocompact T.core_source (T.real.filled.1 j)
      (integrable_gradientEnergy_spherical_of_memLp (hr2 j))
      (T.real.retained.mono fun _ hx => hx j) T.model.metric_smooth.continuous
      T.model.metric_pos T.model.metric_core
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealCoordinateSubfamily ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure RealCoordinateSubfamily {S A L : Type*} {G U : Set Sphere}
    {π : Sphere → Sphere} {σ : S → Sphere} (C : L → MaskedCoordinateData G U π σ)
    (ι : A → L) where
  physical : A → (ℝ × ℝ) → ℝ
  quotient : A → Sphere → ℝ
  bound : A → ℝ
  bounded : ∀ j x, x ∈ U → |quotient j x| ≤ bound j
  full_mask : ∀ j, (C (ι j)).mask = univ
  smooth : ∀ j, ContDiffOn ℝ ∞ (physical j) (realChartDomain G)
  energy : ∀ j, MemLp (planarGradient (physical j)) 2 (volume.restrict (realChartDomain G))
  pullback : ∀ j x, x ∈ realChartDomain G →
    quotient j (π (Complex.equivRealProdCLM.symm x : Sphere)) = physical j x
  projection : ∀ j x, (physical j x : UnitAddCircle) = (C (ι j)).physical x
  width : ∀ j s, limsup (quotient j) (𝓝[U] (σ s)) -
    liminf (quotient j) (𝓝[U] (σ s)) ≤ (C (ι j)).upper s - (C (ι j)).lower s
public def RealCoordinateSubfamily.reindex
    {S A L B D : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : L → MaskedCoordinateData G U π σ} {ι : A → L}
    (R : RealCoordinateSubfamily C ι) (label : B → L) (realIndex : D → A)
    (slot : D → B) (hlabel : ∀ j, label (slot j) = ι (realIndex j)) :
    RealCoordinateSubfamily (fun l => C (label l)) slot where
  physical j := R.physical (realIndex j)
  quotient j := R.quotient (realIndex j)
  bound j := R.bound (realIndex j)
  bounded j := R.bounded (realIndex j)
  full_mask j := by simpa only [hlabel] using R.full_mask (realIndex j)
  smooth j := R.smooth (realIndex j)
  energy j := R.energy (realIndex j)
  pullback j := R.pullback (realIndex j)
  projection j := by simpa only [hlabel] using R.projection (realIndex j)
  width j := by simpa only [hlabel] using R.width (realIndex j)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SubfamilyOverride ===
section
open Function Classical
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def subfamilyOverride {A L Y : Type*} (ι : A → L) (r : A → Y) (u : L → Y) (l : L) : Y :=
  if h : ∃ j, ι j = l then r (Classical.choose h) else u l
theorem subfamilyOverride_at {A L Y : Type*} (ι : A → L) (hι : Injective ι)
    (r : A → Y) (u : L → Y) (j : A) : subfamilyOverride ι r u (ι j) = r j := by
  have h : ∃ k, ι k = ι j := ⟨j, rfl⟩
  have he : Classical.choose h = j := hι (Classical.choose_spec h)
  simp only [subfamilyOverride, dif_pos h, he]
theorem subfamilyOverride_of_notMem {A L Y : Type*} (ι : A → L)
    (r : A → Y) (u : L → Y) {l : L} (hl : l ∉ Set.range ι) :
    subfamilyOverride ι r u l = u l := by
  simp only [subfamilyOverride, dif_neg (show ¬∃ j, ι j = l from hl)]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealPreservingBranches ===
section
open Set Function Filter Classical
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_real_preserving_subordinate_branches
    {I : Type*} {n : ℕ} (L : Fin n → Type*)
    (G K : Set (ℝ × ℝ)) (hG : IsOpen G) (hK : IsClosed K)
    (M : Fin n → Set (ℝ × ℝ)) (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (P : ∀ l, L l → Set (ℝ × ℝ)) (v : ∀ l, L l → (ℝ × ℝ) → ℝ)
    (hv : ∀ l a, ContDiffOn ℝ ∞ (v l a) (G ∩ P l a))
    (hproj : ∀ l a x, x ∈ G ∩ P l a → (v l a x : UnitAddCircle) = f l x)
    (B Nbh : I → Set (ℝ × ℝ)) (hNbh : ∀ i, IsOpen (Nbh i))
    (hBN : ∀ i, B i ⊆ Nbh i)
    (hbranch : ∀ i l, Disjoint (Nbh i) (M l) ∨ ∃ a, Nbh i ⊆ interior (M l) ∩ P l a)
    (χ : (ℝ × ℝ) → ℝ) (hBG : ∀ i, B i ⊆ G) (hBK : ∀ i, Disjoint (B i) K)
    (hBχ : ∀ i, B i ⊆ interior {x | χ x = 1})
    {J : Type*} (ι : J → Fin n) (hι : Injective ι)
    (r : J → (ℝ × ℝ) → ℝ) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x) :
    ∃ (O : I → Set (ℝ × ℝ)) (present : I → Fin n → Prop)
      (u : I → Fin n → (ℝ × ℝ) → ℝ),
      (∀ i, IsOpen (O i) ∧ B i ⊆ O i ∧ O i ⊆ G ∧ Disjoint (O i) K ∧
        ∀ x ∈ O i, χ x = 1) ∧
      (∀ i l, ¬present i l → Disjoint (O i) (M l)) ∧
      (∀ i l, present i l → ContDiffOn ℝ ∞ (u i l) (O i)) ∧
      (∀ i l, present i l → ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x) ∧
      (∀ i l, present i l → O i ⊆ interior (M l)) ∧
      ∀ i j, u i (ι j) = r j := by
  obtain ⟨O, present, u, hO, habsent, hu, hproj', hOM⟩ :=
    exists_subordinate_masked_branches L G K hG hK M f P v hv hproj
      B Nbh hNbh hBN hbranch χ hBG hBK hBχ
  let u' (i : I) (l : Fin n) : (ℝ × ℝ) → ℝ :=
    if h : ∃ j, ι j = l then r (Classical.choose h) else u i l
  refine ⟨O, present, u', hO, habsent, ?_, ?_, hOM, ?_⟩
  · intro i l hl
    by_cases h : ∃ j, ι j = l
    · simpa only [u', dif_pos h] using (hr (Classical.choose h)).mono (hO i).2.2.1
    · simpa only [u', dif_neg h] using hu i l hl
  · intro i l hl x hx
    by_cases h : ∃ j, ι j = l
    · simpa only [u', dif_pos h, Classical.choose_spec h] using hrproj (Classical.choose h) x
    · simpa only [u', dif_neg h] using hproj' i l hl x hx
  · intro i j
    have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
    have hj : Classical.choose h = j := hι (Classical.choose_spec h)
    simp only [u', dif_pos h, hj]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedTransferWithData ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_masked_circle_transfer_with_data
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
    (P : ℝ → (Fin n → (ℝ × ℝ) → UnitAddCircle) → Prop)
    (hfill : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → UnitAddCircle,
      IsMaskedFilledCircleFamily D Ω M (v δ) F ∧ P δ F)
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
      (∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (Q \ E) ∩ M i, fieldEnergy (circleGradient (F i)) g z) <
          (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (u i))
            (fun z => sphericalMetricFactor z • 1) z) + ε) ∧ P (staircaseWidth h k) F := by
  have hwidth : Tendsto (staircaseWidth h) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨staircaseWidth_tendsto_zero h,
      Filter.Eventually.of_forall (staircaseWidth_pos hh)⟩
  obtain ⟨k, hkcost, hlate, F, hF, hP⟩ :=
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
  refine ⟨k, F, R, g, hlate, hF, hcore, hR, hg, hPD, hmetric, hfar, hsum, ?_, hP⟩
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


-- === MOD: OAI.Analysis.CircleDomains.Topology.MixedCircleFillings ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem eventually_exists_mixed_filled_coordinates
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (u : I → Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (active : I → Fin n) {h : ℝ} (hh : 0 < h) (θ : Fin n → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice h (θ l)))
    (v : ℝ → Fin n → (ℝ × ℝ) → UnitAddCircle)
    (Ω : Set (ℝ × ℝ)) (M : Fin n → Set (ℝ × ℝ))
    (hv : ∀ δ, 0 < δ → δ < h / 4 → ∀ l,
      SmoothCircleOn (v δ l) ((Ω ∩ interior (M l)) \ ⋃ i, D i))
    (hbranch : ∀ δ i l x, x ∈ O i →
      (shiftedStaircase h δ (θ l) (u i l x) : UnitAddCircle) = v δ l x)
    {J : Type*} [Fintype J] (ι : J → Fin n) (hι : Injective ι)
    (w : ℝ → J → (ℝ × ℝ) → ℝ)
    (hw : ∀ δ, 0 < δ → δ < h / 4 → ∀ j x, x ∈ Ω →
      (∀ i, x ∉ D i) → ContDiffAt ℝ ∞ (w δ j) x)
    (hwbranch : ∀ δ i j, EqOn (w δ j)
      (fun x => shiftedStaircase h δ (θ (ι j)) (u i (ι j) x)) (O i))
    (hwproj : ∀ δ j x, (w δ j x : UnitAddCircle) = v δ (ι j) x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → UnitAddCircle,
      IsMaskedFilledCircleFamily D Ω M (v δ) F ∧
      ∃ W : J → (ℝ × ℝ) → ℝ, IsFilledCoordinateFamily D Ω (w δ) W ∧
        ∀ j x, (W j x : UnitAddCircle) = F (ι j) x := by
  classical
  have hlocal := eventually_exists_rank_one_collar_families D hfrontc hfrontconn
    O hO hDO u hu active hh θ havoid
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < h / 4 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < h / 4)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hlocal, hsmall] with δ hδ hδsmall
  obtain ⟨g, hg, hagree, hzero⟩ := hδ
  have hpair : Pairwise (Disjoint on D) := fun i j hij =>
    (hdisj hij).mono subset_closure subset_closure
  have hproj (i : I) : ∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l,
      (g i l x : UnitAddCircle) = v δ l x := by
    filter_upwards [hagree i, (hO i).mem_nhdsSet.mpr (hDO i)] with x hx hxO l
    exact (congrArg ((↑) : ℝ → UnitAddCircle) (hx l)).trans (hbranch δ i l x hxO)
  have hagreeAt (i : I) (x : ℝ × ℝ) (hx : x ∈ frontier (D i)) (l : Fin n) :
      (fun y => (g i l y : UnitAddCircle)) =ᶠ[𝓝 x] v δ l :=
    ((hproj i).filter_mono (nhds_le_nhdsSet hx)).mono (fun _ hy => hy l)
  let F : Fin n → (ℝ × ℝ) → UnitAddCircle := fun l =>
    patchOpenRegions D (fun i x => (g i l x : UnitAddCircle)) (v δ l)
  have hF : IsMaskedFilledCircleFamily D Ω M (v δ) F := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l
      exact smoothCircleOn_patchOpenRegions D hD hpair (v δ l) (hv δ hδsmall.1 hδsmall.2 l)
        (fun i => g i l) (fun i => hg i l) (fun i x hx => hagreeAt i x hx.2 l)
    · intro l x hx
      exact False.elim hx
    · intro l x hx
      exact patchOpenRegions_eq_of_notMem D (fun i x => (g i l x : UnitAddCircle)) (v δ l) hx
    · intro i
      apply eventually_nhdsSet_iff_forall.mpr
      intro x hx
      have houtside : ∀ j, x ∉ D j := by
        intro j hxj
        by_cases hji : j = i
        · subst j
          rw [(hD i).frontier_eq] at hx
          exact hx.2 hxj
        · exact Set.disjoint_left.mp (hdisj hji) (subset_closure hxj) (frontier_subset_closure hx)
      apply eventually_all.mpr
      intro l
      exact patchOpenRegions_eventuallyEq_outside D (fun i x => (g i l x : UnitAddCircle))
        (v δ l) hD houtside (fun j hj => hagreeAt j x hj l)
    · intro i l m hlm x hx
      exact circle_patch_wedges_eq_zero_inside D hD hpair (v δ) g hg
        (fun i l m hlm x _ => hzero i l m hlm x) hx l m hlm
  let W : J → (ℝ × ℝ) → ℝ := fun j =>
    patchOpenRegions D (fun i => g i (ι j)) (w δ j)
  have hrealAt (i : I) (x : ℝ × ℝ) (hx : x ∈ frontier (D i)) (j : J) :
      g i (ι j) =ᶠ[𝓝 x] w δ j := by
    have he : ∀ᶠ y in 𝓝ˢ (frontier (D i)), g i (ι j) y = w δ j y := by
      filter_upwards [hagree i, (hO i).mem_nhdsSet.mpr (hDO i)] with y hy hyO
      exact (hy (ι j)).trans (hwbranch δ i j hyO).symm
    exact he.filter_mono (nhds_le_nhdsSet hx)
  refine ⟨F, hF, W, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact contDiffOn_patchOpenRegions D (fun i => g i (ι j)) (w δ j) hD hpair
      (hw δ hδsmall.1 hδsmall.2 j)
      (fun i _ _ => (hg i (ι j)).contDiffAt)
      (fun i x hx => hrealAt i x hx.2 j)
  · intro j x hx
    exact patchOpenRegions_eq_of_notMem D (fun i => g i (ι j)) (w δ j) hx
  · intro i
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have houtside : ∀ k, x ∉ D k := by
      intro k hxk
      by_cases hki : k = i
      · subst k
        rw [(hD i).frontier_eq] at hx
        exact hx.2 hxk
      · exact Set.disjoint_left.mp (hdisj hki) (subset_closure hxk) (frontier_subset_closure hx)
    change ∀ᶠ y in 𝓝 x, ∀ j, W j y = w δ j y
    apply eventually_all.mpr
    intro j
    exact patchOpenRegions_eventuallyEq_outside D (fun k => g k (ι j)) (w δ j) hD houtside
      (fun k hk => hrealAt k x hk j)
  · intro i j k hjk x hx
    exact patchOpenRegions_wedges_eq_zero_inside D (fun i j => g i (ι j)) (w δ) hD hpair
      (fun i j k hjk x _ => hzero i (ι j) (ι k) (fun h => hjk (hι h)) x) hx j k hjk
  · intro j x
    by_cases hm : ∃ i, x ∈ D i
    · obtain ⟨i, hi⟩ := hm
      change ((patchOpenRegions D (fun i => g i (ι j)) (w δ j) x : ℝ) : UnitAddCircle) =
        patchOpenRegions D (fun i x => (g i (ι j) x : UnitAddCircle)) (v δ (ι j)) x
      exact (congrArg ((↑) : ℝ → UnitAddCircle)
        (patchOpenRegions_eq_of_mem D (fun i => g i (ι j)) (w δ j) hpair hi)).trans
        (patchOpenRegions_eq_of_mem D (fun i x => (g i (ι j) x : UnitAddCircle))
          (v δ (ι j)) hpair hi).symm
    · change ((patchOpenRegions D (fun i => g i (ι j)) (w δ j) x : ℝ) : UnitAddCircle) =
        patchOpenRegions D (fun i x => (g i (ι j) x : UnitAddCircle)) (v δ (ι j)) x
      exact (congrArg ((↑) : ℝ → UnitAddCircle)
        (patchOpenRegions_eq_of_notMem D (fun i => g i (ι j)) (w δ j) (not_exists.mp hm))).trans
        ((hwproj δ j x).trans
          (patchOpenRegions_eq_of_notMem D (fun i x => (g i (ι j) x : UnitAddCircle))
            (v δ (ι j)) (not_exists.mp hm)).symm)
theorem eventually_fill_actual_mixed_cutoff
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G : Set (ℝ × ℝ)} (hG : IsOpen G) (M : Fin n → Set (ℝ × ℝ))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (G ∩ interior (M l)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ i l x, x ∈ O i → (u i l x : UnitAddCircle) = f l x)
    (N : ℕ) (active : I → Fin n) (θ : Fin n → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice (reciprocalGridStep N) (θ l)))
    {J : Type*} [Fintype J] (ι : J → Fin n) (hι : Injective ι)
    (r : J → (ℝ × ℝ) → ℝ) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x)
    (hreal : ∀ i j, EqOn (u i (ι j)) (r j) (O i)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → UnitAddCircle,
      IsMaskedFilledCircleFamily D (G ∪ ⋃ i, D i) M
        (fun l => circleCutoff (f l) χ (shiftedStaircase (reciprocalGridStep N) δ (θ l))) F ∧
      ∃ W : J → (ℝ × ℝ) → ℝ,
        IsFilledCoordinateFamily D (G ∪ ⋃ i, D i)
          (fun j => cutoffStaircase (r j) χ
            (shiftedStaircase (reciprocalGridStep N) δ (θ (ι j)))) W ∧
        ∀ j x, (W j x : UnitAddCircle) = F (ι j) x := by
  refine eventually_exists_mixed_filled_coordinates D hD hdisj hfrontc hfrontconn
    O hO hDO u hu active (reciprocalGridStep_pos N) θ havoid
    (fun δ l => circleCutoff (f l) χ (shiftedStaircase (reciprocalGridStep N) δ (θ l)))
    (G ∪ ⋃ i, D i) M ?_ ?_ ι hι (fun δ j => cutoffStaircase (r j) χ
      (shiftedStaircase (reciprocalGridStep N) δ (θ (ι j)))) ?_ ?_ ?_
  · intro δ hδ hδh l z hz a ha
    have hzG : z ∈ G := hz.1.1.resolve_right hz.2
    exact smoothCircleOn_reciprocal_cutoff (hf l) χ hχ N hδ hδh (θ l) z ⟨hzG, hz.1.2⟩ a ha
  · intro δ i l x hx
    have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ (θ l) (r + 1) =
        shiftedStaircase (reciprocalGridStep N) δ (θ l) r + 1 := by
      simpa only [reciprocalGridStep, Nat.cast_succ] using
        shiftedStaircase_add_one (Nat.succ_pos N) δ (θ l) r
    have heq := circleCutoff_eq_lift (f l) χ hP (hproj i l x hx)
    exact (congrArg ((↑) : ℝ → UnitAddCircle)
      (cutoffStaircase_of_one (u := u i l)
        (P := shiftedStaircase (reciprocalGridStep N) δ (θ l)) (hχone i x hx))).symm.trans heq.symm
  · intro δ hδ hδh j x hx houtside
    have hxG : x ∈ G := hx.resolve_right (fun hi => let ⟨i, hi⟩ := mem_iUnion.mp hi; houtside i hi)
    have hrc := (hr j x hxG).contDiffAt (hG.mem_nhds hxG)
    exact hrc.add (hχ.contDiffAt.mul
      (((contDiff_shiftedStaircase (reciprocalGridStep_pos N) hδ hδh (θ (ι j))).contDiffAt.comp x hrc).sub hrc))
  · intro δ i j x hx
    rw [cutoffStaircase_of_one (hχone i x hx)]
    exact congrArg (shiftedStaircase (reciprocalGridStep N) δ (θ (ι j))) (hreal i j hx).symm
  · intro δ j x
    have hP (t : ℝ) : shiftedStaircase (reciprocalGridStep N) δ (θ (ι j)) (t + 1) =
        shiftedStaircase (reciprocalGridStep N) δ (θ (ι j)) t + 1 := by
      simpa only [reciprocalGridStep, Nat.cast_succ] using
        shiftedStaircase_add_one (Nat.succ_pos N) δ (θ (ι j)) t
    exact (circleCutoff_eq_lift (f (ι j)) χ hP (hrproj j x)).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ActualMixedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem transfer_actual_mixed_cutoff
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
    {J : Type*} [Fintype J] (ι : J → Fin n) (hι : Injective ι)
    (r : J → (ℝ × ℝ) → ℝ) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x)
    (hreal : ∀ i j, EqOn (u i (ι j)) (r j) (O i))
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
      (∀ i : Fin n, ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in (Q \ E) ∩ M i, fieldEnergy (circleGradient (F i)) g z) <
          (∫ z in (G \ E) ∩ M i, fieldEnergy (circleGradient (f i))
            (fun z => sphericalMetricFactor z • 1) z) + ε) ∧
      ∃ W : J → (ℝ × ℝ) → ℝ,
        IsFilledCoordinateFamily D (G ∪ ⋃ i, D i)
          (fun j => cutoffStaircase (r j) χ (shiftedStaircase (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) k) (θ (ι j)))) W ∧
        (∀ j x, (W j x : UnitAddCircle) = F (ι j) x) ∧
        (∀ᶠ x in 𝓝ˢ K, ∀ j, W j x = r j x) := by
  have hfill := eventually_fill_actual_mixed_cutoff D hD hdisj hfrontc hfrontconn
    hG M f hf χ hχ O hO hDO hχone u hu hproj N active θ havoid ι hι r hr hrproj hreal
  have hretain (δ : ℝ) : ∀ᶠ x in 𝓝ˢ K, ∀ i, circleCutoffFamily f χ N δ θ i x = f i x := by
    filter_upwards [hχzero] with x hx i
    exact circleCutoff_eq_of_zero (f i) χ (shiftedStaircase (reciprocalGridStep N) δ (θ i)) hx
  have hcost : ∃ᶠ k in atTop, (∫ z in G \ K, 2 * maskedCircleWedges M
      (circleCutoffFamily f χ N (staircaseWidth (reciprocalGridStep N) k) θ) z) < ε := by
    apply hgood.mono
    intro k hk
    rw [integral_const_mul]
    linarith
  obtain ⟨k, F, R, g, hlate, hF, hcore, hR, hg, hPD, hmetric, hfar, hsum, hlocal,
      W, hW, hWproj⟩ := exists_masked_circle_transfer_with_data D hD
    (hG.union (isOpen_iUnion hD)) hQ hG.measurableSet hK hKc
    (fun z hz => hcover hz.1) hKG hcover hKD M hM hboundary
    (fun δ => circleCutoffFamily f χ N δ θ) f hf2 hretain (reciprocalGridStep_pos N)
    (fun δ F => ∃ W : J → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily D (G ∪ ⋃ i, D i)
        (fun j => cutoffStaircase (r j) χ
          (shiftedStaircase (reciprocalGridStep N) δ (θ (ι j)))) W ∧
      ∀ j x, (W j x : UnitAddCircle) = F (ι j) x)
    hfill (fun k => (hvi k).const_mul 2) hcost k₀
  refine ⟨k, F, R, g, hlate, hF, hcore, hR, hg, hPD, hmetric, hfar, hsum,
    hlocal, W, hW, hWproj, ?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  apply eventually_all.mpr
  intro j
  filter_upwards [hW.eventuallyEq_outside hD (hKD x hx) j,
    hχzero.filter_mono (nhds_le_nhdsSet hx)] with y hy hyχ
  exact hy.trans (cutoffStaircase_of_zero hyχ)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FiniteMixedModel ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem finite_metric_model_with_mixed_fillings
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K Ω : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (hQΩ : realChartDomain (completedRegion T) ⊆ Ω)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {J : Type*} {n : ℕ} {D : J → Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsMaskedFilledCircleFamily D Ω M v F)
    {R : Type*} (W : R → (ℝ × ℝ) → ℝ)
    (hW : ∀ j, ContDiffOn ℝ ∞ (W j) Ω) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧ IsPrincipalNormalized f ∧
      (∀ l, IsOpen (sphereRealMap f '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        SmoothCircleOn (F l ∘ sphereRealMap fi)
          (sphereRealMap f '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        (∀ x ∈ realChartDomain (openCompletedRegion T) ∩ interior (M l),
          ((F l ∘ sphereRealMap fi) ∘ sphereRealMap f) =ᶠ[𝓝 x] F l)) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s →
        s ⊆ realChartDomain (openCompletedRegion T) ∩ interior (M l) →
        (∫ y in sphereRealMap f '' s,
          fieldEnergy (circleGradient (F l ∘ sphereRealMap fi)) (fun _ => 1) y) =
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) ∧
      (∀ j, ContDiffOn ℝ ∞ (W j ∘ sphereRealMap fi) (realChartDomain V) ∧
        ∀ x ∈ realChartDomain (openCompletedRegion T),
          ((W j ∘ sphereRealMap fi) ∘ sphereRealMap f) =ᶠ[𝓝 x] W j) ∧
      (∀ j (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ realChartDomain (openCompletedRegion T) →
        (∫ y in sphereRealMap f '' s, gradientEnergy (W j ∘ sphereRealMap fi) (fun _ => 1) y) =
          ∫ x in s, gradientEnergy (W j) g x) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) := by
  obtain ⟨V, f, fi, hV, heq, hconf, hmetric, hnorm⟩ :=
    principal_finite_metric_circle_model hcompact hfinite T hdisj hKQ g hg hPD hfar hcore
  have hinf := hKQ (infty_mem_sphericalCore K)
  have hO : IsOpen (realChartDomain (openCompletedRegion T)) :=
    isOpen_realChartDomain (isOpen_openCompletedRegion T)
  have hFO (l : Fin n) : SmoothCircleOn (F l)
      (realChartDomain (openCompletedRegion T) ∩ interior (M l)) := by
    intro x hx
    exact hF.1 l x ⟨hQΩ (openCompletedRegion_subset_completedRegion T hx.1), hx.2⟩
  have hWO (j : R) : ContDiffOn ℝ ∞ (W j) (realChartDomain (openCompletedRegion T)) :=
    (hW j).mono (fun _ hx => hQΩ (openCompletedRegion_subset_completedRegion T hx))
  have himage : sphereRealMap f '' realChartDomain (openCompletedRegion T) =
      realChartDomain V := (heq.real_bijOn hinf hnorm.1).image_eq
  refine ⟨V, f, fi, hV, heq, hconf, hnorm, ?_, ?_, ?_, ?_, hmetric⟩
  · intro l
    exact transported_circle_coordinate heq hV.1 hinf hnorm.1
      (hO.inter isOpen_interior) inter_subset_left (F l) (hFO l)
  · intro l s hs hsO
    exact integral_transported_circle_coordinate heq hV.1 hinf hnorm.1
      (hO.inter isOpen_interior) inter_subset_left (F l) (hFO l) hs hsO
      hmetric (fun x _ => hPD x)
  · intro j
    obtain ⟨_, hsmooth, hpull⟩ := transported_real_coordinate heq hV.1 hinf hnorm.1
      hO (Subset.refl _) (W j) (hWO j)
    exact ⟨himage ▸ hsmooth, hpull⟩
  · intro j s hs hsO
    exact integral_transported_real_coordinate heq hV.1 hinf hnorm.1 hO (Subset.refl _)
      (W j) (hWO j) hs hsO hmetric (fun x _ => hPD x)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PrincipalMixedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_actual_mixed_transfer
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
    {A : Type*} [Fintype A] (ι : A → Fin n) (hι : Injective ι)
    (r : A → (ℝ × ℝ) → ℝ) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x)
    (hreal : ∀ i j, EqOn (u i (ι j)) (r j) (O i))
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
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) ∧
      ∃ W : A → (ℝ × ℝ) → ℝ,
        IsFilledCoordinateFamily D (G ∪ ⋃ i, D i)
          (fun j => cutoffStaircase (r j) χ (shiftedStaircase (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) k) (θ (ι j)))) W ∧
        (∀ j x, (W j x : UnitAddCircle) = F (ι j) x) ∧
        (∀ᶠ x in 𝓝ˢ K, ∀ j, W j x = r j x) ∧
        (∀ j, ContDiffOn ℝ ∞ (W j ∘ sphereRealMap φi) (realChartDomain V) ∧
          ∀ x ∈ realChartDomain (openCompletedRegion T),
            ((W j ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] W j) ∧
        (∀ j (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ realChartDomain (openCompletedRegion T) →
          (∫ y in sphereRealMap φ '' s, gradientEnergy (W j ∘ sphereRealMap φi) (fun _ => 1) y) =
            ∫ x in s, gradientEnergy (W j) g x) ∧
        (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g φ p) := by
  obtain ⟨k, F, R, g, hlate, hfill, hretain, hR, hg, hPD, hcore, hfar, htail, hlocal, W, hW, hWproj, hWretain⟩ :=
    transfer_actual_mixed_cutoff D hD hdisj hfrontc hfrontconn hG
      (isClosed_real_completedRegion T) hK hKc hKG hcover hKD M hM hboundary f hf hf2
      χ hχ hχzero O hO hDO hχone u hu hproj N active θ havoid ι hι r hr hrproj hreal hvi hgood k₀
  obtain ⟨V, φ, φi, hV, heq, hconf, hnorm, hcoordinates, henergy, hWcoords, hWenergy, hmetric⟩ :=
    finite_metric_model_with_mixed_fillings hcompact hfinite T hTdisj hKQ hcover
      g hg hPD ⟨R, hR, hfar⟩ hcore hfill W hW.1
  exact ⟨k, F, R, g, V, φ, φi, hlate, hfill, hretain, hR, hg, hPD, hcore, hfar,
    htail, hlocal, hV, heq, hconf, hnorm, hcoordinates, henergy,
    W, hW, hWproj, hWretain, hWcoords, hWenergy, hmetric⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PrincipalAbsentMixedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_absent_mixed_transfer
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
    {A : Type*} [Fintype A] (ι : A → Fin n) (hι : Injective ι)
    (r : A → (ℝ × ℝ) → ℝ) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hRM : ∀ j, M (ι j) = univ)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x)
    (hreal : ∀ i j, EqOn (u i (ι j)) (r j) (O i))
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
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) ∧
      ∃ W : A → (ℝ × ℝ) → ℝ,
        IsFilledCoordinateFamily D (G ∪ ⋃ i, D i)
          (fun j => cutoffStaircase (r j) χ (shiftedStaircase (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) k) (θ (ι j)))) W ∧
        (∀ j x, (W j x : UnitAddCircle) = F (ι j) x) ∧
        (∀ᶠ x in 𝓝ˢ K, ∀ j, W j x = r j x) ∧
        (∀ j, ContDiffOn ℝ ∞ (W j ∘ sphereRealMap φi) (realChartDomain V) ∧
          ∀ x ∈ realChartDomain (openCompletedRegion T),
            ((W j ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] W j) ∧
        (∀ j (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ realChartDomain (openCompletedRegion T) →
          (∫ y in sphereRealMap φ '' s, gradientEnergy (W j ∘ sphereRealMap φi) (fun _ => 1) y) =
            ∫ x in s, gradientEnergy (W j) g x) ∧
        (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g φ p) := by
  classical
  have hBd : Pairwise (Disjoint on fun i => frontier (D i)) :=
    fun i j hij => (hdisj hij).mono frontier_subset_closure frontier_subset_closure
  obtain ⟨V, W, v, hV, hW, hv, hvproj, hvavoid, hvreal⟩ := exists_mask_branch_collars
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
  have hpres (i : I) (j : A) : present i (ι j) := by
    by_contra hp
    obtain ⟨x, hx⟩ := (hfrontconn i).nonempty
    exact Set.disjoint_left.mp (habsent i (ι j) hp) (hDO i hx) (by rw [hRM]; trivial)
  have hrproj₀ (j : A) (x : ℝ × ℝ) : (r j x : UnitAddCircle) = f₀ (ι j) x := by
    exact (hrproj j x).trans ((heqM (ι j)).self_of_nhdsSet (by rw [hRM]; trivial)).symm
  obtain ⟨k, F, R, g, V₀, φ, φi, hlate, hfill, hretain, hR, hg, hPD, hcore, hfar,
      htail, hlocal, hV₀, heq, hconf, hnorm, hcoordinates, henergy,
      Wreal, hWreal, hWproj, hWretain, hWcoords, hWenergy, hmetric⟩ :=
    principal_actual_mixed_transfer hcompact hfinite T hTdisj D hD hdisj hfrontc hfrontconn
      hG hK hKc hKG hKQ hcover hKD M hM hboundary f₀
      (fun l => exteriorMaskReplacement_smooth (hW l).1 (hW l).2.1 _ _ (hf l))
      (fun l => exteriorMaskReplacement_memLp (hW l).1 (hW l).2.1
        hG.measurableSet (hM l).measurableSet _ _ (hf2 l))
      χ hχ hχzero V (fun i => (hV i).1) (fun i => (hV i).2.1)
      (fun i z hz => hχone i z ((hV i).2.2 hz)) v hv hvproj N active θ hvavoid
      ι hι r hr hrproj₀
      (fun i j x hx => (hvreal i (ι j) (hpres i j) hx).trans
        (hreal i j ((hV i).2.2 hx)))
      (fun k => by rw [hcost k]; exact hvi k)
      (hgood.mono fun k hk => by rw [hcost k]; exact hk) k₀
  refine ⟨f₀, heqM, heqK, k, F, R, g, V₀, φ, φi, hlate, hfill, ?_, hR, hg, hPD,
    hcore, hfar, htail, ?_, hV₀, heq, hconf, hnorm, hcoordinates, henergy,
    Wreal, hWreal, hWproj, hWretain, hWcoords, hWenergy, hmetric⟩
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


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PrincipalSubordinateMixedTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_subordinate_mixed_transfer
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
    {A : Type*} [Fintype A] (ι : A → Fin n) (hι : Injective ι)
    (r : A → (ℝ × ℝ) → ℝ) (hr : ∀ j, ContDiffOn ℝ ∞ (r j) G)
    (hRM : ∀ j, M (ι j) = univ)
    (hrproj : ∀ j x, (r j x : UnitAddCircle) = f (ι j) x)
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
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) ∧
      ∃ W : A → (ℝ × ℝ) → ℝ,
        IsFilledCoordinateFamily D (G ∪ ⋃ i, D i)
          (fun j => cutoffStaircase (r j) χ (shiftedStaircase (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) k) (θ (ι j)))) W ∧
        (∀ j x, (W j x : UnitAddCircle) = F (ι j) x) ∧
        (∀ᶠ x in 𝓝ˢ K, ∀ j, W j x = r j x) ∧
        (∀ j, ContDiffOn ℝ ∞ (W j ∘ sphereRealMap φi) (realChartDomain V) ∧
          ∀ x ∈ realChartDomain (openCompletedRegion T),
            ((W j ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] W j) ∧
        (∀ j (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ realChartDomain (openCompletedRegion T) →
          (∫ y in sphereRealMap φ '' s, gradientEnergy (W j ∘ sphereRealMap φi) (fun _ => 1) y) =
            ∫ x in s, gradientEnergy (W j) g x) ∧
        (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g φ p) := by
  classical
  obtain ⟨O, present, u, hO, habsent, hu, hproj', hOM, hreal⟩ :=
    exists_real_preserving_subordinate_branches L G K hG hK M f P v hv hproj
      (fun i => frontier (D i)) Nbh hNbh hBN hbranch χ hBG hBK hBχ ι hι r hr hrproj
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
  exact principal_absent_mixed_transfer hcompact hfinite T hTdisj
    D hD hdisj hfrontc hfrontconn hG hK hKc hKG hKQ hcover hKD
    M hM hboundary f hf hf2 χ hχ hχzero O (fun i => (hO i).1)
    (fun i => (hO i).2.1) (fun i => (hO i).2.2.2.2)
    (fun i => (hO i).2.2.2.1) present habsent u hu hproj' N active θ
    (fun i l hp hl => hactive i l hl hp)
    ι hι r hr hRM hrproj (fun i j x _ => congrFun (hreal i j) x) hvi hgood k₀
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.AssembledMixedModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem exists_assembled_mixed_model
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (G : Set Sphere) (hG : IsOpen G) (hinfty : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) {S : Type*} [Countable S]
    (R : Fin n → Set (Sphere × UnitAddCircle)) (hR : ∀ l, IsClosed (R l))
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (a b : Fin n → S → ℝ) (Flag : Set S) (hFlag : Flag.Finite)
    (hwidth : ∀ l s, 0 ≤ b l s - a l s)
    (hwidth2 : ∀ l, Summable (fun s => (b l s - a l s) ^ 2))
    (hband : ∀ l s, {t : UnitAddCircle | (σ s, t) ∈ R l} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Icc (a l s) (b l s))
    (L : Fin n → Type*) (Mask : Fin n → Set Sphere) (hMask : ∀ l, IsClosed (Mask l))
    (hboundary : ∀ l, frontier (Mask l) ⊆ (π '' Gᶜ)ᶜ)
    (singular : Fin n → S) (hflag : ∀ l, singular l ∈ Flag)
    (P : ∀ l, L l → Set Sphere) (hP : ∀ l i, IsOpen (P l i))
    (hcover : ∀ l, Mask l \ {σ (singular l)} ⊆ ⋃ i, P l i)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (realChartDomain G ∩ interior (physicalMask π (Mask l))))
    (hmf : ∀ l, Measurable (f l)) (hdf : ∀ l, Measurable (circleGradient (f l)))
    (hf2 : ∀ l, MemLp (circleGradient (f l)) 2
      ((volume.restrict (realChartDomain G)).restrict (physicalMask π (Mask l))))
    (vp : ∀ l, L l → (ℝ × ℝ) → ℝ)
    (hvp : ∀ l i, ContDiffOn ℝ ∞ (vp l i)
      (realChartDomain G ∩ realChartDomain (π ⁻¹' P l i)))
    (hproj : ∀ l i x, x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' P l i) →
      (vp l i x : UnitAddCircle) = f l x)
    (hgraph : ∀ l x, x ∈ realChartDomain G ∩ interior (physicalMask π (Mask l)) →
      (π (Complex.equivRealProdCLM.symm x : Sphere), f l x) ∈ R l)
    {J : Type*} [Fintype J] (ι : J → Fin n) (hι : Injective ι)
    (real : J → (ℝ × ℝ) → ℝ)
    (hreal : ∀ j, ContDiffOn ℝ ∞ (real j) (realChartDomain G))
    (hRealMask : ∀ j, Mask (ι j) = univ)
    (hRealProj : ∀ j x, (real j x : UnitAddCircle) = f (ι j) x)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    (U : S → Set Sphere) (v : S → Fin n → Sphere → ℝ) (B : S → Fin n → ℝ)
    (hbounded : ∀ s l x, x ∈ U s → |v s l x| ≤ B s l)
    (hphysical : ∀ s (z : ℂ), (z : Sphere) ∈ G → π (z : Sphere) ∈ O s → π (z : Sphere) ∈ U s)
    (active : S → Fin n → Prop)
    (hbudget : ∀ s l, active s l →
      limsup (v s l) (𝓝[U s] (σ s)) - liminf (v s l) (𝓝[U s] (σ s)) ≤ b l s - a l s)
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l, {t : UnitAddCircle | (x, t) ∈ R l}.Subsingleton)
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (R j) R labels) = 0)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    ∃ (K : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ),
      let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
      A.Finite ∧ ∃ (D : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => σ s) (fun s => O s))
        (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ)
        (Q : MaskedModelData D.H H (realChartDomain G) K
          (fun l => physicalMask π (Mask l)) f χ N θ ε)
        (_W : ModelRealSubfamily Q ι real),
        k₀ ≤ Q.widthIndex ∧ IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ realChartDomain G ∧
        IsCompact (closure Kᶜ) ∧ sphericalCore K ⊆ openCompletedRegion D.H ∧
        (∀ l, frontier (physicalMask π (Mask l)) ⊆ interior K) ∧
        ContDiff ℝ ∞ χ ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧
        (∀ s, Disjoint (closedTerminalCap (D.H s)) (cutoffCore χ)) ∧
        (∀ s j, Disjoint (closure (jordanInterior (D.H s))) (closure (jordanInterior (H j)))) ∧
        reciprocalGridStep N < ρ ∧ reciprocalGridStep N * Real.sqrt (A.ncard : ℝ) < ε / 8 ∧
        ∀ (s : A) l, active s l → ∀ δ η : ℝ,
          ∀ x ∈ frontier (jordanInterior (D.H s)), ∀ y ∈ frontier (jordanInterior (D.H s)),
          |shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (x : Sphere))) -
            shiftedStaircase (reciprocalGridStep N) δ η (v s l (π (y : Sphere)))| ≤
              b l s - a l s + 4 * reciprocalGridStep N := by
  classical
  let q : ℂ → Sphere := fun z => π (z : Sphere)
  let qr : (ℝ × ℝ) → Sphere := q ∘ Complex.equivRealProdCLM.symm
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hqr : Continuous qr := hq.comp Complex.equivRealProdCLM.symm.continuous
  let Mm : Fin n → Set (ℝ × ℝ) := fun l => physicalMask π (Mask l)
  have hMm (l : Fin n) : IsClosed (Mm l) := (hMask l).preimage hqr
  have hMmB (l : Fin n) : frontier (Mm l) ⊆ realChartDomain G := by
    intro x hx
    have hm := hqr.frontier_preimage_subset (Mask l) hx
    have hn := hboundary l hm
    change (Complex.equivRealProdCLM.symm x : Sphere) ∈ G
    by_contra hg
    exact hn ⟨(Complex.equivRealProdCLM.symm x : Sphere), hg, rfl⟩
  obtain ⟨K, χ, N, θ, hK, hK₀K, hKG, hKc, hbd, hχ, hχzero, hχone, hN, hfin, hcard,
      hvi, hgood, D, m, H, γ, hD, hCQ, hosc, hHd, hDH, hHC, hcov, _, _, hcurves⟩ :=
    exists_prepared_mask_atlas_geometry hsard hsch G hG π hπ hclosed hsurj hr hTD
      hinfty hK₀ hK₀G R hR σ hσ hσB a b Flag hFlag hwidth hwidth2 hband
      Mm (fun l => (hMm l).measurableSet) hMmB f hf hmf hdf hf2
      O hO U v B hbounded hphysical active hbudget hfree hcompat L Mask hMask hboundary
      singular hflag P hP hcover (div_pos hε (by norm_num : (0 : ℝ) < 8)) hρ
  let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
  let : Fintype A := hfin.fintype
  have hKQ : sphericalCore K ⊆ openCompletedRegion D.H :=
    (sphericalCore_subset_cutoffCore χ hχzero).trans hCQ
  have hbad : ∀ x ∈ Gᶜ, π x ∈ π '' Gᶜ := fun x hx => mem_image_of_mem π hx
  obtain ⟨Nbh, hNbh, hbranches⟩ := exists_real_cap_mask_neighborhoods H q hq L Mask hMask P hP
    (fun j => (hcurves j).2.2.2.2.2)
  have hbg := real_boundary_in_domain_and_plateau H χ
    (fun j z hz => ((hcurves j).2.2.2.1 z hz).1) hHC
  have hBG (j : Fin m) : frontier (realJordanInterior (H j)) ⊆ realChartDomain G := by
    rw [frontier_realJordanInterior]
    rintro x ⟨z, hz, rfl⟩
    exact (hbg j z hz).1
  have hBχ (j : Fin m) : frontier (realJordanInterior (H j)) ⊆ interior {x | χ x = 1} := by
    rw [frontier_realJordanInterior]
    rintro x ⟨z, hz, rfl⟩
    exact (hbg j z hz).2
  have hBK (j : Fin m) : Disjoint (frontier (realJordanInterior (H j))) K := by
    apply Set.disjoint_left.mpr
    intro x hx hk
    have h1 : χ x = 1 := (show x ∈ {x | χ x = 1} from interior_subset (hBχ j hx))
    have h0 := hχzero.self_of_nhdsSet x hk
    linarith
  have hgrid (j : Fin m) : ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (realJordanInterior (H j)))
        (qr ⁻¹' (⋃ r, reciprocalGraphLevel (R l) (θ l) N r)) := by
    obtain ⟨k, hk⟩ := (hcurves j).2.2.2.2.1
    refine ⟨k, fun l hl => ?_⟩
    apply Set.disjoint_left.mpr
    intro x hx hm
    rw [frontier_realJordanInterior] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact Set.disjoint_left.mp (hk l hl) hz (by
      simpa only [qr, q, Function.comp_apply, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hm)
  have h2 (l : Fin n) : MemLp (circleGradient (f l)) 2 (volume.restrict (realChartDomain G ∩ Mm l)) := by
    have hh := hf2 l
    change MemLp (circleGradient (f l)) 2 ((volume.restrict (realChartDomain G)).restrict (Mm l)) at hh
    simpa only [Measure.restrict_restrict (hMm l).measurableSet, inter_comm] using hh
  obtain ⟨f₀, heqM, heqK, k, F, r, g, V, φ, φi, hk, hF, hretain, hrpos, hg, hPD,
      hcore, hfar, htail, hlocal, hV, heq, hconf, hnorm, htrans, henergy,
      Wreal, hWreal, hWproj, hWretain, hWcoords, hWenergy, hmetric⟩ :=
    principal_subordinate_mixed_transfer (ε := ε) hcompact hfinite D.H D.disjoint_closures hn
      (fun j => realJordanInterior (H j)) (fun j => (realJordanInterior_geometry (H j)).1)
      (pairwise_disjoint_realJordan_closures H hHd)
      (fun j => (realJordanInterior_geometry (H j)).2.1)
      (fun j => (realJordanInterior_geometry (H j)).2.2) (isOpen_realChartDomain hG)
      hK hKc hKG hKQ (real_completedRegion_subset_extension D.H H G (π '' Gᶜ) π hbad hcov)
      (real_core_avoids_filling H (sphericalCore_subset_cutoffCore χ hχzero) hHC)
      Mm hMm hbd f hf h2 χ hχ hχzero L (fun l i => realChartDomain (π ⁻¹' P l i)) vp hvp hproj
      Nbh (fun j => (hNbh j).1) (fun j => (hNbh j).2) hbranches hBG hBK hBχ
      R qr hgraph N θ hgrid ι hι real hreal
      (fun j => by simp only [Mm, physicalMask, hRealMask, preimage_univ, realChartDomain])
      hRealProj hvi (hgood.mono fun k hk => hk.trans (by linarith)) k₀
  let Q : MaskedModelData D.H H (realChartDomain G) K Mm f χ N θ ε := {
    widthIndex := k, base := f₀, base_mask := heqM, base_core := heqK,
    functions := F, filled := hF,
    extension_contains := real_completedRegion_subset_extension D.H H G (π '' Gᶜ) π hbad hcov,
    mask_boundary_core := hbd, retained := hretain, radius := r, radius_pos := hrpos,
    metric := g, metric_smooth := hg, metric_pos := hPD, metric_core := hcore, metric_far := hfar,
    tail := htail, localized := hlocal, domain := V, forward := φ, inverse := φi,
    circle_domain := hV, equivalence := heq, conformal_core := hconf, principal := hnorm,
    transported := htrans, transported_energy := henergy }
  let W : ModelRealSubfamily Q ι real := {
    functions := Wreal, filled := hWreal,
    extension_contains := real_completedRegion_subset_extension D.H H G (π '' Gᶜ) π hbad hcov,
    projection := hWproj, retained := hWretain,
    transported := hWcoords, transported_energy := hWenergy, metric_conformal := hmetric }
  exact ⟨K, χ, N, θ, hfin, D, m, H, Q, W, hk, hK, hK₀K, hKG, hKc, hKQ, hbd,
    hχ, hχzero, hD, hDH, hN, hcard, hosc⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelRealTerminals ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {J I A : Type*} {n N : ℕ} {T : J → ℂ ≃ₜ ℂ} {H : I → ℂ ≃ₜ ℂ}
  {G K : Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
  {f : Fin n → (ℝ × ℝ) → UnitAddCircle} {χ : (ℝ × ℝ) → ℝ}
  {θ : Fin n → ℝ} {ε : ℝ} {Q : MaskedModelData T H G K M f χ N θ ε}
  {ι : A → Fin n} {r : A → (ℝ × ℝ) → ℝ}
theorem ModelRealSubfamily.terminal_value (W : ModelRealSubfamily Q ι r)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    (hTC : ∀ i, Disjoint (closedTerminalCap (T i)) (cutoffCore χ))
    (i : J) (j : A) {z : ℂ} (hz : z ∈ frontier (jordanInterior (T i))) :
    W.functions j (Complex.equivRealProdCLM z) =
      shiftedStaircase (reciprocalGridStep N)
        (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ (ι j))
        (r j (Complex.equivRealProdCLM z)) := by
  have hnot (k : I) : Complex.equivRealProdCLM z ∉ realJordanInterior (H k) := by
    rintro ⟨w, hw, heq⟩
    have hwz : w = z := Complex.equivRealProdCLM.injective heq
    exact Set.disjoint_left.mp (hTH i k) (frontier_subset_closure hz) (hwz ▸ subset_closure hw)
  have hχ : χ (Complex.equivRealProdCLM z) = 1 :=
    (interior_subset : interior {x | χ x = 1} ⊆ {x | χ x = 1})
      (boundary_in_one_plateau_of_disjoint_cutoffCore (T i) χ (hTC i) z hz)
  exact (W.filled.2.1 j _ hnot).trans (cutoffStaircase_of_one hχ)
theorem ModelRealSubfamily.terminal_oscillation (W : ModelRealSubfamily Q ι r)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    (hTC : ∀ i, Disjoint (closedTerminalCap (T i)) (cutoffCore χ))
    (a : J → A → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (hbound : ∀ i j x, x ∈ frontier (jordanInterior (T i)) →
      ∀ y ∈ frontier (jordanInterior (T i)),
        |shiftedStaircase (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ (ι j))
            (r j (Complex.equivRealProdCLM x)) -
          shiftedStaircase (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ (ι j))
            (r j (Complex.equivRealProdCLM y))| ≤ a i j + 4 * reciprocalGridStep N) :
    ∀ i j, terminalOscillation (T i) (W.functions j) ≤ a i j + 4 * reciprocalGridStep N := by
  intro i j
  apply Metric.diam_le_of_forall_dist_le (by linarith [ha i j, reciprocalGridStep_pos N])
  rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
  rw [frontier_realJordanInterior] at hp hq
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  rw [W.terminal_value hTH hTC i j hz, W.terminal_value hTH hTC i j hw]
  simpa only [Real.dist_eq] using hbound i j z hz w hw
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.MixedCoordinateModel ===
section
open Set Function Filter MeasureTheory Classical
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem nonempty_mixed_coordinate_stage
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    {G U : Set Sphere} (hG : IsOpen G) (hinfty : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) (hUB : U ⊆ (π '' Gᶜ)ᶜ)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) {S : Type*} [Countable S]
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (hσU : ∀ s, σ s ∉ U) (C : Fin n → MaskedCoordinateData G U π σ)
    {m : ℕ} (ι : Fin m → Fin n) (hι : Injective ι) (R : RealCoordinateSubfamily C ι)
    (Flag : Set S) (hFlag : Flag.Finite) (hflag : ∀ l, (C l).singular ∈ Flag)
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (C j).graph (fun l => (C l).graph) labels) = 0)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    Nonempty (MixedCoordinateStage C ι R.physical Flag O K₀ ε ρ k₀) := by
  classical
  obtain ⟨V, u, B, hV, hVM, _, hub, hwidth, hus, hup⟩ :=
    exists_marked_physical_branches (fun l => (C l).Index) U G π
      (fun l => (C l).mask) (fun l => (C l).mask_closed) (fun l => (C l).mask_frontier)
      σ hσU (fun l => σ (C l).singular) (fun l => (C l).patch) (fun l => (C l).patch_open)
      (fun l => (C l).branch) (fun l => (C l).bound) (fun l => (C l).branch_bounded)
      (fun l => (C l).lower) (fun l => (C l).upper) (fun s l => (C l).marked_branch s)
      (fun l => (C l).physical) (fun l => (C l).branch_smooth) (fun l => (C l).branch_projection)
  let v (s : S) := subfamilyOverride ι R.quotient (u s)
  let B' (s : S) := subfamilyOverride ι R.bound (B s)
  have hvreal (s : S) (j : Fin m) : v s (ι j) = R.quotient j :=
    subfamilyOverride_at ι hι R.quotient (u s) j
  have hvother (s : S) {l : Fin n} (hl : l ∉ range ι) : v s l = u s l :=
    subfamilyOverride_of_notMem ι R.quotient (u s) hl
  have hvbound (s : S) (l : Fin n) (x : Sphere) (hx : x ∈ U ∩ V s) :
      |v s l x| ≤ B' s l := by
    by_cases hl : l ∈ range ι
    · obtain ⟨j, rfl⟩ := hl
      rw [hvreal, show B' s (ι j) = R.bound j from subfamilyOverride_at ι hι _ _ j]
      exact R.bounded j x hx.1
    · rw [hvother s hl, show B' s l = B s l from subfamilyOverride_of_notMem ι _ _ hl]
      exact hub s l x
  let O' (s : S) := O s ∩ V s
  have hO' (s : S) : O' s ∈ 𝓝 (σ s) := inter_mem (hO s) ((hV s).1.mem_nhds (hV s).2)
  let active (s : S) (l : Fin n) := l ∈ range ι ∨
    (σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular)
  have hvwidth (s : S) (l : Fin n) (hl : active s l) :
      limsup (v s l) (𝓝[U ∩ V s] (σ s)) -
        liminf (v s l) (𝓝[U ∩ V s] (σ s)) ≤ (C l).upper s - (C l).lower s := by
    by_cases hi : l ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [hvreal, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds ((hV s).1.mem_nhds (hV s).2))]
      exact R.width j s
    · rw [hvother s hi]
      exact (hwidth s l (hl.resolve_left hi).1 (hl.resolve_left hi).2).le
  have hvsmooth (s : S) (l : Fin n) (hs : σ s ∈ (C l).mask)
      (hne : σ s ≠ σ (C l).singular) : ContDiffOn ℝ ∞
      (fun x : ℝ × ℝ => v s l (π (Complex.equivRealProdCLM.symm x : Sphere)))
      (realChartDomain G ∩ realChartDomain (π ⁻¹' V s)) := by
    by_cases hi : l ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [hvreal]
      exact ((R.smooth j).mono inter_subset_left).congr
        (fun x hx => R.pullback j x hx.1)
    · rw [hvother s hi]
      exact hus s l hs hne
  have hvproj (s : S) (l : Fin n) (hs : σ s ∈ (C l).mask)
      (hne : σ s ≠ σ (C l).singular) (x : ℝ × ℝ)
      (hx : x ∈ realChartDomain G ∩ realChartDomain (π ⁻¹' V s)) :
      (v s l (π (Complex.equivRealProdCLM.symm x : Sphere)) : UnitAddCircle) = (C l).physical x := by
    by_cases hi : l ∈ range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [hvreal, R.pullback j x hx.1]
      exact R.projection j x
    · rw [hvother s hi]
      exact hup s l hs hne x hx
  obtain ⟨K, χ, N, θ, hA, D, k, H, Q, W, hk, hK, hK₀K, hKG, hKc, hKQ,
      _, _, _, hTC, hTH, hN, hcard, hosc⟩ :=
    exists_assembled_mixed_model hsard hsch hcompact hfinite G hG hinfty
      π hπ hclosed hsurj hr hTD hK₀ hK₀G hn (fun l => (C l).graph)
      (fun l => (C l).graph_closed) σ hσ hσB (fun l => (C l).lower)
      (fun l => (C l).upper) Flag hFlag (fun l => (C l).width_nonneg)
      (fun l => (C l).width_summable) (fun l => (C l).marked_fiber)
      (fun l => (C l).Index) (fun l => (C l).mask) (fun l => (C l).mask_closed)
      (fun l => ((C l).mask_frontier).trans hUB) (fun l => (C l).singular) hflag
      (fun l => (C l).patch) (fun l => (C l).patch_open) (fun l => (C l).cover)
      (fun l => (C l).physical) (fun l => (C l).smooth) (fun l => (C l).measurable)
      (fun l => (C l).gradient_measurable) (fun l => (C l).energy)
      (fun l i x => (C l).branch i (π (Complex.equivRealProdCLM.symm x : Sphere)))
      (fun l => (C l).branch_smooth) (fun l => (C l).branch_projection)
      (fun l => (C l).physical_graph) ι hι R.physical R.smooth R.full_mask R.projection
      O' hO' (fun s => U ∩ V s) v B' hvbound
      (fun s z hzG hz => ⟨hPU z hzG, hz.2⟩) active hvwidth
      (fun x hx hfree l => (C l).free_fiber x hx hfree) hcompat hε hρ k₀
  let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair
    (fun l => (C l).lower) (fun l => (C l).upper) θ
  let : Fintype A := hA.fintype
  let selected (l : Fin n) : Finset A := Finset.univ.filter
    (fun s => σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular)
  obtain ⟨E, w, hE, hw, hexcess⟩ := marked_model_terminal_control hG hπ D H hTH
    (fun l => (C l).mask) Q hTC (fun s => V s) (fun s => (hV s).1)
    (fun s => inter_subset_right) (fun s => v s) selected
    (fun s l => (C l).upper s - (C l).lower s)
    (fun l s hs => (hVM s l (Finset.mem_filter.mp hs).2.1).trans interior_subset)
    (fun l s hs => hvsmooth s l (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2)
    (fun l s hs => hvproj s l (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2)
    (fun l s _ => (C l).width_nonneg s)
    (fun l s hs => hosc s l (Or.inr (Finset.mem_filter.mp hs).2) _ _)
    (by simpa only [A, Set.fintypeCard_eq_ncard] using hcard)
  have hrealosc := W.terminal_oscillation hTH hTC
    (fun (s : A) j => (C (ι j)).upper s - (C (ι j)).lower s)
    (fun s j => (C (ι j)).width_nonneg s) (fun s j x hx y hy => by
      have h := hosc s (ι j) (Or.inl (mem_range_self j))
        (staircaseWidth (reciprocalGridStep N) Q.widthIndex) (θ (ι j)) x hx y hy
      rw [hvreal] at h
      have hp (z : ℂ) (hz : z ∈ frontier (jordanInterior (D.H s))) :
          R.quotient j (π (z : Sphere)) = R.physical j (Complex.equivRealProdCLM z) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          R.pullback j (Complex.equivRealProdCLM z) (by
            simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using
              (D.frontier_good s z hz).1)
      simpa only [hp x hx, hp y hy] using h)
  let D' : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => σ s) (fun s => O s) :=
    { D with closure_subset := fun s z hz => (D.closure_subset s hz).1 }
  refine ⟨{
    indices := A
    indices_finite := hA
    flags := fun _ hs => Or.inl hs
    terminals := D'
    fillCount := k
    filling := H
    core := K
    core_closed := hK
    core_contains := hK₀K
    core_source := hKG
    core_cocompact := hKc
    core_model := hKQ
    cutoff := χ
    grid := N
    offset := θ
    small_grid := hN
    model := Q
    late_width := hk
    terminal_domain := E
    terminal_branch := w
    terminal_open := fun s => (hE s).1
    terminal_frontier := fun s => (hE s).2
    terminal_lift := ?_
    terminal_excess := ?_
    real := W
    real_excess := ?_ }⟩
  · intro l s hs hn
    exact hw l s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hn⟩)
  · intro l
    have he : (∑' s : {s : A // σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular},
        max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
          ((C l).upper s - (C l).lower s)) 0 ^ 2) =
        ∑ s ∈ selected l, max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
          ((C l).upper s - (C l).lower s)) 0 ^ 2 := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype
        (p := fun s : A => σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular) (selected l)
        (by intro s; simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and])
        (fun s => max (Metric.diam (w s l '' frontier (realJordanInterior (D.H s))) -
          ((C l).upper s - (C l).lower s)) 0 ^ 2)).symm
    rw [he]
    exact (hexcess l).trans (by linarith)
  · intro j
    rw [tsum_fintype]
    have h := sqrt_sum_terminal_excess_sq_lt Finset.univ Finset.univ (Subset.refl _)
      (fun s : A => terminalOscillation (D.H s) (W.functions j))
      (fun s : A => (C (ι j)).upper s - (C (ι j)).lower s) (reciprocalGridStep_pos N).le
      (fun s _ => hrealosc s j)
      (by simpa only [Finset.card_univ, A, Set.fintypeCard_eq_ncard] using hcard)
    exact h.trans (by linarith)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableMixedStages ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_countable_mixed_stages
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    {G U : Set Sphere} (hG : IsOpen G) (hinfty : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) (hUB : U ⊆ (π '' Gᶜ)ᶜ)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    {S : Type*} [Countable S] (σ : S → Sphere) (hσ : Injective σ)
    (hσB : ∀ s, σ s ∈ π '' Gᶜ) (hσU : ∀ s, σ s ∉ U)
    {C : Type*} [LinearOrder C] [Countable C]
    (data : C → MaskedCoordinateData G U π σ)
    (retained : ℕ → C) (hinj : Injective retained)
    (R : RealCoordinateSubfamily data retained)
    (hcompat : ∀ (c : C) (d : ℕ) (labels : Fin d → C), (∀ i, labels i < c) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (data c).graph
          (fun c => (data c).graph) labels) = 0)
    (K₀ : ℕ → Set (ℝ × ℝ)) (hK₀ : ∀ n, IsClosed (K₀ n))
    (hK₀G : ∀ n, K₀ n ⊆ realChartDomain G)
    (O : ℕ → S → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (σ s))
    (ε ρ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) :
    ∃ (size : ℕ → ℕ) (label : ∀ n, Fin (size n) ↪o C)
      (slot : ∀ n, Fin (n + 1) → Fin (size n)) (Flag : ℕ → Set S),
      (∀ n, Injective (slot n)) ∧
      (∀ n j, label n (slot n j) = retained j) ∧
      (∀ c, ∀ᶠ n in atTop, c ∈ range (label n)) ∧
      (∀ n, (Flag n).Finite) ∧ Monotone Flag ∧ (∀ n, (Flag n).Nonempty) ∧
      ∃ Q : ∀ n, MixedCoordinateStage (fun j => data (label n j)) (slot n)
        (fun j => R.physical j)
        (Flag n) (O n) (K₀ n) (ε n) (ρ n) n,
        ∀ s, ∀ᶠ n in atTop, s ∈ (Q n).indices := by
  classical
  obtain ⟨size, label, slot, hsize, hslot, hretained, hmono, hcover⟩ :=
    exists_ordered_coordinate_exhaustion retained hinj
  obtain ⟨F, hF, hFm, hFc⟩ := exists_increasing_finite_marks S
  let Flag (n : ℕ) : Set S := F n ∪ (fun c => (data c).singular) '' range (label n)
  have hFlag (n : ℕ) : (Flag n).Finite :=
    (hF n).union ((Set.finite_range (label n)).image (fun c => (data c).singular))
  have hflag (n : ℕ) (j : Fin (size n)) : (data (label n j)).singular ∈ Flag n :=
    Or.inr ⟨label n j, mem_range_self j, rfl⟩
  have hFlagm : Monotone Flag := fun n m hnm =>
    union_subset_union (hFm hnm) (image_mono (hmono hnm))
  have hnonempty (n : ℕ) : Nonempty (MixedCoordinateStage (fun j => data (label n j)) (slot n)
      (fun j => R.physical j)
      (Flag n) (O n) (K₀ n) (ε n) (ρ n) n) := by
    apply nonempty_mixed_coordinate_stage hsard hsch hcompact hfinite hG hinfty
      π hπ hclosed hsurj hr hTD hUB hPU (hK₀ n) (hK₀G n) (hsize n)
      σ hσ hσB hσU (fun j => data (label n j)) (slot n) (hslot n)
      (R.reindex (label n) (fun j : Fin (n + 1) => (j : ℕ)) (slot n) (hretained n))
      (Flag n) (hFlag n) (hflag n)
      ?_ (O n) (hO n) (hε n) (hρ n) n
    intro j d labels hlabels
    exact hcompat (label n j) d (fun i => label n (labels i))
      (fun i => (label n).strictMono (hlabels i))
  let Q (n : ℕ) := Classical.choice (hnonempty n)
  refine ⟨size, label, slot, Flag, hslot, hretained, hcover, hFlag, hFlagm,
    (fun n => ⟨(data (label n ⟨0, hsize n⟩)).singular, hflag n _⟩), Q, ?_⟩
  intro s
  exact (hFc s).mono (fun n hn => (Q n).flags (Or.inl hn))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealCoordinateData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
theorem CountableRealCoordinates.boundary_limits
    (d : CountableRealCoordinates G π σ) (l : ℕ) (s : S) :
    d.lower l s = liminf (d.coordinate l) (𝓝[d.source] (σ s)) ∧
      d.upper l s = limsup (d.coordinate l) (𝓝[d.source] (σ s)) := by
  have he := (d.band l s).symm.trans
    (intervalFiberHull_clusterGraph_eq_boundary_band (d.coordinate_bounded l) (d.labels_closure s))
  exact (Icc_eq_Icc_iff (sub_nonneg.mp (d.width_nonneg l s))).mp he
public def CountableRealCoordinates.maskedCoordinate
    (d : CountableRealCoordinates G π σ) (hG : IsOpen G) (s₀ : S) (l : ℕ) :
    MaskedCoordinateData G d.source π σ := by
  classical
  let q : Sphere → ℝ := d.source.indicator (d.coordinate l)
  have hq (x : Sphere) (hx : x ∈ d.source) : q x = d.coordinate l x := indicator_of_mem hx _
  have hbound (x : Sphere) : |q x| ≤ |d.bound l| := by
    by_cases hx : x ∈ d.source
    · rw [hq x hx]
      exact (d.coordinate_bounded l x hx).trans (le_abs_self _)
    · simpa only [q, indicator_of_notMem hx, abs_zero] using abs_nonneg (d.bound l)
  have hpull (x : ℝ × ℝ) (hx : x ∈ realChartDomain G) :
      q (π (Complex.equivRealProdCLM.symm x : Sphere)) = d.physical l x := by
    rw [hq _ (d.source_map _ hx)]
    exact (d.pullback l _ hx).symm.trans
      (congrArg (d.physical l) (Complex.equivRealProdCLM.apply_symm_apply x))
  refine {
    graph := circleBandGraph d.source (d.coordinate l)
    graph_closed := (isCompact_circleBandGraph (d.coordinate_bounded l)).isClosed
    mask := univ
    mask_closed := isClosed_univ
    mask_frontier := by simp
    singular := s₀
    Index := Unit
    patch := fun _ => univ
    patch_open := fun _ => isOpen_univ
    cover := by
      intro x _
      exact mem_iUnion.mpr ⟨(), mem_univ _⟩
    branch := fun _ => q
    bound := fun _ => |d.bound l|
    branch_bounded := fun _ => hbound
    physical := fun x => (d.physical l x : UnitAddCircle)
    measurable := (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp (d.physical_measurable l)
    gradient_measurable := measurable_circleGradient
      ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp (d.physical_measurable l))
    smooth := ?_
    energy := ?_
    physical_graph := ?_
    branch_smooth := ?_
    branch_projection := ?_
    lower := d.lower l
    upper := d.upper l
    width_nonneg := d.width_nonneg l
    width_summable := d.width_summable l
    marked_fiber := ?_
    marked_branch := ?_
    free_fiber := ?_ }
  · simpa only [physicalMask, preimage_univ, realChartDomain, interior_univ, inter_univ] using
      smoothCircleOn_coe (isOpen_realChartDomain hG) (d.physical_smooth l)
  · simp only [physicalMask, preimage_univ, realChartDomain, Measure.restrict_univ]
    apply (d.physical_energy l).ae_eq
    filter_upwards [ae_restrict_mem (isOpen_realChartDomain hG).measurableSet] with x hx
    exact (circleGradient_coe_eq_planarGradient (isOpen_realChartDomain hG)
      (d.physical_smooth l) hx).symm
  · intro x hx
    apply (circleBandGraph_on_open d.source_open (d.coordinate_continuous l)
      (d.source_map _ hx.1)).mpr
    congr 1
    exact (d.pullback l _ hx.1).symm.trans
      (congrArg (d.physical l) (Complex.equivRealProdCLM.apply_symm_apply x))
  · intro i
    apply ((d.physical_smooth l).mono inter_subset_left).congr
    intro x hx
    exact hpull x hx.1
  · intro i x hx
    exact congrArg (fun r : ℝ => (r : UnitAddCircle)) (hpull x hx.1)
  · intro s t ht
    obtain ⟨⟨x, a⟩, ha, he⟩ := ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨a, (d.band l s ▸ ha), rfl⟩
  · intro s _ _
    have heq : q =ᶠ[𝓝[d.source] (σ s)] d.coordinate l := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hq x hx
    refine ⟨(), mem_univ _, ?_, ?_⟩
    · exact (d.boundary_limits l s).1.trans (liminf_congr heq).symm
    · exact (d.boundary_limits l s).2.trans (limsup_congr heq).symm
  · intro x hx hfree t ht u hu
    obtain ⟨a, ha⟩ := d.free_trace x hx hfree l
    obtain ⟨⟨y, b⟩, hb, he⟩ := ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨⟨y, c⟩, hc, he⟩ := hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hb' : b = a := mem_singleton_iff.mp (ha ▸ hb)
    have hc' : c = a := mem_singleton_iff.mp (ha ▸ hc)
    exact congrArg (fun r : ℝ => (r : UnitAddCircle)) (hb'.trans hc'.symm)
public def CountableRealCoordinates.realSubfamily
    (d : CountableRealCoordinates G π σ) (hG : IsOpen G) (s₀ : S) :
    RealCoordinateSubfamily (d.maskedCoordinate hG s₀) id where
  physical := d.physical
  quotient := d.coordinate
  bound := d.bound
  bounded := d.coordinate_bounded
  full_mask := fun _ => rfl
  smooth := d.physical_smooth
  energy := d.physical_energy
  pullback l x hx := (d.pullback l _ hx).symm.trans
    (congrArg (d.physical l) (Complex.equivRealProdCLM.apply_symm_apply x))
  projection := fun _ _ => rfl
  width l s := by
    change limsup (d.coordinate l) (𝓝[d.source] (σ s)) -
      liminf (d.coordinate l) (𝓝[d.source] (σ s)) ≤ d.upper l s - d.lower l s
    rw [← (d.boundary_limits l s).1, ← (d.boundary_limits l s).2]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealStageBands ===
section
open Set Filter
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def RealTransferStage.withBands
    {S : Type*} {n : ℕ} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {r : Fin n → (ℝ × ℝ) → ℝ} {a b : Fin n → S → ℝ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε : ℝ}
    (T : RealTransferStage G π σ r a b Flag O K₀ ε)
    (a' b' : Fin n → S → ℝ) (heq : ∀ l s, b l s - a l s = b' l s - a' l s) :
    RealTransferStage G π σ r a' b' Flag O K₀ ε :=
  { T with
    excess := fun l => by simpa only [heq] using T.excess l
    oscillation := fun l => by simpa only [heq] using T.oscillation l }
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.EnlargedRealModels ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
public def RealModelExhaustion.withRadius (M : RealModelExhaustion d O ε)
    (R : ℝ) (hR : M.radius ≤ R) : RealModelExhaustion d O ε where
  radius := R
  radius_pos := M.radius_pos.trans_le hR
  plane := M.plane
  plane_open := M.plane_open
  plane_connected := M.plane_connected
  plane_monotone := M.plane_monotone
  cores := M.cores
  core_compact := M.core_compact
  core_source := M.core_source
  plane_core := M.plane_core
  exhausts := M.exhausts
  exterior_core := fun n =>
    (compl_subset_compl.mpr (image_mono (ball_subset_ball hR))).trans (M.exterior_core n)
  exterior_plane := by
    intro z hz
    apply M.exterior_plane
    change 2 * M.radius ≤ ‖z‖
    exact (mul_le_mul_of_nonneg_left hR (by norm_num)).trans hz
  flags := M.flags
  flags_finite := M.flags_finite
  flags_monotone := M.flags_monotone
  stages := M.stages
  indices_nonempty := M.indices_nonempty
  marks := M.marks
theorem exists_real_model_exhaustion_large_radius
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) [Countable S]
    (d : CountableRealCoordinates G π σ)
    (hcompat : d.NaturalCompatibility)
    (O : ℕ → S → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (σ s))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (R : ℝ) :
    ∃ M : RealModelExhaustion d O ε, R ≤ M.radius := by
  obtain ⟨M⟩ := exists_real_model_exhaustion hsard hsch hcompact hfinite
    hG hconn hinf hπ hclosed hsurj hr hTD d hcompat O hO ε hε
  exact ⟨M.withRadius (max M.radius R) (le_max_left _ _), le_max_right _ _⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MixedModelExhaustion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
public structure MixedModelExhaustion
    (d : CountableRealCoordinates G π σ) {C : Type*} [LinearOrder C]
    (data : C → MaskedCoordinateData G d.source π σ) (retained : ℕ → C)
    (O : ℕ → S → Set Sphere) (ε ρ : ℕ → ℝ) where
  real : RealModelExhaustion d O ε
  size : ℕ → ℕ
  label : ∀ n, Fin (size n) ↪o C
  slot : ∀ n, Fin (n + 1) → Fin (size n)
  slot_injective : ∀ n, Injective (slot n)
  label_real : ∀ n j, label n (slot n j) = retained j
  coordinate_eventually : ∀ c, ∀ᶠ n in atTop, c ∈ range (label n)
  stages : ∀ n, MixedCoordinateStage (fun j => data (label n j)) (slot n)
    (fun j => d.physical j) (real.flags n) (O n) (realChartDomain (real.cores n)) (ε n) (ρ n) n
  same_indices : ∀ n, (stages n).indices = (real.stages n).indices
  same_terminals : ∀ n, HEq (stages n).terminals (real.stages n).terminals
  same_forward : ∀ n, (stages n).model.forward = (real.stages n).forward
  same_inverse : ∀ n, (stages n).model.inverse = (real.stages n).inverse
  same_domain : ∀ n, (stages n).model.domain = (real.stages n).domain
 theorem exists_mixed_model_exhaustion
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcompact : SmoothCompactMetricSphereUniformization)
    (hfinite : FiniteJordanModelUniformization)
    (hG : IsOpen G) (hconn : IsConnected G) (hinfty : OnePoint.infty ∈ G)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) [Countable S]
    (d : CountableRealCoordinates G π σ) (hUB : d.source ⊆ (π '' Gᶜ)ᶜ)
    (s₀ : S) {C : Type*} [LinearOrder C] [Countable C]
    (data : C → MaskedCoordinateData G d.source π σ)
    (retained : ℕ → C) (hinj : Injective retained)
    (hdata : ∀ j, data (retained j) = d.maskedCoordinate hG s₀ j)
    (hcompat : ∀ (c : C) (k : ℕ) (labels : Fin k → C), (∀ i, labels i < c) →
      (volume.prod (Measure.pi (fun _ : Fin k => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (data c).graph
          (fun c => (data c).graph) labels) = 0)
    (O : ℕ → S → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (σ s))
    (ε ρ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) :
    Nonempty (MixedModelExhaustion d data retained O ε ρ) := by
  classical
  let R : RealCoordinateSubfamily data retained := {
    physical := d.physical
    quotient := d.coordinate
    bound := d.bound
    bounded := d.coordinate_bounded
    full_mask := fun j => by rw [hdata j]; rfl
    smooth := d.physical_smooth
    energy := d.physical_energy
    pullback := (d.realSubfamily hG s₀).pullback
    projection := fun j x => by rw [hdata j]; rfl
    width := fun j s => by
      rw [hdata j]
      exact (d.realSubfamily hG s₀).width j s }
  obtain ⟨r, D, K, hrpos, hDo, hDc, hDm, _, hK, hDK, hcover, hext, _⟩ :=
    exists_sphere_connected_core_exhaustion hG hconn hinfty
  obtain ⟨size, label, slot, Flag, hslot, hretained, hcoords, hFlag, hFlagm, hFlagne, Q, hmarks⟩ :=
    exists_countable_mixed_stages hsard hsch hcompact hfinite hG hinfty
      π hπ hclosed hsurj hr hTD hUB d.source_map σ d.labels_injective d.labels_dust
      (fun s hs => hUB hs (d.labels_dust s)) data retained hinj R hcompat
      (fun n => realChartDomain (K n)) (fun n => isClosed_realChartDomain (hK n).1.isClosed)
      (fun n => preimage_mono (hK n).2) O hO ε ρ hε hρ
  let T (n : ℕ) := (Q n).realStage hG
    (fun j => by simpa only [hretained] using R.full_mask j)
    (fun j => d.physical_smooth j) (fun j => d.physical_energy j)
    (fun j x => by simpa only [hretained] using R.projection j x)
  have hwidth (n : ℕ) (j : Fin (n + 1)) (s : S) :
      (data (label n (slot n j))).upper s - (data (label n (slot n j))).lower s =
        d.upper j s - d.lower j s := by
    rw [hretained, hdata]
    rfl
  let T' (n : ℕ) : d.Stage n (Flag n) (O n) (realChartDomain (K n)) (ε n) :=
    (T n).withBands (fun j => d.lower j) (fun j => d.upper j) (hwidth n)
  have hplane (n : ℕ) : ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty} ⊆ K n :=
    (hDK n).trans interior_subset
  let M : RealModelExhaustion d O ε := {
    radius := 2 * r
    radius_pos := mul_pos (by norm_num) hrpos
    plane := D
    plane_open := hDo
    plane_connected := hDc
    plane_monotone := hDm
    cores := K
    core_compact := fun n => (hK n).1
    core_source := fun n => (hK n).2
    plane_core := hplane
    exhausts := by simpa only [image_iUnion, iUnion_union, iUnion_const] using hcover
    exterior_core := by
      intro n p hp
      apply hplane n
      cases p using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe z =>
        refine Or.inl ⟨z, hDm (Nat.zero_le n) (hext ?_), rfl⟩
        change 2 * r ≤ ‖z‖
        simpa only [mem_compl_iff, OnePoint.coe_injective.mem_set_image,
          mem_ball, dist_zero_right, not_lt] using hp
    exterior_plane := by
      intro z hz
      apply hext
      change 2 * r ≤ ‖z‖
      change 2 * (2 * r) ≤ ‖z‖ at hz
      linarith
    flags := Flag
    flags_finite := hFlag
    flags_monotone := hFlagm
    stages := T'
    indices_nonempty := fun n _ => (hFlagne n).mono (Q n).flags
    marks := hmarks }
  exact ⟨{
    real := M
    size := size
    label := label
    slot := slot
    slot_injective := hslot
    label_real := hretained
    coordinate_eventually := hcoords
    stages := Q
    same_indices := fun _ => rfl
    same_terminals := fun _ => HEq.rfl
    same_forward := fun _ => rfl
    same_inverse := fun _ => rfl
    same_domain := fun _ => rfl }⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MixedSequenceRetention ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S C : Type*} [LinearOrder C]
  {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ}
  {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
  {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
namespace MixedModelExhaustion
variable (M : MixedModelExhaustion d data retained O ε ρ)
public def coordinateIndex (c : C) (n : ℕ) : Fin (M.size n) := by
  classical
  exact if h : c ∈ range (M.label n) then Classical.choose h
    else M.slot n ⟨0, Nat.succ_pos n⟩
theorem coordinateIndex_eventually (c : C) :
    ∀ᶠ n in atTop, M.label n (M.coordinateIndex c n) = c := by
  classical
  filter_upwards [M.coordinate_eventually c] with n hn
  simp only [coordinateIndex, dif_pos hn]
  exact Classical.choose_spec hn
theorem eventually_coordinate_eq {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G) (c : C) :
    ∀ᶠ n in atTop, ∀ x ∈ realChartDomain K,
      (M.stages n).model.functions (M.coordinateIndex c n) =ᶠ[𝓝 x] (data c).physical := by
  filter_upwards [M.real.eventually_core_contains hK hKG, M.coordinateIndex_eventually c]
    with n hn hc
  intro x hx
  have hcore : x ∈ (M.stages n).core :=
    interior_subset ((M.stages n).core_contains (show x ∈ realChartDomain (M.real.cores n) from hn hx))
  change ∀ᶠ y in 𝓝 x, (M.stages n).model.functions (M.coordinateIndex c n) y = (data c).physical y
  filter_upwards [(M.stages n).model.retained.filter_mono (nhds_le_nhdsSet hcore)] with y hy
  simpa only [hc] using hy (M.coordinateIndex c n)
theorem eventually_coordinate_values {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G) (c : C) :
    ∀ᶠ n in atTop, ∀ x ∈ realChartDomain K,
      (M.stages n).model.functions (M.coordinateIndex c n) x = (data c).physical x :=
  (M.eventually_coordinate_eq hK hKG c).mono fun _ hn x hx => (hn x hx).self_of_nhds
theorem eventually_coordinate_gradient {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G) (c : C) :
    ∀ᶠ n in atTop, ∀ x ∈ realChartDomain K,
      circleGradient ((M.stages n).model.functions (M.coordinateIndex c n)) x =
        circleGradient (data c).physical x :=
  (M.eventually_coordinate_eq hK hKG c).mono fun _ hn x hx =>
    circleGradient_congr_of_eventuallyEq (hn x hx)
public def withRadius (R : ℝ) (hR : M.real.radius ≤ R) :
    MixedModelExhaustion d data retained O ε ρ :=
  { M with real := M.real.withRadius R hR }
end MixedModelExhaustion
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteCircleGreen ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure PositiveJordanParametrization (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  periodic : Function.Periodic γ 1
  injective : InjOn γ (Ico 0 1)
  regular : ∀ t, deriv γ t ≠ 0
  boundary : γ '' Icc 0 1 = frontier (jordanInterior H)
  positive : ∀ z ∈ jordanInterior H, ∃ u : C(unitInterval, ℝ),
    (∀ t, (u t : UnitAddCircle) = normalizedArgument (γ t - z)) ∧ u 1 = u 0 + 1
public def planarFormIntegral (P Q : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im
public def unitCircleParam (c : ℂ) (r : ℝ) (t : ℝ) : ℂ := circleMap c r (2 * Real.pi * t)
public def FiniteCircleGreenFormula : Prop :=
  ∀ (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ), PositiveJordanParametrization H γ →
  ∀ (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ),
    (∀ i, 0 < r i) →
    Pairwise (Disjoint on fun i => Metric.closedBall (c i) (r i)) →
    (∀ i, Metric.closedBall (c i) (r i) ⊆ jordanInterior H) →
  ∀ O : Set ℂ, IsOpen O →
    (closure (jordanInterior H) \ ⋃ i, Metric.ball (c i) (r i)) ⊆ O →
  ∀ P Q : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) P O → ContDiffOn ℝ (⊤ : ℕ∞) Q O →
    planarFormIntegral P Q γ - ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) =
      ∫ z in jordanInterior H \ ⋃ i, Metric.closedBall (c i) (r i),
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I
theorem finiteCircleGreen_weighted_closed_form
    (hgreen : FiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => Metric.closedBall (c i) (r i)))
    (hin : ∀ i, Metric.closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, Metric.ball (c i) (r i)) ⊆ O)
    (φ P Q : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O)
    (hclosed : ∀ z ∈ O, (fderiv ℝ Q z) 1 = (fderiv ℝ P z) Complex.I) :
    planarFormIntegral (φ * P) (φ * Q) γ -
      ∑ i, planarFormIntegral (φ * P) (φ * Q) (unitCircleParam (c i) (r i)) =
      ∫ z in jordanInterior H \ ⋃ i, Metric.closedBall (c i) (r i),
        (fderiv ℝ φ z) 1 * Q z - (fderiv ℝ φ z) Complex.I * P z := by
  rw [hgreen H γ hγ n c r hr hd hin O hO hsub (φ * P) (φ * Q) (hφ.mul hP) (hφ.mul hQ)]
  apply setIntegral_congr_fun
  · exact (jordanInterior_isOpen H).measurableSet.diff (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
  · intro z hz
    have hzO : z ∈ O := hsub ⟨subset_closure hz.1, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact hz.2 (mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hi⟩)⟩
    have hφd := (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    have hPd := (hP.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    have hQd := (hQ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    change (fderiv ℝ (φ * Q) z) 1 - (fderiv ℝ (φ * P) z) Complex.I =
      (fderiv ℝ φ z) 1 * Q z - (fderiv ℝ φ z) Complex.I * P z
    rw [fderiv_mul hφd hQd, fderiv_mul hφd hPd]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hclosed z hzO]
    ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularJordanCollar ===
section
open Set Function Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure RegularJordanInwardCollar (H : ℂ ≃ₜ ℂ) where
  width : ℝ
  width_pos : 0 < width
  curve : ℝ → ℝ → ℂ
  disk : ℝ → ℂ ≃ₜ ℂ
  disk_zero : disk 0 = H
  continuous : ContinuousOn (fun p : ℝ × ℝ => curve p.1 p.2) (Icc 0 width ×ˢ univ)
  tangent_continuous : ContinuousOn (fun p : ℝ × ℝ => deriv (curve p.1) p.2)
    (Icc 0 width ×ˢ univ)
  parametrization : ∀ ρ ∈ Icc 0 width, PositiveJordanParametrization (disk ρ) (curve ρ)
  inward : ∀ ρ ∈ Ioc 0 width, closure (jordanInterior (disk ρ)) ⊆ jordanInterior H
  retains_compact : ∀ K : Set ℂ, IsCompact K → K ⊆ jordanInterior H →
    ∃ η > 0, η ≤ width ∧ ∀ ρ ∈ Ioc 0 η, K ⊆ jordanInterior (disk ρ)
public def SmoothRegularJordanCollars : Prop :=
  ∀ (H : ℂ ≃ₜ ℂ) (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
    IsPlanarRegularValue f t → frontier (jordanInterior H) ⊆ {z | f z = t} →
    Nonempty (RegularJordanInwardCollar H)
 theorem WeightedCollar.exists_regular_inward_collar
    (hcollar : SmoothRegularJordanCollars)
    {G : Set Sphere} {π : Sphere → Sphere} {B : Set Sphere} {p : Sphere} {g : ℂ → ℝ≥0∞}
    (D : WeightedCollar G π B p g) : Nonempty (RegularJordanInwardCollar D.disk) :=
  hcollar D.disk D.function D.level D.smooth D.regular D.frontier_level
 theorem RegularJordanInwardCollar.uniform_approach
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) :
    ∀ ε > 0, ∃ η > 0, η ≤ C.width ∧ ∀ ρ ∈ Icc 0 η,
      ∀ t ∈ Icc (0 : ℝ) 1, dist (C.curve ρ t) (C.curve 0 t) < ε := by
  have hsub : Icc (0 : ℝ) C.width ×ˢ Icc (0 : ℝ) 1 ⊆ Icc 0 C.width ×ˢ (univ : Set ℝ) :=
    prod_mono Subset.rfl (subset_univ _)
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (C.continuous.mono hsub)
  intro ε hε
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let η := min C.width (d / 2)
  have hη : 0 < η := lt_min C.width_pos (half_pos hd)
  have hηw : η ≤ C.width := min_le_left _ _
  refine ⟨η, hη, hηw, ?_⟩
  intro ρ hρ t ht
  apply hdist (ρ, t) ⟨⟨hρ.1, hρ.2.trans hηw⟩, ht⟩
    (0, t) ⟨⟨le_rfl, C.width_pos.le⟩, ht⟩
  rw [Prod.dist_eq, dist_self, max_eq_left (show (0 : ℝ) ≤ dist ρ 0 from dist_nonneg),
    Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
  exact hρ.2.trans_lt ((min_le_right C.width (d / 2)).trans_lt (half_lt_self hd))
 theorem RegularJordanInwardCollar.eventually_in_boundary_neighborhood
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    {U : Set ℂ} (hU : IsOpen U) (hCU : frontier (jordanInterior H) ⊆ U) :
    ∃ η > 0, η ≤ C.width ∧ ∀ ρ ∈ Icc 0 η, ∀ t ∈ Icc (0 : ℝ) 1, C.curve ρ t ∈ U := by
  have hcompact := (isCompact_closure_jordanInterior H).of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨d, hd, hthick⟩ := hcompact.exists_cthickening_subset_open hU hCU
  obtain ⟨η, hη, hηw, hnear⟩ := C.uniform_approach d hd
  refine ⟨η, hη, hηw, ?_⟩
  intro ρ hρ t ht
  have hpar0 := C.parametrization 0 ⟨le_rfl, C.width_pos.le⟩
  have hzero : C.curve 0 t ∈ frontier (jordanInterior H) := by
    have hz : C.curve 0 t ∈ frontier (jordanInterior (C.disk 0)) :=
      hpar0.boundary ▸ mem_image_of_mem _ ht
    simpa only [C.disk_zero] using hz
  exact hthick (mem_cthickening_of_dist_le _ _ _ _ hzero (hnear ρ hρ t ht).le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.InwardMaskSelection ===
section
open Set Function Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem RegularJordanInwardCollar.folded_continuous
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) :
    ContinuousOn (fun p : ℝ × ℝ => C.curve |p.1| p.2)
      (Ioo (-C.width) C.width ×ˢ univ) := by
  apply C.continuous.comp (continuous_fst.abs.prodMk continuous_snd).continuousOn
  intro p hp
  exact ⟨⟨abs_nonneg _, (abs_lt.mpr hp.1).le⟩, mem_univ _⟩
 theorem RegularJordanInwardCollar.select_inner
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    {K O : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ jordanInterior H)
    (hO : IsOpen O) (hboundary : frontier (jordanInterior H) ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ ≤ C.width ∧ K ⊆ jordanInterior (C.disk ρ) ∧
      closure (jordanInterior (C.disk ρ)) ⊆ jordanInterior H ∧
      frontier (jordanInterior (C.disk ρ)) ⊆ O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (C.curve ρ t) (C.curve 0 t) < ε := by
  obtain ⟨a, ha, haw, hcore⟩ := C.retains_compact K hK hKH
  obtain ⟨b, hb, hbw, hnear⟩ := C.eventually_in_boundary_neighborhood hO hboundary
  obtain ⟨c, hc, hcw, hmove⟩ := C.uniform_approach ε hε
  let ρ := min a (min b c) / 2
  have hρ : 0 < ρ := half_pos (lt_min ha (lt_min hb hc))
  have hρa : ρ ≤ a := (half_le_self (le_of_lt (lt_min ha (lt_min hb hc)))).trans (min_le_left _ _)
  have hρb : ρ ≤ b := (half_le_self (le_of_lt (lt_min ha (lt_min hb hc)))).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρc : ρ ≤ c := (half_le_self (le_of_lt (lt_min ha (lt_min hb hc)))).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hρw : ρ ≤ C.width := hρa.trans haw
  refine ⟨ρ, hρ, hρw, hcore ρ ⟨hρ, hρa⟩, C.inward ρ ⟨hρ, hρw⟩, ?_,
    hmove ρ ⟨hρ.le, hρc⟩⟩
  intro z hz
  obtain ⟨t, ht, rfl⟩ := (C.parametrization ρ ⟨hρ.le, hρw⟩).boundary.symm ▸ hz
  exact hnear ρ ⟨hρ.le, hρb⟩ t ht
 theorem WeightedCollar.exists_smooth_inner_mask
    (hcollar : SmoothRegularJordanCollars)
    {G : Set Sphere} {π : Sphere → Sphere} {B : Set Sphere} {p : Sphere} {g : ℂ → ℝ≥0∞}
    (D : WeightedCollar G π B p g) {K O : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ jordanInterior D.disk)
    (hO : IsOpen O) (hboundary : frontier (jordanInterior D.disk) ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : RegularJordanInwardCollar D.disk) (ρ : ℝ), 0 < ρ ∧ ρ ≤ C.width ∧
      K ⊆ jordanInterior (C.disk ρ) ∧
      closure (jordanInterior (C.disk ρ)) ⊆ jordanInterior D.disk ∧
      frontier (jordanInterior (C.disk ρ)) ⊆ O ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (C.curve ρ t) (C.curve 0 t) < ε := by
  obtain ⟨C⟩ := D.exists_regular_inward_collar hcollar
  obtain ⟨ρ, hρ⟩ := C.select_inner hK hKD hO hboundary hε
  exact ⟨C, ρ, hρ⟩
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryCollarLift ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_boundary_normalized_logarithmic_lift
    {δ : ℝ} (hδ : 0 < δ) (w : ℝ × ℝ → ℂ)
    (hw : ContinuousOn w (Ioo (-δ) δ ×ˢ univ))
    (hw0 : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), w p ≠ 0)
    (hw1 : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), ‖w p‖ ≤ 1)
    (q : ℝ → ℝ) (hq : Continuous q) (hq0 : q 0 = 0)
    (hboundary : ∀ t, w (0, t) = diskRayProjection (q t : ℂ)) :
    ∃ L : ℝ × ℝ → ClosedUpperHalfPlane,
      ContinuousOn L (Ioo (-δ) δ ×ˢ univ) ∧
      (∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), diskRayProjection (L p).val = w p) ∧
      (∀ t, (L (0, t)).val = (q t : ℂ)) := by
  let D : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ univ
  have hzero : (0, 0) ∈ D := ⟨⟨by linarith, hδ⟩, mem_univ _⟩
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  let : ContractibleSpace D :=
    ((convex_Ioo (-δ) δ).prod convex_univ).contractibleSpace ⟨_, hzero⟩
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  have ha : ContinuousOn (normalizedArgument ∘ w) D := fun p hp =>
    (continuousAt_normalizedArgument (hw0 p hp)).comp_continuousWithinAt (hw p hp)
  obtain ⟨u, hu, hu0, hup⟩ := exists_continuous_circle_lift (normalizedArgument ∘ w) ha hzero 0 (by
    change (0 : UnitAddCircle) = normalizedArgument (w (0, 0))
    rw [hboundary, diskRayProjection_argument]
    simp only [Complex.ofReal_re, hq0, AddCircle.coe_zero])
  have huB : Continuous (fun t : ℝ => u (0, t)) :=
    hu.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hzero.1, mem_univ _⟩)
  have hdiff := isLocallyConstant_real_lift_difference huB hq (fun t => by
    rw [hup (0, t) ⟨hzero.1, mem_univ _⟩]
    change normalizedArgument (w (0, t)) = (q t : UnitAddCircle)
    rw [hboundary, diskRayProjection_argument, Complex.ofReal_re])
  have huBq (t : ℝ) : u (0, t) = q t := by
    have he := hdiff.apply_eq_of_preconnectedSpace t 0
    rw [hu0, hq0] at he
    linarith
  let Ψ : ℝ × ℝ → ℂ := fun p => (u p : ℂ) + ((-Real.log ‖w p‖ : ℝ) : ℂ) * Complex.I
  have him (p) : (Ψ p).im = -Real.log ‖w p‖ := by simp [Ψ]
  have hre (p) : (Ψ p).re = u p := by simp [Ψ]
  have hc : ContinuousOn Ψ D :=
    (Complex.continuous_ofReal.comp_continuousOn hu).add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((hw.norm.log (fun p hp => norm_ne_zero_iff.mpr (hw0 p hp))).neg)).mul_const _)
  have hn (p) (hp : p ∈ D) : 0 ≤ (Ψ p).im := by
    rw [him]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hw1 p hp))
  let L : ℝ × ℝ → ClosedUpperHalfPlane := fun p => upperHalfPlaneClamp (Ψ p)
  have hLv (p) (hp : p ∈ D) : (L p).val = Ψ p := upperHalfPlaneClamp_val (hn p hp)
  refine ⟨L, continuous_upperHalfPlaneClamp.comp_continuousOn hc, ?_, ?_⟩
  · intro p hp
    rw [hLv p hp]
    apply Complex.ext_norm_arg
    · rw [diskRayProjection_norm, him, neg_neg,
        Real.exp_log (norm_pos_iff.mpr (hw0 p hp))]
    · apply Complex.arg_coe_angle_eq_iff.mp
      apply (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective
      change normalizedArgument (diskRayProjection (Ψ p)) = normalizedArgument (w p)
      rw [diskRayProjection_argument, hre]
      exact hup p hp
  · intro t
    rw [hLv (0, t) ⟨hzero.1, mem_univ _⟩]
    apply Complex.ext
    · simpa only [Complex.ofReal_re, hre] using huBq t
    · rw [him, hboundary, diskRayProjection_norm]
      simp
 theorem uniform_collar_lift_approach
    {δ : ℝ} (hδ : 0 < δ) (L : ℝ × ℝ → ClosedUpperHalfPlane)
    (hL : ContinuousOn L (Ioo (-δ) δ ×ˢ univ))
    (q : ℝ → ℝ) (hboundary : ∀ t, (L (0, t)).val = (q t : ℂ)) :
    ∀ ε > 0, ∃ η > 0, η < δ ∧ ∀ ρ ∈ Ioo (-η) η,
      ∀ t ∈ Icc (0 : ℝ) 1, dist (L (ρ, t)).val (q t : ℂ) < ε := by
  let K : Set (ℝ × ℝ) := Icc (-δ / 2) (δ / 2) ×ˢ Icc 0 1
  have hKD : K ⊆ Ioo (-δ) δ ×ˢ (univ : Set ℝ) := by
    rintro ⟨ρ, t⟩ ⟨hρ, _⟩
    exact ⟨⟨by linarith [hρ.1], by linarith [hρ.2]⟩, mem_univ _⟩
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    ((continuous_subtype_val.comp_continuousOn hL).mono hKD)
  intro ε hε
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let η := min (δ / 4) (d / 2)
  have hη : 0 < η := lt_min (by linarith) (half_pos hd)
  refine ⟨η, hη, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  intro ρ hρ t ht
  have hr : |ρ| < η := abs_lt.mpr hρ
  have hρK : (ρ, t) ∈ K := by
    refine ⟨⟨?_, ?_⟩, ht⟩ <;> dsimp only [η] at hr <;>
      have hh := min_le_left (δ / 4) (d / 2) <;> linarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2]
  have h0K : (0, t) ∈ K := ⟨⟨by linarith, by linarith⟩, ht⟩
  have hp : dist (ρ, t) (0, t) < d := by
    rw [Prod.dist_eq, dist_self, max_eq_left (show (0 : ℝ) ≤ dist ρ 0 from dist_nonneg), Real.dist_eq, sub_zero]
    exact hr.trans_le ((show η ≤ d / 2 from min_le_right _ _).trans (by linarith))
  simpa only [Function.comp_apply, hboundary] using hdist (ρ, t) hρK (0, t) h0K hp
 theorem boundary_normalized_collar_lift_period
    {δ : ℝ} (hδ : 0 < δ) (w : ℝ × ℝ → ℂ)
    (L : ℝ × ℝ → ClosedUpperHalfPlane)
    (hL : ContinuousOn L (Ioo (-δ) δ ×ˢ univ))
    (hproj : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), diskRayProjection (L p).val = w p)
    (hloop : ∀ ρ ∈ Ioo (-δ) δ, w (ρ, 1) = w (ρ, 0))
    (q : ℝ → ℝ) (hq : q 1 = q 0 + 1)
    (hboundary : ∀ t, (L (0, t)).val = (q t : ℂ)) :
    ∀ ρ ∈ Ioo (-δ) δ, L (ρ, 1) = (L (ρ, 0)).translate 1 := by
  let A := Ioo (-δ) δ
  let : PreconnectedSpace A := Subtype.preconnectedSpace (convex_Ioo (-δ) δ).isPreconnected
  let u₁ : A → ℝ := fun ρ => (L (ρ, 1)).val.re
  let u₀ : A → ℝ := fun ρ => (L (ρ, 0)).val.re
  have hu₁ : Continuous u₁ := Complex.continuous_re.comp
    (continuous_subtype_val.comp (hL.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun ρ => ⟨ρ.property, mem_univ _⟩)))
  have hu₀ : Continuous u₀ := Complex.continuous_re.comp
    (continuous_subtype_val.comp (hL.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun ρ => ⟨ρ.property, mem_univ _⟩)))
  have hc := isLocallyConstant_real_lift_difference hu₁ hu₀ (fun ρ => by
    change ((L (ρ, 1)).val.re : UnitAddCircle) = ((L (ρ, 0)).val.re : UnitAddCircle)
    rw [← diskRayProjection_argument, ← diskRayProjection_argument,
      hproj (ρ, 1) ⟨ρ.property, mem_univ _⟩,
      hproj (ρ, 0) ⟨ρ.property, mem_univ _⟩, hloop ρ ρ.property])
  have hz : (0 : ℝ) ∈ A := ⟨by linarith, hδ⟩
  intro ρ hρ
  have hreal := hc.apply_eq_of_preconnectedSpace ⟨ρ, hρ⟩ ⟨0, hz⟩
  change (L (ρ, 1)).val.re - (L (ρ, 0)).val.re =
    (L (0, 1)).val.re - (L (0, 0)).val.re at hreal
  rw [hboundary, hboundary, Complex.ofReal_re, Complex.ofReal_re, hq] at hreal
  have hp : diskRayProjection (L (ρ, 1)).val = diskRayProjection (L (ρ, 0)).val := by
    rw [hproj (ρ, 1) ⟨hρ, mem_univ _⟩, hproj (ρ, 0) ⟨hρ, mem_univ _⟩, hloop ρ hρ]
  have him := congrArg norm hp
  rw [diskRayProjection_norm, diskRayProjection_norm] at him
  have him' := Real.exp_injective him
  apply Subtype.ext
  apply Complex.ext
  · change (L (ρ, 1)).val.re = ((L (ρ, 0)).val + (1 : ℤ)).re
    simp only [Int.cast_one, Complex.add_re, Complex.one_re]
    linarith
  · change (L (ρ, 1)).val.im = ((L (ρ, 0)).val + (1 : ℤ)).im
    simp only [Int.cast_one, Complex.add_im, Complex.one_im, add_zero]
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundedJordanExtension ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 public def closedDiskClamp (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z
 theorem continuous_closedDiskClamp : Continuous closedDiskClamp := by
  have h : Continuous (fun z : ℂ => (max (1 : ℝ) ‖z‖)⁻¹) :=
    (continuous_const.max continuous_norm).inv₀
      (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖z‖)))
  exact h.smul continuous_id
 theorem closedDiskClamp_norm_le (z : ℂ) : ‖closedDiskClamp z‖ ≤ 1 := by
  have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    ‖closedDiskClamp z‖ = (max 1 ‖z‖)⁻¹ * ‖z‖ := by
      rw [closedDiskClamp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    _ ≤ (max 1 ‖z‖)⁻¹ * max 1 ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hp.le)
    _ = 1 := inv_mul_cancel₀ hp.ne'
 theorem closedDiskClamp_eq_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : closedDiskClamp z = z := by
  simp only [closedDiskClamp, max_eq_left hz, inv_one, one_smul]
 theorem exists_bounded_centeredJordanExtension (J : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J) :
    ∃ F : C(Sphere, ℂ),
      EqOn F (centeredJordanCoordinate J b)
        (closure (((↑) : ℂ → Sphere) '' jordanInterior J)) ∧ ∀ x, ‖F x‖ ≤ 1 := by
  obtain ⟨F, hF⟩ := exists_centeredJordanExtension J hb
  let Q : C(Sphere, ℂ) := ⟨closedDiskClamp ∘ F, continuous_closedDiskClamp.comp F.continuous⟩
  refine ⟨Q, ?_, fun x => closedDiskClamp_norm_le (F x)⟩
  intro x hx
  change closedDiskClamp (F x) = centeredJordanCoordinate J b x
  rw [closedDiskClamp_eq_of_norm_le, hF hx]
  rw [hF hx]
  exact centeredJordanCoordinate_norm_le J hb hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PhysicalCollarCoordinates ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem PositiveJordanParametrization.mem_frontier
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : PositiveJordanParametrization H γ) (t : ℝ) :
    γ t ∈ frontier (jordanInterior H) := by
  have he : γ (Int.fract t) = γ t := by
    simpa only [Int.fract, mul_one] using hγ.periodic.sub_int_mul_eq (x := t) ⌊t⌋
  rw [← he]
  exact hγ.boundary ▸ mem_image_of_mem γ
    (show Int.fract t ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
 theorem RegularJordanInwardCollar.curve_mem_original_closure
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 C.width) (t : ℝ) : C.curve ρ t ∈ closure (jordanInterior H) := by
  have hm := frontier_subset_closure ((C.parametrization ρ hρ).mem_frontier t)
  by_cases hz : ρ = 0
  · subst ρ
    simpa only [C.disk_zero] using hm
  · exact subset_closure (C.inward ρ ⟨lt_of_le_of_ne hρ.1 (Ne.symm hz), hρ.2⟩ hm)
 theorem exists_centered_punctured_collar_family
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) {b : ℂ} (hb : b ∈ jordanInterior H)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate H (b : Sphere))
      (closure (((↑) : ℂ → Sphere) '' jordanInterior H))) :
    ∃ η > 0, η ≤ C.width ∧
      ContinuousOn (fun p : ℝ × ℝ => F (C.curve |p.1| p.2 : Sphere))
        (Ioo (-η) η ×ˢ univ) ∧
      (∀ p ∈ Ioo (-η) η ×ˢ (univ : Set ℝ), F (C.curve |p.1| p.2 : Sphere) ≠ 0) ∧
      (∀ p ∈ Ioo (-η) η ×ˢ (univ : Set ℝ), ‖F (C.curve |p.1| p.2 : Sphere)‖ ≤ 1) ∧
      ∀ ρ ∈ Ioo (-η) η, F (C.curve |ρ| 1 : Sphere) = F (C.curve |ρ| 0 : Sphere) := by
  have hbs : (b : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior H := ⟨b, hb, rfl⟩
  obtain ⟨η, hη, hηw, hretain⟩ := C.retains_compact {b} isCompact_singleton
    (singleton_subset_iff.mpr hb)
  have habs {ρ : ℝ} (hρ : ρ ∈ Ioo (-η) η) : |ρ| ∈ Icc 0 C.width :=
    ⟨abs_nonneg _, (abs_lt.mpr hρ).le.trans hηw⟩
  have hbinner {ρ : ℝ} (hρ : ρ ∈ Ioo (-η) η) : b ∈ jordanInterior (C.disk |ρ|) := by
    by_cases hz : ρ = 0
    · simpa only [hz, abs_zero, C.disk_zero] using hb
    · exact hretain |ρ| ⟨abs_pos.mpr hz, (abs_lt.mpr hρ).le⟩ (mem_singleton b)
  have hcl {ρ : ℝ} (hρ : ρ ∈ Ioo (-η) η) (t : ℝ) :
      (C.curve |ρ| t : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' jordanInterior H) := by
    rw [closure_sphere_image_jordanInterior]
    exact ⟨_, C.curve_mem_original_closure (habs hρ) t, rfl⟩
  have hnonzero {ρ : ℝ} (hρ : ρ ∈ Ioo (-η) η) (t : ℝ) :
      F (C.curve |ρ| t : Sphere) ≠ 0 := by
    intro hz
    have he : centeredJordanCoordinate H (b : Sphere) (C.curve |ρ| t : Sphere) =
        centeredJordanCoordinate H (b : Sphere) (b : Sphere) := by
      rw [← hF (hcl hρ t), hz, centeredJordanCoordinate_self]
    have heq := centeredJordanCoordinate_injOn H hbs (hcl hρ t) (subset_closure hbs) he
    have hc : C.curve |ρ| t = b := OnePoint.coe_injective heq
    have hf := (C.parametrization |ρ| (habs hρ)).mem_frontier t
    rw [(jordanInterior_isOpen (C.disk |ρ|)).frontier_eq] at hf
    exact hf.2 (hc.symm ▸ hbinner hρ)
  refine ⟨η, hη, hηw, ?_, ?_, ?_, ?_⟩
  · apply (F.continuous.comp OnePoint.continuous_coe).comp_continuousOn
    apply C.folded_continuous.mono
    intro p hp
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hηw) hp.1.1, hp.1.2.trans_le hηw⟩, hp.2⟩
  · intro p hp
    exact hnonzero hp.1 p.2
  · intro p hp
    rw [hF (hcl hp.1 p.2)]
    exact centeredJordanCoordinate_norm_le H hbs (hcl hp.1 p.2)
  · intro ρ hρ
    exact congrArg (fun z : ℂ => F (z : Sphere)) (C.parametrization |ρ| (habs hρ)).periodic.eq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MixedCircuitRetention ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MixedModelExhaustion.eventually_circuit_values
    {S C : Type*} [LinearOrder C]
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) (c : C) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      sphereRealFunction ((M.stages n).model.functions (M.coordinateIndex c n))
        ((M.stages n).model.inverse
          ((finiteCoord ((M.stages n).model.forward (γ t : Sphere)) : ℂ) : Sphere)) =
      (data c).physical (Complex.equivRealProdCLM (γ t)) := by
  let K := ((↑) : ℂ → Sphere) '' frontier (jordanInterior H)
  have hK : IsCompact K :=
    (isCompact_closure_jordanInterior H).of_isClosed_subset isClosed_frontier frontier_subset_closure |>.image
      OnePoint.continuous_coe
  filter_upwards [M.eventually_coordinate_values hK hG c,
    M.real.eventually_core_contains hK hG] with n hn hcore
  intro t
  have hgt : (γ t : Sphere) ∈ K := mem_image_of_mem _ (hγ.mem_frontier t)
  have hx : Complex.equivRealProdCLM (γ t) ∈ (M.stages n).core := by
    apply interior_subset ((M.stages n).core_contains ?_)
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈
      M.real.cores n
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcore hgt
  have hxQ : (γ t : Sphere) ∈ openCompletedRegion (M.stages n).terminals.H := by
    apply (M.stages n).core_model
    exact (coe_mem_sphericalCore _ _).mpr hx
  have hi : OnePoint.infty ∈ openCompletedRegion (M.stages n).terminals.H :=
    (M.stages n).core_model (infty_mem_sphericalCore (M.stages n).core)
  have hfin := finite_image_of_fixes_infty (M.stages n).model.equivalence.bijOn.injOn hi
    (M.stages n).model.principal.1 hxQ
  rw [coe_finiteCoord hfin, (M.stages n).model.equivalence.left_inv _ hxQ]
  apply hn
  change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈ K
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hgt
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SourceAnchor ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def roundJordanAt (c : ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  dilatedJordan (Homeomorph.addRight c) r hr
theorem roundJordanAt_interior (c : ℂ) (r : ℝ) (hr : 0 < r) :
    jordanInterior (roundJordanAt c r hr) = ball c r := by
  rw [roundJordanAt, jordanInterior_dilated _ hr]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball, dist_eq_norm]
    change ‖(w + c) - c‖ < r
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hw
  · intro hz
    refine ⟨z - c, ?_, ?_⟩
    · simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
    · simp
theorem roundJordanAt_closure (c : ℂ) (r : ℝ) (hr : 0 < r) :
    closure (jordanInterior (roundJordanAt c r hr)) = closedBall c r := by
  rw [roundJordanAt_interior, closure_ball _ hr.ne']
theorem exists_source_jordan_anchor {f : ℂ → ℂ} {G W : Set ℂ}
    (hG : IsOpen G) (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S))
    (hW : IsOpen W) {a : ℂ} (ha : a ∈ f '' G) (haW : a ∈ W) :
    ∃ (H : ℂ ≃ₜ ℂ) (δ : ℝ), 0 < δ ∧
      closure (jordanInterior H) ⊆ G ∧ closedBall a δ ⊆ f '' jordanInterior H ∩ W := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hp)
  let H := roundJordanAt p r hr
  have hHG : closure (jordanInterior H) ⊆ G := by
    dsimp only [H]
    rw [roundJordanAt_closure]
    exact hrG
  have hpH : p ∈ jordanInterior H := by
    dsimp only [H]
    rw [roundJordanAt_interior]
    simpa only [mem_ball, dist_self] using hr
  have hopen : IsOpen (f '' jordanInterior H ∩ W) :=
    (ho _ (jordanInterior_isOpen H) (subset_closure.trans hHG)).inter hW
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hopen.mem_nhds ⟨mem_image_of_mem _ hpH, haW⟩)
  exact ⟨H, δ, hδ, hHG, hδsub⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanBoundaryBound ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
 theorem jordan_closure_subset_closedBall_of_frontier
    (H : ℂ ≃ₜ ℂ) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : frontier (jordanInterior H) ⊆ closedBall c R) :
    closure (jordanInterior H) ⊆ closedBall c R := by
  have hinside : jordanInterior H ⊆ closedBall c R := by
    have h := open_subset_finite_jordan_fills_of_frontier_subset
      (fun _ : Unit => roundJordanAt c R hR) (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
      (jordanInterior_isOpen H) ((isCompact_closure_jordanInterior H).isBounded.subset subset_closure)
      (show frontier (jordanInterior H) ⊆ ⋃ _ : Unit,
        closure (jordanInterior (roundJordanAt c R hR)) from by
        intro z hz
        exact mem_iUnion.mpr ⟨(), by rw [roundJordanAt_closure]; exact hbound hz⟩)
    simpa only [iUnion_const, roundJordanAt_closure] using h
  exact closure_minimal hinside isClosed_closedBall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MixedCollarBound ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MixedModelExhaustion.eventually_image_collar_bound
    (harea : ExteriorCoefficientAreaTheorem)
    {S C : Type*} [LinearOrder C]
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ)
    (H : ℂ ≃ₜ ℂ)
    (hG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hH : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 4 * M.real.radius)
    (J : ℕ → ℂ ≃ₜ ℂ)
    (hJ : ∀ᶠ n in atTop,
      (M.stages n).model.forward '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n))) :
    ∀ᶠ n in atTop, closure (jordanInterior (J n)) ⊆ closedBall 0 (5 * M.real.radius) := by
  have hbound (n : ℕ) := (normalized_model_uniform_bound harea (M.real.stages n).equivalence
    (M.real.stages n).circle_domain.1 M.real.radius_pos
    ((M.real.exterior_core n).trans (M.real.core_model n))
    ((M.real.core_conformal n).mono
      ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.real.exterior_core n)))
    (M.real.stages n).principal).2
  have hK : IsCompact (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) :=
    ((isCompact_closure_jordanInterior H).of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image OnePoint.continuous_coe
  filter_upwards [hJ, M.real.eventually_model_contains hK hG] with n hn hret
  apply jordan_closure_subset_closedBall_of_frontier (J n) (mul_pos (by norm_num) M.real.radius_pos)
  intro z hz
  have hm : (z : Sphere) ∈ (M.stages n).model.forward ''
      (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) := hn.symm ▸ mem_image_of_mem _ hz
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hm
  have hb := hbound n w (hret (mem_image_of_mem _ hw)) (hH w hw)
  rw [← M.same_forward n, he] at hb
  exact OnePoint.coe_injective.mem_set_image.mp hb
 theorem MixedModelExhaustion.eventually_all_image_collar_bounds
    (harea : ExteriorCoefficientAreaTheorem)
    {S C : Type*} [LinearOrder C]
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ)
    (H : ℂ ≃ₜ ℂ)
    (hG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hH : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 4 * M.real.radius)
    : ∀ᶠ n in atTop, ∀ J : ℂ ≃ₜ ℂ,
      (M.stages n).model.forward '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) →
      closure (jordanInterior J) ⊆ closedBall 0 (5 * M.real.radius) := by
  have hbound (n : ℕ) := (normalized_model_uniform_bound harea (M.real.stages n).equivalence
    (M.real.stages n).circle_domain.1 M.real.radius_pos
    ((M.real.exterior_core n).trans (M.real.core_model n))
    ((M.real.core_conformal n).mono
      ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.real.exterior_core n)))
    (M.real.stages n).principal).2
  have hK : IsCompact (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) :=
    ((isCompact_closure_jordanInterior H).of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image OnePoint.continuous_coe
  filter_upwards [M.real.eventually_model_contains hK hG] with n hret
  intro J hn
  apply jordan_closure_subset_closedBall_of_frontier J (mul_pos (by norm_num) M.real.radius_pos)
  intro z hz
  have hm : (z : Sphere) ∈ (M.stages n).model.forward ''
      (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) := hn.symm ▸ mem_image_of_mem _ hz
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hm
  have hb := hbound n w (hret (mem_image_of_mem _ hw)) (hH w hw)
  rw [← M.same_forward n, he] at hb
  exact OnePoint.coe_injective.mem_set_image.mp hb
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexCovectorEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem complexCovector_norm_sq (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  let a := (L 1) ^ 2 + (L Complex.I) ^ 2
  have ha : 0 ≤ a := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu : ‖L‖ ≤ Real.sqrt a := by
    apply L.opNorm_le_bound (Real.sqrt_nonneg a)
    intro z
    rw [complexCovector_apply, Real.norm_eq_abs]
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq : (z.re * L 1 + z.im * L Complex.I) ^ 2 ≤ a * ‖z‖ ^ 2 := by
      dsimp only [a]
      rw [hz]
      nlinarith [sq_nonneg (z.re * L Complex.I - z.im * L 1)]
    have hs : (Real.sqrt a * ‖z‖) ^ 2 = a * ‖z‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha]
    nlinarith [sq_abs (z.re * L 1 + z.im * L Complex.I),
      abs_nonneg (z.re * L 1 + z.im * L Complex.I),
      mul_nonneg (Real.sqrt_nonneg a) (norm_nonneg z)]
  have hd := complexCovector_dualVector_norm_le L
  have hdsq : ‖(L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I‖ ^ 2 = a := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    dsimp only [a]
    ring
  have hlo := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hhi := pow_le_pow_left₀ (norm_nonneg L) hu 2
  rw [hdsq] at hlo
  rw [Real.sq_sqrt ha] at hhi
  exact le_antisymm hhi hlo
theorem circleFDeriv_complex_norm_sq
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u : (ℝ × ℝ) → UnitAddCircle}
    (hu : SmoothCircleOn u D) {z : ℂ} (hz : Complex.equivRealProdCLM z ∈ D) :
    ‖circleFDeriv (u ∘ Complex.equivRealProdCLM) z‖ ^ 2 =
      fieldEnergy (circleGradient u) (fun _ => 1) (Complex.equivRealProdCLM z) := by
  rw [complexCovector_norm_sq, circleFDeriv_comp hD hu Complex.equivRealProdCLM.differentiableAt hz,
    Complex.equivRealProdCLM.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    fieldEnergy, circleGradient, covectorEnergy_identity]
theorem integral_circleFDeriv_complex_norm_sq
    {D A : Set (ℝ × ℝ)} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    {u : (ℝ × ℝ) → UnitAddCircle} (hu : SmoothCircleOn u D) :
    (∫ z in Complex.equivRealProdCLM ⁻¹' A,
      ‖circleFDeriv (u ∘ Complex.equivRealProdCLM) z‖ ^ 2) =
      ∫ x in A, fieldEnergy (circleGradient u) (fun _ => 1) x := by
  calc
    _ = ∫ z in Complex.equivRealProdCLM ⁻¹' A,
        fieldEnergy (circleGradient u) (fun _ => 1) (Complex.equivRealProdCLM z) := by
      apply setIntegral_congr_fun (hA.preimage Complex.equivRealProdCLM.continuous.measurable)
      intro z hz
      exact circleFDeriv_complex_norm_sq hD hu (hAD hz)
    _ = _ := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _ A
theorem memLp_circleFDeriv_complex
    {D A : Set (ℝ × ℝ)} (hD : IsOpen D) (hA : MeasurableSet A) (hAD : A ⊆ D)
    {u : (ℝ × ℝ) → UnitAddCircle} (hu : SmoothCircleOn u D)
    (hi : IntegrableOn (fieldEnergy (circleGradient u) (fun _ => 1)) A) :
    MemLp (circleFDeriv (u ∘ Complex.equivRealProdCLM)) 2
      (volume.restrict (Complex.equivRealProdCLM ⁻¹' A)) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding A
  have hcomp : IntegrableOn (fun z : ℂ => fieldEnergy (circleGradient u) (fun _ => 1)
      (Complex.equivRealProdCLM z)) (Complex.equivRealProdCLM ⁻¹' A) :=
    (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hsm : SmoothCircleOn (u ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM ⁻¹' D) := by
    intro z hz a ha
    exact (hu _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  have hm : AEStronglyMeasurable (circleFDeriv (u ∘ Complex.equivRealProdCLM))
      (volume.restrict (Complex.equivRealProdCLM ⁻¹' A)) := ((contDiffOn_circleFDeriv (hD.preimage Complex.equivRealProdCLM.continuous) hsm).continuousOn.mono
    (preimage_mono hAD)).aestronglyMeasurable (hA.preimage Complex.equivRealProdCLM.continuous.measurable)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hcomp.congr
  filter_upwards [ae_restrict_mem (hA.preimage Complex.equivRealProdCLM.continuous.measurable)] with z hz
  exact (circleFDeriv_complex_norm_sq hD hu (hAD hz)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStageEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {C : Fin n → MaskedCoordinateData G U π σ} {Flag : Set S} {O : S → Set Sphere}
  {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
 theorem MaskedCoordinateStage.integrable_energy
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (hG : IsOpen G) (hπ : Continuous π) (l : Fin n) :
    IntegrableOn (fieldEnergy (circleGradient (T.model.functions l)) T.model.metric)
      (realChartDomain (completedRegion T.terminals.H) ∩ physicalMask π (C l).mask) := by
  have hM : IsClosed (physicalMask π (C l).mask) :=
    (C l).mask_closed.preimage (hπ.comp (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous))
  have hi : MemLp (circleGradient (C l).physical) 2
      (volume.restrict (realChartDomain G ∩ physicalMask π (C l).mask)) := by
    simpa only [Measure.restrict_restrict hM.measurableSet, inter_comm] using (C l).energy
  exact integrableOn_masked_circle_energy
    ((isOpen_realChartDomain hG).union (isOpen_iUnion fun j => (realJordanInterior_geometry (T.filling j)).1))
    (isClosed_real_completedRegion T.terminals.H) T.core_closed T.core_cocompact
    (fun _ hx => T.model.extension_contains hx.1) T.core_source hM (T.model.mask_boundary_core l)
    (T.model.filled.1 l) hi (T.model.retained.mono fun _ hx => hx l)
    T.model.metric_smooth.continuous T.model.metric_pos T.model.metric_core
 theorem MaskedCoordinateStage.energy_lt
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n) :
    (∫ x in realChartDomain (completedRegion T.terminals.H) ∩ physicalMask π (C l).mask,
      fieldEnergy (circleGradient (T.model.functions l)) T.model.metric x) <
      (∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
        fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε := by
  simpa only [sdiff_empty] using T.model.localized l ∅ MeasurableSet.empty (empty_subset _)
public def MaskedCoordinateStage.sourceMask
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n) : Set (ℝ × ℝ) :=
  realChartDomain (openCompletedRegion T.terminals.H) ∩ interior (physicalMask π (C l).mask)
public def MaskedCoordinateStage.targetMask
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n) : Set (ℝ × ℝ) :=
  sphereRealMap T.model.forward '' T.sourceMask l
 theorem MaskedCoordinateStage.transported_energy_lt
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (hG : IsOpen G) (hπ : Continuous π)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p) (l : Fin n) :
    IntegrableOn (fieldEnergy (circleGradient (T.model.functions l ∘ sphereRealMap T.model.inverse))
      (fun _ => 1)) (T.targetMask l) ∧
    (∫ y in T.targetMask l,
      fieldEnergy (circleGradient (T.model.functions l ∘ sphereRealMap T.model.inverse)) (fun _ => 1) y) <
      (∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
        fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε := by
  let : Fintype T.indices := T.indices_finite.fintype
  have hsource : IsOpen (T.sourceMask l) :=
    (isOpen_realChartDomain (isOpen_openCompletedRegion T.terminals.H)).inter isOpen_interior
  have hsub : T.sourceMask l ⊆
      realChartDomain (completedRegion T.terminals.H) ∩ physicalMask π (C l).mask :=
    fun _ hx => ⟨openCompletedRegion_subset_completedRegion T.terminals.H hx.1, interior_subset hx.2⟩
  have hi := T.integrable_energy hG hπ l
  have his := hi.mono_set hsub
  have htarget := T.model.transported l
  have hUinf : OnePoint.infty ∈ openCompletedRegion T.terminals.H :=
    T.core_model (infty_mem_sphericalCore T.core)
  have hmeas := hsource.measurableSet
  have hit := (integrable_filled_circleEnergy_metric_sphere_map_iff hmeas htarget.1
    T.model.equivalence.bijOn.injOn (fun _ hx => hx.1) hmetric
    (fun x _ => T.model.metric_pos x)
    (fun x hx => finite_image_of_fixes_infty T.model.equivalence.bijOn.injOn hUinf
      T.model.principal.1 hx.1)
    (fun x hx => mem_image_of_mem _ hx)
    (T.model.functions l ∘ sphereRealMap T.model.inverse) (T.model.functions l)
    htarget.2.1 htarget.2.2).mpr his
  refine ⟨hit, ?_⟩
  rw [MaskedCoordinateStage.targetMask, T.model.transported_energy l (T.sourceMask l) hmeas (Subset.refl _)]
  exact (setIntegral_mono_set hi
    (ae_of_all _ (fun x => covectorEnergy_nonneg _ (T.model.metric_pos x)))
    (ae_of_all _ hsub)).trans_lt (T.energy_lt l)
 theorem MaskedCoordinateStage.complex_energy_lt
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (hG : IsOpen G) (hπ : Continuous π)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p) (l : Fin n) :
    MemLp (circleFDeriv ((T.model.functions l ∘ sphereRealMap T.model.inverse) ∘ Complex.equivRealProdCLM))
      2 (volume.restrict (Complex.equivRealProdCLM ⁻¹' T.targetMask l)) ∧
    (∫ z in Complex.equivRealProdCLM ⁻¹' T.targetMask l,
      ‖circleFDeriv ((T.model.functions l ∘ sphereRealMap T.model.inverse) ∘ Complex.equivRealProdCLM) z‖ ^ 2) <
      (∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
        fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε := by
  have htarget := T.model.transported l
  obtain ⟨hi, he⟩ := T.transported_energy_lt hG hπ hmetric l
  refine ⟨memLp_circleFDeriv_complex htarget.1 htarget.1.measurableSet (Subset.refl _) htarget.2.1 hi, ?_⟩
  rw [integral_circleFDeriv_complex_norm_sq (D := T.targetMask l) (A := T.targetMask l) htarget.1 htarget.1.measurableSet (Subset.refl _) htarget.2.1]
  exact he
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RetainedJordanSides ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem isPreconnected_finite_part {G : Set Sphere}
    (hG : IsOpen G) (hconn : IsPreconnected G) :
    IsPreconnected (((↑) : ℂ → Sphere) ⁻¹' G) := by
  by_cases hi : OnePoint.infty ∈ G
  · exact (finite_part_connected_unbounded hconn
      (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds hi))).1
  · have he : finiteCoord '' G = ((↑) : ℂ → Sphere) ⁻¹' G := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (CannonMobius.coe_coordinate (fun h => hi (h ▸ hp))).symm ▸ hp
      · intro hz
        exact ⟨(z : Sphere), hz, finiteCoord_coe z⟩
    rw [← he]
    exact hconn.image _ (continuousOn_finiteCoord_of_avoids_infty hi)
 theorem isPreconnected_sphere_inter_jordan
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsPreconnected G)
    (H : ℂ ≃ₜ ℂ)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) :
    IsPreconnected (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) := by
  have hi := isPreconnected_inter_jordanInterior
    (hG.preimage OnePoint.continuous_coe) (isPreconnected_finite_part hG hconn) H
    (fun z hz => hboundary (mem_image_of_mem _ hz))
  rw [← image_preimage_inter ((↑) : ℂ → Sphere) (jordanInterior H) G]
  exact hi.image _ OnePoint.continuous_coe.continuousOn
 theorem inversion_preimage_unitDisk :
    CannonMobius.inversion ⁻¹' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)ᶜ := by
  ext p
  change CannonMobius.inv p ∈ ((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1 ↔ _
  cases p using OnePoint.rec with
  | infty => simp [CannonMobius.inv_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [CannonMobius.inv_zero]
    · have he : CannonMobius.inv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by
        simp [CannonMobius.inv, hz]
      rw [he]
      simpa only [OnePoint.coe_injective.mem_set_image, mem_ball, dist_zero_right,
        mem_compl_iff, mem_closedBall, not_le, norm_inv] using
        (inv_lt_one₀ (norm_pos_iff.mpr hz))
 theorem isPreconnected_sphere_inter_jordan_exterior
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsPreconnected G)
    (H : ℂ ≃ₜ ℂ)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) :
    IsPreconnected (G ∩ (closedTerminalCap H)ᶜ) := by
  let e : Sphere ≃ₜ Sphere := H.onePointCongr.symm.trans CannonMobius.inversion
  have hpre : e ⁻¹' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (closedTerminalCap H)ᶜ := by
    change H.onePointCongr.symm ⁻¹' (CannonMobius.inversion ⁻¹'
      (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1)) = _
    rw [inversion_preimage_unitDisk, preimage_compl, ← H.onePointCongr.image_eq_preimage_symm]
    congr 1
    simp only [closedTerminalCap, closure_jordanInterior, image_image,
      Homeomorph.onePointCongr_apply, OnePoint.map_some]
  have hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (Homeomorph.refl ℂ)) ⊆ e '' G := by
    rintro p ⟨z, hz, rfl⟩
    have hzn : ‖z‖ = 1 := by simpa [frontier_jordanInterior] using hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hzn
    refine ⟨(H z⁻¹ : ℂ), hboundary ?_, ?_⟩
    · refine ⟨H z⁻¹, ?_, rfl⟩
      rw [frontier_jordanInterior]
      exact ⟨z⁻¹, by simp [norm_inv, hzn], rfl⟩
    · change CannonMobius.inv (H.onePointCongr.symm ((H z⁻¹ : ℂ) : Sphere)) = (z : Sphere)
      have hx : H.onePointCongr.symm ((H z⁻¹ : ℂ) : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by
        change H.onePointCongr.symm (H.onePointCongr ((z⁻¹ : ℂ) : Sphere)) = _
        exact H.onePointCongr.symm_apply_apply _
      rw [hx]
      simp [CannonMobius.inv, hz0]
  have hc := isPreconnected_sphere_inter_jordan (e.isOpenMap G hG)
    (hconn.image e e.continuous.continuousOn) (Homeomorph.refl ℂ) hbd
  have he : e.symm '' (e '' G ∩ (((↑) : ℂ → Sphere) ''
      jordanInterior (Homeomorph.refl ℂ))) = G ∩ (closedTerminalCap H)ᶜ := by
    rw [e.symm.image_eq_preimage_symm, Homeomorph.symm_symm, preimage_inter,
      e.injective.preimage_image]
    simpa only [jordanInterior, Homeomorph.refl_apply, image_id] using
      congrArg (G ∩ ·) hpre
  rw [← he]
  exact hc.image e.symm e.symm.continuous.continuousOn
 theorem open_image_retained_jordan_side_eq
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsPreconnected G)
    (hinf : OnePoint.infty ∈ G) (H J : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    {f : Sphere → Sphere} (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty)
    (hboundary : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior J)) :
    f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J) := by
  let A : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior H
  let B : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior J
  have hAo : IsOpen A := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
  have hBo : IsOpen B := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen J)
  have hAf : frontier A = ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) :=
    frontier_sphere_image_jordanInterior H
  have hBf : frontier B = ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) :=
    frontier_sphere_image_jordanInterior J
  have hAcl : closure A = closedTerminalCap H := closure_sphere_image_jordanInterior H
  have havoid (x : Sphere) (hx : x ∈ G) (hxA : x ∉ frontier A) : f x ∉ frontier B := by
    intro hy
    rw [hBf, ← hboundary] at hy
    obtain ⟨y, hy, he⟩ := hy
    have hyx := hi (hbd hy) hx he
    exact hxA (hAf.symm ▸ (hyx ▸ hy))
  have hsplit (S : Set Sphere) (hS : S ⊆ G) (ha : Disjoint S (frontier A)) :
      f '' S ⊆ B ∪ (closure B)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hb : f x ∈ B
    · exact Or.inl hb
    · exact Or.inr (fun hc => havoid x (hS hx)
        (fun h => Set.disjoint_left.mp ha hx h) ⟨hc, hBo.interior_eq.symm ▸ hb⟩)
  have hdisj : Disjoint B (closure B)ᶜ :=
    Set.disjoint_left.mpr (fun _ h h' => h' (subset_closure h))
  have houtside : f '' (G ∩ (closure A)ᶜ) ⊆ (closure B)ᶜ := by
    have hc : IsPreconnected (f '' (G ∩ (closure A)ᶜ)) :=
      ((hAcl.symm ▸ isPreconnected_sphere_inter_jordan_exterior hG hconn H hbd).image
        f (hf.mono inter_subset_left))
    apply hc.subset_right_of_subset_union hBo isClosed_closure.isOpen_compl hdisj
      (hsplit _ inter_subset_left (Set.disjoint_left.mpr (fun (x : Sphere) (h : x ∈ G ∩ (closure A)ᶜ)
        (h' : x ∈ frontier A) => h.2 (frontier_subset_closure h'))))
    refine ⟨OnePoint.infty, ?_, ?_⟩
    · refine ⟨OnePoint.infty, ⟨hinf, ?_⟩, hfix⟩
      rw [hAcl]
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · rw [closure_sphere_image_jordanInterior J]
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
  have hinverse : f '' G ∩ B ⊆ f '' (G ∩ A) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hb⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra hxA
    by_cases hxc : x ∈ closure A
    · have hxf : x ∈ frontier A := ⟨hxc, hAo.interior_eq.symm ▸ hxA⟩
      have hyf : f x ∈ frontier B := by
        rw [hBf, ← hboundary]
        exact mem_image_of_mem f (hAf ▸ hxf)
      exact hyf.2 (hBo.interior_eq.symm ▸ hb)
    · exact houtside (mem_image_of_mem f ⟨hx, hxc⟩) (subset_closure hb)
  have hmeet : (f '' (G ∩ A) ∩ B).Nonempty := by
    obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior H).nonempty
    have hzA : (z : Sphere) ∈ frontier A := hAf.symm ▸ mem_image_of_mem _ hz
    have hzG : (z : Sphere) ∈ G := hbd (mem_image_of_mem _ hz)
    have hzf : f (z : Sphere) ∈ frontier B := by
      rw [hBf, ← hboundary]
      exact mem_image_of_mem f (mem_image_of_mem _ hz)
    obtain ⟨y, hy, hyB⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hzf)
      (f '' G) ((ho G hG Subset.rfl).mem_nhds (mem_image_of_mem f hzG))
    exact ⟨y, hinverse ⟨hy, hyB⟩, hyB⟩
  have hins : f '' (G ∩ A) ⊆ B := by
    apply ((isPreconnected_sphere_inter_jordan hG hconn H hbd).image
      f (hf.mono inter_subset_left)).subset_left_of_subset_union
      hBo isClosed_closure.isOpen_compl hdisj
      (hsplit _ inter_subset_left (Set.disjoint_left.mpr (fun _ h h' =>
        h'.2 (hAo.interior_eq.symm ▸ h.2)))) hmeet
  exact Subset.antisymm (fun _ h => ⟨image_mono inter_subset_left h, hins h⟩) hinverse
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RetainedImageBoundary ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_jordan_image_retained_boundary
    (hsch : PlanarSchoenflies) {G : Set Sphere}
    {f : Sphere → Sphere} (hf : ContinuousOn f G) (hi : InjOn f G)
    (hinf : OnePoint.infty ∈ G) (hfix : f OnePoint.infty = OnePoint.infty)
    (H : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) :
    ∃ J : ℂ ≃ₜ ℂ,
      f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) := by
  let γ : Circle → Sphere := fun t => (H (t : ℂ) : ℂ)
  have hγ : Continuous γ := OnePoint.continuous_coe.comp
    (H.continuous.comp continuous_subtype_val)
  have hγG (t : Circle) : γ t ∈ G :=
    hbd ⟨H t, by rw [frontier_jordanInterior]; exact ⟨t, t.property, rfl⟩, rfl⟩
  have hfinite (t : Circle) : f (γ t) ≠ OnePoint.infty :=
    finite_image_of_fixes_infty hi hinf hfix (hγG t)
  let δ : Circle → ℂ := fun t => finiteCoord (f (γ t))
  have hδc (t : Circle) : (δ t : Sphere) = f (γ t) :=
    CannonMobius.coe_coordinate (hfinite t)
  have hδ : Continuous δ := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    have he : ((↑) : ℂ → Sphere) ∘ δ = f ∘ γ := funext hδc
    rw [he]
    exact hf.comp_continuous hγ hγG
  have hδi : Injective δ := by
    intro x y hxy
    apply Subtype.ext
    apply H.injective
    apply OnePoint.coe_injective
    apply hi (hγG x) (hγG y)
    exact (hδc x).symm.trans ((congrArg ((↑) : ℂ → Sphere) hxy).trans (hδc y))
  obtain ⟨J, hJ⟩ := hsch δ hδ hδi
  refine ⟨J, ?_⟩
  rw [frontier_jordanInterior_eq_circle_range J δ hJ, frontier_jordanInterior]
  ext p
  constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨δ ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hδc ⟨z, hz⟩⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨γ t, ⟨H t, ⟨t, t.property, rfl⟩, rfl⟩, (hδc t).symm⟩
 theorem target_closed_collar_subset_image
    {G S V : Set Sphere} {f : Sphere → Sphere} (H J : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hboundary : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior J))
    (hside : f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      V ∩ (((↑) : ℂ → Sphere) '' jordanInterior J))
    (hsource : G ∩ closedTerminalCap H ⊆ S) :
    V ∩ closedTerminalCap J ⊆ f '' S := by
  rintro _ ⟨hyV, z, hz, rfl⟩
  by_cases hzi : z ∈ jordanInterior J
  · have hyt : (z : Sphere) ∈ f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) :=
      hside.symm ▸ ⟨hyV, z, hzi, rfl⟩
    obtain ⟨x, hx, he⟩ := hyt
    refine ⟨x, hsource ⟨hx.1, ?_⟩, he⟩
    obtain ⟨w, hw, rfl⟩ := hx.2
    exact ⟨w, subset_closure hw, rfl⟩
  · have hzfront : z ∈ frontier (jordanInterior J) :=
      ⟨hz, (jordanInterior_isOpen J).interior_eq.symm ▸ hzi⟩
    obtain ⟨x, hx, he⟩ := hboundary.symm ▸
      (show (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) from
        ⟨z, hzfront, rfl⟩)
    refine ⟨x, hsource ⟨hbd hx, ?_⟩, he⟩
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, frontier_subset_closure hw, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanHoleSelection ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem round_hole_jordan_side (H : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ)
    (havoid : Disjoint (closedBall c r) (frontier (jordanInterior H))) :
    closedBall c r ⊆ jordanInterior H ∨
      Disjoint (closedBall c r) (closure (jordanInterior H)) := by
  have ho := jordanInterior_isOpen H
  have hs : closedBall c r ⊆ jordanInterior H ∪ (closure (jordanInterior H))ᶜ := by
    intro z hz
    by_cases hi : z ∈ jordanInterior H
    · exact Or.inl hi
    · exact Or.inr (fun hc => Set.disjoint_left.mp havoid hz
        ⟨hc, ho.interior_eq.symm ▸ hi⟩)
  rcases isPreconnected_closedBall.subset_or_subset ho isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ h h' => h' (subset_closure h))) hs with h | h
  · exact Or.inl h
  · exact Or.inr (Set.disjoint_left.mpr (fun _ hz hc => h hz hc))
 theorem exists_round_holes_inside_jordan
    {I : Type*} [Fintype I] (c : I → ℂ) (r : I → ℝ)
    (V : Set Sphere) (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (H : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ V) :
    ∃ (m : ℕ) (κ : Fin m → I), Injective κ ∧
      (∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H) ∧
      (∀ i, i ∈ range κ ↔ closedBall (c i) (r i) ⊆ jordanInterior H) ∧
      closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j)) =
        closure (jordanInterior H) ∩ ((↑) : ℂ → Sphere) ⁻¹' V := by
  classical
  let A := {i : I | closedBall (c i) (r i) ⊆ jordanInterior H}
  let e := (Fintype.equivFin A).symm
  let κ : Fin (Fintype.card A) → I := fun j => (e j).val
  have hk : Injective κ := Subtype.val_injective.comp e.injective
  have hki (j) : closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H := (e j).property
  have hrange (i : I) : i ∈ range κ ↔ closedBall (c i) (r i) ⊆ jordanInterior H := by
    constructor
    · rintro ⟨j, rfl⟩
      exact hki j
    · intro hi
      exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  refine ⟨Fintype.card A, κ, hk, hki, hrange, ?_⟩
  ext z
  rw [mem_sdiff, mem_inter_iff, hext, mem_compl_iff]
  constructor
  · rintro ⟨hz, hnot⟩
    refine ⟨hz, ?_⟩
    intro hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    have hav : Disjoint (closedBall (c i) (r i)) (frontier (jordanInterior H)) := by
      apply Set.disjoint_left.mpr
      intro x hx hxf
      have hv : (x : Sphere) ∈ V := hbd ⟨x, hxf, rfl⟩
      rw [← mem_preimage, hext] at hv
      exact hv (mem_iUnion.mpr ⟨i, hx⟩)
    rcases round_hole_jordan_side H (c i) (r i) hav with hin | hout
    · obtain ⟨j, hj⟩ := (hrange i).mpr hin
      apply hnot
      exact mem_iUnion.mpr ⟨j, hj.symm ▸ hi⟩
    · exact Set.disjoint_left.mp hout hi hz
  · rintro ⟨hz, hnot⟩
    refine ⟨hz, ?_⟩
    intro hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    exact hnot (mem_iUnion.mpr ⟨κ j, hj⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStageCollar ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.exists_collar_region
    (hsch : PlanarSchoenflies)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n)
    (H : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆
      openCompletedRegion T.terminals.H)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (C l).mask))
    (c : T.indices → ℂ) (r : T.indices → ℝ)
    (hext : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ i, closedBall (c i) (r i))ᶜ) :
    ∃ (J : ℂ ≃ₜ ℂ) (m : ℕ) (κ : Fin m → T.indices),
      Injective κ ∧
      T.model.forward '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) ∧
      (∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior J) ∧
      (∀ i, i ∈ range κ ↔ closedBall (c i) (r i) ⊆ jordanInterior J) ∧
      closure (jordanInterior J) \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆
        Complex.equivRealProdCLM ⁻¹' T.targetMask l := by
  classical
  let : Fintype T.indices := T.indices_finite.fintype
  let Q := openCompletedRegion T.terminals.H
  have hQ : IsOpen Q := isOpen_openCompletedRegion T.terminals.H
  have hQc : IsConnected Q :=
    isConnected_openCompletedRegion T.terminals.H T.terminals.disjoint_closures
  have hi : OnePoint.infty ∈ Q := T.core_model (infty_mem_sphericalCore T.core)
  have hf : ContinuousOn T.model.forward Q :=
    fun p hp => (T.model.equivalence.smooth p hp).1.continuousWithinAt
  obtain ⟨J, hJ⟩ := exists_jordan_image_retained_boundary hsch hf
    T.model.equivalence.bijOn.injOn hi T.model.principal.1 H hbd
  have hside := open_image_retained_jordan_side_eq hQ hQc.isPreconnected hi H J hbd
    hf (fun _ hS hSQ => T.model.equivalence.isOpen_image T.model.circle_domain.1 hS hSQ)
    T.model.equivalence.bijOn.injOn T.model.principal.1 hJ
  rw [T.model.equivalence.bijOn.image_eq] at hside
  have htargetbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) ⊆ T.model.domain := by
    rw [← hJ]
    exact (image_mono hbd).trans (image_subset_iff.mpr T.model.equivalence.mapsTo)
  obtain ⟨m, κ, hκ, hin, hexact, hregion⟩ :=
    exists_round_holes_inside_jordan c r T.model.domain hext J htargetbd
  refine ⟨J, m, κ, hκ, hJ, hin, hexact, ?_⟩
  intro z hz
  rw [hregion] at hz
  have hp : (z : Sphere) ∈ T.model.domain ∩ closedTerminalCap J :=
    ⟨hz.2, z, hz.1, rfl⟩
  obtain ⟨x, hx, hfx⟩ := target_closed_collar_subset_image H J hbd hJ hside
    (show Q ∩ closedTerminalCap H ⊆ Q ∩ closedTerminalCap H from Subset.rfl) hp
  obtain ⟨w, hw, rfl⟩ := hx.2
  refine ⟨Complex.equivRealProdCLM w, ⟨?_, ?_⟩, ?_⟩
  · change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w) : ℂ) : Sphere) ∈
      openCompletedRegion T.terminals.H
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx.1
  · apply hmask
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w) : ℂ) : Sphere) ∈
      closedTerminalCap H
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (show (w : Sphere) ∈ closedTerminalCap H from ⟨w, hw, rfl⟩)
  · simp only [sphereRealMap, ContinuousLinearEquiv.symm_apply_apply, hfx, finiteCoord_coe]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RoundHoleOffsets ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_common_round_hole_offset
    {I : Type*} [Fintype I] (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {U : Set ℂ} (hU : IsOpen U) (hin : ∀ i, closedBall (c i) (r i) ⊆ U) :
    ∃ ε > 0, ∀ ρ ∈ Ioc (0 : ℝ) ε,
      (∀ i, closedBall (c i) (r i + ρ) ⊆ U) ∧
      Pairwise (Disjoint on fun i => closedBall (c i) (r i + ρ)) := by
  classical
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (closedBall (c i) (r i))) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet isClosed_closedBall isClosed_closedBall (hd hij)
  obtain ⟨V, hV, hVdisj⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (closedBall (c i) (r i)))
  have he (i : I) : ∃ δ > 0, closedBall (c i) (r i + δ) ⊆ V i ∩ U := by
    obtain ⟨δ, hδ, hs⟩ := (isCompact_closedBall (c i) (r i)).exists_cthickening_subset_open
      ((hV i).1.inter hU) (fun z hz => ⟨(hV i).2 hz, hin i hz⟩)
    refine ⟨δ, hδ, ?_⟩
    simpa only [cthickening_closedBall hδ.le (hr i), add_comm δ] using hs
  choose δ hδ hδsub using he
  let S : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := S.min' hS
  have hε : 0 < ε := by
    have hm : ε ∈ S := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]; exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      rw [← hi]
      exact hδ i
  have hεi (i : I) : ε ≤ δ i :=
    Finset.min'_le S (δ i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨ε, hε, ?_⟩
  intro ρ hρ
  have hsub (i : I) : closedBall (c i) (r i + ρ) ⊆ V i ∩ U :=
    (closedBall_subset_closedBall (add_le_add le_rfl (hρ.2.trans (hεi i)))).trans (hδsub i)
  exact ⟨fun i z hz => (hsub i hz).2, fun i j hij => (hVdisj hij).mono
    (fun z hz => (hsub i hz).1) (fun z hz => (hsub j hz).1)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CircleBoundaryOscillation ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem zero_period_weighted_integral_bound
    (φ dφ u du : ℝ → ℝ) {T K A : ℝ} (hT : 0 ≤ T)
    (hφ : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt φ (dφ x) x)
    (hu : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt u (du x) x)
    (hdφ : IntervalIntegrable dφ volume 0 T) (hdu : IntervalIntegrable du volume 0 T)
    (hperiod : u T = u 0)
    (hK : ∀ x ∈ Icc (0 : ℝ) T, |dφ x| ≤ K)
    (hA : ∀ x ∈ Icc (0 : ℝ) T, |u x - u 0| ≤ A) :
    |∫ x in (0 : ℝ)..T, φ x * du x| ≤ T * K * A := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ
    (fun x hx => (hu x hx).sub_const (u 0)) hdφ hdu
  have he : (∫ x in (0 : ℝ)..T, φ x * du x) =
      -(∫ x in (0 : ℝ)..T, dφ x * (u x - u 0)) := by
    simpa only [hperiod, sub_self, mul_zero, zero_sub] using hparts
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)
  have hb : ‖∫ x in (0 : ℝ)..T, dφ x * (u x - u 0)‖ ≤
      ∫ _x in (0 : ℝ)..T, K * A := by
    apply intervalIntegral.norm_integral_le_of_norm_le hT _ (intervalIntegrable_const)
    apply Eventually.of_forall
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) T := ⟨hx.1.le, hx.2⟩
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hK x hx') (hA x hx') (abs_nonneg _) hK0
  rw [he, abs_neg]
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_assoc] using hb
 theorem circle_zero_period_integral_bound
    (φ : ℂ → ℝ) (hφ : LipschitzWith 1 φ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (dφ u du : ℝ → ℝ)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (φ ∘ circleMap c r) (dφ x) x)
    (hu : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (du x) x)
    (hdφ : IntervalIntegrable dφ volume 0 (2 * Real.pi))
    (hdu : IntervalIntegrable du volume 0 (2 * Real.pi))
    (hperiod : u (2 * Real.pi) = u 0) (A : ℝ)
    (hA : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |u x - u 0| ≤ A) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), φ (circleMap c r x) * du x| ≤
      2 * Real.pi * r * A := by
  apply zero_period_weighted_integral_bound (φ ∘ circleMap c r) dφ u du
    (by positivity) hderiv hu hdφ hdu hperiod ?_ hA
  intro x hx
  have hlip := hφ.comp (lipschitzWith_circleMap c r)
  have hb := (hderiv x (by simpa only [uIcc_of_le (show 0 ≤ 2 * Real.pi by positivity)] using hx)).le_of_lipschitz hlip
  simpa only [NNReal.coe_mul, NNReal.coe_one, one_mul, Real.coe_nnabs,
    abs_of_nonneg hr, Real.norm_eq_abs] using hb
 theorem constant_weight_integral_eq_period
    (u du : ℝ → ℝ) (T ρ : ℝ)
    (hu : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt u (du x) x)
    (hdu : IntervalIntegrable du volume 0 T) :
    (∫ x in (0 : ℝ)..T, ρ * du x) = ρ * (u T - u 0) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hu hdu]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleDifferentialClosed ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem circleFDeriv_partial_commute
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} (hU : IsOpen U) (hf : SmoothCircleOn f U)
    {x : E} (hx : x ∈ U) (v w : E) :
    (fderiv ℝ (fun y => circleFDeriv f y w) x) v =
      (fderiv ℝ (fun y => circleFDeriv f y v) x) w := by
  let a := circleCut f x
  let V := U ∩ f ⁻¹' ({(a : UnitAddCircle)} : Set UnitAddCircle)ᶜ
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hxV : x ∈ V := ⟨hx, circleCut_ne f x⟩
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (circleBranch f a) V := by
    intro y hy
    exact (hf y hy.1 a hy.2).contDiffWithinAt
  have heq := circleFDeriv_eventuallyEq_lift hV (hf.continuousOn.mono inter_subset_left)
    hu (fun y _ => coe_circleBranch f a y) hxV
  have hp (z : E) : (fun y => circleFDeriv f y z) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ (circleBranch f a) y) z) :=
    heq.mono fun _ h => congrArg (fun L : E →L[ℝ] ℝ => L z) h
  rw [(hp w).fderiv_eq, (hp v).fderiv_eq]
  have huAt := hu.contDiffAt (hV.mem_nhds hxV)
  have hdu : DifferentiableAt ℝ (fderiv ℝ (circleBranch f a)) x :=
    (huAt.fderiv_right (m := 1) (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdu (differentiableAt_const w),
    fderiv_clm_apply hdu (differentiableAt_const v)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact huAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) v w
 theorem circleFDeriv_closed_complex
    {f : ℂ → UnitAddCircle} {U : Set ℂ} (hU : IsOpen U) (hf : SmoothCircleOn f U)
    {z : ℂ} (hz : z ∈ U) :
    (fderiv ℝ (fun x => circleFDeriv f x Complex.I) z) 1 =
      (fderiv ℝ (fun x => circleFDeriv f x 1) z) Complex.I :=
    circleFDeriv_partial_commute hU hf hz 1 Complex.I
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexWedgeIntegral ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_complexCovector_wedge_le
    {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {R : ℝ} (hR : 0 ≤ R)
    (hbounded : Ω ⊆ closedBall 0 R)
    (A B : ℂ → ℂ →L[ℝ] ℝ) (hA : ContinuousOn A Ω) (hB : ContinuousOn B Ω)
    (hB2 : MemLp B 2 (volume.restrict Ω))
    (hA1 : ∀ z ∈ Ω, ‖A z‖ ≤ 1) :
    |∫ z in Ω, A z 1 * B z Complex.I - A z Complex.I * B z 1| ≤
      Real.sqrt Real.pi * R * Real.sqrt (∫ z in Ω, ‖B z‖ ^ 2) := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hbounded).trans_lt measure_closedBall_lt_top).ne
  have hnorm : Integrable (fun z => ‖B z‖) (volume.restrict Ω) :=
    hB2.norm.integrable (by norm_num)
  have hcont : ContinuousOn (fun z => A z 1 * B z Complex.I - A z Complex.I * B z 1) Ω :=
    ((hA.clm_apply continuousOn_const).mul (hB.clm_apply continuousOn_const)).sub
      ((hA.clm_apply continuousOn_const).mul (hB.clm_apply continuousOn_const))
  have hbound : ∀ᵐ z ∂(volume.restrict Ω),
      ‖A z 1 * B z Complex.I - A z Complex.I * B z 1‖ ≤ ‖B z‖ := by
    filter_upwards [ae_restrict_mem hΩ] with z hz
    rw [Real.norm_eq_abs]
    exact (complexCovector_wedge_bound (A z) (B z)).trans
      ((mul_le_mul_of_nonneg_right (hA1 z hz) (norm_nonneg _)).trans_eq (one_mul _))
  have hi := hnorm.mono' (hcont.aestronglyMeasurable hΩ) hbound
  have hm : Real.sqrt ((volume.restrict Ω).real univ) ≤ Real.sqrt Real.pi * R := by
    have hm' : (volume.restrict Ω).real univ ≤ Real.pi * R ^ 2 := by
      rw [Measure.real, Measure.restrict_apply_univ]
      exact (measureReal_mono hbounded measure_closedBall_lt_top.ne).trans_eq
        (real_volume_closedBall 0 hR)
    exact (Real.sqrt_le_sqrt hm').trans_eq (by rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR])
  calc
    _ ≤ ∫ z in Ω, ‖A z 1 * B z Complex.I - A z Complex.I * B z 1‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z => A z 1 * B z Complex.I - A z Complex.I * B z 1)
    _ ≤ ∫ z in Ω, ‖B z‖ := integral_mono_ae hi.norm hnorm hbound
    _ ≤ Real.sqrt ((volume.restrict Ω).real univ) *
        Real.sqrt (∫ z in Ω, ‖B z‖ ^ 2) :=
      integral_le_sqrt_measure_mul_L2 hB2.norm (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ _ := by gcongr
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteCircleStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 public def circleFormIntegral (φ : ℂ → ℝ) (u : ℂ → UnitAddCircle) (γ : ℝ → ℂ) : ℝ :=
  planarFormIntegral (φ * fun z => circleFDeriv u z 1)
    (φ * fun z => circleFDeriv u z Complex.I) γ
 theorem circleFormIntegral_eq_real_lift
    {O : Set ℂ} (hO : IsOpen O) {u : ℂ → UnitAddCircle} (hu : SmoothCircleOn u O)
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (hγ : Differentiable ℝ γ) (hγO : ∀ t, γ t ∈ O)
    (v : ℝ → ℝ) (hv : Continuous v) (hproj : ∀ t, (v t : UnitAddCircle) = u (γ t)) :
    circleFormIntegral φ u γ = ∫ t in (0 : ℝ)..1, φ (γ t) * deriv v t := by
  have hd (t : ℝ) : deriv v t = circleFDeriv u (γ t) (deriv γ t) := by
    have he : fderiv ℝ v t = circleFDeriv (u ∘ γ) t := by
      symm
      apply circleFDeriv_eq_lift
        ((hu.continuousOn.continuousAt (hO.mem_nhds (hγO t))).comp (hγ t).continuousAt)
        hv.continuousAt
      exact Eventually.of_forall hproj
    rw [← fderiv_apply_one_eq_deriv, he, circleFDeriv_comp hO hu (hγ t) (hγO t)]
    simp only [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv]
  unfold circleFormIntegral planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  change (φ (γ t) * circleFDeriv u (γ t) 1) * (deriv γ t).re +
    (φ (γ t) * circleFDeriv u (γ t) Complex.I) * (deriv γ t).im =
    φ (γ t) * deriv v t
  conv_rhs => rw [hd t, complexCovector_apply]
  ring
 theorem finite_circle_stokes_area_bound
    (hgreen : FiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (hφlip : LipschitzWith 1 φ)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {R : ℝ} (hR : 0 ≤ R)
    (hbounded : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ closedBall 0 R)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i)))) :
    |circleFormIntegral φ u γ - ∑ i, circleFormIntegral φ u (unitCircleParam (c i) (r i))| ≤
      Real.sqrt Real.pi * R * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) := by
  have hc := contDiffOn_circleFDeriv hO hu
  have he := finiteCircleGreen_weighted_closed_form hgreen H γ hγ n c r hr hd hin O hO hsub
    φ (fun z => circleFDeriv u z 1) (fun z => circleFDeriv u z Complex.I) hφ
    (hc.clm_apply contDiffOn_const) (hc.clm_apply contDiffOn_const)
    (fun z hz => circleFDeriv_closed_complex hO hu hz)
  change |planarFormIntegral _ _ γ - ∑ i, planarFormIntegral _ _ (unitCircleParam (c i) (r i))| ≤ _
  rw [he]
  have hΩ : MeasurableSet (jordanInterior H \ ⋃ i, closedBall (c i) (r i)) :=
    (jordanInterior_isOpen H).measurableSet.diff (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
  have hΩO : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ O := by
    intro z hz
    apply hsub
    refine ⟨subset_closure hz.1, ?_⟩
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hz.2 (mem_iUnion.mpr ⟨i, ball_subset_closedBall hi⟩)
  exact integral_complexCovector_wedge_le hΩ hR hbounded (fderiv ℝ φ) (circleFDeriv u)
    ((hφ.fderiv_of_isOpen (m := 0) hO (by simp)).continuousOn.mono hΩO)
    (hc.continuousOn.mono hΩO) henergy (fun z _ => by
      simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ hφlip (x₀ := z))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleFormBoundary ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem contDiff_unitCircleParam (c : ℂ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam c r) :=
  (contDiff_circleMap c r).comp (contDiff_const.mul contDiff_id)
 theorem lipschitzWith_unitCircleParam (c : ℂ) (r : ℝ) :
    LipschitzWith (Real.nnabs r * ‖(2 * Real.pi : ℝ)‖₊) (unitCircleParam c r) := by
  exact (lipschitzWith_circleMap c r).comp (lipschitzWith_smul (2 * Real.pi : ℝ))
 theorem contDiff_real_lift_along
    {O : Set ℂ} {u : ℂ → UnitAddCircle} (hu : SmoothCircleOn u O)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγO : ∀ t, γ t ∈ O)
    {v : ℝ → ℝ} (hv : Continuous v) (hproj : ∀ t, (v t : UnitAddCircle) = u (γ t)) :
    ContDiff ℝ (⊤ : ℕ∞) v := by
  apply contDiffOn_univ.mp
  apply contDiffOn_real_lift isOpen_univ _ hv.continuousOn (fun t _ => hproj t)
  intro t _ a ha
  exact (hu (γ t) (hγO t) a ha).comp t hγ.contDiffAt
 theorem circleFormIntegral_unitCircle_zero_period
    {O : Set ℂ} (hO : IsOpen O) {u : ℂ → UnitAddCircle} (hu : SmoothCircleOn u O)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (hφlip : LipschitzWith 1 φ)
    (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (hcircle : ∀ t, unitCircleParam c r t ∈ O)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hproj : ∀ t, (v t : UnitAddCircle) = u (unitCircleParam c r t))
    (hperiod : v 1 = v 0) (A : ℝ) (hA : ∀ t ∈ Icc (0 : ℝ) 1, |v t - v 0| ≤ A) :
    |circleFormIntegral φ u (unitCircleParam c r)| ≤ 2 * Real.pi * r * A := by
  have hc := contDiff_unitCircleParam c r
  have hvs := contDiff_real_lift_along hu hc hcircle hv hproj
  have hφs : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ unitCircleParam c r) := by
    apply contDiffOn_univ.mp
    intro t _
    exact ((hφ.contDiffAt (hO.mem_nhds (hcircle t))).comp t hc.contDiffAt).contDiffWithinAt
  rw [circleFormIntegral_eq_real_lift hO hu φ _ (hc.differentiable (by simp)) hcircle v hv hproj]
  have hb := zero_period_weighted_integral_bound (K := 2 * Real.pi * r) (φ ∘ unitCircleParam c r)
    (deriv (φ ∘ unitCircleParam c r)) v (deriv v) zero_le_one
    (fun t _ => (hφs.differentiable (by simp) t).hasDerivAt)
    (fun t _ => (hvs.differentiable (by simp) t).hasDerivAt)
    ((hφs.continuous_deriv (by simp)).intervalIntegrable 0 1)
    ((hvs.continuous_deriv (by simp)).intervalIntegrable 0 1) hperiod ?_ hA
  · simpa only [one_mul, Function.comp_apply] using hb
  · intro t _
    have hd := (hφs.differentiable (by simp) t).hasDerivAt.le_of_lipschitz
      (hφlip.comp (lipschitzWith_unitCircleParam c r))
    have hb : |deriv (φ ∘ unitCircleParam c r) t| ≤ r * (2 * Real.pi) := by
      simpa only [Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_one, one_mul,
        Real.coe_nnabs, coe_nnnorm, abs_of_nonneg hr,
        abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] using hd
    calc
      _ ≤ r * (2 * Real.pi) := hb
      _ = _ := by ring
 theorem circleFormIntegral_constant_weight
    {O : Set ℂ} (hO : IsOpen O) {u : ℂ → UnitAddCircle} (hu : SmoothCircleOn u O)
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγO : ∀ t, γ t ∈ O) (v : ℝ → ℝ) (hv : Continuous v)
    (hproj : ∀ t, (v t : UnitAddCircle) = u (γ t))
    (ρ : ℝ) (hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ (γ t) = ρ) :
    circleFormIntegral φ u γ = ρ * (v 1 - v 0) := by
  have hvs := contDiff_real_lift_along hu hγ hγO hv hproj
  rw [circleFormIntegral_eq_real_lift hO hu φ γ (hγ.differentiable (by simp)) hγO v hv hproj]
  calc
    _ = ∫ t in (0 : ℝ)..1, ρ * deriv v t := by
      apply intervalIntegral.integral_congr
      intro t ht
      change φ (γ t) * deriv v t = ρ * deriv v t
      rw [hφ t (by simpa only [uIcc_of_le zero_le_one] using ht)]
    _ = ρ * (v 1 - v 0) := constant_weight_integral_eq_period v (deriv v) 1 ρ
      (fun t _ => (hvs.differentiable (by simp) t).hasDerivAt)
      ((hvs.continuous_deriv (by simp)).intervalIntegrable 0 1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteOffsetStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem circle_boundary_mem_smooth_region
    {n : ℕ} (H : ℂ ≃ₜ ℂ) (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    {O : Set ℂ} (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (i : Fin n) (t : ℝ) : unitCircleParam (c i) (r i) t ∈ O := by
  have hs : unitCircleParam (c i) (r i) t ∈ sphere (c i) (r i) :=
    circleMap_mem_sphere _ (hr i) _
  have hc := sphere_subset_closedBall hs
  apply hsub
  refine ⟨subset_closure (hin i hc), ?_⟩
  rintro hm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  by_cases hij : i = j
  · subst j
    have he := mem_sphere.mp hs
    have hl := mem_ball.mp hj
    linarith
  · exact Set.disjoint_left.mp (hd hij) hc (ball_subset_closedBall hj)
 theorem abs_le_of_distinguished_boundary
    {I : Type*} [Fintype I] [DecidableEq I]
    (b : I) (outer : ℝ) (inner : I → ℝ) (E ρ : ℝ) (cost : I → ℝ)
    (harea : |outer - ∑ i, inner i| ≤ E)
    (hb : inner b = ρ) (hρ : 0 ≤ ρ)
    (hother : ∀ i ≠ b, |inner i| ≤ cost i) :
    |outer| ≤ E + ρ + ∑ i ∈ Finset.univ.erase b, cost i := by
  have hsum : |∑ i, inner i| ≤ ρ + ∑ i ∈ Finset.univ.erase b, cost i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), hb, add_comm]
    calc
      |ρ + ∑ i ∈ Finset.univ.erase b, inner i| ≤
          |ρ| + |∑ i ∈ Finset.univ.erase b, inner i| := abs_add_le _ _
      _ ≤ ρ + ∑ i ∈ Finset.univ.erase b, |inner i| := by
        rw [abs_of_nonneg hρ]
        exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun i hi =>
        hother i (Finset.mem_erase.mp hi).1)
  calc
    |outer| = |(outer - ∑ i, inner i) + ∑ i, inner i| := by congr 1; ring
    _ ≤ |outer - ∑ i, inner i| + |∑ i, inner i| := abs_add_le _ _
    _ ≤ E + (ρ + ∑ i ∈ Finset.univ.erase b, cost i) := add_le_add harea hsum
    _ = _ := by ring
 theorem finite_offset_stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (hφlip : LipschitzWith 1 φ)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {R : ℝ} (hR : 0 ≤ R)
    (hbounded : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ closedBall 0 R)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i))))
    (b : Fin n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (v : Fin n → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hproj : ∀ i t, (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i) t))
    (hb : v b 1 - v b 0 = 1)
    (hφb : ∀ t ∈ Icc (0 : ℝ) 1, φ (unitCircleParam (c b) (r b) t) = ρ)
    (hzero : ∀ i ≠ b, v i 1 = v i 0)
    (A : Fin n → ℝ) (hA : ∀ i ≠ b, ∀ t ∈ Icc (0 : ℝ) 1, |v i t - v i 0| ≤ A i) :
    |circleFormIntegral φ u γ| ≤
      Real.sqrt Real.pi * R * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) +
      ρ + ∑ i ∈ Finset.univ.erase b, 2 * Real.pi * r i * A i := by
  have hc (i : Fin n) := circle_boundary_mem_smooth_region H c r
    (fun i => (hr i).le) hd hin hsub i
  refine abs_le_of_distinguished_boundary b _ _ _ ρ _
    (finite_circle_stokes_area_bound hgreen H γ hγ n c r hr hd hin O hO hsub
      φ hφ hφlip u hu hR hbounded henergy) ?_ hρ ?_
  · rw [circleFormIntegral_constant_weight hO hu φ _ (contDiff_unitCircleParam _ _)
      (hc b) (v b) (hv b) (hproj b) ρ hφb, hb, mul_one]
  · intro i hi
    exact circleFormIntegral_unitCircle_zero_period hO hu φ hφ hφlip _ (hr i).le
      (hc i) (v i) (hv i) (hproj i) (hzero i hi) (A i) (hA i hi)
 theorem circle_costs_le_square_norm
    {I : Type*} [DecidableEq I] (s : Finset I) (r A : I → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hr : ∑ i ∈ s, r i ^ 2 ≤ L ^ 2) :
    (∑ i ∈ s, 2 * Real.pi * r i * A i) ≤
      2 * Real.pi * L * Real.sqrt (∑ i ∈ s, A i ^ 2) := by
  have hs : Real.sqrt (∑ i ∈ s, r i ^ 2) ≤ L := by
    simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt hr
  calc
    _ = (2 * Real.pi) * ∑ i ∈ s, r i * A i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (2 * Real.pi) * (Real.sqrt (∑ i ∈ s, r i ^ 2) *
        Real.sqrt (∑ i ∈ s, A i ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s r A) (by positivity)
    _ ≤ (2 * Real.pi) * (L * Real.sqrt (∑ i ∈ s, A i ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundDiskDistance ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem infDist_closedBall_of_dist_gt (c z : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hz : r < dist z c) :
    infDist z (closedBall c r) = dist z c - r := by
  have hd : 0 < dist z c := hr.trans_lt hz
  have hne : dist z c ≠ 0 := hd.ne'
  let a := r / dist z c
  let p := c + a • (z - c)
  have ha : 0 ≤ a := div_nonneg hr hd.le
  have ha1 : a ≤ 1 := (div_le_one hd).mpr hz.le
  have hp : p ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [p]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    rw [← dist_eq_norm, div_mul_cancel₀ r hne]
  have hdist : dist z p = dist z c - r := by
    have heq : z - p = (1 - a) • (z - c) := by dsimp only [p]; module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha1), ← dist_eq_norm]
    dsimp only [a]
    rw [sub_mul, one_mul, div_mul_cancel₀ r hne]
  apply le_antisymm
  · exact (infDist_le_dist_of_mem hp).trans_eq hdist
  · apply (le_infDist ⟨c, mem_closedBall_self hr⟩).mpr
    intro y hy
    have htri := dist_triangle z y c
    have hy' := mem_closedBall.mp hy
    linarith
 theorem contDiffOn_infDist_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => infDist z (closedBall c r)) (closedBall c r)ᶜ := by
  intro z hz
  have hzr : r < dist z c := lt_of_not_ge hz
  have hzc : z ≠ c := by
    intro he
    subst z
    simp only [dist_self] at hzr
    linarith
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => dist w c - r) z :=
    (contDiffAt_id.dist ℝ contDiffAt_const hzc).sub contDiffAt_const
  apply (hs.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
  exact infDist_closedBall_of_dist_gt c w hr (lt_of_not_ge hw)
 theorem infDist_closedBall_unitCircle_offset (c : ℂ) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) (t : ℝ) :
    infDist (unitCircleParam c (r + ρ) t) (closedBall c r) = ρ := by
  have hc : dist (unitCircleParam c (r + ρ) t) c = r + ρ :=
    mem_sphere.mp (circleMap_mem_sphere c (by linarith : 0 ≤ r + ρ) _)
  rw [infDist_closedBall_of_dist_gt c _ hr (by rw [hc]; linarith), hc]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundDiskStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem finite_round_disk_stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i))))
    (b : Fin n) (rb ρ : ℝ) (hrb : 0 ≤ rb) (hρ : 0 < ρ) (hradius : r b = rb + ρ)
    (haway : O ⊆ (closedBall (c b) rb)ᶜ)
    (v : Fin n → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hproj : ∀ i t, (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i) t))
    (hb : v b 1 - v b 0 = 1) (hzero : ∀ i ≠ b, v i 1 = v i 0)
    (A : Fin n → ℝ) (hA : ∀ i ≠ b, ∀ t ∈ Icc (0 : ℝ) 1, |v i t - v i 0| ≤ A i) :
    |circleFormIntegral (fun z => infDist z (closedBall (c b) rb)) u γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) +
      ρ + 2 * Real.pi * L * Real.sqrt (∑ i ∈ Finset.univ.erase b, A i ^ 2) := by
  have he := finite_offset_stokes_bound hgreen H γ hγ n c r hr hd hin O hO hsub
    (fun z => infDist z (closedBall (c b) rb))
    ((contDiffOn_infDist_closedBall (c b) hrb).mono haway)
    (lipschitz_infDist_pt _) u hu hL (fun z hz => hbounded hz.1) henergy
    b ρ hρ.le v hv hproj hb (fun t _ => by
      rw [hradius]
      exact infDist_closedBall_unitCircle_offset (c b) hrb hρ t) hzero A hA
  have hall := sum_radii_sq_le_of_disjoint_closed_disks c r (fun i => (hr i).le)
    hL hd (fun i => (hin i).trans hbounded)
  have hrad : (∑ i ∈ Finset.univ.erase b, r i ^ 2) ≤ L ^ 2 := by
    refine le_trans ?_ hall
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset b Finset.univ)
      (fun i _ _ => sq_nonneg (r i))
  exact he.trans (add_le_add le_rfl
    (circle_costs_le_square_norm (Finset.univ.erase b) r A hL hrad))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ZeroOffsetStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
 theorem zero_offset_stokes_bound
    {I : Type*} [Fintype I] (r A : I → ℝ)
    (hA : ∀ i, 0 ≤ A i) (outer E : ℝ)
    (hbound : ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧
      |outer| ≤ E + ε + ρ + ∑ i, 2 * Real.pi * (r i + ρ) * (A i + ε)) :
    |outer| ≤ E + ∑ i, 2 * Real.pi * r i * A i := by
  let f : ℝ → ℝ := fun ε => E + ε + ε + ∑ i, 2 * Real.pi * (r i + ε) * (A i + ε)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (E + ∑ i, 2 * Real.pi * r i * A i)) := by
    simpa only [f, add_zero] using
      (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨ρ, hρ, hρε, hI⟩ := hbound ε hε
  refine hI.trans ?_
  apply add_le_add
  · linarith
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρε) (by positivity))
      (add_nonneg (hA i) hε.le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FinitePeriodStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem abs_le_of_boundary_costs
    {I : Type*} [Fintype I] [DecidableEq I] (b : I)
    (outer : ℝ) (inner : I → ℝ) (E B : ℝ) (cost : I → ℝ)
    (harea : |outer - ∑ i, inner i| ≤ E) (hb : |inner b| ≤ B)
    (hother : ∀ i ≠ b, |inner i| ≤ cost i) :
    |outer| ≤ E + B + ∑ i ∈ Finset.univ.erase b, cost i := by
  have hsum : (∑ i, |inner i|) ≤ B + ∑ i ∈ Finset.univ.erase b, cost i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), add_comm]
    exact add_le_add hb (Finset.sum_le_sum fun i hi => hother i (Finset.mem_erase.mp hi).1)
  calc
    |outer| = |(outer - ∑ i, inner i) + ∑ i, inner i| := by congr 1; ring
    _ ≤ |outer - ∑ i, inner i| + |∑ i, inner i| := abs_add_le _ _
    _ ≤ E + ∑ i, |inner i| := add_le_add harea (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ E + (B + ∑ i ∈ Finset.univ.erase b, cost i) := add_le_add le_rfl hsum
    _ = _ := by ring
 theorem finite_offset_stokes_bound_with_period
    (hgreen : FiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (hφlip : LipschitzWith 1 φ)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {R : ℝ} (hR : 0 ≤ R)
    (hbounded : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ closedBall 0 R)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i))))
    (b : Fin n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (v : Fin n → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hproj : ∀ i t, (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i) t))
    (hφb : ∀ t ∈ Icc (0 : ℝ) 1, φ (unitCircleParam (c b) (r b) t) = ρ)
    (hzero : ∀ i ≠ b, v i 1 = v i 0)
    (A : Fin n → ℝ) (hA : ∀ i ≠ b, ∀ t ∈ Icc (0 : ℝ) 1, |v i t - v i 0| ≤ A i) :
    |circleFormIntegral φ u γ| ≤
      Real.sqrt Real.pi * R * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) +
      ρ * |v b 1 - v b 0| + ∑ i ∈ Finset.univ.erase b, 2 * Real.pi * r i * A i := by
  have hc (i : Fin n) := circle_boundary_mem_smooth_region H c r
    (fun i => (hr i).le) hd hin hsub i
  refine abs_le_of_boundary_costs b _ _ _ _ _
    (finite_circle_stokes_area_bound hgreen H γ hγ n c r hr hd hin O hO hsub
      φ hφ hφlip u hu hR hbounded henergy) ?_ ?_
  · rw [circleFormIntegral_constant_weight hO hu φ _ (contDiff_unitCircleParam _ _)
      (hc b) (v b) (hv b) (hproj b) ρ hφb, abs_mul, abs_of_nonneg hρ]
  · intro i hi
    exact circleFormIntegral_unitCircle_zero_period hO hu φ hφ hφlip _ (hr i).le
      (hc i) (v i) (hv i) (hproj i) (hzero i hi) (A i) (hA i hi)
 theorem zero_offset_stokes_bound_of_period
    {I : Type*} (s : Finset I) (r A : I → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i)
    (outer E k : ℝ)
    (hbound : ∀ ε > 0, ∃ ρ > 0, ρ ≤ ε ∧
      |outer| ≤ E + ε + ρ * |k| + ∑ i ∈ s, 2 * Real.pi * (r i + ρ) * (A i + ε)) :
    |outer| ≤ E + ∑ i ∈ s, 2 * Real.pi * r i * A i := by
  let g : ℝ → ℝ := fun ε => E + ε + ε * |k| + ∑ i ∈ s, 2 * Real.pi * (r i + ε) * (A i + ε)
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (E + ∑ i ∈ s, 2 * Real.pi * r i * A i)) := by
    simpa only [g, add_zero, zero_mul] using
      (hg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨ρ, _, hρε, hI⟩ := hbound ε hε
  refine hI.trans ?_
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hρε (abs_nonneg k))
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρε) (by positivity))
      (add_nonneg (hA i hi) hε.le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.OffsetRegions ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem offset_closed_region_subset
    {I : Type*} (H : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    closure (jordanInterior H) \ ⋃ i, ball (c i) (r i + ρ) ⊆
      closure (jordanInterior H) \ ⋃ i, closedBall (c i) (r i) := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro hm
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  apply hz.2
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [mem_ball]
  exact (mem_closedBall.mp hi).trans_lt (by linarith)
 theorem offset_open_region_subset
    {I : Type*} (H : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    jordanInterior H \ ⋃ i, closedBall (c i) (r i + ρ) ⊆
      jordanInterior H \ ⋃ i, closedBall (c i) (r i) := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro hm
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  exact hz.2 (mem_iUnion.mpr ⟨i, closedBall_subset_closedBall (by linarith) hi⟩)
 theorem circle_energy_mono {S T : Set ℂ} (hST : S ⊆ T)
    (u : ℂ → UnitAddCircle) (hE : MemLp (circleFDeriv u) 2 (volume.restrict T)) :
    Real.sqrt (∫ z in S, ‖circleFDeriv u z‖ ^ 2) ≤
      Real.sqrt (∫ z in T, ‖circleFDeriv u z‖ ^ 2) := by
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set (hE.integrable_norm_pow (p := 2) (by norm_num))
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hz => hST hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TerminalCollarOscillation ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem TerminalComponentAssignment.inverse_boundary_neighborhood
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    {i : I} {O : Set Sphere} (hO : IsOpen O)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) ⊆ O) :
    ∃ W : Set Sphere, IsOpen W ∧ connectedComponentIn Vᶜ (a.point i) ⊆ W ∧
      ∀ y ∈ W ∩ V, fi y ∈ O := by
  let B : Set Sphere := {y | y ∈ V ∧ fi y ∉ O}
  refine ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
  · intro y hy hyB
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hyB
    have he := a.inverse_eventually_near_boundary hf hy hlim
      (Eventually.of_forall fun n => (hs n).1) hO hboundary
    obtain ⟨n, hn⟩ := he.exists
    exact (hs n).2 hn
  · intro y hy
    by_contra hn
    exact hy.1 (subset_closure (show y ∈ B from ⟨hy.2, hn⟩))
 theorem exists_open_oscillation_bound
    {X : Type*} [TopologicalSpace X] {K U : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : X → ℝ) (hv : ContinuousOn v U) (A : ℝ)
    (hA : ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ∀ x ∈ O, ∀ y ∈ O, |v x - v y| ≤ A + ε := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne (hv.mono hKU)
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne (hv.mono hKU)
  let O : Set X := U ∩ v ⁻¹' Ioo (v a - ε / 2) (v b + ε / 2)
  have hO : IsOpen O := hv.isOpen_inter_preimage hU isOpen_Ioo
  have hKO : K ⊆ O := by
    intro x hx
    refine ⟨hKU hx, ?_, ?_⟩
    · have hh : v a ≤ v x := hmin hx
      linarith
    · have hh : v x ≤ v b := hmax hx
      linarith
  refine ⟨O, hO, hKO, inter_subset_left, ?_⟩
  intro x hx y hy
  have hba := (abs_le.mp (hA b hb a ha)).2
  exact abs_le.mpr ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
 theorem TerminalComponentAssignment.round_collar_oscillation
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (i : I) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (htarget : ((↑) : ℂ → Sphere) '' closedBall c r ⊆
      connectedComponentIn Vᶜ (a.point i))
    {U : Set Sphere} (hU : IsOpen U)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) ⊆ U)
    (v : Sphere → ℝ) (hv : ContinuousOn v U) (A : ℝ)
    (hA : ∀ x ∈ frontier (jordanInterior (T i)),
      ∀ y ∈ frontier (jordanInterior (T i)), |v (x : Sphere) - v (y : Sphere)| ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closedBall c (r + δ), ∀ y ∈ closedBall c (r + δ),
      (x : Sphere) ∈ V → (y : Sphere) ∈ V →
      |v (fi (x : Sphere)) - v (fi (y : Sphere))| ≤ A + ε := by
  let K := ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i))
  have hK : IsCompact K :=
    ((isCompact_closure_jordanInterior (T i)).of_isClosed_subset
      isClosed_frontier frontier_subset_closure).image OnePoint.continuous_coe
  have hne : K.Nonempty := (isConnected_frontier_jordanInterior (T i)).nonempty.image _
  obtain ⟨O, hO, hKO, _, hosc⟩ := exists_open_oscillation_bound hK hne hU hboundary v hv A
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hA x hx y hy) hε
  obtain ⟨W, hW, hcomp, hmap⟩ := a.inverse_boundary_neighborhood hf hO hKO
  have hin : closedBall c r ⊆ ((↑) : ℂ → Sphere) ⁻¹' W :=
    fun x hx => hcomp (htarget ⟨x, hx, rfl⟩)
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open
    (hW.preimage OnePoint.continuous_coe) hin
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxV hyV
  have hxW : (x : Sphere) ∈ W := hδsub (by
    simpa only [cthickening_closedBall hδ.le hr, add_comm δ] using hx)
  have hyW : (y : Sphere) ∈ W := hδsub (by
    simpa only [cthickening_closedBall hδ.le hr, add_comm δ] using hy)
  exact hosc _ (hmap _ ⟨hxW, hxV⟩) _ (hmap _ ⟨hyW, hyV⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundCollarLifts ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem unitCircleParam_one_eq_zero (c : ℂ) (r : ℝ) :
    unitCircleParam c r 1 = unitCircleParam c r 0 := by
  simpa only [unitCircleParam, mul_one, mul_zero, zero_add] using (periodic_circleMap c r) 0
 theorem unitCircleParam_mem_round_exterior
    {I : Type*} (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i + ρ)))
    (i : I) (t : ℝ) : unitCircleParam (c i) (r i + ρ) t ∉ ⋃ j, closedBall (c j) (r j) := by
  have hs : unitCircleParam (c i) (r i + ρ) t ∈ sphere (c i) (r i + ρ) :=
    circleMap_mem_sphere _ (by linarith [hr i]) _
  rintro hm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  by_cases hij : i = j
  · subst j
    have he := mem_sphere.mp hs
    have hl := mem_closedBall.mp hj
    linarith
  · exact Set.disjoint_left.mp (hd hij) (sphere_subset_closedBall hs)
      (closedBall_subset_closedBall (by linarith : r j ≤ r j + ρ) hj)
 theorem TerminalComponentAssignment.round_collar_mapsTo
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (i : I) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (htarget : ((↑) : ℂ → Sphere) '' closedBall c r ⊆
      connectedComponentIn Vᶜ (a.point i))
    {U : Set Sphere} (hU : IsOpen U)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) ⊆ U) :
    ∃ δ > 0, ∀ x ∈ closedBall c (r + δ), (x : Sphere) ∈ V → fi (x : Sphere) ∈ U := by
  obtain ⟨W, hW, hcomp, hmap⟩ := a.inverse_boundary_neighborhood hf hU hboundary
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open
    (hW.preimage OnePoint.continuous_coe) (fun x hx => hcomp (htarget ⟨x, hx, rfl⟩))
  refine ⟨δ, hδ, fun x hx hxV => hmap x ?_⟩
  exact ⟨hδsub (by simpa only [cthickening_closedBall hδ.le hr, add_comm δ] using hx), hxV⟩
 public def roundCollarRealLift (fi : Sphere → Sphere) (v : Sphere → ℝ)
    (c : ℂ) (r : ℝ) (t : ℝ) : ℝ := v (fi (unitCircleParam c r t : Sphere))
 theorem TerminalComponentAssignment.exists_round_collar_lifts
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (i : I) (htarget : ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    {U : Set Sphere} (hU : IsOpen U)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) ⊆ U)
    (v : Sphere → ℝ) (hv : ContinuousOn v U) (w : Sphere → UnitAddCircle)
    (hproj : ∀ x ∈ U, (v x : UnitAddCircle) = w x)
    (A : ℝ) (hA : ∀ x ∈ frontier (jordanInterior (T i)),
      ∀ y ∈ frontier (jordanInterior (T i)), |v (x : Sphere) - v (y : Sphere)| ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ ∈ Ioc (0 : ℝ) δ,
      Continuous (roundCollarRealLift fi v (c i) (r i + ρ)) ∧
      (∀ t, (roundCollarRealLift fi v (c i) (r i + ρ) t : UnitAddCircle) =
        w (fi (unitCircleParam (c i) (r i + ρ) t : Sphere))) ∧
      roundCollarRealLift fi v (c i) (r i + ρ) 1 = roundCollarRealLift fi v (c i) (r i + ρ) 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |roundCollarRealLift fi v (c i) (r i + ρ) t -
        roundCollarRealLift fi v (c i) (r i + ρ) 0| ≤ A + ε := by
  obtain ⟨δU, hδU, hmap⟩ := a.round_collar_mapsTo hf i (c i) (hr i) htarget hU hboundary
  obtain ⟨δA, hδA, hosc⟩ := a.round_collar_oscillation hf i (c i) (hr i) htarget
    hU hboundary v hv A hA hε
  obtain ⟨δG, hδG, hgeom⟩ := exists_common_round_hole_offset c r hr hd isOpen_univ
    (fun _ => subset_univ _)
  refine ⟨min δU (min δA δG), lt_min hδU (lt_min hδA hδG), ?_⟩
  intro ρ hρ
  have hρU : ρ ≤ δU := hρ.2.trans (min_le_left _ _)
  have hρA : ρ ≤ δA := hρ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρG : ρ ≤ δG := hρ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdisj := (hgeom ρ ⟨hρ.1, hρG⟩).2
  have hV (t : ℝ) : (unitCircleParam (c i) (r i + ρ) t : Sphere) ∈ V := by
    change unitCircleParam (c i) (r i + ρ) t ∈ ((↑) : ℂ → Sphere) ⁻¹' V
    rw [hext]
    exact unitCircleParam_mem_round_exterior c r hr hρ.1 hdisj i t
  have hc (t : ℝ) : unitCircleParam (c i) (r i + ρ) t ∈ closedBall (c i) (r i + ρ) :=
    sphere_subset_closedBall (circleMap_mem_sphere _ (by linarith [hr i, hρ.1]) _)
  have hsource (t : ℝ) : fi (unitCircleParam (c i) (r i + ρ) t : Sphere) ∈ U :=
    hmap _ (closedBall_subset_closedBall (add_le_add le_rfl hρU) (hc t)) (hV t)
  refine ⟨?_, fun t => hproj _ (hsource t), ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hcurve : Continuous (fun s : ℝ => (unitCircleParam (c i) (r i + ρ) s : Sphere)) :=
      OnePoint.continuous_coe.comp (contDiff_unitCircleParam _ _).continuous
    have hfic : ContinuousAt fi (unitCircleParam (c i) (r i + ρ) t : Sphere) :=
      (hf.smooth_inv _ (hV t)).1
    have hic : ContinuousAt (fun s : ℝ => fi (unitCircleParam (c i) (r i + ρ) s : Sphere)) t :=
      hfic.comp (f := fun s : ℝ => (unitCircleParam (c i) (r i + ρ) s : Sphere)) hcurve.continuousAt
    exact (hv.continuousAt (hU.mem_nhds (hsource t))).comp
      (f := fun s : ℝ => fi (unitCircleParam (c i) (r i + ρ) s : Sphere)) hic
  · unfold roundCollarRealLift
    rw [unitCircleParam_one_eq_zero]
  · intro t _
    exact hosc _ (closedBall_subset_closedBall (add_le_add le_rfl hρA) (hc t))
      _ (closedBall_subset_closedBall (add_le_add le_rfl hρA) (hc 0)) (hV t) (hV 0)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundCollarPeriod ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem continuous_unitCircleParam_family (c : ℂ) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ => unitCircleParam c (r + p.1) p.2) := by
  unfold unitCircleParam circleMap
  fun_prop
 theorem exists_constant_period_round_collars
    {O : Set ℂ} {u : ℂ → UnitAddCircle} (hu : ContinuousOn u O)
    (c : ℂ) (r : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ ρ ∈ Ioo (0 : ℝ) δ, ∀ t, unitCircleParam c (r + ρ) t ∈ O) :
    ∃ (v : ℝ → ℝ → ℝ) (k : ℝ), ∀ ρ ∈ Ioo (0 : ℝ) δ,
      Continuous (v ρ) ∧
      (∀ t, (v ρ t : UnitAddCircle) = u (unitCircleParam c (r + ρ) t)) ∧
      v ρ 1 - v ρ 0 = k := by
  let D : Set (ℝ × ℝ) := Ioo 0 δ ×ˢ univ
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hmid : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  let : ContractibleSpace D :=
    ((convex_Ioo (0 : ℝ) δ).prod convex_univ).contractibleSpace ⟨(δ / 2, 0), hmid, mem_univ _⟩
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let F : ℝ × ℝ → UnitAddCircle := fun p => u (unitCircleParam c (r + p.1) p.2)
  have hF : ContinuousOn F D := hu.comp (continuous_unitCircleParam_family c r).continuousOn
    (fun p hp => hc p.1 hp.1 p.2)
  obtain ⟨v, hv, _, hp⟩ := exists_continuous_circle_lift F hF
    (show (δ / 2, 0) ∈ D from ⟨hmid, mem_univ _⟩)
    (circleRepresentative (F (δ / 2, 0))) (coe_circleRepresentative _)
  let A := Ioo (0 : ℝ) δ
  let : PreconnectedSpace A := Subtype.preconnectedSpace (convex_Ioo (0 : ℝ) δ).isPreconnected
  let v₀ : A → ℝ := fun ρ => v (ρ, 0)
  let v₁ : A → ℝ := fun ρ => v (ρ, 1)
  have hv₀ : Continuous v₀ := hv.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun ρ => ⟨ρ.property, mem_univ _⟩)
  have hv₁ : Continuous v₁ := hv.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun ρ => ⟨ρ.property, mem_univ _⟩)
  have hperiod := isLocallyConstant_real_lift_difference hv₁ hv₀ (fun ρ => by
    rw [hp (ρ, 1) ⟨ρ.property, mem_univ _⟩, hp (ρ, 0) ⟨ρ.property, mem_univ _⟩]
    exact congrArg u (unitCircleParam_one_eq_zero c (r + ρ)))
  refine ⟨fun ρ t => v (ρ, t), v₁ ⟨δ / 2, hmid⟩ - v₀ ⟨δ / 2, hmid⟩, ?_⟩
  intro ρ hρ
  refine ⟨hv.comp_continuous (continuous_const.prodMk continuous_id)
    (fun t => ⟨hρ, mem_univ t⟩), fun t => hp (ρ, t) ⟨hρ, mem_univ _⟩, ?_⟩
  exact hperiod.apply_eq_of_preconnectedSpace ⟨ρ, hρ⟩ ⟨δ / 2, hmid⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AnnulusStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem finite_annulus_stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, closedBall (c i) (r i)) ⊆ O)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i))))
    (b : Fin n) (A : Fin n → ℝ) (hA : ∀ i ≠ b, 0 ≤ A i)
    (hcollars : ∀ ε > 0, ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ,
      ∃ v : Fin n → ℝ → ℝ, ∀ i ≠ b,
        Continuous (v i) ∧
        (∀ t, (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i + ρ) t)) ∧
        v i 1 = v i 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |v i t - v i 0| ≤ A i + ε) :
    |circleFormIntegral (fun z => infDist z (closedBall (c b) (r b))) u γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) +
      ∑ i ∈ Finset.univ.erase b, 2 * Real.pi * r i * A i := by
  classical
  obtain ⟨δG, hδG, hgeom⟩ := exists_common_round_hole_offset c r hr hd
    (jordanInterior_isOpen H) hin
  have hcircle (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) δG) (i : Fin n) (t : ℝ) :
      unitCircleParam (c i) (r i + ρ) t ∈ O := by
    obtain ⟨hinside, hdisj⟩ := hgeom ρ ⟨hρ.1, hρ.2.le⟩
    exact circle_boundary_mem_smooth_region H c (fun j => r j + ρ)
      (fun j => by linarith [hr j, hρ.1]) hdisj hinside
      ((offset_closed_region_subset H c r hρ.1).trans hsub) i t
  obtain ⟨vB, k, hB⟩ := exists_constant_period_round_collars hu.continuousOn (c b) (r b) hδG
    (fun ρ hρ => hcircle ρ hρ b)
  apply zero_offset_stokes_bound_of_period (Finset.univ.erase b) r A
    (fun i hi => hA i (Finset.mem_erase.mp hi).1) _ _ k
  intro ε hε
  obtain ⟨δC, hδC, hC⟩ := hcollars ε hε
  let ρ := min (ε / 2) (min (δG / 2) (δC / 2))
  have hρ : 0 < ρ := lt_min (half_pos hε) (lt_min (half_pos hδG) (half_pos hδC))
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hρG : ρ < δG :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδG)
  have hρC : ρ < δC :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδC)
  obtain ⟨v₀, hv₀⟩ := hC ρ ⟨hρ, hρC⟩
  let v : Fin n → ℝ → ℝ := fun i => if i = b then vB ρ else v₀ i
  have hv (i : Fin n) : Continuous (v i) := by
    by_cases hi : i = b
    · subst i
      simpa only [v, if_pos rfl] using (hB ρ ⟨hρ, hρG⟩).1
    · simpa only [v, if_neg hi] using (hv₀ i hi).1
  have hvp (i : Fin n) (t : ℝ) :
      (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i + ρ) t) := by
    by_cases hi : i = b
    · subst i
      simpa only [v, if_pos rfl] using (hB ρ ⟨hρ, hρG⟩).2.1 t
    · simpa only [v, if_neg hi] using (hv₀ i hi).2.1 t
  have hvzero (i : Fin n) (hi : i ≠ b) : v i 1 = v i 0 := by
    simpa only [v, if_neg hi] using (hv₀ i hi).2.2.1
  have hvosc (i : Fin n) (hi : i ≠ b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |v i t - v i 0| ≤ (fun j => A j + ε) i := by
    simpa only [v, if_neg hi] using (hv₀ i hi).2.2.2 t ht
  have hvb : v b 1 - v b 0 = k := by
    simpa only [v, if_pos rfl] using (hB ρ ⟨hρ, hρG⟩).2.2
  let Oρ := O ∩ (closedBall (c b) (r b))ᶜ
  have hOρ : IsOpen Oρ := hO.inter isClosed_closedBall.isOpen_compl
  have hsubρ : closure (jordanInterior H) \ ⋃ i, ball (c i) (r i + ρ) ⊆ Oρ := by
    intro z hz
    have hbase := offset_closed_region_subset H c r hρ hz
    exact ⟨hsub hbase, fun hm => hbase.2 (mem_iUnion.mpr ⟨b, hm⟩)⟩
  have hregion := offset_open_region_subset H c r hρ.le
  have henergyρ : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i + ρ))) :=
    MemLp.mono_measure (Measure.restrict_mono hregion le_rfl) henergy
  obtain ⟨hinside, hdisj⟩ := hgeom ρ ⟨hρ, hρG.le⟩
  have he := finite_offset_stokes_bound_with_period hgreen H γ hγ n c (fun i => r i + ρ)
    (fun i => by linarith [hr i]) hdisj hinside Oρ hOρ hsubρ
    (fun z => infDist z (closedBall (c b) (r b)))
    ((contDiffOn_infDist_closedBall (c b) (hr b)).mono inter_subset_right)
    (lipschitz_infDist_pt _) u (fun z hz => hu z hz.1) hL
    (fun z hz => hbounded hz.1) henergyρ b ρ hρ.le v hv hvp
    (fun t _ => infDist_closedBall_unitCircle_offset (c b) (hr b) hρ t) hvzero
    (fun i => A i + ε) hvosc
  rw [hvb] at he
  have hE := mul_le_mul_of_nonneg_left (circle_energy_mono hregion u henergy)
    (mul_nonneg (Real.sqrt_nonneg Real.pi) hL)
  refine ⟨ρ, hρ, hρε, ?_⟩
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SimultaneousRoundCollars ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_common_positive_bound {I : Type*} [Fintype I]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ > 0, ∀ i, δ ≤ d i := by
  classical
  let S : Finset ℝ := insert 1 (Finset.univ.image d)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · have hm := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]; exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      rw [← hi]
      exact hd i
  · intro i
    exact Finset.min'_le S (d i)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
 theorem TerminalComponentAssignment.simultaneous_round_collar_lifts
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (b : I) (U : I → Set Sphere) (v : I → Sphere → ℝ) (w : Sphere → UnitAddCircle)
    (hU : ∀ i ≠ b, IsOpen (U i))
    (hboundary : ∀ i ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) ⊆ U i)
    (hv : ∀ i ≠ b, ContinuousOn (v i) (U i))
    (hproj : ∀ i ≠ b, ∀ x ∈ U i, (v i x : UnitAddCircle) = w x)
    (A : I → ℝ) (hA : ∀ i ≠ b, ∀ x ∈ frontier (jordanInterior (T i)),
      ∀ y ∈ frontier (jordanInterior (T i)), |v i (x : Sphere) - v i (y : Sphere)| ≤ A i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, ∃ q : I → ℝ → ℝ, ∀ i ≠ b,
      Continuous (q i) ∧
      (∀ t, (q i t : UnitAddCircle) = w (fi (unitCircleParam (c i) (r i + ρ) t : Sphere))) ∧
      q i 1 = q i 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q i t - q i 0| ≤ A i + ε := by
  classical
  have hex (i : I) : ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, i ≠ b →
      Continuous (roundCollarRealLift fi (v i) (c i) (r i + ρ)) ∧
      (∀ t, (roundCollarRealLift fi (v i) (c i) (r i + ρ) t : UnitAddCircle) =
        w (fi (unitCircleParam (c i) (r i + ρ) t : Sphere))) ∧
      roundCollarRealLift fi (v i) (c i) (r i + ρ) 1 = roundCollarRealLift fi (v i) (c i) (r i + ρ) 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |roundCollarRealLift fi (v i) (c i) (r i + ρ) t -
        roundCollarRealLift fi (v i) (c i) (r i + ρ) 0| ≤ A i + ε := by
    by_cases hi : i = b
    · exact ⟨1, zero_lt_one, fun _ _ hne => (hne hi).elim⟩
    · obtain ⟨δ, hδ, hvδ⟩ := a.exists_round_collar_lifts hf c r hr hd hext i (htarget i)
        (hU i hi) (hboundary i hi) (v i) (hv i hi) w (hproj i hi) (A i) (hA i hi) hε
      exact ⟨δ, hδ, fun ρ hρ _ => hvδ ρ ⟨hρ.1, hρ.2.le⟩⟩
  choose d hdpos hvalid using hex
  obtain ⟨δ, hδ, hδle⟩ := exists_common_positive_bound d hdpos
  refine ⟨δ, hδ, ?_⟩
  intro ρ hρ
  exact ⟨fun i => roundCollarRealLift fi (v i) (c i) (r i + ρ),
    fun i hi => hvalid i ρ ⟨hρ.1, hρ.2.trans_le (hδle i)⟩ hi⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AssignedStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem assigned_model_stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (n : ℕ) (κ : Fin n → I) (hκ : Injective κ) (b : Fin n)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j))) ⊆ O)
    (w : Sphere → UnitAddCircle)
    (hu : SmoothCircleOn (fun z : ℂ => w (fi (z : Sphere))) O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => w (fi (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)))))
    (U : Fin n → Set Sphere) (v : Fin n → Sphere → ℝ)
    (hU : ∀ j ≠ b, IsOpen (U j))
    (hboundary : ∀ j ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T (κ j))) ⊆ U j)
    (hv : ∀ j ≠ b, ContinuousOn (v j) (U j))
    (hproj : ∀ j ≠ b, ∀ x ∈ U j, (v j x : UnitAddCircle) = w x)
    (A : Fin n → ℝ) (hA : ∀ j ≠ b, ∀ x ∈ frontier (jordanInterior (T (κ j))),
      ∀ y ∈ frontier (jordanInterior (T (κ j))), |v j (x : Sphere) - v j (y : Sphere)| ≤ A j) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => w (fi (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => w (fi (z : Sphere))) z‖ ^ 2) +
      ∑ j ∈ Finset.univ.erase b, 2 * Real.pi * r (κ j) * A j := by
  classical
  apply finite_annulus_stokes_bound hgreen H γ hγ n (c ∘ κ) (r ∘ κ) (fun j => hr (κ j))
    (fun j k hjk => hd (fun he => hjk (hκ he))) hin O hO hsub _ hu hL hbounded henergy b A
  · intro j hj
    obtain ⟨x, hx⟩ := (isConnected_frontier_jordanInterior (T (κ j))).nonempty
    simpa only [sub_self, abs_zero] using hA j hj x hx x hx
  · intro ε hε
    have hex (j : Fin n) : ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, j ≠ b →
        Continuous (roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ)) ∧
        (∀ t, (roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) t : UnitAddCircle) =
          w (fi (unitCircleParam (c (κ j)) (r (κ j) + ρ) t : Sphere))) ∧
        roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) 1 =
          roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) t -
          roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) 0| ≤ A j + ε := by
      by_cases hj : j = b
      · exact ⟨1, zero_lt_one, fun _ _ hne => (hne hj).elim⟩
      · obtain ⟨δ, hδ, hvalid⟩ := a.exists_round_collar_lifts hf c r hr hd hext (κ j) (htarget (κ j))
          (hU j hj) (hboundary j hj) (v j) (hv j hj) w (hproj j hj) (A j) (hA j hj) hε
        exact ⟨δ, hδ, fun ρ hρ _ => hvalid ρ ⟨hρ.1, hρ.2.le⟩⟩
    choose d hdpos hvalid using hex
    obtain ⟨δ, hδ, hδle⟩ := exists_common_positive_bound d hdpos
    refine ⟨δ, hδ, ?_⟩
    intro ρ hρ
    exact ⟨fun j => roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ),
      fun j hj => hvalid j ρ ⟨hρ.1, hρ.2.trans_le (hδle j)⟩ hj⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.StokesBudget ===
section
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
 theorem circle_stokes_bound_of_excess
    {I S : Type*} [Fintype I] (label : I → S) (hinj : Injective label)
    (band : S → ℝ) (hband : Summable (fun s => band s ^ 2))
    (r A : I → ℝ) (hA : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ band (label i))
    {L e η outer : ℝ} (hL : 0 ≤ L)
    (hr : ∑ i, r i ^ 2 ≤ L ^ 2)
    (hexcess : Real.sqrt (∑ i, max (A i - band (label i)) 0 ^ 2) ≤ η)
    (hstokes : |outer| ≤ Real.sqrt Real.pi * L * e +
      ∑ i, 2 * Real.pi * r i * A i) :
    |outer| ≤ Real.sqrt Real.pi * L * e +
      2 * Real.pi * L * (Real.sqrt (∑' s, band s ^ 2) + η) := by
  classical
  have hnorm := sqrt_sum_sq_le_of_excess_budget A (band ∘ label) hA hb
    (finite_label_band_norm_le label hinj band hband) hexcess
  have hcost := circle_costs_le_square_norm Finset.univ r A hL hr
  exact hstokes.trans (add_le_add le_rfl (hcost.trans
    (mul_le_mul_of_nonneg_left hnorm (by positivity))))
 theorem stokes_limsup_of_vanishing_errors
    (outer εE εA : ℕ → ℝ) {L E B : ℝ}
    (hεE : Tendsto εE atTop (𝓝 0)) (hεA : Tendsto εA atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, |outer n| ≤
      Real.sqrt Real.pi * L * (E + εE n) + 2 * Real.pi * L * (B + εA n)) :
    limsup (fun n => |outer n|) atTop ≤ Real.sqrt Real.pi * L * E + 2 * Real.pi * L * B := by
  have ht : Tendsto (fun n => Real.sqrt Real.pi * L * (E + εE n) +
      2 * Real.pi * L * (B + εA n)) atTop
      (𝓝 (Real.sqrt Real.pi * L * E + 2 * Real.pi * L * B)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hεE)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hεA))
  exact (limsup_le_limsup hbound
    (isCoboundedUnder_le_of_le atTop (fun n => abs_nonneg (outer n)))
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DistinguishedStokesBudget ===
section
open Set Function
open scoped BigOperators
noncomputable section
namespace CircleDomainRigidity
 theorem sum_off_distinguished {I : Type*} [Fintype I] [DecidableEq I]
    (b : I) (f : I → ℝ) :
    (∑ i : {i : I // i ≠ b}, f i) = ∑ i ∈ Finset.univ.erase b, f i :=
  (Finset.sum_subtype (Finset.univ.erase b) (by simp) f).symm
 theorem sum_off_distinguished_le {I : Type*} [Fintype I] [DecidableEq I]
    (b : I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : {i : I // i ≠ b}, f i) ≤ ∑ i, f i := by
  rw [sum_off_distinguished]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun i _ _ => hf i)
 theorem circle_stokes_bound_off_distinguished
    {I S : Type*} [Fintype I] [DecidableEq I] (label : I → S) (hinj : Injective label) (b : I)
    (band : S → ℝ) (hband : Summable (fun s => band s ^ 2))
    (r A : I → ℝ) (hA : ∀ i ≠ b, 0 ≤ A i) (hb : ∀ s, 0 ≤ band s)
    {L e η outer : ℝ} (hL : 0 ≤ L)
    (hr : ∑ i, r i ^ 2 ≤ L ^ 2)
    (hexcess : Real.sqrt (∑ i, max (A i - band (label i)) 0 ^ 2) ≤ η)
    (hstokes : |outer| ≤ Real.sqrt Real.pi * L * e +
      ∑ i ∈ Finset.univ.erase b, 2 * Real.pi * r i * A i) :
    |outer| ≤ Real.sqrt Real.pi * L * e +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ label b}, band s ^ 2) + η) := by
  classical
  let label' : {i : I // i ≠ b} → {s : S // s ≠ label b} :=
    fun i => ⟨label i, fun h => i.property (hinj h)⟩
  have hi : Injective label' := by
    intro i j h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  have hr' : (∑ i : {i : I // i ≠ b}, r i ^ 2) ≤ L ^ 2 :=
    (sum_off_distinguished_le b (fun i => r i ^ 2) (fun i => sq_nonneg _)).trans hr
  have he' : Real.sqrt (∑ i : {i : I // i ≠ b}, max (A i - band (label i)) 0 ^ 2) ≤ η :=
    (Real.sqrt_le_sqrt (sum_off_distinguished_le b _ (fun i => sq_nonneg _))).trans hexcess
  have hs' : |outer| ≤ Real.sqrt Real.pi * L * e +
      ∑ i : {i : I // i ≠ b}, 2 * Real.pi * r i * A i := by
    rwa [sum_off_distinguished b (fun i => 2 * Real.pi * r i * A i)]
  exact circle_stokes_bound_of_excess label' hi (fun s => band s)
    (hband.subtype _) (fun i => r i) (fun i => A i)
    (fun i => hA i i.property) (fun i => hb _) hL hr' he' hs'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.AssignedStokesBudget ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem assigned_model_stokes_band_bound
    (hgreen : FiniteCircleGreenFormula)
    {I S : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (n : ℕ) (κ : Fin n → I) (hκ : Injective κ) (b : Fin n)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j))) ⊆ O)
    (w : Sphere → UnitAddCircle)
    (hu : SmoothCircleOn (fun z : ℂ => w (fi (z : Sphere))) O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => w (fi (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)))))
    (U : Fin n → Set Sphere) (v : Fin n → Sphere → ℝ)
    (hU : ∀ j ≠ b, IsOpen (U j))
    (hboundary : ∀ j ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T (κ j))) ⊆ U j)
    (hv : ∀ j ≠ b, ContinuousOn (v j) (U j))
    (hproj : ∀ j ≠ b, ∀ x ∈ U j, (v j x : UnitAddCircle) = w x)
    (A : Fin n → ℝ) (hA : ∀ j ≠ b, ∀ x ∈ frontier (jordanInterior (T (κ j))),
      ∀ y ∈ frontier (jordanInterior (T (κ j))), |v j (x : Sphere) - v j (y : Sphere)| ≤ A j)
    (label : I → S) (hlabel : Injective label)
    (band : S → ℝ) (hband : Summable (fun s => band s ^ 2)) (hb : ∀ s, 0 ≤ band s)
    {η : ℝ} (hexcess : Real.sqrt
      (∑ j, max (A j - band (label (κ j))) 0 ^ 2) ≤ η) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => w (fi (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => w (fi (z : Sphere))) z‖ ^ 2) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ label (κ b)}, band s ^ 2) + η) := by
  classical
  have hnonneg (j : Fin n) (hj : j ≠ b) : 0 ≤ A j := by
    obtain ⟨x, hx⟩ := (isConnected_frontier_jordanInterior (T (κ j))).nonempty
    simpa only [sub_self, abs_zero] using hA j hj x hx x hx
  have hradius : (∑ j, r (κ j) ^ 2) ≤ L ^ 2 :=
    sum_radii_sq_le_of_disjoint_closed_disks (c ∘ κ) (r ∘ κ)
      (fun j => hr (κ j)) hL (fun j k hjk => hd (fun h => hjk (hκ h)))
      (fun j => (hin j).trans hbounded)
  exact circle_stokes_bound_off_distinguished (label ∘ κ) (hlabel.comp hκ) b band hband
    (r ∘ κ) A hnonneg hb hL hradius hexcess
    (assigned_model_stokes_bound hgreen a hf c r hr hd hext htarget n κ hκ b H γ hγ
      hin O hO hsub w hu hL hbounded henergy U v hU hboundary hv hproj A hA)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NonsingularStokesBudget ===
section
open Set Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem assigned_model_stokes_nonsingular_bound
    (hgreen : FiniteCircleGreenFormula)
    {I S : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (n : ℕ) (κ : Fin n → I) (hκ : Injective κ) (b : Fin n)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j))) ⊆ O)
    (w : Sphere → UnitAddCircle)
    (hu : SmoothCircleOn (fun z : ℂ => w (fi (z : Sphere))) O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => w (fi (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)))))
    (U : Fin n → Set Sphere) (v : Fin n → Sphere → ℝ)
    (hU : ∀ j ≠ b, IsOpen (U j))
    (hboundary : ∀ j ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T (κ j))) ⊆ U j)
    (hv : ∀ j ≠ b, ContinuousOn (v j) (U j))
    (hproj : ∀ j ≠ b, ∀ x ∈ U j, (v j x : UnitAddCircle) = w x)
    (A : Fin n → ℝ) (hA : ∀ j ≠ b, ∀ x ∈ frontier (jordanInterior (T (κ j))),
      ∀ y ∈ frontier (jordanInterior (T (κ j))), |v j (x : Sphere) - v j (y : Sphere)| ≤ A j)
    (label : I → S) (hlabel : Injective label)
    (band : S → ℝ) (hband : Summable (fun s => band s ^ 2)) (hb : ∀ s, 0 ≤ band s)
    {η : ℝ} (hexcess : Real.sqrt
      (∑ j : {j : Fin n // j ≠ b}, max (A j - band (label (κ j))) 0 ^ 2) ≤ η) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => w (fi (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => w (fi (z : Sphere))) z‖ ^ 2) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ label (κ b)}, band s ^ 2) + η) := by
  classical
  let A' (j : Fin n) := if j = b then band (label (κ j)) else A j
  have hAe (j : Fin n) (hj : j ≠ b) : A' j = A j := if_neg hj
  have heq : (∑ j, max (A' j - band (label (κ j))) 0 ^ 2) =
      ∑ j : {j : Fin n // j ≠ b}, max (A j - band (label (κ j))) 0 ^ 2 := by
    rw [sum_off_distinguished b (fun j : Fin n => max (A j - band (label (κ j))) 0 ^ 2)]
    calc
      _ = ∑ j ∈ Finset.univ.erase b, max (A' j - band (label (κ j))) 0 ^ 2 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
        simp only [A', if_pos rfl, sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      _ = _ := Finset.sum_congr rfl (fun j hj => by rw [hAe j (Finset.mem_erase.mp hj).1])
  apply assigned_model_stokes_band_bound hgreen a hf c r hr hd hext htarget n κ hκ b H γ hγ
    hin O hO hsub w hu hL hbounded henergy U v hU hboundary hv hproj A'
    (fun j hj => by simpa only [hAe j hj] using hA j hj) label hlabel band hband hb
  simpa only [heq] using hexcess
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStageTerminalLifts ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_sphere_terminal_lift
    (H : ℂ ≃ₜ ℂ) (F : (ℝ × ℝ) → UnitAddCircle) (w : (ℝ × ℝ) → ℝ)
    (E : Set (ℝ × ℝ)) (hE : IsOpen E)
    (hHE : frontier (realJordanInterior H) ⊆ E)
    (hw : ContDiffOn ℝ ∞ w E)
    (hproj : ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior H)), (w x : UnitAddCircle) = F x) :
    ∃ V : Set Sphere, IsOpen V ∧
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ V ∧
      ContinuousOn (sphereRealFunction w) V ∧
      (∀ x ∈ V, ((sphereRealFunction w x : ℝ) : UnitAddCircle) = sphereRealFunction F x) ∧
      ∀ x ∈ frontier (jordanInterior H), ∀ y ∈ frontier (jordanInterior H),
        |sphereRealFunction w (x : Sphere) - sphereRealFunction w (y : Sphere)| ≤
          Metric.diam (w '' frontier (realJordanInterior H)) := by
  obtain ⟨P, hP, hHP, hPeq⟩ := mem_nhdsSet_iff_exists.mp (sphere_branch_of_real_branch hproj)
  let V := ((↑) : ℂ → Sphere) '' (Complex.equivRealProdCLM ⁻¹' E) ∩ P
  have hVE : IsOpen V :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hE.preimage Complex.equivRealProdCLM.continuous)).inter hP
  have hHV : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hHE (by rw [frontier_realJordanInterior]; exact mem_image_of_mem _ hz), rfl⟩,
      hHP (mem_image_of_mem _ hz)⟩
  refine ⟨V, hVE, hHV, ?_, fun _ hx => hPeq hx.2, ?_⟩
  · rintro p ⟨⟨z, hz, rfl⟩, _⟩
    exact (continuousAt_sphereRealFunction (hw.continuousOn.continuousAt (hE.mem_nhds hz))).continuousWithinAt
  · intro x hx y hy
    have hxf : Complex.equivRealProdCLM x ∈ frontier (realJordanInterior H) := by
      rw [frontier_realJordanInterior]
      exact mem_image_of_mem _ hx
    have hyf : Complex.equivRealProdCLM y ∈ frontier (realJordanInterior H) := by
      rw [frontier_realJordanInterior]
      exact mem_image_of_mem _ hy
    have hb : Bornology.IsBounded (w '' frontier (realJordanInterior H)) :=
      ((realJordanInterior_geometry H).2.1.image_of_continuousOn (hw.continuousOn.mono hHE)).isBounded
    simpa only [sphereRealFunction, finiteCoord_coe, Real.dist_eq] using
      Metric.dist_le_diam_of_mem hb (mem_image_of_mem w hxf) (mem_image_of_mem w hyf)
theorem MaskedCoordinateStage.nonsingular_terminal_lift
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n) (s : T.indices)
    (hs : σ s ∈ (C l).mask) (hne : σ s ≠ σ (C l).singular) :
    ∃ V : Set Sphere, IsOpen V ∧
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T.terminals.H s)) ⊆ V ∧
      ContinuousOn (sphereRealFunction (T.terminal_branch s l)) V ∧
      (∀ x ∈ V, ((sphereRealFunction (T.terminal_branch s l) x : ℝ) : UnitAddCircle) =
        sphereRealFunction (T.model.functions l) x) ∧
      ∀ x ∈ frontier (jordanInterior (T.terminals.H s)),
        ∀ y ∈ frontier (jordanInterior (T.terminals.H s)),
          |sphereRealFunction (T.terminal_branch s l) (x : Sphere) -
            sphereRealFunction (T.terminal_branch s l) (y : Sphere)| ≤
              Metric.diam (T.terminal_branch s l '' frontier (realJordanInterior (T.terminals.H s))) :=
  exists_sphere_terminal_lift (T.terminals.H s) (T.model.functions l) (T.terminal_branch s l)
    (T.terminal_domain s) (T.terminal_open s) (T.terminal_frontier s)
    (T.terminal_lift l s hs hne).1 (T.terminal_lift l s hs hne).2
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStageStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (hσ : Injective σ) (l : Fin n)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain)
    (c : T.indices → ℂ) (r : T.indices → ℝ) (hr : ∀ s, 0 ≤ r s)
    (hd : Pairwise (Disjoint on fun s => closedBall (c s) (r s)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ s, closedBall (c s) (r s))ᶜ)
    (htarget : ∀ s, ((↑) : ℂ → Sphere) '' closedBall (c s) (r s) ⊆
      connectedComponentIn T.model.domainᶜ (a.point s))
    (m : ℕ) (κ : Fin m → T.indices) (hκ : Injective κ) (b : Fin m)
    (hsing : (κ b : S) = (C l).singular) (hmask : ∀ j, σ (κ j) ∈ (C l).mask)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (W : Set ℂ) (hW : IsOpen W)
    (hsub : closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆ W)
    (hsmooth : SmoothCircleOn (fun z : ℂ => sphereRealFunction (T.model.functions l)
      (T.model.inverse (z : Sphere))) W)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => sphereRealFunction (T.model.functions l)
      (T.model.inverse (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j))))) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => sphereRealFunction (T.model.functions l)
            (T.model.inverse (z : Sphere))) z‖ ^ 2) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ (C l).singular},
          ((C l).upper s - (C l).lower s) ^ 2) + ε) := by
  classical
  let : Fintype T.indices := T.indices_finite.fintype
  have hne (j : Fin m) (hj : j ≠ b) : σ (κ j) ≠ σ (C l).singular := by
    intro he
    apply hj
    apply hκ
    apply Subtype.ext
    exact (hσ he).trans hsing.symm
  choose V hV hboundary hcont hproj hosc using
    (fun j : {j : Fin m // j ≠ b} => T.nonsingular_terminal_lift l (κ j) (hmask j) (hne j j.property))
  let V' (j : Fin m) := if h : j ≠ b then V ⟨j, h⟩ else univ
  let A (j : Fin m) := Metric.diam
    (T.terminal_branch (κ j) l '' frontier (realJordanInterior (T.terminals.H (κ j))))
  let P := {s : T.indices // σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular}
  let label : {j : Fin m // j ≠ b} → P := fun j => ⟨κ j, hmask j, hne j j.property⟩
  have hlabel : Injective label := by
    intro i j he
    apply Subtype.ext
    exact hκ (congrArg Subtype.val he)
  have hexc : Real.sqrt (∑ j : {j : Fin m // j ≠ b},
      max (A j - ((C l).upper (κ j) - (C l).lower (κ j))) 0 ^ 2) ≤ ε := by
    have h := finite_label_band_norm_le label hlabel
      (fun s : P => max (Metric.diam (T.terminal_branch s l ''
        frontier (realJordanInterior (T.terminals.H s))) -
          ((C l).upper s - (C l).lower s)) 0)
      (hasSum_fintype _).summable
    exact h.trans (T.terminal_excess l).le
  have hb := assigned_model_stokes_nonsingular_bound hgreen a T.model.equivalence
    c r hr hd hext htarget m κ hκ b H γ hγ hin W hW hsub
    (sphereRealFunction (T.model.functions l)) hsmooth hL hbounded henergy V'
    (fun j => sphereRealFunction (T.terminal_branch (κ j) l))
    (fun j hj => by simpa only [V', dif_pos hj] using hV ⟨j, hj⟩)
    (fun j hj => by simpa only [V', dif_pos hj] using hboundary ⟨j, hj⟩)
    (fun j hj => by simpa only [V', dif_pos hj] using hcont ⟨j, hj⟩)
    (fun j hj => by simpa only [V', dif_pos hj] using hproj ⟨j, hj⟩)
    A (fun j hj => hosc ⟨j, hj⟩) (fun s : T.indices => (s : S)) Subtype.val_injective
    (fun s => (C l).upper s - (C l).lower s) (C l).width_summable (C l).width_nonneg hexc
  rw [hsing] at hb
  exact hb
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStageSourceStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.source_stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀)
    (hG : IsOpen G) (hπ : Continuous π) (hσ : Injective σ)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p) (l : Fin n)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain)
    (c : T.indices → ℂ) (r : T.indices → ℝ) (hr : ∀ s, 0 ≤ r s)
    (hd : Pairwise (Disjoint on fun s => closedBall (c s) (r s)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ s, closedBall (c s) (r s))ᶜ)
    (htarget : ∀ s, ((↑) : ℂ → Sphere) '' closedBall (c s) (r s) ⊆
      connectedComponentIn T.model.domainᶜ (a.point s))
    (m : ℕ) (κ : Fin m → T.indices) (hκ : Injective κ) (b : Fin m)
    (hsing : (κ b : S) = (C l).singular) (hmask : ∀ j, σ (κ j) ∈ (C l).mask)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (hregion : closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆
      Complex.equivRealProdCLM ⁻¹' T.targetMask l)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        ((∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
          fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ (C l).singular},
          ((C l).upper s - (C l).lower s) ^ 2) + ε) := by
  let u := fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))
  have hueq : u = (T.model.functions l ∘ sphereRealMap T.model.inverse) ∘ Complex.equivRealProdCLM := by
    funext z
    simp only [u, sphereRealFunction, sphereRealMap, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hs := T.model.transported l
  have hW : IsOpen (Complex.equivRealProdCLM ⁻¹' T.targetMask l) :=
    hs.1.preimage Complex.equivRealProdCLM.continuous
  have hu : SmoothCircleOn u (Complex.equivRealProdCLM ⁻¹' T.targetMask l) := by
    rw [hueq]
    intro z hz a ha
    exact (hs.2.1 _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  obtain ⟨hi, he⟩ := T.complex_energy_lt hG hπ hmetric l
  rw [← hueq] at hi he
  have hsub : jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆
      Complex.equivRealProdCLM ⁻¹' T.targetMask l :=
    fun z hz => hregion ⟨subset_closure hz.1, hz.2⟩
  have hi' := hi.mono_measure (Measure.restrict_mono_set volume hsub)
  have hb := T.stokes_bound hgreen hσ l a c r hr hd hext htarget m κ hκ b hsing hmask H γ hγ hin
    (Complex.equivRealProdCLM ⁻¹' T.targetMask l) hW hregion hu hL hbounded hi'
  have hle := setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
    (ae_of_all _ (fun z => sq_nonneg ‖circleFDeriv u z‖)) (ae_of_all _ hsub)
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle.trans he.le))
      (mul_nonneg (Real.sqrt_nonneg _) hL)) le_rfl)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedTerminalLabel ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.label_mem_mask_of_terminal_inside
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n)
    (hinf : OnePoint.infty ∈ G) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (H : ℂ ≃ₜ ℂ)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (C l).mask))
    (s : T.indices)
    (hs : closedTerminalCap (T.terminals.H s) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H) :
    σ s ∈ (C l).mask := by
  obtain ⟨p, hp, hps⟩ := hσB s
  have hpinf : p ≠ OnePoint.infty := fun he => hp (he ▸ hinf)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hpinf
  have hz : z ∈ jordanInterior (T.terminals.H s) := T.terminals.fiber_subset s hps
  have hzH := hs (show (z : Sphere) ∈ closedTerminalCap (T.terminals.H s) from
    ⟨z, subset_closure hz, rfl⟩)
  have hzH' : z ∈ jordanInterior H := OnePoint.coe_injective.mem_set_image.mp hzH
  have hm := interior_subset (hmask (show Complex.equivRealProdCLM z ∈
      realChartDomain (closedTerminalCap H) from by
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ closedTerminalCap H
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨z, subset_closure hzH', rfl⟩))
  change π ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈
    (C l).mask at hm
  simpa only [ContinuousLinearEquiv.symm_apply_apply, hps] using hm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundExteriorPoint ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_exterior_point_near_round_hole
    {I : Type*} [Fintype I] (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (i : I) {O : Set ℂ} (hO : IsOpen O) (hiO : closedBall (c i) (r i) ⊆ O) :
    ∃ z ∈ O, z ∉ ⋃ j, closedBall (c j) (r j) := by
  obtain ⟨δ, hδ, hdδ⟩ := exists_common_round_hole_offset c r hr hd
    isOpen_univ (fun _ => subset_univ _)
  obtain ⟨η, hη, hηO⟩ := (isCompact_closedBall (c i) (r i)).exists_cthickening_subset_open hO hiO
  let ρ := min δ η / 2
  have hρ : 0 < ρ := half_pos (lt_min hδ hη)
  have hρδ : ρ ≤ δ := (half_le_self (le_of_lt (lt_min hδ hη))).trans (min_le_left _ _)
  have hρη : ρ ≤ η := (half_le_self (le_of_lt (lt_min hδ hη))).trans (min_le_right _ _)
  let z := unitCircleParam (c i) (r i + ρ) 0
  have hz : z ∈ closedBall (c i) (r i + ρ) :=
    sphere_subset_closedBall (circleMap_mem_sphere _ (by linarith [hr i]) _)
  refine ⟨z, ?_, unitCircleParam_mem_round_exterior c r hr hρ (hdδ ρ ⟨hρ, hρδ⟩).2 i 0⟩
  apply hηO
  have hzη : z ∈ closedBall (c i) (r i + η) :=
    closedBall_subset_closedBall (show r i + ρ ≤ r i + η by linarith) hz
  simpa only [cthickening_closedBall hη.le (hr i), add_comm] using hzη
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TerminalJordanSide ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem TerminalComponentAssignment.source_inside_of_target_inside
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (H J : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ openCompletedRegion T)
    (hside : f '' (openCompletedRegion T ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      V ∩ (((↑) : ℂ → Sphere) '' jordanInterior J))
    (i : I) (hin : closedBall (c i) (r i) ⊆ jordanInterior J) :
    closedTerminalCap (T i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H := by
  let A : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior H
  have hAo : IsOpen A := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
  have hAf : frontier A = ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) :=
    frontier_sphere_image_jordanInterior H
  have hav : Disjoint (closedTerminalCap (T i)) (frontier A) := by
    apply Set.disjoint_left.mpr
    intro x hx hxf
    exact (hbd (hAf ▸ hxf)) (mem_iUnion.mpr ⟨i, hx⟩)
  have hcover : closedTerminalCap (T i) ⊆ A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact Or.inl hxa
    · exact Or.inr (fun hc => Set.disjoint_left.mp hav hx ⟨hc, hAo.interior_eq.symm ▸ hxa⟩)
  rcases (isPreconnected_closedTerminalCap (T i)).subset_or_subset hAo
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ h h' => h' (subset_closure h))) hcover with hs | hs
  · exact hs
  · obtain ⟨W, hW, hcomp, hmap⟩ := a.inverse_boundary_neighborhood hf
      isClosed_closure.isOpen_compl
      (fun x hx => hs (by obtain ⟨z, hz, rfl⟩ := hx; exact ⟨z, frontier_subset_closure hz, rfl⟩))
    have hopen : IsOpen (((↑) : ℂ → Sphere) ⁻¹' W ∩ jordanInterior J) :=
      (hW.preimage OnePoint.continuous_coe).inter (jordanInterior_isOpen J)
    have hball : closedBall (c i) (r i) ⊆ ((↑) : ℂ → Sphere) ⁻¹' W ∩ jordanInterior J :=
      fun z hz => ⟨hcomp (htarget i (mem_image_of_mem _ hz)), hin hz⟩
    obtain ⟨z, hz, hzout⟩ := exists_exterior_point_near_round_hole c r hr hd i hopen hball
    have hzV : (z : Sphere) ∈ V := by
      change z ∈ ((↑) : ℂ → Sphere) ⁻¹' V
      rw [hext]
      exact hzout
    have hfi := hmap (z : Sphere) ⟨hz.1, hzV⟩
    obtain ⟨x, hx, he⟩ := hside.symm ▸
      (show (z : Sphere) ∈ V ∩ (((↑) : ℂ → Sphere) '' jordanInterior J) from
        ⟨hzV, z, hz.2, rfl⟩)
    have hfix : fi (z : Sphere) = x := by rw [← he, hf.left_inv x hx.1]
    rw [hfix] at hfi
    exact (hfi (subset_closure hx.2)).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TerminalJordanForward ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem TerminalComponentAssignment.target_inside_of_source_inside
    {I : Type*} [Finite I] {T : I → ℂ ≃ₜ ℂ}
    (hTd : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (_hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (H J : ℂ ≃ₜ ℂ)
    (hbdJ : ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) ⊆ V)
    (hside : f '' (openCompletedRegion T ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      V ∩ (((↑) : ℂ → Sphere) '' jordanInterior J))
    (i : I) (hin : closedTerminalCap (T i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H) :
    connectedComponentIn Vᶜ (a.point i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior J := by
  let A : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior J
  have hAo : IsOpen A := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen J)
  have hAf : frontier A = ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) :=
    frontier_sphere_image_jordanInterior J
  have hav : Disjoint (connectedComponentIn Vᶜ (a.point i)) (frontier A) := by
    exact Set.disjoint_left.mpr (fun _ h h' =>
      connectedComponentIn_subset _ _ h (hbdJ (hAf ▸ h')))
  obtain ⟨q, hq⟩ := (isConnected_frontier_jordanInterior (T i)).nonempty
  have hqcap : (q : Sphere) ∈ closedTerminalCap (T i) := ⟨q, frontier_subset_closure hq, rfl⟩
  have hqcl : (q : Sphere) ∈ closure (openCompletedRegion T) := by
    rw [← interior_closedJordanCore, closure_interior_closedJordanCore T hTd]
    intro hu
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.mp hu
    have hzq := OnePoint.coe_injective he
    subst z
    by_cases hji : j = i
    · subst j
      exact hq.2 ((jordanInterior_isOpen (T i)).interior_eq.symm ▸ hz)
    · exact Set.disjoint_left.mp (hTd hji) (subset_closure hz) (frontier_subset_closure hq)
  obtain ⟨x, hxQ, hx⟩ := mem_closure_iff_seq_limit.mp hqcl
  obtain ⟨y, _, s, hs, hy⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (f (x n)))
  have hys : y ∈ connectedComponentIn Vᶜ (a.point i) :=
    a.cluster i (q : Sphere) hqcap (x ∘ s) (hx.comp hs.tendsto_atTop)
      (Eventually.of_forall fun n => hxQ (s n)) y hy
  have hxH : ∀ᶠ n in atTop, x (s n) ∈ ((↑) : ℂ → Sphere) '' jordanInterior H :=
    (hx.comp hs.tendsto_atTop).eventually
      ((OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)).mem_nhds (hin hqcap))
  have hycl : y ∈ closure A := by
    apply mem_closure_of_tendsto hy
    filter_upwards [hxH] with n hn
    have hh : f (x (s n)) ∈ V ∩ (((↑) : ℂ → Sphere) '' jordanInterior J) := by
      rw [← hside]
      exact mem_image_of_mem f ⟨hxQ (s n), hn⟩
    exact hh.2
  have hyA : y ∈ A := by
    by_contra hn
    exact Set.disjoint_left.mp hav hys ⟨hycl, hAo.interior_eq.symm ▸ hn⟩
  have hcover : connectedComponentIn Vᶜ (a.point i) ⊆ A ∪ (closure A)ᶜ := by
    intro z hz
    by_cases hza : z ∈ A
    · exact Or.inl hza
    · exact Or.inr (fun hc => Set.disjoint_left.mp hav hz ⟨hc, hAo.interior_eq.symm ▸ hza⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr (fun _ h h' => h' (subset_closure h))) hcover ⟨y, hys, hyA⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStokesGeometry ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure StokesCollarGeometry
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n)
    (s : T.indices) (H : ℂ ≃ₜ ℂ)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain) where
  center : T.indices → ℂ
  radius : T.indices → ℝ
  radius_nonneg : ∀ i, 0 ≤ radius i
  disks : ∀ i, connectedComponentIn T.model.domainᶜ (a.point i) =
    ((↑) : ℂ → Sphere) '' closedBall (center i) (radius i)
  disjoint : Pairwise (Disjoint on fun i => closedBall (center i) (radius i))
  exterior : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ i, closedBall (center i) (radius i))ᶜ
  target : ℂ ≃ₜ ℂ
  boundary : T.model.forward '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior target)
  count : ℕ
  label : Fin count → T.indices
  injective : Injective label
  base : Fin count
  distinguished : label base = s
  inside : ∀ j, closedBall (center (label j)) (radius (label j)) ⊆ jordanInterior target
  mask : ∀ j, σ (label j) ∈ (C l).mask
  region : closure (jordanInterior target) \ ⋃ j, closedBall (center (label j)) (radius (label j)) ⊆
    Complex.equivRealProdCLM ⁻¹' T.targetMask l
 theorem MaskedCoordinateStage.exists_stokes_collar_geometry
    (hsch : PlanarSchoenflies)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n)
    (hinf : OnePoint.infty ∈ G) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (H : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ openCompletedRegion T.terminals.H)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (C l).mask))
    (s : T.indices)
    (hs : closedTerminalCap (T.terminals.H s) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain) :
    Nonempty (StokesCollarGeometry T l s H a) := by
  classical
  let : Fintype T.indices := T.indices_finite.fintype
  have hi : OnePoint.infty ∈ openCompletedRegion T.terminals.H :=
    T.core_model (infty_mem_sphericalCore T.core)
  have hiV : OnePoint.infty ∈ T.model.domain :=
    T.model.principal.1 ▸ T.model.equivalence.mapsTo hi
  obtain ⟨c, r, hr, he, hd, hext⟩ := a.exists_disk_coordinates T.model.circle_domain hiV
  obtain ⟨J, m, κ, hκ, hJ, hinside, hexact, hregion⟩ :=
    T.exists_collar_region hsch l H hbd hmask c r hext
  have hside := open_image_retained_jordan_side_eq
    (isOpen_openCompletedRegion T.terminals.H)
    (isConnected_openCompletedRegion T.terminals.H T.terminals.disjoint_closures).isPreconnected
    hi H J hbd (fun p hp => (T.model.equivalence.smooth p hp).1.continuousWithinAt)
    (fun _ hW hWQ => T.model.equivalence.isOpen_image T.model.circle_domain.1 hW hWQ)
    T.model.equivalence.bijOn.injOn T.model.principal.1 hJ
  rw [T.model.equivalence.bijOn.image_eq] at hside
  have hbdJ : ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) ⊆ T.model.domain := by
    rw [← hJ]
    exact (image_mono hbd).trans (image_subset_iff.mpr T.model.equivalence.mapsTo)
  have hsJ := a.target_inside_of_source_inside T.terminals.disjoint_closures
    T.model.equivalence H J hbdJ hside s hs
  have hsball : closedBall (c s) (r s) ⊆ jordanInterior J := by
    intro z hz
    have h := hsJ (he s ▸ mem_image_of_mem ((↑) : ℂ → Sphere) hz)
    exact OnePoint.coe_injective.mem_set_image.mp h
  obtain ⟨b, hb⟩ := (hexact s).mpr hsball
  refine ⟨{
    center := c
    radius := r
    radius_nonneg := hr
    disks := he
    disjoint := hd
    exterior := hext
    target := J
    boundary := hJ
    count := m
    label := κ
    injective := hκ
    base := b
    distinguished := hb
    inside := hinside
    mask := ?_
    region := hregion }⟩
  intro j
  apply T.label_mem_mask_of_terminal_inside l hinf hσB H hmask (κ j)
  exact a.source_inside_of_target_inside T.model.equivalence c r hr hd hext
    (fun i => he i ▸ Subset.rfl) H J hbd hside (κ j) (hinside j)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedStokesApplication ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem StokesCollarGeometry.source_stokes_bound
    (hgreen : FiniteCircleGreenFormula)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    {T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀} {l : Fin n}
    {s : T.indices} {H : ℂ ≃ₜ ℂ}
    {a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain}
    (D : StokesCollarGeometry T l s H a)
    (hG : IsOpen G) (hπ : Continuous π) (hσ : Injective σ)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p)
    (hsing : (s : S) = (C l).singular)
    (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization D.target γ)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior D.target ⊆ closedBall 0 L) :
    |circleFormIntegral (fun z => infDist z (closedBall (D.center s) (D.radius s)))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        ((∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
          fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε) +
      2 * Real.pi * L *
        (Real.sqrt (∑' t : {t : S // t ≠ (C l).singular},
          ((C l).upper t - (C l).lower t) ^ 2) + ε) := by
  have hb := T.source_stokes_bound hgreen hG hπ hσ hmetric l a
    D.center D.radius D.radius_nonneg D.disjoint D.exterior
    (fun i => D.disks i ▸ Subset.rfl) D.count D.label D.injective D.base
    (by rw [D.distinguished]; exact hsing) D.mask D.target γ hγ D.inside D.region hL hbounded
  simpa only [D.distinguished] using hb
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularJordanParametrization ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure RegularJordanParametrization (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  periodic : Function.Periodic γ 1
  injective : InjOn γ (Ico 0 1)
  regular : ∀ t, deriv γ t ≠ 0
  boundary : γ '' Icc 0 1 = frontier (jordanInterior H)
 theorem PositiveJordanParametrization.toRegular
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : PositiveJordanParametrization H γ) :
    RegularJordanParametrization H γ :=
  ⟨hγ.smooth, hγ.periodic, hγ.injective, hγ.regular, hγ.boundary⟩
 theorem RegularJordanParametrization.mem_frontier
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    γ t ∈ frontier (jordanInterior H) := by
  have he : γ (Int.fract t) = γ t := by
    simpa only [Int.fract, mul_one] using hγ.periodic.sub_int_mul_eq (x := t) ⌊t⌋
  rw [← he]
  exact hγ.boundary ▸ mem_image_of_mem γ
    (show Int.fract t ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.UnorientedCircleGreen ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 public def UnorientedFiniteCircleGreenFormula : Prop :=
  ∀ (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ), RegularJordanParametrization H γ →
    ∃ e : ℝ, |e| = 1 ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ),
      (∀ i, 0 < r i) →
      Pairwise (Disjoint on fun i => Metric.closedBall (c i) (r i)) →
      (∀ i, Metric.closedBall (c i) (r i) ⊆ jordanInterior H) →
    ∀ O : Set ℂ, IsOpen O →
      (closure (jordanInterior H) \ ⋃ i, Metric.ball (c i) (r i)) ⊆ O →
    ∀ P Q : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) P O → ContDiffOn ℝ (⊤ : ℕ∞) Q O →
      e * planarFormIntegral P Q γ -
        ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) =
        ∫ z in jordanInterior H \ ⋃ i, Metric.closedBall (c i) (r i),
          (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I
 theorem finiteCircleGreen_regular_weighted_closed_form
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => Metric.closedBall (c i) (r i)))
    (hin : ∀ i, Metric.closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, Metric.ball (c i) (r i)) ⊆ O)
    (φ P Q : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O)
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O) (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O)
    (hclosed : ∀ z ∈ O, (fderiv ℝ Q z) 1 = (fderiv ℝ P z) Complex.I) :
    ∃ e : ℝ, |e| = 1 ∧
      e * planarFormIntegral (φ * P) (φ * Q) γ -
        ∑ i, planarFormIntegral (φ * P) (φ * Q) (unitCircleParam (c i) (r i)) =
        ∫ z in jordanInterior H \ ⋃ i, Metric.closedBall (c i) (r i),
          (fderiv ℝ φ z) 1 * Q z - (fderiv ℝ φ z) Complex.I * P z := by
  obtain ⟨e, he, hg⟩ := hgreen H γ hγ
  refine ⟨e, he, ?_⟩
  rw [hg n c r hr hd hin O hO hsub (φ * P) (φ * Q) (hφ.mul hP) (hφ.mul hQ)]
  apply setIntegral_congr_fun
  · exact (jordanInterior_isOpen H).measurableSet.diff
      (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
  · intro z hz
    have hzO : z ∈ O := hsub ⟨subset_closure hz.1, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact hz.2 (mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hi⟩)⟩
    have hφd := (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    have hPd := (hP.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    have hQd := (hQ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hzO)
    change (fderiv ℝ (φ * Q) z) 1 - (fderiv ℝ (φ * P) z) Complex.I = _
    rw [fderiv_mul hφd hQd, fderiv_mul hφd hPd]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hclosed z hzO]
    ring
 theorem finite_circle_stokes_area_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (hφlip : LipschitzWith 1 φ)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {R : ℝ} (hR : 0 ≤ R)
    (hbounded : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ closedBall 0 R)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i)))) :
    ∃ e : ℝ, |e| = 1 ∧
    |e * circleFormIntegral φ u γ - ∑ i, circleFormIntegral φ u (unitCircleParam (c i) (r i))| ≤
      Real.sqrt Real.pi * R * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) := by
  have hc := contDiffOn_circleFDeriv hO hu
  obtain ⟨e, he, hformula⟩ := finiteCircleGreen_regular_weighted_closed_form hgreen H γ hγ n c r hr hd hin O hO hsub
    φ (fun z => circleFDeriv u z 1) (fun z => circleFDeriv u z Complex.I) hφ
    (hc.clm_apply contDiffOn_const) (hc.clm_apply contDiffOn_const)
    (fun z hz => circleFDeriv_closed_complex hO hu hz)
  refine ⟨e, he, ?_⟩
  change |e * planarFormIntegral _ _ γ - ∑ i, planarFormIntegral _ _ (unitCircleParam (c i) (r i))| ≤ _
  rw [hformula]
  have hΩ : MeasurableSet (jordanInterior H \ ⋃ i, closedBall (c i) (r i)) :=
    (jordanInterior_isOpen H).measurableSet.diff (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
  have hΩO : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ O := by
    intro z hz
    apply hsub
    refine ⟨subset_closure hz.1, ?_⟩
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hz.2 (mem_iUnion.mpr ⟨i, ball_subset_closedBall hi⟩)
  exact integral_complexCovector_wedge_le hΩ hR hbounded (fderiv ℝ φ) (circleFDeriv u)
    ((hφ.fderiv_of_isOpen (m := 0) hO (by simp)).continuousOn.mono hΩO)
    (hc.continuousOn.mono hΩO) henergy (fun z _ => by
      simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ hφlip (x₀ := z))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RegularOffsetStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem finite_offset_stokes_bound_with_period_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) ⊆ O)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (hφlip : LipschitzWith 1 φ)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {R : ℝ} (hR : 0 ≤ R)
    (hbounded : jordanInterior H \ ⋃ i, closedBall (c i) (r i) ⊆ closedBall 0 R)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i))))
    (b : Fin n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (v : Fin n → ℝ → ℝ) (hv : ∀ i, Continuous (v i))
    (hproj : ∀ i t, (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i) t))
    (hφb : ∀ t ∈ Icc (0 : ℝ) 1, φ (unitCircleParam (c b) (r b) t) = ρ)
    (hzero : ∀ i ≠ b, v i 1 = v i 0)
    (A : Fin n → ℝ) (hA : ∀ i ≠ b, ∀ t ∈ Icc (0 : ℝ) 1, |v i t - v i 0| ≤ A i) :
    |circleFormIntegral φ u γ| ≤
      Real.sqrt Real.pi * R * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) +
      ρ * |v b 1 - v b 0| + ∑ i ∈ Finset.univ.erase b, 2 * Real.pi * r i * A i := by
  have hc (i : Fin n) := circle_boundary_mem_smooth_region H c r
    (fun i => (hr i).le) hd hin hsub i
  obtain ⟨e, he, harea⟩ := finite_circle_stokes_area_bound_regular hgreen H γ hγ
    n c r hr hd hin O hO hsub φ hφ hφlip u hu hR hbounded henergy
  have hresult := abs_le_of_boundary_costs b _ _ _ (ρ * |v b 1 - v b 0|)
    (fun i => 2 * Real.pi * r i * A i) harea
  rw [abs_mul, he, one_mul] at hresult
  apply hresult
  · rw [circleFormIntegral_constant_weight hO hu φ _ (contDiff_unitCircleParam _ _)
      (hc b) (v b) (hv b) (hproj b) ρ hφb, abs_mul, abs_of_nonneg hρ]
  · intro i hi
    exact circleFormIntegral_unitCircle_zero_period hO hu φ hφ hφlip _ (hr i).le
      (hc i) (v i) (hv i) (hproj i) (hzero i hi) (A i) (hA i hi)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RegularAnnulusStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem finite_annulus_stokes_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ i, closedBall (c i) (r i)) ⊆ O)
    (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i))))
    (b : Fin n) (A : Fin n → ℝ) (hA : ∀ i ≠ b, 0 ≤ A i)
    (hcollars : ∀ ε > 0, ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ,
      ∃ v : Fin n → ℝ → ℝ, ∀ i ≠ b,
        Continuous (v i) ∧
        (∀ t, (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i + ρ) t)) ∧
        v i 1 = v i 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |v i t - v i 0| ≤ A i + ε) :
    |circleFormIntegral (fun z => infDist z (closedBall (c b) (r b))) u γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), ‖circleFDeriv u z‖ ^ 2) +
      ∑ i ∈ Finset.univ.erase b, 2 * Real.pi * r i * A i := by
  classical
  obtain ⟨δG, hδG, hgeom⟩ := exists_common_round_hole_offset c r hr hd
    (jordanInterior_isOpen H) hin
  have hcircle (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) δG) (i : Fin n) (t : ℝ) :
      unitCircleParam (c i) (r i + ρ) t ∈ O := by
    obtain ⟨hinside, hdisj⟩ := hgeom ρ ⟨hρ.1, hρ.2.le⟩
    exact circle_boundary_mem_smooth_region H c (fun j => r j + ρ)
      (fun j => by linarith [hr j, hρ.1]) hdisj hinside
      ((offset_closed_region_subset H c r hρ.1).trans hsub) i t
  obtain ⟨vB, k, hB⟩ := exists_constant_period_round_collars hu.continuousOn (c b) (r b) hδG
    (fun ρ hρ => hcircle ρ hρ b)
  apply zero_offset_stokes_bound_of_period (Finset.univ.erase b) r A
    (fun i hi => hA i (Finset.mem_erase.mp hi).1) _ _ k
  intro ε hε
  obtain ⟨δC, hδC, hC⟩ := hcollars ε hε
  let ρ := min (ε / 2) (min (δG / 2) (δC / 2))
  have hρ : 0 < ρ := lt_min (half_pos hε) (lt_min (half_pos hδG) (half_pos hδC))
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hρG : ρ < δG :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδG)
  have hρC : ρ < δC :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδC)
  obtain ⟨v₀, hv₀⟩ := hC ρ ⟨hρ, hρC⟩
  let v : Fin n → ℝ → ℝ := fun i => if i = b then vB ρ else v₀ i
  have hv (i : Fin n) : Continuous (v i) := by
    by_cases hi : i = b
    · subst i
      simpa only [v, if_pos rfl] using (hB ρ ⟨hρ, hρG⟩).1
    · simpa only [v, if_neg hi] using (hv₀ i hi).1
  have hvp (i : Fin n) (t : ℝ) :
      (v i t : UnitAddCircle) = u (unitCircleParam (c i) (r i + ρ) t) := by
    by_cases hi : i = b
    · subst i
      simpa only [v, if_pos rfl] using (hB ρ ⟨hρ, hρG⟩).2.1 t
    · simpa only [v, if_neg hi] using (hv₀ i hi).2.1 t
  have hvzero (i : Fin n) (hi : i ≠ b) : v i 1 = v i 0 := by
    simpa only [v, if_neg hi] using (hv₀ i hi).2.2.1
  have hvosc (i : Fin n) (hi : i ≠ b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |v i t - v i 0| ≤ (fun j => A j + ε) i := by
    simpa only [v, if_neg hi] using (hv₀ i hi).2.2.2 t ht
  have hvb : v b 1 - v b 0 = k := by
    simpa only [v, if_pos rfl] using (hB ρ ⟨hρ, hρG⟩).2.2
  let Oρ := O ∩ (closedBall (c b) (r b))ᶜ
  have hOρ : IsOpen Oρ := hO.inter isClosed_closedBall.isOpen_compl
  have hsubρ : closure (jordanInterior H) \ ⋃ i, ball (c i) (r i + ρ) ⊆ Oρ := by
    intro z hz
    have hbase := offset_closed_region_subset H c r hρ hz
    exact ⟨hsub hbase, fun hm => hbase.2 (mem_iUnion.mpr ⟨b, hm⟩)⟩
  have hregion := offset_open_region_subset H c r hρ.le
  have henergyρ : MemLp (circleFDeriv u) 2
      (volume.restrict (jordanInterior H \ ⋃ i, closedBall (c i) (r i + ρ))) :=
    MemLp.mono_measure (Measure.restrict_mono hregion le_rfl) henergy
  obtain ⟨hinside, hdisj⟩ := hgeom ρ ⟨hρ, hρG.le⟩
  have he := finite_offset_stokes_bound_with_period_regular hgreen H γ hγ n c (fun i => r i + ρ)
    (fun i => by linarith [hr i]) hdisj hinside Oρ hOρ hsubρ
    (fun z => infDist z (closedBall (c b) (r b)))
    ((contDiffOn_infDist_closedBall (c b) (hr b)).mono inter_subset_right)
    (lipschitz_infDist_pt _) u (fun z hz => hu z hz.1) hL
    (fun z hz => hbounded hz.1) henergyρ b ρ hρ.le v hv hvp
    (fun t _ => infDist_closedBall_unitCircle_offset (c b) (hr b) hρ t) hvzero
    (fun i => A i + ε) hvosc
  rw [hvb] at he
  have hE := mul_le_mul_of_nonneg_left (circle_energy_mono hregion u henergy)
    (mul_nonneg (Real.sqrt_nonneg Real.pi) hL)
  refine ⟨ρ, hρ, hρε, ?_⟩
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularAssignedStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem assigned_model_stokes_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (n : ℕ) (κ : Fin n → I) (hκ : Injective κ) (b : Fin n)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j))) ⊆ O)
    (w : Sphere → UnitAddCircle)
    (hu : SmoothCircleOn (fun z : ℂ => w (fi (z : Sphere))) O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => w (fi (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)))))
    (U : Fin n → Set Sphere) (v : Fin n → Sphere → ℝ)
    (hU : ∀ j ≠ b, IsOpen (U j))
    (hboundary : ∀ j ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T (κ j))) ⊆ U j)
    (hv : ∀ j ≠ b, ContinuousOn (v j) (U j))
    (hproj : ∀ j ≠ b, ∀ x ∈ U j, (v j x : UnitAddCircle) = w x)
    (A : Fin n → ℝ) (hA : ∀ j ≠ b, ∀ x ∈ frontier (jordanInterior (T (κ j))),
      ∀ y ∈ frontier (jordanInterior (T (κ j))), |v j (x : Sphere) - v j (y : Sphere)| ≤ A j) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => w (fi (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => w (fi (z : Sphere))) z‖ ^ 2) +
      ∑ j ∈ Finset.univ.erase b, 2 * Real.pi * r (κ j) * A j := by
  classical
  apply finite_annulus_stokes_bound_regular hgreen H γ hγ n (c ∘ κ) (r ∘ κ) (fun j => hr (κ j))
    (fun j k hjk => hd (fun he => hjk (hκ he))) hin O hO hsub _ hu hL hbounded henergy b A
  · intro j hj
    obtain ⟨x, hx⟩ := (isConnected_frontier_jordanInterior (T (κ j))).nonempty
    simpa only [sub_self, abs_zero] using hA j hj x hx x hx
  · intro ε hε
    have hex (j : Fin n) : ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, j ≠ b →
        Continuous (roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ)) ∧
        (∀ t, (roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) t : UnitAddCircle) =
          w (fi (unitCircleParam (c (κ j)) (r (κ j) + ρ) t : Sphere))) ∧
        roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) 1 =
          roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) t -
          roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ) 0| ≤ A j + ε := by
      by_cases hj : j = b
      · exact ⟨1, zero_lt_one, fun _ _ hne => (hne hj).elim⟩
      · obtain ⟨δ, hδ, hvalid⟩ := a.exists_round_collar_lifts hf c r hr hd hext (κ j) (htarget (κ j))
          (hU j hj) (hboundary j hj) (v j) (hv j hj) w (hproj j hj) (A j) (hA j hj) hε
        exact ⟨δ, hδ, fun ρ hρ _ => hvalid ρ ⟨hρ.1, hρ.2.le⟩⟩
    choose d hdpos hvalid using hex
    obtain ⟨δ, hδ, hδle⟩ := exists_common_positive_bound d hdpos
    refine ⟨δ, hδ, ?_⟩
    intro ρ hρ
    exact ⟨fun j => roundCollarRealLift fi (v j) (c (κ j)) (r (κ j) + ρ),
      fun j hj => hvalid j ρ ⟨hρ.1, hρ.2.trans_le (hδle j)⟩ hj⟩
 theorem assigned_model_stokes_band_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    {I S : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (n : ℕ) (κ : Fin n → I) (hκ : Injective κ) (b : Fin n)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j))) ⊆ O)
    (w : Sphere → UnitAddCircle)
    (hu : SmoothCircleOn (fun z : ℂ => w (fi (z : Sphere))) O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => w (fi (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)))))
    (U : Fin n → Set Sphere) (v : Fin n → Sphere → ℝ)
    (hU : ∀ j ≠ b, IsOpen (U j))
    (hboundary : ∀ j ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T (κ j))) ⊆ U j)
    (hv : ∀ j ≠ b, ContinuousOn (v j) (U j))
    (hproj : ∀ j ≠ b, ∀ x ∈ U j, (v j x : UnitAddCircle) = w x)
    (A : Fin n → ℝ) (hA : ∀ j ≠ b, ∀ x ∈ frontier (jordanInterior (T (κ j))),
      ∀ y ∈ frontier (jordanInterior (T (κ j))), |v j (x : Sphere) - v j (y : Sphere)| ≤ A j)
    (label : I → S) (hlabel : Injective label)
    (band : S → ℝ) (hband : Summable (fun s => band s ^ 2)) (hb : ∀ s, 0 ≤ band s)
    {η : ℝ} (hexcess : Real.sqrt
      (∑ j, max (A j - band (label (κ j))) 0 ^ 2) ≤ η) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => w (fi (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => w (fi (z : Sphere))) z‖ ^ 2) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ label (κ b)}, band s ^ 2) + η) := by
  classical
  have hnonneg (j : Fin n) (hj : j ≠ b) : 0 ≤ A j := by
    obtain ⟨x, hx⟩ := (isConnected_frontier_jordanInterior (T (κ j))).nonempty
    simpa only [sub_self, abs_zero] using hA j hj x hx x hx
  have hradius : (∑ j, r (κ j) ^ 2) ≤ L ^ 2 :=
    sum_radii_sq_le_of_disjoint_closed_disks (c ∘ κ) (r ∘ κ)
      (fun j => hr (κ j)) hL (fun j k hjk => hd (fun h => hjk (hκ h)))
      (fun j => (hin j).trans hbounded)
  exact circle_stokes_bound_off_distinguished (label ∘ κ) (hlabel.comp hκ) b band hband
    (r ∘ κ) A hnonneg hb hL hradius hexcess
    (assigned_model_stokes_bound_regular hgreen a hf c r hr hd hext htarget n κ hκ b H γ hγ
      hin O hO hsub w hu hL hbounded henergy U v hU hboundary hv hproj A hA)
 theorem assigned_model_stokes_nonsingular_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    {I S : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ)
    (htarget : ∀ i, ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) ⊆
      connectedComponentIn Vᶜ (a.point i))
    (n : ℕ) (κ : Fin n → I) (hκ : Injective κ) (b : Fin n)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : (closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j))) ⊆ O)
    (w : Sphere → UnitAddCircle)
    (hu : SmoothCircleOn (fun z : ℂ => w (fi (z : Sphere))) O)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => w (fi (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)))))
    (U : Fin n → Set Sphere) (v : Fin n → Sphere → ℝ)
    (hU : ∀ j ≠ b, IsOpen (U j))
    (hboundary : ∀ j ≠ b, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T (κ j))) ⊆ U j)
    (hv : ∀ j ≠ b, ContinuousOn (v j) (U j))
    (hproj : ∀ j ≠ b, ∀ x ∈ U j, (v j x : UnitAddCircle) = w x)
    (A : Fin n → ℝ) (hA : ∀ j ≠ b, ∀ x ∈ frontier (jordanInterior (T (κ j))),
      ∀ y ∈ frontier (jordanInterior (T (κ j))), |v j (x : Sphere) - v j (y : Sphere)| ≤ A j)
    (label : I → S) (hlabel : Injective label)
    (band : S → ℝ) (hband : Summable (fun s => band s ^ 2)) (hb : ∀ s, 0 ≤ band s)
    {η : ℝ} (hexcess : Real.sqrt
      (∑ j : {j : Fin n // j ≠ b}, max (A j - band (label (κ j))) 0 ^ 2) ≤ η) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => w (fi (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => w (fi (z : Sphere))) z‖ ^ 2) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ label (κ b)}, band s ^ 2) + η) := by
  classical
  let A' (j : Fin n) := if j = b then band (label (κ j)) else A j
  have hAe (j : Fin n) (hj : j ≠ b) : A' j = A j := if_neg hj
  have heq : (∑ j, max (A' j - band (label (κ j))) 0 ^ 2) =
      ∑ j : {j : Fin n // j ≠ b}, max (A j - band (label (κ j))) 0 ^ 2 := by
    rw [sum_off_distinguished b (fun j : Fin n => max (A j - band (label (κ j))) 0 ^ 2)]
    calc
      _ = ∑ j ∈ Finset.univ.erase b, max (A' j - band (label (κ j))) 0 ^ 2 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
        simp only [A', if_pos rfl, sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      _ = _ := Finset.sum_congr rfl (fun j hj => by rw [hAe j (Finset.mem_erase.mp hj).1])
  apply assigned_model_stokes_band_bound_regular hgreen a hf c r hr hd hext htarget n κ hκ b H γ hγ
    hin O hO hsub w hu hL hbounded henergy U v hU hboundary hv hproj A'
    (fun j hj => by simpa only [hAe j hj] using hA j hj) label hlabel band hband hb
  simpa only [heq] using hexcess
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RegularMaskedStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.stokes_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (hσ : Injective σ) (l : Fin n)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain)
    (c : T.indices → ℂ) (r : T.indices → ℝ) (hr : ∀ s, 0 ≤ r s)
    (hd : Pairwise (Disjoint on fun s => closedBall (c s) (r s)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ s, closedBall (c s) (r s))ᶜ)
    (htarget : ∀ s, ((↑) : ℂ → Sphere) '' closedBall (c s) (r s) ⊆
      connectedComponentIn T.model.domainᶜ (a.point s))
    (m : ℕ) (κ : Fin m → T.indices) (hκ : Injective κ) (b : Fin m)
    (hsing : (κ b : S) = (C l).singular) (hmask : ∀ j, σ (κ j) ∈ (C l).mask)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (W : Set ℂ) (hW : IsOpen W)
    (hsub : closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆ W)
    (hsmooth : SmoothCircleOn (fun z : ℂ => sphereRealFunction (T.model.functions l)
      (T.model.inverse (z : Sphere))) W)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L)
    (henergy : MemLp (circleFDeriv (fun z : ℂ => sphereRealFunction (T.model.functions l)
      (T.model.inverse (z : Sphere)))) 2
      (volume.restrict (jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j))))) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        (∫ z in jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)),
          ‖circleFDeriv (fun z : ℂ => sphereRealFunction (T.model.functions l)
            (T.model.inverse (z : Sphere))) z‖ ^ 2) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ (C l).singular},
          ((C l).upper s - (C l).lower s) ^ 2) + ε) := by
  classical
  let : Fintype T.indices := T.indices_finite.fintype
  have hne (j : Fin m) (hj : j ≠ b) : σ (κ j) ≠ σ (C l).singular := by
    intro he
    apply hj
    apply hκ
    apply Subtype.ext
    exact (hσ he).trans hsing.symm
  choose V hV hboundary hcont hproj hosc using
    (fun j : {j : Fin m // j ≠ b} => T.nonsingular_terminal_lift l (κ j) (hmask j) (hne j j.property))
  let V' (j : Fin m) := if h : j ≠ b then V ⟨j, h⟩ else univ
  let A (j : Fin m) := Metric.diam
    (T.terminal_branch (κ j) l '' frontier (realJordanInterior (T.terminals.H (κ j))))
  let P := {s : T.indices // σ s ∈ (C l).mask ∧ σ s ≠ σ (C l).singular}
  let label : {j : Fin m // j ≠ b} → P := fun j => ⟨κ j, hmask j, hne j j.property⟩
  have hlabel : Injective label := by
    intro i j he
    apply Subtype.ext
    exact hκ (congrArg Subtype.val he)
  have hexc : Real.sqrt (∑ j : {j : Fin m // j ≠ b},
      max (A j - ((C l).upper (κ j) - (C l).lower (κ j))) 0 ^ 2) ≤ ε := by
    have h := finite_label_band_norm_le label hlabel
      (fun s : P => max (Metric.diam (T.terminal_branch s l ''
        frontier (realJordanInterior (T.terminals.H s))) -
          ((C l).upper s - (C l).lower s)) 0)
      (hasSum_fintype _).summable
    exact h.trans (T.terminal_excess l).le
  have hb := assigned_model_stokes_nonsingular_bound_regular hgreen a T.model.equivalence
    c r hr hd hext htarget m κ hκ b H γ hγ hin W hW hsub
    (sphereRealFunction (T.model.functions l)) hsmooth hL hbounded henergy V'
    (fun j => sphereRealFunction (T.terminal_branch (κ j) l))
    (fun j hj => by simpa only [V', dif_pos hj] using hV ⟨j, hj⟩)
    (fun j hj => by simpa only [V', dif_pos hj] using hboundary ⟨j, hj⟩)
    (fun j hj => by simpa only [V', dif_pos hj] using hcont ⟨j, hj⟩)
    (fun j hj => by simpa only [V', dif_pos hj] using hproj ⟨j, hj⟩)
    A (fun j hj => hosc ⟨j, hj⟩) (fun s : T.indices => (s : S)) Subtype.val_injective
    (fun s => (C l).upper s - (C l).lower s) (C l).width_summable (C l).width_nonneg hexc
  rw [hsing] at hb
  exact hb
 theorem MaskedCoordinateStage.source_stokes_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀)
    (hG : IsOpen G) (hπ : Continuous π) (hσ : Injective σ)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p) (l : Fin n)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain)
    (c : T.indices → ℂ) (r : T.indices → ℝ) (hr : ∀ s, 0 ≤ r s)
    (hd : Pairwise (Disjoint on fun s => closedBall (c s) (r s)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ s, closedBall (c s) (r s))ᶜ)
    (htarget : ∀ s, ((↑) : ℂ → Sphere) '' closedBall (c s) (r s) ⊆
      connectedComponentIn T.model.domainᶜ (a.point s))
    (m : ℕ) (κ : Fin m → T.indices) (hκ : Injective κ) (b : Fin m)
    (hsing : (κ b : S) = (C l).singular) (hmask : ∀ j, σ (κ j) ∈ (C l).mask)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (hin : ∀ j, closedBall (c (κ j)) (r (κ j)) ⊆ jordanInterior H)
    (hregion : closure (jordanInterior H) \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆
      Complex.equivRealProdCLM ⁻¹' T.targetMask l)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior H ⊆ closedBall 0 L) :
    |circleFormIntegral (fun z => infDist z (closedBall (c (κ b)) (r (κ b))))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        ((∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
          fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε) +
      2 * Real.pi * L *
        (Real.sqrt (∑' s : {s : S // s ≠ (C l).singular},
          ((C l).upper s - (C l).lower s) ^ 2) + ε) := by
  let u := fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))
  have hueq : u = (T.model.functions l ∘ sphereRealMap T.model.inverse) ∘ Complex.equivRealProdCLM := by
    funext z
    simp only [u, sphereRealFunction, sphereRealMap, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hs := T.model.transported l
  have hW : IsOpen (Complex.equivRealProdCLM ⁻¹' T.targetMask l) :=
    hs.1.preimage Complex.equivRealProdCLM.continuous
  have hu : SmoothCircleOn u (Complex.equivRealProdCLM ⁻¹' T.targetMask l) := by
    rw [hueq]
    intro z hz a ha
    exact (hs.2.1 _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  obtain ⟨hi, he⟩ := T.complex_energy_lt hG hπ hmetric l
  rw [← hueq] at hi he
  have hsub : jordanInterior H \ ⋃ j, closedBall (c (κ j)) (r (κ j)) ⊆
      Complex.equivRealProdCLM ⁻¹' T.targetMask l :=
    fun z hz => hregion ⟨subset_closure hz.1, hz.2⟩
  have hi' := hi.mono_measure (Measure.restrict_mono_set volume hsub)
  have hb := T.stokes_bound_regular hgreen hσ l a c r hr hd hext htarget m κ hκ b hsing hmask H γ hγ hin
    (Complex.equivRealProdCLM ⁻¹' T.targetMask l) hW hregion hu hL hbounded hi'
  have hle := setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
    (ae_of_all _ (fun z => sq_nonneg ‖circleFDeriv u z‖)) (ae_of_all _ hsub)
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle.trans he.le))
      (mul_nonneg (Real.sqrt_nonneg _) hL)) le_rfl)
 theorem StokesCollarGeometry.source_stokes_bound_regular
    (hgreen : UnorientedFiniteCircleGreenFormula)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    {T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀} {l : Fin n}
    {s : T.indices} {H : ℂ ≃ₜ ℂ}
    {a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain}
    (D : StokesCollarGeometry T l s H a)
    (hG : IsOpen G) (hπ : Continuous π) (hσ : Injective σ)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p)
    (hsing : (s : S) = (C l).singular)
    (γ : ℝ → ℂ) (hγ : RegularJordanParametrization D.target γ)
    {L : ℝ} (hL : 0 ≤ L) (hbounded : jordanInterior D.target ⊆ closedBall 0 L) :
    |circleFormIntegral (fun z => infDist z (closedBall (D.center s) (D.radius s)))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere))) γ| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        ((∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
          fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε) +
      2 * Real.pi * L *
        (Real.sqrt (∑' t : {t : S // t ≠ (C l).singular},
          ((C l).upper t - (C l).lower t) ^ 2) + ε) := by
  have hb := T.source_stokes_bound_regular hgreen hG hπ hσ hmetric l a
    D.center D.radius D.radius_nonneg D.disjoint D.exterior
    (fun i => D.disks i ▸ Subset.rfl) D.count D.label D.injective D.base
    (by rw [D.distinguished]; exact hsing) D.mask D.target γ hγ D.inside D.region hL hbounded
  simpa only [D.distinguished] using hb
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrescribedStokesGeometry ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.exists_stokes_collar_geometry_prescribed
    (hsch : PlanarSchoenflies)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀) (l : Fin n)
    (hinf : OnePoint.infty ∈ G) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (H : ℂ ≃ₜ ℂ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ openCompletedRegion T.terminals.H)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (C l).mask))
    (s : T.indices)
    (hs : closedTerminalCap (T.terminals.H s) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain) :
    ∀ (c : T.indices → ℂ) (r : T.indices → ℝ), (∀ i, 0 ≤ r i) →
    (∀ i, connectedComponentIn T.model.domainᶜ (a.point i) =
      ((↑) : ℂ → Sphere) '' closedBall (c i) (r i)) →
    Pairwise (Disjoint on fun i => closedBall (c i) (r i)) →
    ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ i, closedBall (c i) (r i))ᶜ →
    ∃ D : StokesCollarGeometry T l s H a, D.center = c ∧ D.radius = r := by
  intro c r hr he hd hext
  classical
  let : Fintype T.indices := T.indices_finite.fintype
  have hi : OnePoint.infty ∈ openCompletedRegion T.terminals.H :=
    T.core_model (infty_mem_sphericalCore T.core)
  obtain ⟨J, m, κ, hκ, hJ, hinside, hexact, hregion⟩ :=
    T.exists_collar_region hsch l H hbd hmask c r hext
  have hside := open_image_retained_jordan_side_eq
    (isOpen_openCompletedRegion T.terminals.H)
    (isConnected_openCompletedRegion T.terminals.H T.terminals.disjoint_closures).isPreconnected
    hi H J hbd (fun p hp => (T.model.equivalence.smooth p hp).1.continuousWithinAt)
    (fun _ hW hWQ => T.model.equivalence.isOpen_image T.model.circle_domain.1 hW hWQ)
    T.model.equivalence.bijOn.injOn T.model.principal.1 hJ
  rw [T.model.equivalence.bijOn.image_eq] at hside
  have hbdJ : ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) ⊆ T.model.domain := by
    rw [← hJ]
    exact (image_mono hbd).trans (image_subset_iff.mpr T.model.equivalence.mapsTo)
  have hsJ := a.target_inside_of_source_inside T.terminals.disjoint_closures
    T.model.equivalence H J hbdJ hside s hs
  have hsball : closedBall (c s) (r s) ⊆ jordanInterior J := by
    intro z hz
    have h := hsJ (he s ▸ mem_image_of_mem ((↑) : ℂ → Sphere) hz)
    exact OnePoint.coe_injective.mem_set_image.mp h
  obtain ⟨b, hb⟩ := (hexact s).mpr hsball
  refine ⟨{
    center := c
    radius := r
    radius_nonneg := hr
    disks := he
    disjoint := hd
    exterior := hext
    target := J
    boundary := hJ
    count := m
    label := κ
    injective := hκ
    base := b
    distinguished := hb
    inside := hinside
    mask := ?_
    region := hregion }, rfl, rfl⟩
  intro j
  apply T.label_mem_mask_of_terminal_inside l hinf hσB H hmask (κ j)
  exact a.source_inside_of_target_inside T.model.equivalence c r hr hd hext
    (fun i => he i ▸ Subset.rfl) H J hbd hside (κ j) (hinside j)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MixedCircuitSmoothness ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem IsSmoothSphereAt.contDiffAt_finiteMap
    {f : Sphere → Sphere} {z : ℂ} (hf : IsSmoothSphereAt f (z : Sphere))
    (hfin : f (z : Sphere) ≠ OnePoint.infty) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => finiteCoord (f (w : Sphere))) z := by
  have hs : IsSmoothSphereAt f
      ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
  have hfin' : f ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ≠
      OnePoint.infty := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hfin
  have h := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    ((hs.contDiffAt_sphereRealMap hfin').comp z Complex.equivRealProdCLM.contDiff.contDiffAt)
  simpa only [Function.comp_def, sphereRealMap, ContinuousLinearEquiv.symm_apply_apply] using h
namespace FiniteTransfer
 theorem MixedModelExhaustion.eventually_circuit_smooth_in_mask
    {S C : Type*} [LinearOrder C]
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) (c : C)
    (hmask : ∀ z ∈ frontier (jordanInterior H), Complex.equivRealProdCLM z ∈
      interior (physicalMask π (data c).mask)) :
    ∀ᶠ n in atTop,
      ContDiff ℝ (⊤ : ℕ∞) (fun t => finiteCoord ((M.stages n).model.forward (γ t : Sphere))) ∧
      ∀ t : ℝ, finiteCoord ((M.stages n).model.forward (γ t : Sphere)) ∈
        Complex.equivRealProdCLM ⁻¹' (M.stages n).toMaskedCoordinateStage.targetMask
          (M.coordinateIndex c n) := by
  let K := ((↑) : ℂ → Sphere) '' frontier (jordanInterior H)
  have hK : IsCompact K :=
    ((isCompact_closure_jordanInterior H).of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image OnePoint.continuous_coe
  filter_upwards [M.real.eventually_core_contains hK hG, M.coordinateIndex_eventually c]
    with n hn hc
  have hpoint (t : ℝ) : (γ t : Sphere) ∈ openCompletedRegion (M.stages n).terminals.H := by
    apply (M.stages n).core_model
    apply (coe_mem_sphericalCore _ _).mpr
    apply interior_subset ((M.stages n).core_contains ?_)
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈
      M.real.cores n
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hn (mem_image_of_mem _ (hγ.mem_frontier t))
  have hi : OnePoint.infty ∈ openCompletedRegion (M.stages n).terminals.H :=
    (M.stages n).core_model (infty_mem_sphericalCore (M.stages n).core)
  have hfinite (t : ℝ) := finite_image_of_fixes_infty (M.stages n).model.equivalence.bijOn.injOn hi
    (M.stages n).model.principal.1 (hpoint t)
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((M.stages n).model.equivalence.smooth _ (hpoint t)).contDiffAt_finiteMap
      (hfinite t) |>.comp t hγ.smooth.contDiffAt
  · intro t
    refine ⟨Complex.equivRealProdCLM (γ t), ⟨?_, ?_⟩, ?_⟩
    · change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈
        openCompletedRegion (M.stages n).terminals.H
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hpoint t
    · change Complex.equivRealProdCLM (γ t) ∈
        interior (physicalMask π (data (M.label n (M.coordinateIndex c n))).mask)
      rw [hc]
      exact hmask _ (hγ.mem_frontier t)
    · simp only [sphereRealMap, ContinuousLinearEquiv.symm_apply_apply]
end FiniteTransfer
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RegularImageCircuit ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem IsSmoothSphereEquivalence.regular_image_circuit
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (hf : IsSmoothSphereEquivalence f fi U V)
    (hU : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    {H J : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ U)
    (himage : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior J)) :
    RegularJordanParametrization J (fun t => finiteCoord (f (γ t : Sphere))) := by
  let δ := fun t => finiteCoord (f (γ t : Sphere))
  let g := fun z : ℂ => finiteCoord (fi (z : Sphere))
  have hpoint (t : ℝ) : (γ t : Sphere) ∈ U :=
    hbd (mem_image_of_mem _ (hγ.mem_frontier t))
  have hfinite (t : ℝ) : f (γ t : Sphere) ≠ OnePoint.infty :=
    hf.finite_forward hU hfix (hpoint t)
  have hδ : ContDiff ℝ (⊤ : ℕ∞) δ := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((hf.smooth _ (hpoint t)).contDiffAt_finiteMap (hfinite t)).comp t
      hγ.smooth.contDiffAt
  have hleft : g ∘ δ = γ := by
    funext t
    simp only [Function.comp_apply, g, δ, coe_finiteCoord (hfinite t),
      hf.left_inv _ (hpoint t), finiteCoord_coe]
  refine ⟨hδ, fun t => congrArg (fun z : ℂ => finiteCoord (f (z : Sphere))) (hγ.periodic t),
    ?_, ?_, ?_⟩
  · intro x hx y hy he
    apply hγ.injective hx hy
    apply OnePoint.coe_injective
    apply hf.bijOn.injOn (hpoint x) (hpoint y)
    have hh := congrArg (fun z : ℂ => (z : Sphere)) he
    simpa only [δ, coe_finiteCoord (hfinite x), coe_finiteCoord (hfinite y)] using hh
  · intro t hz
    have hV : (δ t : Sphere) ∈ V := by
      simpa only [δ, coe_finiteCoord (hfinite t)] using hf.mapsTo (hpoint t)
    have hg : DifferentiableAt ℝ g (δ t) :=
      ((hf.smooth_inv _ hV).contDiffAt_finiteMap (hf.finite_inv hU hfix hV)).differentiableAt
        (by simp)
    have he := (hg.hasFDerivAt.comp_hasDerivAt t (hδ.differentiable (by simp) t).hasDerivAt).deriv
    rw [hleft, hz, map_zero] at he
    exact hγ.regular t he
  · apply Set.image_injective.mpr OnePoint.coe_injective
    calc
      ((↑) : ℂ → Sphere) '' (δ '' Icc 0 1) =
          f '' (((↑) : ℂ → Sphere) '' (γ '' Icc 0 1)) := by
        simp only [image_image]
        apply image_congr
        intro t _
        exact coe_finiteCoord (hfinite t)
      _ = ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) := by
        rw [hγ.boundary, himage]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SourceCollarStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateStage.source_collar_stokes_bound
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    {S : Type*} {n : ℕ} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {C : Fin n → MaskedCoordinateData G U π σ}
    {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε ρ : ℝ} {k₀ : ℕ}
    (T : MaskedCoordinateStage C Flag O K₀ ε ρ k₀)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hπ : Continuous π) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (hmetric : ∀ p ∈ openCompletedRegion T.terminals.H,
      IsMetricConformalAt T.model.metric T.model.forward p) (l : Fin n)
    (a : TerminalComponentAssignment T.terminals.H T.model.forward T.model.domain)
    (c : T.indices → ℂ) (r : T.indices → ℝ) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, connectedComponentIn T.model.domainᶜ (a.point i) =
      ((↑) : ℂ → Sphere) '' closedBall (c i) (r i))
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hext : ((↑) : ℂ → Sphere) ⁻¹' T.model.domain = (⋃ i, closedBall (c i) (r i))ᶜ)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ openCompletedRegion T.terminals.H)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (C l).mask))
    (s : T.indices) (hsing : (s : S) = (C l).singular)
    (hs : closedTerminalCap (T.terminals.H s) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H)
    {L : ℝ} (hL : 0 ≤ L)
    (hbounded : ∀ J : ℂ ≃ₜ ℂ,
      T.model.forward '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) →
      jordanInterior J ⊆ closedBall 0 L) :
    |circleFormIntegral (fun z => infDist z (closedBall (c s) (r s)))
      (fun z : ℂ => sphereRealFunction (T.model.functions l) (T.model.inverse (z : Sphere)))
      (fun t => finiteCoord (T.model.forward (γ t : Sphere)))| ≤
      Real.sqrt Real.pi * L * Real.sqrt
        ((∫ x in realChartDomain G ∩ physicalMask π (C l).mask,
          fieldEnergy (circleGradient (C l).physical) (fun x => sphericalMetricFactor x • 1) x) + ε) +
      2 * Real.pi * L * (Real.sqrt (∑' t : {t : S // t ≠ (C l).singular},
        ((C l).upper t - (C l).lower t) ^ 2) + ε) := by
  obtain ⟨D, hDc, hDr⟩ := T.exists_stokes_collar_geometry_prescribed hsch l hinf hσB
    H hbd hmask s hs a c r hr he hd hext
  have hp := T.model.equivalence.regular_image_circuit
    (T.core_model (infty_mem_sphericalCore T.core)) T.model.principal.1 hγ hbd D.boundary
  have hb := D.source_stokes_bound_regular hgreen hG hπ hσ hmetric hsing _ hp hL
    (hbounded D.target D.boundary)
  simpa only [hDc, hDr] using hb
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundBoundaryStability ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem infDist_closedBall_eq_max (c z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    infDist z (closedBall c r) = max (dist z c - r) 0 := by
  by_cases hz : dist z c ≤ r
  · rw [infDist_zero_of_mem (mem_closedBall.mpr hz), max_eq_right (sub_nonpos.mpr hz)]
  · rw [infDist_closedBall_of_dist_gt c z hr (lt_of_not_ge hz),
      max_eq_left (sub_nonneg.mpr (le_of_not_ge hz))]
 theorem round_disk_distance_change (c d z w : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |infDist z (closedBall c r) - infDist w (closedBall d s)| ≤
      dist z w + dist c d + |r - s| := by
  rw [infDist_closedBall_eq_max c z hr, infDist_closedBall_eq_max d w hs]
  calc
    _ ≤ max |(dist z c - r) - (dist w d - s)| |(0 : ℝ) - 0| :=
      abs_max_sub_max_le_max _ _ _ _
    _ = |(dist z c - dist w d) - (r - s)| := by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      congr 1
      ring
    _ ≤ |dist z c - dist w d| + |r - s| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (dist z c - dist w d) (-(r - s))
    _ ≤ dist z w + dist c d + |r - s| := by
      exact add_le_add (by simpa only [Real.dist_eq] using dist_dist_dist_le z c w d) le_rfl
 public def roundDiskBoundaryPairing (f : ℝ → ℂ) (c : ℂ) (r : ℝ) (v : ℝ → ℝ) : ℝ :=
   ∫ t in (0 : ℝ)..1, infDist (f t) (closedBall c r) * deriv v t
 theorem roundDiskBoundaryPairing_stability
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (c d : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    {e M : ℝ} (he : 0 ≤ e)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) ≤ e)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, |deriv v t| ≤ M) :
    |roundDiskBoundaryPairing f c r v - roundDiskBoundaryPairing g d s v| ≤
      (e + dist c d + |r - s|) * M := by
  have hdv : Continuous (deriv v) := hv.continuous_deriv (by simp)
  have hfi : IntervalIntegrable (fun t => infDist (f t) (closedBall c r) * deriv v t) volume 0 1 := ((continuous_infDist_pt _).comp hf).mul hdv |>.intervalIntegrable 0 1
  have hgi : IntervalIntegrable (fun t => infDist (g t) (closedBall d s) * deriv v t) volume 0 1 := ((continuous_infDist_pt _).comp hg).mul hdv |>.intervalIntegrable 0 1
  unfold roundDiskBoundaryPairing
  rw [← intervalIntegral.integral_sub hfi hgi]
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖infDist (f t) (closedBall c r) * deriv v t -
        infDist (g t) (closedBall d s) * deriv v t‖ ≤
      (e + dist c d + |r - s|) * M := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hweight := (round_disk_distance_change c d (f t) (g t) hr hs).trans
      (add_le_add (add_le_add (hclose t ht') le_rfl) le_rfl)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right hweight (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hderiv t ht') (by positivity))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ht => hb t (by simpa only [uIoc_of_le zero_le_one] using ht))
 theorem tendsto_roundDiskBoundaryPairing
    (f : ℕ → ℝ → ℂ) (f₀ : ℝ → ℂ) (hf : ∀ n, Continuous (f n)) (hf₀ : Continuous f₀)
    (c : ℕ → ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (r : ℕ → ℝ) {r₀ : ℝ} (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hrr : Tendsto r atTop (𝓝 r₀))
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e atTop (𝓝 0))
    (hclose : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (f n t) (f₀ t) ≤ e n) :
    Tendsto (fun n => roundDiskBoundaryPairing (f n) (c n) (r n) v) atTop
      (𝓝 (roundDiskBoundaryPairing f₀ c₀ r₀ v)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (hv.continuous_deriv (by simp)).continuousOn
  have hd (n : ℕ) : dist (roundDiskBoundaryPairing (f n) (c n) (r n) v)
      (roundDiskBoundaryPairing f₀ c₀ r₀ v) ≤ (e n + dist (c n) c₀ + |r n - r₀|) * M := by
    simpa only [Real.dist_eq] using roundDiskBoundaryPairing_stability (f n) f₀ (hf n) hf₀
      (c n) c₀ (hr n) hr₀ v hv (he n) (hclose n)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hM t ht)
  have ht : Tendsto (fun n => (e n + dist (c n) c₀ + |r n - r₀|) * M) atTop (𝓝 0) := by
    simpa only [dist_self, sub_self, abs_zero, add_zero, zero_add, zero_mul] using
      ((he0.add (hc.dist (tendsto_const_nhds (x := c₀)))).add (hrr.sub (tendsto_const_nhds (x := r₀))).abs).mul_const M
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleBoundaryPersistence ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem circleFormIntegral_eq_roundBoundaryPairing
    (O : Set ℂ) (hO : IsOpen O) (u : ℂ → UnitAddCircle) (hu : SmoothCircleOn u O)
    (γ : ℝ → ℂ) (hγ : Differentiable ℝ γ) (hγO : ∀ t, γ t ∈ O)
    (v : ℝ → ℝ) (hv : Continuous v) (hproj : ∀ t, (v t : UnitAddCircle) = u (γ t))
    (c : ℂ) (r : ℝ) :
    circleFormIntegral (fun z => infDist z (closedBall c r)) u γ =
      roundDiskBoundaryPairing γ c r v :=
  circleFormIntegral_eq_real_lift hO hu _ γ hγ hγO v hv hproj
 theorem stokes_boundary_limit_bound
    (γ : ℕ → ℝ → ℂ) (γ₀ : ℝ → ℂ)
    (hγ : ∀ n, Differentiable ℝ (γ n)) (hγ₀ : Continuous γ₀)
    (O : ℕ → Set ℂ) (hO : ∀ n, IsOpen (O n))
    (u : ℕ → ℂ → UnitAddCircle) (hu : ∀ n, SmoothCircleOn (u n) (O n))
    (hγO : ∀ n t, γ n t ∈ O n)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hproj : ∀ n t, (v t : UnitAddCircle) = u n (γ n t))
    (c : ℕ → ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (r : ℕ → ℝ) {r₀ : ℝ} (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hrr : Tendsto r atTop (𝓝 r₀))
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e atTop (𝓝 0))
    (hclose : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ n t) (γ₀ t) ≤ e n)
    (L E B : ℝ) (εE εA : ℕ → ℝ)
    (hεE : Tendsto εE atTop (𝓝 0)) (hεA : Tendsto εA atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop,
      |circleFormIntegral (fun z => infDist z (closedBall (c n) (r n))) (u n) (γ n)| ≤
        Real.sqrt Real.pi * L * (E + εE n) + 2 * Real.pi * L * (B + εA n)) :
    |roundDiskBoundaryPairing γ₀ c₀ r₀ v| ≤ Real.sqrt Real.pi * L * E + 2 * Real.pi * L * B := by
  have hEq (n : ℕ) := circleFormIntegral_eq_roundBoundaryPairing (O n) (hO n) (u n) (hu n)
    (γ n) (hγ n) (hγO n) v hv.continuous (hproj n) (c n) (r n)
  have hb : ∀ᶠ n in atTop, |roundDiskBoundaryPairing (γ n) (c n) (r n) v| ≤
      Real.sqrt Real.pi * L * (E + εE n) + 2 * Real.pi * L * (B + εA n) := by
    filter_upwards [hbound] with n hn
    rwa [hEq n] at hn
  have ht := tendsto_roundDiskBoundaryPairing γ γ₀ (fun n => (hγ n).continuous) hγ₀
    c c₀ hc r hr hr₀ hrr v hv e he he0 hclose
  have hcost : Tendsto (fun n => Real.sqrt Real.pi * L * (E + εE n) +
      2 * Real.pi * L * (B + εA n)) atTop
      (𝓝 (Real.sqrt Real.pi * L * E + 2 * Real.pi * L * B)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := E)).add hεE).const_mul (Real.sqrt Real.pi * L) |>.add
        (((tendsto_const_nhds (x := B)).add hεA).const_mul (2 * Real.pi * L))
  exact le_of_tendsto_of_tendsto ht.abs hcost hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryPairNeighborhood ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev BoundaryPairData := C(PathTime, ℂ) × (ℂ × ℝ≥0)
public def boundaryPairFunctional (v : ℝ → ℝ) (p : BoundaryPairData) : ℝ :=
  roundDiskBoundaryPairing (p.1 ∘ projIcc 0 1 zero_le_one) p.2.1 p.2.2 v
public def boundaryCurveTrace (γ : ℝ → ℂ) (hγ : Continuous γ) : C(PathTime, ℂ) :=
  ⟨fun t => γ t, hγ.comp continuous_subtype_val⟩
 theorem boundaryPairFunctional_trace (γ : ℝ → ℂ) (hγ : Continuous γ)
    (c : ℂ) (r : ℝ≥0) (v : ℝ → ℝ) :
    boundaryPairFunctional v (boundaryCurveTrace γ hγ, c, r) =
      roundDiskBoundaryPairing γ c r v := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  change infDist (γ (projIcc 0 1 zero_le_one t)) (closedBall c (r : ℝ)) * deriv v t = _
  rw [coe_projIcc, min_eq_right ht'.2, max_eq_right ht'.1]
 theorem boundaryPairFunctional_lipschitz (v : ℝ → ℝ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ∃ L : ℝ≥0, LipschitzWith L (boundaryPairFunctional v) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (hv.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  refine ⟨⟨3 * M, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  have h := roundDiskBoundaryPairing_stability
    (p.1 ∘ projIcc 0 1 zero_le_one) (q.1 ∘ projIcc 0 1 zero_le_one)
    (p.1.continuous.comp continuous_projIcc) (q.1.continuous.comp continuous_projIcc)
    p.2.1 q.2.1 p.2.2.property q.2.2.property v hv (dist_nonneg (x := p.1) (y := q.1))
    (fun t _ => ContinuousMap.dist_apply_le_dist (projIcc 0 1 zero_le_one t))
    (fun t ht => by simpa only [Real.norm_eq_abs] using hM t ht)
  have hf : dist p.1 q.1 ≤ dist p q := by
    exact le_max_left _ _
  have hc : dist p.2.1 q.2.1 ≤ dist p q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hr : |(p.2.2 : ℝ) - q.2.2| ≤ dist p q := by
    change dist p.2.2 q.2.2 ≤ dist p q
    exact (le_max_right _ _).trans (le_max_right _ _)
  change |boundaryPairFunctional v p - boundaryPairFunctional v q| ≤ 3 * M * dist p q
  have hs : dist p.1 q.1 + dist p.2.1 q.2.1 + |(p.2.2 : ℝ) - q.2.2| ≤ 3 * dist p q := by
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_right hs hM0).trans_eq (by ring))
 theorem continuous_boundaryPairFunctional (v : ℝ → ℝ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) : Continuous (boundaryPairFunctional v) :=
  (boundaryPairFunctional_lipschitz v hv).choose_spec.continuous
public def boundaryExclusionSet (v : ℝ → ℝ) (budget : ℝ) : Set BoundaryPairData :=
  {p | budget < |boundaryPairFunctional v p|}
 theorem isOpen_boundaryExclusionSet (v : ℝ → ℝ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (budget : ℝ) :
    IsOpen (boundaryExclusionSet v budget) :=
  isOpen_lt continuous_const (continuous_boundaryPairFunctional v hv).abs
 theorem boundaryExclusionSet_excludes_stokes_limit
    (γ : ℕ → ℝ → ℂ) (γ₀ : ℝ → ℂ)
    (hγ : ∀ n, Differentiable ℝ (γ n)) (hγ₀ : Continuous γ₀)
    (O : ℕ → Set ℂ) (hO : ∀ n, IsOpen (O n))
    (u : ℕ → ℂ → UnitAddCircle) (hu : ∀ n, FiniteTransfer.SmoothCircleOn (u n) (O n))
    (hγO : ∀ n t, γ n t ∈ O n)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hproj : ∀ n t, (v t : UnitAddCircle) = u n (γ n t))
    (c : ℕ → ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (r : ℕ → ℝ) (r₀ : ℝ≥0) (hr : ∀ n, 0 ≤ r n)
    (hrr : Tendsto r atTop (𝓝 (r₀ : ℝ)))
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e atTop (𝓝 0))
    (hclose : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ n t) (γ₀ t) ≤ e n)
    (L E B : ℝ) (εE εA : ℕ → ℝ)
    (hεE : Tendsto εE atTop (𝓝 0)) (hεA : Tendsto εA atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop,
      |circleFormIntegral (fun z => infDist z (closedBall (c n) (r n))) (u n) (γ n)| ≤
        Real.sqrt Real.pi * L * (E + εE n) + 2 * Real.pi * L * (B + εA n)) :
    (boundaryCurveTrace γ₀ hγ₀, c₀, r₀) ∉
      boundaryExclusionSet v (Real.sqrt Real.pi * L * E + 2 * Real.pi * L * B) := by
  have hb := stokes_boundary_limit_bound γ γ₀ hγ hγ₀ O hO u hu hγO v hv hproj c c₀ hc
    r hr r₀.property hrr e he he0 hclose L E B εE εA hεE hεA hbound
  change ¬ _ < |boundaryPairFunctional v _|
  rw [boundaryPairFunctional_trace]
  exact not_lt_of_ge hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FixedCircuitExclusion ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_smooth_real_circuit_lift
    {O : Set ℂ} (hO : IsOpen O) {w : ℂ → UnitAddCircle} (hw : SmoothCircleOn w O)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγO : ∀ t, γ t ∈ O) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ t, (v t : UnitAddCircle) = w (γ t) := by
  let : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace Set.univ_nonempty
  let : LocallyPathConnectedSpace (univ : Set ℝ) := isOpen_univ.locallyPathConnectedSpace
  have hc : Continuous (w ∘ γ) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (hw.continuousOn.continuousAt (hO.mem_nhds (hγO t))).comp hγ.continuous.continuousAt)
  obtain ⟨v, hv, _, hp⟩ := exists_continuous_circle_lift (w ∘ γ) hc.continuousOn
    (mem_univ 0) ((AddCircle.equivIco (1 : ℝ) 0 (w (γ 0))) : ℝ) (by
      simp only [Function.comp_apply, AddCircle.coe_equivIco])
  have hv' := continuousOn_univ.mp hv
  have hp' : ∀ t, (v t : UnitAddCircle) = w (γ t) := fun t => hp t (mem_univ t)
  exact ⟨v, contDiff_real_lift_along hw hγ hγO hv' hp', hp'⟩
 theorem contDiffOn_distance_from_disk_comp
    {O : Set ℂ} {f : ℂ → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (houtside : ∀ z ∈ O, r < dist (f z) c) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => infDist (f z) (closedBall c r)) O := by
  have hne : ∀ z ∈ O, f z ≠ c := by
    intro z hz h
    have := houtside z hz
    rw [h, dist_self] at this
    linarith
  have hs := (hf.dist ℝ contDiffOn_const hne).sub (contDiffOn_const (c := r))
  apply hs.congr
  intro z hz
  exact infDist_closedBall_of_dist_gt c (f z) hr (houtside z hz)
 theorem circleFormIntegral_eq_boundaryPairFunctional
    {O : Set ℂ} (hO : IsOpen O) {w : ℂ → UnitAddCircle} (hw : SmoothCircleOn w O)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγO : ∀ t, γ t ∈ O)
    (f : ℂ → ℂ) (hf : ContinuousOn f O) (c : ℂ) (r : ℝ≥0)
    (v : ℝ → ℝ) (hv : Continuous v) (hproj : ∀ t, (v t : UnitAddCircle) = w (γ t)) :
    circleFormIntegral (fun z => infDist (f z) (closedBall c (r : ℝ))) w γ =
      boundaryPairFunctional v
        (boundaryCurveTrace (f ∘ γ) (hf.comp_continuous hγ.continuous hγO), c, r) := by
  rw [boundaryPairFunctional_trace,
    circleFormIntegral_eq_real_lift hO hw _ γ (hγ.differentiable (by simp)) hγO v hv hproj]
  rfl
 theorem exists_open_fixed_circuit_exclusion
    {O : Set ℂ} (hO : IsOpen O) {w : ℂ → UnitAddCircle} (hw : SmoothCircleOn w O)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγO : ∀ t, γ t ∈ O)
    (f : ℂ → ℂ) (hf : ContinuousOn f O) (c : ℂ) (r : ℝ≥0) (budget : ℝ)
    (hlower : budget < |circleFormIntegral (fun z => infDist (f z) (closedBall c (r : ℝ))) w γ|) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ t, (v t : UnitAddCircle) = w (γ t)) ∧
      IsOpen (boundaryExclusionSet v budget) ∧
      (boundaryCurveTrace (f ∘ γ) (hf.comp_continuous hγ.continuous hγO), c, r) ∈
        boundaryExclusionSet v budget := by
  obtain ⟨v, hv, hproj⟩ := exists_smooth_real_circuit_lift hO hw hγ hγO
  refine ⟨v, hv, hproj, isOpen_boundaryExclusionSet v hv budget, ?_⟩
  change budget < |boundaryPairFunctional v _|
  rwa [← circleFormIntegral_eq_boundaryPairFunctional hO hw hγ hγO f hf c r v hv.continuous hproj]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCircuitLift ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateData.exists_smooth_circuit_lift
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) (hG : IsOpen G)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hsource : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hmask : ∀ z ∈ frontier (jordanInterior H), Complex.equivRealProdCLM z ∈
      interior (physicalMask π C.mask)) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      ∀ t, (v t : UnitAddCircle) = C.physical (Complex.equivRealProdCLM (γ t)) := by
  let D := Complex.equivRealProdCLM ⁻¹'
    (realChartDomain G ∩ interior (physicalMask π C.mask))
  have hD : IsOpen D := ((isOpen_realChartDomain hG).inter isOpen_interior).preimage
    Complex.equivRealProdCLM.continuous
  have hw : SmoothCircleOn (C.physical ∘ Complex.equivRealProdCLM) D := by
    intro z hz a ha
    exact (C.smooth _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  apply exists_smooth_real_circuit_lift hD hw hγ.smooth
  intro t
  refine ⟨?_, hmask _ (hγ.mem_frontier t)⟩
  change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈ G
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hsource (mem_image_of_mem _ (hγ.mem_frontier t))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SourceStokesExclusion ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
 theorem boundaryExclusionSet_excludes_source_stokes_limit
    (γ : ℕ → ℝ → ℂ) (γ₀ : ℝ → ℂ)
    (hγ : ∀ n, Differentiable ℝ (γ n)) (hγ₀ : Continuous γ₀)
    (O : ℕ → Set ℂ) (hO : ∀ n, IsOpen (O n))
    (u : ℕ → ℂ → UnitAddCircle) (hu : ∀ n, FiniteTransfer.SmoothCircleOn (u n) (O n))
    (hγO : ∀ n t, γ n t ∈ O n)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hproj : ∀ n t, (v t : UnitAddCircle) = u n (γ n t))
    (c : ℕ → ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (r : ℕ → ℝ) (r₀ : ℝ≥0) (hr : ∀ n, 0 ≤ r n)
    (hrr : Tendsto r atTop (𝓝 (r₀ : ℝ)))
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e atTop (𝓝 0))
    (hclose : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ n t) (γ₀ t) ≤ e n)
    (L I B : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop,
      |circleFormIntegral (fun z => infDist z (closedBall (c n) (r n))) (u n) (γ n)| ≤
        Real.sqrt Real.pi * L * (Real.sqrt (I + ε n)) + 2 * Real.pi * L * (B + ε n)) :
    (boundaryCurveTrace γ₀ hγ₀, c₀, r₀) ∉
      boundaryExclusionSet v (Real.sqrt Real.pi * L * Real.sqrt I + 2 * Real.pi * L * B) := by
  have herror : Tendsto (fun n => Real.sqrt (I + ε n) - Real.sqrt I) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto I).comp
      (show Tendsto (fun n => I + ε n) atTop (𝓝 I) from by
        simpa only [add_zero] using tendsto_const_nhds.add hε)).sub_const (Real.sqrt I)
    simpa only [Function.comp_apply, sub_self] using h
  apply boundaryExclusionSet_excludes_stokes_limit γ γ₀ hγ hγ₀ O hO u hu hγO v hv hproj
    c c₀ hc r r₀ hr hrr e he he0 hclose L (Real.sqrt I) B
    (fun n => Real.sqrt (I + ε n) - Real.sqrt I) ε herror hε
  filter_upwards [hbound] with n hn
  have heq : Real.sqrt I + (Real.sqrt (I + ε n) - Real.sqrt I) = Real.sqrt (I + ε n) := by ring
  simpa only [heq] using hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SourceStokesEventual ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
 theorem boundaryExclusionSet_excludes_eventual_source_stokes
    (γ : ℕ → ℝ → ℂ) (γ₀ : ℝ → ℂ) (hγ₀ : Continuous γ₀)
    (O : ℕ → Set ℂ) (u : ℕ → ℂ → UnitAddCircle)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (c : ℕ → ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (r : ℕ → ℝ) (r₀ : ℝ≥0) (hrr : Tendsto r atTop (𝓝 (r₀ : ℝ)))
    (e : ℕ → ℝ) (he0 : Tendsto e atTop (𝓝 0))
    (hvalid : ∀ᶠ n in atTop, Differentiable ℝ (γ n) ∧ IsOpen (O n) ∧
      FiniteTransfer.SmoothCircleOn (u n) (O n) ∧
      (∀ t, γ n t ∈ O n) ∧ (∀ t, (v t : UnitAddCircle) = u n (γ n t)) ∧
      0 ≤ r n ∧ 0 ≤ e n ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (γ n t) (γ₀ t) ≤ e n)
    (L I B : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop,
      |circleFormIntegral (fun z => infDist z (closedBall (c n) (r n))) (u n) (γ n)| ≤
        Real.sqrt Real.pi * L * Real.sqrt (I + ε n) + 2 * Real.pi * L * (B + ε n)) :
    (boundaryCurveTrace γ₀ hγ₀, c₀, r₀) ∉
      boundaryExclusionSet v (Real.sqrt Real.pi * L * Real.sqrt I + 2 * Real.pi * L * B) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (hv.continuous_deriv (by simp)).continuousOn
  have hestimate : ∀ᶠ n in atTop,
      dist (roundDiskBoundaryPairing (γ n) (c n) (r n) v)
        (roundDiskBoundaryPairing γ₀ c₀ (r₀ : ℝ) v) ≤
      (e n + dist (c n) c₀ + |r n - r₀|) * M := by
    filter_upwards [hvalid] with n hn
    obtain ⟨hdγ, _, _, _, _, hr, he, hclose⟩ := hn
    rw [Real.dist_eq]
    exact roundDiskBoundaryPairing_stability
      (γ n) γ₀ hdγ.continuous hγ₀ (c n) c₀ (s := (r₀ : ℝ)) hr r₀.property v hv he hclose
      (fun t ht => by simpa only [Real.norm_eq_abs] using hM t ht)
  have herror : Tendsto (fun n => (e n + dist (c n) c₀ + |r n - r₀|) * M) atTop (𝓝 0) := by
    simpa only [dist_self, sub_self, abs_zero, add_zero, zero_add, zero_mul] using
      ((he0.add (hc.dist (tendsto_const_nhds (x := c₀)))).add
        (hrr.sub (tendsto_const_nhds (x := (r₀ : ℝ)))).abs).mul_const M
  have hpair : Tendsto (fun n => roundDiskBoundaryPairing (γ n) (c n) (r n) v) atTop
      (𝓝 (roundDiskBoundaryPairing γ₀ c₀ (r₀ : ℝ) v)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) hestimate herror)
  have hpairbound : ∀ᶠ n in atTop,
      |roundDiskBoundaryPairing (γ n) (c n) (r n) v| ≤
        Real.sqrt Real.pi * L * Real.sqrt (I + ε n) + 2 * Real.pi * L * (B + ε n) := by
    filter_upwards [hvalid, hbound] with n hn hb
    obtain ⟨hdγ, hO, hu, hγO, hproj, _, _, _⟩ := hn
    rwa [circleFormIntegral_eq_roundBoundaryPairing (O n) hO (u n) hu (γ n)
      hdγ hγO v hv.continuous hproj (c n) (r n)] at hb
  have hsum : Tendsto (fun n => I + ε n) atTop (𝓝 I) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε
  have hsqrt := (Real.continuous_sqrt.tendsto I).comp hsum
  have hbudget : Tendsto
      (fun n => Real.sqrt Real.pi * L * Real.sqrt (I + ε n) + 2 * Real.pi * L * (B + ε n))
      atTop (𝓝 (Real.sqrt Real.pi * L * Real.sqrt I + 2 * Real.pi * L * B)) := by
    simpa only [Function.comp_apply, add_zero] using
      (hsqrt.const_mul (Real.sqrt Real.pi * L)).add
        ((tendsto_const_nhds.add hε).const_mul (2 * Real.pi * L))
  change ¬ _ < |boundaryPairFunctional v _|
  rw [boundaryPairFunctional_trace]
  exact not_lt_of_ge (le_of_tendsto_of_tendsto hpair.abs hbudget hpairbound)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.CircuitUniformError ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_circuit_uniform_error
    (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : TendstoUniformlyOn f g atTop (Icc (0 : ℝ) 1)) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (f n t) (g t) ≤ e n := by
  classical
  let D (n : ℕ) := (fun t => dist (f n t) (g t)) '' Icc (0 : ℝ) 1
  have hD (n) : (D n).Nonempty := ⟨dist (f n 0) (g 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  let e (n : ℕ) := if h : BddAbove (D n) then sSup (D n) else 0
  have he (n) : 0 ≤ e n := by
    by_cases h : BddAbove (D n)
    · exact (dist_nonneg : 0 ≤ dist (f n 0) (g 0)).trans
        (by simp only [e, dif_pos h]; exact le_csSup h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    · simp only [e, dif_neg h, le_refl]
  have hε (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (f n t) (g t) < δ := by
    simpa only [dist_comm] using (Metric.tendstoUniformlyOn_iff.mp hf δ hδ)
  have hbounded {n : ℕ} {δ : ℝ}
      (h : ∀ t ∈ Icc (0 : ℝ) 1, dist (f n t) (g t) < δ) : BddAbove (D n) := by
    refine ⟨δ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (h t ht).le
  refine ⟨e, he, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hε (δ / 2) (half_pos hδ)] with n hn
    have hnB := hbounded hn
    have hle : e n ≤ δ / 2 := by
      simp only [e, dif_pos hnB]
      exact csSup_le (hD n) (by rintro _ ⟨t, ht, rfl⟩; exact (hn t ht).le)
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (he n)] using
      (hle.trans_lt (half_lt_self hδ))
  · filter_upwards [hε 1 zero_lt_one] with n hn t ht
    simp only [e, dif_pos (hbounded hn)]
    exact le_csSup (hbounded hn) ⟨t, ht, rfl⟩
 theorem tendstoUniformlyOn_retained_circuit
    (f : ℕ → Sphere → Sphere) (F : ℂ → ℂ) {G : Set Sphere}
    (hf : TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f n (z : Sphere))) F atTop
      (((↑) : ℂ → Sphere) ⁻¹' G))
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) :
    TendstoUniformlyOn (fun n t => finiteCoord (f n (γ t : Sphere))) (F ∘ γ) atTop
      (Icc (0 : ℝ) 1) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  exact hf.comp γ (fun t _ => hG (mem_image_of_mem _ (hγ.mem_frontier t)))
    hγ.smooth.continuous.continuousOn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MixedStokesLimit ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MixedModelExhaustion.excludes_source_stokes_limit
    {S C : Type*} [LinearOrder C]
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) (j : C)
    (hmask : ∀ z ∈ frontier (jordanInterior H), Complex.equivRealProdCLM z ∈
      interior (physicalMask π (data j).mask))
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hproj : ∀ t, (v t : UnitAddCircle) = (data j).physical (Complex.equivRealProdCLM (γ t)))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn
      (fun n (z : ℂ) => finiteCoord ((M.stages (k n)).model.forward (z : Sphere))) F atTop
      (((↑) : ℂ → Sphere) ⁻¹' G))
    (c : ℕ → ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (r : ℕ → ℝ) (r₀ : ℝ≥0) (hr : ∀ n, 0 ≤ r n) (hrr : Tendsto r atTop (𝓝 (r₀ : ℝ)))
    (L I B : ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop,
      |circleFormIntegral (fun z => infDist z (closedBall (c n) (r n)))
        (fun z => sphereRealFunction ((M.stages (k n)).model.functions (M.coordinateIndex j (k n)))
          ((M.stages (k n)).model.inverse (z : Sphere)))
        (fun t => finiteCoord ((M.stages (k n)).model.forward (γ t : Sphere)))| ≤
      Real.sqrt Real.pi * L * Real.sqrt (I + ε (k n)) + 2 * Real.pi * L * (B + ε (k n))) :
    (boundaryCurveTrace (F ∘ γ) (hF.comp_continuous hγ.smooth.continuous
      (fun t => hG (mem_image_of_mem _ (hγ.mem_frontier t)))), c₀, r₀) ∉
      boundaryExclusionSet v (Real.sqrt Real.pi * L * Real.sqrt I + 2 * Real.pi * L * B) := by
  let γn := fun n t => finiteCoord ((M.stages (k n)).model.forward (γ t : Sphere))
  let un := fun n (z : ℂ) => sphereRealFunction
    ((M.stages (k n)).model.functions (M.coordinateIndex j (k n)))
    ((M.stages (k n)).model.inverse (z : Sphere))
  let W := fun n => Complex.equivRealProdCLM ⁻¹'
    (M.stages (k n)).toMaskedCoordinateStage.targetMask (M.coordinateIndex j (k n))
  have hg₀ := hF.comp_continuous hγ.smooth.continuous
    (fun t => hG (mem_image_of_mem _ (hγ.mem_frontier t)))
  obtain ⟨e, he, he0, hclose⟩ := exists_circuit_uniform_error γn (F ∘ γ)
    (tendstoUniformlyOn_retained_circuit (fun n => (M.stages (k n)).model.forward)
      F hlim H γ hγ hG)
  apply boundaryExclusionSet_excludes_eventual_source_stokes γn (F ∘ γ) hg₀ W un v hv
    c c₀ hc r r₀ hrr e he0 ?_ L I B (fun n => ε (k n)) (hε.comp hk) hbound
  filter_upwards [hk (M.eventually_circuit_smooth_in_mask H γ hγ hG j hmask),
    hk (M.eventually_circuit_values H γ hγ hG j), hclose] with n hn hvn hcn
  have ht := (M.stages (k n)).model.transported (M.coordinateIndex j (k n))
  refine ⟨hn.1.differentiable (by simp), ht.1.preimage Complex.equivRealProdCLM.continuous,
    ?_, hn.2, ?_, hr n, he n, hcn⟩
  · intro z hz a ha
    have hh := (ht.2.1 _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
    simpa only [un, sphereRealFunction, sphereRealMap, Function.comp_def,
      ContinuousLinearEquiv.symm_apply_apply] using hh
  · intro t
    exact (hproj t).trans (hvn t).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MixedCollarStokes ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MixedModelExhaustion.eventually_source_collar_stokes
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {S C : Type*} [LinearOrder C]
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hH : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 4 * M.real.radius)
    (j : C)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (data j).mask))
    (a : ∀ n, TerminalComponentAssignment (M.stages n).terminals.H
      (M.stages n).model.forward (M.stages n).model.domain)
    (s : ∀ n, (M.stages n).indices)
    (hs : ∀ᶠ n in atTop, (s n : S) = (data j).singular)
    (hcap : ∀ᶠ n in atTop, closedTerminalCap ((M.stages n).terminals.H (s n)) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior H)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (c : ℕ → ℂ) (r : ℕ → ℝ)
    (hdisks : ∀ᶠ n in atTop,
      connectedComponentIn (M.stages (k n)).model.domainᶜ ((a (k n)).point (s (k n))) =
        ((↑) : ℂ → Sphere) '' closedBall (c n) (r n)) :
    ∀ᶠ n in atTop,
      |circleFormIntegral (fun z => infDist z (closedBall (c n) (r n)))
        (fun z => sphereRealFunction ((M.stages (k n)).model.functions (M.coordinateIndex j (k n)))
          ((M.stages (k n)).model.inverse (z : Sphere)))
        (fun t => finiteCoord ((M.stages (k n)).model.forward (γ t : Sphere)))| ≤
      Real.sqrt Real.pi * (5 * M.real.radius) * Real.sqrt
        ((∫ x in realChartDomain G ∩ physicalMask π (data j).mask,
          fieldEnergy (circleGradient (data j).physical) (fun x => sphericalMetricFactor x • 1) x) + ε (k n)) +
      2 * Real.pi * (5 * M.real.radius) * (Real.sqrt
        (∑' t : {t : S // t ≠ (data j).singular}, ((data j).upper t - (data j).lower t) ^ 2) + ε (k n)) := by
  have hK : IsCompact (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) :=
    ((isCompact_closure_jordanInterior H).of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image OnePoint.continuous_coe
  filter_upwards [hk (M.eventually_all_image_collar_bounds harea H hbd hH),
    hk (M.coordinateIndex_eventually j), hk (M.real.eventually_core_contains hK hbd),
    hk hs, hk hcap, hdisks] with n hbounds hj hcore hsn hcn hdn
  change M.label (k n) (M.coordinateIndex j (k n)) = j at hj
  change (s (k n) : S) = (data j).singular at hsn
  have hretain : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆
      openCompletedRegion (M.stages (k n)).terminals.H := by
    rintro _ ⟨z, hz, rfl⟩
    apply (M.stages (k n)).core_model
    apply (coe_mem_sphericalCore _ _).mpr
    apply interior_subset ((M.stages (k n)).core_contains ?_)
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ M.real.cores (k n)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hcore (mem_image_of_mem _ hz)
  have hi : OnePoint.infty ∈ (M.stages (k n)).model.domain := by
    rw [← (M.stages (k n)).model.principal.1]
    exact (M.stages (k n)).model.equivalence.mapsTo
      ((M.stages (k n)).core_model (infty_mem_sphericalCore (M.stages (k n)).core))
  obtain ⟨cn, rn, hrn, hends, hdn', hext⟩ :=
    (a (k n)).exists_disk_coordinates (M.stages (k n)).model.circle_domain hi
  have heq : closedBall (cn (s (k n))) (rn (s (k n))) = closedBall (c n) (r n) :=
    Set.image_injective.mpr OnePoint.coe_injective ((hends (s (k n))).symm.trans hdn)
  have hb := (M.stages (k n)).toMaskedCoordinateStage.source_collar_stokes_bound hgreen hsch
    hG hinf hπ d.labels_injective d.labels_dust (M.stages (k n)).real.metric_conformal
    (M.coordinateIndex j (k n)) (a (k n)) cn rn hrn hends hdn' hext H γ hγ.toRegular hretain
    (by simpa only [hj] using hmask) (s (k n)) (by simpa only [hj] using hsn) hcn
    (mul_nonneg (by norm_num) M.real.radius_pos.le)
    (fun J hJ => subset_closure.trans (hbounds J hJ))
  rw [hj] at hb
  simpa only [heq] using hb
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.MixedMarkedModels ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S C : Type*} [LinearOrder C]
  {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ}
  {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
  {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
namespace MixedModelExhaustion
variable (M : MixedModelExhaustion d data retained O ε ρ)
 public def markIndex (n : ℕ) (s : S) : (M.stages n).indices :=
  ⟨(M.real.markIndex n s).val, by rw [M.same_indices n]; exact (M.real.markIndex n s).property⟩
 theorem eventually_markIndex (s : S) : ∀ᶠ n in atTop, (M.markIndex n s : S) = s :=
  M.real.eventually_markIndex s
 theorem core_model (n : ℕ) : M.real.cores n ⊆ openCompletedRegion (M.stages n).terminals.H := by
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact (M.stages n).core_model (infty_mem_sphericalCore (M.stages n).core)
  | coe z =>
    apply (M.stages n).core_model
    apply (coe_mem_sphericalCore _ _).mpr
    apply interior_subset ((M.stages n).core_contains ?_)
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ M.real.cores n
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hp
 theorem eventually_sourceMark_captured (s : S) :
    ∀ᶠ n in atTop, d.sourceMark s ∈
      closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) := by
  have hinf : OnePoint.infty ∈ G :=
    M.real.core_source 0 (M.real.plane_core 0 (Or.inr rfl))
  have hq : d.sourceMark s ≠ OnePoint.infty := by
    intro he
    exact d.sourceMark_outside s (he ▸ hinf)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hq
  filter_upwards [M.eventually_markIndex s] with n hn
  refine ⟨z, subset_closure ((M.stages n).terminals.fiber_subset (M.markIndex n s) ?_), hz⟩
  change π (z : Sphere) = σ (M.markIndex n s)
  rw [hn, hz]
  exact d.sourceMark_image s
 theorem eventually_marked_cap_subset (s : S) {W : Set Sphere}
    (hO : ∀ᶠ n in atTop, O n s ⊆ W) :
    ∀ᶠ n in atTop, closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) ⊆ π ⁻¹' W := by
  filter_upwards [M.eventually_markIndex s, hO] with n hn hOn
  rintro p ⟨z, hz, rfl⟩
  have h := (M.stages n).terminals.closure_subset (M.markIndex n s) hz
  change π (z : Sphere) ∈ O n (M.markIndex n s) at h
  rw [hn] at h
  exact hOn h
end MixedModelExhaustion
 theorem MixedModelExhaustion.eventually_marked_cap_in_nhds
    {ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ)
    (s : S) {W : Set Sphere} (hW : W ∈ 𝓝 (σ s)) :
    ∀ᶠ n in atTop, closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) ⊆ π ⁻¹' W :=
  M.eventually_marked_cap_subset s (markedNeighborhoods_shrink σ s hW)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.AssignedParameterLimits ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem exists_normalized_limit_with_assigned_parameters
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (hzero : HurwitzZeroFreeLimit)
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : ℕ → Type*} [∀ n, Finite (I n)] (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (hTd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (T n i))))
    (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hV : ∀ n, IsCircleDomain (V n))
    {D : ℕ → Set ℂ} (hD : ∀ n, IsOpen (D n))
    (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hDQ : ∀ n z, z ∈ D n → (z : Sphere) ∈ openCompletedRegion (T n))
    (hcore : ∀ n, IsConformalOn (f n) (((↑) : ℂ → Sphere) '' D n))
    {R : ℝ} (hR : 0 < R)
    (hsource : ∀ n, ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ openCompletedRegion (T n))
    (hconf : ∀ n, IsConformalOn (f n)
      ((((↑) : ℂ → Sphere) '' closedBall 0 R)ᶜ))
    (hnorm : ∀ n, IsPrincipalNormalized (f n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0)
    {G : Set Sphere} (hG : IsOpen G) (hGc : IsConnected G)
    (hGdef : ((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty} = G)
    {B : Type*} [Countable B] (q : B → Sphere) (hq : ∀ b, q b ∈ Gᶜ)
    (t : (n : ℕ) → B → I n)
    (hmark : ∀ b, ∀ᶠ n in atTop, q b ∈ closedTerminalCap (T n (t n b))) :
    ∃ (a : ∀ n, TerminalComponentAssignment (T n) (f n) (V n))
      (s : ℕ → ℕ) (F : ℂ → ℂ) (c : B → ℂ) (r : B → ℝ)
      (C : ℕ → SmoothJordanCore G) (J : (j : ℕ) → Fin (C j).count → ℂ ≃ₜ ℂ),
      StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f (s n) (z : Sphere))) F
        atTop (((↑) : ℂ → Sphere) ⁻¹' G) ∧
      IsPrincipalNormalized (extendAtInfinity F) ∧
      IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G) ∧
      (∀ b, ‖c b‖ ≤ 3 * R ∧ r b ∈ Icc 0 (3 * R)) ∧
      (∀ j, (C j).carrier ⊆ interior (C (j + 1)).carrier) ∧
      (⋃ j, interior (C j).carrier) = G ∧
      (∀ j i, extendAtInfinity F ''
        (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C j).disk i))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J j i))) ∧
      (∀ j, Pairwise (Disjoint on fun i => closure (jordanInterior (J j i)))) ∧
      (∀ j, (extendAtInfinity F '' (C j).carrier)ᶜ =
        ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J j i)) ∧
      (∀ j i, extendAtInfinity F '' (G ∩
        (((↑) : ℂ → Sphere) '' jordanInterior ((C j).disk i))) =
        (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J j i))) ∧
      (∀ b, ∃ (d : (j : ℕ) → Fin (C j).count) (p : Sphere), p ∈ (extendAtInfinity F '' G)ᶜ ∧
        connectedComponentIn Gᶜ (q b) = ⋂ j, closedTerminalCap ((C j).disk (d j)) ∧
        connectedComponentIn (extendAtInfinity F '' G)ᶜ p = ⋂ j, closedTerminalCap (J j (d j)) ∧
        ((↑) : ℂ → Sphere) '' closedBall (c b) (r b) ⊆
          connectedComponentIn (extendAtInfinity F '' G)ᶜ p ∧
        Tendsto (fun n => hausdorffDist
          (finiteCoord '' connectedComponentIn (V (s n))ᶜ ((a (s n)).point (t (s n) b)))
          (closedBall (c b) (r b))) atTop (𝓝 0)) ∧
      ∃ (cn : ℕ → B → ℂ) (rn : ℕ → B → ℝ),
        (∀ n b, ‖cn n b‖ ≤ 3 * R ∧ rn n b ∈ Icc 0 (3 * R)) ∧
        (∀ b, ∀ᶠ n in atTop, connectedComponentIn (V (s n))ᶜ ((a (s n)).point (t (s n) b)) =
          ((↑) : ℂ → Sphere) '' closedBall (cn n b) (rn n b)) ∧
        (∀ b, Tendsto (fun n => cn n b) atTop (𝓝 (c b))) ∧
        (∀ b, Tendsto (fun n => rn n b) atTop (𝓝 (r b))) := by
  classical
  have hex (n : ℕ) : Nonempty (TerminalComponentAssignment (T n) (f n) (V n)) :=
    exists_terminal_component_assignment hsard hschoenflies (T n) (hTd n)
      (heq n) (hV n).1 (hnorm n).1
  let a (n : ℕ) := Classical.choice (hex n)
  obtain ⟨s, F, c, r, hs, hl, hn, he, hb, hh, _, cn, rn, hbn, hdisks, hc, hr⟩ :=
    exists_normalized_marked_sphere_limit_with_parameters harea hmontel hhurwitz hzero
      f fi (fun n => openCompletedRegion (T n)) V heq hV hD hconn hmono hDQ hcore
      hR hsource hconf hnorm hext (fun n b => (a n).point (t n b))
      (fun b => Eventually.of_forall fun n => (a n).outside (t n b))
  rw [hGdef] at he
  have hchart : ((↑) : ℂ → Sphere) ⁻¹' G = ⋃ n, D n := by
    rw [← hGdef]
    ext z
    simp
  rw [← hchart] at hl
  have hinf : OnePoint.infty ∈ G := hGdef ▸ Or.inr rfl
  have hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G) := by
    intro z hz
    have hh' := continuousAt_finite_part_of_conformalAt (he.1 _ hz)
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using hh'.continuousWithinAt
  obtain ⟨C, J, hstrict, hcover, hJd, hJe, hboundary, hside⟩ :=
    exists_matched_jordan_exhaustion hsard hschoenflies hG hGc hinf
      he.1 he.bijOn.injOn hn.1
  refine ⟨a, s, F, c, r, C, J, hs, hl, hn, he, hb, hstrict, hcover, hboundary,
    hJd, hJe, hside, ?_, cn, rn, hbn, hdisks, hc, hr⟩
  intro b
  obtain ⟨d, p, hp, hsrc, htgt, _⟩ := corresponding_target_end_of_source
    hG he.1 he.bijOn.injOn C J hstrict hcover hJd hJe hboundary hside (hq b)
  have hqd (j : ℕ) : q b ∈ ((↑) : ℂ → Sphere) '' jordanInterior ((C j).disk (d j)) := by
    apply (C j).omitted_point_mem_side (hq b)
    exact mem_iInter.mp (hsrc ▸ mem_connectedComponentIn (hq b)) j
  have hretain (j : ℕ) : ∀ᶠ n in atTop, (C j).carrier ⊆ openCompletedRegion (T (s n)) := by
    have hret := eventually_compact_subset_model hD hmono hDQ hsource (C j).isCompact
      ((C j).subset.trans (by rw [hGdef]))
    exact hs.tendsto_atTop hret
  refine ⟨d, p, hp, hsrc, htgt, ?_, hh b⟩
  exact marked_limit_subset_corresponding_component
    (fun n => T (s n)) (fun n => f (s n)) (fun n => fi (s n)) (fun n => V (s n))
    (fun n => a (s n)) (fun n => heq (s n)) (fun n => (hnorm (s n)).1)
    C d (fun j => J j (d j)) hretain (fun n => t (s n) b) hqd
    (hs.tendsto_atTop (hmark b)) F hF hl (fun j => hboundary j (d j)) htgt
    (fun n => (hbn n b).2.1) (hb b).2.1 (hc b) (hr b) (hdisks b)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MixedAssignedLimit ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure AssignedMixedModelLimit {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} {d : CountableRealCoordinates G π σ}
    {C : Type*} [LinearOrder C] {data : C → MaskedCoordinateData G d.source π σ}
    {retained : ℕ → C} {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ) where
  assignment : ∀ n, TerminalComponentAssignment (M.stages n).terminals.H
    (M.stages n).model.forward (M.stages n).model.domain
  subsequence : ℕ → ℕ
  function : ℂ → ℂ
  center : S → ℂ
  radius : S → ℝ
  cores : ℕ → SmoothJordanCore G
  contours : ∀ j, Fin (cores j).count → ℂ ≃ₜ ℂ
  strict : StrictMono subsequence
  converges : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
    finiteCoord ((M.stages (subsequence n)).model.forward (z : Sphere))) function
    atTop (((↑) : ℂ → Sphere) ⁻¹' G)
  normalized : IsPrincipalNormalized (extendAtInfinity function)
  conformal : IsConformalEquivalence (extendAtInfinity function) G (extendAtInfinity function '' G)
  bounds : ∀ s, ‖center s‖ ≤ 3 * M.real.radius ∧ radius s ∈ Icc 0 (3 * M.real.radius)
  nested : ∀ j, (cores j).carrier ⊆ interior (cores (j + 1)).carrier
  exhausts : (⋃ j, interior (cores j).carrier) = G
  boundary : ∀ j i, extendAtInfinity function ''
    (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((cores j).disk i))) =
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior (contours j i))
  disjoint : ∀ j, Pairwise (Disjoint on fun i => closure (jordanInterior (contours j i)))
  image_core : ∀ j, (extendAtInfinity function '' (cores j).carrier)ᶜ =
    ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (contours j i)
  side : ∀ j i, extendAtInfinity function ''
    (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((cores j).disk i))) =
    (extendAtInfinity function '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior (contours j i))
  marked : ∀ s, ∃ (index : ∀ j, Fin (cores j).count) (p : Sphere),
    p ∈ (extendAtInfinity function '' G)ᶜ ∧
    connectedComponentIn Gᶜ (d.sourceMark s) = ⋂ j, closedTerminalCap ((cores j).disk (index j)) ∧
    connectedComponentIn (extendAtInfinity function '' G)ᶜ p =
      ⋂ j, closedTerminalCap (contours j (index j)) ∧
    ((↑) : ℂ → Sphere) '' closedBall (center s) (radius s) ⊆
      connectedComponentIn (extendAtInfinity function '' G)ᶜ p ∧
    Tendsto (fun n => hausdorffDist
      (finiteCoord '' connectedComponentIn (M.stages (subsequence n)).model.domainᶜ
        ((assignment (subsequence n)).point (M.markIndex (subsequence n) s)))
      (closedBall (center s) (radius s))) atTop (𝓝 0)
  disk_center : ℕ → S → ℂ
  disk_radius : ℕ → S → ℝ
  disk_bounds : ∀ n s, ‖disk_center n s‖ ≤ 3 * M.real.radius ∧
    disk_radius n s ∈ Icc 0 (3 * M.real.radius)
  disk_eq : ∀ s, ∀ᶠ n in atTop,
    connectedComponentIn (M.stages (subsequence n)).model.domainᶜ
      ((assignment (subsequence n)).point (M.markIndex (subsequence n) s)) =
        ((↑) : ℂ → Sphere) '' closedBall (disk_center n s) (disk_radius n s)
  center_tendsto : ∀ s, Tendsto (fun n => disk_center n s) atTop (𝓝 (center s))
  radius_tendsto : ∀ s, Tendsto (fun n => disk_radius n s) atTop (𝓝 (radius s))
 theorem MixedModelExhaustion.exists_assigned_limit
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {S : Type*} [Countable S] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {C : Type*} [LinearOrder C] {data : C → MaskedCoordinateData G d.source π σ}
    {retained : ℕ → C} {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained O ε ρ) (hG : IsOpen G) (hconn : IsConnected G) :
    Nonempty (AssignedMixedModelLimit M) := by
  let _ : ∀ n, Fintype (M.stages n).indices := fun n => (M.stages n).indices_finite.fintype
  have hconf (n : ℕ) : IsConformalOn (M.stages n).model.forward (M.real.cores n) := by
    rw [M.same_forward n]
    exact M.real.core_conformal n
  obtain ⟨a, s, F, c, r, K, J, hs, hl, hn, he, hb, hnest, hcover, hboundary,
      hdisj, himage, hside, hmark, cn, rn, hbn, hdisks, hcl, hrl⟩ :=
    exists_normalized_limit_with_assigned_parameters harea hmontel hhurwitz hzero hsard hsch
      (fun n => (M.stages n).terminals.H) (fun n => (M.stages n).terminals.disjoint_closures)
      (fun n => (M.stages n).model.forward) (fun n => (M.stages n).model.inverse)
      (fun n => (M.stages n).model.domain) (fun n => (M.stages n).model.equivalence)
      (fun n => (M.stages n).model.circle_domain) M.real.plane_open M.real.plane_connected
      M.real.plane_monotone
      (fun n z hz => M.core_model n (M.real.plane_core n (Or.inl ⟨z, hz, rfl⟩)))
      (fun n => (hconf n).mono (fun _ hp => M.real.plane_core n (Or.inl hp)))
      M.real.radius_pos (fun n => (M.real.exterior_core n).trans (M.core_model n))
      (fun n => (hconf n).mono
        ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.real.exterior_core n)))
      (fun n => (M.stages n).model.principal) M.real.exterior_plane hG hconn M.real.exhausts
      d.sourceMark d.sourceMark_outside M.markIndex M.eventually_sourceMark_captured
  exact ⟨⟨a, s, F, c, r, K, J, hs, hl, hn, he, hb, hnest, hcover, hboundary,
    hdisj, himage, hside, hmark, cn, rn, hbn, hdisks, hcl, hrl⟩⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AssignedCollarExclusion ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MixedModelExhaustion.eventually_marked_cap_in_open
    {S C : Type*} [LinearOrder C] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C} {ρ : ℕ → ℝ}
    (M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ)
    (hclosed : IsClosedMap π) (s : S) {A : Set Sphere} (hA : IsOpen A)
    (hfiber : π ⁻¹' {σ s} ⊆ A) :
    ∀ᶠ n in atTop, closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) ⊆ A := by
  let W := (π '' Aᶜ)ᶜ
  have hW : IsOpen W := (hclosed _ hA.isClosed_compl).isOpen_compl
  have hs : σ s ∈ W := by
    rintro ⟨p, hp, he⟩
    exact hp (hfiber he)
  have hpre : π ⁻¹' W ⊆ A := by
    intro p hp
    by_contra hn
    exact hp (mem_image_of_mem _ hn)
  exact (M.eventually_marked_cap_in_nhds s (hW.mem_nhds hs)).mono fun _ hn => hn.trans hpre
 theorem AssignedMixedModelLimit.continuousOn
    {S C : Type*} [LinearOrder C] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
    {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained O ε ρ}
    (L : AssignedMixedModelLimit M) : ContinuousOn L.function (((↑) : ℂ → Sphere) ⁻¹' G) := by
  intro z hz
  have h := continuousAt_finite_part_of_conformalAt (L.conformal.1 _ hz)
    (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
  simpa only [extendAtInfinity_coe, finiteCoord_coe] using h.continuousWithinAt
 public def MaskedCoordinateData.sourceStokesBudget
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) (R : ℝ) : ℝ :=
  Real.sqrt Real.pi * R * Real.sqrt
    (∫ x in realChartDomain G ∩ physicalMask π C.mask,
      fieldEnergy (circleGradient C.physical) (fun x => sphericalMetricFactor x • 1) x) +
  2 * Real.pi * R * Real.sqrt
    (∑' t : {t : S // t ≠ C.singular}, (C.upper t - C.lower t) ^ 2)
 theorem AssignedMixedModelLimit.excludes_source_collar
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {S C : Type*} [LinearOrder C] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C} {ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ}
    (L : AssignedMixedModelLimit M)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hH : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 4 * M.real.radius)
    (j : C)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (data j).mask))
    (hfiber : π ⁻¹' {σ (data j).singular} ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ t, (v t : UnitAddCircle) = (data j).physical (Complex.equivRealProdCLM (γ t))) :
    (boundaryCurveTrace (L.function ∘ γ) (L.continuousOn.comp_continuous hγ.smooth.continuous
      (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t)))), L.center (data j).singular,
        (⟨L.radius (data j).singular, (L.bounds _).2.1⟩ : ℝ≥0)) ∉
      boundaryExclusionSet v ((data j).sourceStokesBudget (5 * M.real.radius)) := by
  have hm : ∀ z ∈ frontier (jordanInterior H), Complex.equivRealProdCLM z ∈
      interior (physicalMask π (data j).mask) := by
    intro z hz
    apply hmask
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈
      closedTerminalCap H
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_image_of_mem _ (frontier_subset_closure hz)
  have hcap := M.eventually_marked_cap_in_open hclosed (data j).singular
    (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)) hfiber
  have hb := M.eventually_source_collar_stokes hgreen hsch harea hG hinf hπ H γ hγ hbd hH j
    hmask L.assignment (fun n => M.markIndex n (data j).singular)
    (M.eventually_markIndex _) hcap L.subsequence L.strict.tendsto_atTop
    (fun n => L.disk_center n (data j).singular) (fun n => L.disk_radius n (data j).singular)
    (L.disk_eq _)
  exact M.excludes_source_stokes_limit H γ hγ hbd j hm v hv hp
    L.subsequence L.strict.tendsto_atTop L.function L.continuousOn L.converges
    (fun n => L.disk_center n (data j).singular) (L.center _) (L.center_tendsto _)
    (fun n => L.disk_radius n (data j).singular) ⟨L.radius _, (L.bounds _).2.1⟩
    (fun n => (L.disk_bounds n _).2.1) (L.radius_tendsto _) (5 * M.real.radius) _ _
    modelError_tendsto hb
 theorem AssignedMixedModelLimit.source_collar_integral_le
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {S C : Type*} [LinearOrder C] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C} {ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ}
    (L : AssignedMixedModelLimit M)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hH : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 4 * M.real.radius)
    (j : C)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (data j).mask))
    (hfiber : π ⁻¹' {σ (data j).singular} ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H)
    : |circleFormIntegral
        (fun z => infDist (L.function z) (closedBall (L.center (data j).singular) (L.radius (data j).singular)))
        ((data j).physical ∘ Complex.equivRealProdCLM) γ| ≤
      (data j).sourceStokesBudget (5 * M.real.radius) := by
  let W := Complex.equivRealProdCLM ⁻¹'
    (realChartDomain G ∩ interior (physicalMask π (data j).mask))
  have hW : IsOpen W := ((isOpen_realChartDomain hG).inter isOpen_interior).preimage
    Complex.equivRealProdCLM.continuous
  have hγW : ∀ t, γ t ∈ W := by
    intro t
    refine ⟨?_, ?_⟩
    · change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈ G
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hbd (mem_image_of_mem _ (hγ.mem_frontier t))
    · apply hmask
      change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈
        closedTerminalCap H
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact mem_image_of_mem _ (frontier_subset_closure (hγ.mem_frontier t))
  have hu : SmoothCircleOn ((data j).physical ∘ Complex.equivRealProdCLM) W := by
    intro z hz a ha
    exact ((data j).smooth _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  obtain ⟨v, hv, hp⟩ := exists_smooth_real_circuit_lift hW hu hγ.smooth hγW
  have hex := L.excludes_source_collar hgreen hsch harea hG hinf hπ hclosed H γ hγ hbd hH j
    hmask hfiber v hv hp
  have hFW : ContinuousOn L.function W := L.continuousOn.mono (by
    intro z hz
    have hzG := hz.1
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ G at hzG
    rw [ContinuousLinearEquiv.symm_apply_apply] at hzG
    change (z : Sphere) ∈ G
    exact hzG)
  have he := circleFormIntegral_eq_boundaryPairFunctional hW hu hγ.smooth hγW L.function hFW
    (L.center (data j).singular) ⟨L.radius (data j).singular, (L.bounds _).2.1⟩ v hv.continuous hp
  change circleFormIntegral
    (fun z => infDist (L.function z) (closedBall (L.center (data j).singular) (L.radius (data j).singular)))
    ((data j).physical ∘ Complex.equivRealProdCLM) γ = _ at he
  rw [he]
  exact le_of_not_gt hex
end CircleDomainRigidity.FiniteTransfer
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m16 : Prop := Continuous OAI.CircleDomainRigidity.closedDiskClamp
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m16
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
