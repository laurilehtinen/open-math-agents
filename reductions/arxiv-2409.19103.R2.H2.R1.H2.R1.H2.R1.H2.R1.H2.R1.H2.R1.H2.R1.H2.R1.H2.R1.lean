import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Topology.NestedJordanLimits ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem eventually_nested_jordanInteriors_of_anchor
    (H K : ℂ ≃ₜ ℂ) (Hn Kn : ℕ → ℂ ≃ₜ ℂ)
    (γ δ : Circle → ℂ) (γn δn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγfront : range γ = frontier (jordanInterior H))
    (hδfront : range δ = frontier (jordanInterior K))
    (hγn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (Hn n)))
    (hδn : ∀ᶠ n in atTop, range (δn n) = frontier (jordanInterior (Kn n)))
    (hγlim : TendstoUniformly γn γ atTop) (hδlim : TendstoUniformly δn δ atTop)
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {z : ℂ} {zn : ℕ → ℂ} (hz : z ∈ jordanInterior K)
    (hzn : Tendsto zn atTop (𝓝 z))
    (hanchor : ∀ᶠ n in atTop, zn n ∈ jordanInterior (Kn n)) :
    ∀ᶠ n in atTop, closure (jordanInterior (Hn n)) ⊆ jordanInterior (Kn n) := by
  obtain ⟨r, hr, hrsub, _⟩ := exists_disjoint_jordan_enlargements (fun _ : Unit => H)
    (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim)
    (fun _ => jordanInterior K) (fun _ => jordanInterior_isOpen K) (fun _ => hHK)
  let r₀ := r Unit.unit
  let C := H '' closedBall (0 : ℂ) r₀
  let O := H '' ball (0 : ℂ) r₀
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) r₀).image H.continuous
  have hO : IsOpen O := H.isOpenMap _ isOpen_ball
  have hCO : O ⊆ C := image_mono ball_subset_closedBall
  have hHC : closure (jordanInterior H) ⊆ O := by
    rw [closure_jordanInterior]
    exact image_mono (closedBall_subset_ball (hr Unit.unit))
  have hCK : C ⊆ jordanInterior K := hrsub Unit.unit
  have hinner := eventually_jordan_fill_subset_open H Hn γ γn hγ hγfront hγn hγlim hO hHC
  have houter := eventually_compact_subset_jordanInterior_of_anchor K Kn δ δn hδ hδfront
    hδn hδlim hz hzn hanchor hC hCK
  filter_upwards [hinner, houter] with n hn hn'
  exact hn.trans (hCO.trans hn')
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanCrossingStability ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem eventually_crossings_of_anchored_jordan_limits
    (H K : ℂ ≃ₜ ℂ) (Hn Kn : ℕ → ℂ ≃ₜ ℂ)
    (γ δ : Circle → ℂ) (γn δn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγfront : range γ = frontier (jordanInterior H))
    (hδfront : range δ = frontier (jordanInterior K))
    (hγn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (Hn n)))
    (hδn : ∀ᶠ n in atTop, range (δn n) = frontier (jordanInterior (Kn n)))
    (hγlim : TendstoUniformly γn γ atTop) (hδlim : TendstoUniformly δn δ atTop)
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {z w : ℂ} {zn wn : ℕ → ℂ}
    (hz : z ∈ jordanInterior H) (hw : w ∈ jordanInterior K)
    (hzn : Tendsto zn atTop (𝓝 z)) (hwn : Tendsto wn atTop (𝓝 w))
    (hzanchor : ∀ᶠ n in atTop, zn n ∈ jordanInterior (Hn n))
    (hwanchor : ∀ᶠ n in atTop, wn n ∈ jordanInterior (Kn n))
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ jordanInterior H)
    (D : ℕ → Set ℂ) (v : ℕ → ℂ → ℝ) {L : ℝ}
    (hbound : ∀ᶠ n in atTop, closure (jordanInterior (Kn n)) ⊆ closedBall 0 L)
    (hboundary : ∀ᶠ n in atTop, frontier (jordanInterior (Hn n)) ⊆ D n ∧
      frontier (jordanInterior (Kn n)) ⊆ D n)
    (hvalues : ∀ᶠ n in atTop,
      (∀ p ∈ frontier (jordanInterior (Kn n)), v n p = 0) ∧
      (∀ p ∈ frontier (jordanInterior (Hn n)), v n p = 1))
    {J : Set ℝ} (hJ : J ⊆ Complex.im '' C) :
    ∀ᶠ n in atTop, ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ horizontalLine y a ∈ D n ∧
      horizontalLine y b ∈ D n ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ v n (horizontalLine y a) = 0 ∧
      v n (horizontalLine y b) = 1 := by
  have hretain := eventually_compact_subset_jordanInterior_of_anchor H Hn γ γn
    hγ hγfront hγn hγlim hz hzn hzanchor hC hCH
  have hnested := eventually_nested_jordanInteriors_of_anchor H K Hn Kn γ δ γn δn
    hγ hδ hγfront hδfront hγn hδn hγlim hδlim hHK hw hwn hwanchor
  filter_upwards [hretain, hnested, hbound, hboundary, hvalues] with n hnC hnested hnB hnD hnv
  apply horizontal_frontier_crossings_give_values
    (jordanInterior_isOpen (Hn n)) (jordanInterior_isOpen (Kn n))
    (isCompact_closure_jordanInterior (Hn n)) (isCompact_closure_jordanInterior (Kn n))
    hnested hnB hnD.2 hnD.1 hnv.1 hnv.2
  exact hJ.trans (image_mono (hnC.trans subset_closure))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RetainedJordanConvergence ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem exists_domain_point_inside_jordan
    {G : Set Sphere} (hG : IsOpen G) (H : ℂ ≃ₜ ℂ)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) :
    ∃ q : ℂ, (q : Sphere) ∈ G ∧ q ∈ jordanInterior H := by
  obtain ⟨p, hp⟩ := (isConnected_frontier_jordanInterior H).nonempty
  have hpG : p ∈ ((↑) : ℂ → Sphere) ⁻¹' G := hboundary ⟨p, hp, rfl⟩
  exact mem_closure_iff_nhds.mp (frontier_subset_closure hp)
    (((↑) : ℂ → Sphere) ⁻¹' G) ((hG.preimage OnePoint.continuous_coe).mem_nhds hpG)
theorem exists_anchored_retained_jordan_models
    (hsch : PlanarSchoenflies)
    {I : ℕ → Type*} [∀ n, Finite (I n)] (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (hTd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (T n i))))
    (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hV : ∀ n, IsOpen (V n)) (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {G : Set Sphere} (hG : IsOpen G) (A : SmoothJordanCore G) (j : Fin A.count)
    (hret : ∀ᶠ n in atTop, A.carrier ⊆ openCompletedRegion (T n))
    (hpoint : ∀ q ∈ G, ∀ᶠ n in atTop, q ∈ openCompletedRegion (T n))
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f n (z : Sphere)))
      F atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (H : ℂ ≃ₜ ℂ)
    (hH : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk j))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H))
    (hside : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk j))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) :
    ∃ (J : ℕ → ℂ ≃ₜ ℂ) (q : ℂ),
      (q : Sphere) ∈ G ∧ q ∈ jordanInterior (A.disk j) ∧ F q ∈ jordanInterior H ∧
      Continuous (F ∘ A.curve j) ∧
      range (F ∘ A.curve j) = frontier (jordanInterior H) ∧
      TendstoUniformly (fun n s => finiteCoord (f n ((A.curve j s : ℂ) : Sphere)))
        (F ∘ A.curve j) atTop ∧
      Tendsto (fun n => finiteCoord (f n (q : Sphere))) atTop (𝓝 (F q)) ∧
      (∀ᶠ n in atTop, finiteCoord (f n (q : Sphere)) ∈ jordanInterior (J n)) ∧
      (∀ᶠ n in atTop,
        f n '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk j))) =
          ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n))) ∧
      (∀ᶠ n in atTop, range (fun s => finiteCoord (f n ((A.curve j s : ℂ) : Sphere))) =
        frontier (jordanInterior (J n))) := by
  classical
  have hinf (n : ℕ) : OnePoint.infty ∈ openCompletedRegion (T n) := by
    intro h
    obtain ⟨i, z, _, hz⟩ := mem_iUnion.mp h
    exact OnePoint.coe_ne_infty z hz
  have hex (n : ℕ) : ∃ J : Fin A.count → ℂ ≃ₜ ℂ,
      A.carrier ⊆ openCompletedRegion (T n) →
      (∀ i, f n '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk i))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i))) ∧
      ∀ i, f n '' (openCompletedRegion (T n) ∩
          (((↑) : ℂ → Sphere) '' jordanInterior (A.disk i))) =
        (f n '' openCompletedRegion (T n)) ∩
          (((↑) : ℂ → Sphere) '' jordanInterior (J i)) := by
    by_cases hn : A.carrier ⊆ openCompletedRegion (T n)
    · obtain ⟨J, _, _, hb, hs⟩ := exists_matched_image_core_of_continuous_open hsch
        (isOpen_openCompletedRegion (T n)) (isConnected_openCompletedRegion (T n) (hTd n))
        (hinf n) (fun p hp => ((heq n).smooth p hp).1.continuousWithinAt)
        (fun S hS hSQ => (heq n).isOpen_image (hV n) hS hSQ)
        (heq n).bijOn.injOn (hfix n) (A.inDomain hn)
      exact ⟨J, fun _ => ⟨hb, hs⟩⟩
    · exact ⟨fun _ => H, fun h => (hn h).elim⟩
  choose J hJ using hex
  obtain ⟨q, hqG, hqA⟩ := exists_domain_point_inside_jordan hG (A.disk j)
    (A.boundary_subset_domain j)
  have hqH : F q ∈ jordanInterior H := by
    have hq : extendAtInfinity F (q : Sphere) ∈
        (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior H) := by
      rw [← hside]
      exact mem_image_of_mem _ ⟨hqG, q, hqA, rfl⟩
    simpa only [extendAtInfinity_coe, OnePoint.coe_injective.mem_set_image] using hq.2
  have hcurveG (s : Circle) : ((A.curve j s : ℂ) : Sphere) ∈ G := by
    apply A.boundary_subset_domain j
    exact ⟨A.curve j s, (A.boundary j) ▸ mem_range_self s, rfl⟩
  have hγ : Continuous (A.curve j) := (A.embedding j).continuous
  have hγF : Continuous (F ∘ A.curve j) := hF.comp_continuous hγ hcurveG
  have hfront : range (F ∘ A.curve j) = frontier (jordanInterior H) := by
    simpa only [extendAtInfinity_coe, finiteCoord_coe, Function.comp_def] using
      range_finite_image_boundary (A.boundary j) hH
        (fun s => by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
  have hγlim : TendstoUniformly
      (fun n s => finiteCoord (f n ((A.curve j s : ℂ) : Sphere))) (F ∘ A.curve j) atTop := by
    apply tendstoUniformlyOn_univ.mp
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
    exact hlim.comp (A.curve j) (fun s _ => hcurveG s) hγ.continuousOn
  refine ⟨fun n => J n j, q, hqG, hqA, hqH, hγF, hfront, hγlim,
    hlim.tendsto_at hqG, ?_, ?_, ?_⟩
  · filter_upwards [hret, hpoint (q : Sphere) hqG] with n hn hqn
    have ht : f n (q : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior (J n j) := by
      have hh := mem_image_of_mem (f n) (show (q : Sphere) ∈
        openCompletedRegion (T n) ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk j)) from
          ⟨hqn, q, hqA, rfl⟩)
      rw [(hJ n hn).2 j] at hh
      exact hh.2
    obtain ⟨r, hr, her⟩ := ht
    simpa only [← her, finiteCoord_coe] using hr
  · filter_upwards [hret] with n hn
    exact (hJ n hn).1 j
  · filter_upwards [hret] with n hn
    apply range_finite_image_boundary (A.boundary j) ((hJ n hn).1 j)
    intro s
    exact (heq n).finite_forward (hinf n) (hfix n)
      ((A.inDomain hn).boundary_subset_domain j
        ⟨A.curve j s, (A.boundary j) ▸ mem_range_self s, rfl⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedTestCrossings ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem values_on_image_jordan_boundary
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V)
    {H K : ℂ ≃ₜ ℂ}
    (hsource : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ U)
    (himage : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior K))
    (w : Sphere → ℝ) {c : ℝ} (hvalue : ∀ z ∈ frontier (jordanInterior H), w z = c) :
    frontier (jordanInterior K) ⊆ ((↑) : ℂ → Sphere) ⁻¹' V ∧
      ∀ z ∈ frontier (jordanInterior K), w (fi z) = c := by
  have hpre (z : ℂ) (hz : z ∈ frontier (jordanInterior K)) :
      ∃ p ∈ (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)), f p = z := by
    have hh : (z : Sphere) ∈ f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) := by
      rw [himage]
      exact ⟨z, hz, rfl⟩
    exact hh
  constructor
  · intro z hz
    obtain ⟨p, hp, he⟩ := hpre z hz
    change (z : Sphere) ∈ V
    rw [← he]
    exact heq.mapsTo (hsource hp)
  · intro z hz
    obtain ⟨p, hp, he⟩ := hpre z hz
    have hpinv := heq.left_inv p (hsource hp)
    rw [he] at hpinv
    rw [hpinv]
    obtain ⟨q, hq, rfl⟩ := hp
    exact hvalue q hq
theorem eventually_crossings_of_retained_test
    (hsch : PlanarSchoenflies)
    {I : ℕ → Type*} [∀ n, Finite (I n)] (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (hTd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (T n i))))
    (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hV : ∀ n, IsOpen (V n)) (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {G : Set Sphere} (hG : IsOpen G)
    (A B : SmoothJordanCore G) (i : Fin A.count) (j : Fin B.count)
    (hretA : ∀ᶠ n in atTop, A.carrier ⊆ openCompletedRegion (T n))
    (hretB : ∀ᶠ n in atTop, B.carrier ⊆ openCompletedRegion (T n))
    (hpoint : ∀ q ∈ G, ∀ᶠ n in atTop, q ∈ openCompletedRegion (T n))
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f n (z : Sphere)))
      F atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (H K : ℂ ≃ₜ ℂ)
    (hH : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H))
    (hK : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (B.disk j))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior K))
    (hsideH : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk i))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior H))
    (hsideK : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior K))
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ jordanInterior H)
    {L : ℝ} (hKL : closure (jordanInterior K) ⊆ ball 0 L)
    (w : ℕ → Sphere → ℝ)
    (hvalues : ∀ᶠ n in atTop,
      (∀ z ∈ frontier (jordanInterior (A.disk i)), w n z = 1) ∧
      (∀ z ∈ frontier (jordanInterior (B.disk j)), w n z = 0)) :
    ∀ᶠ n in atTop, ∀ y ∈ Complex.im '' C, ∃ a b : ℝ, a < b ∧
      (horizontalLine y a : Sphere) ∈ V n ∧ (horizontalLine y b : Sphere) ∈ V n ∧
      horizontalLine y a ∈ closedBall 0 L ∧ horizontalLine y b ∈ closedBall 0 L ∧
      w n (fi n (horizontalLine y a)) = 0 ∧ w n (fi n (horizontalLine y b)) = 1 := by
  obtain ⟨Hn, q, _, _, hq, hγ, hfront, hγlim, hqlim, hqa, hHb, hHnf⟩ :=
    exists_anchored_retained_jordan_models hsch T hTd f fi V heq hV hfix hG A i
      hretA hpoint F hF hlim H hH hsideH
  obtain ⟨Kn, p, _, _, hp, hδ, hfrontK, hδlim, hplim, hpa, hKb, hKnf⟩ :=
    exists_anchored_retained_jordan_models hsch T hTd f fi V heq hV hfix hG B j
      hretB hpoint F hF hlim K hK hsideK
  have hbound : ∀ᶠ n in atTop, closure (jordanInterior (Kn n)) ⊆ closedBall 0 L :=
    (eventually_jordan_fill_subset_open K Kn _ _ hδ hfrontK hKnf hδlim isOpen_ball hKL).mono
      (fun _ hn => hn.trans ball_subset_closedBall)
  have hdata : ∀ᶠ n in atTop,
      (frontier (jordanInterior (Hn n)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' V n ∧
       frontier (jordanInterior (Kn n)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' V n) ∧
      ((∀ z ∈ frontier (jordanInterior (Kn n)), w n (fi n z) = 0) ∧
       (∀ z ∈ frontier (jordanInterior (Hn n)), w n (fi n z) = 1)) := by
    filter_upwards [hretA, hretB, hHb, hKb, hvalues] with n hnA hnB hnH hnK hnv
    have ha := values_on_image_jordan_boundary (heq n)
      ((A.inDomain hnA).boundary_subset_domain i) hnH (w n) hnv.1
    have hb := values_on_image_jordan_boundary (heq n)
      ((B.inDomain hnB).boundary_subset_domain j) hnK (w n) hnv.2
    exact ⟨⟨ha.1, hb.1⟩, hb.2, ha.2⟩
  exact eventually_crossings_of_anchored_jordan_limits H K Hn Kn
    _ _ _ _ hγ hδ hfront hfrontK hHnf hKnf hγlim hδlim hHK hq hp hqlim hplim hqa hpa
    hC hCH (fun n => ((↑) : ℂ → Sphere) ⁻¹' V n)
    (fun n z => w n (fi n z)) hbound (hdata.mono fun _ h => h.1)
    (hdata.mono fun _ h => h.2) (Subset.refl _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealSequenceRetention ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
theorem eventually_core_contains {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G) :
    ∀ᶠ n in atTop, K ⊆ M.cores n := by
  apply eventually_compact_subset_model M.plane_open M.plane_monotone
    (fun n z hz => M.plane_core n (Or.inl ⟨z, hz, rfl⟩)) M.exterior_core hK
  rwa [M.exhausts]
theorem eventually_model_contains {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G) :
    ∀ᶠ n in atTop, K ⊆ openCompletedRegion (M.stages n).terminals.H :=
  (M.eventually_core_contains hK hKG).mono (fun n hn => hn.trans (M.core_model n))
theorem eventually_test_eq {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, (z : Sphere) ∈ K →
      (M.stages n).functions (prefixIndex l n) (Complex.equivRealProdCLM z) =
        d.physical l (Complex.equivRealProdCLM z) := by
  filter_upwards [M.eventually_core_contains hK hKG, prefixIndex_eq l] with n hn hl
  intro z hz
  have hcore : Complex.equivRealProdCLM z ∈ (M.stages n).core := by
    apply interior_subset ((M.stages n).core_contains ?_)
    simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hn hz
  have h := (M.stages n).retained_on_core (prefixIndex l n) hcore
  simpa only [hl] using h
theorem eventually_test_crossings
    (hsch : PlanarSchoenflies) (hG : IsOpen G)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (A B : SmoothJordanCore G) (i : Fin A.count) (j : Fin B.count) (l : ℕ)
    (hOne : ∀ z ∈ frontier (jordanInterior (A.disk i)),
      d.physical l (Complex.equivRealProdCLM z) = 1)
    (hZero : ∀ z ∈ frontier (jordanInterior (B.disk j)),
      d.physical l (Complex.equivRealProdCLM z) = 0)
    (H K : ℂ ≃ₜ ℂ)
    (hH : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H))
    (hK : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (B.disk j))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior K))
    (hsideH : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk i))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior H))
    (hsideK : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior K))
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ jordanInterior H)
    {L : ℝ} (hKL : closure (jordanInterior K) ⊆ ball 0 L) :
    ∀ᶠ n in atTop, ∀ y ∈ Complex.im '' C, ∃ a b : ℝ, a < b ∧
      (horizontalLine y a : Sphere) ∈ (M.stages (r n)).domain ∧
      (horizontalLine y b : Sphere) ∈ (M.stages (r n)).domain ∧
      horizontalLine y a ∈ closedBall 0 L ∧ horizontalLine y b ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (horizontalLine y a)) = 0 ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (horizontalLine y b)) = 1 := by
  let _ : ∀ n, Fintype (M.stages (r n)).indices :=
    fun n => (M.stages (r n)).finite_indices.fintype
  apply eventually_crossings_of_retained_test hsch
    (fun n => (M.stages (r n)).terminals.H)
    (fun n => (M.stages (r n)).terminals.disjoint_closures)
    (fun n => (M.stages (r n)).forward) (fun n => (M.stages (r n)).inverse)
    (fun n => (M.stages (r n)).domain) (fun n => (M.stages (r n)).equivalence)
    (fun n => (M.stages (r n)).circle_domain.1) (fun n => (M.stages (r n)).principal.1)
    hG A B i j (hr (M.eventually_model_contains A.isCompact A.subset))
    (hr (M.eventually_model_contains B.isCompact B.subset)) ?_ F hF hlim H K
    hH hK hsideH hsideK hHK hC hCH hKL
    (fun n => sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))) ?_
  · intro q hq
    exact hr ((M.eventually_model_contains isCompact_singleton (singleton_subset_iff.mpr hq)).mono
      (fun _ hn => hn (mem_singleton q)))
  · have ha := hr (M.eventually_test_eq A.isCompact A.subset l)
    have hb := hr (M.eventually_test_eq B.isCompact B.subset l)
    filter_upwards [ha, hb] with n hnA hnB
    constructor
    · intro z hz
      simpa only [sphereRealFunction, finiteCoord_coe] using
        (hnA z ((A.inDomain (Subset.refl _)).boundary_subset_domain i ⟨z, hz, rfl⟩)).trans (hOne z hz)
    · intro z hz
      simpa only [sphereRealFunction, finiteCoord_coe] using
        (hnB z ((B.inDomain (Subset.refl _)).boundary_subset_domain j ⟨z, hz, rfl⟩)).trans (hZero z hz)
end CircleDomainRigidity.FiniteTransfer.RealModelExhaustion
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBarrierProjection ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure RetainedRealBarrier {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} (d : CountableRealCoordinates G π σ) (F : ℂ → ℂ) (l : ℕ) where
  inner : SmoothJordanCore G
  outer : SmoothJordanCore G
  inner_index : Fin inner.count
  outer_index : Fin outer.count
  value_one : ∀ z ∈ frontier (jordanInterior (inner.disk inner_index)),
    d.physical l (Complex.equivRealProdCLM z) = 1
  value_zero : ∀ z ∈ frontier (jordanInterior (outer.disk outer_index)),
    d.physical l (Complex.equivRealProdCLM z) = 0
  target_inner : ℂ ≃ₜ ℂ
  target_outer : ℂ ≃ₜ ℂ
  inner_image : extendAtInfinity F ''
    (((↑) : ℂ → Sphere) '' frontier (jordanInterior (inner.disk inner_index))) =
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior target_inner)
  outer_image : extendAtInfinity F ''
    (((↑) : ℂ → Sphere) '' frontier (jordanInterior (outer.disk outer_index))) =
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior target_outer)
  inner_side : extendAtInfinity F ''
    (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (inner.disk inner_index))) =
    (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior target_inner)
  outer_side : extendAtInfinity F ''
    (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (outer.disk outer_index))) =
    (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior target_outer)
  nested : closure (jordanInterior target_inner) ⊆ jordanInterior target_outer
theorem exists_retained_real_barrier
    (hsch : PlanarSchoenflies)
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (d : CountableRealCoordinates G π σ)
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G)
    {F : ℂ → ℂ} (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (A B : SmoothJordanCore G) (i : Fin A.count) (j : Fin B.count) (l : ℕ)
    (hOne : ∀ z ∈ frontier (jordanInterior (A.disk i)),
      d.physical l (Complex.equivRealProdCLM z) = 1)
    (hZero : ∀ z ∈ frontier (jordanInterior (B.disk j)),
      d.physical l (Complex.equivRealProdCLM z) = 0)
    (hnest : closure (jordanInterior (A.disk i)) ⊆ jordanInterior (B.disk j)) :
    Nonempty (RetainedRealBarrier d F l) := by
  obtain ⟨J, _, _, hJ, hJs⟩ := exists_matched_image_core hsch hG hconn hinf
    hF.1 hF.bijOn.injOn (by simp) A
  obtain ⟨K, _, _, hK, hKs⟩ := exists_matched_image_core hsch hG hconn hinf
    hF.1 hF.bijOn.injOn (by simp) B
  have ht := (matched_jordan_disk_subset_iff hF.bijOn.injOn
    (B.disk j) (A.disk i) (K j) (J i) (A.boundary_subset_domain i) (hJ i) (hKs j)).mp
      (image_mono hnest)
  refine ⟨{
    inner := A, outer := B, inner_index := i, outer_index := j,
    value_one := hOne, value_zero := hZero,
    target_inner := J i, target_outer := K j,
    inner_image := hJ i, outer_image := hK j,
    inner_side := hJs i, outer_side := hKs j,
    nested := ?_ }⟩
  intro z hz
  exact OnePoint.coe_injective.mem_set_image.mp (ht ⟨z, hz, rfl⟩)
theorem RealModelExhaustion.projection_payment
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    {l : ℕ} (B : RetainedRealBarrier d F l)
    {C : Set ℂ} (hC : IsCompact C) (hCB : C ⊆ jordanInterior B.target_inner)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    (hBL : closure (jordanInterior B.target_outer) ⊆ ball 0 L) :
    (volume (Complex.im '' C)).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
        (∫ x in realChartDomain G,
          gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * L * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  apply M.limiting_line_payment hsard hsch harea hε r hr l hL
    (hC.image Complex.continuous_im).measurableSet
  exact M.eventually_test_crossings hsch hG r hr F hF hlim B.inner B.outer
    B.inner_index B.outer_index l B.value_one B.value_zero B.target_inner B.target_outer
    B.inner_image B.outer_image B.inner_side B.outer_side B.nested hC hCB hBL
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBarrierVanishing ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem RealModelExhaustion.projection_zero_of_vanishing_barriers
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (labels : ℕ → ℕ) (B : ∀ k, RetainedRealBarrier d F (labels k))
    {C : Set ℂ} (hC : IsCompact C)
    (hCB : ∀ k, C ⊆ jordanInterior (B k).target_inner)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    (hBL : ∀ k, closure (jordanInterior (B k).target_outer) ⊆ ball 0 L)
    (hsmall : Tendsto (fun k =>
      Real.sqrt (∫ x in realChartDomain G,
        gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2))
      atTop (𝓝 0)) : volume (Complex.im '' C) = 0 := by
  have hL0 : 0 ≤ L := (mul_nonneg (by norm_num) M.radius_pos.le).trans hL
  have hpay (k : ℕ) := M.projection_payment hsard hsch harea hG hε r hr F hF hlim
    (B k) hC (hCB k) hL (hBL k)
  have hbound : ∀ k, (volume (Complex.im '' C)).toReal ≤
      ((Real.sqrt Real.pi + 2) * L) *
        (Real.sqrt (∫ x in realChartDomain G,
          gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x) +
        Real.sqrt (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2)) := by
    intro k
    apply (hpay k).trans
    have ha := Real.sqrt_nonneg (∫ x in realChartDomain G,
      gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x)
    have hb := Real.sqrt_nonneg (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2)
    have hp := Real.sqrt_nonneg Real.pi
    nlinarith [mul_nonneg hL0 ha, mul_nonneg hL0 hb, mul_nonneg hp (mul_nonneg hL0 hb)]
  have hz : (volume (Complex.im '' C)).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    have ht := hsmall.const_mul ((Real.sqrt Real.pi + 2) * L)
    rw [mul_zero] at ht
    exact ge_of_tendsto ht (Eventually.of_forall hbound)
  have hfinite : volume (Complex.im '' C) ≠ ⊤ :=
    (hC.image Complex.continuous_im).measure_ne_top
  simpa only [ENNReal.toReal_eq_zero_iff, hfinite, or_false] using hz
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.QuarterTurnEnergy ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def quarterTurn : ℂ ≃ₗᵢ[ℝ] ℂ := rotation
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
@[simp] theorem quarterTurn_apply (z : ℂ) : quarterTurn z = Complex.I * z := rfl
@[simp] theorem quarterTurn_one : quarterTurn 1 = Complex.I := by simp
@[simp] theorem quarterTurn_I : quarterTurn Complex.I = -1 := by simp
theorem euclideanGradientEnergy_quarterTurn {v : ℂ → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (quarterTurn z)) :
    euclideanGradientEnergy (v ∘ quarterTurn) z = euclideanGradientEnergy v (quarterTurn z) := by
  have hd := (hv.hasFDerivAt.comp z quarterTurn.hasFDerivAt).fderiv
  unfold euclideanGradientEnergy
  rw [hd]
  change (fderiv ℝ v (quarterTurn z) (quarterTurn 1)) ^ 2 +
      (fderiv ℝ v (quarterTurn z) (quarterTurn Complex.I)) ^ 2 = _
  rw [quarterTurn_one, quarterTurn_I, map_neg, neg_sq]
  exact add_comm _ _
theorem integral_energy_quarterTurn
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (hi : IntegrableOn (euclideanGradientEnergy v) U) :
    IntegrableOn (euclideanGradientEnergy (v ∘ quarterTurn)) (quarterTurn ⁻¹' U) ∧
      (∫ z in quarterTurn ⁻¹' U, euclideanGradientEnergy (v ∘ quarterTurn) z) =
        ∫ z in U, euclideanGradientEnergy v z := by
  have hm := quarterTurn.measurePreserving.restrict_preimage_emb
    quarterTurn.toMeasurableEquiv.measurableEmbedding U
  have hc : IntegrableOn (euclideanGradientEnergy v ∘ quarterTurn) (quarterTurn ⁻¹' U) :=
    (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : euclideanGradientEnergy (v ∘ quarterTurn) =ᵐ[volume.restrict (quarterTurn ⁻¹' U)]
      euclideanGradientEnergy v ∘ quarterTurn := by
    filter_upwards [ae_restrict_mem (hU.preimage quarterTurn.continuous).measurableSet] with z hz
    exact euclideanGradientEnergy_quarterTurn
      ((hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
  refine ⟨hc.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact quarterTurn.measurePreserving.setIntegral_preimage_emb
    quarterTurn.toMeasurableEquiv.measurableEmbedding (euclideanGradientEnergy v) U
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AxisSwapEnergy ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
public def axisSwap : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans quarterTurn
@[simp] theorem axisSwap_apply (z : ℂ) : axisSwap z = Complex.I * conj z := rfl
@[simp] theorem axisSwap_one : axisSwap 1 = Complex.I := by simp
@[simp] theorem axisSwap_I : axisSwap Complex.I = 1 := by simp
@[simp] theorem axisSwap_re (z : ℂ) : (axisSwap z).re = z.im := by simp
@[simp] theorem axisSwap_im (z : ℂ) : (axisSwap z).im = z.re := by simp
@[simp] theorem axisSwap_axisSwap (z : ℂ) : axisSwap (axisSwap z) = z := by
  apply Complex.ext <;> simp
@[simp] theorem axisSwap_symm_apply (z : ℂ) : axisSwap.symm z = axisSwap z := by
  apply axisSwap.injective
  rw [axisSwap.apply_symm_apply, axisSwap_axisSwap]
theorem axisSwap_preimage_closedBall (z : ℂ) (r : ℝ) :
    axisSwap ⁻¹' closedBall z r = closedBall (axisSwap z) r := by
  have h := axisSwap.toIsometryEquiv.preimage_closedBall z r
  change axisSwap ⁻¹' closedBall z r = closedBall (axisSwap.symm z) r at h
  simpa only [axisSwap_symm_apply] using h
theorem euclideanGradientEnergy_axisSwap {v : ℂ → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (axisSwap z)) :
    euclideanGradientEnergy (v ∘ axisSwap) z = euclideanGradientEnergy v (axisSwap z) := by
  have hd := (hv.hasFDerivAt.comp z axisSwap.hasFDerivAt).fderiv
  unfold euclideanGradientEnergy
  rw [hd]
  change (fderiv ℝ v (axisSwap z) (axisSwap 1)) ^ 2 +
    (fderiv ℝ v (axisSwap z) (axisSwap Complex.I)) ^ 2 = _
  rw [axisSwap_one, axisSwap_I]
  exact add_comm _ _
theorem integral_energy_axisSwap
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (hi : IntegrableOn (euclideanGradientEnergy v) U) :
    IntegrableOn (euclideanGradientEnergy (v ∘ axisSwap)) (axisSwap ⁻¹' U) ∧
      (∫ z in axisSwap ⁻¹' U, euclideanGradientEnergy (v ∘ axisSwap) z) =
        ∫ z in U, euclideanGradientEnergy v z := by
  have hm := axisSwap.measurePreserving.restrict_preimage_emb
    axisSwap.toMeasurableEquiv.measurableEmbedding U
  have hc : IntegrableOn (euclideanGradientEnergy v ∘ axisSwap) (axisSwap ⁻¹' U) :=
    (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : euclideanGradientEnergy (v ∘ axisSwap) =ᵐ[volume.restrict (axisSwap ⁻¹' U)]
      euclideanGradientEnergy v ∘ axisSwap := by
    filter_upwards [ae_restrict_mem (hU.preimage axisSwap.continuous).measurableSet] with z hz
    exact euclideanGradientEnergy_axisSwap
      ((hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
  refine ⟨hc.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact axisSwap.measurePreserving.setIntegral_preimage_emb
    axisSwap.toMeasurableEquiv.measurableEmbedding (euclideanGradientEnergy v) U
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.VerticalCirclePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def verticalLine (x y : ℝ) : ℂ := ⟨x, y⟩
@[simp] theorem axisSwap_horizontalLine (x y : ℝ) :
    axisSwap (horizontalLine x y) = verticalLine x y := by
  apply Complex.ext <;> simp [horizontalLine, verticalLine]
theorem vertical_line_payment_on_finite_disk_complement
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    (henergy : IntegrableOn (euclideanGradientEnergy v) (⋃ i, closedBall (c i) (r i))ᶜ)
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ x ∈ J, ∃ a b : ℝ, a < b ∧
      verticalLine x a ∈ (⋃ i, closedBall (c i) (r i))ᶜ ∧
      verticalLine x b ∈ (⋃ i, closedBall (c i) (r i))ᶜ ∧
      verticalLine x a ∈ closedBall 0 L ∧ verticalLine x b ∈ closedBall 0 L ∧
      v (verticalLine x a) = 0 ∧ v (verticalLine x b) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in (⋃ i, closedBall (c i) (r i))ᶜ, euclideanGradientEnergy v z) +
      2 * L * Real.sqrt (∑ i, A i ^ 2) := by
  let U := (⋃ i, closedBall (c i) (r i))ᶜ
  let V := (⋃ i, closedBall (axisSwap (c i)) (r i))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hVU : V = axisSwap ⁻¹' U := by
    simp only [V, U, preimage_compl, preimage_iUnion, axisSwap_preimage_closedBall]
  have hV : IsOpen V := hVU ▸ hU.preimage axisSwap.continuous
  have hvV : ContDiffOn ℝ 1 (v ∘ axisSwap) V := by
    rw [hVU]
    exact hv.comp axisSwap.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  obtain ⟨hiV, heV⟩ := integral_energy_axisSwap hU hv henergy
  rw [← hVU] at hiV heV
  have hdisjV : Pairwise (Disjoint on fun i => closedBall (axisSwap (c i)) (r i)) := by
    intro i j hij
    simpa only [axisSwap_preimage_closedBall] using (hdisj hij).preimage axisSwap
  have hsubV (i : I) : closedBall (axisSwap (c i)) (r i) ⊆ closedBall 0 L := by
    intro z hz
    have hz' : axisSwap z ∈ closedBall (c i) (r i) := by
      change z ∈ axisSwap ⁻¹' closedBall (c i) (r i)
      rwa [axisSwap_preimage_closedBall]
    have hb := hsub i hz'
    simpa only [mem_closedBall, dist_zero_right, axisSwap.norm_map] using hb
  have hclusterV : ∀ i p q u w,
      p ∈ closedBall (axisSwap (c i)) (r i) → q ∈ closedBall (axisSwap (c i)) (r i) →
      MapClusterPt u (𝓝[V] p) (v ∘ axisSwap) →
      MapClusterPt w (𝓝[V] q) (v ∘ axisSwap) → |w - u| ≤ A i := by
    intro i p q u w hp hq hu hw
    have hp' : axisSwap p ∈ closedBall (c i) (r i) := by
      change p ∈ axisSwap ⁻¹' closedBall (c i) (r i)
      rwa [axisSwap_preimage_closedBall]
    have hq' : axisSwap q ∈ closedBall (c i) (r i) := by
      change q ∈ axisSwap ⁻¹' closedBall (c i) (r i)
      rwa [axisSwap_preimage_closedBall]
    apply hcluster i _ _ u w hp' hq'
    · apply MapClusterPt.of_comp _ hu
      rw [hVU]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨axisSwap.continuous.continuousAt.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
    · apply MapClusterPt.of_comp _ hw
      rw [hVU]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨axisSwap.continuous.continuousAt.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  have hcrossV : ∀ x ∈ J, ∃ a b : ℝ, a < b ∧
      a ∈ diskLineDomain (fun i => axisSwap (c i)) r x ∧
      b ∈ diskLineDomain (fun i => axisSwap (c i)) r x ∧
      horizontalLine x a ∈ closedBall 0 L ∧ horizontalLine x b ∈ closedBall 0 L ∧
      (v ∘ axisSwap) (horizontalLine x a) = 0 ∧
      (v ∘ axisSwap) (horizontalLine x b) = 1 := by
    intro x hx
    obtain ⟨a, b, hab, ha, hb, haL, hbL, ha0, hb1⟩ := hcross x hx
    have hmem (y : ℝ) : horizontalLine x y ∈ V ↔ verticalLine x y ∈ U := by
      rw [hVU]
      simp only [mem_preimage, axisSwap_horizontalLine]
    have hball (y : ℝ) : horizontalLine x y ∈ closedBall (0 : ℂ) L ↔
        verticalLine x y ∈ closedBall (0 : ℂ) L := by
      have he := axisSwap_preimage_closedBall (0 : ℂ) L
      simpa only [map_zero, mem_preimage, axisSwap_horizontalLine] using
        (Set.ext_iff.mp he (horizontalLine x y)).symm
    exact ⟨a, b, hab, (hmem a).mpr ha, (hmem b).mpr hb,
      (hball a).mpr haL, (hball b).mpr hbL,
      by simpa only [comp_apply, axisSwap_horizontalLine] using ha0,
      by simpa only [comp_apply, axisSwap_horizontalLine] using hb1⟩
  have hpay := parallel_line_payment_on_finite_disk_complement_square_norm
    (fun i => axisSwap (c i)) r A hr hA hL hdisjV hsubV hvV
    (hiV.mono_set inter_subset_left) hclusterV hJ hcrossV
  have hmono : (∫ z in V ∩ closedBall 0 L, euclideanGradientEnergy (v ∘ axisSwap) z) ≤
      ∫ z in V, euclideanGradientEnergy (v ∘ axisSwap) z :=
    setIntegral_mono_set hiV (ae_of_all _ (fun z => euclideanGradientEnergy_nonneg _ z))
      (Eventually.of_forall fun _ hz => hz.1)
  rw [heV] at hmono
  exact hpay.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono)
      (mul_nonneg (Real.sqrt_nonneg _) hL)) le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.VerticalFrontierCrossings ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem continuous_verticalLine (x : ℝ) : Continuous (verticalLine x) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
theorem exists_bottommost_vertical_frontier
    {U : Set ℂ} (hU : IsOpen U) (hcompact : IsCompact (closure U))
    {y : ℝ} (hne : ∃ z ∈ closure U, z.re = y) :
    ∃ x : ℝ, verticalLine y x ∈ frontier U ∧
      ∀ z ∈ closure U, z.re = y → x ≤ z.im := by
  let K := closure U ∩ {z : ℂ | z.re = y}
  have hK : IsCompact K := hcompact.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  have hKne : K.Nonempty := by
    obtain ⟨z, hz, hy⟩ := hne
    exact ⟨z, hz, hy⟩
  obtain ⟨x, hx⟩ := (hK.image Complex.continuous_im).exists_isLeast (hKne.image Complex.im)
  obtain ⟨p, hp, hpx⟩ := hx.1
  have hpeq : p = verticalLine y x := by
    apply Complex.ext
    · exact hp.2
    · exact hpx
  have hxclosure : verticalLine y x ∈ closure U := hpeq ▸ hp.1
  have hmin : ∀ z ∈ closure U, z.re = y → x ≤ z.im := by
    intro z hz hy
    exact hx.2 (mem_image_of_mem _ ⟨hz, hy⟩)
  have hxnot : verticalLine y x ∉ U := by
    intro hxU
    have hpre : (verticalLine y) ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (continuous_verticalLine y)).mem_nhds hxU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hnear : x - ε / 2 ∈ ball x ε := by
      rw [mem_ball, Real.dist_eq]
      rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hback : verticalLine y (x - ε / 2) ∈ U := hball hnear
    have hbound := hmin (verticalLine y (x - ε / 2)) (subset_closure hback) rfl
    change x ≤ x - ε / 2 at hbound
    linarith
  refine ⟨x, ?_, hmin⟩
  rw [frontier, hU.interior_eq]
  exact ⟨hxclosure, hxnot⟩
theorem exists_vertical_frontier_crossing
    {W U : Set ℂ} (hW : IsOpen W) (hU : IsOpen U)
    (hWcompact : IsCompact (closure W)) (hUcompact : IsCompact (closure U))
    (hWU : closure W ⊆ U) {y : ℝ} (hne : ∃ z ∈ closure W, z.re = y) :
    ∃ a b : ℝ, a < b ∧ verticalLine y a ∈ frontier U ∧
      verticalLine y b ∈ frontier W := by
  obtain ⟨b, hb, hminb⟩ := exists_bottommost_vertical_frontier hW hWcompact hne
  have hbU : verticalLine y b ∈ U := hWU (frontier_subset_closure hb)
  obtain ⟨a, ha, hmina⟩ := exists_bottommost_vertical_frontier hU hUcompact
    ⟨verticalLine y b, subset_closure hbU, rfl⟩
  refine ⟨a, b, ?_, ha, hb⟩
  have hab : a ≤ b := hmina _ (subset_closure hbU) rfl
  apply lt_of_le_of_ne hab
  intro he
  have haU : verticalLine y a ∈ U := he.symm ▸ hbU
  have hnot : verticalLine y a ∉ U := by
    simpa only [verticalLine, hU.interior_eq] using ha.2
  exact hnot haU
theorem vertical_frontier_crossings_give_values
    {W U D : Set ℂ} (hW : IsOpen W) (hU : IsOpen U)
    (hWcompact : IsCompact (closure W)) (hUcompact : IsCompact (closure U))
    (hWU : closure W ⊆ U) {L : ℝ} (hUL : closure U ⊆ closedBall 0 L)
    (hUD : frontier U ⊆ D) (hWD : frontier W ⊆ D)
    {v : ℂ → ℝ} (hzero : ∀ z ∈ frontier U, v z = 0)
    (hone : ∀ z ∈ frontier W, v z = 1) {J : Set ℝ}
    (hJ : J ⊆ Complex.re '' closure W) :
    ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ verticalLine y a ∈ D ∧
      verticalLine y b ∈ D ∧ verticalLine y a ∈ closedBall 0 L ∧
      verticalLine y b ∈ closedBall 0 L ∧ v (verticalLine y a) = 0 ∧
      v (verticalLine y b) = 1 := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hJ hy
  obtain ⟨a, b, hab, ha, hb⟩ := exists_vertical_frontier_crossing hW hU hWcompact hUcompact
    hWU ⟨z, hz, hzy⟩
  exact ⟨a, b, hab, hUD ha, hWD hb, hUL (frontier_subset_closure ha),
    hUL (subset_closure (hWU (frontier_subset_closure hb))), hzero _ ha, hone _ hb⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.VerticalRetainedCrossings ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem eventually_vertical_crossings_of_anchored_jordan_limits
    (H K : ℂ ≃ₜ ℂ) (Hn Kn : ℕ → ℂ ≃ₜ ℂ)
    (γ δ : Circle → ℂ) (γn δn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγfront : range γ = frontier (jordanInterior H))
    (hδfront : range δ = frontier (jordanInterior K))
    (hγn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (Hn n)))
    (hδn : ∀ᶠ n in atTop, range (δn n) = frontier (jordanInterior (Kn n)))
    (hγlim : TendstoUniformly γn γ atTop) (hδlim : TendstoUniformly δn δ atTop)
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {z w : ℂ} {zn wn : ℕ → ℂ}
    (hz : z ∈ jordanInterior H) (hw : w ∈ jordanInterior K)
    (hzn : Tendsto zn atTop (𝓝 z)) (hwn : Tendsto wn atTop (𝓝 w))
    (hzanchor : ∀ᶠ n in atTop, zn n ∈ jordanInterior (Hn n))
    (hwanchor : ∀ᶠ n in atTop, wn n ∈ jordanInterior (Kn n))
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ jordanInterior H)
    (D : ℕ → Set ℂ) (v : ℕ → ℂ → ℝ) {L : ℝ}
    (hbound : ∀ᶠ n in atTop, closure (jordanInterior (Kn n)) ⊆ closedBall 0 L)
    (hboundary : ∀ᶠ n in atTop, frontier (jordanInterior (Hn n)) ⊆ D n ∧
      frontier (jordanInterior (Kn n)) ⊆ D n)
    (hvalues : ∀ᶠ n in atTop,
      (∀ p ∈ frontier (jordanInterior (Kn n)), v n p = 0) ∧
      (∀ p ∈ frontier (jordanInterior (Hn n)), v n p = 1))
    {J : Set ℝ} (hJ : J ⊆ Complex.re '' C) :
    ∀ᶠ n in atTop, ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ verticalLine y a ∈ D n ∧
      verticalLine y b ∈ D n ∧ verticalLine y a ∈ closedBall 0 L ∧
      verticalLine y b ∈ closedBall 0 L ∧ v n (verticalLine y a) = 0 ∧
      v n (verticalLine y b) = 1 := by
  have hretain := eventually_compact_subset_jordanInterior_of_anchor H Hn γ γn
    hγ hγfront hγn hγlim hz hzn hzanchor hC hCH
  have hnested := eventually_nested_jordanInteriors_of_anchor H K Hn Kn γ δ γn δn
    hγ hδ hγfront hδfront hγn hδn hγlim hδlim hHK hw hwn hwanchor
  filter_upwards [hretain, hnested, hbound, hboundary, hvalues] with n hnC hnested hnB hnD hnv
  apply vertical_frontier_crossings_give_values
    (jordanInterior_isOpen (Hn n)) (jordanInterior_isOpen (Kn n))
    (isCompact_closure_jordanInterior (Hn n)) (isCompact_closure_jordanInterior (Kn n))
    hnested hnB hnD.2 hnD.1 hnv.1 hnv.2
  exact hJ.trans (image_mono (hnC.trans subset_closure))
theorem eventually_vertical_crossings_of_retained_test
    (hsch : PlanarSchoenflies)
    {I : ℕ → Type*} [∀ n, Finite (I n)] (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (hTd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (T n i))))
    (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hV : ∀ n, IsOpen (V n)) (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {G : Set Sphere} (hG : IsOpen G)
    (A B : SmoothJordanCore G) (i : Fin A.count) (j : Fin B.count)
    (hretA : ∀ᶠ n in atTop, A.carrier ⊆ openCompletedRegion (T n))
    (hretB : ∀ᶠ n in atTop, B.carrier ⊆ openCompletedRegion (T n))
    (hpoint : ∀ q ∈ G, ∀ᶠ n in atTop, q ∈ openCompletedRegion (T n))
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f n (z : Sphere)))
      F atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (H K : ℂ ≃ₜ ℂ)
    (hH : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H))
    (hK : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (B.disk j))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior K))
    (hsideH : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk i))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior H))
    (hsideK : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior K))
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ jordanInterior H)
    {L : ℝ} (hKL : closure (jordanInterior K) ⊆ ball 0 L)
    (w : ℕ → Sphere → ℝ)
    (hvalues : ∀ᶠ n in atTop,
      (∀ z ∈ frontier (jordanInterior (A.disk i)), w n z = 1) ∧
      (∀ z ∈ frontier (jordanInterior (B.disk j)), w n z = 0)) :
    ∀ᶠ n in atTop, ∀ y ∈ Complex.re '' C, ∃ a b : ℝ, a < b ∧
      (verticalLine y a : Sphere) ∈ V n ∧ (verticalLine y b : Sphere) ∈ V n ∧
      verticalLine y a ∈ closedBall 0 L ∧ verticalLine y b ∈ closedBall 0 L ∧
      w n (fi n (verticalLine y a)) = 0 ∧ w n (fi n (verticalLine y b)) = 1 := by
  obtain ⟨Hn, q, _, _, hq, hγ, hfront, hγlim, hqlim, hqa, hHb, hHnf⟩ :=
    exists_anchored_retained_jordan_models hsch T hTd f fi V heq hV hfix hG A i
      hretA hpoint F hF hlim H hH hsideH
  obtain ⟨Kn, p, _, _, hp, hδ, hfrontK, hδlim, hplim, hpa, hKb, hKnf⟩ :=
    exists_anchored_retained_jordan_models hsch T hTd f fi V heq hV hfix hG B j
      hretB hpoint F hF hlim K hK hsideK
  have hbound : ∀ᶠ n in atTop, closure (jordanInterior (Kn n)) ⊆ closedBall 0 L :=
    (eventually_jordan_fill_subset_open K Kn _ _ hδ hfrontK hKnf hδlim isOpen_ball hKL).mono
      (fun _ hn => hn.trans ball_subset_closedBall)
  have hdata : ∀ᶠ n in atTop,
      (frontier (jordanInterior (Hn n)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' V n ∧
       frontier (jordanInterior (Kn n)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' V n) ∧
      ((∀ z ∈ frontier (jordanInterior (Kn n)), w n (fi n z) = 0) ∧
       (∀ z ∈ frontier (jordanInterior (Hn n)), w n (fi n z) = 1)) := by
    filter_upwards [hretA, hretB, hHb, hKb, hvalues] with n hnA hnB hnH hnK hnv
    have ha := values_on_image_jordan_boundary (heq n)
      ((A.inDomain hnA).boundary_subset_domain i) hnH (w n) hnv.1
    have hb := values_on_image_jordan_boundary (heq n)
      ((B.inDomain hnB).boundary_subset_domain j) hnK (w n) hnv.2
    exact ⟨⟨ha.1, hb.1⟩, hb.2, ha.2⟩
  exact eventually_vertical_crossings_of_anchored_jordan_limits H K Hn Kn
    _ _ _ _ hγ hδ hfront hfrontK hHnf hKnf hγlim hδlim hHK hq hp hqlim hplim hqa hpa
    hC hCH (fun n => ((↑) : ℂ → Sphere) ⁻¹' V n)
    (fun n z => w n (fi n z)) hbound (hdata.mono fun _ h => h.1)
    (hdata.mono fun _ h => h.2) (Subset.refl _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VerticalRealRetention ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
theorem eventually_vertical_test_crossings
    (hsch : PlanarSchoenflies) (hG : IsOpen G)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (A B : SmoothJordanCore G) (i : Fin A.count) (j : Fin B.count) (l : ℕ)
    (hOne : ∀ z ∈ frontier (jordanInterior (A.disk i)),
      d.physical l (Complex.equivRealProdCLM z) = 1)
    (hZero : ∀ z ∈ frontier (jordanInterior (B.disk j)),
      d.physical l (Complex.equivRealProdCLM z) = 0)
    (H K : ℂ ≃ₜ ℂ)
    (hH : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H))
    (hK : extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (B.disk j))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior K))
    (hsideH : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (A.disk i))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior H))
    (hsideK : extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j))) =
      (extendAtInfinity F '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior K))
    (hHK : closure (jordanInterior H) ⊆ jordanInterior K)
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ jordanInterior H)
    {L : ℝ} (hKL : closure (jordanInterior K) ⊆ ball 0 L) :
    ∀ᶠ n in atTop, ∀ y ∈ Complex.re '' C, ∃ a b : ℝ, a < b ∧
      (verticalLine y a : Sphere) ∈ (M.stages (r n)).domain ∧
      (verticalLine y b : Sphere) ∈ (M.stages (r n)).domain ∧
      verticalLine y a ∈ closedBall 0 L ∧ verticalLine y b ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (verticalLine y a)) = 0 ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (verticalLine y b)) = 1 := by
  let _ : ∀ n, Fintype (M.stages (r n)).indices :=
    fun n => (M.stages (r n)).finite_indices.fintype
  apply eventually_vertical_crossings_of_retained_test hsch
    (fun n => (M.stages (r n)).terminals.H)
    (fun n => (M.stages (r n)).terminals.disjoint_closures)
    (fun n => (M.stages (r n)).forward) (fun n => (M.stages (r n)).inverse)
    (fun n => (M.stages (r n)).domain) (fun n => (M.stages (r n)).equivalence)
    (fun n => (M.stages (r n)).circle_domain.1) (fun n => (M.stages (r n)).principal.1)
    hG A B i j (hr (M.eventually_model_contains A.isCompact A.subset))
    (hr (M.eventually_model_contains B.isCompact B.subset)) ?_ F hF hlim H K
    hH hK hsideH hsideK hHK hC hCH hKL
    (fun n => sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))) ?_
  · intro q hq
    exact hr ((M.eventually_model_contains isCompact_singleton (singleton_subset_iff.mpr hq)).mono
      (fun _ hn => hn (mem_singleton q)))
  · have ha := hr (M.eventually_test_eq A.isCompact A.subset l)
    have hb := hr (M.eventually_test_eq B.isCompact B.subset l)
    filter_upwards [ha, hb] with n hnA hnB
    constructor
    · intro z hz
      simpa only [sphereRealFunction, finiteCoord_coe] using
        (hnA z ((A.inDomain (Subset.refl _)).boundary_subset_domain i ⟨z, hz, rfl⟩)).trans (hOne z hz)
    · intro z hz
      simpa only [sphereRealFunction, finiteCoord_coe] using
        (hnB z ((B.inDomain (Subset.refl _)).boundary_subset_domain j ⟨z, hz, rfl⟩)).trans (hZero z hz)
end CircleDomainRigidity.FiniteTransfer.RealModelExhaustion
end
end
-- === MOD: OAI.Analysis.CircleDomains.Modulus.VerticalTerminalPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem TerminalComponentAssignment.vertical_line_payment
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ V)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : (ℝ × ℝ) → ℝ) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O) (hw : ContinuousOn w O)
    (hv : ContDiffOn ℝ 1 ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))
      (((↑) : ℂ → Sphere) ⁻¹' V))
    (henergy : IntegrableOn
      (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
      (((↑) : ℂ → Sphere) ⁻¹' V))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (verticalLine y s : Sphere) ∈ V ∧ (verticalLine y t : Sphere) ∈ V ∧
      verticalLine y s ∈ closedBall 0 L ∧ verticalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction w (fi (verticalLine y s)) = 0 ∧
      sphereRealFunction w (fi (verticalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in (((↑) : ℂ → Sphere) ⁻¹' V),
        euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) z) +
      2 * L * Real.sqrt (∑ i, Metric.diam (w '' frontier (realJordanInterior (T i))) ^ 2) := by
  obtain ⟨c, r, hr, he, hd, hU⟩ := a.exists_disk_coordinates hV hinf
  let A : I → ℝ := fun i => Metric.diam (w '' frontier (realJordanInterior (T i)))
  have hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall (0 : ℂ) L :=
    fun i => terminal_disk_subset_bound (he i) hbound
  have hcl : ∀ i p q u v, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p)
        ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) →
      MapClusterPt v (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q)
        ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) → |v - u| ≤ A i := by
    intro i p q u v hp hq hu hv
    apply a.real_planar_cluster_gap_le hf i w hO (hTO i) hw
    · rw [he i]
      exact mem_image_of_mem _ hp
    · rw [he i]
      exact mem_image_of_mem _ hq
    · simpa only [hU] using hu
    · simpa only [hU] using hv
  have hv' : ContDiffOn ℝ 1 ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))
      (⋃ j, closedBall (c j) (r j))ᶜ := by simpa only [hU] using hv
  have he' : IntegrableOn
      (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
      ((⋃ j, closedBall (c j) (r j))ᶜ) := by simpa only [hU] using henergy
  rw [hU]
  apply vertical_line_payment_on_finite_disk_complement c r A hr
    (fun _ => Metric.diam_nonneg) hL hd hsub hv' he' hcl hJ
  intro y hy
  obtain ⟨s, t, hst, hsV, htV, hsB, htB, hs0, ht1⟩ := hcross y hy
  refine ⟨s, t, hst, ?_, ?_, hsB, htB, hs0, ht1⟩
  · change verticalLine y s ∈ (⋃ j, closedBall (c j) (r j))ᶜ
    rw [← hU]
    exact hsV
  · change verticalLine y t ∈ (⋃ j, closedBall (c j) (r j))ᶜ
    rw [← hU]
    exact htV
theorem TerminalComponentAssignment.vertical_line_payment_source_energy
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (heq : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ openCompletedRegion T)
    (hfix : f OnePoint.infty = OnePoint.infty)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : (ℝ × ℝ) → ℝ)
    (hw : ContDiffOn ℝ ∞ w (realChartDomain (openCompletedRegion T)))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O) (hwO : ContinuousOn w O)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hmetric : ∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p)
    (hg : ∀ x ∈ realChartDomain (openCompletedRegion T), (g x).PosDef)
    (hi : IntegrableOn (gradientEnergy w g) (realChartDomain (openCompletedRegion T)))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ x ∈ J, ∃ s t : ℝ, s < t ∧
      (verticalLine x s : Sphere) ∈ V ∧ (verticalLine x t : Sphere) ∈ V ∧
      verticalLine x s ∈ closedBall 0 L ∧ verticalLine x t ∈ closedBall 0 L ∧
      sphereRealFunction w (fi (verticalLine x s)) = 0 ∧
      sphereRealFunction w (fi (verticalLine x t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ x in realChartDomain (openCompletedRegion T), gradientEnergy w g x) +
      2 * L * Real.sqrt (∑ i, Metric.diam (w '' frontier (realJordanInterior (T i))) ^ 2) := by
  obtain ⟨hv, hfull, he⟩ := transported_real_energy heq (isOpen_openCompletedRegion T)
    hV.1 hinf hfix w hw hmetric hg hi
  have hp := a.vertical_line_payment heq hV (heq.infty_mem_target hinf hfix)
    hL hbound w hO hTO hwO hv hfull hJ hcross
  rwa [he] at hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.VerticalLimitPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem limiting_vertical_terminal_line_payment
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ) (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (a : ∀ n, TerminalComponentAssignment (T n) (f n) (V n))
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hV : ∀ n, IsCircleDomain (V n))
    (hinf : ∀ n, OnePoint.infty ∈ openCompletedRegion (T n))
    (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ n, (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : ℕ → (ℝ × ℝ) → ℝ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (realChartDomain (openCompletedRegion (T n))))
    (O : ℕ → Set (ℝ × ℝ)) (hO : ∀ n, IsOpen (O n))
    (hTO : ∀ n i, frontier (realJordanInterior (T n i)) ⊆ O n)
    (hwO : ∀ n, ContinuousOn (w n) (O n))
    (g : ℕ → (ℝ × ℝ) → PlanarMetric)
    (hmetric : ∀ n p, p ∈ openCompletedRegion (T n) → IsMetricConformalAt (g n) (f n) p)
    (hg : ∀ n x, x ∈ realChartDomain (openCompletedRegion (T n)) → (g n x).PosDef)
    (hi : ∀ n, IntegrableOn (gradientEnergy (w n) (g n))
      (realChartDomain (openCompletedRegion (T n))))
    (band : (n : ℕ) → I n → ℝ) (hband : ∀ n i, 0 ≤ band n i)
    {E B : ℝ} (hE : 0 ≤ E)
    (hbandnorm : ∀ n, Real.sqrt (∑ i, band n i ^ 2) ≤ B)
    (e δ : ℕ → ℝ) (he : Tendsto e atTop (𝓝 (E ^ 2))) (hδ : Tendsto δ atTop (𝓝 0))
    (henergy : ∀ᶠ n in atTop,
      (∫ x in realChartDomain (openCompletedRegion (T n)), gradientEnergy (w n) (g n) x) ≤ e n)
    (hexcess : ∀ᶠ n in atTop, Real.sqrt (∑ i,
      max (diam (w n '' frontier (realJordanInterior (T n i))) - band n i) 0 ^ 2) ≤ δ n)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (verticalLine y s : Sphere) ∈ V n ∧ (verticalLine y t : Sphere) ∈ V n ∧
      verticalLine y s ∈ closedBall 0 L ∧ verticalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction (w n) (fi n (verticalLine y s)) = 0 ∧
      sphereRealFunction (w n) (fi n (verticalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * E + 2 * L * B := by
  have hpay : ∀ᶠ n in atTop, (volume J).toReal ≤
      Real.sqrt Real.pi * L * Real.sqrt (e n) + 2 * L * (B + δ n) := by
    filter_upwards [hcross, henergy, hexcess] with n hn hnE hnA
    have hp := (a n).vertical_line_payment_source_energy (heq n) (hV n)
      (hinf n) (hfix n) hL (hbound n) (w n) (hw n) (hO n) (hTO n) (hwO n)
      (hmetric n) (hg n) (hi n) hJ hn
    have hcost := sqrt_sum_sq_le_of_excess_budget
      (fun i => diam (w n '' frontier (realJordanInterior (T n i)))) (band n)
      (fun _ => diam_nonneg) (hband n) (hbandnorm n) hnA
    exact hp.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnE)
        (mul_nonneg (Real.sqrt_nonneg _) hL))
      (mul_le_mul_of_nonneg_left hcost (mul_nonneg (by norm_num) hL)))
  have hs : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 E) := by
    simpa only [Function.comp_def, Real.sqrt_sq hE] using
      Real.continuous_sqrt.continuousAt.tendsto.comp he
  have ht : Tendsto (fun n => Real.sqrt Real.pi * L * Real.sqrt (e n) +
      2 * L * (B + δ n)) atTop (𝓝 (Real.sqrt Real.pi * L * E + 2 * L * B)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.mul hs).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hδ))
  exact ge_of_tendsto ht hpay
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VerticalRealSequence ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
namespace RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
theorem limiting_vertical_line_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hε : Tendsto ε atTop (𝓝 0)) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (l : ℕ)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (verticalLine y s : Sphere) ∈ (M.stages (r n)).domain ∧
      (verticalLine y t : Sphere) ∈ (M.stages (r n)).domain ∧
      verticalLine y s ∈ closedBall 0 L ∧
      verticalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (verticalLine y s)) = 0 ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (verticalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
        (∫ x in realChartDomain G,
          gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * L * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  classical
  let _ : ∀ n, Fintype (M.stages (r n)).indices := fun n => (M.stages (r n)).finite_indices.fintype
  let T (n : ℕ) := (M.stages (r n)).terminals.H
  let f (n : ℕ) := (M.stages (r n)).forward
  let fi (n : ℕ) := (M.stages (r n)).inverse
  let V (n : ℕ) := (M.stages (r n)).domain
  let w (n : ℕ) := (M.stages (r n)).functions (prefixIndex l (r n))
  let E := ∫ x in realChartDomain G,
    gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x
  have hE : 0 ≤ E := integral_nonneg (fun x => by
    rw [gradientEnergy_spherical]
    positivity)
  have hbound (n : ℕ) : (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall 0 L := by
    have h := (normalized_model_uniform_bound harea (M.stages (r n)).equivalence
      (M.stages (r n)).circle_domain.1 M.radius_pos
      ((M.exterior_core (r n)).trans (M.core_model (r n)))
      ((M.core_conformal (r n)).mono
        ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.exterior_core (r n))))
      (M.stages (r n)).principal).1
    exact fun p hp => image_mono (closedBall_subset_closedBall hL) (h p hp)
  have ha (n : ℕ) : Nonempty (TerminalComponentAssignment (T n) (f n) (V n)) :=
    exists_terminal_component_assignment hsard hsch (T n)
      (M.stages (r n)).terminals.disjoint_closures (M.stages (r n)).equivalence
      (M.stages (r n)).circle_domain.1 (M.stages (r n)).principal.1
  let a (n : ℕ) := Classical.choice (ha n)
  apply limiting_vertical_terminal_line_payment T f fi V a
    (fun n => (M.stages (r n)).equivalence) (fun n => (M.stages (r n)).circle_domain)
    (fun n => (M.stages (r n)).source_infty) (fun n => (M.stages (r n)).principal.1)
    ((mul_nonneg (by norm_num) M.radius_pos.le).trans hL) hbound w
    (fun n => (M.stages (r n)).functions_smooth_source (prefixIndex l (r n)))
    (fun n => (M.stages (r n)).extension) (fun n => (M.stages (r n)).extension_open)
    (fun n => (M.stages (r n)).terminal_frontier_extension)
    (fun n => ((M.stages (r n)).functions_smooth (prefixIndex l (r n))).continuousOn)
    (fun n => (M.stages (r n)).metric) (fun n => (M.stages (r n)).metric_conformal)
    (fun n x _ => (M.stages (r n)).metric_pos x)
    (fun n => (M.stages (r n)).functions_integrable_source (prefixIndex l (r n)))
    (fun n s => d.upper l s - d.lower l s) (fun _ s => d.width_nonneg l s)
    (Real.sqrt_nonneg E) (fun n =>
      finite_label_band_norm_le (fun s : (M.stages (r n)).indices => (s : S))
        Subtype.val_injective (fun s => d.upper l s - d.lower l s) (d.width_summable l))
    (fun n => E + ε (r n)) (fun n => ε (r n)) ?_ (hε.comp hr) ?_ ?_ hJ hcross
  · simpa only [Real.sq_sqrt hE, add_zero, Function.comp_def] using
      tendsto_const_nhds.add (hε.comp hr)
  · filter_upwards [hr (prefixIndex_eq l)] with n hn
    change (prefixIndex l (r n)).val = l at hn
    have h := (M.stages (r n)).source_energy_lt (prefixIndex l (r n))
    simpa only [CountableRealCoordinates.Stage, hn] using h.le
  · filter_upwards [hr (prefixIndex_eq l)] with n hn
    change (prefixIndex l (r n)).val = l at hn
    have h := (M.stages (r n)).excess (prefixIndex l (r n))
    simpa only [terminalOscillation, hn, tsum_fintype] using h.le
end RealModelExhaustion
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBarrierCollapse ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem RealModelExhaustion.real_projection_payment
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    {l : ℕ} (B : RetainedRealBarrier d F l)
    {C : Set ℂ} (hC : IsCompact C) (hCB : C ⊆ jordanInterior B.target_inner)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    (hBL : closure (jordanInterior B.target_outer) ⊆ ball 0 L) :
    (volume (Complex.re '' C)).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
        (∫ x in realChartDomain G,
          gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * L * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  apply M.limiting_vertical_line_payment hsard hsch harea hε r hr l hL
    (hC.image Complex.continuous_re).measurableSet
  exact M.eventually_vertical_test_crossings hsch hG r hr F hF hlim B.inner B.outer
    B.inner_index B.outer_index l B.value_one B.value_zero B.target_inner B.target_outer
    B.inner_image B.outer_image B.inner_side B.outer_side B.nested hC hCB hBL
theorem RealModelExhaustion.real_projection_zero_of_vanishing_barriers
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (labels : ℕ → ℕ) (B : ∀ k, RetainedRealBarrier d F (labels k))
    {C : Set ℂ} (hC : IsCompact C)
    (hCB : ∀ k, C ⊆ jordanInterior (B k).target_inner)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    (hBL : ∀ k, closure (jordanInterior (B k).target_outer) ⊆ ball 0 L)
    (hsmall : Tendsto (fun k =>
      Real.sqrt (∫ x in realChartDomain G,
        gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2))
      atTop (𝓝 0)) : volume (Complex.re '' C) = 0 := by
  have hL0 : 0 ≤ L := (mul_nonneg (by norm_num) M.radius_pos.le).trans hL
  have hpay (k : ℕ) := M.real_projection_payment hsard hsch harea hG hε r hr F hF hlim
    (B k) hC (hCB k) hL (hBL k)
  have hbound : ∀ k, (volume (Complex.re '' C)).toReal ≤
      ((Real.sqrt Real.pi + 2) * L) *
        (Real.sqrt (∫ x in realChartDomain G,
          gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x) +
        Real.sqrt (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2)) := by
    intro k
    apply (hpay k).trans
    have ha := Real.sqrt_nonneg (∫ x in realChartDomain G,
      gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x)
    have hb := Real.sqrt_nonneg (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2)
    have hp := Real.sqrt_nonneg Real.pi
    nlinarith [mul_nonneg hL0 ha, mul_nonneg hL0 hb, mul_nonneg hp (mul_nonneg hL0 hb)]
  have hz : (volume (Complex.re '' C)).toReal = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    have ht := hsmall.const_mul ((Real.sqrt Real.pi + 2) * L)
    rw [mul_zero] at ht
    exact ge_of_tendsto ht (Eventually.of_forall hbound)
  have hfinite : volume (Complex.re '' C) ≠ ⊤ :=
    (hC.image Complex.continuous_re).measure_ne_top
  simpa only [ENNReal.toReal_eq_zero_iff, hfinite, or_false] using hz
theorem RealModelExhaustion.subsingleton_of_vanishing_barriers
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
      finiteCoord ((M.stages (r n)).forward (z : Sphere))) F
      atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (labels : ℕ → ℕ) (B : ∀ k, RetainedRealBarrier d F (labels k))
    {C : Set ℂ} (hC : IsCompact C) (hconn : IsConnected C)
    (hCB : ∀ k, C ⊆ jordanInterior (B k).target_inner)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    (hBL : ∀ k, closure (jordanInterior (B k).target_outer) ⊆ ball 0 L)
    (hsmall : Tendsto (fun k =>
      Real.sqrt (∫ x in realChartDomain G,
        gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2))
      atTop (𝓝 0)) : C.Subsingleton :=
  subsingleton_of_zero_projection_measure hC hconn
    (M.real_projection_zero_of_vanishing_barriers hsard hsch harea hG hε
      r hr F hF hlim labels B hC hCB hL hBL hsmall)
    (M.projection_zero_of_vanishing_barriers hsard hsch harea hG hε
      r hr F hF hlim labels B hC hCB hL hBL hsmall)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedAssignedEnds ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem exists_normalized_limit_with_assigned_ends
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
      ∀ b, ∃ (d : (j : ℕ) → Fin (C j).count) (p : Sphere), p ∈ (extendAtInfinity F '' G)ᶜ ∧
        connectedComponentIn Gᶜ (q b) = ⋂ j, closedTerminalCap ((C j).disk (d j)) ∧
        connectedComponentIn (extendAtInfinity F '' G)ᶜ p = ⋂ j, closedTerminalCap (J j (d j)) ∧
        ((↑) : ℂ → Sphere) '' closedBall (c b) (r b) ⊆
          connectedComponentIn (extendAtInfinity F '' G)ᶜ p ∧
        Tendsto (fun n => hausdorffDist
          (finiteCoord '' connectedComponentIn (V (s n))ᶜ ((a (s n)).point (t (s n) b)))
          (closedBall (c b) (r b))) atTop (𝓝 0) := by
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
    hJd, hJe, hside, ?_⟩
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


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RealMarkedModels ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def CountableRealCoordinates.sourceMark {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} (d : CountableRealCoordinates G π σ) (s : S) : Sphere :=
  Classical.choose (d.labels_dust s)
theorem CountableRealCoordinates.sourceMark_outside
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (d : CountableRealCoordinates G π σ) (s : S) : d.sourceMark s ∈ Gᶜ :=
  (Classical.choose_spec (d.labels_dust s)).1
theorem CountableRealCoordinates.sourceMark_image
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (d : CountableRealCoordinates G π σ) (s : S) : π (d.sourceMark s) = σ s :=
  (Classical.choose_spec (d.labels_dust s)).2
theorem CountableRealCoordinates.sourceMark_component
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (d : CountableRealCoordinates G π σ)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (s : S) : connectedComponentIn Gᶜ (d.sourceMark s) = π ⁻¹' {σ s} := by
  ext x
  constructor
  · intro hx
    have he := (hr (d.sourceMark s) x).mpr (Or.inr ⟨d.sourceMark_outside s, hx⟩)
    exact he.symm.trans (d.sourceMark_image s)
  · intro hx
    have he : π (d.sourceMark s) = π x := (d.sourceMark_image s).trans hx.symm
    rcases (hr (d.sourceMark s) x).mp he with h | h
    · exact h ▸ mem_connectedComponentIn (d.sourceMark_outside s)
    · exact h.2
namespace RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
public def markIndex (n : ℕ) (s : S) : (M.stages n).indices := by
  classical
  exact if h : s ∈ (M.stages n).indices then ⟨s, h⟩
  else ⟨Classical.choose (M.indices_nonempty n ⟨s⟩),
    Classical.choose_spec (M.indices_nonempty n ⟨s⟩)⟩
theorem eventually_markIndex (s : S) :
    ∀ᶠ n in atTop, (M.markIndex n s : S) = s := by
  classical
  filter_upwards [M.marks s] with n hn
  simp [markIndex, hn]
theorem eventually_sourceMark_captured (s : S) :
    ∀ᶠ n in atTop, d.sourceMark s ∈
      closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) := by
  have hinf : OnePoint.infty ∈ G :=
    M.core_source 0 (M.plane_core 0 (Or.inr rfl))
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
    ∀ᶠ n in atTop, closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) ⊆
      π ⁻¹' W := by
  filter_upwards [M.eventually_markIndex s, hO] with n hn hOn
  rintro p ⟨z, hz, rfl⟩
  have h := (M.stages n).terminals.closure_subset (M.markIndex n s) hz
  change π (z : Sphere) ∈ O n (M.markIndex n s) at h
  rw [hn] at h
  exact hOn h
end RealModelExhaustion
public structure AssignedRealModelLimit {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} {d : CountableRealCoordinates G π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} (M : RealModelExhaustion d O ε) where
  assignment : ∀ n, TerminalComponentAssignment (M.stages n).terminals.H
    (M.stages n).forward (M.stages n).domain
  subsequence : ℕ → ℕ
  function : ℂ → ℂ
  center : S → ℂ
  radius : S → ℝ
  cores : ℕ → SmoothJordanCore G
  contours : ∀ j, Fin (cores j).count → ℂ ≃ₜ ℂ
  strict : StrictMono subsequence
  converges : TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
    finiteCoord ((M.stages (subsequence n)).forward (z : Sphere))) function
    atTop (((↑) : ℂ → Sphere) ⁻¹' G)
  normalized : IsPrincipalNormalized (extendAtInfinity function)
  conformal : IsConformalEquivalence (extendAtInfinity function) G (extendAtInfinity function '' G)
  bounds : ∀ s, ‖center s‖ ≤ 3 * M.radius ∧ radius s ∈ Icc 0 (3 * M.radius)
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
      (finiteCoord '' connectedComponentIn (M.stages (subsequence n)).domainᶜ
        ((assignment (subsequence n)).point (M.markIndex (subsequence n) s)))
      (closedBall (center s) (radius s))) atTop (𝓝 0)
theorem RealModelExhaustion.exists_assigned_limit
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {S : Type*} [Countable S] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε) (hG : IsOpen G) (hconn : IsConnected G) :
    Nonempty (AssignedRealModelLimit M) := by
  let _ : ∀ n, Fintype (M.stages n).indices := fun n => (M.stages n).finite_indices.fintype
  obtain ⟨a, s, F, c, r, C, J, hs, hl, hn, he, hb, hnest, hcover, hboundary,
      hdisj, himage, hside, hmark⟩ :=
    exists_normalized_limit_with_assigned_ends harea hmontel hhurwitz hzero hsard hsch
      (fun n => (M.stages n).terminals.H) (fun n => (M.stages n).terminals.disjoint_closures)
      (fun n => (M.stages n).forward) (fun n => (M.stages n).inverse)
      (fun n => (M.stages n).domain) (fun n => (M.stages n).equivalence)
      (fun n => (M.stages n).circle_domain) M.plane_open M.plane_connected M.plane_monotone
      (fun n z hz => M.core_model n (M.plane_core n (Or.inl ⟨z, hz, rfl⟩)))
      (fun n => (M.core_conformal n).mono (fun _ hp => M.plane_core n (Or.inl hp)))
      M.radius_pos (fun n => (M.exterior_core n).trans (M.core_model n))
      (fun n => (M.core_conformal n).mono
        ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.exterior_core n)))
      (fun n => (M.stages n).principal) M.exterior_plane hG hconn M.exhausts
      d.sourceMark d.sourceMark_outside M.markIndex M.eventually_sourceMark_captured
  exact ⟨⟨a, s, F, c, r, C, J, hs, hl, hn, he, hb, hnest, hcover, hboundary,
    hdisj, himage, hside, hmark⟩⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RealTargetEnds ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure RealTargetEnd {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} {d : CountableRealCoordinates G π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    (L : AssignedRealModelLimit M) (q : Sphere) where
  address : ∀ n, Fin (L.cores n).count
  point : Sphere
  outside : point ∈ (extendAtInfinity L.function '' G)ᶜ
  source : connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((L.cores n).disk (address n))
  target : connectedComponentIn (extendAtInfinity L.function '' G)ᶜ point =
    ⋂ n, closedTerminalCap (L.contours n (address n))
  nested : ∀ n, closedTerminalCap (L.contours (n + 1) (address (n + 1))) ⊆
    ((↑) : ℂ → Sphere) '' jordanInterior (L.contours n (address n))
theorem AssignedRealModelLimit.exists_target_end
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    {M : RealModelExhaustion d O ε} (L : AssignedRealModelLimit M)
    (hG : IsOpen G) {q : Sphere} (hq : q ∈ Gᶜ) : Nonempty (RealTargetEnd L q) := by
  obtain ⟨b, p, hp, hs, ht, hn⟩ := corresponding_target_end_of_source hG
    L.conformal.1 L.conformal.bijOn.injOn L.cores L.contours L.nested L.exhausts
    L.disjoint L.image_core L.boundary L.side hq
  exact ⟨⟨b, p, hp, hs, ht, hn⟩⟩
namespace RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd L q)
public def plane : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹'
  connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point
theorem cap_antitone : Antitone (fun n => closedTerminalCap (L.contours n (E.address n))) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (E.nested n).trans (image_mono subset_closure)
theorem plane_inside (n : ℕ) : E.plane ⊆ jordanInterior (L.contours n (E.address n)) := by
  intro z hz
  have hc : (z : Sphere) ∈ ⋂ j, closedTerminalCap (L.contours j (E.address j)) := E.target ▸ hz
  exact OnePoint.coe_injective.mem_set_image.mp
    (E.nested n (mem_iInter.mp hc (n + 1)))
theorem cap_inside_outer {n : ℕ} (hn : 0 < n) :
    closure (jordanInterior (L.contours n (E.address n))) ⊆
      jordanInterior (L.contours 0 (E.address 0)) := by
  intro z hz
  have hc : (z : Sphere) ∈ closedTerminalCap (L.contours 1 (E.address 1)) :=
    E.cap_antitone hn ⟨z, hz, rfl⟩
  exact OnePoint.coe_injective.mem_set_image.mp (E.nested 0 hc)
theorem infinity_not_mem : OnePoint.infty ∉
    connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point := by
  intro h
  have hinf : OnePoint.infty ∈ G := M.core_source 0 (M.plane_core 0 (Or.inr rfl))
  apply connectedComponentIn_subset _ _ h
  exact ⟨OnePoint.infty, hinf, by simp⟩
theorem sphere_image_plane : ((↑) : ℂ → Sphere) '' E.plane =
    connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point := by
  apply image_preimage_eq_of_subset
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact (E.infinity_not_mem hp).elim
  | coe z => exact ⟨z, rfl⟩
theorem plane_compact : IsCompact E.plane := by
  apply isCompact_finite_preimage _ E.infinity_not_mem
  rw [E.target]
  exact isClosed_iInter fun n => (isCompact_closedTerminalCap _).isClosed
theorem plane_connected : IsConnected E.plane := by
  have hc : IsConnected (((↑) : ℂ → Sphere) '' E.plane) := by
    rw [E.sphere_image_plane]
    exact isConnected_connectedComponentIn_iff.mpr E.outside
  refine ⟨?_, OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
    hc.isPreconnected⟩
  obtain ⟨p, z, hz, _⟩ := hc.nonempty
  exact ⟨z, hz⟩
public def barrier {n : ℕ} (hn : 0 < n) (l : ℕ)
    (hOne : ∀ z ∈ frontier (jordanInterior ((L.cores n).disk (E.address n))),
      d.physical l (Complex.equivRealProdCLM z) = 1)
    (hZero : ∀ z ∈ frontier (jordanInterior ((L.cores 0).disk (E.address 0))),
      d.physical l (Complex.equivRealProdCLM z) = 0) : RetainedRealBarrier d L.function l where
  inner := L.cores n
  outer := L.cores 0
  inner_index := E.address n
  outer_index := E.address 0
  value_one := hOne
  value_zero := hZero
  target_inner := L.contours n (E.address n)
  target_outer := L.contours 0 (E.address 0)
  inner_image := L.boundary n (E.address n)
  outer_image := L.boundary 0 (E.address 0)
  inner_side := L.side n (E.address n)
  outer_side := L.side 0 (E.address 0)
  nested := E.cap_inside_outer hn
theorem subsingleton_of_small_tests
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (levels labels : ℕ → ℕ) (hlevels : ∀ k, 0 < levels k)
    (hOne : ∀ k, ∀ z ∈ frontier (jordanInterior ((L.cores (levels k)).disk (E.address (levels k)))),
      d.physical (labels k) (Complex.equivRealProdCLM z) = 1)
    (hZero : ∀ k, ∀ z ∈ frontier (jordanInterior ((L.cores 0).disk (E.address 0))),
      d.physical (labels k) (Complex.equivRealProdCLM z) = 0)
    (hsmall : Tendsto (fun k =>
      Real.sqrt (∫ x in realChartDomain G,
        gradientEnergy (d.physical (labels k)) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper (labels k) s - d.lower (labels k) s) ^ 2)) atTop (𝓝 0)) :
    E.plane.Subsingleton := by
  have hF : ContinuousOn L.function (((↑) : ℂ → Sphere) ⁻¹' G) := by
    intro z hz
    have h := continuousAt_finite_part_of_conformalAt (L.conformal.1 _ hz)
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using h.continuousWithinAt
  obtain ⟨R, _, hR⟩ := (isCompact_closure_jordanInterior
    (L.contours 0 (E.address 0))).isBounded.exists_pos_norm_lt
  let D := max (3 * M.radius) R
  apply M.subsingleton_of_vanishing_barriers (L := D) hsard hsch harea hG hε
    L.subsequence L.strict.tendsto_atTop L.function hF L.converges labels
    (fun k => E.barrier (hlevels k) (labels k) (hOne k) (hZero k))
    E.plane_compact E.plane_connected (fun k => E.plane_inside (levels k)) (le_max_left _ _) ?_ hsmall
  intro k z hz
  have h := hR z hz
  exact mem_ball_zero_iff.mpr (h.trans_le (le_max_right _ _))
end RealTargetEnd
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ShrinkingRealModels ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def modelError (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem modelError_pos (n : ℕ) : 0 < modelError n := by
  unfold modelError
  positivity
theorem modelError_tendsto : Tendsto modelError atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
noncomputable local instance : MetricSpace Sphere := sphereMetric
public def markedNeighborhoods {S : Type*} (σ : S → Sphere) (n : ℕ) (s : S) : Set Sphere :=
  ball (σ s) (modelError n)
theorem markedNeighborhoods_nhds {S : Type*} (σ : S → Sphere) (n : ℕ) (s : S) :
    markedNeighborhoods σ n s ∈ 𝓝 (σ s) :=
  ball_mem_nhds _ (modelError_pos n)
theorem markedNeighborhoods_shrink {S : Type*} (σ : S → Sphere) (s : S)
    {W : Set Sphere} (hW : W ∈ 𝓝 (σ s)) :
    ∀ᶠ n in atTop, markedNeighborhoods σ n s ⊆ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [modelError_tendsto.eventually (gt_mem_nhds hδ)] with n hn
  exact (ball_subset_ball hn.le).trans hball
theorem exists_shrinking_real_model_exhaustion
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G)
    {π : Sphere → Sphere} (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {S : Type*} [Countable S] {σ : S → Sphere} (d : CountableRealCoordinates G π σ)
    (hcompat : d.NaturalCompatibility) :
    Nonempty (RealModelExhaustion d (markedNeighborhoods σ) modelError) :=
  exists_real_model_exhaustion hsard hsch hcompact hfinite hG hconn hinf
    hπ hclosed hsurj hr hTD d hcompat (markedNeighborhoods σ) (markedNeighborhoods_nhds σ)
    modelError modelError_pos
theorem RealModelExhaustion.eventually_marked_cap_in_nhds
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    (M : RealModelExhaustion d (markedNeighborhoods σ) modelError)
    (s : S) {W : Set Sphere} (hW : W ∈ 𝓝 (σ s)) :
    ∀ᶠ n in atTop, closedTerminalCap ((M.stages n).terminals.H (M.markIndex n s)) ⊆
      π ⁻¹' W :=
  M.eventually_marked_cap_subset s (markedNeighborhoods_shrink σ s hW)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealSourceBarriers ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd L q)
theorem source_cap_antitone :
    Antitone (fun n => closedTerminalCap ((L.cores n).disk (E.address n))) := by
  apply antitone_nat_of_succ_le
  intro n
  have hs := (matched_jordan_disk_subset_iff L.conformal.bijOn.injOn
    ((L.cores n).disk (E.address n)) ((L.cores (n + 1)).disk (E.address (n + 1)))
    (L.contours n (E.address n)) (L.contours (n + 1) (E.address (n + 1)))
    ((L.cores (n + 1)).boundary_subset_domain (E.address (n + 1)))
    (L.boundary (n + 1) (E.address (n + 1))) (L.side n (E.address n))).mpr (E.nested n)
  exact hs.trans (image_mono subset_closure)
theorem exists_positive_level_in_neighborhood
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U) :
    ∃ n, 0 < n ∧ closedTerminalCap ((L.cores n).disk (E.address n)) ⊆ π ⁻¹' U := by
  have hsub : (⋂ n, closedTerminalCap ((L.cores n).disk (E.address n))) ⊆ π ⁻¹' U := by
    rw [← E.source]
    intro x hx
    have he := (hr q x).mpr (Or.inr ⟨hq, hx⟩)
    change π x ∈ U
    rw [← he]
    exact hqU
  obtain ⟨n, hn⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap _).isClosed) E.source_cap_antitone
    (hU.preimage hπ) hsub
  exact ⟨n + 1, Nat.succ_pos _, (E.source_cap_antitone (Nat.le_succ n)).trans hn⟩
theorem exists_positive_level_test_one
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (l : ℕ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (hone : ∀ x ∈ U ∩ d.source, d.coordinate l x = 1) :
    ∃ n, 0 < n ∧ ∀ z ∈ frontier (jordanInterior ((L.cores n).disk (E.address n))),
      d.physical l (Complex.equivRealProdCLM z) = 1 := by
  obtain ⟨n, hn, hcap⟩ := E.exists_positive_level_in_neighborhood hπ hr hq hU hqU
  refine ⟨n, hn, ?_⟩
  intro z hz
  have hzG := (L.cores n).boundary_subset_domain (E.address n) ⟨z, hz, rfl⟩
  rw [d.pullback l z hzG]
  exact hone (π z) ⟨hcap ⟨z, frontier_subset_closure hz, rfl⟩, d.source_map z hzG⟩
theorem target_eq_singleton_of_plane_subsingleton (h : E.plane.Subsingleton) :
    connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point = {E.point} := by
  apply Subset.antisymm
  · intro p hp
    have hpoint : E.point ∈ ((↑) : ℂ → Sphere) '' E.plane :=
      E.sphere_image_plane.symm ▸ mem_connectedComponentIn E.outside
    rw [← E.sphere_image_plane] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨w, hw, he⟩ := hpoint
    exact (congrArg ((↑) : ℂ → Sphere) (h hz hw)).trans he
  · exact singleton_subset_iff.mpr (mem_connectedComponentIn E.outside)
theorem target_eq_singleton_of_small_local_plateaus
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ (l : ℕ) (U : Set Sphere),
      IsOpen U ∧ π q ∈ U ∧ (∀ x ∈ U ∩ d.source, d.coordinate l x = 1) ∧
      (∀ z ∈ frontier (jordanInterior ((L.cores 0).disk (E.address 0))),
        d.physical l (Complex.equivRealProdCLM z) = 0) ∧
      Real.sqrt (∫ x in realChartDomain G,
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) < δ) :
    connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point = {E.point} := by
  choose labels U hU hqU hOne hZero hsize using fun k => hsmall (modelError k) (modelError_pos k)
  choose levels hlevels hvalues using fun k =>
    E.exists_positive_level_test_one hπ hr hq (labels k) (hU k) (hqU k) (hOne k)
  apply E.target_eq_singleton_of_plane_subsingleton
  apply E.subsingleton_of_small_tests hsard hsch harea hG hε
    levels labels hlevels hvalues hZero
  exact squeeze_zero (fun k => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun k => (hsize k).le) modelError_tendsto
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathHitLaws ===
section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev PathTime := Icc (0 : ℝ) 1
section ClosedRelation
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [TopologicalSpace Ω] [TopologicalSpace X]
  [BorelSpace Ω] [BorelSpace X]
  [SecondCountableTopology Ω] [SecondCountableTopology X]
  [PseudoMetrizableSpace Ω] [PseudoMetrizableSpace X]
omit [PseudoMetrizableSpace Ω] [PseudoMetrizableSpace X] in
theorem product_dirac_closed_section {H : Set (Ω × X)} (hH : IsClosed H)
    (μ : ProbabilityMeasure Ω) (x : X) :
    ((μ.prod (diracProba x) : ProbabilityMeasure (Ω × X)) : Measure (Ω × X)) H =
      (μ : Measure Ω) {ω | (ω, x) ∈ H} := by
  rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_apply_symm hH.measurableSet]
  change (∫⁻ y, (μ : Measure Ω) ((fun ω => (ω, y)) ⁻¹' H) ∂Measure.dirac x) = _
  rw [lintegral_dirac' _ (measurable_measure_prodMk_right hH.measurableSet)]
  rfl
theorem closed_section_probability_upperSemicontinuous {H : Set (Ω × X)}
    (hH : IsClosed H) :
    UpperSemicontinuous (fun p : ProbabilityMeasure Ω × X =>
      (p.1 : Measure Ω) {ω | (ω, p.2) ∈ H}) := by
  have hc : Continuous (fun p : ProbabilityMeasure Ω × X => p.1.prod (diracProba p.2)) :=
    ProbabilityMeasure.continuous_prod.comp
      (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd))
  apply upperSemicontinuous_iff_limsup_le.mpr
  intro p
  simpa only [product_dirac_closed_section hH] using
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hc.continuousAt hH
end ClosedRelation
section Paths
variable {X : Type*} [MetricSpace X]
public def pathHitSet : Set (C(PathTime, X) × X) :=
  {p | ∃ t : PathTime, p.1 t = p.2}
theorem isClosed_pathHitSet : IsClosed (pathHitSet (X := X)) := by
  let K : Set ((C(PathTime, X) × X) × PathTime) :=
    {p | p.1.1 p.2 = p.1.2}
  have hK : IsClosed K := isClosed_eq
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (continuous_snd.comp continuous_fst)
  have he : Prod.fst '' K = pathHitSet (X := X) := by
    ext p
    constructor
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(p, t), ht, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace K hK
theorem isClosed_paths_hitting (x : X) :
    IsClosed {γ : C(PathTime, X) | ∃ t : PathTime, γ t = x} :=
  isClosed_pathHitSet.preimage (continuous_id.prodMk continuous_const)
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def pathHitProbability (μ : ProbabilityMeasure C(PathTime, X)) (x : X) : ℝ≥0∞ :=
  (μ : Measure C(PathTime, X)) {γ | ∃ t : PathTime, γ t = x}
theorem pathHitProbability_upperSemicontinuous :
    UpperSemicontinuous (fun p : ProbabilityMeasure C(PathTime, X) × X =>
      pathHitProbability p.1 p.2) :=
  closed_section_probability_upperSemicontinuous isClosed_pathHitSet
theorem measurable_pathHitProbability_point (μ : ProbabilityMeasure C(PathTime, X)) :
    Measurable (pathHitProbability μ) :=
  (pathHitProbability_upperSemicontinuous.comp
    (continuous_const.prodMk continuous_id)).measurable
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [BorelSpace C(PathTime, X)] in
theorem pathHitProbability_le_one (μ : ProbabilityMeasure C(PathTime, X)) (x : X) :
    pathHitProbability μ x ≤ 1 := prob_le_one
theorem pathHitProbability_comp_upperSemicontinuous
    {Z : Type*} [TopologicalSpace Z] {law : Z → ProbabilityMeasure C(PathTime, X)}
    (hlaw : Continuous law) :
    UpperSemicontinuous (fun p : Z × X => pathHitProbability (law p.1) p.2) :=
  pathHitProbability_upperSemicontinuous.comp
    ((hlaw.comp continuous_fst).prodMk continuous_snd)
end Paths
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathLawMixtures ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
public def probabilityMixture (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure Ω)
    (hlaw : Measurable law) : ProbabilityMeasure Ω :=
  ⟨(P : Measure Z).bind (fun z => (law z : Measure Ω)),
    isProbabilityMeasure_bind
      (measurable_subtype_coe.comp hlaw).aemeasurable
      (Eventually.of_forall fun _ => inferInstance)⟩
theorem probabilityMixture_apply (P : ProbabilityMeasure Z)
    (law : Z → ProbabilityMeasure Ω) (hlaw : Measurable law)
    {E : Set Ω} (hE : MeasurableSet E) :
    (probabilityMixture P law hlaw : Measure Ω) E =
      ∫⁻ z, (law z : Measure Ω) E ∂(P : Measure Z) :=
  Measure.bind_apply hE (measurable_subtype_coe.comp hlaw).aemeasurable
section Paths
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def pathHitReal (μ : ProbabilityMeasure C(PathTime, X)) (x : X) : ℝ :=
  (pathHitProbability μ x).toReal
omit [BorelSpace C(PathTime, X)] in
theorem pathHitReal_nonneg (μ : ProbabilityMeasure C(PathTime, X)) (x : X) :
    0 ≤ pathHitReal μ x := ENNReal.toReal_nonneg
omit [BorelSpace C(PathTime, X)] in
theorem pathHitReal_le_one (μ : ProbabilityMeasure C(PathTime, X)) (x : X) :
    pathHitReal μ x ≤ 1 := by
  simpa only [pathHitReal, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (pathHitProbability_le_one μ x)
theorem measurable_pathHitProbability (x : X) :
    Measurable (fun μ : ProbabilityMeasure C(PathTime, X) => pathHitProbability μ x) :=
  (Measure.measurable_coe (isClosed_paths_hitting x).measurableSet).comp
    measurable_subtype_coe
theorem integrable_pathHitReal (P : ProbabilityMeasure Z)
    {law : Z → ProbabilityMeasure C(PathTime, X)} (hlaw : Measurable law) (x : X) :
    Integrable (fun z => pathHitReal (law z) x) (P : Measure Z) := by
  apply Integrable.of_bound
    (((measurable_pathHitProbability x).comp hlaw).ennreal_toReal.aestronglyMeasurable) 1
  exact Eventually.of_forall fun z => by
    change ‖pathHitReal (law z) x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pathHitReal_nonneg _ _)]
    exact pathHitReal_le_one _ _
theorem pathHitProbability_mixture (P : ProbabilityMeasure Z)
    (law : Z → ProbabilityMeasure C(PathTime, X)) (hlaw : Measurable law) (x : X) :
    pathHitProbability (probabilityMixture P law hlaw) x =
      ∫⁻ z, pathHitProbability (law z) x ∂(P : Measure Z) :=
  probabilityMixture_apply P law hlaw (isClosed_paths_hitting x).measurableSet
theorem pathHitReal_mixture (P : ProbabilityMeasure Z)
    (law : Z → ProbabilityMeasure C(PathTime, X)) (hlaw : Measurable law) (x : X) :
    pathHitReal (probabilityMixture P law hlaw) x =
      ∫ z, pathHitReal (law z) x ∂(P : Measure Z) := by
  rw [pathHitReal, pathHitProbability_mixture]
  exact (integral_toReal ((measurable_pathHitProbability x).comp hlaw).aemeasurable
    (Eventually.of_forall fun z => lt_of_le_of_lt
      (pathHitProbability_le_one (law z) x) (by simp))).symm
public def HasHitNormBound (μ : ProbabilityMeasure C(PathTime, X)) (C : ℝ) : Prop :=
  ∀ (F : Finset X) (w : X → ℝ), (∀ x ∈ F, 0 ≤ w x) →
    ∑ x ∈ F, w x * pathHitReal μ x ≤ C * Real.sqrt (∑ x ∈ F, w x ^ 2)
theorem HasHitNormBound.mixture (P : ProbabilityMeasure Z)
    (law : Z → ProbabilityMeasure C(PathTime, X)) (hlaw : Measurable law)
    {C : ℝ} (hbound : ∀ᵐ z ∂(P : Measure Z), HasHitNormBound (law z) C) :
    HasHitNormBound (probabilityMixture P law hlaw) C := by
  intro F w hw
  have hi (x : X) : Integrable (fun z => w x * pathHitReal (law z) x) (P : Measure Z) :=
    (integrable_pathHitReal P hlaw x).const_mul (w x)
  calc
    ∑ x ∈ F, w x * pathHitReal (probabilityMixture P law hlaw) x =
        ∫ z, ∑ x ∈ F, w x * pathHitReal (law z) x ∂(P : Measure Z) := by
      simp_rw [pathHitReal_mixture, ← integral_const_mul]
      exact (integral_finsetSum F fun x _ => hi x).symm
    _ ≤ ∫ _ : Z, C * Real.sqrt (∑ x ∈ F, w x ^ 2) ∂(P : Measure Z) :=
      integral_mono_ae (integrable_finsetSum F fun x _ => hi x) (integrable_const _)
        (hbound.mono fun _ hz => hz F w hw)
    _ = C * Real.sqrt (∑ x ∈ F, w x ^ 2) := by simp
omit [BorelSpace C(PathTime, X)] in
theorem HasHitNormBound.sum_sq_le {μ : ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    (hbound : HasHitNormBound μ C) (F : Finset X) :
    ∑ x ∈ F, pathHitReal μ x ^ 2 ≤ C ^ 2 := by
  have h := hbound F (pathHitReal μ) (fun x _ => pathHitReal_nonneg μ x)
  simp only [← sq] at h
  have hs : 0 ≤ ∑ x ∈ F, pathHitReal μ x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt := Real.sq_sqrt hs
  have hp := Real.sqrt_nonneg (∑ x ∈ F, pathHitReal μ x ^ 2)
  nlinarith [sq_nonneg (Real.sqrt (∑ x ∈ F, pathHitReal μ x ^ 2) - C)]
omit [BorelSpace C(PathTime, X)] in
theorem HasHitNormBound.summable_sq {μ : ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    (hbound : HasHitNormBound μ C) :
    Summable (fun x => pathHitReal μ x ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) hbound.sum_sq_le
omit [BorelSpace C(PathTime, X)] in
theorem HasHitNormBound.countable_positive_support
    {μ : ProbabilityMeasure C(PathTime, X)} {C : ℝ}
    (hbound : HasHitNormBound μ C) :
    {x | 0 < pathHitProbability μ x}.Countable := by
  apply hbound.summable_sq.countable_support.mono
  intro x hx
  change pathHitReal μ x ^ 2 ≠ 0
  apply pow_ne_zero
  exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt hx)
    (ne_of_lt (lt_of_le_of_lt (pathHitProbability_le_one μ x) (by simp))))
end Paths
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.HitNormTopology ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
section Paths
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem pathHitReal_upperSemicontinuous :
    UpperSemicontinuous (fun p : ProbabilityMeasure C(PathTime, X) × X =>
      pathHitReal p.1 p.2) := by
  intro p c hc
  have hfinite : pathHitProbability p.1 p.2 ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (pathHitProbability_le_one _ _) (by simp))
  have he := pathHitProbability_upperSemicontinuous p (ENNReal.ofReal c)
    ((ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hc)
  exact he.mono fun _ h => ENNReal.toReal_lt_of_lt_ofReal h
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [BorelSpace C(PathTime, X)] in
theorem hasHitNormBound_iff_sum_sq_le
    (μ : ProbabilityMeasure C(PathTime, X)) {C : ℝ} (hC : 0 ≤ C) :
    HasHitNormBound μ C ↔ ∀ F : Finset X, ∑ x ∈ F, pathHitReal μ x ^ 2 ≤ C ^ 2 := by
  constructor
  · exact fun h => h.sum_sq_le
  · intro h F w _
    have hsqrt : Real.sqrt (∑ x ∈ F, pathHitReal μ x ^ 2) ≤ C :=
      (Real.sqrt_le_iff).mpr ⟨hC, h F⟩
    calc
      ∑ x ∈ F, w x * pathHitReal μ x ≤
          Real.sqrt (∑ x ∈ F, w x ^ 2) *
            Real.sqrt (∑ x ∈ F, pathHitReal μ x ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (∑ x ∈ F, w x ^ 2) * C :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
end Paths
theorem isOpen_forall_compact_upper_bound {Z T : Type*}
    [TopologicalSpace Z] [TopologicalSpace T] [CompactSpace T]
    {f : Z × T → ℝ} (hf : UpperSemicontinuous f) (C : ℝ) :
    IsOpen {z | ∀ t, f (z, t) < C} := by
  have hc : IsClosed {p : Z × T | C ≤ f p} := hf.isClosed_preimage C
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp.isOpen_compl using 1
  ext z
  simp only [mem_compl_iff, mem_image, mem_ofPred_eq, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, not_le]
theorem upperSemicontinuous_nonnegative_mul {Z : Type*} [TopologicalSpace Z]
    {f g : Z → ℝ} (hf : UpperSemicontinuous f) (hg : UpperSemicontinuous g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) :
    UpperSemicontinuous (fun z => f z * g z) := by
  intro z c hc
  have hcont : Continuous (fun δ : ℝ => (f z + δ) * (g z + δ)) := by fun_prop
  have he : ∀ᶠ δ : ℝ in 𝓝 0, (f z + δ) * (g z + δ) < c := by
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hc))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  have hr2 : 0 < r / 2 := half_pos hr
  have hm : (f z + r / 2) * (g z + r / 2) < c :=
    hball (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hr2] using half_lt_self hr)
  filter_upwards [hf z (f z + r / 2) (by linarith),
    hg z (g z + r / 2) (by linarith)] with y hyf hyg
  exact lt_of_le_of_lt
    (mul_le_mul hyf.le hyg.le (hg0 y) (by linarith [hf0 z])) hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.HitConfigurations ===
section
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public abbrev HitConfigurationAmbient (X : Type*) (n : ℕ) :=
  (Fin n → X) × (Fin n → Icc (0 : ℝ) 1)
public def hitConfigurationSet {X : Type*} [MetricSpace X] (n : ℕ) (r : ℝ) :
    Set (HitConfigurationAmbient X n) :=
  {p | (∑ i, (p.2 i : ℝ) ^ 2) ≤ 1 ∧
    ∀ i j, i ≠ j → r ≤ dist (p.1 i) (p.1 j)}
theorem isClosed_hitConfigurationSet {X : Type*} [MetricSpace X] (n : ℕ) (r : ℝ) :
    IsClosed (hitConfigurationSet (X := X) n r) := by
  have h1 : IsClosed {p : HitConfigurationAmbient X n | (∑ i, (p.2 i : ℝ) ^ 2) ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {p : HitConfigurationAmbient X n |
      ∀ i j, i ≠ j → r ≤ dist (p.1 i) (p.1 j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  exact h1.inter h2
public abbrev HitConfiguration (X : Type*) [MetricSpace X] (n : ℕ) (r : ℝ) :=
  hitConfigurationSet (X := X) n r
public instance {X : Type*} [MetricSpace X] [CompactSpace X] (n : ℕ) (r : ℝ) :
    CompactSpace (HitConfiguration X n r) :=
  isCompact_iff_compactSpace.mp (isClosed_hitConfigurationSet n r).isCompact
public def weightedConfigurationHits {X Z : Type*} [MetricSpace X]
    [MeasurableSpace C(PathTime, X)] (law : Z → ProbabilityMeasure C(PathTime, X))
    {n : ℕ} {r : ℝ} (z : Z) (p : HitConfiguration X n r) : ℝ :=
  ∑ i, (p.val.2 i : ℝ) * pathHitReal (law z) (p.val.1 i)
theorem weightedConfigurationHits_nonneg {X Z : Type*} [MetricSpace X]
    [MeasurableSpace C(PathTime, X)] (law : Z → ProbabilityMeasure C(PathTime, X))
    {n : ℕ} {r : ℝ} (z : Z) (p : HitConfiguration X n r) :
    0 ≤ weightedConfigurationHits law z p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.val.2 i).property.1 (pathHitReal_nonneg _ _)
theorem weightedConfigurationHits_upperSemicontinuous
    {X Z : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
    [TopologicalSpace Z] {law : Z → ProbabilityMeasure C(PathTime, X)}
    (hlaw : Continuous law) (n : ℕ) (r : ℝ) :
    UpperSemicontinuous (fun q : Z × HitConfiguration X n r =>
      weightedConfigurationHits law q.1 q.2) := by
  apply upperSemicontinuous_sum
  intro i _
  have hw : Continuous (fun q : Z × HitConfiguration X n r => (q.2.val.2 i : ℝ)) :=
    by fun_prop
  have hh : UpperSemicontinuous (fun q : Z × HitConfiguration X n r =>
      pathHitReal (law q.1) (q.2.val.1 i)) :=
    pathHitReal_upperSemicontinuous.comp
      ((hlaw.comp continuous_fst).prodMk (by fun_prop))
  exact upperSemicontinuous_nonnegative_mul hw.upperSemicontinuous hh
    (fun q => (q.2.val.2 i).property.1) (fun _ => pathHitReal_nonneg _ _)
theorem exists_open_uniform_configuration_bound
    {X Z : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
    [TopologicalSpace Z] {law : Z → ProbabilityMeasure C(PathTime, X)}
    (hlaw : Continuous law) {n : ℕ} {r c : ℝ} {z : Z}
    (hz : ∀ p : HitConfiguration X n r, weightedConfigurationHits law z p < c) :
    ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∀ y ∈ U, ∀ p : HitConfiguration X n r, weightedConfigurationHits law y p < c := by
  exact ⟨_, isOpen_forall_compact_upper_bound
    (weightedConfigurationHits_upperSemicontinuous hlaw n r) c, hz, fun _ h => h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ConfigurationNorm ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_reciprocal_separation {X I : Type*} [MetricSpace X] [Finite I]
    (x : I → X) (hx : Injective x) :
    ∃ m : ℕ, ∀ i j, i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (x i) (x j) := by
  obtain ⟨c, hc, hsep⟩ := (Set.finite_range x).relatively_discrete
  obtain ⟨a, ha, hac⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha0
  refine ⟨m, fun i j hij => hm.le.trans ?_⟩
  have hd := hac.le.trans (hsep (x i) (mem_range_self i) (x j) (mem_range_self j)
    (fun h => hij (hx h)))
  rw [edist_dist] at hd
  have hdreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal dist_nonneg] using hdreal
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)]
  (μ : ProbabilityMeasure C(PathTime, X)) {B : ℝ}
public def HasConfigurationBounds (B : ℝ) : Prop :=
  ∀ n m : ℕ, ∀ p : HitConfiguration X n (1 / ((m : ℝ) + 1)),
    weightedConfigurationHits (fun _ : Unit => μ) () p ≤ B
theorem configuration_bound_of_injective
    (h : HasConfigurationBounds μ B) {n : ℕ} (x : Fin n → X) (hx : Injective x)
    (w : Fin n → Icc (0 : ℝ) 1) (hw : (∑ i, (w i : ℝ) ^ 2) ≤ 1) :
    ∑ i, (w i : ℝ) * pathHitReal μ (x i) ≤ B := by
  obtain ⟨m, hm⟩ := exists_reciprocal_separation x hx
  exact h n m ⟨(x, w), hw, hm⟩
theorem configuration_square_sum_le
    (h : HasConfigurationBounds μ B) (hB : 0 ≤ B)
    {n : ℕ} (x : Fin n → X) (hx : Injective x) :
    ∑ i, pathHitReal μ (x i) ^ 2 ≤ B ^ 2 := by
  let v : Fin n → ℝ := fun i => pathHitReal μ (x i)
  let s : ℝ := Real.sqrt (∑ i, v i ^ 2)
  have hv (i) : 0 ≤ v i := pathHitReal_nonneg _ _
  have hsum : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : s ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt hsum
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  by_cases hsz : s = 0
  · have hz : (∑ i, v i ^ 2) = 0 := by nlinarith
    change (∑ i, v i ^ 2) ≤ B ^ 2
    rw [hz]
    positivity
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  have hvi (i) : v i ≤ s := by
    have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  let w : Fin n → Icc (0 : ℝ) 1 := fun i =>
    ⟨v i / s, div_nonneg (hv i) hs0, (div_le_one hsp).mpr (hvi i)⟩
  have hw : (∑ i, (w i : ℝ) ^ 2) ≤ 1 := by
    change (∑ i, (v i / s) ^ 2) ≤ 1
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← hs, div_self (pow_ne_zero 2 hsz)]
  have hb := configuration_bound_of_injective μ h x hx w hw
  have heq : (∑ i, (w i : ℝ) * pathHitReal μ (x i)) = s := by
    change (∑ i, (v i / s) * v i) = s
    calc
      _ = (∑ i, v i ^ 2) / s := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = s := by rw [← hs]; field_simp
  rw [heq] at hb
  change (∑ i, v i ^ 2) ≤ B ^ 2
  nlinarith
theorem hasHitNormBound_of_configuration_bounds
    (h : HasConfigurationBounds μ B) (hB : 0 ≤ B) : HasHitNormBound μ B := by
  classical
  apply (hasHitNormBound_iff_sum_sq_le μ hB).mpr
  intro F
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  have he : Injective (fun i : Fin (Fintype.card F) => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hb := configuration_square_sum_le μ h hB (fun i => (e i).val) he
  rw [e.sum_comp (fun a : F => pathHitReal μ a.val ^ 2)] at hb
  rw [Finset.sum_coe_sort F (fun x : X => pathHitReal μ x ^ 2)] at hb
  exact hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VisitCounts ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def separatedTimeSet (n : ℕ) (r : ℝ) : Set (Fin n → PathTime) :=
  {t | ∀ i j, i ≠ j → r ≤ dist (t i) (t j)}
public abbrev SeparatedTimes (n : ℕ) (r : ℝ) := separatedTimeSet n r
theorem isClosed_separatedTimeSet (n : ℕ) (r : ℝ) : IsClosed (separatedTimeSet n r) := by
  simp only [separatedTimeSet, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
public instance (n : ℕ) (r : ℝ) : CompactSpace (SeparatedTimes n r) :=
  isCompact_iff_compactSpace.mp (isClosed_separatedTimeSet n r).isCompact
public def separatedVisitSet {X : Type*} [MetricSpace X] (n : ℕ) (r : ℝ) :
    Set (C(PathTime, X) × X) :=
  {q | ∃ t : SeparatedTimes n r, ∀ i, q.1 (t.val i) = q.2}
theorem isClosed_separatedVisitSet {X : Type*} [MetricSpace X] (n : ℕ) (r : ℝ) :
    IsClosed (separatedVisitSet (X := X) n r) := by
  let H : Set ((C(PathTime, X) × X) × SeparatedTimes n r) :=
    {q | ∀ i, q.1.1 (q.2.val i) = q.1.2}
  have hH : IsClosed H := by
    simp only [H, ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_eq
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
    · exact continuous_snd.comp continuous_fst
  have heq : Prod.fst '' H = separatedVisitSet (X := X) n r := by
    ext q
    constructor
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(q, t), ht, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace H hH
public def visitAtLeastSet {X : Type*} [MetricSpace X] (n : ℕ) :
    Set (C(PathTime, X) × X) :=
  {q | ∃ t : Fin n → PathTime, Injective t ∧ ∀ i, q.1 (t i) = q.2}
theorem visitAtLeastSet_eq_iUnion {X : Type*} [MetricSpace X] (n : ℕ) :
    visitAtLeastSet (X := X) n =
      ⋃ m : ℕ, separatedVisitSet n (1 / ((m : ℝ) + 1)) := by
  ext q
  constructor
  · rintro ⟨t, ht, heq⟩
    obtain ⟨m, hm⟩ := exists_reciprocal_separation t ht
    exact mem_iUnion.mpr ⟨m, ⟨⟨t, hm⟩, heq⟩⟩
  · intro h
    obtain ⟨m, t, ht⟩ := mem_iUnion.mp h
    refine ⟨t.val, ?_, ht⟩
    intro i j hij
    by_contra hne
    have hd := t.property i j hne
    rw [hij, dist_self] at hd
    have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_visitAtLeastSet (n : ℕ) :
    MeasurableSet (visitAtLeastSet (X := X) n) := by
  rw [visitAtLeastSet_eq_iUnion]
  exact MeasurableSet.iUnion fun m => (isClosed_separatedVisitSet n (1 / ((m : ℝ) + 1))).measurableSet
public def visitCount (γ : C(PathTime, X)) (x : X) : ℝ≥0∞ := by
  classical
  exact ⨆ n : ℕ, if (γ, x) ∈ visitAtLeastSet n then (n : ℝ≥0∞) else 0
theorem measurable_visitCount : Measurable (fun q : C(PathTime, X) × X => visitCount q.1 q.2) := by
  classical
  unfold visitCount
  apply Measurable.iSup
  intro n
  exact measurable_const.piecewise (measurableSet_visitAtLeastSet (X := X) n) measurable_const
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem visitCount_ge_nat {γ : C(PathTime, X)} {x : X} {n : ℕ}
    (h : (γ, x) ∈ visitAtLeastSet n) : (n : ℝ≥0∞) ≤ visitCount γ x := by
  classical
  calc
    (n : ℝ≥0∞) = (if (γ, x) ∈ visitAtLeastSet n then (n : ℝ≥0∞) else 0) :=
      (if_pos h).symm
    _ ≤ visitCount γ x := le_iSup (fun k : ℕ =>
      if (γ, x) ∈ visitAtLeastSet k then (k : ℝ≥0∞) else 0) n
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem visitCount_eq_zero_of_not_hit {γ : C(PathTime, X)} {x : X}
    (h : ¬∃ t, γ t = x) : visitCount γ x = 0 := by
  classical
  apply le_antisymm ?_ bot_le
  apply iSup_le
  intro n
  split
  · rename_i hn
    rcases n with _ | n
    · simp
    · obtain ⟨t, _, ht⟩ := hn
      exact (h ⟨t 0, ht 0⟩).elim
  · exact le_rfl
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem one_le_visitCount_of_hit {γ : C(PathTime, X)} {x : X}
    (h : ∃ t, γ t = x) : 1 ≤ visitCount γ x := by
  obtain ⟨t, ht⟩ := h
  have h1 := visitCount_ge_nat (γ := γ) (x := x) (n := 1)
    ⟨fun _ => t, fun _ _ _ => Subsingleton.elim _ _, fun _ => ht⟩
  simpa only [Nat.cast_one] using h1
public def meanVisitCount (μ : ProbabilityMeasure C(PathTime, X)) (x : X) : ℝ≥0∞ :=
  ∫⁻ γ, visitCount γ x ∂(μ : Measure C(PathTime, X))
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem pathHitProbability_le_meanVisitCount (μ : ProbabilityMeasure C(PathTime, X)) (x : X) :
    pathHitProbability μ x ≤ meanVisitCount μ x := by
  let H : Set C(PathTime, X) := {γ | ∃ t, γ t = x}
  calc
    pathHitProbability μ x = ∫⁻ γ, H.indicator (fun _ => (1 : ℝ≥0∞)) γ
        ∂(μ : Measure C(PathTime, X)) := by
      rw [lintegral_indicator (isClosed_paths_hitting x).measurableSet]
      simp only [lintegral_one, Measure.restrict_apply_univ]
      rfl
    _ ≤ meanVisitCount μ x := by
      apply lintegral_mono
      intro γ
      by_cases h : γ ∈ H
      · simpa only [Set.indicator_of_mem h] using one_le_visitCount_of_hit h
      · simp only [Set.indicator_of_notMem h]
        exact bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VisitCardinality ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem visitCount_eq_tsum (γ : C(PathTime, X)) (x : X) :
    visitCount γ x = ∑' t : PathTime, if γ t = x then (1 : ℝ≥0∞) else 0 := by
  classical
  apply le_antisymm
  · unfold visitCount
    apply iSup_le
    intro n
    split
    · rename_i hn
      obtain ⟨t, ht, heq⟩ := hn
      calc
        (n : ℝ≥0∞) = ∑' i : Fin n, if γ (t i) = x then (1 : ℝ≥0∞) else 0 := by
          simp only [heq, ite_true, tsum_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ ∑' t : PathTime, if γ t = x then (1 : ℝ≥0∞) else 0 :=
          ENNReal.tsum_comp_le_tsum_of_injective ht (fun t => if γ t = x then 1 else 0)
    · exact bot_le
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    let E := F.filter (fun t => γ t = x)
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    have ht : (γ, x) ∈ visitAtLeastSet (Fintype.card E) := by
      refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
      intro i
      exact (Finset.mem_filter.mp (e i).property).2
    have hb := visitCount_ge_nat ht
    simpa only [Finset.sum_boole, Fintype.card_coe] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedTimeCounts ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {Z : Type*}
public def timeCount (R : Set (Z × PathTime)) (z : Z) : ℝ≥0∞ :=
  ∑' t : PathTime, if (z, t) ∈ R then (1 : ℝ≥0∞) else 0
public def timeWitnessSet (R : Set (Z × PathTime)) (n : ℕ) : Set Z :=
  {z | ∃ t : Fin n → PathTime, Injective t ∧ ∀ i, (z, t i) ∈ R}
public def separatedTimeWitnessSet (R : Set (Z × PathTime)) (n : ℕ) (r : ℝ) : Set Z :=
  {z | ∃ t : SeparatedTimes n r, ∀ i, (z, t.val i) ∈ R}
theorem timeCount_eq_iSup (R : Set (Z × PathTime)) (z : Z) :
    timeCount R z = ⨆ n : ℕ, if z ∈ timeWitnessSet R n then (n : ℝ≥0∞) else 0 := by
  apply le_antisymm
  · rw [timeCount, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    let E := F.filter (fun t => (z, t) ∈ R)
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    have ht : z ∈ timeWitnessSet R (Fintype.card E) := by
      refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
      intro i
      exact (Finset.mem_filter.mp (e i).property).2
    have hb : (Fintype.card E : ℝ≥0∞) ≤
        ⨆ n : ℕ, if z ∈ timeWitnessSet R n then (n : ℝ≥0∞) else 0 := by
      exact (if_pos ht).symm.le.trans (le_iSup
        (fun n : ℕ => if z ∈ timeWitnessSet R n then (n : ℝ≥0∞) else 0) _)
    simpa only [Finset.sum_boole, Fintype.card_coe] using hb
  · apply iSup_le
    intro n
    split
    · rename_i hn
      obtain ⟨t, ht, hR⟩ := hn
      calc
        (n : ℝ≥0∞) = ∑' i : Fin n, if (z, t i) ∈ R then (1 : ℝ≥0∞) else 0 := by
          simp only [hR, ite_true, tsum_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ timeCount R z := ENNReal.tsum_comp_le_tsum_of_injective ht
          (fun t : PathTime => if (z, t) ∈ R then 1 else 0)
    · exact bot_le
theorem timeWitnessSet_eq_iUnion (R : Set (Z × PathTime)) (n : ℕ) :
    timeWitnessSet R n = ⋃ m : ℕ, separatedTimeWitnessSet R n (1 / ((m : ℝ) + 1)) := by
  ext z
  constructor
  · rintro ⟨t, ht, hR⟩
    obtain ⟨m, hm⟩ := exists_reciprocal_separation t ht
    exact mem_iUnion.mpr ⟨m, ⟨⟨t, hm⟩, hR⟩⟩
  · intro h
    obtain ⟨m, t, hR⟩ := mem_iUnion.mp h
    refine ⟨t.val, ?_, hR⟩
    intro i j hij
    by_contra hne
    have hd := t.property i j hne
    rw [hij, dist_self] at hd
    have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
variable [TopologicalSpace Z]
theorem isClosed_separatedTimeWitnessSet {R : Set (Z × PathTime)} (hR : IsClosed R)
    (n : ℕ) (r : ℝ) : IsClosed (separatedTimeWitnessSet R n r) := by
  let H : Set (Z × SeparatedTimes n r) := {q | ∀ i, (q.1, q.2.val i) ∈ R}
  have hH : IsClosed H := by
    change IsClosed {q : Z × SeparatedTimes n r | ∀ i, (q.1, q.2.val i) ∈ R}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => hR.preimage (continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  have hproj : Prod.fst '' H = separatedTimeWitnessSet R n r := by
    ext z
    constructor
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(z, t), ht, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace H hH
variable [MeasurableSpace Z] [BorelSpace Z]
theorem measurable_timeCount {R : Set (Z × PathTime)} (hR : IsClosed R) :
    Measurable (timeCount R) := by
  change Measurable (fun z => timeCount R z)
  simp_rw [timeCount_eq_iSup]
  apply Measurable.iSup
  intro n
  apply measurable_const.piecewise _ measurable_const
  rw [timeWitnessSet_eq_iUnion]
  exact MeasurableSet.iUnion fun m =>
    (isClosed_separatedTimeWitnessSet hR n (1 / ((m : ℝ) + 1))).measurableSet
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathTags ===
section
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public abbrev TagParameters (n : ℕ) :=
  (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle) × PathTime × PathTime
public abbrev TagData := Σ n : ℕ, TagParameters n
public def TagSlot := Unit ⊕ TagData
public instance : TopologicalSpace TagSlot := inferInstanceAs (TopologicalSpace (Unit ⊕ TagData))
public instance : SecondCountableTopology TagSlot :=
  inferInstanceAs (SecondCountableTopology (Unit ⊕ TagData))
public instance : MeasurableSpace TagSlot := borel TagSlot
public instance : BorelSpace TagSlot := ⟨rfl⟩
public def tagLeft : TagSlot → PathTime :=
  Sum.elim (fun _ => ⊤) (fun t => t.2.2.2.1)
public def tagRight : TagSlot → PathTime :=
  Sum.elim (fun _ => ⊥) (fun t => t.2.2.2.2)
theorem continuous_tagLeft : Continuous tagLeft :=
  continuous_const.sumElim (continuous_sigma fun _ => continuous_snd.snd.fst)
theorem continuous_tagRight : Continuous tagRight :=
  continuous_const.sumElim (continuous_sigma fun _ => continuous_snd.snd.snd)
public abbrev TaggedPath (X : Type*) [TopologicalSpace X] :=
  C(PathTime, X) × (ℕ → TagSlot)
public def residualTimeGraph {X : Type*} [TopologicalSpace X] (B : Set X) :
    Set (TaggedPath X × PathTime) :=
  {q | q.1.1 q.2 ∈ B ∧ ∀ k,
    q.2 ≤ tagLeft (q.1.2 k) ∨ tagRight (q.1.2 k) ≤ q.2}
theorem isClosed_residualTimeGraph {X : Type*} [TopologicalSpace X]
    {B : Set X} (hB : IsClosed B) : IsClosed (residualTimeGraph B) := by
  apply IsClosed.inter
  · exact hB.preimage (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd))
  · change IsClosed {q : TaggedPath X × PathTime | ∀ k,
      q.2 ≤ tagLeft (q.1.2 k) ∨ tagRight (q.1.2 k) ≤ q.2}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro k
    exact (isClosed_le (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp (continuous_tagLeft.comp
        ((continuous_apply k).comp continuous_fst.snd)))).union
      (isClosed_le (continuous_subtype_val.comp (continuous_tagRight.comp
        ((continuous_apply k).comp continuous_fst.snd)))
        (continuous_subtype_val.comp continuous_snd))
public def residualTimes {X : Type*} [TopologicalSpace X] (B : Set X) (Γ : TaggedPath X) :
    Set PathTime := {t | (Γ, t) ∈ residualTimeGraph B}
theorem isCompact_residualTimes {X : Type*} [TopologicalSpace X]
    {B : Set X} (hB : IsClosed B) (Γ : TaggedPath X) : IsCompact (residualTimes B Γ) :=
  ((isClosed_residualTimeGraph hB).preimage (continuous_const.prodMk continuous_id)).isCompact
theorem residualTimes_eq {X : Type*} [TopologicalSpace X] (B : Set X) (Γ : TaggedPath X) :
    residualTimes B Γ = Γ.1 ⁻¹' B \ ⋃ k, Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k)) := by
  ext t
  simp only [residualTimes, residualTimeGraph, mem_ofPred_eq, mem_sdiff,
    mem_preimage, mem_iUnion, mem_Ioo, not_exists, not_and_or, not_lt]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MomentLawBounds ===
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
theorem lintegral_probabilityMixture (P : ProbabilityMeasure Z)
    (law : Z → ProbabilityMeasure Ω) (hlaw : Measurable law)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(probabilityMixture P law hlaw : Measure Ω) =
      ∫⁻ z, ∫⁻ x, f x ∂(law z : Measure Ω) ∂(P : Measure Z) := by
  exact Measure.lintegral_bind (measurable_subtype_coe.comp hlaw).aemeasurable hf.aemeasurable
public def CountableMomentBounds (cost : ℕ → Ω → ℝ≥0∞) (budget : ℕ → ℝ≥0∞)
    (μ : ProbabilityMeasure Ω) : Prop :=
  ∀ n, ∫⁻ x, cost n x ∂(μ : Measure Ω) ≤ budget n
theorem measurableSet_countableMomentBounds (cost : ℕ → Ω → ℝ≥0∞)
    (hcost : ∀ n, Measurable (cost n)) (budget : ℕ → ℝ≥0∞) :
    MeasurableSet {μ : ProbabilityMeasure Ω | CountableMomentBounds cost budget μ} := by
  simp only [CountableMomentBounds, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_le ((Measure.measurable_lintegral (hcost n)).comp measurable_subtype_coe)
    measurable_const
theorem CountableMomentBounds.mixture (cost : ℕ → Ω → ℝ≥0∞)
    (hcost : ∀ n, Measurable (cost n)) (budget : ℕ → ℝ≥0∞)
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure Ω) (hlaw : Measurable law)
    (hbound : ∀ᵐ z ∂(P : Measure Z), CountableMomentBounds cost budget (law z)) :
    CountableMomentBounds cost budget (probabilityMixture P law hlaw) := by
  intro n
  rw [lintegral_probabilityMixture P law hlaw (hcost n)]
  calc
    _ ≤ ∫⁻ _z, budget n ∂(P : Measure Z) :=
      lintegral_mono_ae (hbound.mono fun z hz => hz n)
    _ = budget n := by simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanVisits ===
section
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_meanVisitCount :
    Measurable (fun q : ProbabilityMeasure C(PathTime, X) × X => meanVisitCount q.1 q.2) := by
  let κ : Kernel (ProbabilityMeasure C(PathTime, X) × X) C(PathTime, X) :=
    ⟨fun q => (q.1 : Measure C(PathTime, X)), measurable_subtype_coe.comp measurable_fst⟩
  let : IsMarkovKernel κ := ⟨fun q => q.1.prop⟩
  have hm : Measurable (fun q : (ProbabilityMeasure C(PathTime, X) × X) × C(PathTime, X) =>
      visitCount q.2 q.1.2) :=
    measurable_visitCount.comp (measurable_snd.prodMk measurable_fst.snd)
  exact hm.lintegral_kernel_prod_right' (κ := κ)
theorem meanVisitCount_mixture {Z : Type*} [MeasurableSpace Z]
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure C(PathTime, X))
    (hlaw : Measurable law) (x : X) :
    meanVisitCount (probabilityMixture P law hlaw) x =
      ∫⁻ z, meanVisitCount (law z) x ∂(P : Measure Z) := by
  exact lintegral_probabilityMixture P law hlaw
    (measurable_visitCount.comp (measurable_id.prodMk measurable_const))
theorem meanVisitCount_finite_ae {Z : Type*} [MeasurableSpace Z]
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure C(PathTime, X))
    (hlaw : Measurable law) (x : X)
    (h : meanVisitCount (probabilityMixture P law hlaw) x < ∞) :
    ∀ᵐ z ∂(P : Measure Z), meanVisitCount (law z) x < ∞ := by
  rw [meanVisitCount_mixture P law hlaw x] at h
  exact ae_lt_top (measurable_meanVisitCount.comp (hlaw.prodMk measurable_const)) h.ne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathTolls ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def boundaryToll (γ : C(PathTime, X)) (m : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PathTime, m (γ t)
theorem boundaryToll_eq_visits (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    boundaryToll γ m = ∑' x, m x * visitCount γ x := by
  rw [boundaryToll, ← ENNReal.tsum_fiberwise (fun t => m (γ t)) γ]
  apply tsum_congr
  intro x
  rw [visitCount_eq_tsum, ← ENNReal.tsum_mul_left,
    tsum_subtype (γ ⁻¹' {x}) (fun t : PathTime => m (γ t))]
  apply tsum_congr
  intro t
  by_cases h : γ t = x
  · simp [h, Set.indicator]
  · simp [h, Set.indicator]
theorem boundaryToll_eq_support (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    boundaryToll γ m = ∑' x : Function.support m, m x * visitCount γ x := by
  rw [boundaryToll_eq_visits]
  symm
  apply tsum_subtype_eq_of_support_subset (f := fun x : X => m x * visitCount γ x)
  intro x hx
  contrapose! hx
  simp only [Function.mem_support] at hx ⊢
  simp [hx]
omit [MetricSpace X] in
theorem countable_support_of_summable_sq {m : X → ℝ}
    (hm : Summable (fun x => (m x) ^ 2)) :
    (Function.support (fun x => ENNReal.ofReal (m x))).Countable := by
  apply hm.countable_support.mono
  intro x hx
  simp only [Function.mem_support] at hx ⊢
  exact pow_ne_zero _ (fun h => hx (by simp [h]))
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_boundaryToll {m : X → ℝ≥0∞} (hm : (Function.support m).Countable) :
    Measurable (fun γ : C(PathTime, X) => boundaryToll γ m) := by
  let : Countable (Function.support m) := hm.to_subtype
  simp_rw [boundaryToll_eq_support]
  exact Measurable.tsum fun x => measurable_const.mul
    (measurable_visitCount.comp (measurable_id.prodMk measurable_const))
theorem measurable_boundaryToll_of_summable_sq {m : X → ℝ}
    (hm : Summable (fun x => (m x) ^ 2)) :
    Measurable (fun γ : C(PathTime, X) => boundaryToll γ (fun x => ENNReal.ofReal (m x))) :=
  measurable_boundaryToll (countable_support_of_summable_sq hm)
theorem lintegral_boundaryToll (μ : ProbabilityMeasure C(PathTime, X))
    {m : X → ℝ≥0∞} (hm : (Function.support m).Countable) :
    ∫⁻ γ, boundaryToll γ m ∂(μ : Measure _) =
      ∑' x : Function.support m, m x * meanVisitCount μ x := by
  let : Countable (Function.support m) := hm.to_subtype
  simp_rw [boundaryToll_eq_support]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro x
    exact lintegral_const_mul _
      (measurable_visitCount.comp (measurable_id.prodMk measurable_const))
  · intro x
    exact (measurable_const.mul
      (measurable_visitCount.comp (measurable_id.prodMk measurable_const))).aemeasurable
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ResidualVisits ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def residualVisitRelation (B : Set X) (I : Set PathTime) :
    Set ((TaggedPath X × X) × PathTime) :=
  {q | q.2 ∈ residualTimes B q.1.1 ∧ q.2 ∈ I ∧ q.1.1.1 q.2 = q.1.2}
theorem isClosed_residualVisitRelation {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) : IsClosed (residualVisitRelation B I) :=
  ((isClosed_residualTimeGraph hB).preimage
    (continuous_fst.fst.prodMk continuous_snd)).inter
      ((hI.preimage continuous_snd).inter (isClosed_eq
        (continuous_eval.comp (continuous_fst.fst.fst.prodMk continuous_snd)) continuous_fst.snd))
public def residualVisitCount (B : Set X) (I : Set PathTime) (Γ : TaggedPath X) (x : X) : ℝ≥0∞ :=
  timeCount (residualVisitRelation B I) (Γ, x)
public def residualToll (B : Set X) (I : Set PathTime) (m : X → ℝ≥0∞) (Γ : TaggedPath X) : ℝ≥0∞ :=
  ∑' t : PathTime, if t ∈ residualTimes B Γ ∧ t ∈ I then m (Γ.1 t) else 0
theorem residualToll_eq_visits (B : Set X) (I : Set PathTime)
    (m : X → ℝ≥0∞) (Γ : TaggedPath X) :
    residualToll B I m Γ = ∑' x, m x * residualVisitCount B I Γ x := by
  rw [residualToll, ← ENNReal.tsum_fiberwise
    (fun t => if t ∈ residualTimes B Γ ∧ t ∈ I then m (Γ.1 t) else 0) Γ.1]
  apply tsum_congr
  intro x
  rw [residualVisitCount, timeCount, ← ENNReal.tsum_mul_left,
    tsum_subtype (Γ.1 ⁻¹' {x})
      (fun t : PathTime => if t ∈ residualTimes B Γ ∧ t ∈ I then m (Γ.1 t) else 0)]
  apply tsum_congr
  intro t
  by_cases he : Γ.1 t = x <;>
    by_cases ht : t ∈ residualTimes B Γ ∧ t ∈ I <;>
      simp [Set.indicator, residualVisitRelation, he, ht]
theorem residualToll_eq_support (B : Set X) (I : Set PathTime)
    (m : X → ℝ≥0∞) (Γ : TaggedPath X) :
    residualToll B I m Γ = ∑' x : Function.support m, m x * residualVisitCount B I Γ x := by
  rw [residualToll_eq_visits]
  symm
  apply tsum_subtype_eq_of_support_subset
    (f := fun x : X => m x * residualVisitCount B I Γ x)
  intro x hx
  contrapose! hx
  simp only [Function.mem_support] at hx ⊢
  simp [hx]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_residualVisitCount {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) :
    Measurable (fun q : TaggedPath X × X => residualVisitCount B I q.1 q.2) :=
  measurable_timeCount (isClosed_residualVisitRelation hB hI)
theorem measurable_residualToll {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) {m : X → ℝ≥0∞}
    (hm : (Function.support m).Countable) : Measurable (residualToll B I m) := by
  let : Countable (Function.support m) := hm.to_subtype
  change Measurable (fun Γ => residualToll B I m Γ)
  simp_rw [residualToll_eq_support]
  exact Measurable.tsum fun x => measurable_const.mul
    ((measurable_residualVisitCount hB hI).comp (measurable_id.prodMk measurable_const))
theorem measurable_residualToll_of_summable_sq {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) {m : X → ℝ}
    (hm : Summable (fun x => (m x) ^ 2)) :
    Measurable (residualToll B I (fun x => ENNReal.ofReal (m x))) :=
  measurable_residualToll hB hI (countable_support_of_summable_sq hm)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ResidualIncidence ===
section
open Set Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
public def separatedResidualIncidence (B : Set X) (I : Set PathTime)
    (R : Set (Y × X)) (P : Set X) (r : ℝ) : Set (TaggedPath X × Y) :=
  {q | ∃ t ∈ residualTimes B q.1, t ∈ I ∧ (q.2, q.1.1 t) ∈ R ∧
    ∀ p ∈ P, r ≤ dist (q.1.1 t) p}
theorem isClosed_separatedResidualIncidence {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) {R : Set (Y × X)} (hR : IsClosed R)
    (P : Set X) (r : ℝ) : IsClosed (separatedResidualIncidence B I R P r) := by
  let H : Set ((TaggedPath X × Y) × PathTime) :=
    {q | q.2 ∈ residualTimes B q.1.1 ∧ q.2 ∈ I ∧ (q.1.2, q.1.1.1 q.2) ∈ R ∧
      ∀ p ∈ P, r ≤ dist (q.1.1.1 q.2) p}
  have he : Continuous (fun q : (TaggedPath X × Y) × PathTime => q.1.1.1 q.2) :=
    continuous_eval.comp (continuous_fst.fst.fst.prodMk continuous_snd)
  have hH : IsClosed H := by
    refine ((isClosed_residualTimeGraph hB).preimage
      (continuous_fst.fst.prodMk continuous_snd)).inter ?_
    refine (hI.preimage continuous_snd).inter ?_
    refine (hR.preimage (continuous_fst.snd.prodMk he)).inter ?_
    change IsClosed {q : (TaggedPath X × Y) × PathTime |
      ∀ p ∈ P, r ≤ dist (q.1.1.1 q.2) p}
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const (he.dist continuous_const)
  have hproj : Prod.fst '' H = separatedResidualIncidence B I R P r := by
    ext q
    constructor
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(q, t), ht, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace H hH
public def residualIncidence (B : Set X) (I : Set PathTime) (R : Set (Y × X))
    (P : Set X) : Set (TaggedPath X × Y) :=
  {q | ∃ t ∈ residualTimes B q.1, t ∈ I ∧ (q.2, q.1.1 t) ∈ R ∧ q.1.1 t ∉ P}
omit [TopologicalSpace Y] in
theorem residualIncidence_eq_iUnion (B : Set X) (I : Set PathTime)
    (R : Set (Y × X)) {P : Set X} (hP : IsClosed P) :
    residualIncidence B I R P =
      ⋃ n : ℕ, separatedResidualIncidence B I R P (1 / ((n : ℝ) + 1)) := by
  ext q
  constructor
  · rintro ⟨t, ht, hI, hR, hnot⟩
    obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp hP.isOpen_compl (q.1.1 t) hnot
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.mpr ⟨n, t, ht, hI, hR, fun p hp => hn.le.trans ?_⟩
    by_contra h
    have hd : dist p (q.1.1 t) < ε := by simpa only [dist_comm] using not_le.mp h
    exact hball hd hp
  · intro h
    obtain ⟨n, t, ht, hI, hR, hsep⟩ := mem_iUnion.mp h
    refine ⟨t, ht, hI, hR, ?_⟩
    intro hp
    have h := hsep _ hp
    rw [dist_self] at h
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
variable [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_residualIncidence {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) {R : Set (Y × X)} (hR : IsClosed R)
    {P : Set X} (hP : P.Finite) : MeasurableSet (residualIncidence B I R P) := by
  rw [residualIncidence_eq_iUnion B I R hP.isClosed]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_separatedResidualIncidence hB hI hR P (1 / ((n : ℝ) + 1))).measurableSet
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ResidualImage ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def residualImage (B : Set X) (Γ : TaggedPath X) : Set X :=
  Γ.1 '' residualTimes B Γ
theorem isCompact_residualImage {B : Set X} (hB : IsClosed B) (Γ : TaggedPath X) :
    IsCompact (residualImage B Γ) :=
  (isCompact_residualTimes hB Γ).image Γ.1.continuous
theorem residualImage_subset (B : Set X) (Γ : TaggedPath X) : residualImage B Γ ⊆ B := by
  rintro x ⟨t, ht, rfl⟩
  exact ht.1
public def residualImageGraph (B : Set X) : Set (TaggedPath X × X) :=
  {q | q.2 ∈ residualImage B q.1}
theorem isClosed_residualImageGraph {B : Set X} (hB : IsClosed B) :
    IsClosed (residualImageGraph B) := by
  let H : Set ((TaggedPath X × X) × PathTime) :=
    {q | (q.1.1, q.2) ∈ residualTimeGraph B ∧ q.1.1.1 q.2 = q.1.2}
  have hH : IsClosed H :=
    ((isClosed_residualTimeGraph hB).preimage
      (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq (continuous_eval.comp
          (continuous_fst.fst.fst.prodMk continuous_snd)) continuous_fst.snd)
  have heq : Prod.fst '' H = residualImageGraph B := by
    ext q
    constructor
    · rintro ⟨⟨p, t⟩, ⟨ht, heq⟩, rfl⟩
      exact ⟨t, ht, heq⟩
    · rintro ⟨t, ht, heq⟩
      exact ⟨(q, t), ⟨ht, heq⟩, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace H hH
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_residualImageMass {B : Set X} (hB : IsClosed B)
    (ν : Measure X) [SFinite ν] :
    Measurable (fun Γ : TaggedPath X => ν (residualImage B Γ)) :=
  measurable_measure_prodMk_left (isClosed_residualImageGraph hB).measurableSet
theorem measurableSet_residualImageMass_zero {B : Set X} (hB : IsClosed B)
    (ν : Measure X) [SFinite ν] :
    MeasurableSet {Γ : TaggedPath X | ν (residualImage B Γ) = 0} :=
  (measurable_residualImageMass hB ν) (measurableSet_singleton 0)
variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem measurable_residualIncidenceMass {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) {R : Set (Y × X)} (hR : IsClosed R)
    {P : Set X} (hP : P.Finite) (ν : Measure Y) [SFinite ν] :
    Measurable (fun Γ : TaggedPath X =>
      ν {y | (Γ, y) ∈ residualIncidence B I R P}) :=
  measurable_measure_prodMk_left (measurableSet_residualIncidence hB hI hR hP)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ResidualConstraints ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
public abbrev RationalPathTime := {q : ℚ // q ∈ Icc (0 : ℚ) 1}
public def RationalPathTime.toTime (q : RationalPathTime) : PathTime :=
  ⟨(q.val : ℝ), by
    constructor
    · exact_mod_cast q.property.1
    · exact_mod_cast q.property.2⟩
public def deletedWeight {X : Type*} (P : Set X) (m : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  if x ∈ P then 0 else m x
theorem countable_support_deletedWeight {X : Type*} (P : Set X) {m : X → ℝ≥0∞}
    (hm : (Function.support m).Countable) :
    (Function.support (deletedWeight P m)).Countable := by
  apply hm.mono
  intro x hx
  simp only [Function.mem_support, deletedWeight] at hx ⊢
  by_contra h
  simp only [h, ite_self] at hx
  exact hx rfl
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def ResidualIncidenceBound (B : Set X) (I : Set PathTime) (R : Set (Y × X))
    (P : Set X) (ν : Measure Y) (m : X → ℝ≥0∞) (Γ : TaggedPath X) : Prop :=
  ν {y | (Γ, y) ∈ residualIncidence B I R P} ≤
    residualToll B I (deletedWeight P m) Γ
theorem measurableSet_residualIncidenceBound {B : Set X} (hB : IsClosed B)
    {I : Set PathTime} (hI : IsClosed I) {R : Set (Y × X)} (hR : IsClosed R)
    {P : Set X} (hP : P.Finite) (ν : Measure Y) [SFinite ν]
    {m : X → ℝ≥0∞} (hm : (Function.support m).Countable) :
    MeasurableSet {Γ | ResidualIncidenceBound B I R P ν m Γ} :=
  measurableSet_le (measurable_residualIncidenceMass hB hI hR hP ν)
    (measurable_residualToll hB hI (countable_support_deletedWeight P hm))
public def ResidualConstraintFamily (B : Set X) (R : ℕ → Set (Y × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Y) (m : ℕ → X → ℝ≥0∞)
    (Γ : TaggedPath X) : Prop :=
  ∀ i n (a b : RationalPathTime),
    ResidualIncidenceBound B (Icc a.toTime b.toTime) (R i) (P i n) (ν i) (m i) Γ
theorem measurableSet_residualConstraintFamily {B : Set X} (hB : IsClosed B)
    {R : ℕ → Set (Y × X)} (hR : ∀ i, IsClosed (R i))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Y) [∀ i, SFinite (ν i)]
    {m : ℕ → X → ℝ≥0∞} (hm : ∀ i, (Function.support (m i)).Countable) :
    MeasurableSet {Γ | ResidualConstraintFamily B R P ν m Γ} := by
  simp only [ResidualConstraintFamily, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_residualIncidenceBound hB isClosed_Icc (hR i) (P i n).finite_toSet
        (ν i) (hm i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TagContainment ===
section
open Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X]
public def labeledLevelGraph (H : ℕ → Set (UnitAddCircle × X)) :
    Set (ℕ × (UnitAddCircle × X)) := {q | q.2 ∈ H q.1}
theorem isClosed_labeledLevelGraph {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i)) : IsClosed (labeledLevelGraph H) := by
  have heq : (labeledLevelGraph H)ᶜ = ⋃ i : ℕ, {i} ×ˢ (H i)ᶜ := by
    ext q
    simp [labeledLevelGraph]
  rw [← isOpen_compl_iff, heq]
  exact isOpen_iUnion fun i => (isOpen_discrete _).prod (hH i).isOpen_compl
public def activeTagLevelGraph (H : ℕ → Set (UnitAddCircle × X)) : Set (TagData × X) :=
  {q | ∃ i : Fin (q.1.1 + 1), (q.1.2.2.1 i, q.2) ∈ H (q.1.2.1 i)}
theorem isClosed_activeTagLevelGraph {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i)) : IsClosed (activeTagLevelGraph H) := by
  let A : Set (Σ n : ℕ, TagParameters n × X) :=
    {q | ∃ i : Fin (q.1 + 1), (q.2.1.2.1 i, q.2.2) ∈ H (q.2.1.1 i)}
  have hA : IsClosed A := by
    apply isClosed_sigma_iff.mpr
    intro n
    change IsClosed {q : TagParameters n × X |
      ∃ i : Fin (n + 1), (q.1.2.1 i, q.2) ∈ H (q.1.1 i)}
    simp only [ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro i
    exact (isClosed_labeledLevelGraph hH).preimage
      (show Continuous (fun q : TagParameters n × X =>
        (q.1.1 i, (q.1.2.1 i, q.2))) from by fun_prop)
  exact hA.preimage (Homeomorph.sigmaProdDistrib (Y := X)).continuous
public def tagLevelGraph (H : ℕ → Set (UnitAddCircle × X)) : Set (TagSlot × X) :=
  {q | match q.1 with
    | Sum.inl _ => True
    | Sum.inr t => (t, q.2) ∈ activeTagLevelGraph H}
theorem isClosed_tagLevelGraph {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i)) : IsClosed (tagLevelGraph H) := by
  let A : Set ((Unit × X) ⊕ (TagData × X)) :=
    {q | match q with
      | Sum.inl _ => True
      | Sum.inr t => t ∈ activeTagLevelGraph H}
  have hA : IsClosed A :=
    isClosed_sum_iff.mpr ⟨isClosed_univ, isClosed_activeTagLevelGraph hH⟩
  have heq : tagLevelGraph H =
      (Homeomorph.sumProdDistrib (X := Unit) (Y := TagData) (Z := X)) ⁻¹' A := by
    ext ⟨s, x⟩
    cases s <;> rfl
  rw [heq]
  exact hA.preimage (Homeomorph.sumProdDistrib (X := Unit) (Y := TagData) (Z := X)).continuous
public def tagContainment (H : ℕ → Set (UnitAddCircle × X)) : Set (C(PathTime, X) × TagSlot) :=
  {q | ∀ t : PathTime, tagLeft q.2 < t → t < tagRight q.2 → (q.2, q.1 t) ∈ tagLevelGraph H}
theorem isClosed_tagContainment {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i)) : IsClosed (tagContainment H) := by
  have heq : tagContainment H = ⋂ t : PathTime,
      {q | (t : ℝ) ≤ tagLeft q.2 ∨ (tagRight q.2 : ℝ) ≤ t ∨
        (q.2, q.1 t) ∈ tagLevelGraph H} := by
    ext q
    simp only [tagContainment, mem_ofPred_eq, mem_iInter]
    change (∀ t : PathTime, (tagLeft q.2 : ℝ) < t → (t : ℝ) < tagRight q.2 →
      (q.2, q.1 t) ∈ tagLevelGraph H) ↔ _
    simp only [← not_lt, ← imp_iff_not_or, ← imp_iff_not_or]
  rw [heq]
  apply isClosed_iInter
  intro t
  exact (isClosed_le continuous_const
    (continuous_subtype_val.comp (continuous_tagLeft.comp continuous_snd))).union
    ((isClosed_le (continuous_subtype_val.comp
      (continuous_tagRight.comp continuous_snd)) continuous_const).union
      ((isClosed_tagLevelGraph hH).preimage
        (continuous_snd.prodMk ((continuous_eval_const t).comp continuous_fst))))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TagValidity ===
section
open Set MeasureTheory Topology
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X] [T2Space X]
public def nonconstantTagSegment : Set (C(PathTime, X) × TagSlot) :=
  {q | ∃ s t : PathTime,
    tagLeft q.2 < s ∧ s < tagRight q.2 ∧
    tagLeft q.2 < t ∧ t < tagRight q.2 ∧ q.1 s ≠ q.1 t}
theorem isOpen_nonconstantTagSegment : IsOpen (nonconstantTagSegment (X := X)) := by
  simp only [nonconstantTagSegment, ofPred_exists]
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro t
  have hl : Continuous (fun q : C(PathTime, X) × TagSlot => (tagLeft q.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_tagLeft.comp continuous_snd)
  have hr : Continuous (fun q : C(PathTime, X) × TagSlot => (tagRight q.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_tagRight.comp continuous_snd)
  exact (isOpen_lt hl continuous_const).inter
    ((isOpen_lt continuous_const hr).inter
      ((isOpen_lt hl continuous_const).inter
        ((isOpen_lt continuous_const hr).inter
          (isClosed_eq ((continuous_eval_const s).comp continuous_fst)
            ((continuous_eval_const t).comp continuous_fst)).isOpen_compl)))
public def validTagShape : Set (C(PathTime, X) × TagSlot) :=
  (Prod.snd ⁻¹' Set.range (Sum.inl : Unit → TagSlot)) ∪ nonconstantTagSegment
theorem isOpen_validTagShape : IsOpen (validTagShape (X := X)) :=
  (isOpen_range_inl.preimage continuous_snd).union isOpen_nonconstantTagSegment
public def insertTagTuple (n : ℕ) (l : Fin (n + 1) → ℕ)
    (p : (Fin (n + 1) → UnitAddCircle) × PathTime × PathTime) : TagSlot :=
  Sum.inr ⟨n, l, p⟩
theorem isClosedEmbedding_insertTagTuple (n : ℕ) (l : Fin (n + 1) → ℕ) :
    IsClosedEmbedding (insertTagTuple n l) := by
  have hp : IsClosedEmbedding
      (Prod.mk l : ((Fin (n + 1) → UnitAddCircle) × PathTime × PathTime) → TagParameters n) := by
    refine ⟨isEmbedding_prodMkRight l, ?_⟩
    have heq : Set.range
        (Prod.mk l : ((Fin (n + 1) → UnitAddCircle) × PathTime × PathTime) → TagParameters n) =
        {p | p.1 = l} := by
      ext p
      constructor
      · rintro ⟨_, rfl⟩
        rfl
      · intro h
        exact ⟨p.2, Prod.ext h.symm rfl⟩
    rw [heq]
    exact isClosed_eq continuous_fst continuous_const
  exact IsClosedEmbedding.inr.comp (IsClosedEmbedding.sigmaMk.comp hp)
public def tagTupleExcluded (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)) :
    Set TagSlot :=
  ⋃ n, ⋃ l, insertTagTuple n l '' (N n l ×ˢ (univ : Set (PathTime × PathTime)))
theorem measurableSet_tagTupleExcluded
    {N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (hN : ∀ n l, MeasurableSet (N n l)) : MeasurableSet (tagTupleExcluded N) := by
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro l
  exact (isClosedEmbedding_insertTagTuple n l).measurableEmbedding.measurableSet_image.mpr
    ((hN n l).prod MeasurableSet.univ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathEndpoints ===
section
open Set Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def earlyHitSet (b : X) (n : ℕ) : Set C(PathTime, X) :=
  {γ | ∃ t : PathTime, (t : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) ∧ γ t = b}
theorem isClosed_earlyHitSet (b : X) (n : ℕ) : IsClosed (earlyHitSet b n) := by
  let H : Set (C(PathTime, X) × PathTime) :=
    {q | (q.2 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) ∧ q.1 q.2 = b}
  have hH : IsClosed H :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      (isClosed_eq continuous_eval continuous_const)
  have heq : Prod.fst '' H = earlyHitSet b n := by
    ext γ
    constructor
    · rintro ⟨⟨γ, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(γ, t), ht, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace H hH
public def FirstArrival (b : X) (γ : C(PathTime, X)) : Prop :=
  γ ⊤ = b ∧ ∀ t : PathTime, t < ⊤ → γ t ≠ b
theorem firstArrival_iff (b : X) (γ : C(PathTime, X)) :
    FirstArrival b γ ↔ γ ⊤ = b ∧ ∀ n : ℕ, γ ∉ earlyHitSet b n := by
  constructor
  · rintro ⟨he, hfirst⟩
    refine ⟨he, fun n hn => ?_⟩
    obtain ⟨t, ht, htb⟩ := hn
    apply hfirst t _ htb
    change (t : ℝ) < 1
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rintro ⟨he, hnone⟩
    refine ⟨he, fun t ht htb => ?_⟩
    have ht' : (t : ℝ) < 1 := ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht')
    exact hnone n ⟨t, by linarith, htb⟩
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_firstArrival (b : X) : MeasurableSet {γ | FirstArrival b γ} := by
  simp only [firstArrival_iff, ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact (isClosed_eq (continuous_eval_const ⊤) continuous_const).measurableSet
  · exact MeasurableSet.iInter fun n => (isClosed_earlyHitSet b n).measurableSet.compl
variable [MeasurableSpace X] [BorelSpace X]
theorem measurableSet_endpointCodes {E : Set X} (hE : MeasurableSet E) (b : X) :
    MeasurableSet {Γ : TaggedPath X | Γ.1 ⊥ ∈ E ∧ FirstArrival b Γ.1} := by
  exact (((continuous_eval_const ⊥).measurable hE).preimage measurable_fst).inter
    ((measurableSet_firstArrival b).preimage measurable_fst)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TagCodeSpace ===
section
open Set MeasureTheory TopologicalSpace
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public instance : IsCompletelyMetrizableSpace TagSlot := by
  let : ∀ n : ℕ, IsCompletelyMetrizableSpace (TagParameters n) := fun _ => by infer_instance
  let : IsCompletelyMetrizableSpace TagData := by infer_instance
  change IsCompletelyMetrizableSpace (Unit ⊕ TagData)
  infer_instance
public instance : PolishSpace TagSlot := by infer_instance
variable {X : Type*} [MetricSpace X]
public def TagRules (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : TaggedPath X) : Prop :=
  ∀ k : ℕ, (Γ.1, Γ.2 k) ∈ validTagShape ∧
    (Γ.1, Γ.2 k) ∈ tagContainment H ∧ Γ.2 k ∉ tagTupleExcluded N
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_tagRules {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i))
    {N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (hN : ∀ n l, MeasurableSet (N n l)) :
    MeasurableSet {Γ : TaggedPath X | TagRules H N Γ} := by
  simp only [TagRules, ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  have hc : Continuous (fun Γ : TaggedPath X => (Γ.1, Γ.2 k)) :=
    continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)
  exact ((isOpen_validTagShape.measurableSet).preimage hc.measurable).inter
    (((isClosed_tagContainment hH).measurableSet.preimage hc.measurable).inter
      ((measurableSet_tagTupleExcluded hN).compl.preimage
        (((continuous_apply k).comp continuous_snd).measurable)))
public instance [CompleteSpace X] [SecondCountableTopology X] : StandardBorelSpace (TaggedPath X) := by
  let : PolishSpace C(PathTime, X) := by infer_instance
  infer_instance
theorem standardBorel_tagRuleCodes [CompleteSpace X] [SecondCountableTopology X]
    {H : ℕ → Set (UnitAddCircle × X)} (hH : ∀ i, IsClosed (H i))
    {N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (hN : ∀ n l, MeasurableSet (N n l)) :
    StandardBorelSpace {Γ : TaggedPath X | TagRules H N Γ} :=
  (measurableSet_tagRules hH hN).standardBorel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.TagTupleMeasure ===
section
open Set MeasureTheory TopologicalSpace Topology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def LevelTuple := Σ n : ℕ, (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle)
public instance : TopologicalSpace LevelTuple :=
  inferInstanceAs (TopologicalSpace (Σ n : ℕ, (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle)))
public instance : MeasurableSpace LevelTuple := borel LevelTuple
public instance : BorelSpace LevelTuple := ⟨rfl⟩
public instance : SecondCountableTopology LevelTuple :=
  inferInstanceAs (SecondCountableTopology
    (Σ n : ℕ, (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle)))
public instance : IsCompletelyMetrizableSpace LevelTuple := by
  change IsCompletelyMetrizableSpace
    (Σ n : ℕ, (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle))
  infer_instance
public instance : PolishSpace LevelTuple := by infer_instance
public def tagDataTuple (q : TagData) : LevelTuple := ⟨q.1, q.2.1, q.2.2.1⟩
theorem continuous_tagDataTuple : Continuous tagDataTuple := by
  apply continuous_sigma
  intro n
  exact continuous_sigmaMk.comp (continuous_fst.prodMk continuous_snd.fst)
public def slotTupleMeasure : TagSlot → Measure LevelTuple :=
  Sum.elim (fun _ => 0) (fun q => Measure.dirac (tagDataTuple q))
public def activeTagSlot (q : TagData) : TagSlot := Sum.inr q
theorem measurable_slotTupleMeasure : Measurable slotTupleMeasure := by
  classical
  let : MeasurableSpace TagData := borel TagData
  let : BorelSpace TagData := ⟨rfl⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let S : Set TagSlot := activeTagSlot '' (tagDataTuple ⁻¹' A)
  have hi : IsOpenEmbedding activeTagSlot := IsOpenEmbedding.inr
  have hme : MeasurableEmbedding activeTagSlot :=
    IsOpenEmbedding.measurableEmbedding (α := TagData) (β := TagSlot) hi
  have himg : MeasurableSet S := hme.measurableSet_image.mpr
    (continuous_tagDataTuple.measurable hA)
  have heq : (fun s => slotTupleMeasure s A) = S.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext s
    cases s with
    | inl u =>
      have hnot : (Sum.inl u : TagSlot) ∉ S := by
        rintro ⟨q, _, he⟩
        cases he
      change 0 = if (Sum.inl u : TagSlot) ∈ S then 1 else 0
      rw [if_neg hnot]
    | inr q =>
      have hmem : (Sum.inr q : TagSlot) ∈ S ↔ tagDataTuple q ∈ A := by
        constructor
        · rintro ⟨p, hp, hpq⟩
          cases Sum.inr.inj hpq
          exact hp
        · intro hq
          exact ⟨q, hq, rfl⟩
      change (Measure.dirac (tagDataTuple q)) A = if (Sum.inr q : TagSlot) ∈ S then 1 else 0
      rw [Measure.dirac_apply' _ hA]
      change (if tagDataTuple q ∈ A then 1 else 0) = if (Sum.inr q : TagSlot) ∈ S then 1 else 0
      rw [hmem]
  rw [heq]
  exact measurable_const.indicator himg
theorem slotTupleMeasure_univ_le (s : TagSlot) : slotTupleMeasure s univ ≤ 1 := by
  cases s with
  | inl u => simp [slotTupleMeasure]
  | inr q => simp [slotTupleMeasure]
public def slotWeight (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k
theorem slotWeight_pos (k : ℕ) : 0 < slotWeight k := by
  unfold slotWeight
  exact bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (by norm_num))
theorem tsum_slotWeight : ∑' k, slotWeight k = 2 := ENNReal.tsum_geometric_two
public def weightedTupleMeasure (θ : ℕ → TagSlot) : Measure LevelTuple :=
  Measure.sum (fun k => slotWeight k • slotTupleMeasure (θ k))
theorem weightedTupleMeasure_apply (θ : ℕ → TagSlot) {s : Set LevelTuple}
    (hs : MeasurableSet s) :
    weightedTupleMeasure θ s = ∑' k, slotWeight k * slotTupleMeasure (θ k) s := by
  simp only [weightedTupleMeasure, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
theorem weightedTupleMeasure_mass_le (θ : ℕ → TagSlot) : weightedTupleMeasure θ univ ≤ 2 := by
  rw [weightedTupleMeasure_apply θ MeasurableSet.univ, ← tsum_slotWeight]
  exact ENNReal.tsum_le_tsum fun k =>
    mul_le_of_le_one_right (bot_le) (slotTupleMeasure_univ_le (θ k))
public instance (θ : ℕ → TagSlot) : IsFiniteMeasure (weightedTupleMeasure θ) :=
  ⟨lt_of_le_of_lt (weightedTupleMeasure_mass_le θ) (by norm_num)⟩
theorem measurable_weightedTupleMeasure : Measurable weightedTupleMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [weightedTupleMeasure_apply _ hs]
  apply Measurable.tsum
  intro k
  exact measurable_const.mul ((Measure.measurable_coe hs).comp
    (measurable_slotTupleMeasure.comp (measurable_pi_apply k)))
theorem weightedTupleMeasure_slot_le (θ : ℕ → TagSlot) (k : ℕ) :
    slotWeight k • slotTupleMeasure (θ k) ≤ weightedTupleMeasure θ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [weightedTupleMeasure_apply θ hs, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.le_tsum (f := fun j => slotWeight j * slotTupleMeasure (θ j) s) k
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PathVariation ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem pathVariation_lowerSemicontinuous (A : Set PathTime) :
    LowerSemicontinuous (fun γ : C(PathTime, X) => eVariationOn γ A) := by
  unfold eVariationOn
  apply lowerSemicontinuous_iSup
  intro p
  apply Continuous.lowerSemicontinuous
  apply continuous_finsetSum
  intro i _
  exact (continuous_eval_const _).edist (continuous_eval_const _)
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_pathVariation (A : Set PathTime) :
    Measurable (fun γ : C(PathTime, X) => eVariationOn γ A) :=
  (pathVariation_lowerSemicontinuous A).measurable
theorem measurableSet_rectifiablePaths :
    MeasurableSet {γ : C(PathTime, X) | BoundedVariationOn γ univ} := by
  change MeasurableSet {γ : C(PathTime, X) | eVariationOn γ univ ≠ ∞}
  exact (measurable_pathVariation univ) (measurableSet_singleton ∞).compl
theorem measurable_pathVariationFromTo (a b : PathTime) :
    Measurable (fun γ : C(PathTime, X) => variationOnFromTo γ univ a b) := by
  classical
  unfold variationOnFromTo
  split
  · exact (measurable_pathVariation _).ennreal_toReal
  · exact (measurable_pathVariation _).ennreal_toReal.neg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathLengthMeasure ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public abbrev RectifiablePath (X : Type*) [MetricSpace X] :=
  {γ : C(PathTime, X) // BoundedVariationOn γ univ}
public def pathLengthFunction (γ : RectifiablePath X) : StieltjesFunction PathTime where
  toFun t := variationOnFromTo γ.val univ ⊥ t
  mono' := monotoneOn_univ.mp
    (variationOnFromTo.monotoneOn γ.property.locallyBoundedVariationOn (mem_univ _))
  right_continuous' _t := γ.property.continuousWithinAt_variationOnFromTo_Ici
    γ.val.continuous.continuousAt.continuousWithinAt
public def pathLengthMeasure (γ : RectifiablePath X) : Measure PathTime :=
  (pathLengthFunction γ).measure
theorem continuous_pathLengthFunction (γ : RectifiablePath X) :
    Continuous (pathLengthFunction γ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hL : ContinuousWithinAt (pathLengthFunction γ) (Iic t) t := by
    have hl := variationOnFromTo.tendsto_left (f := γ.val) (s := univ) (a := ⊥) (b := t) (l := γ.val t)
      (mem_univ _) (mem_univ _) γ.property.locallyBoundedVariationOn
      (γ.val.continuous.continuousAt.continuousWithinAt)
    rw [ContinuousWithinAt, show Iic t = insert t (Iio t) by ext x; simp [le_iff_eq_or_lt], nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, (by simpa only [univ_inter, dist_self, sub_zero] using hl : Tendsto (variationOnFromTo γ.val univ ⊥) (𝓝[<] t) (𝓝 (variationOnFromTo γ.val univ ⊥ t)))⟩
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨hL, γ.property.continuousWithinAt_variationOnFromTo_Ici γ.val.continuous.continuousAt.continuousWithinAt⟩
public instance (γ : RectifiablePath X) : IsFiniteMeasure (pathLengthMeasure γ) :=
  (pathLengthFunction γ).isFiniteMeasure_of_forall_abs_le
    (fun _ => variationOnFromTo.abs_le_eVariationOn γ.property)
public instance (γ : RectifiablePath X) : NullSingletonClass (pathLengthMeasure γ) := by
  constructor
  intro t
  rw [pathLengthMeasure, StieltjesFunction.measure_singleton]
  have ht : ContinuousWithinAt (pathLengthFunction γ) (Iic t) t :=
    (continuous_pathLengthFunction γ).continuousAt.continuousWithinAt
  rw [ht.leftLim_eq, sub_self, ENNReal.ofReal_zero]
theorem pathLengthMeasure_Ioc (γ : RectifiablePath X) {a b : PathTime} (hab : a ≤ b) :
    pathLengthMeasure γ (Ioc a b) = eVariationOn γ.val (Icc a b) := by
  rw [pathLengthMeasure, StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (variationOnFromTo γ.val univ ⊥ b -
    variationOnFromTo γ.val univ ⊥ a) = _
  rw [variationOnFromTo.sub_right γ.property.locallyBoundedVariationOn
    (mem_univ _) (mem_univ _) (mem_univ _), variationOnFromTo.eq_of_le _ _ hab,
    univ_inter, ENNReal.ofReal_toReal]
  exact γ.property.mono (subset_univ _)
theorem pathLengthMeasure_Icc (γ : RectifiablePath X) {a b : PathTime} (hab : a ≤ b) :
    pathLengthMeasure γ (Icc a b) = eVariationOn γ.val (Icc a b) := by
  rw [← measure_congr (Ioc_ae_eq_Icc (μ := pathLengthMeasure γ))]
  exact pathLengthMeasure_Ioc γ hab
theorem pathLengthMeasure_univ (γ : RectifiablePath X) :
    pathLengthMeasure γ univ = eVariationOn γ.val univ := by
  simpa only [Icc_bot_top] using pathLengthMeasure_Icc γ (bot_le : (⊥ : PathTime) ≤ ⊤)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PathLengthKernel ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_pathLengthMeasure :
    Measurable (pathLengthMeasure (X := X)) := by
  apply Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc PathTime))
    (isPiSystem_Ioc id id)
  · rintro s ⟨a, b, hab, rfl⟩
    have hm : Measurable (fun γ : RectifiablePath X => eVariationOn γ.val (Icc a b)) :=
      (measurable_pathVariation (X := X) (Icc a b)).comp measurable_subtype_coe
    simpa only [pathLengthMeasure_Ioc _ hab.le] using hm
  · have hm : Measurable (fun γ : RectifiablePath X => eVariationOn γ.val univ) :=
      (measurable_pathVariation (X := X) univ).comp measurable_subtype_coe
    simpa only [pathLengthMeasure_univ] using hm
public def pathLengthKernel : ProbabilityTheory.Kernel (RectifiablePath X) PathTime where
  toFun := pathLengthMeasure
  measurable' := measurable_pathLengthMeasure
@[simp] theorem pathLengthKernel_apply (γ : RectifiablePath X) :
    pathLengthKernel γ = pathLengthMeasure γ := rfl
public instance (γ : RectifiablePath X) : IsFiniteMeasure (pathLengthKernel γ) := by
  change IsFiniteMeasure (pathLengthMeasure γ)
  infer_instance
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathOccupation ===
section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
public def pathOccupation (γ : RectifiablePath X) : Measure X :=
  (pathLengthMeasure γ).map γ.val
public instance (γ : RectifiablePath X) : IsFiniteMeasure (pathOccupation γ) := by
  unfold pathOccupation
  infer_instance
theorem pathOccupation_apply (γ : RectifiablePath X) {s : Set X} (hs : MeasurableSet s) :
    pathOccupation γ s = pathLengthMeasure γ (γ.val ⁻¹' s) :=
  Measure.map_apply γ.val.continuous.measurable hs
theorem pathOccupation_univ (γ : RectifiablePath X) :
    pathOccupation γ univ = eVariationOn γ.val univ := by
  rw [pathOccupation_apply γ MeasurableSet.univ, preimage_univ, pathLengthMeasure_univ]
theorem lintegral_pathOccupation (γ : RectifiablePath X) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂pathOccupation γ = ∫⁻ t, g (γ.val t) ∂pathLengthMeasure γ :=
  lintegral_map hg γ.val.continuous.measurable
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_pathOccupation : Measurable (pathOccupation (X := X)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : Measurable (fun p : RectifiablePath X × PathTime => p.1.val p.2) :=
    (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
  have hm := Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := pathLengthKernel (X := X)) (he hs) (fun γ => inferInstance)
  change Measurable (fun γ : RectifiablePath X =>
    pathLengthMeasure γ (γ.val ⁻¹' s)) at hm
  simpa only [pathOccupation_apply _ hs] using hm
public def meanPathOccupation (μ : ProbabilityMeasure (RectifiablePath X)) : Measure X :=
  (μ : Measure (RectifiablePath X)).bind pathOccupation
theorem meanPathOccupation_apply (μ : ProbabilityMeasure (RectifiablePath X))
    {s : Set X} (hs : MeasurableSet s) :
    meanPathOccupation μ s = ∫⁻ γ, pathOccupation γ s ∂(μ : Measure _) :=
  Measure.bind_apply hs measurable_pathOccupation.aemeasurable
theorem lintegral_meanPathOccupation (μ : ProbabilityMeasure (RectifiablePath X))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂meanPathOccupation μ =
      ∫⁻ γ, ∫⁻ t, g (γ.val t) ∂pathLengthMeasure γ ∂(μ : Measure _) := by
  rw [meanPathOccupation, Measure.lintegral_bind measurable_pathOccupation.aemeasurable
    hg.aemeasurable]
  apply lintegral_congr
  intro γ
  exact lintegral_pathOccupation γ hg
theorem measurable_meanPathOccupation : Measurable (meanPathOccupation (X := X)) :=
  (Measure.measurable_bind' measurable_pathOccupation).comp measurable_subtype_coe
theorem meanPathOccupation_mixture {Z : Type*} [MeasurableSpace Z]
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure (RectifiablePath X))
    (hlaw : Measurable law) :
    meanPathOccupation (probabilityMixture P law hlaw) =
      (P : Measure Z).bind (fun z => meanPathOccupation (law z)) := by
  apply Measure.ext
  intro s hs
  have hm : Measurable (fun z => meanPathOccupation (law z)) :=
    measurable_meanPathOccupation.comp hlaw
  rw [meanPathOccupation_apply _ hs, Measure.bind_apply hs hm.aemeasurable]
  simp_rw [meanPathOccupation_apply _ hs]
  exact lintegral_probabilityMixture P law hlaw
    ((Measure.measurable_coe hs).comp measurable_pathOccupation)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClippedPaths ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def timeClip (a b : PathTime) : C(PathTime, PathTime) where
  toFun t := max a (min b t)
  continuous_toFun := continuous_const.max (continuous_const.min continuous_id)
theorem monotone_timeClip (a b : PathTime) : Monotone (timeClip a b) :=
  monotone_const.max (monotone_const.min monotone_id)
theorem range_timeClip {a b : PathTime} (hab : a ≤ b) : Set.range (timeClip a b) = Icc a b := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  · intro ht
    exact ⟨t, by simp [timeClip, min_eq_right ht.2, max_eq_right ht.1]⟩
variable {X : Type*} [MetricSpace X]
theorem variation_timeClip (γ : C(PathTime, X)) {a b : PathTime} (hab : a ≤ b) :
    eVariationOn (γ.comp (timeClip a b)) univ = eVariationOn γ (Icc a b) := by
  change eVariationOn (γ ∘ timeClip a b) univ = _
  rw [eVariationOn.comp_eq_of_monotoneOn γ (timeClip a b)
    ((monotone_timeClip a b).monotoneOn univ), image_univ, range_timeClip hab]
public def clippedPath (γ : RectifiablePath X) {a b : PathTime} (hab : a ≤ b) : RectifiablePath X :=
  ⟨γ.val.comp (timeClip a b), by
    change eVariationOn (γ.val.comp (timeClip a b)) univ ≠ ∞
    rw [variation_timeClip γ.val hab]
    exact γ.property.mono (subset_univ _)⟩
theorem continuous_clippedPath {a b : PathTime} (hab : a ≤ b) :
    Continuous (fun γ : RectifiablePath X => clippedPath γ hab) :=
  ((ContinuousMap.continuous_precomp (timeClip a b)).comp continuous_subtype_val).subtype_mk _
theorem pathLengthMeasure_clipped_univ (γ : RectifiablePath X)
    {a b : PathTime} (hab : a ≤ b) :
    pathLengthMeasure (clippedPath γ hab) univ = pathLengthMeasure γ (Icc a b) := by
  rw [pathLengthMeasure_univ, pathLengthMeasure_Icc γ hab]
  exact variation_timeClip γ.val hab
theorem pathLengthMeasure_clipped_Ioc (γ : RectifiablePath X)
    {a b s t : PathTime} (hab : a ≤ b) (hst : s ≤ t) :
    pathLengthMeasure (clippedPath γ hab) (Ioc s t) =
      pathLengthMeasure γ (Ioc (timeClip a b s) (timeClip a b t)) := by
  rw [pathLengthMeasure_Ioc _ hst,
    pathLengthMeasure_Ioc _ (monotone_timeClip a b hst)]
  change eVariationOn (γ.val ∘ timeClip a b) (Icc s t) = _
  have h := eVariationOn.comp_inter_Icc_eq_of_monotoneOn γ.val (timeClip a b)
    ((monotone_timeClip a b).monotoneOn univ) (mem_univ s) (mem_univ t)
  rw [univ_inter, image_univ, range_timeClip hab] at h
  rw [h, inter_eq_right.mpr]
  intro u hu
  have hs : timeClip a b s ∈ Icc a b := by rw [← range_timeClip hab]; exact mem_range_self s
  have ht : timeClip a b t ∈ Icc a b := by rw [← range_timeClip hab]; exact mem_range_self t
  exact ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathPortionMeasure ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem Ioc_timeClip (a b s t : PathTime) :
    Ioc (timeClip a b s) (timeClip a b t) = Ioc s t ∩ Ioc a b := by
  ext x
  simp only [timeClip, ContinuousMap.coe_mk, mem_Ioc, mem_inter_iff,
    max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hax, hmid⟩, hu⟩
    have hbt : x ≤ b ∧ x ≤ t := hu.resolve_left (not_le.mpr hax)
    have hs : s < x := hmid.resolve_left (not_lt.mpr hbt.1)
    exact ⟨⟨hs, hbt.2⟩, hax, hbt.1⟩
  · rintro ⟨⟨hs, ht⟩, ha, hb⟩
    exact ⟨⟨ha, Or.inr hs⟩, Or.inr ⟨hb, ht⟩⟩
variable {X : Type*} [MetricSpace X]
theorem pathLengthMeasure_clipped (γ : RectifiablePath X)
    {a b : PathTime} (hab : a ≤ b) :
    pathLengthMeasure (clippedPath γ hab) = (pathLengthMeasure γ).restrict (Icc a b) := by
  have heq : pathLengthMeasure (clippedPath γ hab) =
      (pathLengthMeasure γ).restrict (Ioc a b) := by
    apply Measure.ext_of_Ioc_finite
    · rw [pathLengthMeasure_clipped_univ γ hab, Measure.restrict_apply_univ,
        pathLengthMeasure_Icc γ hab, pathLengthMeasure_Ioc γ hab]
    · intro s t hst
      rw [pathLengthMeasure_clipped_Ioc γ hab hst.le,
        Measure.restrict_apply measurableSet_Ioc, Ioc_timeClip]
  exact heq.trans (Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := pathLengthMeasure γ)))
variable [MeasurableSpace X] [BorelSpace X]
public def pathPortionOccupation (γ : RectifiablePath X) (a b : PathTime) : Measure X :=
  ((pathLengthMeasure γ).restrict (Icc a b)).map γ.val
omit [BorelSpace X] in
theorem pathOccupation_clipped (γ : RectifiablePath X) {a b : PathTime} (hab : a ≤ b) :
    pathOccupation (clippedPath γ hab) = pathPortionOccupation γ a b := by
  rw [pathOccupation, pathLengthMeasure_clipped γ hab]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change γ.val (max a (min b t)) = γ.val t
  rw [min_eq_right ht.2, max_eq_right ht.1]
omit [BorelSpace X] in
theorem pathPortionOccupation_congr (γ η : RectifiablePath X) {a b : PathTime}
    (hab : a ≤ b) (heq : EqOn γ.val η.val (Icc a b)) :
    pathPortionOccupation γ a b = pathPortionOccupation η a b := by
  rw [← pathOccupation_clipped γ hab, ← pathOccupation_clipped η hab]
  congr 1
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  apply heq
  rw [← range_timeClip hab]
  exact mem_range_self t
theorem pathPortionOccupation_add (γ : RectifiablePath X)
    {a b c : PathTime} (hab : a ≤ b) (hbc : b ≤ c) :
    pathPortionOccupation γ a c =
      pathPortionOccupation γ a b + pathPortionOccupation γ b c := by
  have hrestr : (pathLengthMeasure γ).restrict (Icc a c) =
      (pathLengthMeasure γ).restrict (Icc a b) + (pathLengthMeasure γ).restrict (Icc b c) := by
    have hdis : AEDisjoint (pathLengthMeasure γ) (Icc a b) (Icc b c) := by
      rw [AEDisjoint]
      have heq : Icc a b ∩ Icc b c = {b} := by
        ext x
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, hxb⟩, hbx, _⟩
          exact le_antisymm hxb hbx
        · rintro rfl
          exact ⟨⟨hab, le_rfl⟩, le_rfl, hbc⟩
      rw [heq]
      exact measure_singleton b
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact Measure.restrict_union₀ hdis measurableSet_Icc.nullMeasurableSet
  rw [pathPortionOccupation, hrestr, Measure.map_add]
  · rfl
  · exact γ.val.continuous.measurable
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_pathPortionOccupation (a b : PathTime) :
    Measurable (fun γ : RectifiablePath X => pathPortionOccupation γ a b) := by
  by_cases hab : a ≤ b
  · have hm : Measurable (fun γ : RectifiablePath X => pathOccupation (clippedPath γ hab)) :=
      measurable_pathOccupation.comp (continuous_clippedPath hab).measurable
    simpa only [pathOccupation_clipped _ hab] using hm
  · have heq : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    simp only [pathPortionOccupation, heq, Measure.restrict_empty, Measure.map_zero]
    exact measurable_const
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RectifiableOccupationCode ===
section
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def rectifiableOccupationCode (γ : C(PathTime, X)) : Measure X :=
  if h : BoundedVariationOn γ univ then pathOccupation ⟨γ, h⟩ else 0
omit [BorelSpace X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem rectifiableOccupationCode_eq {γ : C(PathTime, X)}
    (hγ : BoundedVariationOn γ univ) :
    rectifiableOccupationCode γ = pathOccupation ⟨γ, hγ⟩ := by
  simp only [rectifiableOccupationCode, dif_pos hγ]
theorem measurable_rectifiableOccupationCode :
    Measurable (rectifiableOccupationCode (X := X)) :=
  measurable_pathOccupation.dite measurable_const measurableSet_rectifiablePaths
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem rectifiableOccupationCode_univ {γ : C(PathTime, X)}
    (hγ : BoundedVariationOn γ univ) :
    rectifiableOccupationCode γ univ = eVariationOn γ univ := by
  rw [rectifiableOccupationCode_eq hγ, pathOccupation_univ]
public instance (γ : C(PathTime, X)) : IsFiniteMeasure (rectifiableOccupationCode γ) := by
  by_cases hγ : BoundedVariationOn γ univ
  · rw [rectifiableOccupationCode_eq hγ]
    infer_instance
  · simp only [rectifiableOccupationCode, dif_neg hγ]
    infer_instance
public instance [CompleteSpace X] [SecondCountableTopology X] :
    StandardBorelSpace (RectifiablePath X) :=
  measurableSet_rectifiablePaths.standardBorel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PathLengthLocality ===
section
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def rectifiableLengthCode (γ : C(PathTime, X)) : Measure PathTime :=
  if h : BoundedVariationOn γ univ then pathLengthMeasure ⟨γ, h⟩ else 0
theorem rectifiableLengthCode_eq {γ : C(PathTime, X)} (hγ : BoundedVariationOn γ univ) :
    rectifiableLengthCode γ = pathLengthMeasure ⟨γ, hγ⟩ := by
  simp only [rectifiableLengthCode, dif_pos hγ]
theorem rectifiableLengthCode_univ {γ : C(PathTime, X)} (hγ : BoundedVariationOn γ univ) :
    rectifiableLengthCode γ univ = eVariationOn γ univ := by
  rw [rectifiableLengthCode_eq hγ, pathLengthMeasure_univ]
public instance (γ : C(PathTime, X)) : IsFiniteMeasure (rectifiableLengthCode γ) := by
  by_cases hγ : BoundedVariationOn γ univ
  · rw [rectifiableLengthCode_eq hγ]; infer_instance
  · simp only [rectifiableLengthCode, dif_neg hγ]; infer_instance
public instance (γ : C(PathTime, X)) : NullSingletonClass (rectifiableLengthCode γ) := by
  by_cases hγ : BoundedVariationOn γ univ
  · rw [rectifiableLengthCode_eq hγ]; infer_instance
  · simp only [rectifiableLengthCode, dif_neg hγ]
    exact ⟨fun _ => by simp⟩
theorem rectifiableLengthCode_const (x : X) :
    rectifiableLengthCode (ContinuousMap.const PathTime x) = 0 := by
  have hv : eVariationOn (ContinuousMap.const PathTime x) univ = 0 := by
    apply (eVariationOn.eq_zero_iff _).mpr
    intro _ _ _ _
    exact edist_self x
  have hb : BoundedVariationOn (ContinuousMap.const PathTime x) univ := by
    change eVariationOn _ _ ≠ ∞
    rw [hv]
    exact ENNReal.zero_ne_top
  apply Measure.measure_univ_eq_zero.mp
  rw [rectifiableLengthCode_univ hb, hv]
theorem pathLengthMeasure_restrict_congr (γ η : RectifiablePath X) {a b : PathTime}
    (heq : EqOn γ.val η.val (Icc a b)) :
    (pathLengthMeasure γ).restrict (Icc a b) =
      (pathLengthMeasure η).restrict (Icc a b) := by
  by_cases hab : a ≤ b
  · rw [← pathLengthMeasure_clipped γ hab, ← pathLengthMeasure_clipped η hab]
    congr 1
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply heq
    rw [← range_timeClip hab]
    exact mem_range_self t
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    simp
theorem pathLengthMeasure_restrict_add (γ : RectifiablePath X)
    {a b c : PathTime} (hab : a ≤ b) (hbc : b ≤ c) :
    (pathLengthMeasure γ).restrict (Icc a c) =
      (pathLengthMeasure γ).restrict (Icc a b) +
      (pathLengthMeasure γ).restrict (Icc b c) := by
  have hd : AEDisjoint (pathLengthMeasure γ) (Icc a b) (Icc b c) := by
    rw [AEDisjoint]
    have heq : Icc a b ∩ Icc b c = {b} := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, h₁⟩, h₂, _⟩
        exact h₁.antisymm h₂
      · rintro rfl
        exact ⟨⟨hab, le_rfl⟩, le_rfl, hbc⟩
    rw [heq]
    exact measure_singleton b
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact Measure.restrict_union₀ hd measurableSet_Icc.nullMeasurableSet
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_rectifiableLengthCode : Measurable (rectifiableLengthCode (X := X)) :=
  measurable_pathLengthMeasure.dite measurable_const measurableSet_rectifiablePaths
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalSubpaths ===
section
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
public def pathsInsideOn (U : Set X) (a b : PathTime) : Set C(PathTime, X) :=
  {γ | MapsTo γ (Icc a b) U}
theorem isOpen_pathsInsideOn {U : Set X} (hU : IsOpen U) (a b : PathTime) :
    IsOpen (pathsInsideOn U a b) :=
  ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU
public def physicalSubpath {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b) : C(PathTime, Y) where
  toFun t := (e.symm ⟨γ.val (timeClip a b t), γ.property (by
    rw [← range_timeClip hab]
    exact mem_range_self t)⟩).val
  continuous_toFun := continuous_subtype_val.comp
    (e.symm.continuous.comp ((γ.val.continuous.comp (timeClip a b).continuous).subtype_mk _))
theorem continuous_physicalSubpath {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) : Continuous (physicalSubpath e hab) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((timeClip a b).continuous.comp continuous_snd))).subtype_mk _))
theorem physicalSubpath_mem {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b) (t : PathTime) :
    physicalSubpath e hab γ t ∈ G :=
  (e.symm _).property
theorem physicalSubpath_eq_on {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    {a b c d : PathTime} (hab : a ≤ b) (hcd : c ≤ d) (γ : C(PathTime, X))
    (h₁ : γ ∈ pathsInsideOn U a b) (h₂ : γ ∈ pathsInsideOn U c d)
    {t : PathTime} (ht₁ : t ∈ Icc a b) (ht₂ : t ∈ Icc c d) :
    physicalSubpath e hab ⟨γ, h₁⟩ t = physicalSubpath e hcd ⟨γ, h₂⟩ t := by
  simp only [physicalSubpath, ContinuousMap.coe_mk, timeClip,
    min_eq_right ht₁.2, max_eq_right ht₁.1,
    min_eq_right ht₂.2, max_eq_right ht₂.1]
theorem physicalSubpath_comp_clip {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b) :
    (physicalSubpath e hab γ).comp (timeClip a b) = physicalSubpath e hab γ := by
  apply ContinuousMap.ext
  intro t
  have ht : timeClip a b t ∈ Icc a b := by
    rw [← range_timeClip hab]
    exact mem_range_self t
  simp only [ContinuousMap.comp_apply, physicalSubpath, ContinuousMap.coe_mk]
  apply congrArg Subtype.val
  apply congrArg e.symm
  apply Subtype.ext
  apply congrArg γ.val
  change max a (min b (timeClip a b t)) = timeClip a b t
  rw [min_eq_right ht.2, max_eq_right ht.1]
theorem physicalSubpath_projects {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    (π : Y → X) (hπ : ∀ y : G, π y = (e y).val)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b) (t : PathTime) :
    π (physicalSubpath e hab γ t) = γ.val (timeClip a b t) := by
  change π (e.symm ⟨γ.val (timeClip a b t), _⟩).val = _
  rw [hπ]
  simp
public def totalPhysicalSubpath {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) (y₀ : Y) (γ : C(PathTime, X)) : C(PathTime, Y) := by
  classical
  exact if h : γ ∈ pathsInsideOn U a b then physicalSubpath e hab ⟨γ, h⟩
    else ContinuousMap.const _ y₀
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurable_totalPhysicalSubpath {G : Set Y} {U : Set X} (e : G ≃ₜ U)
    (hU : IsOpen U) {a b : PathTime} (hab : a ≤ b) (y₀ : Y) :
    Measurable (totalPhysicalSubpath e hab y₀) := by
  classical
  exact (continuous_physicalSubpath e hab).measurable.dite
    measurable_const (isOpen_pathsInsideOn hU a b).measurableSet
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalTimeLength ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
theorem physicalSubpath_timeLength_portion (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b)
    (hγ : BoundedVariationOn (physicalSubpath e hab γ) univ) :
    rectifiableLengthCode (physicalSubpath e hab γ) =
      (pathLengthMeasure ⟨physicalSubpath e hab γ, hγ⟩).restrict (Icc a b) := by
  rw [rectifiableLengthCode_eq hγ, ← pathLengthMeasure_clipped _ hab]
  congr 1
  apply Subtype.ext
  exact (physicalSubpath_comp_clip e hab γ).symm
theorem physicalSubpath_timeLength_add (e : G ≃ₜ U)
    {a b c : PathTime} (hab : a ≤ b) (hbc : b ≤ c) (γ : C(PathTime, X))
    (hγ : γ ∈ pathsInsideOn U a c)
    (h₁ : γ ∈ pathsInsideOn U a b) (h₂ : γ ∈ pathsInsideOn U b c)
    (hwhole : BoundedVariationOn (physicalSubpath e (hab.trans hbc) ⟨γ, hγ⟩) univ)
    (hleft : BoundedVariationOn (physicalSubpath e hab ⟨γ, h₁⟩) univ)
    (hright : BoundedVariationOn (physicalSubpath e hbc ⟨γ, h₂⟩) univ) :
    rectifiableLengthCode (physicalSubpath e (hab.trans hbc) ⟨γ, hγ⟩) =
      rectifiableLengthCode (physicalSubpath e hab ⟨γ, h₁⟩) +
      rectifiableLengthCode (physicalSubpath e hbc ⟨γ, h₂⟩) := by
  let whole : RectifiablePath Y := ⟨physicalSubpath e (hab.trans hbc) ⟨γ, hγ⟩, hwhole⟩
  let left : RectifiablePath Y := ⟨physicalSubpath e hab ⟨γ, h₁⟩, hleft⟩
  let right : RectifiablePath Y := ⟨physicalSubpath e hbc ⟨γ, h₂⟩, hright⟩
  have hl : EqOn whole.val left.val (Icc a b) := by
    intro t ht
    exact physicalSubpath_eq_on e (hab.trans hbc) hab γ hγ h₁
      ⟨ht.1, ht.2.trans hbc⟩ ht
  have hr : EqOn whole.val right.val (Icc b c) := by
    intro t ht
    exact physicalSubpath_eq_on e (hab.trans hbc) hbc γ hγ h₂
      ⟨hab.trans ht.1, ht.2⟩ ht
  rw [physicalSubpath_timeLength_portion e (hab.trans hbc) _ hwhole,
    pathLengthMeasure_restrict_add _ hab hbc,
    pathLengthMeasure_restrict_congr whole left hl,
    pathLengthMeasure_restrict_congr whole right hr,
    ← physicalSubpath_timeLength_portion e hab _ hleft,
    ← physicalSubpath_timeLength_portion e hbc _ hright]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.IncreasingMeasureLimit ===
section
open Set MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem tsum_iSup_of_monotone (f : ℕ → ℕ → ℝ≥0∞) (hf : Monotone f) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  simpa only [lintegral_count] using
    (lintegral_iSup (μ := Measure.count) (fun _ => measurable_of_countable _) hf)
variable {Y : Type*} [MeasurableSpace Y]
theorem increasingMeasureLimit_iUnion (μ : ℕ → Measure Y) (hμ : Monotone μ)
    {f : ℕ → Set Y} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    (⨆ n, μ n (⋃ i, f i)) = ∑' i, ⨆ n, μ n (f i) := by
  simp_rw [measure_iUnion hd hf]
  symm
  exact tsum_iSup_of_monotone (fun n i => μ n (f i)) (fun n m h i => hμ h (f i))
public def increasingMeasureLimit (μ : ℕ → Measure Y) (hμ : Monotone μ) : Measure Y :=
  Measure.ofMeasurable (fun s _ => ⨆ n, μ n s) (by simp)
    (fun _ hf hd => increasingMeasureLimit_iUnion μ hμ hf hd)
theorem increasingMeasureLimit_apply (μ : ℕ → Measure Y) (hμ : Monotone μ)
    {s : Set Y} (hs : MeasurableSet s) :
    increasingMeasureLimit μ hμ s = ⨆ n, μ n s :=
  Measure.ofMeasurable_apply s hs
theorem le_increasingMeasureLimit (μ : ℕ → Measure Y) (hμ : Monotone μ) (n : ℕ) :
    μ n ≤ increasingMeasureLimit μ hμ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [increasingMeasureLimit_apply μ hμ hs]
  exact le_iSup (fun n => μ n s) n
theorem measurable_increasingMeasureLimit {Z : Type*} [MeasurableSpace Z]
    (μ : Z → ℕ → Measure Y) (hμ : ∀ z, Monotone (μ z))
    (hmeas : ∀ n, Measurable (fun z => μ z n)) :
    Measurable (fun z => increasingMeasureLimit (μ z) (hμ z)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [increasingMeasureLimit_apply _ _ hs]
  exact Measurable.iSup fun n => (Measure.measurable_coe hs).comp (hmeas n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DyadicTimes ===
section
open Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def dyadicReal (n i : ℕ) : ℝ := (i : ℝ) / (2 : ℝ) ^ n
theorem dyadicReal_nonneg (n i : ℕ) : 0 ≤ dyadicReal n i := by
  unfold dyadicReal
  positivity
theorem dyadicReal_le_one {n i : ℕ} (hi : i ≤ 2 ^ n) : dyadicReal n i ≤ 1 := by
  rw [dyadicReal, div_le_one (by positivity)]
  exact_mod_cast hi
theorem dyadicReal_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dyadicReal n i ≤ dyadicReal n j := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
theorem dyadicReal_even (n i : ℕ) : dyadicReal (n + 1) (2 * i) = dyadicReal n i := by
  unfold dyadicReal
  push_cast
  rw [pow_succ]
  field_simp
public def dyadicTime (n : ℕ) (i : Fin (2 ^ n + 1)) : PathTime :=
  ⟨dyadicReal n i.val, dyadicReal_nonneg n i.val, dyadicReal_le_one (by omega)⟩
public def dyadicLeft (n : ℕ) (i : Fin (2 ^ n)) : PathTime := dyadicTime n i.castSucc
public def dyadicRight (n : ℕ) (i : Fin (2 ^ n)) : PathTime := dyadicTime n i.succ
theorem dyadicLeft_le_right (n : ℕ) (i : Fin (2 ^ n)) : dyadicLeft n i ≤ dyadicRight n i :=
  dyadicReal_mono n (Nat.le_succ i.val)
public def dyadicEven (n : ℕ) (i : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * i.val, by rw [pow_succ]; omega⟩
public def dyadicOdd (n : ℕ) (i : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩
theorem dyadicLeft_even (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicLeft (n + 1) (dyadicEven n i) = dyadicLeft n i := by
  apply Subtype.ext
  exact dyadicReal_even n i.val
theorem dyadicRight_odd (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicRight (n + 1) (dyadicOdd n i) = dyadicRight n i := by
  apply Subtype.ext
  change dyadicReal (n + 1) (2 * i.val + 1 + 1) = dyadicReal n (i.val + 1)
  rw [show 2 * i.val + 1 + 1 = 2 * (i.val + 1) by omega]
  exact dyadicReal_even n (i.val + 1)
theorem dyadicRight_even (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicRight (n + 1) (dyadicEven n i) = dyadicLeft (n + 1) (dyadicOdd n i) := rfl
theorem dyadicCell_split (n : ℕ) (i : Fin (2 ^ n)) :
    Icc (dyadicLeft n i) (dyadicRight n i) =
      Icc (dyadicLeft (n + 1) (dyadicEven n i)) (dyadicRight (n + 1) (dyadicEven n i)) ∪
      Icc (dyadicLeft (n + 1) (dyadicOdd n i)) (dyadicRight (n + 1) (dyadicOdd n i)) := by
  have hmid : dyadicRight (n + 1) (dyadicEven n i) ≤ dyadicRight (n + 1) (dyadicOdd n i) := by
    rw [dyadicRight_even]
    exact dyadicLeft_le_right _ _
  rw [← dyadicRight_even, Icc_union_Icc_eq_Icc (dyadicLeft_le_right _ _) hmid,
    dyadicLeft_even, dyadicRight_odd]
public def dyadicChildrenEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
theorem dyadicChildrenEquiv_zero (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicChildrenEquiv n (i, 0) = dyadicEven n i := by
  apply Fin.ext
  simp [dyadicChildrenEquiv, dyadicEven, finProdFinEquiv]
theorem dyadicChildrenEquiv_one (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicChildrenEquiv n (i, 1) = dyadicOdd n i := by
  apply Fin.ext
  simp [dyadicChildrenEquiv, dyadicOdd, finProdFinEquiv, Nat.add_comm]
theorem sum_dyadic_children {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → M) :
    ∑ j, f j = ∑ i, (f (dyadicEven n i) + f (dyadicOdd n i)) := by
  rw [← (dyadicChildrenEquiv n).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, dyadicChildrenEquiv_zero, dyadicChildrenEquiv_one]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalDyadicLength ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
public def physicalDyadicPath (e : G ≃ₜ U) (y₀ : Y) (n : ℕ) (i : Fin (2 ^ n))
    (γ : C(PathTime, X)) : C(PathTime, Y) :=
  totalPhysicalSubpath e (dyadicLeft_le_right n i) y₀ γ
public def physicalDyadicLength (e : G ≃ₜ U) (y₀ : Y) (n : ℕ) (i : Fin (2 ^ n))
    (γ : C(PathTime, X)) : ℝ≥0∞ :=
  eVariationOn (physicalDyadicPath e y₀ n i γ) univ
public def physicalStageLength (e : G ≃ₜ U) (y₀ : Y) (n : ℕ) (γ : C(PathTime, X)) : ℝ≥0∞ :=
  ∑ i : Fin (2 ^ n), physicalDyadicLength e y₀ n i γ
public def physicalDomainLength (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) : ℝ≥0∞ :=
  ⨆ n : ℕ, physicalStageLength e y₀ n γ
theorem physicalDyadicLength_le_domain (e : G ≃ₜ U) (y₀ : Y)
    (γ : C(PathTime, X)) (n : ℕ) (i : Fin (2 ^ n)) :
    physicalDyadicLength e y₀ n i γ ≤ physicalDomainLength e y₀ γ :=
  (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans
    (le_iSup (fun n => physicalStageLength e y₀ n γ) n)
theorem physicalDyadicPath_rectifiable (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hγ : physicalDomainLength e y₀ γ < ∞)
    (n : ℕ) (i : Fin (2 ^ n)) : BoundedVariationOn (physicalDyadicPath e y₀ n i γ) univ :=
  ne_of_lt ((physicalDyadicLength_le_domain e y₀ γ n i).trans_lt hγ)
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurable_physicalDyadicLength (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (n : ℕ) (i : Fin (2 ^ n)) : Measurable (physicalDyadicLength e y₀ n i) :=
  (measurable_pathVariation univ).comp
    (measurable_totalPhysicalSubpath e hU (dyadicLeft_le_right n i) y₀)
theorem measurable_physicalDomainLength (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) :
    Measurable (physicalDomainLength e y₀) := by
  apply Measurable.iSup
  intro n
  exact Finset.measurable_sum _ fun i _ => measurable_physicalDyadicLength e hU y₀ n i
theorem measurableSet_finitePhysicalDomainLength (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) :
    MeasurableSet {γ : C(PathTime, X) | physicalDomainLength e y₀ γ < ∞} :=
  measurableSet_lt (measurable_physicalDomainLength e hU y₀) measurable_const
variable [MeasurableSpace Y] [BorelSpace Y]
public def physicalStageOccupation (e : G ≃ₜ U) (y₀ : Y) (n : ℕ) (γ : C(PathTime, X)) : Measure Y :=
  ∑ i : Fin (2 ^ n), rectifiableOccupationCode (physicalDyadicPath e y₀ n i γ)
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem physicalStageOccupation_univ (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hγ : physicalDomainLength e y₀ γ < ∞) (n : ℕ) :
    physicalStageOccupation e y₀ n γ univ = physicalStageLength e y₀ n γ := by
  simp only [physicalStageOccupation, Measure.coe_finsetSum, Finset.sum_apply,
    rectifiableOccupationCode_univ (physicalDyadicPath_rectifiable e y₀ hγ n _)]
  rfl
theorem measurable_physicalStageOccupation (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) (n : ℕ) :
    Measurable (physicalStageOccupation e y₀ n) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [physicalStageOccupation, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.measurable_sum
  intro i _
  exact (Measure.measurable_coe hs).comp (measurable_rectifiableOccupationCode.comp
    (measurable_totalPhysicalSubpath e hU (dyadicLeft_le_right n i) y₀))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalOccupationAdd ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
omit [BorelSpace Y] in
theorem physicalSubpath_occupation_portion (e : G ≃ₜ U)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b)
    (hγ : BoundedVariationOn (physicalSubpath e hab γ) univ) :
    rectifiableOccupationCode (physicalSubpath e hab γ) =
      pathPortionOccupation ⟨physicalSubpath e hab γ, hγ⟩ a b := by
  rw [rectifiableOccupationCode_eq hγ, ← pathOccupation_clipped _ hab]
  congr 1
  apply Subtype.ext
  exact (physicalSubpath_comp_clip e hab γ).symm
theorem physicalSubpath_occupation_add (e : G ≃ₜ U)
    {a b c : PathTime} (hab : a ≤ b) (hbc : b ≤ c) (γ : C(PathTime, X))
    (hγ : γ ∈ pathsInsideOn U a c)
    (h₁ : γ ∈ pathsInsideOn U a b) (h₂ : γ ∈ pathsInsideOn U b c)
    (hwhole : BoundedVariationOn (physicalSubpath e (hab.trans hbc) ⟨γ, hγ⟩) univ)
    (hleft : BoundedVariationOn (physicalSubpath e hab ⟨γ, h₁⟩) univ)
    (hright : BoundedVariationOn (physicalSubpath e hbc ⟨γ, h₂⟩) univ) :
    rectifiableOccupationCode (physicalSubpath e (hab.trans hbc) ⟨γ, hγ⟩) =
      rectifiableOccupationCode (physicalSubpath e hab ⟨γ, h₁⟩) +
      rectifiableOccupationCode (physicalSubpath e hbc ⟨γ, h₂⟩) := by
  let whole : RectifiablePath Y := ⟨physicalSubpath e (hab.trans hbc) ⟨γ, hγ⟩, hwhole⟩
  let left : RectifiablePath Y := ⟨physicalSubpath e hab ⟨γ, h₁⟩, hleft⟩
  let right : RectifiablePath Y := ⟨physicalSubpath e hbc ⟨γ, h₂⟩, hright⟩
  have hl : EqOn whole.val left.val (Icc a b) := by
    intro t ht
    exact physicalSubpath_eq_on e (hab.trans hbc) hab γ hγ h₁
      ⟨ht.1, ht.2.trans hbc⟩ ht
  have hr : EqOn whole.val right.val (Icc b c) := by
    intro t ht
    exact physicalSubpath_eq_on e (hab.trans hbc) hbc γ hγ h₂
      ⟨hab.trans ht.1, ht.2⟩ ht
  rw [physicalSubpath_occupation_portion e (hab.trans hbc) _ hwhole,
    pathPortionOccupation_add _ hab hbc,
    pathPortionOccupation_congr whole left hab hl,
    pathPortionOccupation_congr whole right hbc hr,
    ← physicalSubpath_occupation_portion e hab _ hleft,
    ← physicalSubpath_occupation_portion e hbc _ hright]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalDyadicMonotone ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
theorem rectifiableOccupationCode_const (y : Y) :
    rectifiableOccupationCode (ContinuousMap.const PathTime y) = 0 := by
  have hv : eVariationOn (ContinuousMap.const PathTime y) univ = 0 := by
    apply (eVariationOn.eq_zero_iff _).mpr
    intro _ _ _ _
    exact edist_self y
  have hb : BoundedVariationOn (ContinuousMap.const PathTime y) univ := by
    change eVariationOn (ContinuousMap.const PathTime y) univ ≠ ∞
    rw [hv]
    exact ENNReal.zero_ne_top
  apply Measure.measure_univ_eq_zero.mp
  rw [rectifiableOccupationCode_univ hb, hv]
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem physicalDyadicPath_of_mem (e : G ≃ₜ U) (y₀ : Y) (n : ℕ) (i : Fin (2 ^ n))
    (γ : C(PathTime, X)) (hγ : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)) :
    physicalDyadicPath e y₀ n i γ = physicalSubpath e (dyadicLeft_le_right n i) ⟨γ, hγ⟩ := by
  classical
  simp only [physicalDyadicPath, totalPhysicalSubpath, dif_pos hγ]
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem physicalSubpath_congr_endpoints (e : G ≃ₜ U) {a b c d : PathTime}
    (hab : a ≤ b) (hcd : c ≤ d) (γ : C(PathTime, X))
    (h₁ : γ ∈ pathsInsideOn U a b) (h₂ : γ ∈ pathsInsideOn U c d)
    (ha : a = c) (hb : b = d) :
    physicalSubpath e hab ⟨γ, h₁⟩ = physicalSubpath e hcd ⟨γ, h₂⟩ := by
  cases ha
  cases hb
  rfl
theorem physicalDyadicOccupation_split (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hfin : physicalDomainLength e y₀ γ < ∞)
    (n : ℕ) (i : Fin (2 ^ n))
    (hγ : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)) :
    rectifiableOccupationCode (physicalDyadicPath e y₀ n i γ) =
      rectifiableOccupationCode (physicalDyadicPath e y₀ (n + 1) (dyadicEven n i) γ) +
      rectifiableOccupationCode (physicalDyadicPath e y₀ (n + 1) (dyadicOdd n i) γ) := by
  have h₁ : γ ∈ pathsInsideOn U (dyadicLeft (n + 1) (dyadicEven n i))
      (dyadicRight (n + 1) (dyadicEven n i)) := by
    apply hγ.mono_left
    rw [dyadicCell_split n i]
    exact subset_union_left
  have h₂ : γ ∈ pathsInsideOn U (dyadicLeft (n + 1) (dyadicOdd n i))
      (dyadicRight (n + 1) (dyadicOdd n i)) := by
    apply hγ.mono_left
    rw [dyadicCell_split n i]
    exact subset_union_right
  have hw := physicalDyadicPath_rectifiable e y₀ hfin n i
  have hl := physicalDyadicPath_rectifiable e y₀ hfin (n + 1) (dyadicEven n i)
  have hr := physicalDyadicPath_rectifiable e y₀ hfin (n + 1) (dyadicOdd n i)
  rw [physicalDyadicPath_of_mem e y₀ n i γ hγ] at hw ⊢
  rw [physicalDyadicPath_of_mem e y₀ (n + 1) (dyadicEven n i) γ h₁] at hl ⊢
  rw [physicalDyadicPath_of_mem e y₀ (n + 1) (dyadicOdd n i) γ h₂] at hr ⊢
  have hab : dyadicLeft n i ≤ dyadicRight (n + 1) (dyadicEven n i) := by
    simpa only [dyadicLeft_even] using dyadicLeft_le_right (n + 1) (dyadicEven n i)
  have hbc : dyadicRight (n + 1) (dyadicEven n i) ≤ dyadicRight n i := by
    simpa only [← dyadicRight_even, dyadicRight_odd] using
      dyadicLeft_le_right (n + 1) (dyadicOdd n i)
  have h₁' : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight (n + 1) (dyadicEven n i)) := by
    simpa only [dyadicLeft_even] using h₁
  have h₂' : γ ∈ pathsInsideOn U (dyadicRight (n + 1) (dyadicEven n i)) (dyadicRight n i) := by
    simpa only [← dyadicRight_even, dyadicRight_odd] using h₂
  have heq₁ := physicalSubpath_congr_endpoints e (dyadicLeft_le_right _ _) hab γ h₁ h₁'
    (dyadicLeft_even n i) rfl
  have heq₂ := physicalSubpath_congr_endpoints e (dyadicLeft_le_right _ _) hbc γ h₂ h₂'
    (dyadicRight_even n i).symm (dyadicRight_odd n i)
  rw [heq₁] at hl ⊢
  rw [heq₂] at hr ⊢
  exact physicalSubpath_occupation_add e hab hbc γ hγ h₁' h₂' hw hl hr
theorem physicalDyadicOccupation_le_children (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hfin : physicalDomainLength e y₀ γ < ∞)
    (n : ℕ) (i : Fin (2 ^ n)) :
    rectifiableOccupationCode (physicalDyadicPath e y₀ n i γ) ≤
      rectifiableOccupationCode (physicalDyadicPath e y₀ (n + 1) (dyadicEven n i) γ) +
      rectifiableOccupationCode (physicalDyadicPath e y₀ (n + 1) (dyadicOdd n i) γ) := by
  classical
  by_cases hγ : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · exact (physicalDyadicOccupation_split e y₀ hfin n i hγ).le
  · simp only [physicalDyadicPath, totalPhysicalSubpath, dif_neg hγ,
      rectifiableOccupationCode_const]
    exact bot_le
theorem monotone_physicalStageOccupation (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hfin : physicalDomainLength e y₀ γ < ∞) :
    Monotone (fun n => physicalStageOccupation e y₀ n γ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [physicalStageOccupation, physicalStageOccupation, sum_dyadic_children]
  exact Finset.sum_le_sum fun i _ => physicalDyadicOccupation_le_children e y₀ hfin n i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DyadicPhysicalOccupation ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
public abbrev FinitePhysicalPath (e : G ≃ₜ U) (y₀ : Y) :=
  {γ : C(PathTime, X) // physicalDomainLength e y₀ γ < ∞}
public def dyadicPhysicalOccupation (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) : Measure Y :=
  increasingMeasureLimit (fun n => physicalStageOccupation e y₀ n γ.val)
    (monotone_physicalStageOccupation e y₀ γ.property)
theorem dyadicPhysicalOccupation_apply (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    {s : Set Y} (hs : MeasurableSet s) :
    dyadicPhysicalOccupation e y₀ γ s = ⨆ n, physicalStageOccupation e y₀ n γ.val s :=
  increasingMeasureLimit_apply _ _ hs
theorem dyadicPhysicalOccupation_univ (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    dyadicPhysicalOccupation e y₀ γ univ = physicalDomainLength e y₀ γ.val := by
  rw [dyadicPhysicalOccupation_apply _ _ _ MeasurableSet.univ]
  simp only [physicalStageOccupation_univ e y₀ γ.property]
  rfl
public instance (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    IsFiniteMeasure (dyadicPhysicalOccupation e y₀ γ) :=
  ⟨by rw [dyadicPhysicalOccupation_univ]; exact γ.property⟩
theorem physicalStageOccupation_compl (e : G ≃ₜ U) (hG : IsOpen G) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (n : ℕ) :
    physicalStageOccupation e y₀ n γ.val Gᶜ = 0 := by
  classical
  simp only [physicalStageOccupation, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · have hrect := physicalDyadicPath_rectifiable e y₀ γ.property n i
    rw [physicalDyadicPath_of_mem e y₀ n i γ.val hi] at hrect ⊢
    rw [rectifiableOccupationCode_eq hrect, pathOccupation,
      Measure.map_apply (physicalSubpath e (dyadicLeft_le_right n i) ⟨γ.val, hi⟩).continuous.measurable
        hG.measurableSet.compl]
    have heq : (physicalSubpath e (dyadicLeft_le_right n i) ⟨γ.val, hi⟩) ⁻¹' Gᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ht (physicalSubpath_mem e _ _ t)
    rw [heq, measure_empty]
  · simp [physicalDyadicPath, totalPhysicalSubpath, hi, rectifiableOccupationCode_const]
theorem dyadicPhysicalOccupation_compl (e : G ≃ₜ U) (hG : IsOpen G) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) : dyadicPhysicalOccupation e y₀ γ Gᶜ = 0 := by
  rw [dyadicPhysicalOccupation_apply _ _ _ hG.measurableSet.compl]
  simp [physicalStageOccupation_compl e hG y₀ γ]
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurable_dyadicPhysicalOccupation (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) :
    Measurable (dyadicPhysicalOccupation e y₀) := by
  apply measurable_increasingMeasureLimit
  intro n
  exact (measurable_physicalStageOccupation e hU y₀ n).comp measurable_subtype_coe
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem standardBorel_finitePhysicalPath [StandardBorelSpace C(PathTime, X)]
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) : StandardBorelSpace (FinitePhysicalPath e y₀) :=
  (measurableSet_finitePhysicalDomainLength e hU y₀).standardBorel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DyadicTimeLength ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
public def physicalStageTimeLength (e : G ≃ₜ U) (y₀ : Y) (n : ℕ)
    (γ : C(PathTime, X)) : Measure PathTime :=
  ∑ i : Fin (2 ^ n), rectifiableLengthCode (physicalDyadicPath e y₀ n i γ)
theorem physicalDyadicTimeLength_split (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hfin : physicalDomainLength e y₀ γ < ∞)
    (n : ℕ) (i : Fin (2 ^ n))
    (hγ : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)) :
    rectifiableLengthCode (physicalDyadicPath e y₀ n i γ) =
      rectifiableLengthCode (physicalDyadicPath e y₀ (n + 1) (dyadicEven n i) γ) +
      rectifiableLengthCode (physicalDyadicPath e y₀ (n + 1) (dyadicOdd n i) γ) := by
  have h₁ : γ ∈ pathsInsideOn U (dyadicLeft (n + 1) (dyadicEven n i))
      (dyadicRight (n + 1) (dyadicEven n i)) := by
    apply hγ.mono_left
    rw [dyadicCell_split n i]
    exact subset_union_left
  have h₂ : γ ∈ pathsInsideOn U (dyadicLeft (n + 1) (dyadicOdd n i))
      (dyadicRight (n + 1) (dyadicOdd n i)) := by
    apply hγ.mono_left
    rw [dyadicCell_split n i]
    exact subset_union_right
  have hw := physicalDyadicPath_rectifiable e y₀ hfin n i
  have hl := physicalDyadicPath_rectifiable e y₀ hfin (n + 1) (dyadicEven n i)
  have hr := physicalDyadicPath_rectifiable e y₀ hfin (n + 1) (dyadicOdd n i)
  rw [physicalDyadicPath_of_mem e y₀ n i γ hγ] at hw ⊢
  rw [physicalDyadicPath_of_mem e y₀ (n + 1) (dyadicEven n i) γ h₁] at hl ⊢
  rw [physicalDyadicPath_of_mem e y₀ (n + 1) (dyadicOdd n i) γ h₂] at hr ⊢
  have hab : dyadicLeft n i ≤ dyadicRight (n + 1) (dyadicEven n i) := by
    simpa only [dyadicLeft_even] using dyadicLeft_le_right (n + 1) (dyadicEven n i)
  have hbc : dyadicRight (n + 1) (dyadicEven n i) ≤ dyadicRight n i := by
    simpa only [← dyadicRight_even, dyadicRight_odd] using
      dyadicLeft_le_right (n + 1) (dyadicOdd n i)
  have h₁' : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight (n + 1) (dyadicEven n i)) := by
    simpa only [dyadicLeft_even] using h₁
  have h₂' : γ ∈ pathsInsideOn U (dyadicRight (n + 1) (dyadicEven n i)) (dyadicRight n i) := by
    simpa only [← dyadicRight_even, dyadicRight_odd] using h₂
  have heq₁ := physicalSubpath_congr_endpoints e (dyadicLeft_le_right _ _) hab γ h₁ h₁'
    (dyadicLeft_even n i) rfl
  have heq₂ := physicalSubpath_congr_endpoints e (dyadicLeft_le_right _ _) hbc γ h₂ h₂'
    (dyadicRight_even n i).symm (dyadicRight_odd n i)
  rw [heq₁] at hl ⊢
  rw [heq₂] at hr ⊢
  exact physicalSubpath_timeLength_add e hab hbc γ hγ h₁' h₂' hw hl hr
theorem physicalDyadicTimeLength_le_children (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hfin : physicalDomainLength e y₀ γ < ∞)
    (n : ℕ) (i : Fin (2 ^ n)) :
    rectifiableLengthCode (physicalDyadicPath e y₀ n i γ) ≤
      rectifiableLengthCode (physicalDyadicPath e y₀ (n + 1) (dyadicEven n i) γ) +
      rectifiableLengthCode (physicalDyadicPath e y₀ (n + 1) (dyadicOdd n i) γ) := by
  classical
  by_cases hγ : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · exact (physicalDyadicTimeLength_split e y₀ hfin n i hγ).le
  · simp only [physicalDyadicPath, totalPhysicalSubpath, dif_neg hγ,
      rectifiableLengthCode_const]
    exact bot_le
theorem monotone_physicalStageTimeLength (e : G ≃ₜ U) (y₀ : Y)
    {γ : C(PathTime, X)} (hfin : physicalDomainLength e y₀ γ < ∞) :
    Monotone (fun n => physicalStageTimeLength e y₀ n γ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [physicalStageTimeLength, physicalStageTimeLength, sum_dyadic_children]
  exact Finset.sum_le_sum fun i _ => physicalDyadicTimeLength_le_children e y₀ hfin n i
public def physicalTimeLength (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) : Measure PathTime :=
  increasingMeasureLimit (fun n => physicalStageTimeLength e y₀ n γ.val)
    (monotone_physicalStageTimeLength e y₀ γ.property)
theorem physicalTimeLength_apply (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    {s : Set PathTime} (hs : MeasurableSet s) :
    physicalTimeLength e y₀ γ s = ⨆ n, physicalStageTimeLength e y₀ n γ.val s :=
  increasingMeasureLimit_apply _ _ hs
theorem physicalStageTimeLength_univ (e : G ≃ₜ U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (n : ℕ) :
    physicalStageTimeLength e y₀ n γ.val univ = physicalStageLength e y₀ n γ.val := by
  simp only [physicalStageTimeLength, Measure.coe_finsetSum, Finset.sum_apply,
    rectifiableLengthCode_univ (physicalDyadicPath_rectifiable e y₀ γ.property n _)]
  rfl
theorem physicalTimeLength_univ (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    physicalTimeLength e y₀ γ univ = physicalDomainLength e y₀ γ.val := by
  rw [physicalTimeLength_apply _ _ _ MeasurableSet.univ]
  simp only [physicalStageTimeLength_univ]
  rfl
public instance (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    IsFiniteMeasure (physicalTimeLength e y₀ γ) :=
  ⟨by rw [physicalTimeLength_univ]; exact γ.property⟩
public instance (e : G ≃ₜ U) (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    NullSingletonClass (physicalTimeLength e y₀ γ) := by
  constructor
  intro t
  rw [physicalTimeLength_apply _ _ _ (measurableSet_singleton t)]
  simp [physicalStageTimeLength, Measure.coe_finsetSum, Finset.sum_apply, measure_singleton]
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurable_physicalTimeLength (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) :
    Measurable (physicalTimeLength e y₀) := by
  apply measurable_increasingMeasureLimit
  intro n
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [physicalStageTimeLength, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.measurable_sum
  intro i _
  exact (Measure.measurable_coe hs).comp (measurable_rectifiableLengthCode.comp
    ((measurable_totalPhysicalSubpath e hU (dyadicLeft_le_right n i) y₀).comp
      measurable_subtype_coe))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DyadicPartition ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def dyadicNode (n i : ℕ) : PathTime :=
  dyadicTime n ⟨min i (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem monotone_dyadicNode (n : ℕ) : Monotone (dyadicNode n) := by
  intro i j hij
  exact dyadicReal_mono n (min_le_min_right _ hij)
theorem dyadicNode_zero (n : ℕ) : dyadicNode n 0 = ⊥ := by
  apply Subtype.ext
  simp [dyadicNode, dyadicTime, dyadicReal]
theorem dyadicNode_last (n : ℕ) : dyadicNode n (2 ^ n) = ⊤ := by
  apply Subtype.ext
  simp [dyadicNode, dyadicTime, dyadicReal]
theorem dyadicNode_left (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicNode n i = dyadicLeft n i := by
  apply Subtype.ext
  simp [dyadicNode, dyadicLeft, dyadicTime]
theorem dyadicNode_right (n : ℕ) (i : Fin (2 ^ n)) :
    dyadicNode n (i.val + 1) = dyadicRight n i := by
  apply Subtype.ext
  simp [dyadicNode, dyadicRight, dyadicTime]
theorem sum_dyadic_variations {Y : Type*} [PseudoEMetricSpace Y]
    (ρ : PathTime → Y) (n : ℕ) :
    ∑ i : Fin (2 ^ n), eVariationOn ρ (Icc (dyadicLeft n i) (dyadicRight n i)) =
      eVariationOn ρ univ := by
  have h := eVariationOn.sum' ρ (monotone_dyadicNode n) (n := 2 ^ n)
  rw [dyadicNode_zero, dyadicNode_last, Icc_bot_top] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dyadicNode_left, dyadicNode_right]
theorem dyadicCell_dist_le (n : ℕ) (i : Fin (2 ^ n))
    {s t : PathTime} (hs : s ∈ Icc (dyadicLeft n i) (dyadicRight n i))
    (ht : t ∈ Icc (dyadicLeft n i) (dyadicRight n i)) :
    dist s t ≤ 1 / (2 : ℝ) ^ n := by
  change |(s : ℝ) - (t : ℝ)| ≤ _
  have hlen : (dyadicRight n i : ℝ) - (dyadicLeft n i : ℝ) = 1 / (2 : ℝ) ^ n := by
    change ((i.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (i.val : ℝ) / (2 : ℝ) ^ n = _
    push_cast
    ring
  change (dyadicLeft n i : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (dyadicRight n i : ℝ) at hs
  change (dyadicLeft n i : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (dyadicRight n i : ℝ) at ht
  rw [abs_le]
  constructor <;> linarith
theorem exists_dyadic_cells_inside {V : Set PathTime} (hV : IsOpen V)
    {a b : PathTime} (hab : Icc a b ⊆ V) :
    ∃ n : ℕ, ∀ i : Fin (2 ^ n),
      (Icc (dyadicLeft n i) (dyadicRight n i) ∩ Icc a b).Nonempty →
      Icc (dyadicLeft n i) (dyadicRight n i) ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hV hab
  have hlim : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hh := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hp
    convert hh using 1
    funext n
    simp only [Function.comp_apply, one_div]
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 δ hδ).exists
  refine ⟨n, fun i hi t ht => hsub ?_⟩
  obtain ⟨s, hs, hsi⟩ := hi
  exact Metric.mem_thickening_iff.mpr ⟨s, hsi, (dyadicCell_dist_le n i ht hs).trans_lt hn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalCompactLength ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem timeClip_mapsTo_of_inter {a b c d : PathTime}
    (hi : (Icc a b ∩ Icc c d).Nonempty) : MapsTo (timeClip a b) (Icc c d) (Icc c d) := by
  obtain ⟨p, hp, hpc⟩ := hi
  intro t ht
  change c ≤ max a (min b t) ∧ max a (min b t) ≤ d
  exact ⟨le_max_of_le_right (le_min (hpc.1.trans hp.2) ht.1),
    max_le (hp.1.trans hpc.2) ((min_le_right _ _).trans ht.2)⟩
theorem timeClip_eq_const_of_disjoint {a b c d : PathTime}
    (hab : a ≤ b) (hcd : c ≤ d) (hi : ¬ (Icc a b ∩ Icc c d).Nonempty) :
    (EqOn (timeClip a b) (fun _ => a) (Icc c d)) ∨
    (EqOn (timeClip a b) (fun _ => b) (Icc c d)) := by
  have hsep : b < c ∨ d < a := by
    rw [Icc_inter_Icc, nonempty_Icc] at hi
    by_contra h
    push Not at h
    exact hi (max_le (le_min hab h.2) (le_min h.1 hcd))
  rcases hsep with h | h
  · right
    intro t ht
    change max a (min b t) = b
    rw [min_eq_left (h.le.trans ht.1), max_eq_right hab]
  · left
    intro t ht
    change max a (min b t) = a
    exact max_eq_left ((min_le_right _ _).trans (ht.2.trans h.le))
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
theorem physicalSubpath_clip_agree (e : G ≃ₜ U) {a b c d : PathTime}
    (hab : a ≤ b) (hcd : c ≤ d) (γ : C(PathTime, X))
    (h₁ : γ ∈ pathsInsideOn U a b) (h₂ : γ ∈ pathsInsideOn U c d)
    (hi : (Icc a b ∩ Icc c d).Nonempty) :
    EqOn (physicalSubpath e hab ⟨γ, h₁⟩)
      ((physicalSubpath e hcd ⟨γ, h₂⟩) ∘ timeClip a b) (Icc c d) := by
  intro t ht
  have hclip : timeClip a b t ∈ Icc a b := by
    rw [← range_timeClip hab]
    exact mem_range_self t
  have hfix := congrArg (fun f : C(PathTime, Y) => f t)
    (physicalSubpath_comp_clip e hab ⟨γ, h₁⟩)
  exact hfix.symm.trans (physicalSubpath_eq_on e hab hcd γ h₁ h₂ hclip
    (timeClip_mapsTo_of_inter hi ht))
theorem physicalSubpath_variation_le_cell (e : G ≃ₜ U) {a b : PathTime}
    (hab : a ≤ b) (γ : C(PathTime, X)) (hγ : γ ∈ pathsInsideOn U a b)
    (y₀ : Y) (n : ℕ) (i : Fin (2 ^ n))
    (hgood : (Icc (dyadicLeft n i) (dyadicRight n i) ∩ Icc a b).Nonempty →
      γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)) :
    eVariationOn (physicalSubpath e hab ⟨γ, hγ⟩)
      (Icc (dyadicLeft n i) (dyadicRight n i)) ≤ physicalDyadicLength e y₀ n i γ := by
  by_cases hi : (Icc a b ∩ Icc (dyadicLeft n i) (dyadicRight n i)).Nonempty
  · have hg := hgood (by rwa [inter_comm])
    rw [physicalDyadicLength, physicalDyadicPath_of_mem e y₀ n i γ hg,
      eVariationOn.congr (physicalSubpath_clip_agree e hab (dyadicLeft_le_right n i) γ hγ hg hi)]
    exact (eVariationOn.comp_le_of_monotoneOn _ (timeClip a b)
      ((monotone_timeClip a b).monotoneOn _) (timeClip_mapsTo_of_inter hi)).trans
      (eVariationOn.mono _ (subset_univ _))
  · have hf : ∀ t, physicalSubpath e hab ⟨γ, hγ⟩ t =
        physicalSubpath e hab ⟨γ, hγ⟩ (timeClip a b t) := by
      intro t
      exact (congrArg (fun f : C(PathTime, Y) => f t)
        (physicalSubpath_comp_clip e hab ⟨γ, hγ⟩)).symm
    have hc := timeClip_eq_const_of_disjoint hab (dyadicLeft_le_right n i) hi
    have hz : eVariationOn (physicalSubpath e hab ⟨γ, hγ⟩)
        (Icc (dyadicLeft n i) (dyadicRight n i)) = 0 := by
      apply (eVariationOn.eq_zero_iff _).mpr
      rcases hc with hc | hc <;> intro s hs t ht <;> rw [hf s, hf t, hc hs, hc ht, edist_self]
    rw [hz]
    exact bot_le
theorem physicalSubpath_length_le_domain (e : G ≃ₜ U) (hU : IsOpen U)
    {a b : PathTime} (hab : a ≤ b) (γ : C(PathTime, X))
    (hγ : γ ∈ pathsInsideOn U a b) (y₀ : Y) :
    eVariationOn (physicalSubpath e hab ⟨γ, hγ⟩) univ ≤ physicalDomainLength e y₀ γ := by
  obtain ⟨n, hn⟩ := exists_dyadic_cells_inside (hU.preimage γ.continuous) hγ
  rw [← sum_dyadic_variations _ n]
  exact (Finset.sum_le_sum fun i _ => physicalSubpath_variation_le_cell e hab γ hγ y₀ n i
    (fun hi => hn i hi)).trans (le_iSup (fun n => physicalStageLength e y₀ n γ) n)
theorem physicalSubpath_rectifiable (e : G ≃ₜ U) (hU : IsOpen U)
    {a b : PathTime} (hab : a ≤ b) (γ : C(PathTime, X))
    (hγ : γ ∈ pathsInsideOn U a b) (y₀ : Y) (hfin : physicalDomainLength e y₀ γ < ∞) :
    BoundedVariationOn (physicalSubpath e hab ⟨γ, hγ⟩) univ :=
  ne_of_lt ((physicalSubpath_length_le_domain e hU hab γ hγ y₀).trans_lt hfin)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DyadicMeasurePartition ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem restrict_Icc_add (μ : Measure PathTime) [NullSingletonClass μ]
    {a b c : PathTime} (hab : a ≤ b) (hbc : b ≤ c) :
    μ.restrict (Icc a c) = μ.restrict (Icc a b) + μ.restrict (Icc b c) := by
  have hd : AEDisjoint μ (Icc a b) (Icc b c) := by
    rw [AEDisjoint, Icc_inter_Icc_eq_singleton hab hbc]
    exact measure_singleton b
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact Measure.restrict_union₀ hd measurableSet_Icc.nullMeasurableSet
theorem sum_dyadic_restrict (μ : Measure PathTime) [NullSingletonClass μ] (n : ℕ) :
    ∑ i : Fin (2 ^ n), μ.restrict (Icc (dyadicLeft n i) (dyadicRight n i)) = μ := by
  induction n with
  | zero =>
    change (∑ i : Fin 1, μ.restrict (Icc (dyadicLeft 0 i) (dyadicRight 0 i))) = μ
    rw [Fin.sum_univ_one]
    have hl : dyadicLeft 0 0 = ⊥ := (dyadicNode_left 0 0).symm.trans (dyadicNode_zero 0)
    have hr : dyadicRight 0 0 = ⊤ := (dyadicNode_right 0 0).symm.trans (dyadicNode_last 0)
    rw [hl, hr, Icc_bot_top, Measure.restrict_univ]
  | succ n ih =>
    rw [sum_dyadic_children]
    convert ih using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← dyadicRight_even, ← restrict_Icc_add μ (dyadicLeft_le_right _ _)]
    · rw [dyadicLeft_even, dyadicRight_odd]
    · rw [dyadicRight_even]
      exact dyadicLeft_le_right _ _
theorem eventually_dyadic_cells_inside {V : Set PathTime} (hV : IsOpen V)
    {a b : PathTime} (hab : Icc a b ⊆ V) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (2 ^ n),
      (Icc (dyadicLeft n i) (dyadicRight n i) ∩ Icc a b).Nonempty →
      Icc (dyadicLeft n i) (dyadicRight n i) ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hV hab
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlim : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hp using 1
    funext n
    simp only [Function.comp_apply, one_div]
  filter_upwards [(tendsto_order.1 hlim).2 δ hδ] with n hn i hi t ht
  obtain ⟨s, hs, hsi⟩ := hi
  exact hsub (Metric.mem_thickening_iff.mpr
    ⟨s, hsi, (dyadicCell_dist_le n i ht hs).trans_lt hn⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalLengthRestriction ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
theorem physicalSubpath_length_inter (e : G ≃ₜ U)
    {a b c d : PathTime} (hab : a ≤ b) (hcd : c ≤ d) (γ : C(PathTime, X))
    (h₁ : γ ∈ pathsInsideOn U a b) (h₂ : γ ∈ pathsInsideOn U c d)
    (hb₁ : BoundedVariationOn (physicalSubpath e hab ⟨γ, h₁⟩) univ)
    (hb₂ : BoundedVariationOn (physicalSubpath e hcd ⟨γ, h₂⟩) univ) :
    (rectifiableLengthCode (physicalSubpath e hab ⟨γ, h₁⟩)).restrict (Icc c d) =
      (rectifiableLengthCode (physicalSubpath e hcd ⟨γ, h₂⟩)).restrict (Icc a b) := by
  rw [physicalSubpath_timeLength_portion e hab _ hb₁,
    physicalSubpath_timeLength_portion e hcd _ hb₂,
    Measure.restrict_restrict measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_comm (Icc c d), Icc_inter_Icc]
  apply pathLengthMeasure_restrict_congr
  intro t ht
  rw [← Icc_inter_Icc] at ht
  exact physicalSubpath_eq_on e hab hcd γ h₁ h₂ ht.1 ht.2
theorem physicalDyadicTimeLength_restrict (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a ≤ b)
    (hγ : γ.val ∈ pathsInsideOn U a b) (n : ℕ) (i : Fin (2 ^ n))
    (hgood : (Icc (dyadicLeft n i) (dyadicRight n i) ∩ Icc a b).Nonempty →
      γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)) :
    (rectifiableLengthCode (physicalDyadicPath e y₀ n i γ.val)).restrict (Icc a b) =
      (rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩)).restrict
        (Icc (dyadicLeft n i) (dyadicRight n i)) := by
  classical
  by_cases hi : (Icc (dyadicLeft n i) (dyadicRight n i) ∩ Icc a b).Nonempty
  · have hg := hgood hi
    have hc := physicalDyadicPath_rectifiable e y₀ γ.property n i
    rw [physicalDyadicPath_of_mem e y₀ n i γ.val hg] at hc ⊢
    exact physicalSubpath_length_inter e (dyadicLeft_le_right n i) hab γ.val hg hγ hc
      (physicalSubpath_rectifiable e hU hab γ.val hγ y₀ γ.property)
  · have hzero : (rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩)).restrict
        (Icc (dyadicLeft n i) (dyadicRight n i)) = 0 := by
      rw [physicalSubpath_timeLength_portion e hab _
        (physicalSubpath_rectifiable e hU hab γ.val hγ y₀ γ.property),
        Measure.restrict_restrict measurableSet_Icc, not_nonempty_iff_eq_empty.mp hi,
        Measure.restrict_empty]
    rw [hzero]
    by_cases hg : γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
    · rw [physicalDyadicPath_of_mem e y₀ n i γ.val hg,
        physicalSubpath_timeLength_portion e (dyadicLeft_le_right n i) _ (by
          have h := physicalDyadicPath_rectifiable e y₀ γ.property n i
          rwa [physicalDyadicPath_of_mem e y₀ n i γ.val hg] at h),
        Measure.restrict_restrict measurableSet_Icc, inter_comm,
        not_nonempty_iff_eq_empty.mp hi, Measure.restrict_empty]
    · simp [physicalDyadicPath, totalPhysicalSubpath, hg, rectifiableLengthCode_const]
theorem physicalStageTimeLength_restrict (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a ≤ b)
    (hγ : γ.val ∈ pathsInsideOn U a b) (n : ℕ)
    (hgood : ∀ i : Fin (2 ^ n),
      (Icc (dyadicLeft n i) (dyadicRight n i) ∩ Icc a b).Nonempty →
      γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)) :
    (physicalStageTimeLength e y₀ n γ.val).restrict (Icc a b) =
      rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩) := by
  calc
    _ = ∑ i : Fin (2 ^ n),
        (rectifiableLengthCode (physicalDyadicPath e y₀ n i γ.val)).restrict (Icc a b) := by
      ext s hs
      simp [physicalStageTimeLength, Measure.restrict_apply hs,
        Measure.coe_finsetSum, Finset.sum_apply]
    _ = ∑ i : Fin (2 ^ n),
        (rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩)).restrict
          (Icc (dyadicLeft n i) (dyadicRight n i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact physicalDyadicTimeLength_restrict e hU y₀ γ hab hγ n i (hgood i)
    _ = _ := sum_dyadic_restrict _ n
theorem physicalTimeLength_restrict_compact (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a ≤ b)
    (hγ : γ.val ∈ pathsInsideOn U a b) :
    (physicalTimeLength e y₀ γ).restrict (Icc a b) =
      rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩) := by
  have hevent : ∀ᶠ n : ℕ in atTop,
      (physicalStageTimeLength e y₀ n γ.val).restrict (Icc a b) =
        rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩) := by
    filter_upwards [eventually_dyadic_cells_inside (hU.preimage γ.val.continuous) hγ]
      with n hn
    exact physicalStageTimeLength_restrict e hU y₀ γ hab hγ n hn
  ext s hs
  rw [Measure.restrict_apply hs, physicalTimeLength_apply _ _ _ (hs.inter measurableSet_Icc)]
  apply le_antisymm
  · apply iSup_le
    intro n
    obtain ⟨m, hm, hnm⟩ := (hevent.and (eventually_ge_atTop n)).exists
    have hval := congrArg (fun μ : Measure PathTime => μ s) hm
    rw [Measure.restrict_apply hs] at hval
    exact ((monotone_physicalStageTimeLength e y₀ γ.property hnm) _).trans_eq hval
  · obtain ⟨n, hn⟩ := hevent.exists
    have hval := congrArg (fun μ : Measure PathTime => μ s) hn
    rw [Measure.restrict_apply hs] at hval
    rw [← hval]
    exact le_iSup (fun n => physicalStageTimeLength e y₀ n γ.val (s ∩ Icc a b)) n
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalTimeSupport ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
theorem physicalStageTimeLength_compl (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) (n : ℕ) :
    physicalStageTimeLength e y₀ n γ.val (γ.val ⁻¹' U)ᶜ = 0 := by
  classical
  have hm := (hU.preimage γ.val.continuous).measurableSet.compl
  simp only [physicalStageTimeLength, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · have hr := physicalDyadicPath_rectifiable e y₀ γ.property n i
    rw [physicalDyadicPath_of_mem e y₀ n i γ.val hi] at hr ⊢
    rw [physicalSubpath_timeLength_portion e (dyadicLeft_le_right n i) _ hr,
      Measure.restrict_apply hm]
    have he : (γ.val ⁻¹' U)ᶜ ∩ Icc (dyadicLeft n i) (dyadicRight n i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, hcell⟩
      exact ht (hi hcell)
    rw [he, measure_empty]
  · simp [physicalDyadicPath, totalPhysicalSubpath, hi, rectifiableLengthCode_const]
theorem physicalTimeLength_compl (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    physicalTimeLength e y₀ γ (γ.val ⁻¹' U)ᶜ = 0 := by
  rw [physicalTimeLength_apply _ _ _ (hU.preimage γ.val.continuous).measurableSet.compl]
  simp [physicalStageTimeLength_compl e hU y₀ γ]
theorem physicalTimeLength_ae_mem (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) :
    ∀ᵐ t ∂physicalTimeLength e y₀ γ, γ.val t ∈ U := by
  rw [ae_iff]
  exact physicalTimeLength_compl e hU y₀ γ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalOccupationPushforward ===
section
open Set MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
public def physicalValue (e : G ≃ₜ U) (y₀ : Y) (x : X) : Y :=
  if h : x ∈ U then (e.symm ⟨x, h⟩).val else y₀
theorem physicalValue_subpath (e : G ≃ₜ U) (y₀ : Y)
    {a b : PathTime} (hab : a ≤ b) (γ : pathsInsideOn U a b)
    {t : PathTime} (ht : t ∈ Icc a b) :
    physicalValue e y₀ (γ.val t) = physicalSubpath e hab γ t := by
  simp only [physicalValue, dif_pos (γ.property ht), physicalSubpath,
    ContinuousMap.coe_mk, timeClip, min_eq_right ht.2, max_eq_right ht.1]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
theorem measurable_physicalValue (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) :
    Measurable (physicalValue e y₀) :=
  (continuous_subtype_val.comp e.symm.continuous).measurable.dite
    measurable_const hU.measurableSet
omit [MeasurableSpace X] [BorelSpace X] in
theorem physicalDyadicLength_map (e : G ≃ₜ U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (n : ℕ) (i : Fin (2 ^ n)) :
    (rectifiableLengthCode (physicalDyadicPath e y₀ n i γ.val)).map
        (physicalValue e y₀ ∘ γ.val) =
      rectifiableOccupationCode (physicalDyadicPath e y₀ n i γ.val) := by
  by_cases hi : γ.val ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · have hr := physicalDyadicPath_rectifiable e y₀ γ.property n i
    rw [physicalDyadicPath_of_mem e y₀ n i γ.val hi] at hr ⊢
    rw [rectifiableLengthCode_eq hr, rectifiableOccupationCode_eq hr, pathOccupation]
    apply Measure.map_congr
    have hae : ∀ᵐ t ∂pathLengthMeasure
        ⟨physicalSubpath e (dyadicLeft_le_right n i) ⟨γ.val, hi⟩, hr⟩,
        t ∈ Icc (dyadicLeft n i) (dyadicRight n i) := by
      have heq := physicalSubpath_timeLength_portion e (dyadicLeft_le_right n i) ⟨γ.val, hi⟩ hr
      rw [rectifiableLengthCode_eq hr] at heq
      rw [heq]
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [hae] with t ht
    exact physicalValue_subpath e y₀ (dyadicLeft_le_right n i) ⟨γ.val, hi⟩ ht
  · simp [physicalDyadicPath, totalPhysicalSubpath, hi,
      rectifiableLengthCode_const, rectifiableOccupationCode_const]
theorem physicalStageTimeLength_map (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (n : ℕ) :
    (physicalStageTimeLength e y₀ n γ.val).map (physicalValue e y₀ ∘ γ.val) =
      physicalStageOccupation e y₀ n γ.val := by
  have hm := (measurable_physicalValue e hU y₀).comp γ.val.continuous.measurable
  ext s hs
  rw [Measure.map_apply hm hs]
  simp only [physicalStageTimeLength, physicalStageOccupation, Measure.coe_finsetSum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← physicalDyadicLength_map e y₀ γ n i, Measure.map_apply hm hs]
theorem physicalTimeLength_map (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) :
    (physicalTimeLength e y₀ γ).map (physicalValue e y₀ ∘ γ.val) =
      dyadicPhysicalOccupation e y₀ γ := by
  have hm := (measurable_physicalValue e hU y₀).comp γ.val.continuous.measurable
  ext s hs
  rw [Measure.map_apply hm hs, physicalTimeLength_apply _ _ _ (hm hs),
    dyadicPhysicalOccupation_apply _ _ _ hs]
  congr 1
  funext n
  rw [← physicalStageTimeLength_map e hU y₀ γ n, Measure.map_apply hm hs]
theorem physicalOccupation_integral (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ γ =
      ∫⁻ t, g (physicalValue e y₀ (γ.val t)) ∂physicalTimeLength e y₀ γ := by
  rw [← physicalTimeLength_map e hU y₀ γ]
  exact lintegral_map hg ((measurable_physicalValue e hU y₀).comp γ.val.continuous.measurable)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DyadicOpenCover ===
section
open Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_dyadicCell_mem (n : ℕ) (t : PathTime) :
    ∃ i : Fin (2 ^ n), t ∈ Icc (dyadicLeft n i) (dyadicRight n i) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    have hl : dyadicLeft 0 0 = ⊥ := (dyadicNode_left 0 0).symm.trans (dyadicNode_zero 0)
    have hr : dyadicRight 0 0 = ⊤ := (dyadicNode_right 0 0).symm.trans (dyadicNode_last 0)
    rw [hl, hr, Icc_bot_top]
    exact mem_univ t
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    rw [dyadicCell_split] at hi
    rcases hi with hi | hi
    · exact ⟨dyadicEven n i, hi⟩
    · exact ⟨dyadicOdd n i, hi⟩
public abbrev DyadicInside (V : Set PathTime) :=
  {p : (Σ n : ℕ, Fin (2 ^ n)) // Icc (dyadicLeft p.1 p.2) (dyadicRight p.1 p.2) ⊆ V}
public def insideDyadicCell {V : Set PathTime} (p : DyadicInside V) : Set PathTime :=
  Icc (dyadicLeft p.val.1 p.val.2) (dyadicRight p.val.1 p.val.2)
theorem iUnion_insideDyadicCell {V : Set PathTime} (hV : IsOpen V) :
    (⋃ p : DyadicInside V, insideDyadicCell p) = V := by
  apply Subset.antisymm
  · exact iUnion_subset fun p => p.property
  · intro t ht
    obtain ⟨n, hn⟩ := exists_dyadic_cells_inside hV (a := t) (b := t) (by simpa)
    obtain ⟨i, hi⟩ := exists_dyadicCell_mem n t
    have hgood := hn i ⟨t, hi, by simp⟩
    exact mem_iUnion.mpr ⟨⟨⟨n, i⟩, hgood⟩, hi⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalLengthCharacterization ===
section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem measure_eq_of_compact_time_restrictions {V : Set PathTime} (hV : IsOpen V)
    (μ ν : Measure PathTime) (hμ : μ Vᶜ = 0) (hν : ν Vᶜ = 0)
    (hlocal : ∀ a b : PathTime, a ≤ b → Icc a b ⊆ V →
      μ.restrict (Icc a b) = ν.restrict (Icc a b)) : μ = ν := by
  have hm : μ.restrict V = μ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hμ)
  have hn : ν.restrict V = ν := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hν)
  rw [← hm, ← hn, ← iUnion_insideDyadicCell hV]
  apply Measure.restrict_iUnion_congr.mpr
  intro p
  exact hlocal _ _ (dyadicLeft_le_right p.val.1 p.val.2) p.property
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
  {G : Set Y} {U : Set X}
theorem physicalTimeLength_unique (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) (μ : Measure PathTime)
    (hμ : μ (γ.val ⁻¹' U)ᶜ = 0)
    (hlocal : ∀ (a b : PathTime) (hab : a ≤ b)
      (hγ : γ.val ∈ pathsInsideOn U a b),
      μ.restrict (Icc a b) = rectifiableLengthCode (physicalSubpath e hab ⟨γ.val, hγ⟩)) :
    μ = physicalTimeLength e y₀ γ := by
  apply measure_eq_of_compact_time_restrictions (hU.preimage γ.val.continuous)
    μ _ hμ (physicalTimeLength_compl e hU y₀ γ)
  intro a b hab hγ
  exact (hlocal a b hab hγ).trans (physicalTimeLength_restrict_compact e hU y₀ γ hab hγ).symm
theorem physicalTimeLength_compact_mass (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a ≤ b)
    (hγ : γ.val ∈ pathsInsideOn U a b) :
    physicalTimeLength e y₀ γ (Icc a b) =
      eVariationOn (physicalSubpath e hab ⟨γ.val, hγ⟩) univ := by
  have h := congrArg (fun μ : Measure PathTime => μ univ)
    (physicalTimeLength_restrict_compact e hU y₀ γ hab hγ)
  rw [Measure.restrict_apply_univ,
    rectifiableLengthCode_univ (physicalSubpath_rectifiable e hU hab γ.val hγ y₀ γ.property)] at h
  exact h
theorem physicalTimeLength_exhaustion (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) (a b : ℕ → PathTime)
    (hab : ∀ n, a n ≤ b n) (hγ : ∀ n, γ.val ∈ pathsInsideOn U (a n) (b n))
    (hmono : Monotone (fun n => Icc (a n) (b n))) {W : Set PathTime}
    (hW : (⋃ n, Icc (a n) (b n)) = W) :
    physicalTimeLength e y₀ γ W =
      ⨆ n, eVariationOn (physicalSubpath e (hab n) ⟨γ.val, hγ n⟩) univ := by
  rw [← hW, hmono.measure_iUnion]
  congr 1
  funext n
  exact physicalTimeLength_compact_mass e hU y₀ γ (hab n) (hγ n)
theorem physicalTimeLength_component_sum {ι : Type*} [Countable ι]
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    (W : ι → Set PathTime) (hW : ∀ i, MeasurableSet (W i))
    (hdis : Pairwise (Disjoint on W)) (hcover : (⋃ i, W i) = γ.val ⁻¹' U)
    (a b : ι → ℕ → PathTime) (hab : ∀ i n, a i n ≤ b i n)
    (hγ : ∀ i n, γ.val ∈ pathsInsideOn U (a i n) (b i n))
    (hmono : ∀ i, Monotone (fun n => Icc (a i n) (b i n)))
    (hexh : ∀ i, (⋃ n, Icc (a i n) (b i n)) = W i) :
    physicalDomainLength e y₀ γ.val =
      ∑' i, ⨆ n, eVariationOn (physicalSubpath e (hab i n) ⟨γ.val, hγ i n⟩) univ := by
  rw [← physicalTimeLength_univ e y₀ γ]
  have hr : (physicalTimeLength e y₀ γ).restrict (γ.val ⁻¹' U) = physicalTimeLength e y₀ γ :=
    Measure.restrict_eq_self_of_ae_mem (physicalTimeLength_ae_mem e hU y₀ γ)
  have hm := congrArg (fun μ : Measure PathTime => μ univ) hr
  rw [Measure.restrict_apply_univ] at hm
  rw [← hm, ← hcover, measure_iUnion hdis hW]
  congr 1
  funext i
  exact physicalTimeLength_exhaustion e hU y₀ γ (a i) (b i) (hab i) (hγ i) (hmono i) (hexh i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathGates ===
section
open Set Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def separatedGateViolation (C K : Set X) (r : ℝ) : Set C(PathTime, X) :=
  {γ | ∃ t : PathTime, γ t ∈ C ∧ ∀ p ∈ K, r ≤ dist (γ t) p}
theorem isClosed_separatedGateViolation {C : Set X} (hC : IsClosed C)
    (K : Set X) (r : ℝ) : IsClosed (separatedGateViolation C K r) := by
  let S : Set (C(PathTime, X) × PathTime) :=
    {q | q.1 q.2 ∈ C ∧ ∀ p ∈ K, r ≤ dist (q.1 q.2) p}
  have hS : IsClosed S := by
    refine (hC.preimage continuous_eval).inter ?_
    change IsClosed {q : C(PathTime, X) × PathTime |
      ∀ p ∈ K, r ≤ dist (q.1 q.2) p}
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_eval.dist continuous_const)
  have heq : Prod.fst '' S = separatedGateViolation C K r := by
    ext γ
    constructor
    · rintro ⟨⟨γ, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(γ, t), ht, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace S hS
public def GateRule (C K : Set X) (γ : C(PathTime, X)) : Prop :=
  ∀ t : PathTime, γ t ∈ C → γ t ∈ K
theorem gateRule_iff {C K : Set X} (hK : IsClosed K) (γ : C(PathTime, X)) :
    GateRule C K γ ↔ ∀ n : ℕ, γ ∉ separatedGateViolation C K (1 / ((n : ℝ) + 1)) := by
  constructor
  · intro h n ⟨t, ht, hsep⟩
    have hz := hsep (γ t) (h t ht)
    rw [dist_self] at hz
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro h t ht
    by_contra hn
    obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp hK.isOpen_compl (γ t) hn
    obtain ⟨n, hne⟩ := exists_nat_one_div_lt hε
    apply h n
    refine ⟨t, ht, fun p hp => hne.le.trans ?_⟩
    by_contra hdist
    have hd : dist p (γ t) < ε := by simpa only [dist_comm] using not_le.mp hdist
    exact hball hd hp
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurableSet_gateRule {C K : Set X} (hC : IsClosed C) (hK : IsClosed K) :
    MeasurableSet {γ | GateRule C K γ} := by
  simp only [gateRule_iff hK, ofPred_forall]
  exact MeasurableSet.iInter fun n =>
    (isClosed_separatedGateViolation hC K (1 / ((n : ℝ) + 1))).measurableSet.compl
public def GateRules (C K : ℕ → Set X) (γ : C(PathTime, X)) : Prop :=
  ∀ n, GateRule (C n) (K n) γ
theorem measurableSet_gateRules {C K : ℕ → Set X}
    (hC : ∀ n, IsClosed (C n)) (hK : ∀ n, IsClosed (K n)) :
    MeasurableSet {γ | GateRules C K γ} := by
  simp only [GateRules, ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_gateRule (hC n) (hK n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BasePathCodes ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable (X Y : Type*) [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public structure PathCodeData where
  physicalDomain : Set Y
  quotientDomain : Set X
  domainEquiv : physicalDomain ≃ₜ quotientDomain
  basePoint : Y
  dust : Set X
  levels : ℕ → Set (UnitAddCircle × X)
  priorLaws : ℕ → Measure C(PathTime, X)
  priorDeletions : ℕ → ℕ → Finset X
  flagDeletions : ℕ → Finset X
  levelWeights : ℕ → X → ℝ≥0∞
  anchor : Set X
  target : X
  gateContours : ℕ → Set X
  gateSets : ℕ → Set X
variable {X Y}
public def priorHitMass (μ : Measure C(PathTime, X)) (x : X) : ℝ≥0∞ :=
  μ {η | (η, x) ∈ pathHitSet}
public def AllowedTaggedPath (d : PathCodeData X Y) (dustMeasure : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : TaggedPath X) : Prop :=
  physicalDomainLength d.domainEquiv d.basePoint Γ.1 < ∞ ∧
  TagRules d.levels N Γ ∧
  ResidualConstraintFamily d.dust (fun _ => pathHitSet) d.priorDeletions d.priorLaws
    (fun i => priorHitMass (d.priorLaws i)) Γ ∧
  ResidualConstraintFamily d.dust d.levels (fun _ => d.flagDeletions)
    (fun _ => volume) d.levelWeights Γ ∧
  dustMeasure (residualImage d.dust Γ) = 0
public def EndpointCode (d : PathCodeData X Y) (dustMeasure : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : TaggedPath X) : Prop :=
  AllowedTaggedPath d dustMeasure N Γ ∧
  (Γ.1 ⊥ ∈ d.anchor ∧ FirstArrival d.target Γ.1) ∧
  GateRules d.gateContours d.gateSets Γ.1
public abbrev BasePathCode (d : PathCodeData X Y) :=
  {Γ : TaggedPath X // EndpointCode d 0 (fun _ _ => ∅) Γ}
variable [SecondCountableTopology X] [BorelSpace X]
  [BorelSpace C(PathTime, X)] [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurableSet_allowedTaggedPath (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i))
    [∀ i, SFinite (d.priorLaws i)]
    (hprior : ∀ i, (support (priorHitMass (d.priorLaws i))).Countable)
    (hlevel : ∀ i, (support (d.levelWeights i)).Countable)
    (dustMeasure : Measure X) [SFinite dustMeasure]
    {N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (hN : ∀ n l, MeasurableSet (N n l)) :
    MeasurableSet {Γ | AllowedTaggedPath d dustMeasure N Γ} := by
  unfold AllowedTaggedPath
  exact ((measurableSet_finitePhysicalDomainLength d.domainEquiv hU d.basePoint).preimage
    measurable_fst).inter ((measurableSet_tagRules hH hN).inter
    ((measurableSet_residualConstraintFamily hB (fun _ => isClosed_pathHitSet)
      d.priorDeletions d.priorLaws hprior).inter
      ((measurableSet_residualConstraintFamily hB hH (fun _ => d.flagDeletions)
        (fun _ => volume) hlevel).inter (measurableSet_residualImageMass_zero hB dustMeasure))))
theorem measurableSet_endpointCode (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i))
    [∀ i, SFinite (d.priorLaws i)]
    (hprior : ∀ i, (support (priorHitMass (d.priorLaws i))).Countable)
    (hlevel : ∀ i, (support (d.levelWeights i)).Countable)
    (hE : MeasurableSet d.anchor)
    (hC : ∀ i, IsClosed (d.gateContours i)) (hK : ∀ i, IsClosed (d.gateSets i))
    (dustMeasure : Measure X) [SFinite dustMeasure]
    {N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (hN : ∀ n l, MeasurableSet (N n l)) :
    MeasurableSet {Γ | EndpointCode d dustMeasure N Γ} := by
  exact (measurableSet_allowedTaggedPath d hU hB hH hprior hlevel dustMeasure hN).inter
    ((measurableSet_endpointCodes hE d.target).inter
      ((measurableSet_gateRules hC hK).preimage measurable_fst))
theorem standardBorel_basePathCode [CompleteSpace X] (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i))
    [∀ i, SFinite (d.priorLaws i)]
    (hprior : ∀ i, (support (priorHitMass (d.priorLaws i))).Countable)
    (hlevel : ∀ i, (support (d.levelWeights i)).Countable)
    (hE : MeasurableSet d.anchor)
    (hC : ∀ i, IsClosed (d.gateContours i)) (hK : ∀ i, IsClosed (d.gateSets i)) :
    StandardBorelSpace (BasePathCode d) :=
  (measurableSet_endpointCode d hU hB hH hprior hlevel hE hC hK 0
    (fun _ _ => MeasurableSet.empty)).standardBorel
public def baseCodePhysicalPath (d : PathCodeData X Y) (Γ : BasePathCode d) :
    FinitePhysicalPath d.domainEquiv d.basePoint :=
  ⟨Γ.val.1, Γ.property.1.1⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TagDelay ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
public def inactiveTag : TagSlot := Sum.inl ()
public def delayTags (N : ℕ) (θ : ℕ → TagSlot) (k : ℕ) : TagSlot :=
  if k < N then inactiveTag else θ (k - N)
theorem delayTags_before (N : ℕ) (θ : ℕ → TagSlot) {k : ℕ} (hk : k < N) :
    delayTags N θ k = inactiveTag := by simp only [delayTags, hk, ite_true]
theorem delayTags_add (N : ℕ) (θ : ℕ → TagSlot) (k : ℕ) :
    delayTags N θ (N + k) = θ k := by
  simp only [delayTags, Nat.not_lt.mpr (Nat.le_add_right N k), ite_false, Nat.add_sub_cancel_left]
theorem continuous_delayTags (N : ℕ) : Continuous (delayTags N) := by
  apply continuous_pi
  intro k
  by_cases hk : k < N
  · simpa only [delayTags, hk, ite_true] using
      (continuous_const : Continuous (fun _ : ℕ → TagSlot => inactiveTag))
  · simpa only [delayTags, hk, ite_false] using
      (continuous_apply (k - N) : Continuous (fun θ : ℕ → TagSlot => θ (k - N)))
public def delayTaggedPath {X : Type*} [TopologicalSpace X] (N : ℕ) (Γ : TaggedPath X) : TaggedPath X :=
  (Γ.1, delayTags N Γ.2)
theorem continuous_delayTaggedPath {X : Type*} [TopologicalSpace X] (N : ℕ) :
    Continuous (delayTaggedPath (X := X) N) :=
  continuous_fst.prodMk ((continuous_delayTags N).comp continuous_snd)
theorem residualTimes_delay {X : Type*} [TopologicalSpace X]
    (B : Set X) (N : ℕ) (Γ : TaggedPath X) :
    residualTimes B (delayTaggedPath N Γ) = residualTimes B Γ := by
  ext t
  constructor
  · rintro ⟨ht, htags⟩
    refine ⟨ht, fun k => ?_⟩
    have h := htags (N + k)
    simpa only [delayTaggedPath, delayTags_add] using h
  · rintro ⟨ht, htags⟩
    refine ⟨ht, fun k => ?_⟩
    by_cases hk : k < N
    · left
      simp only [delayTaggedPath, delayTags_before N Γ.2 hk, inactiveTag, tagLeft, Sum.elim_inl]
      exact le_top
    · simpa only [delayTaggedPath, delayTags, hk, ite_false] using htags (k - N)
theorem residualImage_delay {X : Type*} [MetricSpace X]
    (B : Set X) (N : ℕ) (Γ : TaggedPath X) :
    residualImage B (delayTaggedPath N Γ) = residualImage B Γ := by
  rw [residualImage, residualTimes_delay]
  rfl
variable {X : Type*} [MetricSpace X]
theorem inactiveTag_rules (H : ℕ → Set (UnitAddCircle × X))
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) :
    (γ, inactiveTag) ∈ validTagShape ∧ (γ, inactiveTag) ∈ tagContainment H ∧
      inactiveTag ∉ tagTupleExcluded T := by
  refine ⟨Or.inl ⟨(), rfl⟩, ?_, ?_⟩
  · intro t hleft _
    exact False.elim (not_lt_of_ge le_top hleft)
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨l, hl⟩ := mem_iUnion.mp hn
    obtain ⟨p, _, heq⟩ := hl
    cases heq
theorem tagRules_delay (H : ℕ → Set (UnitAddCircle × X))
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (N : ℕ) {Γ : TaggedPath X} (hΓ : TagRules H T Γ) :
    TagRules H T (delayTaggedPath N Γ) := by
  intro k
  by_cases hk : k < N
  · simpa only [delayTaggedPath, delayTags_before N Γ.2 hk] using inactiveTag_rules H T Γ.1
  · simpa only [delayTaggedPath, delayTags, hk, ite_false] using hΓ (k - N)
theorem residualIncidence_delay {Z : Type*} (B : Set X) (I : Set PathTime)
    (R : Set (Z × X)) (P : Set X) (N : ℕ) (Γ : TaggedPath X) (z : Z) :
    (delayTaggedPath N Γ, z) ∈ residualIncidence B I R P ↔
      (Γ, z) ∈ residualIncidence B I R P := by
  change (∃ t ∈ residualTimes B (delayTaggedPath N Γ),
    t ∈ I ∧ (z, Γ.1 t) ∈ R ∧ Γ.1 t ∉ P) ↔ _
  rw [residualTimes_delay]
  rfl
theorem residualToll_delay (B : Set X) (I : Set PathTime) (m : X → ℝ≥0∞)
    (N : ℕ) (Γ : TaggedPath X) :
    residualToll B I m (delayTaggedPath N Γ) = residualToll B I m Γ := by
  unfold residualToll
  rw [residualTimes_delay]
  rfl
theorem residualConstraintFamily_delay {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (N : ℕ) (Γ : TaggedPath X) :
    ResidualConstraintFamily B R P ν m (delayTaggedPath N Γ) ↔
      ResidualConstraintFamily B R P ν m Γ := by
  unfold ResidualConstraintFamily ResidualIncidenceBound
  simp only [residualIncidence_delay, residualToll_delay]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DelayedTupleMeasure ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem slotWeight_add (N k : ℕ) : slotWeight (N + k) = slotWeight N * slotWeight k :=
  pow_add _ _ _
theorem weightedTupleMeasure_delay (N : ℕ) (θ : ℕ → TagSlot) :
    weightedTupleMeasure (delayTags N θ) = slotWeight N • weightedTupleMeasure θ := by
  ext A hA
  rw [weightedTupleMeasure_apply _ hA, Measure.smul_apply, smul_eq_mul,
    weightedTupleMeasure_apply _ hA]
  let F : ℕ → ℝ≥0∞ := fun k => slotWeight k * slotTupleMeasure (delayTags N θ k) A
  have hsum : (∑ k ∈ Finset.range N, F k) + ∑' k, F (k + N) = ∑' k, F k :=
    Summable.sum_add_tsum_nat_add' (k := N) ENNReal.summable
  change (∑' k, F k) = _
  rw [← hsum]
  have hzero : (∑ k ∈ Finset.range N, F k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp only [F, delayTags_before N θ hk', inactiveTag, slotTupleMeasure, Sum.elim_inl]
    simp
  rw [hzero, zero_add]
  have heq : ∀ k, F (k + N) = slotWeight N * (slotWeight k * slotTupleMeasure (θ k) A) := by
    intro k
    dsimp only [F]
    rw [Nat.add_comm k N, delayTags_add, slotWeight_add, mul_assoc]
  simp_rw [heq]
  exact ENNReal.tsum_mul_left
theorem lintegral_weightedTupleMeasure_delay (N : ℕ) (θ : ℕ → TagSlot)
    (f : LevelTuple → ℝ≥0∞) :
    ∫⁻ t, f t ∂weightedTupleMeasure (delayTags N θ) =
      slotWeight N * ∫⁻ t, f t ∂weightedTupleMeasure θ := by
  rw [weightedTupleMeasure_delay, lintegral_smul_measure, smul_eq_mul]
theorem tendsto_delayedTupleCost (θ : ℕ → TagSlot) (f : LevelTuple → ℝ≥0∞)
    (hf : (∫⁻ t, f t ∂weightedTupleMeasure θ) < ∞) :
    Tendsto (fun N => ∫⁻ t, f t ∂weightedTupleMeasure (delayTags N θ)) atTop (𝓝 0) := by
  simp_rw [lintegral_weightedTupleMeasure_delay]
  have hw : Tendsto slotWeight atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  simpa only [zero_mul] using ENNReal.Tendsto.mul_const hw (Or.inr (ne_of_lt hf))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SparseTags ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
public def sparseTags (e : ℕ ↪ ℕ) (θ : ℕ → TagSlot) (k : ℕ) : TagSlot :=
  if h : ∃ i, e i = k then θ h.choose else inactiveTag
theorem sparseTags_at (e : ℕ ↪ ℕ) (θ : ℕ → TagSlot) (i : ℕ) :
    sparseTags e θ (e i) = θ i := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  have hi : h.choose = i := e.injective h.choose_spec
  simp only [sparseTags, dif_pos h, hi]
theorem sparseTags_outside (e : ℕ ↪ ℕ) (θ : ℕ → TagSlot) {k : ℕ}
    (hk : k ∉ Set.range e) : sparseTags e θ k = inactiveTag := by
  exact dif_neg hk
theorem continuous_sparseTags (e : ℕ ↪ ℕ) : Continuous (sparseTags e) := by
  apply continuous_pi
  intro k
  by_cases h : ∃ i, e i = k
  · simpa only [sparseTags, dif_pos h] using
      (continuous_apply h.choose : Continuous (fun θ : ℕ → TagSlot => θ h.choose))
  · simpa only [sparseTags, dif_neg h] using
      (continuous_const : Continuous (fun _ : ℕ → TagSlot => inactiveTag))
public def sparseTaggedPath {X : Type*} [TopologicalSpace X] (e : ℕ ↪ ℕ)
    (Γ : TaggedPath X) : TaggedPath X := (Γ.1, sparseTags e Γ.2)
theorem continuous_sparseTaggedPath {X : Type*} [TopologicalSpace X] (e : ℕ ↪ ℕ) :
    Continuous (sparseTaggedPath (X := X) e) :=
  continuous_fst.prodMk ((continuous_sparseTags e).comp continuous_snd)
theorem residualTimes_sparse {X : Type*} [TopologicalSpace X]
    (B : Set X) (e : ℕ ↪ ℕ) (Γ : TaggedPath X) :
    residualTimes B (sparseTaggedPath e Γ) = residualTimes B Γ := by
  ext t
  constructor
  · rintro ⟨ht, htags⟩
    refine ⟨ht, fun i => ?_⟩
    simpa only [sparseTaggedPath, sparseTags_at] using htags (e i)
  · rintro ⟨ht, htags⟩
    refine ⟨ht, fun k => ?_⟩
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      simpa only [sparseTaggedPath, sparseTags_at] using htags i
    · left
      simp only [sparseTaggedPath, sparseTags_outside e Γ.2 hk, inactiveTag,
        tagLeft, Sum.elim_inl]
      exact le_top
theorem residualImage_sparse {X : Type*} [MetricSpace X]
    (B : Set X) (e : ℕ ↪ ℕ) (Γ : TaggedPath X) :
    residualImage B (sparseTaggedPath e Γ) = residualImage B Γ := by
  rw [residualImage, residualTimes_sparse]
  rfl
variable {X : Type*} [MetricSpace X]
theorem tagRules_sparse (H : ℕ → Set (UnitAddCircle × X))
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (e : ℕ ↪ ℕ) {Γ : TaggedPath X} (hΓ : TagRules H T Γ) :
    TagRules H T (sparseTaggedPath e Γ) := by
  intro k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    simpa only [sparseTaggedPath, sparseTags_at] using hΓ i
  · simpa only [sparseTaggedPath, sparseTags_outside e Γ.2 hk] using
      inactiveTag_rules H T Γ.1
theorem residualIncidence_sparse {Z : Type*} (B : Set X) (I : Set PathTime)
    (R : Set (Z × X)) (P : Set X) (e : ℕ ↪ ℕ) (Γ : TaggedPath X) (z : Z) :
    (sparseTaggedPath e Γ, z) ∈ residualIncidence B I R P ↔
      (Γ, z) ∈ residualIncidence B I R P := by
  change (∃ t ∈ residualTimes B (sparseTaggedPath e Γ),
    t ∈ I ∧ (z, Γ.1 t) ∈ R ∧ Γ.1 t ∉ P) ↔ _
  rw [residualTimes_sparse]
  rfl
theorem residualToll_sparse (B : Set X) (I : Set PathTime) (m : X → ℝ≥0∞)
    (e : ℕ ↪ ℕ) (Γ : TaggedPath X) :
    residualToll B I m (sparseTaggedPath e Γ) = residualToll B I m Γ := by
  unfold residualToll
  rw [residualTimes_sparse]
  rfl
theorem residualConstraintFamily_sparse {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (e : ℕ ↪ ℕ) (Γ : TaggedPath X) :
    ResidualConstraintFamily B R P ν m (sparseTaggedPath e Γ) ↔
      ResidualConstraintFamily B R P ν m Γ := by
  unfold ResidualConstraintFamily ResidualIncidenceBound
  simp only [residualIncidence_sparse, residualToll_sparse]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SparseTupleMeasure ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem lintegral_weightedTupleMeasure (θ : ℕ → TagSlot) (f : LevelTuple → ℝ≥0∞) :
    ∫⁻ t, f t ∂weightedTupleMeasure θ =
      ∑' k, slotWeight k * ∫⁻ t, f t ∂slotTupleMeasure (θ k) := by
  rw [weightedTupleMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
theorem lintegral_weightedTupleMeasure_sparse (e : ℕ ↪ ℕ)
    (θ : ℕ → TagSlot) (f : LevelTuple → ℝ≥0∞) :
    ∫⁻ t, f t ∂weightedTupleMeasure (sparseTags e θ) =
      ∑' i, slotWeight (e i) * ∫⁻ t, f t ∂slotTupleMeasure (θ i) := by
  rw [lintegral_weightedTupleMeasure]
  let F := fun k => slotWeight k * ∫⁻ t, f t ∂slotTupleMeasure (sparseTags e θ k)
  have hs : Function.support F ⊆ Set.range e := by
    intro k hk
    by_contra hnot
    apply hk
    simp only [F, sparseTags_outside e θ hnot, inactiveTag, slotTupleMeasure,
      Sum.elim_inl, lintegral_zero_measure, mul_zero]
  calc
    ∑' k, F k = ∑' i, F (e i) := (e.injective.tsum_eq hs).symm
    _ = _ := by simp only [F, sparseTags_at]
theorem slotWeight_antitone : Antitone slotWeight := by
  intro n m hnm
  exact pow_le_pow_right_of_le_one' (by norm_num) hnm
theorem exists_sparse_weighted_sum_le (a : ℕ → ℝ≥0∞) (ha : ∀ k, a k < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ e : ℕ ↪ ℕ, (∑' k, slotWeight (e k) * a k) ≤ ε := by
  have hex : ∀ k, ∃ n, slotWeight n * a k < (ε / 2) * slotWeight k := by
    intro k
    have ht : 0 < (ε / 2) * slotWeight k :=
      ENNReal.mul_pos (ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩).ne'
        (slotWeight_pos k).ne'
    have hw : Tendsto slotWeight atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hc : Tendsto (fun n => slotWeight n * a k) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hw (Or.inr (ne_of_lt (ha k)))
    exact ((tendsto_order.mp hc).2 _ ht).exists
  choose n hn using hex
  let e : ℕ ↪ ℕ := ⟨fun k => Nat.pair k (n k), fun i j hij => (Nat.pair_eq_pair.mp hij).1⟩
  refine ⟨e, ?_⟩
  calc
    ∑' k, slotWeight (e k) * a k ≤ ∑' k, (ε / 2) * slotWeight k := by
      apply ENNReal.tsum_le_tsum
      intro k
      exact le_trans (mul_le_mul' (slotWeight_antitone (Nat.right_le_pair k (n k))) le_rfl)
        (hn k).le
    _ = (ε / 2) * 2 := by rw [ENNReal.tsum_mul_left, tsum_slotWeight]
    _ = ε := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
theorem exists_sparse_tuple_cost_le (θ : ℕ → TagSlot) (f : LevelTuple → ℝ≥0∞)
    (hf : ∀ k, (∫⁻ t, f t ∂slotTupleMeasure (θ k)) < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ e : ℕ ↪ ℕ, (∫⁻ t, f t ∂weightedTupleMeasure (sparseTags e θ)) ≤ ε := by
  obtain ⟨e, he⟩ := exists_sparse_weighted_sum_le _ hf hε
  exact ⟨e, by rwa [lintegral_weightedTupleMeasure_sparse]⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodeConstraints ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem tagTupleExcluded_mono
    {S T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (h : ∀ n l, S n l ⊆ T n l) : tagTupleExcluded S ⊆ tagTupleExcluded T := by
  apply iUnion_mono
  intro n
  apply iUnion_mono
  intro l
  exact image_mono (Set.prod_mono (h n l) Subset.rfl)
theorem tagRules_relax {X : Type*} [MetricSpace X]
    {H : ℕ → Set (UnitAddCircle × X)}
    {S T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)}
    (h : ∀ n l, S n l ⊆ T n l) {Γ : TaggedPath X} (hΓ : TagRules H T Γ) :
    TagRules H S Γ := by
  intro k
  exact ⟨(hΓ k).1, (hΓ k).2.1, fun hk => (hΓ k).2.2 (tagTupleExcluded_mono h hk)⟩
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem allowedTaggedPath_forget (d : PathCodeData X Y) (ν : Measure X)
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    {Γ : TaggedPath X} (hΓ : AllowedTaggedPath d ν T Γ) :
    AllowedTaggedPath d 0 (fun _ _ => ∅) Γ := by
  refine ⟨hΓ.1, tagRules_relax (fun _ _ => empty_subset _) hΓ.2.1,
    hΓ.2.2.1, hΓ.2.2.2.1, ?_⟩
  simp
theorem endpointCode_forget (d : PathCodeData X Y) (ν : Measure X)
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    {Γ : TaggedPath X} (hΓ : EndpointCode d ν T Γ) :
    EndpointCode d 0 (fun _ _ => ∅) Γ :=
  ⟨allowedTaggedPath_forget d ν T hΓ.1, hΓ.2⟩
public def forgetCode (d : PathCodeData X Y) (ν : Measure X)
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : {Γ : TaggedPath X // EndpointCode d ν T Γ}) : BasePathCode d :=
  ⟨Γ.val, endpointCode_forget d ν T Γ.property⟩
theorem measurable_forgetCode (d : PathCodeData X Y) (ν : Measure X)
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle)) :
    Measurable (forgetCode d ν T) := measurable_subtype_coe.subtype_mk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PreterminalVisits ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def terminalVisitCount (γ : C(PathTime, X)) (x : X) : ℝ≥0∞ :=
  if γ ⊤ = x then 1 else 0
public def preterminalVisitCount (γ : C(PathTime, X)) (x : X) : ℝ≥0∞ :=
  visitCount γ x - terminalVisitCount γ x
theorem preterminalVisitCount_eq_tsum (γ : C(PathTime, X)) (x : X) :
    preterminalVisitCount γ x =
      ∑' t : PathTime, if t ≠ ⊤ ∧ γ t = x then (1 : ℝ≥0∞) else 0 := by
  rw [preterminalVisitCount, visitCount_eq_tsum, ENNReal.tsum_eq_add_tsum_ite ⊤]
  have hfinite : terminalVisitCount γ x ≠ ∞ := by
    unfold terminalVisitCount
    split <;> simp
  change terminalVisitCount γ x + _ - terminalVisitCount γ x = _
  rw [ENNReal.add_sub_cancel_left hfinite]
  apply tsum_congr
  intro t
  by_cases ht : t = ⊤ <;> simp [ht]
theorem visitCount_eq_preterminal_add_terminal (γ : C(PathTime, X)) (x : X) :
    visitCount γ x = preterminalVisitCount γ x + terminalVisitCount γ x := by
  rw [visitCount_eq_tsum, ENNReal.tsum_eq_add_tsum_ite ⊤,
    preterminalVisitCount_eq_tsum, add_comm]
  congr 1
  apply tsum_congr
  intro t
  by_cases ht : t = ⊤ <;> simp [ht]
theorem preterminalVisitCount_target (γ : C(PathTime, X)) {b : X} (hb : FirstArrival b γ) :
    preterminalVisitCount γ b = 0 := by
  rw [preterminalVisitCount_eq_tsum]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  have ht : ¬ (t ≠ ⊤ ∧ γ t = b) := by
    rintro ⟨ht, he⟩
    exact hb.2 t (lt_top_iff_ne_top.mpr ht) he
  simp only [ht, ite_false]
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_terminalVisitCount :
    Measurable (fun q : C(PathTime, X) × X => terminalVisitCount q.1 q.2) := by
  unfold terminalVisitCount
  exact measurable_const.ite
    ((isClosed_eq ((continuous_eval_const ⊤).comp continuous_fst) continuous_snd).measurableSet)
    measurable_const
theorem measurable_preterminalVisitCount :
    Measurable (fun q : C(PathTime, X) × X => preterminalVisitCount q.1 q.2) :=
  measurable_visitCount.sub measurable_terminalVisitCount
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.AtomicVisitMeasure ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X D : Type*} [MetricSpace X] [MeasurableSpace D]
public def atomicVisitMeasure (p : D → X) (c : D → ℝ≥0∞) (γ : C(PathTime, X)) : Measure D :=
  Measure.sum (fun s => (c s * preterminalVisitCount γ (p s)) • Measure.dirac s)
theorem atomicVisitMeasure_apply (p : D → X) (c : D → ℝ≥0∞) (γ : C(PathTime, X))
    {A : Set D} (hA : MeasurableSet A) :
    atomicVisitMeasure p c γ A =
      ∑' s, (c s * preterminalVisitCount γ (p s)) * A.indicator 1 s := by
  simp only [atomicVisitMeasure, Measure.sum_apply _ hA, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hA]
theorem atomicVisitMeasure_univ (p : D → X) (c : D → ℝ≥0∞) (γ : C(PathTime, X)) :
    atomicVisitMeasure p c γ univ = ∑' s, c s * preterminalVisitCount γ (p s) := by
  simp only [atomicVisitMeasure_apply p c γ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, mul_one]
theorem lintegral_atomicVisitMeasure (p : D → X) (c : D → ℝ≥0∞) (γ : C(PathTime, X))
    (f : D → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂atomicVisitMeasure p c γ =
      ∑' s, (c s * preterminalVisitCount γ (p s)) * f s := by
  rw [atomicVisitMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]
variable [Countable D] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_atomicVisitMeasure (p : D → X) (c : D → ℝ≥0∞) :
    Measurable (atomicVisitMeasure p c) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [atomicVisitMeasure_apply p c _ hA]
  apply Measurable.tsum
  intro s
  exact (measurable_const.mul (measurable_preterminalVisitCount.comp
    (measurable_id.prodMk measurable_const))).mul_const _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PathCostMeasure ===
section
open Set MeasureTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def PathCostSpace (Y D : Type*) := Y ⊕ (D ⊕ LevelTuple)
public instance {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D] :
    TopologicalSpace (PathCostSpace Y D) := inferInstanceAs (TopologicalSpace (Y ⊕ (D ⊕ LevelTuple)))
public instance {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D] :
    MeasurableSpace (PathCostSpace Y D) := borel (PathCostSpace Y D)
public instance {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D] :
    BorelSpace (PathCostSpace Y D) := ⟨rfl⟩
public instance {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D]
    [PolishSpace Y] [PolishSpace D] : PolishSpace (PathCostSpace Y D) :=
  inferInstanceAs (PolishSpace (Y ⊕ (D ⊕ LevelTuple)))
public def costPhysical {Y D : Type*} : Y → PathCostSpace Y D := Sum.inl
public def costAtomic {Y D : Type*} : D → PathCostSpace Y D := Sum.inr ∘ Sum.inl
public def costTuple {Y D : Type*} : LevelTuple → PathCostSpace Y D := Sum.inr ∘ Sum.inr
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
omit [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem measurable_costPhysical : Measurable (costPhysical (Y := Y) (D := D)) := by
  have hc : Continuous (costPhysical (Y := Y) (D := D)) := continuous_inl
  exact Continuous.measurable (α := Y) (γ := PathCostSpace Y D) hc
omit [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem measurable_costAtomic : Measurable (costAtomic (Y := Y) (D := D)) := by
  have hc : Continuous (costAtomic (Y := Y) (D := D)) := continuous_inr.comp continuous_inl
  exact Continuous.measurable (α := D) (γ := PathCostSpace Y D) hc
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem measurable_costTuple : Measurable (costTuple (Y := Y) (D := D)) := by
  have hc : Continuous (costTuple (Y := Y) (D := D)) := continuous_inr.comp continuous_inr
  exact Continuous.measurable (α := LevelTuple) (γ := PathCostSpace Y D) hc
public def baseCodeOccupation (d : PathCodeData X Y) (Γ : BasePathCode d) : Measure Y :=
  dyadicPhysicalOccupation d.domainEquiv d.basePoint (baseCodePhysicalPath d Γ)
public def pathCostMeasure (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : BasePathCode d) : Measure (PathCostSpace Y D) :=
  (baseCodeOccupation d Γ).map costPhysical +
  (atomicVisitMeasure p c Γ.val.1).map costAtomic +
  (weightedTupleMeasure Γ.val.2).map costTuple
public instance (d : PathCodeData X Y) (Γ : BasePathCode d) : IsFiniteMeasure (baseCodeOccupation d Γ) := by
  unfold baseCodeOccupation
  infer_instance
omit [BorelSpace X] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem baseCodeOccupation_univ (d : PathCodeData X Y) (Γ : BasePathCode d) :
    baseCodeOccupation d Γ univ = physicalDomainLength d.domainEquiv d.basePoint Γ.val.1 :=
  dyadicPhysicalOccupation_univ _ _ _
omit [BorelSpace X] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem pathCostMeasure_univ (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : BasePathCode d) :
    pathCostMeasure d p c Γ univ =
      physicalDomainLength d.domainEquiv d.basePoint Γ.val.1 +
      (∑' s, c s * preterminalVisitCount Γ.val.1 (p s)) + weightedTupleMeasure Γ.val.2 univ := by
  simp only [pathCostMeasure, Measure.add_apply,
    Measure.map_apply measurable_costPhysical MeasurableSet.univ,
    Measure.map_apply measurable_costAtomic MeasurableSet.univ,
    Measure.map_apply measurable_costTuple MeasurableSet.univ,
    preimage_univ, baseCodeOccupation_univ, atomicVisitMeasure_univ]
omit [BorelSpace X] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem pathCostMeasure_finite_iff (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : BasePathCode d) :
    pathCostMeasure d p c Γ univ < ∞ ↔
      (∑' s, c s * preterminalVisitCount Γ.val.1 (p s)) < ∞ := by
  rw [pathCostMeasure_univ]
  have hp := Γ.property.1.1
  have ht := measure_lt_top (weightedTupleMeasure Γ.val.2) univ
  simp only [ENNReal.add_lt_top, hp, ht, true_and, and_true]
variable [SecondCountableTopology X] [Countable D]
omit [BorelSpace X] [SecondCountableTopology X] in
theorem measurable_baseCodeOccupation (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) :
    Measurable (baseCodeOccupation d) :=
  (measurable_dyadicPhysicalOccupation d.domainEquiv hU d.basePoint).comp
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk)
theorem measurable_pathCostMeasure (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) : Measurable (pathCostMeasure d p c) := by
  exact (((Measure.measurable_map _ measurable_costPhysical).comp
    (measurable_baseCodeOccupation d hU)).add
    ((Measure.measurable_map _ measurable_costAtomic).comp
      ((measurable_atomicVisitMeasure p c).comp (measurable_fst.comp measurable_subtype_coe)))).add
    ((Measure.measurable_map _ measurable_costTuple).comp
      (measurable_weightedTupleMeasure.comp (measurable_snd.comp measurable_subtype_coe)))
public abbrev FiniteCostCode (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞) :=
  {Γ : BasePathCode d // pathCostMeasure d p c Γ univ < ∞}
theorem measurableSet_finiteCostCode (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) :
    MeasurableSet {Γ : BasePathCode d | pathCostMeasure d p c Γ univ < ∞} :=
  measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_pathCostMeasure d hU p c)) measurable_const
theorem standardBorel_finiteCostCode (d : PathCodeData X Y) [StandardBorelSpace (BasePathCode d)]
    (hU : IsOpen d.quotientDomain) (p : D → X) (c : D → ℝ≥0∞) :
    StandardBorelSpace (FiniteCostCode d p c) :=
  (measurableSet_finiteCostCode d hU p c).standardBorel
public instance (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞) (Γ : FiniteCostCode d p c) :
    IsFiniteMeasure (pathCostMeasure d p c Γ.val) := ⟨Γ.property⟩
omit [BorelSpace X] [BorelSpace C(PathTime, X)]
  [SecondCountableTopology X] [Countable D]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem lintegral_pathCostMeasure (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : BasePathCode d) (f : PathCostSpace Y D → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂pathCostMeasure d p c Γ =
      (∫⁻ y, f (costPhysical y) ∂baseCodeOccupation d Γ) +
      (∑' s, (c s * preterminalVisitCount Γ.val.1 (p s)) * f (costAtomic s)) +
      ∫⁻ t, f (costTuple t) ∂weightedTupleMeasure Γ.val.2 := by
  rw [pathCostMeasure, lintegral_add_measure, lintegral_add_measure,
    lintegral_map hf measurable_costPhysical, lintegral_map hf measurable_costAtomic,
    lintegral_map hf measurable_costTuple]
  rw [lintegral_atomicVisitMeasure p c Γ.val.1 (fun s => f (costAtomic s))
    (hf.comp measurable_costAtomic)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SparseBaseCodes ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem allowedTaggedPath_sparse (d : PathCodeData X Y) (ν : Measure X)
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (e : ℕ ↪ ℕ) {Γ : TaggedPath X} (hΓ : AllowedTaggedPath d ν T Γ) :
    AllowedTaggedPath d ν T (sparseTaggedPath e Γ) := by
  refine ⟨hΓ.1, tagRules_sparse d.levels T e hΓ.2.1, ?_, ?_, ?_⟩
  · exact (residualConstraintFamily_sparse _ _ _ _ _ e Γ).mpr hΓ.2.2.1
  · exact (residualConstraintFamily_sparse _ _ _ _ _ e Γ).mpr hΓ.2.2.2.1
  · rw [residualImage_sparse]
    exact hΓ.2.2.2.2
theorem endpointCode_sparse (d : PathCodeData X Y) (ν : Measure X)
    (T : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (e : ℕ ↪ ℕ) {Γ : TaggedPath X} (hΓ : EndpointCode d ν T Γ) :
    EndpointCode d ν T (sparseTaggedPath e Γ) :=
  ⟨allowedTaggedPath_sparse d ν T e hΓ.1, hΓ.2⟩
public def sparseBaseCode (d : PathCodeData X Y) (e : ℕ ↪ ℕ) (Γ : BasePathCode d) : BasePathCode d :=
  ⟨sparseTaggedPath e Γ.val, endpointCode_sparse d 0 (fun _ _ => ∅) e Γ.property⟩
variable [BorelSpace C(PathTime, X)]
theorem measurable_sparseBaseCode (d : PathCodeData X Y) (e : ℕ ↪ ℕ) :
    Measurable (sparseBaseCode d e) :=
  (((continuous_sparseTaggedPath e).measurable).comp measurable_subtype_coe).subtype_mk
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
omit [BorelSpace C(PathTime, X)] [BorelSpace X]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem baseCodeOccupation_sparse (d : PathCodeData X Y) (e : ℕ ↪ ℕ) (Γ : BasePathCode d) :
    baseCodeOccupation d (sparseBaseCode d e Γ) = baseCodeOccupation d Γ := rfl
omit [BorelSpace C(PathTime, X)] [BorelSpace X]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem pathCostMeasure_sparse_finite_iff (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (e : ℕ ↪ ℕ) (Γ : BasePathCode d) :
    pathCostMeasure d p c (sparseBaseCode d e Γ) univ < ∞ ↔
      pathCostMeasure d p c Γ univ < ∞ := by
  rw [pathCostMeasure_finite_iff, pathCostMeasure_finite_iff]
  rfl
variable [SecondCountableTopology X] [Countable D]
public def sparseFiniteCostCode (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (e : ℕ ↪ ℕ) (Γ : FiniteCostCode d p c) : FiniteCostCode d p c :=
  ⟨sparseBaseCode d e Γ.val, (pathCostMeasure_sparse_finite_iff d p c e Γ.val).mpr Γ.property⟩
omit [SecondCountableTopology X] [Countable D] [BorelSpace X]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem measurable_sparseFiniteCostCode (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (e : ℕ ↪ ℕ) :
    Measurable (sparseFiniteCostCode d p c e) :=
  ((measurable_sparseBaseCode d e).comp measurable_subtype_coe).subtype_mk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TupleExclusions ===
section
open Set MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
public def tupleInfiniteExclusions (f : LevelTuple → ℝ≥0∞) (n : ℕ)
    (l : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → UnitAddCircle) :=
  {t | f ⟨n, l, t⟩ = ∞}
theorem measurableSet_tupleInfiniteExclusions {f : LevelTuple → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) (l : Fin (n + 1) → ℕ) :
    MeasurableSet (tupleInfiniteExclusions f n l) := by
  have hc : Continuous (fun t : Fin (n + 1) → UnitAddCircle =>
      (⟨n, l, t⟩ : LevelTuple)) :=
    continuous_sigmaMk.comp (continuous_const.prodMk continuous_id)
  exact (hf.comp (Continuous.measurable
    (α := Fin (n + 1) → UnitAddCircle) (γ := LevelTuple) hc)) (measurableSet_singleton ∞)
theorem active_mem_tupleInfiniteExclusions (f : LevelTuple → ℝ≥0∞) (q : TagData)
    (hq : f (tagDataTuple q) = ∞) :
    activeTagSlot q ∈ tagTupleExcluded (tupleInfiniteExclusions f) := by
  apply mem_iUnion.mpr
  refine ⟨q.1, mem_iUnion.mpr ⟨q.2.1, ?_⟩⟩
  refine ⟨q.2.2, ⟨hq, mem_univ _⟩, ?_⟩
  rfl
theorem slotIntegral_finite_of_excluded {f : LevelTuple → ℝ≥0∞} (hf : Measurable f)
    {s : TagSlot} (hs : s ∉ tagTupleExcluded (tupleInfiniteExclusions f)) :
    (∫⁻ t, f t ∂slotTupleMeasure s) < ∞ := by
  cases s with
  | inl u => simp [slotTupleMeasure]
  | inr q =>
    rw [slotTupleMeasure, Sum.elim_inr, lintegral_dirac' _ hf]
    exact lt_top_iff_ne_top.mpr fun hq => hs (active_mem_tupleInfiniteExclusions f q hq)
theorem tagRules_slotIntegral_finite {X : Type*} [MetricSpace X]
    {H : ℕ → Set (UnitAddCircle × X)} {f : LevelTuple → ℝ≥0∞}
    (hf : Measurable f) {Γ : TaggedPath X}
    (hΓ : TagRules H (tupleInfiniteExclusions f) Γ) (k : ℕ) :
    (∫⁻ t, f t ∂slotTupleMeasure (Γ.2 k)) < ∞ :=
  slotIntegral_finite_of_excluded hf (hΓ k).2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RetaggedCost ===
section
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)]
public def nonTupleCost (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : BasePathCode d) (h : PathCostSpace Y D → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, h (costPhysical y) ∂baseCodeOccupation d Γ) +
    ∑' s, (c s * preterminalVisitCount Γ.val.1 (p s)) * h (costAtomic s)
theorem pathCostIntegral_sparse (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (Γ : BasePathCode d) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (e : ℕ ↪ ℕ) :
    (∫⁻ z, h z ∂pathCostMeasure d p c (sparseBaseCode d e Γ)) =
      nonTupleCost d p c Γ h +
        ∫⁻ t, h (costTuple t) ∂weightedTupleMeasure (sparseTags e Γ.val.2) := by
  rw [lintegral_pathCostMeasure d p c _ h hh, baseCodeOccupation_sparse]
  rfl
theorem exists_endpointCode_small_tuple (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X)
    (Γ : BasePathCode d) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (hΓ : EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) Γ.val)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ e : ℕ ↪ ℕ,
      EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple))
        (sparseBaseCode d e Γ).val ∧
      (∫⁻ z, h z ∂pathCostMeasure d p c (sparseBaseCode d e Γ)) ≤
        nonTupleCost d p c Γ h + ε := by
  obtain ⟨e, he⟩ := exists_sparse_tuple_cost_le Γ.val.2 (h ∘ costTuple)
    (tagRules_slotIntegral_finite (hh.comp measurable_costTuple) hΓ.1.2.1) hε
  refine ⟨e, endpointCode_sparse d ν _ e hΓ, ?_⟩
  rw [pathCostIntegral_sparse d p c Γ h hh]
  exact add_le_add le_rfl he
public def CostAdmissible (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (ν : Measure X) (h : PathCostSpace Y D → ℝ≥0∞) : Prop :=
  ∀ Γ : BasePathCode d, pathCostMeasure d p c Γ univ < ∞ →
    ν (residualImage d.dust Γ.val) = 0 → 1 ≤ ∫⁻ z, h z ∂pathCostMeasure d p c Γ
theorem nonTupleCost_ge_one_of_admissible (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X)
    (Γ : BasePathCode d) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (hΓ : EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) Γ.val)
    (hfinite : pathCostMeasure d p c Γ univ < ∞)
    (hadm : CostAdmissible d p c ν h) : 1 ≤ nonTupleCost d p c Γ h := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨e, he, hcost⟩ := exists_endpointCode_small_tuple d p c ν Γ h hh
    hΓ (ENNReal.coe_pos.mpr hε)
  exact (hadm (sparseBaseCode d e Γ)
    ((pathCostMeasure_sparse_finite_iff d p c e Γ).mpr hfinite) he.1.2.2.2.2).trans hcost
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PreterminalTolls ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def preterminalToll (γ : C(PathTime, X)) (m : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : PathTime, if t = ⊤ then 0 else m (γ t)
theorem preterminalToll_eq_visits (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    preterminalToll γ m = ∑' x, m x * preterminalVisitCount γ x := by
  rw [preterminalToll, ← ENNReal.tsum_fiberwise (fun t => if t = ⊤ then 0 else m (γ t)) γ]
  apply tsum_congr
  intro x
  rw [preterminalVisitCount_eq_tsum, ← ENNReal.tsum_mul_left,
    tsum_subtype (γ ⁻¹' {x}) (fun t : PathTime => if t = ⊤ then 0 else m (γ t))]
  apply tsum_congr
  intro t
  by_cases ht : t = ⊤ <;> by_cases hx : γ t = x <;> simp [ht, hx, Set.indicator]
theorem preterminalToll_eq_support (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    preterminalToll γ m = ∑' x : Function.support m, m x * preterminalVisitCount γ x := by
  rw [preterminalToll_eq_visits]
  symm
  apply tsum_subtype_eq_of_support_subset (f := fun x : X => m x * preterminalVisitCount γ x)
  intro x hx
  contrapose! hx
  simp only [Function.mem_support] at hx ⊢
  simp [hx]
theorem preterminalToll_add_terminal (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    preterminalToll γ m + m (γ ⊤) = boundaryToll γ m := by
  rw [boundaryToll, ENNReal.tsum_eq_add_tsum_ite ⊤, add_comm]
  unfold preterminalToll
  congr 1
  apply tsum_congr
  intro t
  by_cases ht : t = ⊤ <;> simp [ht]
theorem preterminalToll_mono (γ : C(PathTime, X)) {m n : X → ℝ≥0∞}
    (hmn : m ≤ n) : preterminalToll γ m ≤ preterminalToll γ n := by
  unfold preterminalToll
  apply ENNReal.tsum_le_tsum
  intro t
  split_ifs
  · exact le_rfl
  · exact hmn _
theorem weighted_preterminal_sum_le {D : Type*} (γ : C(PathTime, X)) (p : D → X)
    {c m : D → ℝ≥0∞} {δ : ℝ≥0∞} (hm : ∀ s, δ * c s ≤ m s) :
    δ * (∑' s, c s * preterminalVisitCount γ (p s)) ≤
      ∑' s, m s * preterminalVisitCount γ (p s) := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro s
  rw [← mul_assoc]
  exact mul_le_mul' (hm s) le_rfl
theorem finite_preterminal_sum_of_positive_tolls {D : Type*}
    (γ : C(PathTime, X)) (p : D → X) {c m : D → ℝ≥0∞} {δ : ℝ≥0∞}
    (hδ : 0 < δ) (hm : ∀ s, δ * c s ≤ m s)
    (hfinite : (∑' s, m s * preterminalVisitCount γ (p s)) < ∞) :
    (∑' s, c s * preterminalVisitCount γ (p s)) < ∞ := by
  by_contra h
  have he : (∑' s, c s * preterminalVisitCount γ (p s)) = ∞ :=
    top_unique (not_lt.mp h)
  have hb := lt_of_le_of_lt (weighted_preterminal_sum_le γ p hm) hfinite
  simp only [he, ENNReal.mul_top hδ.ne', lt_self_iff_false] at hb
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_preterminalToll {m : X → ℝ≥0∞} (hm : (support m).Countable) :
    Measurable (fun γ : C(PathTime, X) => preterminalToll γ m) := by
  let : Countable (support m) := hm.to_subtype
  simp_rw [preterminalToll_eq_support]
  exact Measurable.tsum fun x => measurable_const.mul
    (measurable_preterminalVisitCount.comp (measurable_id.prodMk measurable_const))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.AdmissiblePathCost ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace C(PathTime, X)]
public def physicalAtomicCost (d : PathCodeData X Y) (p : D → X) (Γ : BasePathCode d)
    (g : Y → ℝ≥0∞) (m : D → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, g y ∂baseCodeOccupation d Γ) +
    ∑' s, m s * preterminalVisitCount Γ.val.1 (p s)
omit [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] in
theorem nonTupleCost_le_physicalAtomicCost (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (Γ : BasePathCode d)
    (h : PathCostSpace Y D → ℝ≥0∞) (g : Y → ℝ≥0∞) (m : D → ℝ≥0∞)
    (hg : ∀ y, h (costPhysical y) ≤ g y)
    (hm : ∀ s, c s * h (costAtomic s) ≤ m s) :
    nonTupleCost d p c Γ h ≤ physicalAtomicCost d p Γ g m := by
  apply add_le_add (lintegral_mono hg)
  apply ENNReal.tsum_le_tsum
  intro s
  calc
    (c s * preterminalVisitCount Γ.val.1 (p s)) * h (costAtomic s) =
        (c s * h (costAtomic s)) * preterminalVisitCount Γ.val.1 (p s) := by ac_rfl
    _ ≤ m s * preterminalVisitCount Γ.val.1 (p s) := mul_le_mul' (hm s) le_rfl
theorem finite_code_of_physicalAtomicCost (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (Γ : BasePathCode d)
    (g : Y → ℝ≥0∞) (m : D → ℝ≥0∞) {δ : ℝ≥0∞}
    (hδ : 0 < δ) (hm : ∀ s, δ * c s ≤ m s)
    (hcost : physicalAtomicCost d p Γ g m < ∞) :
    pathCostMeasure d p c Γ univ < ∞ := by
  rw [pathCostMeasure_finite_iff]
  apply finite_preterminal_sum_of_positive_tolls Γ.val.1 p hδ hm
  exact lt_of_le_of_lt le_add_self hcost
theorem physicalAtomicCost_ge_one (d : PathCodeData X Y)
    (p : D → X) (c : D → ℝ≥0∞) (ν : Measure X) (Γ : BasePathCode d)
    (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (hΓ : EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) Γ.val)
    (hadm : CostAdmissible d p c ν h)
    (g : Y → ℝ≥0∞) (m : D → ℝ≥0∞) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hg : ∀ y, h (costPhysical y) ≤ g y)
    (hm : ∀ s, c s * h (costAtomic s) ≤ m s)
    (hpos : ∀ s, δ * c s ≤ m s) :
    1 ≤ physicalAtomicCost d p Γ g m := by
  by_cases hfinite : physicalAtomicCost d p Γ g m < ∞
  · exact (nonTupleCost_ge_one_of_admissible d p c ν Γ h hh hΓ
      (finite_code_of_physicalAtomicCost d p c Γ g m hδ hpos hfinite) hadm).trans
      (nonTupleCost_le_physicalAtomicCost d p c Γ h g m hg hm)
  · rw [top_unique (not_lt.mp hfinite)]
    exact le_top
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TupleReference ===
section
open Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
public abbrev TupleType := Σ n : ℕ, Fin (n + 1) → ℕ
public def tupleFiber (i : TupleType) (t : Fin (i.1 + 1) → UnitAddCircle) : LevelTuple :=
  ⟨i.1, i.2, t⟩
theorem continuous_tupleFiber (i : TupleType) : Continuous (tupleFiber i) :=
  continuous_sigmaMk.comp (continuous_const.prodMk continuous_id)
theorem measurable_tupleFiber (i : TupleType) : Measurable (tupleFiber i) :=
  Continuous.measurable (α := Fin (i.1 + 1) → UnitAddCircle) (γ := LevelTuple)
    (continuous_tupleFiber i)
public def tupleReference (ω : TupleType → ℝ≥0∞) : Measure LevelTuple :=
  Measure.sum (fun i => ω i • (volume.map (tupleFiber i)))
theorem tupleReference_apply (ω : TupleType → ℝ≥0∞)
    {A : Set LevelTuple} (hA : MeasurableSet A) :
    tupleReference ω A = ∑' i, ω i * volume (tupleFiber i ⁻¹' A) := by
  simp only [tupleReference, Measure.sum_apply _ hA, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply (measurable_tupleFiber _) hA]
theorem tupleReference_univ (ω : TupleType → ℝ≥0∞) :
    tupleReference ω univ = ∑' i, ω i := by
  rw [tupleReference_apply ω MeasurableSet.univ]
  apply tsum_congr
  intro i
  have hv : (volume : Measure (Fin (i.1 + 1) → UnitAddCircle)) univ = 1 := by
    change (Measure.pi (fun _ : Fin (i.1 + 1) => (volume : Measure UnitAddCircle))) univ = 1
    rw [Measure.pi_univ]
    simp [AddCircle.measure_univ]
  simp only [preimage_univ, hv, mul_one]
theorem finite_tupleReference {ω : TupleType → ℝ≥0∞} (hω : (∑' i, ω i) < ∞) :
    IsFiniteMeasure (tupleReference ω) := ⟨by rwa [tupleReference_univ]⟩
theorem lintegral_tupleReference (ω : TupleType → ℝ≥0∞)
    (f : LevelTuple → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, f t ∂tupleReference ω =
      ∑' i, ω i * ∫⁻ t, f (tupleFiber i t) := by
  rw [tupleReference, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (measurable_tupleFiber _)]
theorem tupleReference_fiber_null {ω : TupleType → ℝ≥0∞}
    (hω : ∀ i, ω i ≠ 0) {A : Set LevelTuple} (hA : MeasurableSet A)
    (hnull : tupleReference ω A = 0) (i : TupleType) :
    volume (tupleFiber i ⁻¹' A) = 0 := by
  rw [tupleReference_apply ω hA, ENNReal.tsum_eq_zero] at hnull
  exact (mul_eq_zero.mp (hnull i)).resolve_left (hω i)
theorem null_tupleInfiniteExclusions {ω : TupleType → ℝ≥0∞}
    (hω : ∀ i, ω i ≠ 0) {f : LevelTuple → ℝ≥0∞} (hf : Measurable f)
    (hint : (∫⁻ t, f t ^ 2 ∂tupleReference ω) < ∞) (n : ℕ) (l : Fin (n + 1) → ℕ) :
    volume (tupleInfiniteExclusions f n l) = 0 := by
  have hae : ∀ᵐ t ∂tupleReference ω, f t < ∞ := by
    filter_upwards [ae_lt_top (hf.pow_const 2) hint.ne] with t ht
    by_contra hn
    have he : f t = ∞ := top_unique (not_lt.mp hn)
    simp [he] at ht
  have hnull : tupleReference ω {t | f t = ∞} = 0 := by
    simpa only [ae_iff, not_lt, top_le_iff] using hae
  exact tupleReference_fiber_null hω (hf (measurableSet_singleton ∞)) hnull ⟨n, l⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TupleIncidence ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X]
public def tupleIncident (H : ℕ → Set (UnitAddCircle × X)) (x : X) : Set LevelTuple :=
  {q | ∃ j : Fin (q.1 + 1), (q.2.2 j, x) ∈ H (q.2.1 j)}
theorem isClosed_tupleIncident {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i)) (x : X) : IsClosed (tupleIncident H x) := by
  change IsClosed {q : Σ n : ℕ, (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle) |
    ∃ j : Fin (q.1 + 1), (q.2.2 j, x) ∈ H (q.2.1 j)}
  apply isClosed_sigma_iff.mpr
  intro n
  change IsClosed {q : (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle) |
    ∃ j, (q.2 j, x) ∈ H (q.1 j)}
  simp only [ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro j
  exact (isClosed_labeledLevelGraph hH).preimage
    (show Continuous (fun q : (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle) =>
      (q.1 j, (q.2 j, x))) from
      ((continuous_apply j).comp continuous_fst).prodMk
        (((continuous_apply j).comp continuous_snd).prodMk continuous_const))
omit [TopologicalSpace X] in
theorem tupleIncident_fiber_null (H : ℕ → Set (UnitAddCircle × X)) (x : X)
    (hx : ∀ i, volume {t : UnitAddCircle | (t, x) ∈ H i} = 0) (i : TupleType) :
    volume (tupleFiber i ⁻¹' tupleIncident H x) = 0 := by
  have heq : tupleFiber i ⁻¹' tupleIncident H x =
      ⋃ j : Fin (i.1 + 1), {t : Fin (i.1 + 1) → UnitAddCircle | (t j, x) ∈ H (i.2 j)} := by
    ext t
    simp only [mem_iUnion]
    rfl
  rw [heq]
  apply measure_iUnion_null
  intro j
  exact Measure.pi_eval_preimage_null (fun _ : Fin (i.1 + 1) =>
    (volume : Measure UnitAddCircle)) (hx (i.2 j))
theorem tupleReference_incident_null {H : ℕ → Set (UnitAddCircle × X)}
    (hH : ∀ i, IsClosed (H i)) (ω : TupleType → ℝ≥0∞) (x : X)
    (hx : ∀ i, volume {t : UnitAddCircle | (t, x) ∈ H i} = 0) :
    tupleReference ω (tupleIncident H x) = 0 := by
  rw [tupleReference_apply ω (isClosed_tupleIncident hH x).measurableSet,
    ENNReal.tsum_eq_zero]
  intro i
  rw [tupleIncident_fiber_null H x hx i, mul_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawMeasures ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
omit [TopologicalSpace D] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace D]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem measurable_baseCodeAtomic (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞) :
    Measurable (fun Γ : BasePathCode d => atomicVisitMeasure p c Γ.val.1) :=
  (measurable_atomicVisitMeasure p c).comp (measurable_fst.comp measurable_subtype_coe)
omit [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace C(PathTime, X)] [MeasurableSpace C(PathTime, Y)]
  [BorelSpace C(PathTime, Y)] [SecondCountableTopology X] in
theorem measurable_baseCodeTuple (d : PathCodeData X Y) :
    Measurable (fun Γ : BasePathCode d => weightedTupleMeasure Γ.val.2) :=
  measurable_weightedTupleMeasure.comp (measurable_snd.comp measurable_subtype_coe)
public def meanCodeOccupation (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) : Measure Y :=
  (P : Measure (BasePathCode d)).bind (baseCodeOccupation d)
public def meanCodeAtomic (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) : Measure D :=
  (P : Measure (BasePathCode d)).bind (fun Γ => atomicVisitMeasure p c Γ.val.1)
public def meanCodeTuple (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) :
    Measure LevelTuple :=
  (P : Measure (BasePathCode d)).bind (fun Γ => weightedTupleMeasure Γ.val.2)
public def meanCodeCost (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) : Measure (PathCostSpace Y D) :=
  (P : Measure (BasePathCode d)).bind (pathCostMeasure d p c)
omit [BorelSpace X] [SecondCountableTopology X] in
theorem meanCodeOccupation_apply (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) {A : Set Y} (hA : MeasurableSet A) :
    meanCodeOccupation d P A = ∫⁻ Γ, baseCodeOccupation d Γ A ∂(P : Measure (BasePathCode d)) :=
  Measure.bind_apply hA (measurable_baseCodeOccupation d hU).aemeasurable
omit [TopologicalSpace D] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace D]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem meanCodeAtomic_apply (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) {A : Set D} (hA : MeasurableSet A) :
    meanCodeAtomic d p c P A = ∫⁻ Γ, atomicVisitMeasure p c Γ.val.1 A ∂(P : Measure (BasePathCode d)) :=
  Measure.bind_apply hA (measurable_baseCodeAtomic d p c).aemeasurable
omit [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace C(PathTime, X)] [MeasurableSpace C(PathTime, Y)]
  [BorelSpace C(PathTime, Y)] [SecondCountableTopology X] in
theorem meanCodeTuple_apply (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    {A : Set LevelTuple} (hA : MeasurableSet A) :
    meanCodeTuple d P A = ∫⁻ Γ, weightedTupleMeasure Γ.val.2 A ∂(P : Measure (BasePathCode d)) :=
  Measure.bind_apply hA (measurable_baseCodeTuple d).aemeasurable
theorem meanCodeCost_apply (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (P : ProbabilityMeasure (BasePathCode d))
    {A : Set (PathCostSpace Y D)} (hA : MeasurableSet A) :
    meanCodeCost d p c P A = ∫⁻ Γ, pathCostMeasure d p c Γ A ∂(P : Measure (BasePathCode d)) :=
  Measure.bind_apply hA (measurable_pathCostMeasure d hU p c).aemeasurable
theorem meanCodeCost_eq (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (P : ProbabilityMeasure (BasePathCode d)) :
    meanCodeCost d p c P =
      (meanCodeOccupation d P).map costPhysical +
      (meanCodeAtomic d p c P).map costAtomic + (meanCodeTuple d P).map costTuple := by
  ext A hA
  rw [meanCodeCost_apply d hU p c P hA, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_costPhysical hA, Measure.map_apply measurable_costAtomic hA,
    Measure.map_apply measurable_costTuple hA,
    meanCodeOccupation_apply d hU P (measurable_costPhysical hA),
    meanCodeAtomic_apply d p c P (measurable_costAtomic hA),
    meanCodeTuple_apply d P (measurable_costTuple hA)]
  simp_rw [pathCostMeasure, Measure.add_apply,
    Measure.map_apply measurable_costPhysical hA, Measure.map_apply measurable_costAtomic hA,
    Measure.map_apply measurable_costTuple hA]
  have hp : Measurable (fun Γ : BasePathCode d =>
      baseCodeOccupation d Γ (costPhysical ⁻¹' A)) :=
    (Measure.measurable_coe (measurable_costPhysical hA)).comp
    (measurable_baseCodeOccupation d hU)
  have ha : Measurable (fun Γ : BasePathCode d =>
      atomicVisitMeasure p c Γ.val.1 (costAtomic ⁻¹' A)) :=
    (Measure.measurable_coe (measurable_costAtomic hA)).comp
    (measurable_baseCodeAtomic d p c)
  have hpa : Measurable (fun Γ : BasePathCode d =>
      baseCodeOccupation d Γ (costPhysical ⁻¹' A) +
        atomicVisitMeasure p c Γ.val.1 (costAtomic ⁻¹' A)) := hp.add ha
  rw [lintegral_add_left hpa, lintegral_add_left hp]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SlotLawMeasures ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public def baseCodeSlot (d : PathCodeData X Y) (k : ℕ) (Γ : BasePathCode d) : Measure LevelTuple :=
  slotTupleMeasure (Γ.val.2 k)
theorem measurable_baseCodeSlot (d : PathCodeData X Y) (k : ℕ) :
    Measurable (baseCodeSlot d k) :=
  measurable_slotTupleMeasure.comp
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_subtype_coe))
public def slotLaw (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) (k : ℕ) :
    Measure LevelTuple := (P : Measure (BasePathCode d)).bind (baseCodeSlot d k)
theorem slotLaw_apply (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (k : ℕ) {A : Set LevelTuple} (hA : MeasurableSet A) :
    slotLaw d P k A = ∫⁻ Γ, slotTupleMeasure (Γ.val.2 k) A ∂(P : Measure (BasePathCode d)) :=
  Measure.bind_apply hA (measurable_baseCodeSlot d k).aemeasurable
theorem slotLaw_univ_le (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (k : ℕ) : slotLaw d P k univ ≤ 1 := by
  rw [slotLaw_apply d P k MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _Γ, (1 : ℝ≥0∞) ∂(P : Measure (BasePathCode d)) :=
      lintegral_mono fun Γ => slotTupleMeasure_univ_le (Γ.val.2 k)
    _ = 1 := by simp
theorem weighted_slotLaw_le (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (k : ℕ) : slotWeight k • slotLaw d P k ≤ meanCodeTuple d P := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul, slotLaw_apply d P k hA, meanCodeTuple_apply d P hA]
  have hm : Measurable (fun Γ : BasePathCode d => slotTupleMeasure (Γ.val.2 k) A) :=
    (Measure.measurable_coe hA).comp (measurable_baseCodeSlot d k)
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro Γ
  have h := (Measure.le_iff.mp (weightedTupleMeasure_slot_le Γ.val.2 k)) A hA
  simpa only [Measure.smul_apply, smul_eq_mul] using h
theorem slotLaw_absolutelyContinuous (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (τ : Measure LevelTuple)
    (hτ : meanCodeTuple d P ≪ τ) (k : ℕ) : slotLaw d P k ≪ τ :=
  (Measure.absolutelyContinuous_smul (slotWeight_pos k).ne').trans
    ((weighted_slotLaw_le d P k).absolutelyContinuous.trans hτ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TaggedPointContacts ===
section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
omit [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] in
theorem no_tag_contact_of_slot_zero (H : ℕ → Set (UnitAddCircle × X))
    (hH : ∀ i, IsClosed (H i)) (Γ : TaggedPath X) (x : X) (k : ℕ)
    (hcontain : (Γ.1, Γ.2 k) ∈ tagContainment H)
    (hzero : slotTupleMeasure (Γ.2 k) (tupleIncident H x) = 0)
    (t : PathTime) (ht : Γ.1 t = x) :
    ¬ (tagLeft (Γ.2 k) < t ∧ t < tagRight (Γ.2 k)) := by
  rintro ⟨hl, hr⟩
  have hc := hcontain t hl hr
  rw [ht] at hc
  cases hs : Γ.2 k with
  | inl u =>
    simp only [hs, tagLeft, Sum.elim_inl] at hl
    exact (not_lt_of_ge le_top) hl
  | inr q =>
    have hmem : tagDataTuple q ∈ tupleIncident H x := by
      change ∃ j, (q.2.2.1 j, x) ∈ H (q.2.1 j)
      simpa only [hs, tagLevelGraph, activeTagLevelGraph, mem_ofPred_eq] using hc
    rw [hs, slotTupleMeasure, Sum.elim_inr,
      Measure.dirac_apply' _ (isClosed_tupleIncident hH x).measurableSet,
      indicator_of_mem hmem, Pi.one_apply] at hzero
    exact one_ne_zero hzero
theorem path_hit_iff_residual_of_slot_zero (d : PathCodeData X Y)
    (hH : ∀ i, IsClosed (d.levels i)) (Γ : BasePathCode d) {x : X} (hx : x ∈ d.dust)
    (hz : ∀ k, slotTupleMeasure (Γ.val.2 k) (tupleIncident d.levels x) = 0) :
    x ∈ Set.range Γ.val.1 ↔ x ∈ residualImage d.dust Γ.val := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ⟨by simpa only [ht] using hx, fun k => ?_⟩, ht⟩
    by_cases hl : t ≤ tagLeft (Γ.val.2 k)
    · exact Or.inl hl
    · right
      by_contra hr
      exact no_tag_contact_of_slot_zero d.levels hH Γ.val x k
        (Γ.property.1.2.1 k).2.1 (hz k) t ht ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
theorem ae_slot_incidence_zero (d : PathCodeData X Y)
    (hH : ∀ i, IsClosed (d.levels i)) (P : ProbabilityMeasure (BasePathCode d))
    (ω : TupleType → ℝ≥0∞) (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (x : X) (hx : ∀ i, volume {t : UnitAddCircle | (t, x) ∈ d.levels i} = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      ∀ k, slotTupleMeasure (Γ.val.2 k) (tupleIncident d.levels x) = 0 := by
  apply ae_all_iff.mpr
  intro k
  have hA := (isClosed_tupleIncident hH x).measurableSet
  have hz := slotLaw_absolutelyContinuous d P (tupleReference ω) hτ k
    (tupleReference_incident_null hH ω x hx)
  rw [slotLaw_apply d P k hA] at hz
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp
    (measurable_baseCodeSlot d k))).mp hz
theorem ae_path_hit_iff_residual (d : PathCodeData X Y)
    (hH : ∀ i, IsClosed (d.levels i)) (P : ProbabilityMeasure (BasePathCode d))
    (ω : TupleType → ℝ≥0∞) (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {x : X} (hx : x ∈ d.dust)
    (hfree : ∀ i, volume {t : UnitAddCircle | (t, x) ∈ d.levels i} = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      x ∈ Set.range Γ.val.1 ↔ x ∈ residualImage d.dust Γ.val :=
  (ae_slot_incidence_zero d hH P ω hτ x hfree).mono fun Γ hΓ =>
    path_hit_iff_residual_of_slot_zero d hH Γ hx hΓ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeHitMeasures ===
section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public def codeHitGraph (d : PathCodeData X Y) : Set (BasePathCode d × X) :=
  {q | q.2 ∈ Set.range q.1.val.1}
public def codeResidualGraph (d : PathCodeData X Y) : Set (BasePathCode d × X) :=
  {q | q.2 ∈ residualImage d.dust q.1.val}
theorem isClosed_codeHitGraph (d : PathCodeData X Y) : IsClosed (codeHitGraph d) :=
  isClosed_pathHitSet.preimage
    (((continuous_subtype_val.comp continuous_fst).fst).prodMk continuous_snd)
theorem isClosed_codeResidualGraph (d : PathCodeData X Y) (hB : IsClosed d.dust) :
    IsClosed (codeResidualGraph d) :=
  (isClosed_residualImageGraph hB).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
public def codeHitProbability (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (x : X) : ℝ≥0∞ :=
  (P : Measure (BasePathCode d)) {Γ | x ∈ Set.range Γ.val.1}
public def codeResidualProbability (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (x : X) : ℝ≥0∞ :=
  (P : Measure (BasePathCode d)) {Γ | x ∈ residualImage d.dust Γ.val}
variable [BorelSpace X] [BorelSpace C(PathTime, X)] [SecondCountableTopology X]
theorem measurable_codeHitProbability (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) : Measurable (codeHitProbability d P) :=
  measurable_measure_prodMk_right (isClosed_codeHitGraph d).measurableSet
theorem measurable_codeResidualProbability (d : PathCodeData X Y) (hB : IsClosed d.dust)
    (P : ProbabilityMeasure (BasePathCode d)) : Measurable (codeResidualProbability d P) :=
  measurable_measure_prodMk_right (isClosed_codeResidualGraph d hB).measurableSet
theorem lintegral_codeResidualProbability (d : PathCodeData X Y) (hB : IsClosed d.dust)
    (P : ProbabilityMeasure (BasePathCode d)) (ν : Measure X) [SFinite ν] :
    ∫⁻ x, codeResidualProbability d P x ∂ν =
      ∫⁻ Γ : BasePathCode d, ν (residualImage d.dust Γ.val) ∂(P : Measure (BasePathCode d)) := by
  have hm := (isClosed_codeResidualGraph d hB).measurableSet
  exact (Measure.prod_apply_symm hm).symm.trans (Measure.prod_apply hm)
omit [BorelSpace X] [BorelSpace C(PathTime, X)] [SecondCountableTopology X] in
theorem codeHitProbability_eq_residual (d : PathCodeData X Y)
    (hH : ∀ i, IsClosed (d.levels i)) (P : ProbabilityMeasure (BasePathCode d))
    (ω : TupleType → ℝ≥0∞) (hτ : meanCodeTuple d P ≪ tupleReference ω)
    {x : X} (hx : x ∈ d.dust)
    (hfree : ∀ i, volume {t : UnitAddCircle | (t, x) ∈ d.levels i} = 0) :
    codeHitProbability d P x = codeResidualProbability d P x := by
  apply measure_congr
  filter_upwards [ae_path_hit_iff_residual d hH P ω hτ hx hfree] with Γ hΓ
  exact propext hΓ
theorem lintegral_codeHitProbability_zero (d : PathCodeData X Y) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) (P : ProbabilityMeasure (BasePathCode d))
    (ω : TupleType → ℝ≥0∞) (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (ν : Measure X) [SFinite ν]
    (hfree : ∀ᵐ x ∂ν, x ∈ d.dust ∧
      ∀ i, volume {t : UnitAddCircle | (t, x) ∈ d.levels i} = 0)
    (hres : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ν (residualImage d.dust Γ.val) = 0) :
    ∫⁻ x, codeHitProbability d P x ∂ν = 0 := by
  calc
    _ = ∫⁻ x, codeResidualProbability d P x ∂ν :=
      lintegral_congr_ae (hfree.mono fun x hx =>
        codeHitProbability_eq_residual d hH P ω hτ hx.1 hx.2)
    _ = ∫⁻ Γ : BasePathCode d, ν (residualImage d.dust Γ.val)
        ∂(P : Measure (BasePathCode d)) := lintegral_codeResidualProbability d hB P ν
    _ = 0 := (lintegral_eq_zero_iff
      ((measurable_residualImageMass hB ν).comp measurable_subtype_coe)).mpr hres
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PathCostReference ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Y D : Type*} [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D]
public def atomicReference (c : D → ℝ≥0∞) : Measure D :=
  Measure.sum (fun s => (c s) ^ 2 • Measure.dirac s)
omit [TopologicalSpace D] [BorelSpace D] in
theorem atomicReference_univ (c : D → ℝ≥0∞) :
    atomicReference c univ = ∑' s, (c s) ^ 2 := by
  simp only [atomicReference, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
omit [TopologicalSpace D] [BorelSpace D] in
theorem lintegral_atomicReference (c : D → ℝ≥0∞) (f : D → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂atomicReference c = ∑' s, (c s) ^ 2 * f s := by
  rw [atomicReference, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]
public def pathCostReference (μ : Measure Y) (c : D → ℝ≥0∞) (τ : Measure LevelTuple) :
    Measure (PathCostSpace Y D) :=
  μ.map costPhysical + (atomicReference c).map costAtomic + τ.map costTuple
theorem pathCostReference_univ (μ : Measure Y) (c : D → ℝ≥0∞) (τ : Measure LevelTuple) :
    pathCostReference μ c τ univ = μ univ + (∑' s, (c s) ^ 2) + τ univ := by
  simp only [pathCostReference, Measure.add_apply,
    Measure.map_apply measurable_costPhysical MeasurableSet.univ,
    Measure.map_apply measurable_costAtomic MeasurableSet.univ,
    Measure.map_apply measurable_costTuple MeasurableSet.univ,
    preimage_univ, atomicReference_univ]
theorem finite_pathCostReference (μ : Measure Y) [IsFiniteMeasure μ]
    (c : D → ℝ≥0∞) (hc : (∑' s, (c s) ^ 2) < ∞)
    (τ : Measure LevelTuple) [IsFiniteMeasure τ] : IsFiniteMeasure (pathCostReference μ c τ) := by
  constructor
  rw [pathCostReference_univ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, hc⟩,
    measure_lt_top τ univ⟩
theorem lintegral_pathCostReference (μ : Measure Y) (c : D → ℝ≥0∞)
    (τ : Measure LevelTuple) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z, h z ∂pathCostReference μ c τ =
      (∫⁻ y, h (costPhysical y) ∂μ) +
      (∑' s, (c s) ^ 2 * h (costAtomic s)) + ∫⁻ t, h (costTuple t) ∂τ := by
  rw [pathCostReference, lintegral_add_measure, lintegral_add_measure,
    lintegral_map hh measurable_costPhysical, lintegral_map hh measurable_costAtomic,
    lintegral_map hh measurable_costTuple]
  rw [lintegral_atomicReference c (fun s => h (costAtomic s)) (hh.comp measurable_costAtomic)]
theorem squareIntegral_pathCostReference (μ : Measure Y) (c : D → ℝ≥0∞)
    (τ : Measure LevelTuple) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z, h z ^ 2 ∂pathCostReference μ c τ =
      (∫⁻ y, h (costPhysical y) ^ 2 ∂μ) +
      (∑' s, (c s * h (costAtomic s)) ^ 2) + ∫⁻ t, h (costTuple t) ^ 2 ∂τ := by
  rw [lintegral_pathCostReference μ c τ _ (hh.pow_const 2)]
  simp only [mul_pow]
theorem null_tupleExclusions_of_reference_energy (μ : Measure Y) (c : D → ℝ≥0∞)
    (ω : TupleType → ℝ≥0∞) (hω : ∀ i, ω i ≠ 0)
    (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (hint : (∫⁻ z, h z ^ 2 ∂pathCostReference μ c (tupleReference ω)) < ∞)
    (n : ℕ) (l : Fin (n + 1) → ℕ) :
    volume (tupleInfiniteExclusions (h ∘ costTuple) n l) = 0 := by
  apply null_tupleInfiniteExclusions hω (hh.comp measurable_costTuple)
  rw [squareIntegral_pathCostReference μ c (tupleReference ω) h hh] at hint
  exact lt_of_le_of_lt le_add_self hint
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CostSummands ===
section
open Set MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Y D : Type*} [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D]
omit [MeasurableSpace D] [BorelSpace D] in
theorem measurableEmbedding_costPhysical :
    MeasurableEmbedding (costPhysical (Y := Y) (D := D)) := by
  have hi : IsOpenEmbedding (costPhysical (Y := Y) (D := D)) := IsOpenEmbedding.inl
  exact IsOpenEmbedding.measurableEmbedding (α := Y) (β := PathCostSpace Y D) hi
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem measurableEmbedding_costAtomic :
    MeasurableEmbedding (costAtomic (Y := Y) (D := D)) := by
  have hi : IsOpenEmbedding (costAtomic (Y := Y) (D := D)) :=
    IsOpenEmbedding.inr.comp IsOpenEmbedding.inl
  exact IsOpenEmbedding.measurableEmbedding (α := D) (β := PathCostSpace Y D) hi
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D] in
theorem measurableEmbedding_costTuple :
    MeasurableEmbedding (costTuple (Y := Y) (D := D)) := by
  have hi : IsOpenEmbedding (costTuple (Y := Y) (D := D)) :=
    IsOpenEmbedding.inr.comp IsOpenEmbedding.inr
  exact IsOpenEmbedding.measurableEmbedding (α := LevelTuple) (β := PathCostSpace Y D) hi
public def sumCostMeasures (μ : Measure Y) (a : Measure D) (τ : Measure LevelTuple) :
    Measure (PathCostSpace Y D) :=
  μ.map costPhysical + a.map costAtomic + τ.map costTuple
theorem lintegral_sumCostMeasures (μ : Measure Y) (a : Measure D) (τ : Measure LevelTuple)
    (f : PathCostSpace Y D → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂sumCostMeasures μ a τ =
      (∫⁻ y, f (costPhysical y) ∂μ) +
      (∫⁻ s, f (costAtomic s) ∂a) + ∫⁻ t, f (costTuple t) ∂τ := by
  rw [sumCostMeasures, lintegral_add_measure, lintegral_add_measure,
    lintegral_map hf measurable_costPhysical, lintegral_map hf measurable_costAtomic,
    lintegral_map hf measurable_costTuple]
theorem sumCostMeasures_physical (μ : Measure Y) (a : Measure D) (τ : Measure LevelTuple)
    {A : Set Y} (hA : MeasurableSet A) :
    sumCostMeasures μ a τ (costPhysical '' A) = μ A := by
  have hI := (measurableEmbedding_costPhysical (Y := Y) (D := D)).measurableSet_image.mpr hA
  rw [sumCostMeasures, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_costPhysical hI, Measure.map_apply measurable_costAtomic hI,
    Measure.map_apply measurable_costTuple hI]
  have hself : costPhysical ⁻¹' (costPhysical (Y := Y) (D := D) '' A) = A :=
    Set.preimage_image_eq A (measurableEmbedding_costPhysical (Y := Y) (D := D)).injective
  have hatom : costAtomic ⁻¹' (costPhysical (Y := Y) (D := D) '' A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s
    rintro ⟨y, _, he⟩
    change Sum.inl y = Sum.inr (Sum.inl s) at he
    cases he
  have htuple : costTuple ⁻¹' (costPhysical (Y := Y) (D := D) '' A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t
    rintro ⟨y, _, he⟩
    change Sum.inl y = Sum.inr (Sum.inr t) at he
    cases he
  simp only [hself, hatom, htuple, measure_empty, add_zero]
theorem sumCostMeasures_atomic (μ : Measure Y) (a : Measure D) (τ : Measure LevelTuple)
    {A : Set D} (hA : MeasurableSet A) :
    sumCostMeasures μ a τ (costAtomic '' A) = a A := by
  have hI := (measurableEmbedding_costAtomic (Y := Y) (D := D)).measurableSet_image.mpr hA
  rw [sumCostMeasures, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_costPhysical hI, Measure.map_apply measurable_costAtomic hI,
    Measure.map_apply measurable_costTuple hI]
  have hself : costAtomic ⁻¹' (costAtomic (Y := Y) (D := D) '' A) = A :=
    Set.preimage_image_eq A (measurableEmbedding_costAtomic (Y := Y) (D := D)).injective
  have hphys : costPhysical ⁻¹' (costAtomic (Y := Y) (D := D) '' A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y
    rintro ⟨s, _, he⟩
    change Sum.inr (Sum.inl s) = Sum.inl y at he
    cases he
  have htuple : costTuple ⁻¹' (costAtomic (Y := Y) (D := D) '' A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t
    rintro ⟨s, _, he⟩
    change Sum.inr (Sum.inl s) = Sum.inr (Sum.inr t) at he
    cases Sum.inr.inj he
  simp only [hself, hphys, htuple, measure_empty, zero_add, add_zero]
theorem sumCostMeasures_tuple (μ : Measure Y) (a : Measure D) (τ : Measure LevelTuple)
    {A : Set LevelTuple} (hA : MeasurableSet A) :
    sumCostMeasures μ a τ (costTuple '' A) = τ A := by
  have hI := (measurableEmbedding_costTuple (Y := Y) (D := D)).measurableSet_image.mpr hA
  rw [sumCostMeasures, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_costPhysical hI, Measure.map_apply measurable_costAtomic hI,
    Measure.map_apply measurable_costTuple hI]
  have hself : costTuple ⁻¹' (costTuple (Y := Y) (D := D) '' A) = A :=
    Set.preimage_image_eq A (measurableEmbedding_costTuple (Y := Y) (D := D)).injective
  have hphys : costPhysical ⁻¹' (costTuple (Y := Y) (D := D) '' A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y
    rintro ⟨t, _, he⟩
    change Sum.inr (Sum.inr t) = Sum.inl y at he
    cases he
  have hatom : costAtomic ⁻¹' (costTuple (Y := Y) (D := D) '' A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s
    rintro ⟨t, _, he⟩
    change Sum.inr (Sum.inr t) = Sum.inr (Sum.inl s) at he
    cases Sum.inr.inj he
  simp only [hself, hphys, hatom, measure_empty, zero_add]
theorem sumCostMeasures_absolutelyContinuous {μ μ' : Measure Y} {a a' : Measure D}
    {τ τ' : Measure LevelTuple}
    (h : sumCostMeasures μ a τ ≪ sumCostMeasures μ' a' τ') :
    μ ≪ μ' ∧ a ≪ a' ∧ τ ≪ τ' := by
  refine ⟨Measure.AbsolutelyContinuous.mk ?_, Measure.AbsolutelyContinuous.mk ?_,
    Measure.AbsolutelyContinuous.mk ?_⟩
  · intro A hA hz
    rw [← sumCostMeasures_physical μ a τ hA]
    exact h (by rw [sumCostMeasures_physical μ' a' τ' hA, hz])
  · intro A hA hz
    rw [← sumCostMeasures_atomic μ a τ hA]
    exact h (by rw [sumCostMeasures_atomic μ' a' τ' hA, hz])
  · intro A hA hz
    rw [← sumCostMeasures_tuple μ a τ hA]
    exact h (by rw [sumCostMeasures_tuple μ' a' τ' hA, hz])
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeanVisitDensity ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
public def meanCodePreVisits (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (x : X) : ℝ≥0∞ :=
  ∫⁻ Γ : BasePathCode d, preterminalVisitCount Γ.val.1 x ∂(P : Measure (BasePathCode d))
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(PathTime, X)]
  [BorelSpace C(PathTime, X)] [SecondCountableTopology X] [TopologicalSpace D]
  [BorelSpace D] [Countable D] in
theorem atomicVisitMeasure_singleton (p : D → X) (c : D → ℝ≥0∞)
    (γ : C(PathTime, X)) (s : D) :
    atomicVisitMeasure p c γ {s} = c s * preterminalVisitCount γ (p s) := by
  classical
  rw [atomicVisitMeasure_apply p c γ (measurableSet_singleton s)]
  simp [Set.indicator]
omit [TopologicalSpace D] [BorelSpace D] [Countable D] in
theorem atomicReference_singleton (c : D → ℝ≥0∞) (s : D) :
    atomicReference c {s} = (c s) ^ 2 := by
  classical
  simp only [atomicReference, Measure.sum_apply _ (measurableSet_singleton s),
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton s)]
  simp [Set.indicator]
omit [TopologicalSpace D] [BorelSpace D] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem meanCodeAtomic_singleton (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) (s : D) :
    meanCodeAtomic d p c P {s} = c s * meanCodePreVisits d P (p s) := by
  rw [meanCodeAtomic_apply d p c P (measurableSet_singleton s)]
  simp_rw [atomicVisitMeasure_singleton]
  exact lintegral_const_mul _ (measurable_preterminalVisitCount.comp
    ((measurable_fst.comp measurable_subtype_coe).prodMk measurable_const))
theorem meanCodePreVisits_density (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (P : ProbabilityMeasure (BasePathCode d))
    (μ : Measure Y) (τ : Measure LevelTuple) (q : PathCostSpace Y D → ℝ≥0∞)
    (hq : Measurable q)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q)
    (s : D) (hc0 : c s ≠ 0) (hct : c s ≠ ∞) :
    meanCodePreVisits d P (p s) = c s * q (costAtomic s) := by
  have hA := measurableSet_singleton s
  have hI := (measurableEmbedding_costAtomic (Y := Y) (D := D)).measurableSet_image.mpr hA
  have he := congrArg (fun ν : Measure (PathCostSpace Y D) => ν (costAtomic '' {s})) hbar
  rw [meanCodeCost_eq d hU p c P] at he
  change sumCostMeasures (meanCodeOccupation d P) (meanCodeAtomic d p c P)
    (meanCodeTuple d P) (costAtomic '' {s}) = _ at he
  rw [sumCostMeasures_atomic _ _ _ hA, meanCodeAtomic_singleton,
    withDensity_apply q hI, Set.image_singleton, lintegral_singleton' hq] at he
  have href : pathCostReference μ c τ {costAtomic s} = (c s) ^ 2 := by
    rw [← Set.image_singleton]
    exact (sumCostMeasures_atomic μ (atomicReference c) τ hA).trans
      (atomicReference_singleton c s)
  rw [href] at he
  apply (ENNReal.mul_left_inj hc0 hct).mp
  calc
    meanCodePreVisits d P (p s) * c s = c s * meanCodePreVisits d P (p s) := mul_comm _ _
    _ = q (costAtomic s) * (c s) ^ 2 := he
    _ = (c s * q (costAtomic s)) * c s := by rw [pow_two]; ac_rfl
theorem meanCodePreVisits_square_budget (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (hc0 : ∀ s, c s ≠ 0) (hct : ∀ s, c s ≠ ∞)
    (P : ProbabilityMeasure (BasePathCode d)) (μ : Measure Y) (τ : Measure LevelTuple)
    (q : PathCostSpace Y D → ℝ≥0∞) (hq : Measurable q)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q) :
    (∑' s, meanCodePreVisits d P (p s) ^ 2) ≤
      ∫⁻ z, q z ^ 2 ∂pathCostReference μ c τ := by
  simp_rw [meanCodePreVisits_density d hU p c P μ τ q hq hbar _ (hc0 _) (hct _)]
  rw [squareIntegral_pathCostReference μ c τ q hq]
  exact le_trans le_add_self le_self_add
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodePathLaws ===
section
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public def codePath (d : PathCodeData X Y) (Γ : BasePathCode d) : C(PathTime, X) := Γ.val.1
theorem measurable_codePath (d : PathCodeData X Y) : Measurable (codePath d) :=
  measurable_fst.comp measurable_subtype_coe
public def codePathLaw (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) :
    ProbabilityMeasure C(PathTime, X) := P.map (measurable_codePath d).aemeasurable
variable [BorelSpace X] [BorelSpace C(PathTime, X)] [SecondCountableTopology X]
omit [BorelSpace X] [SecondCountableTopology X] in
theorem pathHitProbability_codePathLaw (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (x : X) :
    pathHitProbability (codePathLaw d P) x = codeHitProbability d P x := by
  change ((P : Measure (BasePathCode d)).map (codePath d)) {γ | ∃ t, γ t = x} = _
  exact Measure.map_apply (measurable_codePath d) (isClosed_paths_hitting x).measurableSet
theorem meanVisitCount_codePathLaw (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (x : X) :
    meanVisitCount (codePathLaw d P) x =
      meanCodePreVisits d P x + if d.target = x then 1 else 0 := by
  classical
  have hv : Measurable (fun γ : C(PathTime, X) => visitCount γ x) :=
    measurable_visitCount.comp (measurable_id.prodMk measurable_const)
  unfold meanVisitCount codePathLaw
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hv (measurable_codePath d)]
  have he : ∀ Γ : BasePathCode d, visitCount (codePath d Γ) x =
      preterminalVisitCount Γ.val.1 x + if d.target = x then 1 else 0 := by
    intro Γ
    rw [visitCount_eq_preterminal_add_terminal]
    change preterminalVisitCount Γ.val.1 x + terminalVisitCount Γ.val.1 x = _
    rw [terminalVisitCount, Γ.property.2.1.2.1]
  simp_rw [he]
  have hm : Measurable (fun Γ : BasePathCode d => preterminalVisitCount Γ.val.1 x) :=
    measurable_preterminalVisitCount.comp
      ((measurable_fst.comp measurable_subtype_coe).prodMk measurable_const)
  rw [lintegral_add_left hm]
  simp only [lintegral_const, measure_univ, mul_one, meanCodePreVisits]
theorem codeHitProbability_le_meanCodeVisits (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (x : X) :
    codeHitProbability d P x ≤ meanCodePreVisits d P x + if d.target = x then 1 else 0 := by
  rw [← meanVisitCount_codePathLaw, ← pathHitProbability_codePathLaw]
  exact pathHitProbability_le_meanVisitCount (codePathLaw d P) x
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableVisitNorm ===
section
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
public def countingSquareNorm {D : Type*} (a : D → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' s, a s ^ 2) ^ (1 / 2 : ℝ)
theorem countingSquareNorm_mono {D : Type*} {a b : D → ℝ≥0∞}
    (h : ∀ s, a s ≤ b s) : countingSquareNorm a ≤ countingSquareNorm b := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact ENNReal.tsum_le_tsum (fun s => pow_le_pow_left' (h s) 2)
theorem countingSquareNorm_add_le {D : Type*} [Countable D] (a b : D → ℝ≥0∞) :
    countingSquareNorm (a + b) ≤ countingSquareNorm a + countingSquareNorm b := by
  let : MeasurableSpace D := ⊤
  have h := ENNReal.lintegral_Lp_add_le (μ := Measure.count)
    (p := (2 : ℝ)) (measurable_of_countable a).aemeasurable
    (measurable_of_countable b).aemeasurable (by norm_num)
  simpa only [ENNReal.rpow_two, lintegral_count, countingSquareNorm] using h
theorem countingSquareNorm_terminal_le {D X : Type*} (p : D → X)
    (hp : Function.Injective p) (x : X) :
    countingSquareNorm (fun s => if x = p s then 1 else 0) ≤ 1 := by
  classical
  by_cases ht : ∃ t, p t = x
  · obtain ⟨t, ht⟩ := ht
    have he : (fun s => if x = p s then (1 : ℝ≥0∞) else 0) =
        fun s => if s = t then 1 else 0 := by
      funext s
      simp only [← ht, hp.eq_iff, eq_comm]
    simp [he, countingSquareNorm]
  · have he : (fun s => if x = p s then (1 : ℝ≥0∞) else 0) = fun _ => 0 := by
      funext s
      rw [if_neg (fun h => ht ⟨s, h.symm⟩)]
    simp [he, countingSquareNorm]
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
omit [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSingletonClass D] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem meanVisitCount_codePathLaw_norm (d : PathCodeData X Y)
    (p : D → X) (hp : Function.Injective p) (P : ProbabilityMeasure (BasePathCode d)) :
    countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (p s)) ≤
      countingSquareNorm (fun s => meanCodePreVisits d P (p s)) + 1 := by
  simp_rw [meanVisitCount_codePathLaw]
  exact (countingSquareNorm_add_le _ _).trans
    (add_le_add le_rfl (countingSquareNorm_terminal_le p hp d.target))
theorem meanVisitCount_codePathLaw_budget (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (p : D → X) (hp : Function.Injective p)
    (c : D → ℝ≥0∞) (hc0 : ∀ s, c s ≠ 0) (hct : ∀ s, c s ≠ ∞)
    (P : ProbabilityMeasure (BasePathCode d)) (μ : Measure Y) (τ : Measure LevelTuple)
    (q : PathCostSpace Y D → ℝ≥0∞) (hq : Measurable q)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q) :
    countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (p s)) ≤
      (∫⁻ z, q z ^ 2 ∂pathCostReference μ c τ) ^ (1 / 2 : ℝ) + 1 := by
  apply (meanVisitCount_codePathLaw_norm d p hp P).trans
  apply add_le_add _ le_rfl
  exact ENNReal.rpow_le_rpow
    (meanCodePreVisits_square_budget d hU p c hc0 hct P μ τ q hq hbar) (by norm_num)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawAbsoluteContinuity ===
section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y D : Type*} [MetricSpace X] [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
theorem codeLaw_components_absolutelyContinuous (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) (μ : Measure Y) (τ : Measure LevelTuple)
    (q : PathCostSpace Y D → ℝ≥0∞)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q) :
    meanCodeOccupation d P ≪ μ ∧ meanCodeAtomic d p c P ≪ atomicReference c ∧
      meanCodeTuple d P ≪ τ := by
  have hac := withDensity_absolutelyContinuous (pathCostReference μ c τ) q
  rw [← hbar, meanCodeCost_eq d hU p c P] at hac
  exact sumCostMeasures_absolutelyContinuous hac
theorem codeLaw_slot_absolutelyContinuous (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) (μ : Measure Y) (τ : Measure LevelTuple)
    (q : PathCostSpace Y D → ℝ≥0∞)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q) (k : ℕ) :
    slotLaw d P k ≪ τ :=
  slotLaw_absolutelyContinuous d P τ
    (codeLaw_components_absolutelyContinuous d hU p c P μ τ q hbar).2.2 k
theorem codeLaw_whole_image_test (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) (p : D → X) (c : D → ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) (μ : Measure Y) (ω : TupleType → ℝ≥0∞)
    (q : PathCostSpace Y D → ℝ≥0∞)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c (tupleReference ω)).withDensity q)
    (ν : Measure X) [SFinite ν]
    (hfree : ∀ᵐ x ∂ν, x ∈ d.dust ∧
      ∀ i, volume {t : UnitAddCircle | (t, x) ∈ d.levels i} = 0)
    (hres : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ν (residualImage d.dust Γ.val) = 0) :
    ∫⁻ x, codeHitProbability d P x ∂ν = 0 :=
  lintegral_codeHitProbability_zero d hB hH P ω
    (codeLaw_components_absolutelyContinuous d hU p c P μ (tupleReference ω) q hbar).2.2
    ν hfree hres
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodeBarycenterDensities ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
private theorem withDensity_map_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {q : B → ℝ≥0∞} (hq : Measurable q) :
    (μ.map f).withDensity q = (μ.withDensity (q ∘ f)).map f := by
  ext E hE
  rw [withDensity_apply q hE, Measure.restrict_map hf hE,
    lintegral_map hq hf, Measure.map_apply hf hE,
    withDensity_apply (q ∘ f) (hf hE)]
  rfl
variable {Y D : Type*} [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D]
theorem withDensity_sumCostMeasures (μ : Measure Y) (a : Measure D) (τ : Measure LevelTuple)
    (q : PathCostSpace Y D → ℝ≥0∞) (hq : Measurable q) :
    (sumCostMeasures μ a τ).withDensity q =
      sumCostMeasures (μ.withDensity (q ∘ costPhysical))
        (a.withDensity (q ∘ costAtomic)) (τ.withDensity (q ∘ costTuple)) := by
  simp only [sumCostMeasures, withDensity_add_measure,
    withDensity_map_comp _ measurable_costPhysical hq,
    withDensity_map_comp _ measurable_costAtomic hq,
    withDensity_map_comp _ measurable_costTuple hq]
theorem sumCostMeasures_injective {μ μ' : Measure Y} {a a' : Measure D}
    {τ τ' : Measure LevelTuple} (h : sumCostMeasures μ a τ = sumCostMeasures μ' a' τ') :
    μ = μ' ∧ a = a' ∧ τ = τ' := by
  refine ⟨?_, ?_, ?_⟩
  · ext E hE
    have he := congrArg (fun ν : Measure (PathCostSpace Y D) => ν (costPhysical '' E)) h
    simpa only [sumCostMeasures_physical _ _ _ hE] using he
  · ext E hE
    have he := congrArg (fun ν : Measure (PathCostSpace Y D) => ν (costAtomic '' E)) h
    simpa only [sumCostMeasures_atomic _ _ _ hE] using he
  · ext E hE
    have he := congrArg (fun ν : Measure (PathCostSpace Y D) => ν (costTuple '' E)) h
    simpa only [sumCostMeasures_tuple _ _ _ hE] using he
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
  [SecondCountableTopology X] [Countable D]
theorem codeLaw_component_densities (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (p : D → X) (c : D → ℝ≥0∞) (P : ProbabilityMeasure (BasePathCode d))
    (μ : Measure Y) (τ : Measure LevelTuple) (q : PathCostSpace Y D → ℝ≥0∞)
    (hq : Measurable q)
    (hbar : meanCodeCost d p c P = (pathCostReference μ c τ).withDensity q) :
    meanCodeOccupation d P = μ.withDensity (q ∘ costPhysical) ∧
      meanCodeAtomic d p c P = (atomicReference c).withDensity (q ∘ costAtomic) ∧
      meanCodeTuple d P = τ.withDensity (q ∘ costTuple) := by
  rw [meanCodeCost_eq d hU p c P] at hbar
  change sumCostMeasures (meanCodeOccupation d P) (meanCodeAtomic d p c P)
    (meanCodeTuple d P) = (sumCostMeasures μ (atomicReference c) τ).withDensity q at hbar
  rw [withDensity_sumCostMeasures μ (atomicReference c) τ q hq] at hbar
  exact sumCostMeasures_injective hbar
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(PathTime, X)]
  [BorelSpace C(PathTime, X)] [MeasurableSpace C(PathTime, Y)]
  [BorelSpace C(PathTime, Y)] [SecondCountableTopology X] [Countable D] in
theorem codeReference_component_energies (μ : Measure Y) (c : D → ℝ≥0∞)
    (τ : Measure LevelTuple) (q : PathCostSpace Y D → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ y, q (costPhysical y) ^ 2 ∂μ) ≤ ∫⁻ z, q z ^ 2 ∂pathCostReference μ c τ ∧
      (∫⁻ t, q (costTuple t) ^ 2 ∂τ) ≤ ∫⁻ z, q z ^ 2 ∂pathCostReference μ c τ := by
  rw [squareIntegral_pathCostReference μ c τ q hq]
  exact ⟨le_add_of_le_left le_self_add, le_add_self⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CostPerturbation ===
section
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public def squareIntegralNorm {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ)
theorem squareIntegralNorm_add_le {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {f g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    squareIntegralNorm μ (f + g) ≤ squareIntegralNorm μ f + squareIntegralNorm μ g := by
  simpa only [squareIntegralNorm, ENNReal.rpow_two] using
    ENNReal.lintegral_Lp_add_le (μ := μ) (p := (2 : ℝ)) hf.aemeasurable hg.aemeasurable
      (by norm_num)
theorem squareIntegralNorm_const {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (δ : ℝ≥0∞) :
    squareIntegralNorm μ (fun _ => δ) = δ * (μ univ) ^ (1 / 2 : ℝ) := by
  rw [squareIntegralNorm, lintegral_const,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have he : (δ ^ 2) ^ (1 / 2 : ℝ) = δ := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [he]
theorem countingSquareNorm_mul {D : Type*} (δ : ℝ≥0∞) (c : D → ℝ≥0∞) :
    countingSquareNorm (fun s => δ * c s) = δ * countingSquareNorm c := by
  simp only [countingSquareNorm, mul_pow]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have he : (δ ^ 2) ^ (1 / 2 : ℝ) = δ := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [he]
variable {Y D : Type*} [MetricSpace Y] [TopologicalSpace D]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace D] [BorelSpace D]
public def perturbedPhysicalDensity (h : PathCostSpace Y D → ℝ≥0∞) (δ : ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  h (costPhysical y) + δ
public def perturbedAtomicToll (h : PathCostSpace Y D → ℝ≥0∞) (c : D → ℝ≥0∞)
    (δ : ℝ≥0∞) (s : D) : ℝ≥0∞ := c s * h (costAtomic s) + δ * c s
theorem perturbedPhysicalDensity_norm (μ : Measure Y) (c : D → ℝ≥0∞)
    (τ : Measure LevelTuple) {h : PathCostSpace Y D → ℝ≥0∞} (hh : Measurable h)
    (δ : ℝ≥0∞) :
    squareIntegralNorm μ (perturbedPhysicalDensity h δ) ≤
      squareIntegralNorm (pathCostReference μ c τ) h + δ * (μ univ) ^ (1 / 2 : ℝ) := by
  have hs := squareIntegralNorm_add_le μ (hh.comp measurable_costPhysical)
    (measurable_const (a := δ))
  rw [squareIntegralNorm_const] at hs
  apply hs.trans
  apply add_le_add _ le_rfl
  exact ENNReal.rpow_le_rpow (codeReference_component_energies μ c τ h hh).1 (by norm_num)
variable [Countable D]
theorem perturbedAtomicToll_norm (μ : Measure Y) (c : D → ℝ≥0∞)
    (τ : Measure LevelTuple) {h : PathCostSpace Y D → ℝ≥0∞} (hh : Measurable h)
    (δ : ℝ≥0∞) :
    countingSquareNorm (perturbedAtomicToll h c δ) ≤
      squareIntegralNorm (pathCostReference μ c τ) h + δ * countingSquareNorm c := by
  have hs := countingSquareNorm_add_le (fun s => c s * h (costAtomic s)) (fun s => δ * c s)
  rw [countingSquareNorm_mul] at hs
  apply hs.trans
  apply add_le_add _ le_rfl
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [squareIntegral_pathCostReference μ c τ h hh]
  exact le_trans le_add_self le_self_add
theorem exists_small_positive_perturbation (μ : Measure Y) [IsFiniteMeasure μ]
    (c : D → ℝ≥0∞) (hc : (∑' s, c s ^ 2) < ∞)
    (τ : Measure LevelTuple) {h : PathCostSpace Y D → ℝ≥0∞} (hh : Measurable h)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      squareIntegralNorm μ (perturbedPhysicalDensity h δ) +
        countingSquareNorm (perturbedAtomicToll h c δ) ≤
      2 * squareIntegralNorm (pathCostReference μ c τ) h + ε := by
  let K : ℝ≥0∞ := (μ univ) ^ (1 / 2 : ℝ) + countingSquareNorm c
  have hK : K ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ),
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc.ne⟩
  obtain ⟨δ, hδ, hsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt hK hε.ne'
  refine ⟨δ, hδ, ?_⟩
  have he := add_le_add (perturbedPhysicalDensity_norm μ c τ hh (δ : ℝ≥0∞))
    (perturbedAtomicToll_norm μ c τ hh (δ : ℝ≥0∞))
  calc
    _ ≤ (squareIntegralNorm (pathCostReference μ c τ) h + δ * (μ univ) ^ (1 / 2 : ℝ)) +
        (squareIntegralNorm (pathCostReference μ c τ) h + δ * countingSquareNorm c) := he
    _ = 2 * squareIntegralNorm (pathCostReference μ c τ) h + δ * K := by
      dsimp [K]
      rw [mul_add, two_mul]
      ac_rfl
    _ ≤ _ := add_le_add le_rfl hsmall.le
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
omit [Countable D] in
theorem perturbed_cost_ge_one (d : PathCodeData X Y) (p : D → X) (c : D → ℝ≥0∞)
    (ν : Measure X) (Γ : BasePathCode d) (h : PathCostSpace Y D → ℝ≥0∞) (hh : Measurable h)
    (hΓ : EndpointCode d ν (tupleInfiniteExclusions (h ∘ costTuple)) Γ.val)
    (hadm : CostAdmissible d p c ν h) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    1 ≤ physicalAtomicCost d p Γ (perturbedPhysicalDensity h δ) (perturbedAtomicToll h c δ) := by
  exact physicalAtomicCost_ge_one d p c ν Γ h hh hΓ hadm _ _ hδ
    (fun _ => le_self_add) (fun _ => le_self_add) (fun _ => le_add_self)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.EuclideanPlaneCoordinates ===
section
open Set MeasureTheory
noncomputable section
namespace CircleDomainRigidity
public abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)
public def euclideanPlaneCoordinates : EuclideanPlane ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
@[simp] theorem euclideanPlaneCoordinates_apply (x : EuclideanPlane) :
    euclideanPlaneCoordinates x = (x 0, x 1) := rfl
@[simp] theorem euclideanPlaneCoordinates_single_zero :
    euclideanPlaneCoordinates (EuclideanSpace.single 0 1) = (1, 0) := by
  simp [euclideanPlaneCoordinates_apply]
@[simp] theorem euclideanPlaneCoordinates_single_one :
    euclideanPlaneCoordinates (EuclideanSpace.single 1 1) = (0, 1) := by
  simp [euclideanPlaneCoordinates_apply]
theorem euclideanPlaneCoordinates_measurePreserving :
    MeasurePreserving euclideanPlaneCoordinates volume volume := by
  change MeasurePreserving ((MeasurableEquiv.finTwoArrow :
    (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ)) ∘ WithLp.ofLp) volume volume
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
theorem euclideanPlaneCoordinates_symm_measurePreserving :
    MeasurePreserving euclideanPlaneCoordinates.symm volume volume := by
  exact euclideanPlaneCoordinates_measurePreserving.symm
    euclideanPlaneCoordinates.toHomeomorph.toMeasurableEquiv
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RealGradientTransport ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem euclideanPlaneCoordinates_symm_axis (i : Fin 2) :
    euclideanPlaneCoordinates.symm (if i = 0 then (1, 0) else (0, 1)) =
      EuclideanSpace.single i 1 := by
  apply euclideanPlaneCoordinates.injective
  fin_cases i <;> simp
theorem real_chart_partial_derivative {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {w : EuclideanPlane → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (euclideanPlaneCoordinates ⁻¹' D))
    {p : ℝ × ℝ} (hp : p ∈ D) (i : Fin 2) :
    (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p) (if i = 0 then (1, 0) else (0, 1)) =
      (fderiv ℝ w (euclideanPlaneCoordinates.symm p)) (EuclideanSpace.single i 1) := by
  have hΩ : IsOpen (euclideanPlaneCoordinates ⁻¹' D) :=
    hD.preimage euclideanPlaneCoordinates.continuous
  have hx : euclideanPlaneCoordinates.symm p ∈ euclideanPlaneCoordinates ⁻¹' D := by
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp
  have hd : DifferentiableAt ℝ w (euclideanPlaneCoordinates.symm p) :=
    (hw.differentiableOn (by simp) _ hx).differentiableAt (hΩ.mem_nhds hx)
  rw [fderiv_comp p hd euclideanPlaneCoordinates.symm.differentiableAt,
    euclideanPlaneCoordinates.symm.fderiv]
  change (fderiv ℝ w (euclideanPlaneCoordinates.symm p))
    (euclideanPlaneCoordinates.symm (if i = 0 then (1, 0) else (0, 1))) = _
  rw [euclideanPlaneCoordinates_symm_axis]
theorem real_chart_gradient_memLp {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {w : EuclideanPlane → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (euclideanPlaneCoordinates ⁻¹' D))
    (henergy : ∀i : Fin 2, MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D))) :
    MemLp (FiniteTransfer.planarGradient (w ∘ euclideanPlaneCoordinates.symm))
      2 (volume.restrict D) := by
  have hmp : MeasurePreserving euclideanPlaneCoordinates.symm (volume.restrict D)
      (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) := by
    convert euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage
      (hD.preimage euclideanPlaneCoordinates.continuous).measurableSet using 1
    congr 1
  have hi (i : Fin 2) : MemLp
      (fun p => (fderiv ℝ w (euclideanPlaneCoordinates.symm p)) (EuclideanSpace.single i 1))
      2 (volume.restrict D) := (henergy i).comp_measurePreserving hmp
  have hj (i : Fin 2) : MemLp
      (fun p => (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p)
        (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict D) := by
    apply (hi i).ae_eq
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    exact (real_chart_partial_derivative hD hw hp i).symm
  apply memLp_prod_iff.mpr
  exact ⟨hj 0, hj 1⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocallyFiniteL2Sum ===
section
open Set Filter MeasureTheory Function
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem finiteSupport_hasSum_finsum {ι : Type*} (f : ι → ℝ)
    (hf : HasFiniteSupport f) : HasSum f (∑ᶠ i, f i) := by
  rw [← show (∑' i, f i) = ∑ᶠ i, f i from tsum_eq_finsum hf]
  exact (summable_of_hasFiniteSupport hf).hasSum
theorem aestronglyMeasurable_finsum_of_pointFinite
    {ι : Type*} [Countable ι] (μ : Measure EuclideanPlane)
    (f : ι → EuclideanPlane → ℝ) (hf : ∀i, AEStronglyMeasurable (f i) μ)
    (hfin : ∀x, HasFiniteSupport (fun i => f i x)) :
    AEStronglyMeasurable (fun x => ∑ᶠ i, f i x) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun s x => ∑ i ∈ s, f i x)
  · intro s
    exact Finset.aestronglyMeasurable_fun_sum s (fun i _ => hf i)
  · exact Eventually.of_forall fun x => finiteSupport_hasSum_finsum _ (hfin x)
theorem eLpNorm_finsum_le_tsum_of_pointFinite
    {ι : Type*} [Countable ι] (μ : Measure EuclideanPlane)
    (f : ι → EuclideanPlane → ℝ) (hf : ∀i, AEStronglyMeasurable (f i) μ)
    (hfin : ∀x, HasFiniteSupport (fun i => f i x)) :
    eLpNorm (fun x => ∑ᶠ i, f i x) 2 μ ≤ ∑' i, eLpNorm (f i) 2 μ := by
  apply Lp.eLpNorm_le_of_ae_tendsto
    (u := (atTop : Filter (Finset ι)))
    (f := fun s x => ∑ i ∈ s, f i x)
  · apply Eventually.of_forall
    intro s
    have h := eLpNorm_sum_le (f := f) (s := s) (μ := μ) (fun i _ => hf i) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have he : (fun x => ∑ i ∈ s, f i x) = ∑i ∈ s, f i := by
      ext x
      simp only [Finset.sum_apply]
    rw [he]
    exact h.trans (ENNReal.sum_le_tsum s)
  · intro s
    exact Finset.aestronglyMeasurable_fun_sum s (fun i _ => hf i)
  · exact Eventually.of_forall fun x => finiteSupport_hasSum_finsum _ (hfin x)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSmoothPartition ===
section
open Set Function Filter TopologicalSpace
open scoped Topology Manifold
noncomputable section
namespace CircleDomainRigidity
public structure OpenPlanePartition (Ω : Opens EuclideanPlane) (ι : Type*) where
  weight : ι → EuclideanPlane → ℝ
  smooth : ∀i, ContDiff ℝ (⊤ : ℕ∞) (weight i)
  compact : ∀i, HasCompactSupport (weight i)
  inside : ∀i, tsupport (weight i) ⊆ Ω
  locallyFinite : LocallyFinite (fun i => Subtype.val ⁻¹' Function.support (weight i) :
    ι → Set Ω)
  nonneg : ∀i x, 0 ≤ weight i x
  sum_one : ∀x : Ω, ∑ᶠ i, weight i x = 1
theorem exists_openPlanePartition
    (Ω : Opens EuclideanPlane) (U : Ω → Set Ω) (hU : ∀x, U x ∈ 𝓝 x) :
    ∃ (ι : Type) (_ : Countable ι) (ρ : OpenPlanePartition Ω ι) (c : ι → Ω),
      ∀i, tsupport (ρ.weight i) ⊆ Subtype.val '' U (c i) := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate
    (𝓘(ℝ, EuclideanPlane)) (M := Ω) isClosed_univ (fun x _ => hU x)
  let : Encodable ι := b.locallyFinite.encodable (fun i => (b i).nonempty_support)
  let ρ := b.toSmoothPartitionOfUnity
  have hc (i : ι) : HasCompactSupport (ρ i) :=
    (b i).hasCompactSupport.of_isClosed_subset isClosed_closure
      (closure_mono (b.support_toSmoothPartitionOfUnity_subset i))
  let ψ : ι → EuclideanPlane → ℝ := fun i => Subtype.val.extend (ρ i) 0
  have hon (i : ι) (x : Ω) : ψ i x = ρ i x :=
    congrFun (Function.extend_comp Subtype.val_injective (ρ i) 0) x
  have hsub (i : ι) : tsupport (ψ i) ⊆ Subtype.val '' U (b.c i) := by
    apply ((hc i).tsupport_extend_zero_subset continuous_subtype_val).trans
    exact image_mono (hb.toSmoothPartitionOfUnity i)
  have hin (i : ι) : tsupport (ψ i) ⊆ Ω :=
    (hsub i).trans (image_subset_iff.mpr (fun x _ => x.property))
  have hsmooth (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := by
    apply contMDiff_iff_contDiff.mp
    exact ContMDiff.extend_zero (hc i) (ρ i).contMDiff
  have hloc : LocallyFinite (fun i => Subtype.val ⁻¹' Function.support (ψ i) :
      ι → Set Ω) := by
    have heq : (fun i => Subtype.val ⁻¹' Function.support (ψ i) : ι → Set Ω) =
        fun i => Function.support (ρ i) := by
      funext i
      ext x
      simp only [mem_preimage, Function.mem_support, hon]
    rw [heq]
    exact ρ.locallyFinite
  have hn (i : ι) (x : EuclideanPlane) : 0 ≤ ψ i x := by
    by_cases hx : x ∈ Ω
    · rw [show x = ((⟨x, hx⟩ : Ω) : EuclideanPlane) from rfl, hon]
      exact ρ.nonneg i _
    · have hz : ψ i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hin i h))
      rw [hz]
  refine ⟨ι, inferInstance, ⟨ψ, hsmooth,
    fun i => (hc i).extend_zero continuous_subtype_val, hin, hloc, hn, ?_⟩, b.c, hsub⟩
  intro x
  simp only [hon]
  exact ρ.sum_eq_one (mem_univ x)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PositiveMollification ===
section
open Set MeasureTheory Metric
open scoped Convolution
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
theorem normed_convolution_mem_Icc
    (β : ContDiffBump (0 : E)) {u : E → ℝ} (hu : AEStronglyMeasurable u μ)
    {x : E} {a b : ℝ} (hb : ∀y ∈ ball x β.rOut, u y ∈ Icc a b) :
    ((β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x) ∈ Icc a b := by
  have hab : a ≤ b := (hb x (mem_ball_self β.rOut_pos)).1.trans
    (hb x (mem_ball_self β.rOut_pos)).2
  have hr : 0 ≤ (b - a) / 2 := by linarith
  have hdist : ∀y ∈ ball x β.rOut, dist (u y) ((a + b) / 2) ≤ (b - a) / 2 := by
    intro y hy
    obtain ⟨hya, hyb⟩ := hb y hy
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have h := dist_convolution_le hr (β.support_normed_eq.subset)
    β.nonneg_normed β.integral_normed hu hdist
  rw [Real.dist_eq, abs_le] at h
  constructor <;> linarith [h.1, h.2]
theorem normed_convolution_eq_of_constant
    [HasContDiffBump E] (β : ContDiffBump (0 : E)) {u : E → ℝ} {x : E} {c : ℝ}
    (hc : ∀y ∈ ball x β.rOut, u y = c) :
    ((β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x) = c := by
  rw [β.normed_convolution_eq_right (fun y hy => (hc y hy).trans
    (hc x (mem_ball_self β.rOut_pos)).symm)]
  exact hc x (mem_ball_self β.rOut_pos)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.KLS.Sobolev.WholeSpace ===
section
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
public noncomputable def C_gns (d : ℕ) [NeZero d] (p : ℝ) : ℝ :=
  (MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) p : ℝ≥0)
theorem C_gns_nonneg (d : ℕ) [NeZero d] (p : ℝ) : 0 ≤ C_gns d p :=
  NNReal.coe_nonneg _
private lemma sobolev_exp_pos {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    0 < (d : ℝ) * p / ((d : ℝ) - p) := by
  apply div_pos
  · exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by linarith)
  · linarith
private lemma sobolev_exponent_relation
    {p : ℝ} (hp : 0 < p) (hpd : p < (d : ℝ)) :
    ((d : ℝ) * p / ((d : ℝ) - p))⁻¹ = p⁻¹ - (d : ℝ)⁻¹ := by
  let _ := (inferInstance : NeZero d)
  have hd : (0 : ℝ) < d := lt_trans hp hpd
  rw [inv_div, inv_sub_inv (ne_of_gt hp) (ne_of_gt hd)]
  field_simp
private lemma sobolev_exponent_nnreal_relation
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    let p_nn : ℝ≥0 := Real.toNNReal p
    let p'_nn : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p))
    (p'_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹ := by
  simp only [finrank_euclideanSpace_fin]
  rw [Real.coe_toNNReal _ (by linarith : 0 ≤ p),
    Real.coe_toNNReal _ (sobolev_exp_pos hp hpd).le]
  exact sobolev_exponent_relation (by linarith) hpd
theorem sobolev_smooth {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ} (hu : ContDiff ℝ 1 u) (hu_cpt : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (C_gns d p) *
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
  set p_nn : ℝ≥0 := Real.toNNReal p with hp_nn_def
  set p'_nn : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p)) with hp'_nn_def
  have hp_nn_ge : (1 : ℝ≥0) ≤ p_nn := by
    rwa [← Real.toNNReal_one, Real.toNNReal_le_toNNReal_iff (by linarith)]
  have hd_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d
  have hrel : (p'_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹ :=
    sobolev_exponent_nnreal_relation hp hpd
  have hmain := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
    (F := ℝ) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hu hu_cpt hp_nn_ge hd_pos hrel
  have hp_real : (p_nn : ℝ) = p := Real.coe_toNNReal p (by linarith)
  have hp_conv : (p_nn : ℝ≥0∞) = ENNReal.ofReal p := by
    simp [p_nn, ENNReal.ofReal, Real.toNNReal]
  have hp'_conv : (p'_nn : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) := by
    simp [p'_nn, ENNReal.ofReal, Real.toNNReal]
  rw [hp_conv, hp'_conv, hp_real] at hmain
  calc
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume
      ≤ ↑(MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := hmain
    _ = ENNReal.ofReal (C_gns d p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
        congr 1
        simp only [C_gns]
        exact (ENNReal.ofReal_coe_nnreal).symm
omit [NeZero d] in
private theorem norm_fderiv_eq_norm_partials
    {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {x : (EuclideanSpace ℝ (Fin d))} :
    ‖fderiv ℝ f x‖ =
    ‖WithLp.toLp 2
      (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
  let v : (EuclideanSpace ℝ (Fin d)) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)
  have hv :
      v = WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    have hv_map : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v = fderiv ℝ f x := by
      simp [v]
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i := by
        simp
  calc
    ‖fderiv ℝ f x‖ = ‖v‖ := by
      simp [v]
    _ = ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
          rw [hv]
omit [NeZero d] in
private theorem aestronglyMeasurable_euclidean_of_components
    {G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hG_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume) :
    AEStronglyMeasurable G volume := by
  have h_ofLp : AEMeasurable (fun x => (WithLp.ofLp (G x) : Fin d → ℝ)) volume := by
    rw [aemeasurable_pi_iff]
    intro i
    simpa using (hG_comp i).aemeasurable
  have h_ofLp_aesm :
      AEStronglyMeasurable (fun x => (WithLp.ofLp (G x) : Fin d → ℝ)) volume :=
    h_ofLp.aestronglyMeasurable
  have h_toLp_cont : Continuous (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by
    simpa using (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  exact h_toLp_cont.comp_aestronglyMeasurable h_ofLp_aesm
omit [NeZero d] in
private theorem tendstoInMeasure_of_eLpNorm_tendsto
    {q : ℝ≥0∞} (hq : q ≠ 0) {f : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (_hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (_hg : AEStronglyMeasurable g volume)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) q volume) atTop (nhds 0)) :
    TendstoInMeasure volume f atTop g :=
  tendstoInMeasure_of_tendsto_eLpNorm hq _hf _hg h
omit [NeZero d] in
private theorem partialDiff_aestronglyMeasurable
    {φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume)
    (i : Fin d) (n : ℕ) :
    AEStronglyMeasurable
      (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i) volume := by
  have hcomp_cont :
      Continuous (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) := by
    exact ((hφ_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  exact hcomp_cont.aestronglyMeasurable.sub (hG_comp_aesm i)
omit [NeZero d] in
private theorem partialDiff_sum_tendsto_zero
    {p : ℝ} {φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hφ_grad : ∀ i : Fin d, Tendsto
      (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
        (ENNReal.ofReal p) volume) atTop (nhds 0)) :
    Tendsto
      (fun n => ∑ i : Fin d,
        eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  have hpi :
      Tendsto
        (fun n : ℕ => fun i : Fin d =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
            (ENNReal.ofReal p) volume)
        atTop (nhds (0 : Fin d → ℝ≥0∞)) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa using hφ_grad i
  simpa [Function.comp_def] using
    ((continuous_finsetSum Finset.univ fun i _ => continuous_apply i).tendsto
      (0 : Fin d → ℝ≥0∞)).comp hpi
omit [NeZero d] in
private theorem gradVec_eLpNorm_le_sum
    {p : ℝ} {φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hp : 1 ≤ p)
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume)
    (n : ℕ) :
    eLpNorm
      (fun x =>
        WithLp.toLp 2 (fun i => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) - G x)
      (ENNReal.ofReal p) volume
      ≤
    ∑ i : Fin d,
      eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
        (ENNReal.ofReal p) volume := by
  let δ : Fin d → (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun i x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i
  have hδ_aesm : ∀ i : Fin d, AEStronglyMeasurable (δ i) volume := by
    intro i
    simpa [δ] using partialDiff_aestronglyMeasurable hφ_smooth hG_comp_aesm i n
  have hδnorm_eq :
      ∀ i : Fin d,
        eLpNorm (fun x => ‖δ i x‖) (ENNReal.ofReal p) volume =
          eLpNorm (δ i) (ENNReal.ofReal p) volume := by
    intro i
    simpa using (eLpNorm_norm (f := δ i) (p := ENNReal.ofReal p) (μ := volume))
  have hPointwise :
      ∀ᵐ x ∂volume,
        ‖WithLp.toLp 2 (fun i => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) - G x‖ ≤
          ∑ i : Fin d, ‖δ i x‖ := by
    filter_upwards with x
    have hsplit :
        WithLp.toLp 2 (fun i => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) - G x
          =
        ∑ i : Fin d,
          EuclideanSpace.single i (δ i x) := by
      ext i
      simp [δ, Finset.sum_apply]
    calc
      ‖WithLp.toLp 2 (fun i => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) - G x‖
          =
        ‖∑ i : Fin d, EuclideanSpace.single i (δ i x)‖ := by
          rw [hsplit]
      _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (δ i x)‖ := by
          exact norm_sum_le _ _
      _ = ∑ i : Fin d, ‖δ i x‖ := by
          simp
  calc
    eLpNorm
        (fun x =>
          WithLp.toLp 2 (fun i => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1)) - G x)
        (ENNReal.ofReal p) volume
        ≤
      eLpNorm
        (fun x => ∑ i : Fin d, ‖δ i x‖)
        (ENNReal.ofReal p) volume := by
          exact eLpNorm_mono_ae_real hPointwise
    _ ≤ ∑ i : Fin d,
          eLpNorm (fun x => ‖δ i x‖) (ENNReal.ofReal p) volume := by
        have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
          rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
        have hsum : (fun x => ∑ i : Fin d, ‖δ i x‖) =
            ∑ i : Fin d, (fun x => ‖δ i x‖) := by
          funext point
          simp only [Finset.sum_apply]
        rw [hsum]
        exact eLpNorm_sum_le (fun i _ => (hδ_aesm i).norm) hp_enn
    _ = ∑ i : Fin d,
          eLpNorm (δ i) (ENNReal.ofReal p) volume := by
        congr 1
        ext i
        exact hδnorm_eq i
    _ = _ := rfl
theorem sobolev_of_approx {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hu_aesm : AEStronglyMeasurable u volume)
    (hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume)
    (φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφ_cpt : ∀ n, HasCompactSupport (φ n))
    (hφ_fun : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
      atTop (nhds 0))
    (hφ_grad : ∀ i : Fin d, Tendsto (fun n => eLpNorm
      (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
      (ENNReal.ofReal p) volume) atTop (nhds 0)) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (C_gns d p) *
      eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p) volume := by
  set p_star := ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) with hp_star_def
  set p_enn := ENNReal.ofReal p with hp_enn_def
  set C := ENNReal.ofReal (C_gns d p) with hC_def
  have hGNS : ∀ n,
      eLpNorm (φ n) p_star volume ≤
      C * eLpNorm (fderiv ℝ (φ n)) p_enn volume :=
    fun n => sobolev_smooth hp hpd ((hφ_smooth n).of_le (by norm_cast)) (hφ_cpt n)
  have hφ_aesm : ∀ n, AEStronglyMeasurable (φ n) volume :=
    fun n => (hφ_smooth n).continuous.aestronglyMeasurable
  have hp_ne : p_enn ≠ 0 := by
    simp [p_enn]
    linarith
  have hp_one_enn : (1 : ℝ≥0∞) ≤ p_enn := by
    rw [hp_enn_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hTIM : TendstoInMeasure volume φ atTop u :=
    tendstoInMeasure_of_eLpNorm_tendsto hp_ne hφ_aesm hu_aesm hφ_fun
  obtain ⟨σ, hσ_mono, hσ_ae⟩ := hTIM.exists_seq_tendsto_ae
  have hFatou : eLpNorm u p_star volume ≤
      atTop.liminf (fun n => eLpNorm (φ (σ n)) p_star volume) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => hφ_aesm (σ n)) u hσ_ae
  let gradVec : ℕ → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun n x =>
    WithLp.toLp 2 (fun i => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1))
  have hBridge : ∀ n, (fun x => ‖fderiv ℝ (φ n) x‖) =ᵐ[volume]
      (fun x => ‖gradVec n x‖) := by
    intro n
    filter_upwards with x
    exact norm_fderiv_eq_norm_partials
  have hGNS' : ∀ n,
      eLpNorm (φ n) p_star volume ≤
      C * eLpNorm (fun x => ‖gradVec n x‖) p_enn volume := by
    intro n
    calc
      eLpNorm (φ n) p_star volume
        ≤ C * eLpNorm (fderiv ℝ (φ n)) p_enn volume := hGNS n
      _ = C * eLpNorm (fun x => ‖gradVec n x‖) p_enn volume := by
          congr 1
          rw [← eLpNorm_norm (fderiv ℝ (φ n))]
          exact eLpNorm_congr_ae (hBridge n)
  have hGradDiffTendstoZero : Tendsto
      (fun n => eLpNorm (fun x => gradVec n x - G x) p_enn volume) atTop (nhds 0) := by
    have hNormCompTendsto :=
      partialDiff_sum_tendsto_zero (p := p) (φ := φ) (G := G) hφ_grad
    have hBound :
        ∀ᶠ n in atTop,
          eLpNorm (fun x => gradVec n x - G x) p_enn volume ≤
            ∑ i : Fin d,
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
                p_enn volume := by
      apply Eventually.of_forall
      intro n
      simpa [gradVec, hp_enn_def] using
        gradVec_eLpNorm_le_sum (p := p) (φ := φ) (G := G) hp hφ_smooth hG_comp_aesm n
    have hZeroLE :
        ∀ᶠ n in atTop, (0 : ℝ≥0∞) ≤ eLpNorm (fun x => gradVec n x - G x) p_enn volume :=
      Eventually.of_forall fun _ => zero_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0) from tendsto_const_nhds)
      hNormCompTendsto
      hZeroLE
      hBound
  have hBound : atTop.liminf (fun n => eLpNorm (φ (σ n)) p_star volume) ≤
      C * eLpNorm (fun x => ‖G x‖) p_enn volume := by
    have hC_ne_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hGnorm_aesm : AEStronglyMeasurable (fun x => ‖G x‖) volume := by
      exact (aestronglyMeasurable_euclidean_of_components hG_comp_aesm).norm
    have hGradNormUpper :
        ∀ᶠ n in atTop,
          eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume ≤
            eLpNorm (fun x => ‖G x‖) p_enn volume +
              eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume := by
      apply Eventually.of_forall
      intro n
      have hGradNormAesm :
          AEStronglyMeasurable (fun x => ‖gradVec (σ n) x‖ - ‖G x‖) volume := by
        have hGradVecCont : Continuous (gradVec (σ n)) := by
          have h_toLp_cont : Continuous (fun x : Fin d → ℝ => WithLp.toLp 2 x) := by
            simpa using (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
          refine h_toLp_cont.comp ?_
          rw [continuous_pi_iff]
          intro i
          exact ((hφ_smooth (σ n)).continuous_fderiv (by simp)).clm_apply continuous_const
        have hGradVecAesm : AEStronglyMeasurable (gradVec (σ n)) volume :=
          hGradVecCont.aestronglyMeasurable
        exact hGradVecAesm.norm.sub hGnorm_aesm
      have hNormDiff :
          eLpNorm (fun x => ‖gradVec (σ n) x‖ - ‖G x‖) p_enn volume ≤
            eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume := by
        calc
          eLpNorm (fun x => ‖gradVec (σ n) x‖ - ‖G x‖) p_enn volume
              = eLpNorm (fun x => |‖gradVec (σ n) x‖ - ‖G x‖|) p_enn volume := by
                  simpa [Real.norm_eq_abs] using
                    (eLpNorm_norm
                      (f := fun x => ‖gradVec (σ n) x‖ - ‖G x‖)
                      (p := p_enn) (μ := volume)).symm
          _ ≤ eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume := by
                refine eLpNorm_mono_ae ?_
                filter_upwards with x
                simpa [Real.norm_eq_abs] using
                  (abs_norm_sub_norm_le (gradVec (σ n) x) (G x))
      calc
        eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume
            = eLpNorm (fun x => (‖gradVec (σ n) x‖ - ‖G x‖) + ‖G x‖) p_enn volume := by
                congr 1
                ext x
                ring
        _ ≤ eLpNorm (fun x => ‖gradVec (σ n) x‖ - ‖G x‖) p_enn volume +
              eLpNorm (fun x => ‖G x‖) p_enn volume := by
                exact eLpNorm_add_le hGradNormAesm hGnorm_aesm hp_one_enn
        _ ≤ eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume +
              eLpNorm (fun x => ‖G x‖) p_enn volume := by
                exact add_le_add hNormDiff le_rfl
        _ = eLpNorm (fun x => ‖G x‖) p_enn volume +
              eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume := by
                rw [add_comm]
    have hGradBound :
        atTop.liminf (fun n => C * eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume) ≤
          C * eLpNorm (fun x => ‖G x‖) p_enn volume := by
      have hDiffZeroSubseq :
          Tendsto
            (fun n => C * eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume)
            atTop (nhds 0) := by
          simpa using
            (ENNReal.Tendsto.const_mul
              (hGradDiffTendstoZero.comp hσ_mono.tendsto_atTop)
              (Or.inr hC_ne_top))
      have hu_grad :
          atTop.IsBoundedUnder (· ≥ ·)
            (fun n => C * eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume) :=
        isBoundedUnder_of_eventually_ge (a := 0) <| Eventually.of_forall fun _ => by simp
      have hv_rhs :
          atTop.IsCoboundedUnder (· ≥ ·)
            (fun n =>
              C * eLpNorm (fun x => ‖G x‖) p_enn volume +
                C * eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume) :=
        isCoboundedUnder_ge_of_eventually_le atTop <|
          Eventually.of_forall fun _ => le_top
      calc
        atTop.liminf (fun n => C * eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume)
            ≤ atTop.liminf
                (fun n =>
                  C * eLpNorm (fun x => ‖G x‖) p_enn volume +
                    C * eLpNorm (fun x => gradVec (σ n) x - G x) p_enn volume) := by
                  exact Filter.liminf_le_liminf
                    (hGradNormUpper.mono fun n hn => by
                      simpa [mul_add, add_comm, add_left_comm, add_assoc] using
                        mul_le_mul_right hn C)
                    hu_grad hv_rhs
        _ = atTop.liminf (fun _ : ℕ => C * eLpNorm (fun x => ‖G x‖) p_enn volume) := by
              simpa only [Pi.add_def] using
                ENNReal.liminf_add_of_right_tendsto_zero hDiffZeroSubseq
                  (fun _ : ℕ => C * eLpNorm (fun x => ‖G x‖) p_enn volume)
        _ = C * eLpNorm (fun x => ‖G x‖) p_enn volume := by
              simp
    have hu_phi :
        atTop.IsBoundedUnder (· ≥ ·) (fun n => eLpNorm (φ (σ n)) p_star volume) :=
      isBoundedUnder_of_eventually_ge (a := 0) <| Eventually.of_forall fun _ => by simp
    have hv_grad :
        atTop.IsCoboundedUnder (· ≥ ·)
          (fun n => C * eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume) :=
      isCoboundedUnder_ge_of_eventually_le atTop <|
        Eventually.of_forall fun _ => le_top
    calc
      atTop.liminf (fun n => eLpNorm (φ (σ n)) p_star volume)
          ≤ atTop.liminf (fun n => C * eLpNorm (fun x => ‖gradVec (σ n) x‖) p_enn volume) := by
            exact Filter.liminf_le_liminf
              (Eventually.of_forall fun n => hGNS' (σ n))
              hu_phi hv_grad
      _ ≤ C * eLpNorm (fun x => ‖G x‖) p_enn volume := hGradBound
  exact le_trans hFatou hBound
end DeGiorgi
end
end


-- === MOD: OAI.Analysis.KLS.Sobolev.WeakDerivatives ===
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
public def HasWeakPartialDeriv (i : Fin d) (g f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : (EuclideanSpace ℝ (Fin d)) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x
public abbrev HasWeakPartialDeriv' (i : Fin d) (g f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  HasWeakPartialDeriv (d := d) i g f Ω
public def HasWeakGrad (G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) f Ω
public def HasWeakDiv (g : (EuclideanSpace ℝ (Fin d)) → ℝ) (F : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : (EuclideanSpace ℝ (Fin d)) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, (∑ i, F x i * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      -∫ x in Ω, g x * φ x
omit [NeZero d] in
theorem HasWeakPartialDeriv.ae_eq {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {i : Fin d} {g₁ g₂ f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (h1 : HasWeakPartialDeriv i g₁ f Ω) (h2 : HasWeakPartialDeriv i g₂ f Ω)
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  suffices h : ∀ᵐ x ∂(volume.restrict Ω), (g₁ - g₂) x = 0 by
    filter_upwards [h] with x hx
    simp [sub_eq_zero] at hx
    exact hx
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hg₁.sub hg₂)
  · intro φ hφ hφ_supp hφ_tsupport
    have eq1 := h1 φ hφ hφ_supp hφ_tsupport
    have eq2 := h2 φ hφ hφ_supp hφ_tsupport
    have h_eq : ∫ x in Ω, g₁ x * φ x = ∫ x in Ω, g₂ x * φ x := by
      linarith
    have h_zero : ∀ x, x ∉ Ω → φ x • (g₁ - g₂) x = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        by_contra h
        exact hx (hφ_tsupport (subset_tsupport _ h))
      simp [hφx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · simp_rw [mul_comm (φ _)]
      linarith
    ·
      have : Integrable (fun x => φ x • g₁ x) (volume.restrict Ω) :=
        hg₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hφ_supp
      simpa [smul_eq_mul] using this
    ·
      have : Integrable (fun x => φ x • g₂ x) (volume.restrict Ω) :=
        hg₂.integrable_smul_left_of_hasCompactSupport hφ.continuous hφ_supp
      simpa [smul_eq_mul] using this
omit [NeZero d] in
theorem HasWeakPartialDeriv.of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {i : Fin d} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakPartialDeriv i (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω := by
  let _ := hΩ
  intro φ hφ hφ_supp hφ_sub
  let v := EuclideanSpace.single i (1 : ℝ)
  have h_fderiv_supp : tsupport (fun x => (fderiv ℝ φ x) v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hφ_sub
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hf_cont : Continuous f := hf_diff.continuous
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hfderiv_φ_cont : Continuous (fun x => (fderiv ℝ φ x) v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfderiv_f_cont : Continuous (fun x => (fderiv ℝ f x) v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ_fderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) v) :=
    hφ_supp.fderiv_apply (𝕜 := ℝ) v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  ·
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hfderiv_f_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left)
      ((hf_cont.mul hfderiv_φ_cont).integrable_of_hasCompactSupport hφ_fderiv_supp.mul_left)
      ((hf_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left)
      (fun x _ => hf_diff x) (fun x _ => hφ_diff x)
  ·
    intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφ_sub h)
    simp only [mul_eq_zero]
    right
    by_contra hf'
    exact this (subset_tsupport φ (mem_support.mpr hf'))
  ·
    intro x hx
    have : x ∉ tsupport (fun x => (fderiv ℝ φ x) v) := fun h => hx (h_fderiv_supp h)
    simp only [mul_eq_zero]
    right
    by_contra hf'
    exact this (subset_tsupport _ (mem_support.mpr hf'))
omit [NeZero d] in
theorem HasWeakPartialDeriv.mul_smooth {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {i : Fin d} {g f η : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hf_int : LocallyIntegrable f (volume.restrict Ω))
    (hg_int : LocallyIntegrable g (volume.restrict Ω)) :
    HasWeakPartialDeriv i
      (fun x => η x * g x + (fderiv ℝ η x) (EuclideanSpace.single i 1) * f x)
      (fun x => η x * f x) Ω := by
  let _ := hΩ
  intro φ hφ_smooth hφ_supp hφ_sub
  have hηφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => η x * φ x) := hη.mul hφ_smooth
  have hηφ_supp : HasCompactSupport (fun x => η x * φ x) := hφ_supp.mul_left
  have hηφ_tsub : tsupport (fun x => η x * φ x) ⊆ Ω :=
    (tsupport_smul_subset_right η φ).trans hφ_sub
  have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
  let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
  have fderiv_prod : ∀ x : (EuclideanSpace ℝ (Fin d)), (fderiv ℝ (fun y => η y * φ y) x) ei =
      η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei := by
    intro x
    rw [fderiv_fun_mul hη_diff.differentiableAt hφ_diff.differentiableAt]
    simp [smul_eq_mul]
  have key :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei + φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simpa [fderiv_prod, ei] using hf (fun x => η x * φ x) hηφ_smooth hηφ_supp hηφ_tsub
  have hη_deriv_cont : Continuous (fun x => (fderiv ℝ η x) ei) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
    (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
    hφ_supp.fderiv_apply (𝕜 := ℝ) ei
  have int_f_φ_dη :
      Integrable (fun x => f x * (φ x * (fderiv ℝ η x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hφ_smooth.continuous.mul hη_deriv_cont) hφ_supp.smul_right
    simpa [smul_eq_mul] using h
  have int_f_η_dφ :
      Integrable (fun x => f x * (η x * (fderiv ℝ φ x) ei)) (volume.restrict Ω) := by
    have h := hf_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul hφ_deriv_cont) hφ_deriv_supp.mul_left
    simpa [smul_eq_mul] using h
  have int_g_ηφ : Integrable (fun x => g x * (η x * φ x)) (volume.restrict Ω) := by
    have h := hg_int.integrable_smul_right_of_hasCompactSupport
      (hη.continuous.mul hφ_smooth.continuous) hηφ_supp
    simpa [smul_eq_mul] using h
  have key2 :
      ∫ x in Ω, f x * (η x * (fderiv ℝ φ x) ei) + f x * (φ x * (fderiv ℝ η x) ei) =
        -∫ x in Ω, g x * (η x * φ x) := by
    simp_rw [← mul_add] at key ⊢
    exact key
  rw [integral_add int_f_η_dφ int_f_φ_dη] at key2
  show ∫ x in Ω, η x * f x * (fderiv ℝ φ x) ei =
    -∫ x in Ω, (η x * g x + (fderiv ℝ η x) ei * f x) * φ x
  have goal_rhs_conv :
      (fun x => (η x * g x + (fderiv ℝ η x) ei * f x) * φ x) =
        (fun x => g x * (η x * φ x) + f x * (φ x * (fderiv ℝ η x) ei)) := by
    ext x
    ring
  simp_rw [goal_rhs_conv]
  rw [integral_add int_g_ηφ int_f_φ_dη, neg_add]
  have goal_lhs_conv :
      (fun x => η x * f x * (fderiv ℝ φ x) ei) =
        (fun x => f x * (η x * (fderiv ℝ φ x) ei)) := by
    ext x
    ring
  simp_rw [goal_lhs_conv]
  linarith
omit [NeZero d] in
theorem HasWeakPartialDeriv.restrict {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ' : IsOpen Ω') (h_sub : Ω' ⊆ Ω)
    {i : Fin d} {g f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : HasWeakPartialDeriv i g f Ω) :
    HasWeakPartialDeriv i g f Ω' := by
  let _ := hΩ'
  intro φ hφ_smooth hφ_compact hφ_supp
  have hφ_supp_Ω : tsupport φ ⊆ Ω := hφ_supp.trans h_sub
  have key := hf φ hφ_smooth hφ_compact hφ_supp_Ω
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun h => hx (hφ_supp h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]
    simp
  have h2 : ∀ x, x ∉ Ω' → g x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))]
  have h3 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (h_sub h))
  have h4 : ∀ x, x ∉ Ω → g x * φ x = 0 :=
    fun x hx => h2 x (fun h => hx (h_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h3,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
    key]
omit [NeZero d] in
private lemma tendsto_integral_mul_of_eLpNorm_tendsto_zero_p
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {p q : ℝ}
    (hpq : p⁻¹ + q⁻¹ = 1) (hp : 1 < p) (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, f x * g n x ∂μ) atTop (nhds 0) := by
  have hpqR : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  let C : ℝ := MeasureTheory.lpNorm f (ENNReal.ofReal q) μ
  have hlim' : Tendsto (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0) := by
    have hlim_toReal :
        Tendsto (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) atTop (nhds 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun n => (hg n).eLpNorm_ne_top)).2 hlim
    have hEq :
        (fun n => (eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) =
          (fun n => MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) := by
      funext n
      simpa using
        (MeasureTheory.toReal_eLpNorm
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) (hg n).aestronglyMeasurable)
    simpa [hEq] using hlim_toReal
  have hbound :
      ∀ n, |∫ x, f x * g n x ∂μ| ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
    intro n
    have h_int :
        |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by
      calc
        |∫ x, f x * g n x ∂μ| = ‖∫ x, f x * g n x ∂μ‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∫ x, ‖f x * g n x‖ ∂μ := by
          simpa using norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g n x)
        _ = ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := by simp_rw [norm_mul]
    have h_holder :=
      MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        (μ := μ) (f := f) (g := g n) (p := q) (q := p) hpqR.symm hf (hg n)
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      intro hp0'
      have : p ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hp0'
      linarith
    have hq0 : ENNReal.ofReal q ≠ 0 := by
      intro hq0'
      have : q ≤ 0 := by simpa [ENNReal.ofReal_eq_zero] using hq0'
      linarith
    have h_f_lp :
        MeasureTheory.lpNorm f (ENNReal.ofReal q) μ =
          (∫ x, ‖f x‖ ^ q ∂μ) ^ q⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal q) (f := f) hq0 (by simp) hf.aestronglyMeasurable)
    have h_g_lp :
        MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ =
          (∫ x, ‖g n x‖ ^ p ∂μ) ^ p⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
        (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
          (μ := μ) (p := ENNReal.ofReal p) (f := g n) hp0 (by simp) (hg n).aestronglyMeasurable)
    calc
      |∫ x, f x * g n x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g n x‖ ∂μ := h_int
      _ ≤ C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ := by
        simpa [C, h_f_lp, h_g_lp, mul_comm, mul_left_comm, mul_assoc] using h_holder
  have h_upper :
      Tendsto (fun n => C * MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0) := by
    simpa using Tendsto.const_mul C hlim'
  have h_abs :
      Tendsto (fun n => |∫ x, f x * g n x ∂μ|) atTop (nhds 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound h_upper
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h_abs
omit [NeZero d] in
theorem HasWeakPartialDeriv.of_eLpNormApprox_p
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {i : Fin d} {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {ψ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ} {gψ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_memLp : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hg_memLp : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_wd : ∀ n, HasWeakPartialDeriv i (gψ n) (ψ n) Ω)
    (hψ_fun_memLp : ∀ n, MemLp (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_fun :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n, MemLp (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
    (hψ_grad :
      Tendsto (fun n => eLpNorm (fun x => gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0)) :
    HasWeakPartialDeriv i g f Ω := by
  let _ := hΩ
  intro φ hφ hφ_supp hφ_sub
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let dφ : (EuclideanSpace ℝ (Fin d)) → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
  let q : ℝ := Real.conjExponent p
  have hpqR : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hpq : p⁻¹ + q⁻¹ = 1 := (Real.holderConjugate_iff.mp hpqR).2
  have hq : 1 < q := (Real.holderConjugate_iff.mp hpqR.symm).1
  let : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 :=
    ENNReal.HolderConjugate.of_toReal <| by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hpqR
  have hdφ_memLp : MemLp dφ (ENNReal.ofReal q) μ := by
    have hcont : Continuous dφ := by
      simpa [dφ] using
        ((hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
          continuous_const)
    have hcpt : HasCompactSupport dφ := by
      simpa [dφ] using hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    exact (hcont.memLp_of_hasCompactSupport hcpt).restrict _
  have hφ_memLp : MemLp φ (ENNReal.ofReal q) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport hφ_supp).restrict _
  have h_fun_int :
      Tendsto (fun n => ∫ x, dφ x * (ψ n x - f x) ∂μ) atTop (nhds 0) :=
    tendsto_integral_mul_of_eLpNorm_tendsto_zero_p hpq hp hq hdφ_memLp hψ_fun_memLp hψ_fun
  have h_grad_int :
      Tendsto (fun n => ∫ x, φ x * (gψ n x - g x) ∂μ) atTop (nhds 0) :=
    tendsto_integral_mul_of_eLpNorm_tendsto_zero_p hpq hp hq hφ_memLp hψ_grad_memLp hψ_grad
  have h_lhs_tendsto :
      Tendsto (fun n => ∫ x in Ω, ψ n x * dφ x)
        atTop (nhds (∫ x in Ω, f x * dφ x)) := by
    have h_eq :
        (fun n => ∫ x in Ω, ψ n x * dφ x) =
          fun n => (∫ x in Ω, f x * dφ x) + ∫ x, dφ x * (ψ n x - f x) ∂μ := by
      funext n
      have hfi : Integrable (fun x => f x * dφ x) μ :=
        hf_memLp.integrable_mul hdφ_memLp
      have hdi : Integrable (fun x => dφ x * (ψ n x - f x)) μ :=
        hdφ_memLp.integrable_mul (hψ_fun_memLp n)
      calc
        ∫ x in Ω, ψ n x * dφ x
            = ∫ x, (f x * dφ x) + dφ x * (ψ n x - f x) ∂μ := by
                congr with x
                ring
        _ = (∫ x, f x * dφ x ∂μ) + ∫ x, dφ x * (ψ n x - f x) ∂μ :=
              integral_add hfi hdi
    rw [h_eq]
    simpa [μ] using Tendsto.const_add _ h_fun_int
  have h_rhs_tendsto :
      Tendsto (fun n => -∫ x in Ω, gψ n x * φ x)
        atTop (nhds (-∫ x in Ω, g x * φ x)) := by
    have h_eq :
        (fun n => -∫ x in Ω, gψ n x * φ x) =
          fun n => -(∫ x in Ω, g x * φ x) - ∫ x, φ x * (gψ n x - g x) ∂μ := by
      funext n
      have hgi : Integrable (fun x => g x * φ x) μ :=
        hg_memLp.integrable_mul hφ_memLp
      have hdi : Integrable (fun x => φ x * (gψ n x - g x)) μ :=
        hφ_memLp.integrable_mul (hψ_grad_memLp n)
      have : ∫ x, gψ n x * φ x ∂μ =
          (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (gψ n x - g x) ∂μ := by
        calc
          ∫ x, gψ n x * φ x ∂μ
              = ∫ x, (g x * φ x) + φ x * (gψ n x - g x) ∂μ := by
                  congr with x
                  ring
          _ = (∫ x, g x * φ x ∂μ) + ∫ x, φ x * (gψ n x - g x) ∂μ :=
                integral_add hgi hdi
      linarith
    have h_aux :
        Tendsto
          (fun n => -(∫ x, g x * φ x ∂μ) - ∫ x, φ x * (gψ n x - g x) ∂μ)
          atTop (nhds (-(∫ x, g x * φ x ∂μ) - 0)) :=
      Tendsto.const_sub _ h_grad_int
    simpa [μ, h_eq] using h_aux
  have h_eq_n :
      ∀ n,
        ∫ x in Ω, ψ n x * dφ x = -∫ x in Ω, gψ n x * φ x := by
    intro n
    exact hψ_wd n φ hφ hφ_supp hφ_sub
  have h_eq_tendsto :
      Tendsto (fun n => ∫ x in Ω, ψ n x * dφ x)
        atTop (nhds (-∫ x in Ω, g x * φ x)) := by
    simpa [h_eq_n] using h_rhs_tendsto
  exact tendsto_nhds_unique h_lhs_tendsto h_eq_tendsto
end DeGiorgi
end
end


-- === MOD: OAI.Analysis.KLS.Sobolev.Witnesses ===
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
public def MemW1p (p : ℝ≥0∞) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) : Prop :=
  MemLp f p (μ.restrict Ω) ∧
  ∀ i : Fin d, ∃ g : (EuclideanSpace ℝ (Fin d)) → ℝ,
    MemLp g p (μ.restrict Ω) ∧ HasWeakPartialDeriv i g f Ω
public structure MemW1pWitness (p : ℝ≥0∞) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) where
  memLp : MemLp f p (μ.restrict Ω)
  weakGrad : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))
  weakGrad_component_memLp : ∀ i : Fin d,
    MemLp (fun x => weakGrad x i) p (μ.restrict Ω)
  isWeakGrad : HasWeakGrad weakGrad f Ω
public abbrev MemH1 (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) :=
  MemW1p 2 f Ω μ
public def MemW01p (p : ℝ≥0∞) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) : Prop :=
  MemW1p p f Ω μ ∧
  ∃ (hw : MemW1pWitness p f Ω μ) (φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (μ.restrict Ω))
        atTop (nhds 0)
public abbrev MemH01 (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)) := volume) :=
  MemW01p 2 f Ω μ
public noncomputable def MemW1p.someWitness
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hf : MemW1p p f Ω μ) :
    MemW1pWitness p f Ω μ := by
  rcases hf with ⟨hf_memLp, hf_grad⟩
  choose g hg_memLp hg_weak using hf_grad
  let G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun x => WithLp.toLp 2 fun i => g i x
  exact
    { memLp := hf_memLp
      weakGrad := G
      weakGrad_component_memLp := hg_memLp
      isWeakGrad := hg_weak }
omit [NeZero d] in
theorem MemW1pWitness.memW1p
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hw : MemW1pWitness p f Ω μ) :
    MemW1p p f Ω μ := by
  refine ⟨hw.memLp, ?_⟩
  intro i
  exact ⟨fun x => hw.weakGrad x i, hw.weakGrad_component_memLp i, hw.isWeakGrad i⟩
public noncomputable def MemW1pWitness.add
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    MemW1pWitness 2 (fun x => u x + v x) Ω where
  memLp := hu.memLp.add hv.memLp
  weakGrad := fun x => hu.weakGrad x + hv.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa using! (hu.weakGrad_component_memLp i).add (hv.weakGrad_component_memLp i)
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hv_eq := hv.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hv_int : Integrable (fun x => v x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hv_loc : LocallyIntegrable v (volume.restrict Ω) :=
        hv.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hv_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hgv_int : Integrable (fun x => hv.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgv_loc : LocallyIntegrable (fun x => hv.weakGrad x i) (volume.restrict Ω) :=
        (hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgv_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    have hfun :
        (fun x => (u x + v x) * (fderiv ℝ φ x) ei) =
          (fun x => u x * (fderiv ℝ φ x) ei + v x * (fderiv ℝ φ x) ei) := by
      ext x
      ring
    have hgrad :
        (fun x => (hu.weakGrad x i + hv.weakGrad x i) * φ x) =
          (fun x => hu.weakGrad x i * φ x + hv.weakGrad x i * φ x) := by
      ext x
      ring
    calc
      ∫ x in Ω, (u x + v x) * (fderiv ℝ φ x) ei
          = (-∫ x in Ω, hu.weakGrad x i * φ x) + (-∫ x in Ω, hv.weakGrad x i * φ x) := by
            rw [hfun, integral_add hu_int hv_int, hu_eq, hv_eq]
      _ = -((∫ x in Ω, hu.weakGrad x i * φ x) + (∫ x in Ω, hv.weakGrad x i * φ x)) := by
            ring
      _ = -∫ x in Ω, (hu.weakGrad x i * φ x + hv.weakGrad x i * φ x) := by
            rw [integral_add hgu_int hgv_int]
      _ = -∫ x in Ω, ((fun x => hu.weakGrad x + hv.weakGrad x) x i * φ x) := by
            congr 2
            ext x
            simpa [Pi.add_apply] using (congrFun hgrad x).symm
public noncomputable def MemW1pWitness.restrict
    {p : ℝ≥0∞} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω)
    (hw : MemW1pWitness p f Ω) :
    MemW1pWitness p f Ω' where
  memLp := hw.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := by
    intro i
    exact (hw.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)
  isWeakGrad := by
    intro i
    exact HasWeakPartialDeriv.restrict hΩ' hsub (hw.isWeakGrad i)
public noncomputable def MemW1pWitness.smul
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW1pWitness 2 u Ω) (c : ℝ) :
    MemW1pWitness 2 (fun x => c * u x) Ω where
  memLp := hu.memLp.const_mul c
  weakGrad := fun x => c • hu.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using (hu.weakGrad_component_memLp i).const_mul c
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    calc
      ∫ x in Ω, (c * u x) * (fderiv ℝ φ x) ei
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) ei) := by
              congr with x
              ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) ei := by
            rw [integral_const_mul]
      _ = c * (-∫ x in Ω, hu.weakGrad x i * φ x) := by rw [hu_eq]
      _ = -(c * ∫ x in Ω, hu.weakGrad x i * φ x) := by ring
      _ = -∫ x in Ω, c * (hu.weakGrad x i * φ x) := by
            rw [integral_const_mul]
      _ = -∫ x in Ω, (c * hu.weakGrad x i) * φ x := by
            congr 2
            ext x
            ring
      _ = -∫ x in Ω, ((fun x => c • hu.weakGrad x) x i * φ x) := by
            simp [smul_eq_mul]
public noncomputable def MemW1pWitness.mul_smooth_bounded_p
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u η : (EuclideanSpace ℝ (Fin d)) → ℝ} (hw : MemW1pWitness p u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    MemW1pWitness p (fun x => η x * u x) Ω where
  memLp := by
    let _ := hC₀
    let _ := hC₁
    refine MemLp.of_le_mul (g := u) (c := C₀) hw.memLp ?_ ?_
    · exact hη.continuous.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        calc
          ‖η x * u x‖ = |η x| * ‖u x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
          _ ≤ C₀ * ‖u x‖ := by
            gcongr
            exact hη_bound x
  weakGrad := fun x =>
    η x • hw.weakGrad x +
      (show (EuclideanSpace ℝ (Fin d)) from WithLp.toLp 2 fun i => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)
  weakGrad_component_memLp := by
    intro i
    have hfirst : MemLp (fun x => η x * hw.weakGrad x i) p (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := fun x => hw.weakGrad x i) (c := C₀)
        (hw.weakGrad_component_memLp i) ?_ ?_
      · exact hη.continuous.aestronglyMeasurable.mul
          (hw.weakGrad_component_memLp i).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖η x * hw.weakGrad x i‖ = |η x| * ‖hw.weakGrad x i‖ := by
              rw [norm_mul, Real.norm_eq_abs]
            _ ≤ C₀ * ‖hw.weakGrad x i‖ := by
              gcongr
              exact hη_bound x
    have hderiv_cont : Continuous (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) :=
      (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    have hsecond :
        MemLp (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) p
          (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := u) (c := C₁) hw.memLp ?_ ?_
      · exact hderiv_cont.aestronglyMeasurable.mul hw.memLp.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => by
          calc
            ‖(fderiv ℝ η x) (EuclideanSpace.single i 1) * u x‖
                = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := by
                    rw [norm_mul]
            _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                  gcongr
                  simpa using (ContinuousLinearMap.le_opNorm (fderiv ℝ η x)
                    (EuclideanSpace.single i (1 : ℝ)))
            _ ≤ C₁ * ‖u x‖ := by
                  gcongr
                  exact hη_grad_bound x
    simpa using! hfirst.add hsecond
  isWeakGrad := by
    intro i
    simpa using HasWeakPartialDeriv.mul_smooth hΩ
      (hf := hw.isWeakGrad i) hη
      (hw.memLp.locallyIntegrable hp)
      ((hw.weakGrad_component_memLp i).locallyIntegrable hp)
public noncomputable def MemW1pWitness.of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW1pWitness p f Set.univ where
  memLp := hf.continuous.memLp_of_hasCompactSupport hf_supp
  weakGrad := fun x =>
    WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
  weakGrad_component_memLp := by
    intro i
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact hderiv_smooth.continuous.memLp_of_hasCompactSupport (hf_supp.fderiv_apply (𝕜 := ℝ) _)
  isWeakGrad := by
    intro i
    simpa [PiLp.toLp_apply] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i)
        (f := f) isOpen_univ (hf.of_le (by norm_cast)))
omit [NeZero d] in
theorem MemW1pWitness.weakGrad_memLp
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp hw.weakGrad p (μ.restrict Ω) := by
  refine MemLp.of_eval_piLp ?_
  intro i
  simpa using hw.weakGrad_component_memLp i
theorem MemW1pWitness.weakGrad_norm_memLp
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp (fun x => ‖hw.weakGrad x‖) p (μ.restrict Ω) := by
  let _ := (inferInstance : NeZero d)
  exact hw.weakGrad_memLp.norm
omit [NeZero d] in
theorem MemW01p.memW1p
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hf : MemW01p p f Ω μ) :
    MemW1p p f Ω μ :=
  hf.1
theorem MemW01p.add
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x + v x) Ω := by
  let _ := (inferInstance : NeZero d)
  rcases hu with ⟨_, hwu, φu, hφu_smooth, hφu_compact, hφu_sub, hφu_fun, hφu_grad⟩
  rcases hv with ⟨_, hwv, φv, hφv_smooth, hφv_compact, hφv_sub, hφv_fun, hφv_grad⟩
  refine ⟨(hwu.add hwv).memW1p, hwu.add hwv, fun n x => φu n x + φv n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hφu_smooth n).add (hφv_smooth n)
  · intro n
    exact (hφu_compact n).add (hφv_compact n)
  · intro n
    exact (tsupport_add (φu n) (φv n)).trans <| union_subset (hφu_sub n) (hφv_sub n)
  ·
    have hupper :
        ∀ n,
          eLpNorm (fun x => (φu n x + φv n x) - (u x + v x)) 2 (volume.restrict Ω) ≤
            eLpNorm (fun x => φu n x - u x) 2 (volume.restrict Ω) +
              eLpNorm (fun x => φv n x - v x) 2 (volume.restrict Ω) := by
      intro n
      have hφu_mem : MemLp (φu n) 2 (volume.restrict Ω) :=
        ((hφu_smooth n).continuous.memLp_of_hasCompactSupport (hφu_compact n)).restrict Ω
      have hφv_mem : MemLp (φv n) 2 (volume.restrict Ω) :=
        ((hφv_smooth n).continuous.memLp_of_hasCompactSupport (hφv_compact n)).restrict Ω
      have hdu_mem : MemLp (fun x => φu n x - u x) 2 (volume.restrict Ω) :=
        hφu_mem.sub hwu.memLp
      have hdv_mem : MemLp (fun x => φv n x - v x) 2 (volume.restrict Ω) :=
        hφv_mem.sub hwv.memLp
      have hEq :
          (fun x => (φu n x + φv n x) - (u x + v x)) =
            (fun x => (φu n x - u x) + (φv n x - v x)) := by
        ext x
        ring
      rw [hEq]
      exact eLpNorm_add_le hdu_mem.aestronglyMeasurable hdv_mem.aestronglyMeasurable (by norm_num)
    have hsum :
        Tendsto
          (fun n =>
            eLpNorm (fun x => φu n x - u x) 2 (volume.restrict Ω) +
              eLpNorm (fun x => φv n x - v x) 2 (volume.restrict Ω))
          atTop (nhds (0 + 0)) :=
      hφu_fun.add hφv_fun
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hupper
    simpa using hsum
  · intro i
    have hupper :
        ∀ n,
          eLpNorm
              (fun x =>
                (fderiv ℝ (fun y => φu n y + φv n y) x) (EuclideanSpace.single i 1) -
                  (hwu.add hwv).weakGrad x i)
              2 (volume.restrict Ω) ≤
            eLpNorm
                (fun x => (fderiv ℝ (φu n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω) +
              eLpNorm
                (fun x => (fderiv ℝ (φv n) x) (EuclideanSpace.single i 1) - hwv.weakGrad x i)
                2 (volume.restrict Ω) := by
      intro n
      let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
      have hderiv_u_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ (φu n) x) ei) :=
        ((hφu_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
      have hderiv_v_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ (φv n) x) ei) :=
        ((hφv_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
      have hderiv_u_mem : MemLp (fun x => (fderiv ℝ (φu n) x) ei) 2 (volume.restrict Ω) :=
        (hderiv_u_smooth.continuous.memLp_of_hasCompactSupport ((hφu_compact n).fderiv_apply (𝕜 := ℝ) ei)).restrict Ω
      have hderiv_v_mem : MemLp (fun x => (fderiv ℝ (φv n) x) ei) 2 (volume.restrict Ω) :=
        (hderiv_v_smooth.continuous.memLp_of_hasCompactSupport ((hφv_compact n).fderiv_apply (𝕜 := ℝ) ei)).restrict Ω
      have hdu_mem :
          MemLp (fun x => (fderiv ℝ (φu n) x) ei - hwu.weakGrad x i) 2 (volume.restrict Ω) :=
        hderiv_u_mem.sub (hwu.weakGrad_component_memLp i)
      have hdv_mem :
          MemLp (fun x => (fderiv ℝ (φv n) x) ei - hwv.weakGrad x i) 2 (volume.restrict Ω) :=
        hderiv_v_mem.sub (hwv.weakGrad_component_memLp i)
      have hEq :
          (fun x =>
            (fderiv ℝ (fun y => φu n y + φv n y) x) ei - (hwu.add hwv).weakGrad x i) =
            (fun x =>
              ((fderiv ℝ (φu n) x) ei - hwu.weakGrad x i) +
                ((fderiv ℝ (φv n) x) ei - hwv.weakGrad x i)) := by
        ext x
        have hfd :
            fderiv ℝ (fun y => φu n y + φv n y) x =
              fderiv ℝ (φu n) x + fderiv ℝ (φv n) x := by
          have hu_diff : DifferentiableAt ℝ (φu n) x :=
            ((hφu_smooth n).contDiffAt).differentiableAt (by norm_num)
          have hv_diff : DifferentiableAt ℝ (φv n) x :=
            ((hφv_smooth n).contDiffAt).differentiableAt (by norm_num)
          exact fderiv_add hu_diff hv_diff
        simp [ei, MemW1pWitness.add, hfd]
        ring
      rw [hEq]
      exact eLpNorm_add_le hdu_mem.aestronglyMeasurable hdv_mem.aestronglyMeasurable (by norm_num)
    have hsum :
        Tendsto
          (fun n =>
            eLpNorm
                (fun x => (fderiv ℝ (φu n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω) +
              eLpNorm
                (fun x => (fderiv ℝ (φv n) x) (EuclideanSpace.single i 1) - hwv.weakGrad x i)
                2 (volume.restrict Ω))
          atTop (nhds (0 + 0)) :=
      (hφu_grad i).add (hφv_grad i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hupper
    simpa using hsum
theorem MemW01p.smul
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : (EuclideanSpace ℝ (Fin d)) → ℝ} (c : ℝ)
    (hu : MemW01p 2 u Ω) :
    MemW01p 2 (fun x => c * u x) Ω := by
  let _ := (inferInstance : NeZero d)
  rcases hu with ⟨_, hwu, φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
  refine ⟨(hwu.smul c).memW1p, hwu.smul c, fun n x => c * φ n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa [smul_eq_mul] using (contDiff_const.mul (hφ_smooth n))
  · intro n
    simpa [Pi.smul_apply, smul_eq_mul] using! (hφ_compact n).smul_left (f := fun _ : (EuclideanSpace ℝ (Fin d)) => c)
  · intro n
    simpa [Pi.smul_apply, smul_eq_mul] using
      (tsupport_smul_subset_right (fun _ : (EuclideanSpace ℝ (Fin d)) => c) (φ n)).trans (hφ_sub n)
  ·
    have hscaled :
        Tendsto
          (fun n =>
            ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω))
          atTop (nhds (‖c‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul hφ_fun (Or.inr ENNReal.coe_ne_top)
    have hEq :
        (fun n => eLpNorm (fun x => c * φ n x - c * u x) 2 (volume.restrict Ω)) =
          (fun n => ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω)) := by
      funext n
      have hfun :
          (fun x => c * φ n x - c * u x) = c • (fun x => φ n x - u x) := by
        ext x
        simp [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, eLpNorm_const_smul]
    rw [hEq]
    simpa using hscaled
  · intro i
    have hscaled :
        Tendsto
          (fun n =>
            ‖c‖ₑ *
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω))
          atTop (nhds (‖c‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul (hφ_grad i) (Or.inr ENNReal.coe_ne_top)
    have hEq :
        (fun n =>
          eLpNorm
            (fun x =>
              (fderiv ℝ (fun y => c * φ n y) x) (EuclideanSpace.single i 1) -
                (hwu.smul c).weakGrad x i)
            2 (volume.restrict Ω)) =
          (fun n =>
            ‖c‖ₑ *
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i)
                2 (volume.restrict Ω)) := by
      funext n
      have hfun :
          (fun x =>
            (fderiv ℝ (fun y => c * φ n y) x) (EuclideanSpace.single i 1) -
              (hwu.smul c).weakGrad x i) =
            c • (fun x =>
              (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwu.weakGrad x i) := by
        ext x
        have hfd : fderiv ℝ (fun y => c * φ n y) x = c • fderiv ℝ (φ n) x := by
          simpa [smul_eq_mul] using! congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := φ n) c) x
        simp [MemW1pWitness.smul, Pi.smul_apply, smul_eq_mul, hfd]
        ring
      rw [hfun, eLpNorm_const_smul]
    rw [hEq]
    simpa using hscaled
theorem MemW01p.sub
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x - v x) Ω := by
  simpa [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul] using hu.add (hv.smul (-1))
theorem memW01p_of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW01p p f Set.univ := by
  let _ := (inferInstance : NeZero d)
  let hw : MemW1pWitness p f Set.univ :=
    MemW1pWitness.of_contDiff_hasCompactSupport (p := p) hf hf_supp
  refine ⟨hw.memW1p, hw, fun _ => f, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hf
  · intro n
    exact hf_supp
  · intro n
    simp
  · simp
  · intro i
    simp [hw, MemW1pWitness.of_contDiff_hasCompactSupport]
theorem memW01p_of_contDiff_hasCompactSupport_subset
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ Ω) :
    MemW01p p f Ω := by
  let _ := (inferInstance : NeZero d)
  let hw : MemW1pWitness p f Ω :=
    { memLp := (hf.continuous.memLp_of_hasCompactSupport hf_supp).restrict Ω
      weakGrad := fun x =>
        WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
      weakGrad_component_memLp := by
        intro i
        have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
            (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
          (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
        exact (hderiv_smooth.continuous.memLp_of_hasCompactSupport
          (hf_supp.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
      isWeakGrad := by
        intro i
        simpa [PiLp.toLp_apply] using
          (HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i)
            (f := f) hΩ (hf.of_le (by norm_cast))) }
  refine ⟨hw.memW1p, hw, fun _ => f, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hf
  · intro n
    exact hf_supp
  · intro n
    exact hf_sub
  · simp
  · intro i
    simp [hw]
end DeGiorgi
end
end
end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m10 : Prop := ∀ (x : ℝ), Continuous (OAI.CircleDomainRigidity.verticalLine x)
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m10
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
