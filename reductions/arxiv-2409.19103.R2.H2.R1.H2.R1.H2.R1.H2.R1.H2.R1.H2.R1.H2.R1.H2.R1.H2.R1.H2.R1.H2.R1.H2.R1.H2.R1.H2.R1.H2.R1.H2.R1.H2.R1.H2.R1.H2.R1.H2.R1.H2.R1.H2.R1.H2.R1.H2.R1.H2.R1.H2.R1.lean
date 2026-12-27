import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Geometry.Cannon.ScalarLimits.BoundaryRecordScalarLimit ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal
open Set Metric
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonApprox CannonPlanar CannonChart CannonCharts
open CannonGrid CannonCells Set Metric Filter Topology MeasureTheory
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_record_scalar_limit (φ : Boundary D ≃ₜ CannonRelease.SphereTwo) :
    let _ := visualMetricSpace D hδ
    let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
    let _ : BorelSpace (Boundary D) := ⟨rfl⟩
    let a := Real.exp (2*visualExponent δ)
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ d : ℝ, 0 < d → d < diam (univ : Set (Boundary D)) → d ≤ 1/(LE*3^2) →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D)
    (hpsep : ∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹)
    (lam : ℝ) (hlam : 1 ≤ lam)
    (hunbounded : ∀ B : ℝ, ∃ n,
      B < modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)/lam^n),
    let M := fun n => modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
    ∃ e : Plane → Boundary D, ∃ he : IsOpenEmbedding e,
      ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (M ∘ N) atTop atTop ∧
        (∀ j l, l ≤ N j → M (N j-l) ≤ (lam^l)⁻¹*M (N j)) ∧
        ∃ ρ : (j : ℕ) → ι (N j) → ℝ, ∃ m : ℕ → ℕ, ∃ hm : ∀ j, 0 < m j,
        ∃ hρ : ∀ j i, 0 ≤ ρ j i,
        ∃ hadm : ∀ j, Admissible
            (fun i => (e ∘ squareMap) ⁻¹' ball (p (N j) i) (2*(a^(N j))⁻¹)) (ρ j),
          (∀ j, (∑ i, (ρ j i)^2) ≤ A/M (N j)) ∧
          (∀ j z, ∀ i : Index (3*m j), weight (3*m j) z i ≠ 0 →
            dist ((e ∘ squareMap) z)
              ((e ∘ squareMap) (vertex (3*m j) (by have := hm j; omega) i)) < (a^(N j))⁻¹) ∧
          let f := fun j => interiorScalar (e ∘ squareMap)
            (he.isEmbedding.comp squareMap_embedding) (p (N j)) ((a^(N j))⁻¹)
            (ρ j) (hρ j) (hadm j) (m j) (hm j)
          let μ := fun j => CannonAtomic.atomic (p (N j)) (ρ j) (M (N j))
            (by
              apply Real.sInf_nonneg
              rintro t ⟨w,_,rfl⟩
              exact sq_nonneg _)
          ∃ u : C(interior (range (e ∘ squareMap)), ℝ),
            (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
            (∃ top bot, u top = 0 ∧ u bot = 1) ∧
            ∃ ν : FiniteMeasure (Boundary D), (ν.mass : ℝ) ≤ A ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
              Tendsto (f ∘ ψ) atTop (𝓝 u) ∧ Tendsto (μ ∘ ψ) atTop (𝓝 ν) := by
  let _ := visualMetricSpace D hδ
  let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
  let _ : BorelSpace (Boundary D) := ⟨rfl⟩
  let _ : LocallyPathConnectedSpace CannonRelease.SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  dsimp only
  intro d hd hdia hdc ι hι p hpsep hpnet lam hlam hunbounded
  obtain ⟨Q,CP,_hQ,hCP,hpack⟩ := relative_polynomial_packing D hδ
  obtain ⟨L,hL,hpaths⟩ := boundary_controlled_paths D hδ φ
  exact geometric_scalar_limit φ d hd hdia (Real.exp (2*visualExponent δ))
    (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))) Q CP
    (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))
    (1/((8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*3^2)) L hpack hCP.le
    (by positivity) (by positivity) hL hdc hpaths (boundary_smallball_expansion D hδ)
    ι p hpsep hpnet lam hlam hunbounded
end CannonRelease
end
section
section
open Set Topology
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G)
variable (hthin : D.ThinTriangles)
local instance boundaryRecordScalarLimitSetoid1 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) (hthin : D.ThinTriangles)
local instance boundaryRecordScalarLimitSetoid2 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid3 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid4 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid5 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid6 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid7 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid8 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid9 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid10 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid11 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid12 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid13 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid14 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid15 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid16 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid17 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
open Set Metric Topology
namespace CannonRelease
open CannonGraph CannonVisual CannonPaths Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordScalarLimitSetoid18 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.MeshEnergy ===
section
section
section
section
noncomputable section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
namespace CannonApprox
open Set Metric CannonCrossEnergy
public def meshEnergy {X ι : Type*} [MetricSpace X] [Fintype ι]
    (p : ι → X) (r J : ℝ) (F : X → ℝ) (K : Set X) : ℝ := by
  classical
  exact ∑ i : {i : ι // (ball (p i) (2*r) ∩ K).Nonempty},
    (oscillation F (closedBall (p i.val) (J*r)))^2
lemma meshEnergy_nonneg {X ι : Type*} [MetricSpace X] [Fintype ι]
    (p : ι → X) (r J : ℝ) (F : X → ℝ) (K : Set X) :
    0 ≤ meshEnergy p r J F K := by
  classical
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
end CannonApprox
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.OscillationMonoRange ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Set Filter Topology TopologicalSpace Metric
namespace CannonCrossEnergy
lemma oscillation_mono_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℝ} {g : Y → ℝ} {S : Set X} {T : Set Y}
    (hS : S.Nonempty) (hT₁ : BddAbove (g '' T)) (hT₂ : BddBelow (g '' T))
    (hsub : f '' S ⊆ g '' T) :
    0 ≤ oscillation f S ∧ oscillation f S ≤ oscillation g T := by
  have hne := hS.image f
  exact ⟨sub_nonneg.mpr (csInf_le_csSup hne (hT₂.mono hsub) (hT₁.mono hsub)),
    sub_le_sub (csSup_le_csSup hT₁ hne hsub) (csInf_le_csInf hT₂ hne hsub)⟩
end CannonCrossEnergy
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.TransformedScalarEnergyConstant ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Set Filter Topology TopologicalSpace Metric
namespace CannonApprox
open CannonGrid CannonLevel CannonChart CannonPacking CannonScalarEnergy CannonCrossEnergy
open Set Metric Filter Topology
theorem exists_transformed_scalar_energy_constant {X : Type*} [MetricSpace X]
    (Q : ℕ) (CP L J B b : ℝ) (hpack : PolynomialPacking (X := X) Q CP)
    (hCP : 0 ≤ CP) (hL : 1 ≤ L) (hJ : 0 < J) (hB : 0 < B) (hb : 0 < b)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (e : Square → X), IsEmbedding e →
      ∀ (g : X ≃ₜ X), (∀ x y, b*dist x y ≤ dist (g.symm x) (g.symm y)) →
        (∀ x y, dist (g.symm x) (g.symm y) ≤ B*dist x y) →
      ∀ {α β : Type*} [Fintype α] [Fintype β] (centers : α → X) (q : β → X) (r : ℝ),
        0 < r → max (L*(L*(B*J)+1)+3) (max 1 b)*r ≤ 1 →
        (∀ i j, i ≠ j → r ≤ dist (centers i) (centers j)) →
        (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
        (∀ i, ball (g.symm (centers i)) (L*(L*(B*J)+1)*r) ⊆ range e) →
        ∀ (ρ : β → ℝ), (∀ i, 0 ≤ ρ i) →
          Admissible (fun i => e ⁻¹' ball (q i) (2*r)) ρ →
        ∀ (n : ℕ) (hn : 0 < n),
        (∀ z : Square, ∀ i : Index (3*n), weight (3*n) z i ≠ 0 →
          dist (e z) (e (vertex (3*n) (by omega) i)) < r) →
        (∑ i, (oscillation
          ((extend e (scalar (fun j => e ⁻¹' ball (q j) (2*r)) ρ n hn)) ∘ g.symm)
          (closedBall (centers i) (J*r)))^2) ≤ E*(∑ j, (ρ j)^2) := by
  obtain ⟨E,hE,hbound⟩ := exists_scalar_energy_constant Q CP L (B*J) b
    hpack hCP hL (mul_pos hB hJ) hb hpaths
  refine ⟨E,hE,?_⟩
  intro e he g hglower hgupper α β _ _ centers q r hr hscale hc hq hchart ρ hρ hadm n hn hmesh
  let f := scalar (fun j => e ⁻¹' ball (q j) (2*r)) ρ n hn
  have hf : Continuous f := (scalar_properties _ ρ hρ hadm n hn).1
  have hsep (i j : α) (hij : i ≠ j) : b*r ≤ dist (g.symm (centers i)) (g.symm (centers j)) :=
    (mul_le_mul_of_nonneg_left (hc i j hij) hb.le).trans (hglower _ _)
  apply le_trans _ (hbound e he (g.symm ∘ centers) q r hr hscale hsep hq hchart
    ρ hρ hadm n hn hmesh)
  apply Finset.sum_le_sum
  intro i _
  let S := closedBall (centers i) (J*r)
  let T := e ⁻¹' closedBall (g.symm (centers i)) (B*J*r)
  have hT : IsCompact T := (isClosed_closedBall.preimage he.continuous).isCompact
  have hsub : ((extend e f) ∘ g.symm) '' S ⊆ f '' T := by
    rintro v ⟨z,hz,rfl⟩
    have hdist : dist (g.symm z) (g.symm (centers i)) ≤ B*J*r := by
      exact (hgupper z (centers i)).trans (by
        have hh := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hB.le
        nlinarith)
    have hinside : g.symm z ∈ range e := by
      apply hchart i
      rw [mem_ball]
      have hLpos : 0 < L := zero_lt_one.trans_le hL
      have hBJ : 0 < B*J := mul_pos hB hJ
      have hstep : B*J ≤ L*(B*J) := by nlinarith
      have hprod : B*J ≤ L*(L*(B*J)) :=
        hstep.trans (mul_le_mul_of_nonneg_left hstep hLpos.le)
      exact hdist.trans_lt (mul_lt_mul_of_pos_right (by nlinarith) hr)
    obtain ⟨w,hw⟩ := hinside
    refine ⟨w,by simpa only [T,mem_preimage,mem_closedBall,hw] using hdist,?_⟩
    rw [Function.comp_apply,← hw,extend_apply e he.injective]
  have hh := oscillation_mono_range (f := (extend e f) ∘ g.symm) (g := f)
    (S := S) (T := T) ⟨centers i,mem_closedBall_self (mul_nonneg hJ.le hr.le)⟩
    (hT.image hf).bddAbove (hT.image hf).bddBelow hsub
  exact pow_le_pow_left₀ hh.1 hh.2 2
end CannonApprox
namespace CannonApprox
open CannonGrid CannonLevel CannonChart CannonPacking CannonScalarEnergy CannonCrossEnergy
open Set Metric Filter Topology
theorem transformed_scalar_energy_tail {X : Type*} [MetricSpace X] [CompactSpace X]
    (Q : ℕ) (CP L J B b : ℝ) (hpack : PolynomialPacking (X := X) Q CP)
    (hCP : 0 ≤ CP) (hL : 1 ≤ L) (hJ : 0 < J) (hB : 0 < B) (hb : 0 < b)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (e : Square → X) (he : IsEmbedding e) (g : X ≃ₜ X)
    (hglower : ∀ x y, b*dist x y ≤ dist (g.symm x) (g.symm y))
    (hgupper : ∀ x y, dist (g.symm x) (g.symm y) ≤ B*dist x y)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpsep : ∀ n i j, i ≠ j → r n ≤ dist (p n i) (p n j))
    (ρ : ∀ n, ι n → ℝ) (hρ : ∀ n i, 0 ≤ ρ n i)
    (hadm : ∀ n, Admissible (fun i => e ⁻¹' ball (p n i) (2*r n)) (ρ n))
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (hmesh : ∀ n z, ∀ i : Index (3*m n), weight (3*m n) z i ≠ 0 →
      dist (e z) (e (vertex (3*m n) (by have := hm n; omega) i)) < r n)
    (M : ℕ → ℝ) (hMlim : Tendsto M atTop atTop) (A : ℝ) (hA : 0 ≤ A)
    (henergy : ∀ n, (∑ i, (ρ n i)^2) ≤ A/M n) (K : Set X)
    (hK : IsCompact K) (hKU : K ⊆ g '' interior (range e)) :
    let F := fun n => (extend e
      (scalar (fun i => e ⁻¹' ball (p n i) (2*r n)) (ρ n) (m n) (hm n))) ∘ g.symm
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ᶠ n in atTop,
        (∀ i, (ball (p n i) (2*r n) ∩ K).Nonempty →
          closedBall (p n i) (J*r n) ⊆ g '' interior (range e)) ∧
        meshEnergy (p n) (r n) J (F n) K ≤ D/M n) ∧
      Tendsto (fun n => meshEnergy (p n) (r n) J (F n) K) atTop (𝓝 0) := by
  classical
  let F := fun n => (extend e
    (scalar (fun i => e ⁻¹' ball (p n i) (2*r n)) (ρ n) (m n) (hm n))) ∘ g.symm
  obtain ⟨E,hE,hbound⟩ := exists_transformed_scalar_energy_constant Q CP L J B b
    hpack hCP hL hJ hB hb hpaths
  let K₀ := g.symm '' K
  have hK₀ : IsCompact K₀ := hK.image g.symm.continuous
  have hK₀U : K₀ ⊆ interior (range e) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hwz⟩ := hKU hz
    simpa only [← hwz,g.symm_apply_apply] using hw
  obtain ⟨δ,hδ,hδU⟩ := hK₀.exists_thickening_subset_open isOpen_interior hK₀U
  let T := L*(L*(B*J)+1)
  let S := max (T+3) (max 1 b)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hBJ : 0 < B*J := mul_pos hB hJ
  have hstep : B*J ≤ L*(B*J) := by nlinarith
  have hprod : B*J ≤ L*(L*(B*J)) :=
    hstep.trans (mul_le_mul_of_nonneg_left hstep hLpos.le)
  have hT : B*J < T := by dsimp [T]; nlinarith
  have hsmall₁ : ∀ᶠ n in atTop, S*r n < 1 := by
    have ht : Tendsto (fun n => S*r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul hrlim :
        Tendsto (fun n => S*r n) atTop (𝓝 (S*0)))
    exact ht.eventually_lt_const zero_lt_one
  have hsmall₂ : ∀ᶠ n in atTop, (T+2*B)*r n < δ := by
    have ht : Tendsto (fun n => (T+2*B)*r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul hrlim :
        Tendsto (fun n => (T+2*B)*r n) atTop (𝓝 ((T+2*B)*0)))
    exact ht.eventually_lt_const hδ
  have htail : ∀ᶠ n in atTop,
      (∀ i, (ball (p n i) (2*r n) ∩ K).Nonempty →
        closedBall (p n i) (J*r n) ⊆ g '' interior (range e)) ∧
      meshEnergy (p n) (r n) J (F n) K ≤ (E*A)/M n := by
    filter_upwards [hsmall₁,hsmall₂] with n hn₁ hn₂
    have hnear (i : ι n) (hi : (ball (p n i) (2*r n) ∩ K).Nonempty) :
        ball (g.symm (p n i)) (T*r n) ⊆ interior (range e) := by
      obtain ⟨z,hzi,hzK⟩ := hi
      intro w hw
      apply hδU
      refine mem_thickening_iff.mpr ⟨g.symm z,⟨z,hzK,rfl⟩,?_⟩
      have hzdist : dist (g.symm (p n i)) (g.symm z) < B*(2*r n) :=
        (hgupper _ _).trans_lt (mul_lt_mul_of_pos_left (by
          simpa only [mem_ball,dist_comm] using hzi) hB)
      exact (dist_triangle w (g.symm (p n i)) (g.symm z)).trans_lt
        ((add_lt_add (mem_ball.mp hw) hzdist).trans_le (by nlinarith))
    refine ⟨?_,?_⟩
    · intro i hi z hz
      have hdz : dist (g.symm z) (g.symm (p n i)) < T*r n := by
        apply (hgupper _ _).trans_lt
        exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hB.le).trans_lt
          (by have hh := mul_lt_mul_of_pos_right hT (hr n); nlinarith)
      exact ⟨g.symm z,hnear i hi (mem_ball.mpr hdz),g.apply_symm_apply z⟩
    · let α := {i : ι n // (ball (p n i) (2*r n) ∩ K).Nonempty}
      have hcenters (i j : α) (hij : i ≠ j) : r n ≤ dist (p n i.val) (p n j.val) :=
        hpsep n i.val j.val (fun h => hij (Subtype.ext h))
      have hh := hbound e he g hglower hgupper (fun i : α => p n i.val) (p n) (r n)
        (hr n) hn₁.le hcenters (hpsep n) (fun i => (hnear i.val i.property).trans interior_subset)
        (ρ n) (hρ n) (hadm n) (m n) (hm n) (hmesh n)
      exact hh.trans ((mul_le_mul_of_nonneg_left (henergy n) hE).trans_eq (by ring))
  refine ⟨E*A,mul_nonneg hE hA,htail,?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun n => meshEnergy_nonneg _ _ _ _ _))
    (htail.mono (fun _ hn => hn.2))
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_const_nhds.mul hMlim.inv_tendsto_atTop :
      Tendsto (fun n => (E*A)*(M n)⁻¹) atTop (𝓝 ((E*A)*0)))
end CannonApprox
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.WeightedOscillation ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
namespace CannonMagnification
lemma exists_tail_maximum (f : ℕ → ℝ) (hf : ∀ n, 0 < f n)
    (ht : Tendsto f atTop (𝓝 0)) (n : ℕ) :
    ∃ k, n ≤ k ∧ ∀ l, k ≤ l → f l ≤ f k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (hf n)))
  let B := max N (n+1)
  have hnB : n ∈ Finset.Ico n B := by simp only [Finset.mem_Ico]; exact ⟨le_rfl,(Nat.lt_succ_self n).trans_le (le_max_right _ _)⟩
  obtain ⟨k,hk,hmax⟩ := (Finset.Ico n B).exists_max_image f ⟨n,hnB⟩
  have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
  refine ⟨k,hnk,?_⟩
  intro l hkl
  by_cases hl : l < B
  · exact hmax l (Finset.mem_Ico.mpr ⟨hnk.trans hkl,hl⟩)
  · exact (hN l ((le_max_left N (n+1)).trans (le_of_not_gt hl))).le.trans (hmax n hnB)
theorem exists_tail_records (f : ℕ → ℝ) (hf : ∀ n, 0 < f n)
    (ht : Tendsto f atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ i l, k i ≤ l → f l ≤ f (k i) := by
  choose next hn hnext using exists_tail_maximum f hf ht
  let k : ℕ → ℕ := fun j => Nat.rec (next 0) (fun _ n => next (n+1)) j
  refine ⟨k,strictMono_nat_of_lt_succ (fun i => ?_),?_⟩
  · exact (Nat.lt_succ_self (k i)).trans_le (hn (k i+1))
  · intro i l hl
    cases i with
    | zero => exact hnext 0 l hl
    | succ i => exact hnext (k i+1) l hl
theorem weighted_tail_records (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (b : ℝ) (hb : 0 < b)
    (ht : Tendsto (fun n => A n*b^n) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ i j, A (k i+j) ≤ (b^j)⁻¹*A (k i) := by
  obtain ⟨k,hk,htail⟩ := exists_tail_records (fun n => A n*b^n)
    (fun n => mul_pos (hA n) (pow_pos hb n)) ht
  refine ⟨k,hk,?_⟩
  intro i j
  have hh := htail i (k i+j) (Nat.le_add_right _ _)
  rw [pow_add] at hh
  have hdiv : A (k i+j)*b^j ≤ A (k i) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hb (k i))).mp
    nlinarith [hh]
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos hb j)).mpr hdiv
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking
open Set Metric Filter Topology
lemma oscillation_le_of_pairwise {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (A : Set X) (hA : IsCompact A)
    (hne : A.Nonempty) (B : ℝ) (hpair : ∀ x ∈ A, ∀ y ∈ A, f x-f y ≤ B) :
    oscillation f A ≤ B := by
  obtain ⟨x,hx,hfx⟩ := (hA.image hf).sSup_mem (hne.image f)
  obtain ⟨y,hy,hfy⟩ := (hA.image hf).sInf_mem (hne.image f)
  simpa only [CannonCrossEnergy.oscillation,← hfx,← hfy] using hpair x hx y hy
theorem connected_oscillation_cover {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : X → ℝ) (hf : Continuous f) (P : Set X) (hP : IsCompact P)
    (hconn : IsConnected P) (A : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hne : ∀ i, (A i).Nonempty) (hcover : ∀ x ∈ P, ∃ i, x ∈ A i) :
    oscillation f P ≤ ∑ i, oscillation f (A i) := by
  classical
  have hcov : ∀ t ∈ rangeInterval f P,
      (1 : ℝ) ≤ ∑ i, (rangeInterval f (A i)).indicator (fun _ : ℝ => (1 : ℝ)) t := by
    intro t ht
    rw [rangeInterval_eq_image hf hP hconn.1 hconn.2] at ht
    obtain ⟨x,hx,rfl⟩ := ht
    obtain ⟨i,hi⟩ := hcover x hx
    have ht := mem_rangeInterval hf (hA i) hi
    calc
      (1 : ℝ) = (rangeInterval f (A i)).indicator (fun _ : ℝ => (1 : ℝ)) (f x) := by simp [ht]
      _ ≤ _ := Finset.single_le_sum
        (f := fun j : ι => (rangeInterval f (A j)).indicator (fun _ : ℝ => (1 : ℝ)) (f x))
        (fun j _ => Set.indicator_nonneg (by intro; norm_num) _) (Finset.mem_univ i)
  have hh := weighted_interval_cover (fun i => sInf (f '' A i))
    (fun i => sSup (f '' A i)) (fun _ => 1) (sInf (f '' P)) (sSup (f '' P)) 1
    (sub_nonneg.mp (oscillation_nonneg hf hP hconn.1))
    (fun i => sub_nonneg.mp (oscillation_nonneg hf (hA i) (hne i)))
    (fun _ => by norm_num) hcov
  simpa only [one_mul,CannonCrossEnergy.oscillation] using hh
public def weightedOscillation {X : Type*} [MetricSpace X]
    (f w : X → ℝ) (O : Set X) (r : ℝ) : ℝ :=
  sSup ((fun x => w x * oscillation f (closedBall x r)) '' O)
lemma weightedOscillation_bounds {X : Type*} [MetricSpace X] [CompactSpace X]
    (f w : X → ℝ) (hf : Continuous f) (O : Set X) (hO : O.Nonempty)
    (hw : ∀ x ∈ O, w x ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : 0 ≤ r)
    (B : ℝ) (_hB : 0 ≤ B) (hbound : ∀ x ∈ O, oscillation f (closedBall x r) ≤ B) :
    0 ≤ weightedOscillation f w O r ∧ weightedOscillation f w O r ≤ B ∧
      ∀ x ∈ O, w x*oscillation f (closedBall x r) ≤ weightedOscillation f w O r := by
  have hpoint (x : X) (hx : x ∈ O) : w x*oscillation f (closedBall x r) ≤ B := by
    have hh := oscillation_nonneg hf (isCompact_closedBall _ _) ⟨x,mem_closedBall_self hr⟩
    calc
      w x*oscillation f (closedBall x r) ≤ 1*B :=
        mul_le_mul (hw x hx).2 (hbound x hx) hh (by norm_num)
      _ = B := one_mul _
  have hBdd : BddAbove ((fun x => w x*oscillation f (closedBall x r)) '' O) :=
    ⟨B,by rintro _ ⟨x,hx,rfl⟩; exact hpoint x hx⟩
  have hne := hO.image (fun x => w x*oscillation f (closedBall x r))
  have hle (x : X) (hx : x ∈ O) : w x*oscillation f (closedBall x r) ≤ weightedOscillation f w O r :=
    le_csSup hBdd (mem_image_of_mem _ hx)
  refine ⟨?_,csSup_le hne (by rintro _ ⟨x,hx,rfl⟩; exact hpoint x hx),hle⟩
  obtain ⟨x,hx⟩ := hO
  exact (mul_nonneg (hw x hx).1
    (oscillation_nonneg hf (isCompact_closedBall _ _) ⟨x,mem_closedBall_self hr⟩)).trans (hle x hx)
theorem weightedOscillation_lower {X : Type*} [MetricSpace X] [CompactSpace X]
    (Q : ℕ) (CP : ℝ) (hpack : PolynomialPacking (X := X) Q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (f w : X → ℝ) (hf : Continuous f) (O P : Set X)
    (hP : IsCompact P) (hconn : IsConnected P) (hPO : P ⊆ O)
    (hw : ∀ x ∈ O, w x ∈ Icc (0:ℝ) 1)
    (v : ℝ) (_hv : 0 < v) (hvary : v ≤ oscillation f P)
    (η : ℝ) (hη : 0 < η) (hwP : ∀ x ∈ P, η ≤ w x)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x ∈ O, ∀ r, 0 ≤ r → oscillation f (closedBall x r) ≤ B) :
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      (η*v/(max CP 1))*r^Q ≤ weightedOscillation f w O r := by
  classical
  intro r hr hr1
  obtain ⟨T,hTP,hsep,hnet⟩ := CannonNet.exists_finite_separated_net P hP.totallyBounded r hr
  have hO : O.Nonempty := hconn.1.mono hPO
  obtain ⟨hA0,hAB,hA⟩ := weightedOscillation_bounds f w hf O hO hw r hr.le B hB
    (fun x hx => hbound x hx r hr.le)
  have hoc := connected_oscillation_cover f hf P hP hconn
    (fun i : T => closedBall (i : X) r) (fun _ => isCompact_closedBall _ _)
    (fun i => ⟨i.val,mem_closedBall_self hr.le⟩) (fun x hx => by
      obtain ⟨y,hy,hxy⟩ := hnet x hx
      exact ⟨⟨y,hy⟩,mem_closedBall.mpr hxy⟩)
  obtain ⟨p,hp⟩ := hconn.1
  have hcard₀ := hpack p 1 r hr hr1 le_rfl T (fun y _ => hdiam p y) hsep
  have hcard : (Fintype.card T : ℝ) ≤ (max CP 1)*(1/r)^Q := by
    simpa only [Fintype.card_coe] using hcard₀.trans
      (mul_le_mul_of_nonneg_right (le_max_left CP 1) (by positivity))
  have hseed : η*v ≤ (max CP 1)*(1/r)^Q*weightedOscillation f w O r := by
    calc
      η*v ≤ η*oscillation f P := mul_le_mul_of_nonneg_left hvary hη.le
      _ ≤ η*∑ i : T, oscillation f (closedBall (i : X) r) := mul_le_mul_of_nonneg_left hoc hη.le
      _ = ∑ i : T, η*oscillation f (closedBall (i : X) r) := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : T, weightedOscillation f w O r := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_right (hwP i.val (hTP i.property))
          (oscillation_nonneg hf (isCompact_closedBall _ _) ⟨i.val,mem_closedBall_self hr.le⟩)).trans
            (hA i.val (hPO (hTP i.property)))
      _ = (Fintype.card T : ℝ)*weightedOscillation f w O r := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hA0
  have hpow : 0 < r^Q := pow_pos hr Q
  have hh := mul_le_mul_of_nonneg_right hseed hpow.le
  have heq : (max CP 1)*(1/r)^Q*weightedOscillation f w O r*r^Q =
      (max CP 1)*weightedOscillation f w O r := by
    rw [div_pow,one_pow]
    field_simp
  rw [heq] at hh
  have hCP : 0 < max CP 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hh' : (η*v*r^Q)/(max CP 1) ≤ weightedOscillation f w O r :=
    (div_le_iff₀ hCP).mpr (by nlinarith [hh])
  convert hh' using 1
  ring
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy Set Metric Filter Topology
lemma infDist_compl_weight {X : Type*} [MetricSpace X]
    (O : Set X) (hO : IsOpen O) (hne : Oᶜ.Nonempty)
    (hdiam : ∀ x y : X, dist x y ≤ 1) (q : ℕ) :
    ∀ x ∈ O, 0 < infDist x Oᶜ ^ (q+1) ∧ infDist x Oᶜ ^ (q+1) ≤ 1 := by
  intro x hx
  have hd : 0 < infDist x Oᶜ := (hO.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa)
  have hd1 : infDist x Oᶜ ≤ 1 := by
    obtain ⟨y,hy⟩ := hne
    exact (infDist_le_dist_of_mem hy).trans (hdiam x y)
  exact ⟨pow_pos hd _,pow_le_one₀ hd.le hd1⟩
lemma infDist_compl_compact_lower {X : Type*} [MetricSpace X]
    (O P : Set X) (hO : IsOpen O) (hne : Oᶜ.Nonempty)
    (hP : IsCompact P) (hPe : P.Nonempty) (hPO : P ⊆ O) (q : ℕ) :
    ∃ η > 0, ∀ x ∈ P, η ≤ infDist x Oᶜ ^ (q+1) := by
  obtain ⟨x,hx,hmin⟩ := hP.exists_isMinOn hPe ((continuous_infDist_pt Oᶜ).pow (q+1)).continuousOn
  refine ⟨_,pow_pos ((hO.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hPO hx)) _,hmin⟩
theorem weighted_centers_escape (q : ℕ) (r δ A : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hδ : ∀ i, 0 ≤ δ i)
    (hrt : Tendsto r atTop (𝓝 0)) (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hlower : ∀ i, c*(r i)^q ≤ A i)
    (hselected : ∀ i, A i ≤ 2*(δ i)^(q+1)*B) :
    Tendsto (fun i => δ i/r i) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro L
  let T : ℝ := max L 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  have ht : Tendsto (fun i => 2*B*T^(q+1)*r i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrt.const_mul (2*B*T^(q+1))
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with i hi
  have hlarge : T < δ i/r i := by
    by_contra hn
    have hδT : δ i ≤ T*r i := (div_le_iff₀ (hr i)).mp (le_of_not_gt hn)
    have hp := pow_le_pow_left₀ (hδ i) hδT (q+1)
    have hh : c*(r i)^q ≤ (2*B*T^(q+1)*r i)*(r i)^q := by
      calc
        c*(r i)^q ≤ A i := hlower i
        _ ≤ 2*(δ i)^(q+1)*B := hselected i
        _ ≤ 2*(T*r i)^(q+1)*B := by nlinarith [hp]
        _ = _ := by rw [mul_pow,pow_succ (r i)]; ring
    have hh' := (mul_le_mul_iff_left₀ (pow_pos (hr i) q)).mp hh
    exact (not_le_of_gt hi) hh'
  exact (le_max_left L 1).trans hlarge.le
theorem select_weighted_magnifications {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) (O : Set X) (hO : IsOpen O)
    (hOe : O.Nonempty) (hOc : Oᶜ.Nonempty)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (q : ℕ) (a : ℝ) (ha : 1 < a) (β b : ℝ)
    (hβ : 0 < β) (hb : 1 < b) (hβb : β*b < 1)
    (c C B : ℝ) (hc : 0 < c) (_hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbound : ∀ x ∈ O, ∀ r, 0 ≤ r → oscillation f (closedBall x r) ≤ B)
    (hlower : ∀ n : ℕ, c*((a^n)⁻¹)^q ≤
      weightedOscillation f (fun x => infDist x Oᶜ ^ (q+1)) O ((a^n)⁻¹))
    (hupper : ∀ n : ℕ,
      weightedOscillation f (fun x => infDist x Oᶜ ^ (q+1)) O ((a^n)⁻¹) ≤ C*β^n) :
    ∃ (k : ℕ → ℕ) (x : ℕ → X) (σ : ℕ → ℝ), StrictMono k ∧
      (∀ i, x i ∈ O ∧ 0 < σ i) ∧
      (∀ i, σ i/2 < oscillation f (closedBall (x i) ((a^(k i))⁻¹))) ∧
      (∀ i j y, y ∈ O →
        infDist y Oᶜ ^ (q+1) * oscillation f (closedBall y ((a^(k i+j))⁻¹)) ≤
          (b^j)⁻¹ * σ i * infDist (x i) Oᶜ ^ (q+1)) ∧
      Tendsto (fun i => infDist (x i) Oᶜ / ((a^(k i))⁻¹)) atTop atTop := by
  classical
  let w : X → ℝ := fun x => infDist x Oᶜ ^ (q+1)
  let A : ℕ → ℝ := fun n => weightedOscillation f w O ((a^n)⁻¹)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hr (n : ℕ) : 0 < (a^n)⁻¹ := inv_pos.mpr (pow_pos ha0 n)
  have hw (x : X) (hx : x ∈ O) : 0 < w x ∧ w x ≤ 1 := infDist_compl_weight O hO hOc hdiam q x hx
  have hAbounds (n : ℕ) := weightedOscillation_bounds f w hf O hOe
    (fun x hx => ⟨(hw x hx).1.le,(hw x hx).2⟩) _ (hr n).le B hB
      (fun x hx => hbound x hx _ (hr n).le)
  have hApos (n : ℕ) : 0 < A n := (mul_pos hc (pow_pos (hr n) q)).trans_le (hlower n)
  have ht : Tendsto (fun n => A n*b^n) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos hβ (zero_lt_one.trans hb)).le hβb
    have ht' : Tendsto (fun n : ℕ => C*(β*b)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp.const_mul C
    apply squeeze_zero (fun n => (mul_pos (hApos n) (pow_pos (zero_lt_one.trans hb) n)).le) _ ht'
    intro n
    simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right (hupper n)
      (pow_nonneg (zero_lt_one.trans hb).le n)
  obtain ⟨k,hk,htail⟩ := weighted_tail_records A hApos b (zero_lt_one.trans hb) ht
  have hchoose (i : ℕ) : ∃ x ∈ O, A (k i)/2 < w x*oscillation f (closedBall x ((a^(k i))⁻¹)) := by
    obtain ⟨v,⟨x,hx,hv⟩,hval⟩ := exists_lt_of_lt_csSup
      (s := (fun x => w x*oscillation f (closedBall x ((a^(k i))⁻¹))) '' O)
      (hOe.image _) (show A (k i)/2 < A (k i) by linarith [hApos (k i)])
    exact ⟨x,hx,by simpa only [← hv] using hval⟩
  choose x hx hsel using hchoose
  let σ : ℕ → ℝ := fun i => A (k i)/w (x i)
  have hσ (i : ℕ) : 0 < σ i := div_pos (hApos _) (hw _ (hx i)).1
  have hσeq (i : ℕ) : σ i*w (x i) = A (k i) := div_mul_cancel₀ _ (ne_of_gt (hw _ (hx i)).1)
  refine ⟨k,x,σ,hk,(fun i => ⟨hx i,hσ i⟩),?_,?_,?_⟩
  · intro i
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (div_lt_iff₀ (hw _ (hx i)).1).mpr
    nlinarith [hsel i]
  · intro i j y hy
    have hh := (hAbounds (k i+j)).2.2 y hy
    have hh' := hh.trans (htail i j)
    change w y*oscillation f (closedBall y ((a^(k i+j))⁻¹)) ≤ (b^j)⁻¹*σ i*w (x i)
    simpa only [mul_assoc,hσeq i] using hh'
  · refine weighted_centers_escape q (fun i => (a^(k i))⁻¹) (fun i => infDist (x i) Oᶜ)
      (fun i => A (k i)) (fun i => hr (k i)) (fun _ => infDist_nonneg)
      ?_ c B hc hB (fun i => hlower (k i)) ?_
    · simpa only [inv_pow,Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha)).comp hk.tendsto_atTop
    · intro i
      have hh := hbound (x i) (hx i) _ (hr (k i)).le
      have hh' := mul_le_mul_of_nonneg_left hh (hw _ (hx i)).1.le
      change A (k i) ≤ 2*w (x i)*B
      nlinarith [hsel i,hh']
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
lemma inverse_geometric_near {a s : ℝ} (ha : 1 < a) (l₀ : ℕ) (hs : 0 < s)
    (hsmall : s ≤ (a^l₀)⁻¹) :
    ∃ l : ℕ, l₀ ≤ l ∧ s ≤ (a^l)⁻¹ ∧ (a^l)⁻¹ < a*s := by
  have hap : 0 < a := zero_lt_one.trans ha
  have hsone : s ≤ 1 := hsmall.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ha.le))
  obtain ⟨l,hl₁,hl₂⟩ := exists_nat_pow_near_of_lt_one hs hsone
    (inv_pos.mpr hap) (inv_lt_one_of_one_lt₀ ha)
  have hl₀ : l₀ ≤ l := by
    by_contra hn
    have hle : l+1 ≤ l₀ := by omega
    have hh := pow_le_pow_of_le_one (inv_nonneg.mpr hap.le)
      (inv_lt_one_of_one_lt₀ ha).le hle
    rw [inv_pow,inv_pow] at hh
    rw [inv_pow] at hl₁
    exact (hl₁.trans_le (hsmall.trans hh)).false
  refine ⟨l,hl₀,by simpa only [inv_pow] using hl₂,?_⟩
  have hh := mul_lt_mul_of_pos_right hl₁ hap
  rw [pow_succ,inv_pow] at hh
  simpa only [mul_assoc,inv_mul_cancel₀ hap.ne',mul_one,mul_comm s a] using hh
lemma reciprocal_pow_log {a lam : ℝ} (ha : 1 < a) (hlam : 0 < lam) (l : ℕ) :
    ((a^l)⁻¹) ^ (Real.log lam / Real.log a) = (lam^l)⁻¹ := by
  have hap : 0 < a := zero_lt_one.trans ha
  have hlog : Real.log a ≠ 0 := (Real.log_pos ha).ne'
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (inv_pos.mpr (pow_pos hap l)) _)
    (inv_pos.mpr (pow_pos hlam l))
  rw [Real.log_rpow (inv_pos.mpr (pow_pos hap l)),Real.log_inv,Real.log_inv,
    Real.log_pow,Real.log_pow]
  field_simp
lemma abs_sub_le_oscillation {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (A : Set X) (hA : IsCompact A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : |f x-f y| ≤ oscillation f A := by
  have hx' := mem_rangeInterval hf hA hx
  have hy' := mem_rangeInterval hf hA hy
  change sInf (f '' A) ≤ f x ∧ f x ≤ sSup (f '' A) at hx'
  change sInf (f '' A) ≤ f y ∧ f y ≤ sSup (f '' A) at hy'
  change |f x-f y| ≤ sSup (f '' A)-sInf (f '' A)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma infDist_comparable {X : Type*} [MetricSpace X]
    (O : Set X) {x y : X} (hx : 0 < infDist x Oᶜ)
    (hxy : dist x y ≤ infDist x Oᶜ/2) :
    y ∈ O ∧ infDist x Oᶜ ≤ 2*infDist y Oᶜ := by
  have hy := notMem_of_dist_lt_infDist (s := Oᶜ) (lt_of_le_of_lt hxy (by linarith))
  have hh := infDist_le_infDist_add_dist (x := x) (y := y) (s := Oᶜ)
  exact ⟨by simpa using hy,by linarith⟩
theorem normalized_local_oscillation {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → ℝ) (_hf : Continuous f) (O : Set X) (q : ℕ)
    (x y : X) (r σ t : ℝ) (_hr : 0 ≤ r) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hx : 0 < infDist x Oᶜ) (hxy : dist x y ≤ infDist x Oᶜ/2)
    (hrec : ∀ y ∈ O, infDist y Oᶜ^(q+1)*oscillation f (closedBall y r) ≤
      t*σ*infDist x Oᶜ^(q+1)) :
    oscillation f (closedBall y r)/σ ≤ 2^(q+1)*t := by
  obtain ⟨hy,hδ⟩ := infDist_comparable O hx hxy
  have hδy : 0 < infDist y Oᶜ := by linarith
  have hp := pow_le_pow_left₀ infDist_nonneg hδ (q+1)
  rw [mul_pow] at hp
  have hc := (hrec y hy).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg ht hσ.le))
  apply (div_le_iff₀ hσ).mpr
  have hh : infDist y Oᶜ^(q+1)*oscillation f (closedBall y r) ≤
      infDist y Oᶜ^(q+1)*(2^(q+1)*t*σ) := hc.trans_eq (by ring)
  exact (mul_le_mul_iff_right₀ (pow_pos hδy (q+1))).mp hh
theorem bounded_connected_variation {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hpack : PolynomialPacking (X := X) q CP)
    (f : X → ℝ) (hf : Continuous f) (P : Set X) (hP : IsCompact P)
    (hconn : IsConnected P) (x : X) (r D σ A : ℝ)
    (hr : 0 < r) (hD : 1 ≤ D) (hDr : D*r ≤ 1) (hσ : 0 < σ) (hA : 0 ≤ A)
    (hball : ∀ y ∈ P, dist x y ≤ D*r)
    (hlocal : ∀ y ∈ P, oscillation f (closedBall y r)/σ ≤ A) :
    oscillation f P/σ ≤ CP*D^q*A := by
  classical
  obtain ⟨T,hTP,hsep,hnet⟩ := CannonNet.exists_finite_separated_net P hP.totallyBounded r hr
  have hoc := connected_oscillation_cover f hf P hP hconn
    (fun i : T => closedBall (i : X) r) (fun _ => isCompact_closedBall _ _)
    (fun i => ⟨i.val,mem_closedBall_self hr.le⟩) (fun y hy => by
      obtain ⟨z,hz,hyz⟩ := hnet y hy
      exact ⟨⟨z,hz⟩,mem_closedBall.mpr hyz⟩)
  have hcard : (Fintype.card T : ℝ) ≤ CP*D^q := by
    have hh := hpack x (D*r) r hr (by nlinarith) hDr T
      (fun y hy => hball y (hTP hy)) hsep
    simpa only [Fintype.card_coe,mul_div_cancel_right₀ D hr.ne'] using hh
  calc
    oscillation f P/σ ≤ (∑ i : T, oscillation f (closedBall (i : X) r))/σ :=
      div_le_div_of_nonneg_right hoc hσ.le
    _ = ∑ i : T, oscillation f (closedBall (i : X) r)/σ := Finset.sum_div _ _ _
    _ ≤ ∑ _i : T, A := Finset.sum_le_sum (fun i _ => hlocal i.val (hTP i.property))
    _ = (Fintype.card T : ℝ)*A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hA
theorem holder_of_geometric_bounds (a b D C t V : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hD : 0 < D) (hC : 0 ≤ C) (ht : 0 < t)
    (hsmall : D*t ≤ 1)
    (hdiscrete : ∀ j : ℕ, D*t ≤ (a^j)⁻¹ → V ≤ C*(b^j)⁻¹) :
    V ≤ (C*(a*D)^(Real.log b/Real.log a))*t^(Real.log b/Real.log a) := by
  have hα : 0 < Real.log b/Real.log a := div_pos (Real.log_pos hb) (Real.log_pos ha)
  obtain ⟨j,_hj,hj₁,hj₂⟩ := inverse_geometric_near ha 0 (mul_pos hD ht) (by simpa using hsmall)
  have hh := hdiscrete j hj₁
  rw [← reciprocal_pow_log ha (zero_lt_one.trans hb) j] at hh
  apply hh.trans
  have hp := Real.rpow_le_rpow
    (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans ha).le j)) hj₂.le hα.le
  apply (mul_le_mul_of_nonneg_left hp hC).trans_eq
  rw [show a*(D*t) = (a*D)*t by ring,Real.mul_rpow (by positivity) ht.le]
  ring
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
public def normalized {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (h : X ≃ₜ X) (x : X) (σ : ℝ) (z : X) : ℝ := (f (h.symm z)-f x)/σ
lemma continuous_normalized {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hf : Continuous f) (h : X ≃ₜ X) (x : X) (σ : ℝ) : Continuous (normalized f h x σ) :=
  ((hf.comp h.symm.continuous).sub continuous_const).div_const σ
lemma normalized_dist {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (h : X ≃ₜ X) (x : X) (σ : ℝ) (hσ : 0 < σ) (z w : X) :
    dist (normalized f h x σ z) (normalized f h x σ w) =
      |f (h.symm z)-f (h.symm w)|/σ := by
  have hh : normalized f h x σ z-normalized f h x σ w =
      (f (h.symm z)-f (h.symm w))/σ := by unfold normalized; ring
  rw [Real.dist_eq,hh,abs_div,abs_of_pos hσ]
lemma compact_puncture_separation {X : Type*} [MetricSpace X]
    (K : Set X) (hK : IsCompact K) (p : ℕ → X) (b : X) (hb : b ∉ K)
    (hp : Tendsto p atTop (𝓝 b)) :
    ∃ e > 0, ∀ᶠ n in atTop, ∀ z ∈ K, e ≤ dist z (p n) := by
  rcases K.eq_empty_or_nonempty with hKe | hKe
  · exact ⟨1,zero_lt_one,Eventually.of_forall (by simp [hKe])⟩
  have hd : 0 < infDist b K := (hK.isClosed.notMem_iff_infDist_pos hKe).mp hb
  refine ⟨infDist b K/2,by positivity,?_⟩
  filter_upwards [hp.eventually (ball_mem_nhds b (half_pos hd))] with n hn z hz
  have hz' := infDist_le_dist_of_mem (x := b) hz
  have ht := dist_triangle b (p n) z
  rw [dist_comm b z] at hz'
  rw [dist_comm b (p n),dist_comm (p n) z,dist_comm b z] at ht
  have hn' := mem_ball.mp hn
  linarith
theorem normalized_bounds_at_scale {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hpack : PolynomialPacking (X := X) q CP)
    (f : X → ℝ) (hf : Continuous f) (O : Set X)
    (L B D r a b σ : ℝ) (hL : 1 ≤ L) (hB : 1 ≤ B) (_hD : 0 < D)
    (hr : 0 < r) (ha : 1 < a) (hb : 1 < b) (hσ : 0 < σ)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (h : X ≃ₜ X) (x : X) (K : Set X)
    (hx : 0 < infDist x Oᶜ) (hdeep : 2*(L*B)*r ≤ infDist x Oᶜ)
    (hsmall : (L*B)*r ≤ 1)
    (hpre : ∀ z ∈ K, dist x (h.symm z) ≤ B*r)
    (hlip : ∀ z ∈ K, ∀ w ∈ K, dist (h.symm z) (h.symm w) ≤ D*r*dist z w)
    (hrec : ∀ j : ℕ, ∀ y ∈ O,
      infDist y Oᶜ^(q+1)*oscillation f (closedBall y (r*(a^j)⁻¹)) ≤
        (b^j)⁻¹*σ*infDist x Oᶜ^(q+1)) :
    (∀ z ∈ K, |normalized f h x σ z| ≤ CP*(L*B)^q*2^(q+1)) ∧
    (∀ z ∈ K, ∀ w ∈ K, ∀ j : ℕ, D*dist z w ≤ (a^j)⁻¹ →
      dist (normalized f h x σ z) (normalized f h x σ w) ≤ 2^(q+1)*(b^j)⁻¹) := by
  have hR : 1 ≤ L*B := one_le_mul_of_one_le_of_one_le hL hB
  have hBr : 0 < B*r := mul_pos (zero_lt_one.trans_le hB) hr
  have hBR : B*r ≤ (L*B)*r := by nlinarith
  have hcenter (y : X) (hy : dist x y ≤ (L*B)*r) : dist x y ≤ infDist x Oᶜ/2 := by linarith
  have hlocal (j : ℕ) (y : X) (hy : dist x y ≤ (L*B)*r) :
      oscillation f (closedBall y (r*(a^j)⁻¹))/σ ≤ 2^(q+1)*(b^j)⁻¹ :=
    normalized_local_oscillation f hf O q x y _ σ _
      (mul_nonneg hr.le (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans ha).le j))) hσ
      (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans hb).le j)) hx (hcenter y hy) (hrec j)
  constructor
  · intro z hz
    obtain ⟨γ,hγ⟩ := hpaths x x (h.symm z) (B*r) hBr (by simp; exact hBr.le) (hpre z hz)
    have hP : IsCompact (range γ) := isCompact_range γ.continuous
    have hconn : IsConnected (range γ) := isConnected_range γ.continuous
    have hh := bounded_connected_variation q CP hpack f hf (range γ) hP hconn x r (L*B) σ (2^(q+1))
      hr hR hsmall hσ (by positivity) (by
        rintro y ⟨t,rfl⟩
        exact (hγ t).le.trans_eq (by ring)) (by
        rintro y ⟨t,rfl⟩
        simpa only [pow_zero,inv_one,mul_one] using hlocal 0 (γ t) ((hγ t).le.trans_eq (by ring)))
    have hvar := abs_sub_le_oscillation f hf (range γ) hP
      (show h.symm z ∈ range γ from ⟨1,γ.target⟩) (show x ∈ range γ from ⟨0,γ.source⟩)
    unfold normalized
    rw [abs_div,abs_of_pos hσ]
    exact (div_le_div_of_nonneg_right hvar hσ.le).trans hh
  · intro z hz w hw j hj
    have hd : dist (h.symm w) (h.symm z) ≤ r*(a^j)⁻¹ := by
      rw [dist_comm]
      calc
        dist (h.symm z) (h.symm w) ≤ D*r*dist z w := hlip z hz w hw
        _ ≤ r*(a^j)⁻¹ := by nlinarith [mul_le_mul_of_nonneg_left hj hr.le]
    have hc := hlocal j (h.symm z) ((hpre z hz).trans hBR)
    have hvar := abs_sub_le_oscillation f hf (closedBall (h.symm z) (r*(a^j)⁻¹))
      (isCompact_closedBall _ _) (mem_closedBall_self (by positivity)) (mem_closedBall.mpr hd)
    rw [normalized_dist f h x σ hσ]
    exact (div_le_div_of_nonneg_right hvar hσ.le).trans hc
theorem global_holder_of_discrete {X : Type*} [MetricSpace X]
    (F : X → ℝ) (K : Set X) (a b D M C : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hD : 0 < D) (_hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, |F z| ≤ M)
    (hdiscrete : ∀ z ∈ K, ∀ w ∈ K, ∀ j : ℕ, D*dist z w ≤ (a^j)⁻¹ →
      dist (F z) (F w) ≤ C*(b^j)⁻¹) :
    ∀ z ∈ K, ∀ w ∈ K,
      dist (F z) (F w) ≤
        max (C*(a*D)^(Real.log b/Real.log a)) (2*M*D^(Real.log b/Real.log a)) *
          (dist z w)^(Real.log b/Real.log a) := by
  intro z hz w hw
  let α := Real.log b/Real.log a
  have hα : 0 < α := div_pos (Real.log_pos hb) (Real.log_pos ha)
  by_cases heq : z = w
  · subst w
    have hαne : Real.log b/Real.log a ≠ 0 := hα.ne'
    simp only [dist_self,Real.zero_rpow hαne,mul_zero,le_refl]
  have ht : 0 < dist z w := dist_pos.mpr heq
  by_cases hsmall : D*dist z w ≤ 1
  · exact (holder_of_geometric_bounds a b D C (dist z w) (dist (F z) (F w))
      ha hb hD hC ht hsmall (hdiscrete z hz w hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  · have hp : 1 ≤ D^α*(dist z w)^α := by
      rw [← Real.mul_rpow hD.le ht.le]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1)
        (le_of_not_ge hsmall) hα.le
    have hdist : dist (F z) (F w) ≤ 2*M := by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hbound z hz,hbound w hw])
    calc
      dist (F z) (F w) ≤ 2*M := hdist
      _ ≤ (2*M*D^α)*(dist z w)^α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
theorem expansion_record_tails {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X := X) q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (f : X → ℝ) (hf : Continuous f) (O : Set X) (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (Lp a b CE LE d : ℝ) (hLp : 1 ≤ Lp) (ha : 1 < a) (hb : 1 < b)
    (hCE : 0 ≤ CE) (hLE : 0 < LE) (hd : 0 < d)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < Lp*s} u v)
    (k : ℕ → ℕ) (hk : StrictMono k) (x : ℕ → X) (σ : ℕ → ℝ)
    (hx : ∀ i, x i ∈ O) (hσ : ∀ i, 0 < σ i)
    (h : ℕ → X ≃ₜ X) (z₀ pLim : X)
    (hsep : ∀ i, d ≤ dist (x i) z₀)
    (hexp : ∀ i, Expansion (h i) (x i) ((a^(k i))⁻¹) CE LE)
    (hp : Tendsto (fun i => h i z₀) atTop (𝓝 pLim))
    (hescape : Tendsto (fun i => infDist (x i) Oᶜ / ((a^(k i))⁻¹)) atTop atTop)
    (hrec : ∀ i j y, y ∈ O →
      infDist y Oᶜ ^ (q+1) * oscillation f (closedBall y ((a^(k i+j))⁻¹)) ≤
        (b^j)⁻¹ * σ i * infDist (x i) Oᶜ ^ (q+1)) :
    ∀ K : Set X, IsCompact K → pLim ∉ K → ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
      ∀ᶠ i in atTop,
        (∀ z ∈ K, (h i).symm z ∈ O) ∧
        (∀ z ∈ K, |normalized f (h i) (x i) (σ i) z| ≤ M) ∧
        (∀ z ∈ K, ∀ w ∈ K,
          dist (normalized f (h i) (x i) (σ i) z) (normalized f (h i) (x i) (σ i) w) ≤
            H*(dist z w)^(Real.log b/Real.log a)) := by
  intro K hK hKp
  obtain ⟨e,he,hep⟩ := compact_puncture_separation K hK (fun i => h i z₀) pLim hKp hp
  let B := max 1 (CE/(e*d))
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let R := Lp*B
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hLp hB
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hBR : B ≤ R := by dsimp [R]; nlinarith
  let D := LE*B^2
  have hD : 0 < D := mul_pos hLE (pow_pos hB0 2)
  let M := CP*R^q*2^(q+1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let H := max (2^(q+1)*(a*D)^(Real.log b/Real.log a))
    (2*M*D^(Real.log b/Real.log a))
  have hH : 0 ≤ H := (show 0 ≤ 2^(q+1)*(a*D)^(Real.log b/Real.log a) by positivity).trans
    (le_max_left _ _)
  have hr (i : ℕ) : 0 < (a^(k i))⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _)
  have hrt : Tendsto (fun i => (a^(k i))⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hk.tendsto_atTop
  have hsmall : ∀ᶠ i in atTop, R*(a^(k i))⁻¹ ≤ 1 := by
    have ht : Tendsto (fun i => R*(a^(k i))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrt.const_mul R
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  refine ⟨M,H,hM,hH,?_⟩
  filter_upwards [hep,hsmall,hescape.eventually (eventually_ge_atTop (2*R))] with i hi hsmall hdeep
  have hδx : 0 < infDist (x i) Oᶜ :=
    (hO.isClosed_compl.notMem_iff_infDist_pos hOc).mp (by simpa using hx i)
  have hdeep' : 2*R*(a^(k i))⁻¹ ≤ infDist (x i) Oᶜ := (le_div_iff₀ (hr i)).mp hdeep
  have hpre (z : X) (hz : z ∈ K) : dist (x i) ((h i).symm z) ≤ B*(a^(k i))⁻¹ := by
    exact (preimage_distance_bound (h i) (x i) z₀ z _ CE LE e d (hr i) hCE he hd
      (hexp i) hdiam (hsep i) (hi z hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hr i).le)
  have hlip (z : X) (hz : z ∈ K) (w : X) (hw : w ∈ K) :
      dist ((h i).symm z) ((h i).symm w) ≤ D*(a^(k i))⁻¹*dist z w := by
    have hh := inverse_lipschitz_on_preimages (h i) (x i) z w _ CE LE B (hr i) hLE.le
      (hexp i) (hpre z hz) (hpre w hw)
    simpa only [max_eq_right hB] using hh
  have hrec' (j : ℕ) (y : X) (hy : y ∈ O) :
      infDist y Oᶜ^(q+1)*oscillation f (closedBall y ((a^(k i))⁻¹*(a^j)⁻¹)) ≤
        (b^j)⁻¹*σ i*infDist (x i) Oᶜ^(q+1) := by
    simpa only [pow_add,mul_inv_rev,mul_comm] using hrec i j y hy
  obtain ⟨hbound,hdiscrete⟩ := normalized_bounds_at_scale q CP hpack f hf O
    Lp B D ((a^(k i))⁻¹) a b (σ i) hLp hB hD (hr i) ha hb (hσ i)
    hpaths (h i) (x i) K hδx hdeep' hsmall hpre hlip hrec'
  refine ⟨fun z hz => ?_,hbound,?_⟩
  · exact (infDist_comparable O hδx (by
      have hh := hpre z hz
      have hh' := mul_le_mul_of_nonneg_right hBR (hr i).le
      linarith)).1
  · exact global_holder_of_discrete (normalized f (h i) (x i) (σ i)) K
      a b D M (2^(q+1)) ha hb hD hM (by positivity) hbound hdiscrete
end CannonMagnification
open Set Filter Topology Metric
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.Domain ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
namespace CannonMagnification
lemma all_bound_of_eventual (v : ℕ → ℝ) (B : ℝ)
    (h : ∀ᶠ n in atTop, |v n| ≤ B) : ∃ D ≥ 0, ∀ n, |v n| ≤ D := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,hC⟩ := ((Finset.range N).finite_toSet.image (fun n => |v n|)).bddAbove
  refine ⟨max 0 (max C B),le_max_left _ _,fun n => ?_⟩
  by_cases hn : n < N
  · exact (hC (mem_image_of_mem _ (by simpa using hn))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hN n (le_of_not_gt hn)).trans ((le_max_right _ _).trans (le_max_right _ _))
lemma equicontinuous_of_eventual_holder {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] (f : ℕ → C(X,ℝ)) (α : ℝ) (hα : 0 < α)
    (hlocal : ∀ K : Set X, IsCompact K → ∃ C ≥ 0, ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ y ∈ K, dist (f n x) (f n y) ≤ C*(dist x y)^α) :
    Equicontinuous (fun n x => f n x) := by
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  obtain ⟨K,hK,hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨C,_hC,hC⟩ := hlocal K hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  have hfinite : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N, dist (f n x) (f n y) < ε := by
    apply (eventually_all_finset _).mpr
    intro n _hn
    simpa only [Metric.mem_ball,dist_comm] using
      (f n).continuous.continuousAt.eventually (ball_mem_nhds (f n x) hε)
  have ht : Tendsto (fun y => C*(dist x y)^α) (𝓝 x) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hα.le).comp ((continuous_const : Continuous (fun _ : X => x)).dist continuous_id)
    have ht' : Tendsto (fun y => C*(dist x y)^α) (𝓝 x) (𝓝 (C*(dist x x)^α)) :=
      (hc.const_mul C).tendsto x
    simpa only [dist_self,Real.zero_rpow (ne_of_gt hα),mul_zero] using ht'
  filter_upwards [hfinite,hKx,ht.eventually (gt_mem_nhds hε)] with y hfin hy hnear n
  by_cases hn : n < N
  · exact hfin n (by simpa using hn)
  · exact (hN n (le_of_not_gt hn) x (mem_of_mem_nhds hKx) y hy).trans_lt hnear
theorem locally_bounded_holder_subsequence {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X]
    (f : ℕ → C(X,ℝ)) (α : ℝ) (hα : 0 < α)
    (hlocal : ∀ K : Set X, IsCompact K → ∃ C ≥ 0, ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ y ∈ K, dist (f n x) (f n y) ≤ C*(dist x y)^α)
    (hb : ∀ x, ∃ B, ∀ᶠ n in atTop, |f n x| ≤ B) :
    ∃ F : C(X,ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 F) ∧
      ∀ K : Set X, IsCompact K → ∃ C ≥ 0,
        ∀ x ∈ K, ∀ y ∈ K, dist (F x) (F y) ≤ C*(dist x y)^α := by
  classical
  have heq := equicontinuous_of_eventual_holder f α hα hlocal
  have hball (x : X) : ∃ B ≥ 0, ∀ n, |f n x| ≤ B := by
    obtain ⟨B,hB⟩ := hb x
    exact all_bound_of_eventual (fun n => f n x) B hB
  have : T2Space (UniformOnFun X ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hcompact : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(X,ℝ) => (g : X → ℝ)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
    · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      have hindex : ∀ g : range f, ∃ n, f n = g.val := fun g => g.property
      choose index hindex using hindex
      have heq' := heq.comp index
      have heq'' : Equicontinuous (fun g : range f => (g.val : X → ℝ)) := by
        convert heq' using 1
        funext g x
        exact congrArg (fun h : C(X,ℝ) => h x) (hindex g).symm
      exact heq''.equicontinuousOn K
    · intro K _hK x _hx
      obtain ⟨B,_hB,hB⟩ := hball x
      refine ⟨Icc (-B) B,isCompact_Icc,?_⟩
      rintro g ⟨n,rfl⟩
      exact abs_le.mp (hB n)
  obtain ⟨F,_hF,φ,hφ,ht⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨F,φ,hφ,ht,fun K hK => ?_⟩
  obtain ⟨C,hC,hbound⟩ := hlocal K hK
  refine ⟨C,hC,fun x hx y hy => ?_⟩
  apply le_of_tendsto (((continuous_eval_const x).tendsto F |>.comp ht).dist
    ((continuous_eval_const y).tendsto F |>.comp ht))
  exact (hφ.tendsto_atTop.eventually hbound).mono (fun n hn => hn x hx y hy)
end CannonMagnification
namespace CannonMagnification
open Set Metric Filter Topology
theorem punctured_nonconstant_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → C(X,ℝ)) (p : X) (α : ℝ) (hα : 0 < α)
    (htails : ∀ K : Set X, IsCompact K → p ∉ K → ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
      ∀ᶠ n in atTop, (∀ x ∈ K, |f n x| ≤ M) ∧
        (∀ x ∈ K, ∀ y ∈ K, dist (f n x) (f n y) ≤ H*(dist x y)^α))
    (e v : ℝ) (he : 0 < e) (hv : 0 < v)
    (hvariation : ∀ᶠ n in atTop, ∃ x y : X, e ≤ dist x p ∧ e ≤ dist y p ∧
      v ≤ dist (f n x) (f n y)) :
    ∃ F : C(({p}ᶜ : Set X),ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n : ℕ => (f (φ n)).comp ⟨Subtype.val,continuous_subtype_val⟩) atTop (𝓝 F) ∧
      (∀ K : Set ({p}ᶜ : Set X), IsCompact K → ∃ H ≥ 0,
        ∀ x ∈ K, ∀ y ∈ K, dist (F x) (F y) ≤ H*(dist x y)^α) ∧
      (∃ x y, F x ≠ F y) := by
  classical
  let Y := ({p}ᶜ : Set X)
  let : LocallyCompactSpace Y := isClosed_singleton.isOpen_compl.locallyCompactSpace
  let g : ℕ → C(Y,ℝ) := fun n => (f n).comp ⟨Subtype.val,continuous_subtype_val⟩
  have hlocal (K : Set Y) (hK : IsCompact K) : ∃ H ≥ 0, ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ y ∈ K, dist (g n x) (g n y) ≤ H*(dist x y)^α := by
    have hKn : p ∉ Subtype.val '' K := by
      rintro ⟨x,_hx,hx⟩
      exact x.property (by simpa only [mem_singleton_iff] using hx)
    obtain ⟨M,H,_hM,hH,h⟩ := htails _ (hK.image continuous_subtype_val) hKn
    refine ⟨H,hH,h.mono (fun n hn x hx y hy => ?_)⟩
    exact hn.2 x (mem_image_of_mem _ hx) y (mem_image_of_mem _ hy)
  have hb (x : Y) : ∃ M, ∀ᶠ n in atTop, |g n x| ≤ M := by
    have hxn : p ∉ ({x.val} : Set X) := by simpa only [mem_singleton_iff] using Ne.symm (show x.val ≠ p from x.property)
    obtain ⟨M,H,_hM,_hH,h⟩ := htails _ isCompact_singleton hxn
    exact ⟨M,h.mono (fun n hn => hn.1 _ (mem_singleton _))⟩
  obtain ⟨F,φ,hφ,ht,hholder⟩ := locally_bounded_holder_subsequence g α hα hlocal hb
  refine ⟨F,φ,hφ,ht,hholder,?_⟩
  by_contra hnc
  push Not at hnc
  let K : Set X := {x | e ≤ dist x p}
  have hK : IsCompact K := (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hKY : K ⊆ Y := by
    intro x hx
    change x ≠ p
    intro hxp
    have hh : e ≤ dist x p := hx
    rw [hxp,dist_self] at hh
    exact (not_le_of_gt he) hh
  let L : Set Y := Subtype.val ⁻¹' K
  have hL : IsCompact L := by
    apply Subtype.isCompact_iff.mpr
    have heq : Subtype.val '' L = K := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩; exact hz
      · intro hx; exact ⟨⟨x,hKY hx⟩,hx,rfl⟩
    rwa [heq]
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht L hL
  have hclose := Metric.tendstoUniformlyOn_iff.mp hu (v/3) (by positivity)
  obtain ⟨n,hn,hv'⟩ := (hclose.and (hφ.tendsto_atTop.eventually hvariation)).exists
  obtain ⟨x,y,hx,hy,hxy⟩ := hv'
  let x' : Y := ⟨x,hKY hx⟩
  let y' : Y := ⟨y,hKY hy⟩
  have hxx := hn x' hx
  have hyy := hn y' hy
  have hdist := dist_triangle (g (φ n) x') (F x') (g (φ n) y')
  rw [hnc x' y'] at hdist
  have hg : dist (f (φ n) x) (f (φ n) y) < 2*(v/3) := by
    change dist (g (φ n) x') (g (φ n) y') < _
    have heq : dist (g (φ n) x') (F y') = dist (F x') (g (φ n) x') := by rw [hnc x' y',dist_comm]
    rw [heq] at hdist
    simp only [Function.comp_apply] at hxx hyy
    linarith
  linarith
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
lemma oscillation_attained {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (A : Set X) (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ u ∈ A, ∃ v ∈ A, |f u-f v| = oscillation f A := by
  obtain ⟨u,hu,hfu⟩ := (hA.image hf).sSup_mem (hne.image f)
  obtain ⟨v,hv,hfv⟩ := (hA.image hf).sInf_mem (hne.image f)
  refine ⟨u,hu,v,hv,?_⟩
  rw [hfu,hfv]
  exact abs_of_nonneg (oscillation_nonneg hf hA hne)
theorem expansion_record_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X := X) q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (f : X → ℝ) (hf : Continuous f) (O : Set X) (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (Lp a b CE LE d : ℝ) (hLp : 1 ≤ Lp) (ha : 1 < a) (hb : 1 < b)
    (hCE : 0 ≤ CE) (hLE : 0 < LE) (hd : 0 < d)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < Lp*s} u v)
    (k : ℕ → ℕ) (hk : StrictMono k) (x : ℕ → X) (σ : ℕ → ℝ)
    (hx : ∀ i, x i ∈ O) (hσ : ∀ i, 0 < σ i)
    (h : ℕ → X ≃ₜ X) (z₀ pLim : X)
    (hsep : ∀ i, d ≤ dist (x i) z₀)
    (hexp : ∀ i, Expansion (h i) (x i) ((a^(k i))⁻¹) CE LE)
    (hp : Tendsto (fun i => h i z₀) atTop (𝓝 pLim))
    (hescape : Tendsto (fun i => infDist (x i) Oᶜ / ((a^(k i))⁻¹)) atTop atTop)
    (hrec : ∀ i j y, y ∈ O →
      infDist y Oᶜ ^ (q+1) * oscillation f (closedBall y ((a^(k i+j))⁻¹)) ≤
        (b^j)⁻¹ * σ i * infDist (x i) Oᶜ ^ (q+1))
    (hvar : ∀ i, σ i/2 < oscillation f (closedBall (x i) ((a^(k i))⁻¹))) :
    ∃ F : C(({pLim}ᶜ : Set X),ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n : ℕ => (⟨normalized f (h (φ n)) (x (φ n)) (σ (φ n)),
        continuous_normalized f hf _ _ _⟩ : C(X,ℝ)).comp ⟨Subtype.val,continuous_subtype_val⟩)
          atTop (𝓝 F) ∧
      (∀ K : Set ({pLim}ᶜ : Set X), IsCompact K → ∃ H ≥ 0,
        ∀ z ∈ K, ∀ w ∈ K, dist (F z) (F w) ≤ H*(dist z w)^(Real.log b/Real.log a)) ∧
      (∃ z w, F z ≠ F w) := by
  let fn : ℕ → C(X,ℝ) := fun i => ⟨normalized f (h i) (x i) (σ i),continuous_normalized f hf _ _ _⟩
  have ht := expansion_record_tails q CP hCP hpack hdiam f hf O hO hOc Lp a b CE LE d
    hLp ha hb hCE hLE hd hpaths k hk x σ hx hσ h z₀ pLim hsep hexp hp hescape hrec
  let e := d/(4*LE)
  have he : 0 < e := div_pos hd (by positivity)
  have hrt : Tendsto (fun i => (a^(k i))⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hk.tendsto_atTop
  have hvariation : ∀ᶠ i in atTop, ∃ z w : X, e ≤ dist z pLim ∧ e ≤ dist w pLim ∧
      (1:ℝ)/2 ≤ dist (fn i z) (fn i w) := by
    filter_upwards [hrt.eventually (gt_mem_nhds (half_pos hd)),hp.eventually (ball_mem_nhds pLim he)] with i hi hpi
    have hr : 0 < (a^(k i))⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _)
    have hball : (closedBall (x i) ((a^(k i))⁻¹)).Nonempty := ⟨x i,mem_closedBall_self hr.le⟩
    obtain ⟨u,hu,v,hv,huv⟩ := oscillation_attained f hf _ (isCompact_closedBall _ _) hball
    have haway (y : X) (hy : y ∈ closedBall (x i) ((a^(k i))⁻¹)) : e ≤ dist (h i y) pLim := by
      have hh := image_ball_avoids_puncture (h i) (x i) z₀ y _ CE LE d hr hLE hd hi.le
        (hexp i) hdiam (hsep i) (by simpa only [mem_closedBall,dist_comm] using hy)
      have htri := dist_triangle (h i y) pLim (h i z₀)
      have hnear : dist pLim (h i z₀) < e := by simpa only [mem_ball,dist_comm] using hpi
      have hfract : d/(2*LE) = 2*e := by dsimp [e]; ring
      rw [hfract] at hh
      linarith
    refine ⟨h i u,h i v,haway u hu,haway v hv,?_⟩
    change (1:ℝ)/2 ≤ dist (normalized f (h i) (x i) (σ i) (h i u))
      (normalized f (h i) (x i) (σ i) (h i v))
    rw [normalized_dist f (h i) (x i) (σ i) (hσ i), (h i).symm_apply_apply,(h i).symm_apply_apply,huv]
    apply (le_div_iff₀ (hσ i)).mpr
    linarith [hvar i]
  apply punctured_nonconstant_subsequence fn pLim _ (div_pos (Real.log_pos hb) (Real.log_pos ha))
    (fun K hK hKp => ?_) e (1/2) he (by norm_num) hvariation
  obtain ⟨M,H,hM,hH,hest⟩ := ht K hK hKp
  exact ⟨M,H,hM,hH,hest.mono (fun _ hn => hn.2)⟩
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
lemma continuous_oscillation_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) : ∃ B ≥ 0, ∀ A : Set X, IsCompact A → A.Nonempty →
      oscillation f A ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ.image hf.abs).bddAbove
  refine ⟨2*max B 0,by positivity,fun A hA hne => ?_⟩
  apply oscillation_le_of_pairwise f hf A hA hne
  intro x hx y hy
  have hx' : |f x| ≤ max B 0 := (hB (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)
  have hy' : |f y| ≤ max B 0 := (hB (mem_image_of_mem _ (mem_univ y))).trans (le_max_left _ _)
  exact (le_abs_self _).trans ((abs_sub _ _).trans (by linarith))
lemma upper_geometric_of_eventual (A : ℕ → ℝ) (β C : ℝ) (hβ : 0 < β)
    (hA : ∀ᶠ n in atTop, A n ≤ C*β^n) : ∃ D ≥ 0, ∀ n, A n ≤ D*β^n := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  obtain ⟨B,hB⟩ := ((Finset.range N).finite_toSet.image (fun n => A n/β^n)).bddAbove
  refine ⟨max 0 (max B C),le_max_left _ _,fun n => ?_⟩
  by_cases hn : n < N
  · apply (div_le_iff₀ (pow_pos hβ n)).mp
    exact (hB (mem_image_of_mem _ (by simpa using hn))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hN n (le_of_not_gt hn)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right B C).trans (le_max_right _ _)) (pow_pos hβ n).le)
theorem holder_weighted_records {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hpack : PolynomialPacking (X := X) q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (f : X → ℝ) (hf : Continuous f) (O P : Set X) (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (hP : IsCompact P) (hPcon : IsConnected P) (hPO : P ⊆ O)
    (hvary : 0 < oscillation f P)
    (a α s C : ℝ) (ha : 1 < a) (hα : 0 < α) (hs : 0 < s) (hC : 0 ≤ C)
    (hholder : ∀ x ∈ O, ∀ y ∈ closedBall x s, ∀ z ∈ closedBall x s,
      |f y-f z| ≤ C*(dist y z)^α) :
    ∃ b : ℝ, 1 < b ∧ ∃ (k : ℕ → ℕ) (x : ℕ → X) (σ : ℕ → ℝ), StrictMono k ∧
      (∀ i, x i ∈ O ∧ 0 < σ i) ∧
      (∀ i, σ i/2 < oscillation f (closedBall (x i) ((a^(k i))⁻¹))) ∧
      (∀ i j y, y ∈ O →
        infDist y Oᶜ ^ (q+1) * oscillation f (closedBall y ((a^(k i+j))⁻¹)) ≤
          (b^j)⁻¹ * σ i * infDist (x i) Oᶜ ^ (q+1)) ∧
      Tendsto (fun i => infDist (x i) Oᶜ / ((a^(k i))⁻¹)) atTop atTop := by
  let w := fun x => infDist x Oᶜ ^ (q+1)
  let A := fun n : ℕ => weightedOscillation f w O ((a^n)⁻¹)
  let β := (a⁻¹)^α
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hβ : 0 < β := Real.rpow_pos_of_pos (inv_pos.mpr ha0) _
  have hβ1 : β < 1 := Real.rpow_lt_one (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha) hα
  have hβi : 1 < β⁻¹ := (one_lt_inv₀ hβ).mpr hβ1
  obtain ⟨b,hb,hbi⟩ := exists_between hβi
  have hβb : β*b < 1 := by
    have hh := (lt_div_iff₀ hβ).mp (show b < 1/β by simpa only [one_div] using hbi)
    nlinarith
  obtain ⟨B,hB,hBbound⟩ := continuous_oscillation_bound f hf
  have hbound : ∀ x ∈ O, ∀ r, 0 ≤ r → oscillation f (closedBall x r) ≤ B := by
    intro x _hx r hr
    exact hBbound _ (isCompact_closedBall _ _) ⟨x,mem_closedBall_self hr⟩
  have hw (x : X) (hx : x ∈ O) : w x ∈ Icc (0:ℝ) 1 :=
    ⟨(infDist_compl_weight O hO hOc hdiam q x hx).1.le,(infDist_compl_weight O hO hOc hdiam q x hx).2⟩
  obtain ⟨η,hη,hwP⟩ := infDist_compl_compact_lower O P hO hOc hP hPcon.1 hPO q
  have hlower : ∀ n : ℕ, (η*oscillation f P/(max CP 1))*((a^n)⁻¹)^q ≤ A n := by
    intro n
    apply weightedOscillation_lower q CP hpack hdiam f w hf O P hP hPcon hPO hw
      _ hvary le_rfl η hη hwP B hB hbound _ (inv_pos.mpr (pow_pos ha0 _))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ha.le)
  have hrt : Tendsto (fun n : ℕ => (a^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha)
  have hupper : ∀ᶠ n in atTop, A n ≤ (C*2^α)*β^n := by
    filter_upwards [hrt.eventually (gt_mem_nhds hs)] with n hn
    have hr : 0 < (a^n)⁻¹ := inv_pos.mpr (pow_pos ha0 _)
    have hosc (x : X) (hx : x ∈ O) : oscillation f (closedBall x ((a^n)⁻¹)) ≤ C*(2*(a^n)⁻¹)^α := by
      apply oscillation_le_of_pairwise f hf _ (isCompact_closedBall _ _) ⟨x,mem_closedBall_self hr.le⟩
      intro y hy z hz
      have hy' : y ∈ closedBall x s := closedBall_subset_closedBall hn.le hy
      have hz' : z ∈ closedBall x s := closedBall_subset_closedBall hn.le hz
      have hdist : dist y z ≤ 2*(a^n)⁻¹ := by
        have ht := dist_triangle y x z
        have hy'' := mem_closedBall.mp hy
        have hz'' := mem_closedBall.mp hz
        rw [dist_comm x z] at ht
        linarith
      exact (le_abs_self _).trans ((hholder x hx y hy' z hz').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hα.le) hC))
    have hA := (weightedOscillation_bounds f w hf O (hPcon.1.mono hPO) hw _ hr.le
      (C*(2*(a^n)⁻¹)^α) (by positivity) hosc).2.1
    have heq : (C*2^α)*β^n = C*(2*(a^n)⁻¹)^α := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr.le,← inv_pow]
      rw [← Real.rpow_pow_comm (inv_pos.mpr ha0).le]
      dsimp [β]
      ring
    exact hA.trans_eq heq.symm
  obtain ⟨D,hD,hDupper⟩ := upper_geometric_of_eventual A β (C*2^α) hβ hupper
  refine ⟨b,hb,?_⟩
  exact select_weighted_magnifications f hf O hO (hPcon.1.mono hPO) hOc hdiam q a ha β b
    hβ hb hβb (η*oscillation f P/(max CP 1)) D B (by positivity) hD hB hbound hlower hDupper
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
theorem holder_magnification_global {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X := X) q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (f : X → ℝ) (hf : Continuous f) (O P : Set X) (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (hP : IsCompact P) (hPcon : IsConnected P) (hPO : P ⊆ O) (hvary : 0 < oscillation f P)
    (Lp a CE LE : ℝ) (hLp : 1 ≤ Lp) (ha : 1 < a) (hCE : 0 ≤ CE) (hLE : 0 < LE)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < Lp*s} u v)
    (expand : X → ℕ → X ≃ₜ X)
    (hexpand : ∀ x k, Expansion (expand x k) x ((a^k)⁻¹) CE LE)
    (α s C : ℝ) (hα : 0 < α) (hs : 0 < s) (hC : 0 ≤ C)
    (hholder : ∀ x ∈ O, ∀ y ∈ closedBall x s, ∀ z ∈ closedBall x s,
      |f y-f z| ≤ C*(dist y z)^α)
    (z₀ : X) (d : ℝ) (hd : 0 < d) (hsep : ∀ x ∈ O, d ≤ dist x z₀) :
    ∃ b : ℝ, 1 < b ∧ ∃ (k : ℕ → ℕ) (x : ℕ → X) (σ : ℕ → ℝ) (p : X)
      (F : C(({p}ᶜ : Set X),ℝ)), StrictMono k ∧ (∀ i, x i ∈ O ∧ 0 < σ i) ∧
      Tendsto (fun i => expand (x i) (k i) z₀) atTop (𝓝 p) ∧
      Tendsto (fun i => infDist (x i) Oᶜ / ((a^(k i))⁻¹)) atTop atTop ∧
      (∀ K : Set X, IsCompact K → p ∉ K → ∀ᶠ i in atTop,
        ∀ z ∈ K, (expand (x i) (k i)).symm z ∈ O) ∧
      Tendsto (fun i : ℕ => (⟨normalized f (expand (x i) (k i)) (x i) (σ i),
        continuous_normalized f hf _ _ _⟩ : C(X,ℝ)).comp ⟨Subtype.val,continuous_subtype_val⟩)
          atTop (𝓝 F) ∧
      (∀ K : Set ({p}ᶜ : Set X), IsCompact K → ∃ H ≥ 0,
        ∀ z ∈ K, ∀ w ∈ K, dist (F z) (F w) ≤ H*(dist z w)^(Real.log b/Real.log a)) ∧
      (∃ z w, F z ≠ F w) := by
  obtain ⟨b,hb,k,x,σ,hk,hx,hvar,hrec,hescape⟩ := holder_weighted_records q CP hpack hdiam
    f hf O P hO hOc hP hPcon hPO hvary a α s C ha hα hs hC hholder
  obtain ⟨p,_hp,ψ,hψ,hpt⟩ := (isCompact_univ : IsCompact (univ : Set X)).tendsto_subseq
    (fun i => mem_univ (expand (x i) (k i) z₀))
  let k' := k ∘ ψ
  let x' := x ∘ ψ
  let σ' := σ ∘ ψ
  let h' := fun i => expand (x' i) (k' i)
  have hhproj : ∀ i, Expansion (h' i) (x' i) ((a^(k' i))⁻¹) CE LE := fun i => hexpand _ _
  obtain ⟨F,φ,hφ,ht,hFholder,hFvar⟩ := expansion_record_limit q CP hCP hpack hdiam f hf O hO hOc
    Lp a b CE LE d hLp ha hb hCE hLE hd hpaths k' (hk.comp hψ) x' σ'
    (fun i => (hx (ψ i)).1) (fun i => (hx (ψ i)).2) h' z₀ p
    (fun i => hsep _ (hx (ψ i)).1) hhproj hpt (hescape.comp hψ.tendsto_atTop)
    (fun i j y hy => hrec (ψ i) j y hy) (fun i => hvar (ψ i))
  refine ⟨b,hb,k' ∘ φ,x' ∘ φ,σ' ∘ φ,p,F,(hk.comp hψ).comp hφ,
    (fun i => hx (ψ (φ i))),hpt.comp hφ.tendsto_atTop,
    (hescape.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop,?_,ht,hFholder,hFvar⟩
  intro K hK hKp
  obtain ⟨M,H,_hM,_hH,hest⟩ := expansion_record_tails q CP hCP hpack hdiam f hf O hO hOc
    Lp a b CE LE d hLp ha hb hCE hLE hd hpaths k' (hk.comp hψ) x' σ'
    (fun i => (hx (ψ i)).1) (fun i => (hx (ψ i)).2) h' z₀ p
    (fun i => hsep _ (hx (ψ i)).1) hhproj hpt (hescape.comp hψ.tendsto_atTop)
    (fun i j y hy => hrec (ψ i) j y hy) K hK hKp
  exact (hφ.tendsto_atTop.eventually hest).mono (fun _ hn => hn.1)
end CannonMagnification
open Set Metric Topology
namespace CannonMagnification
theorem local_holder_extension {X : Type*} [MetricSpace X] [CompactSpace X]
    (Ω O : Set X) (hΩ : IsOpen Ω) (hOΩ : closure O ⊆ Ω)
    (f : C(Ω,ℝ)) (α : ℝ)
    (hholder : ∀ K : Set X, IsCompact K → K ⊆ Ω → ∃ C ≥ 0,
      ∀ x y : Ω, x.val ∈ K → y.val ∈ K → |f x-f y| ≤ C*(dist x y)^α) :
    ∃ g : C(X,ℝ), ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧
      (∀ x ∈ O, ∀ hx : x ∈ Ω, g x = f ⟨x,hx⟩) ∧
      (∀ x ∈ O, ∀ y ∈ closedBall x s, ∀ z ∈ closedBall x s,
        |g y-g z| ≤ C*(dist y z)^α) := by
  obtain ⟨s,hs,hsΩ⟩ := isClosed_closure.isCompact.exists_cthickening_subset_open hΩ hOΩ
  let K := cthickening s (closure O)
  have hK : IsClosed K := isClosed_cthickening
  let fK : C(K,ℝ) := f.comp ⟨fun x => ⟨x.val,hsΩ x.property⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨g,hg⟩ := fK.exists_extension' hK.isClosedEmbedding_subtypeVal
  have hagree (x : X) (hx : x ∈ K) : g x = f ⟨x,hsΩ hx⟩ := by
    exact congrFun hg ⟨x,hx⟩
  obtain ⟨C,hC,hH⟩ := hholder K hK.isCompact hsΩ
  refine ⟨g,s,C,hs,hC,?_,?_⟩
  · intro x hx hxΩ
    have hxK : x ∈ K := self_subset_cthickening _ (subset_closure hx)
    exact hagree x hxK
  · intro x hx y hy z hz
    have hyK : y ∈ K := closedBall_subset_cthickening (subset_closure hx) s hy
    have hzK : z ∈ K := closedBall_subset_cthickening (subset_closure hx) s hz
    rw [hagree y hyK,hagree z hzK]
    exact hH ⟨y,hsΩ hyK⟩ ⟨z,hsΩ hzK⟩ hyK hzK
end CannonMagnification
namespace CannonMagnification
open CannonCrossEnergy CannonPacking Set Metric Filter Topology
public def onDomain {X : Type*} [TopologicalSpace X] {Ω : Set X} (f : C(Ω,ℝ)) (x : X) : ℝ :=
  by classical exact if h : x ∈ Ω then f ⟨x,h⟩ else 0
lemma onDomain_eq {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (f : C(Ω,ℝ)) (x : X) (hx : x ∈ Ω) : onDomain f x = f ⟨x,hx⟩ := by simp only [onDomain,dif_pos hx]
theorem local_holder_magnification {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ) (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X := X) q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (Ω O P : Set X) (hΩ : IsOpen Ω) (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (hOΩ : closure O ⊆ Ω) (hP : IsCompact P) (hPcon : IsConnected P) (hPO : P ⊆ O)
    (f : C(Ω,ℝ)) (hvary : ∃ u ∈ P, ∃ v ∈ P, onDomain f u ≠ onDomain f v)
    (Lp a CE LE : ℝ) (hLp : 1 ≤ Lp) (ha : 1 < a) (hCE : 0 ≤ CE) (hLE : 0 < LE)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < Lp*s} u v)
    (expand : X → ℕ → X ≃ₜ X)
    (hexpand : ∀ x k, Expansion (expand x k) x ((a^k)⁻¹) CE LE)
    (α : ℝ) (hα : 0 < α)
    (hholder : ∀ K : Set X, IsCompact K → K ⊆ Ω → ∃ C ≥ 0,
      ∀ x y : Ω, x.val ∈ K → y.val ∈ K → |f x-f y| ≤ C*(dist x y)^α)
    (z₀ : X) (d : ℝ) (hd : 0 < d) (hsep : ∀ x ∈ O, d ≤ dist x z₀) :
    ∃ b : ℝ, 1 < b ∧ ∃ (k : ℕ → ℕ) (x : ℕ → X) (σ : ℕ → ℝ) (p : X)
      (F : C(({p}ᶜ : Set X),ℝ)), StrictMono k ∧ (∀ i, x i ∈ O ∧ 0 < σ i) ∧
      Tendsto (fun i => expand (x i) (k i) z₀) atTop (𝓝 p) ∧
      Tendsto (fun i => infDist (x i) Oᶜ / ((a^(k i))⁻¹)) atTop atTop ∧
      (∀ K : Set X, IsCompact K → p ∉ K → ∀ᶠ i in atTop,
        ∀ z ∈ K, (expand (x i) (k i)).symm z ∈ Ω) ∧
      (∀ K : Set ({p}ᶜ : Set X), IsCompact K →
        TendstoUniformlyOn (fun i z => normalized (onDomain f) (expand (x i) (k i))
          (x i) (σ i) z.val) F atTop K) ∧
      (∀ K : Set ({p}ᶜ : Set X), IsCompact K → ∃ H ≥ 0,
        ∀ z ∈ K, ∀ w ∈ K, dist (F z) (F w) ≤ H*(dist z w)^(Real.log b/Real.log a)) ∧
      (∃ z w, F z ≠ F w) := by
  obtain ⟨g,s,C,hs,hC,hagree,hH⟩ := local_holder_extension Ω O hΩ hOΩ f α hholder
  have hOΩ' : O ⊆ Ω := subset_closure.trans hOΩ
  have hgeq (x : X) (hx : x ∈ O) : g x = onDomain f x := by
    rw [onDomain_eq f x (hOΩ' hx)]
    exact hagree x hx (hOΩ' hx)
  have hgvar : 0 < oscillation g P := by
    obtain ⟨u,hu,v,hv,huv⟩ := hvary
    have hne : g u ≠ g v := by simpa only [hgeq u (hPO hu),hgeq v (hPO hv)] using huv
    exact (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (abs_sub_le_oscillation g g.continuous P hP hu hv)
  obtain ⟨b,hb,k,x,σ,p,F,hk,hx,hp,he,hpre,ht,hF,hvar⟩ := holder_magnification_global
    q CP hCP hpack hdiam g g.continuous O P hO hOc hP hPcon hPO hgvar
    Lp a CE LE hLp ha hCE hLE hpaths expand hexpand α s C hα hs hC hH z₀ d hd hsep
  refine ⟨b,hb,k,x,σ,p,F,hk,hx,hp,he,?_,?_,hF,hvar⟩
  · intro K hK hKp
    exact (hpre K hK hKp).mono (fun i hi z hz => hOΩ' (hi z hz))
  · intro K hK
    have hKp : p ∉ Subtype.val '' K := by
      rintro ⟨z,_hz,hz⟩
      exact z.property (by simpa only [mem_singleton_iff] using hz)
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε,
      hpre (Subtype.val '' K) (hK.image continuous_subtype_val) hKp] with i hi hpi z hz
    have heq : normalized (onDomain f) (expand (x i) (k i)) (x i) (σ i) z.val =
        normalized g (expand (x i) (k i)) (x i) (σ i) z.val := by
      unfold normalized
      rw [hgeq _ (hpi _ (mem_image_of_mem _ hz)),hgeq _ (hx i).1]
    rw [heq]
    exact hi z hz
end CannonMagnification
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryHolderMagnificationSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_holder_magnification (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∀ (Ω O P : Set (Boundary D)), IsOpen Ω → IsOpen O → Oᶜ.Nonempty →
    closure O ⊆ Ω → IsCompact P → IsConnected P → P ⊆ O →
    ∀ f : C(Ω,ℝ), (∃ u ∈ P, ∃ v ∈ P, onDomain f u ≠ onDomain f v) →
    ∀ α : ℝ, 0 < α →
    (∀ K : Set (Boundary D), IsCompact K → K ⊆ Ω → ∃ C ≥ 0,
      ∀ x y : Ω, x.val ∈ K → y.val ∈ K → |f x-f y| ≤ C*(dist x y)^α) →
    ∀ (z₀ : Boundary D) (d : ℝ), 0 < d → (∀ x ∈ O, d ≤ dist x z₀) →
    ∃ b : ℝ, 1 < b ∧ ∃ (k : ℕ → ℕ) (x : ℕ → Boundary D) (σ : ℕ → ℝ) (p : Boundary D)
      (F : C(({p}ᶜ : Set (Boundary D)),ℝ)),
      StrictMono k ∧ (∀ i, x i ∈ O ∧ 0 < σ i) ∧
      Tendsto (fun i => boundaryExpansion D hδ (x i) (k i) z₀) atTop (𝓝 p) ∧
      Tendsto (fun i => infDist (x i) Oᶜ / ((Real.exp (2*visualExponent δ)^(k i))⁻¹)) atTop atTop ∧
      (∀ K : Set (Boundary D), IsCompact K → p ∉ K → ∀ᶠ i in atTop,
        ∀ z ∈ K, (boundaryExpansion D hδ (x i) (k i)).symm z ∈ Ω) ∧
      (∀ K : Set ({p}ᶜ : Set (Boundary D)), IsCompact K →
        TendstoUniformlyOn (fun i z => normalized (onDomain f) (boundaryExpansion D hδ (x i) (k i))
          (x i) (σ i) z.val) F atTop K) ∧
      (∀ K : Set ({p}ᶜ : Set (Boundary D)), IsCompact K → ∃ H ≥ 0,
        ∀ z ∈ K, ∀ w ∈ K, dist (F z) (F w) ≤
          H*(dist z w)^(Real.log b/Real.log (Real.exp (2*visualExponent δ)))) ∧
      (∃ z w, F z ≠ F w) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  intro Ω O P hΩ hO hOc hOΩ hP hPcon hPO f hvary α hα hholder z₀ d hd hsep
  obtain ⟨q,CP,_hq,hCP,hpack⟩ := relative_polynomial_packing D hδ
  obtain ⟨Lp,hLp,hpaths⟩ := boundary_controlled_paths D hδ φ
  exact local_holder_magnification q CP hCP.le hpack (boundaryDist_le_one D hδ)
    Ω O P hΩ hO hOc hOΩ hP hPcon hPO f hvary Lp
    (Real.exp (2*visualExponent δ))
    (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))
    (8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))) hLp
    (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ)))
    (by positivity) (by positivity) hpaths (boundaryExpansion D hδ)
    (boundaryExpansion_formula D hδ) α hα hholder z₀ d hd hsep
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


-- === MOD: OAI.Geometry.Cannon.Flows.ContinuousDomain ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
open Set unitInterval
namespace CannonMagnification
open Set Metric Filter Topology
lemma continuousOn_onDomain {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (f : C(Ω,ℝ)) : ContinuousOn (onDomain f) Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  ext x
  exact onDomain_eq f x.val x.property
lemma uniform_onDomain {X : Type*} [MetricSpace X] {Ω : Set X}
    (f : ℕ → X → ℝ) (F : C(Ω,ℝ))
    (hlim : ∀ K : Set Ω, IsCompact K →
      TendstoUniformlyOn (fun i z => f i z.val) F atTop K)
    (K : Set X) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn f (onDomain F) atTop K := by
  let K' : Set Ω := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (by simpa only [Subtype.range_coe] using hKΩ)
  intro u hu
  filter_upwards [hlim K' hK' u hu] with i hi
  intro z hz
  simpa only [onDomain_eq F z (hKΩ hz)] using hi ⟨z,hKΩ hz⟩ hz
end CannonMagnification
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.ThinQuadrilateral ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
lemma thin_quadrilateral (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    {a b c d : V} (p : G.Walk a b) (q : G.Walk b c)
    (r : G.Walk c d) (s : G.Walk d a)
    (hp : p.length = G.dist a b) (hq : q.length = G.dist b c)
    (hr : r.length = G.dist c d) (hs : s.length = G.dist d a)
    {x : V} (hx : x ∈ p.support) :
    ∃ y ∈ q.support ++ r.support ++ s.support, G.dist x y ≤ 2*δ := by
  obtain ⟨t,ht⟩ := hG.exists_walk_length_eq_dist b d
  obtain ⟨y,hy,hxy⟩ := hthin a b d p t s hp ht hs x hx
  rcases List.mem_append.mp hy with hy | hy
  · have htr : t.reverse.length = G.dist d b := by
      simpa [SimpleGraph.dist_comm] using ht
    obtain ⟨z,hz,hyz⟩ := hthin d b c t.reverse q r htr hq hr y (by simpa using hy)
    refine ⟨z, ?_, ?_⟩
    · exact List.mem_append_left _ hz
    · have := @Connected.dist_triangle _ G x y z hG
      omega
  · exact ⟨y, List.mem_append_right _ hy, by omega⟩
theorem asymptotic_rays_asynchronous (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    (r s : ℕ → V) (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j)
    (hs : ∀ i j, G.dist (s i) (s j) = Nat.dist i j)
    (hbounded : ∃ C : ℕ, ∀ n, G.dist (r n) (s n) ≤ C)
    {n : ℕ} (hn : G.dist (r 0) (s 0) + 2*δ < n) :
    ∃ m : ℕ, G.dist (r n) (s m) ≤ 2*δ ∧
      m ≤ n + G.dist (r 0) (s 0) + 2*δ ∧
      n ≤ m + G.dist (r 0) (s 0) + 2*δ := by
  obtain ⟨C,hC⟩ := hbounded
  let N := n+C+2*δ+1
  have hnN : n ≤ N := by dsimp [N]; omega
  let p := raySegment r hr N
  let q := raySegment s hs N
  obtain ⟨u,hu⟩ := hG.exists_walk_length_eq_dist (r N) (s N)
  obtain ⟨v,hv⟩ := hG.exists_walk_length_eq_dist (s 0) (r 0)
  have hp : p.length = G.dist (r 0) (r N) := by simp [p,hr,Nat.dist]
  have hq : q.reverse.length = G.dist (s N) (s 0) := by simp [q,hs,Nat.dist]
  have hrn : r n ∈ p.support := by
    rw [← raySegment_getVert r hr hnN]
    exact Walk.getVert_mem_support _ _
  obtain ⟨y,hy,hd⟩ := thin_quadrilateral hG hthin p u q.reverse v hp hu hq hv hrn
  rcases List.mem_append.mp hy with hy | hy
  · rcases List.mem_append.mp hy with hy | hy
    · have hNy : G.dist (r N) y ≤ C := by
        have he := of_mem_geodesic hG u hu hy
        have hCN := hC N
        omega
      have htri := @Connected.dist_triangle _ G (r N) y (r n) hG
      rw [SimpleGraph.dist_comm (u := y) (v := r n), hr] at htri
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hnN] at htri
      have hN : N = n+C+2*δ+1 := rfl
      omega
    · have hyq : y ∈ q.support := by simpa using hy
      obtain ⟨m,hm,hmb⟩ := Walk.mem_support_iff_exists_getVert.mp hyq
      have hmN : m ≤ N := by simpa [q] using hmb
      have hym : y = s m := by
        rw [← hm]
        exact raySegment_getVert s hs hmN
      rw [hym] at hd
      refine ⟨m,hd,?_,?_⟩
      · have ht₁ := @Connected.dist_triangle _ G (s 0) (r 0) (r n) hG
        have ht₂ := @Connected.dist_triangle _ G (s 0) (r n) (s m) hG
        rw [SimpleGraph.dist_comm (u := s 0) (v := r 0), hr] at ht₁
        rw [hs] at ht₂
        simp only [Nat.dist_zero_left] at ht₁ ht₂
        omega
      · have ht₁ := @Connected.dist_triangle _ G (r 0) (s 0) (s m) hG
        have ht₂ := @Connected.dist_triangle _ G (r 0) (s m) (r n) hG
        rw [hs] at ht₁
        rw [hr, SimpleGraph.dist_comm (u := s m) (v := r n)] at ht₂
        simp only [Nat.dist_zero_left] at ht₁ ht₂
        omega
  · have hy₀ : G.dist y (r 0) ≤ G.dist (r 0) (s 0) := by
      have he := of_mem_geodesic hG v hv hy
      rw [SimpleGraph.dist_comm (u := s 0) (v := r 0)] at he
      omega
    have ht := @Connected.dist_triangle _ G (r n) y (r 0) hG
    rw [hr] at ht
    simp only [Nat.dist_zero_right] at ht
    omega
end CannonGraph
namespace CannonGraph
open SimpleGraph
variable {H : Type*} [Group H] {G : SimpleGraph H}
theorem asymptotic_translate_card_bound (hG : G.Connected)
    (hleft : ∀ a x y : H, G.dist (a*x) (a*y) = G.dist x y)
    {δ : ℕ} (hthin : Thin G δ) (r : ℕ → H) (hr₀ : r 0 = 1)
    (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j)
    (B : Finset H) (hB : ∀ x, G.dist 1 x ≤ 2*δ → x ∈ B)
    (F : Finset H) (t : ℕ)
    (ht : ∀ q ∈ F, G.dist 1 q ≤ t)
    (hfix : ∀ q ∈ F, ∃ C : ℕ, ∀ n, G.dist (q*r n) (r n) ≤ C) :
    F.card ≤ (2*t+4*δ+2) * B.card := by
  classical
  let n := t+2*δ+1
  have hnear : ∀ q : {q // q ∈ F}, ∃ m : ℕ,
      G.dist (q.val*r n) (r m) ≤ 2*δ ∧ m < 2*t+4*δ+2 := by
    intro q
    have hqr : ∀ i j, G.dist (q.val*r i) (q.val*r j) = Nat.dist i j := by
      intro i j
      rw [hleft,hr]
    have hd₀ : G.dist (q.val*r 0) (r 0) = G.dist 1 q.val := by
      rw [hr₀,mul_one,SimpleGraph.dist_comm]
    have hqn : G.dist (q.val*r 0) (r 0) + 2*δ < n := by
      rw [hd₀]
      have := ht q.val q.property
      dsimp [n]
      omega
    obtain ⟨m,hm,hm₁,_⟩ := asymptotic_rays_asynchronous hG hthin
      (fun k => q.val*r k) r hqr hr (hfix q.val q.property) hqn
    refine ⟨m,hm,?_⟩
    rw [hd₀] at hm₁
    have := ht q.val q.property
    dsimp [n] at hm₁
    omega
  choose m hm using hnear
  have hmem : ∀ q : {q // q ∈ F}, (r (m q))⁻¹ * (q.val*r n) ∈ B := by
    intro q
    apply hB
    have he := hleft (r (m q)) 1 ((r (m q))⁻¹ * (q.val*r n))
    simp only [mul_one,mul_inv_cancel_left] at he
    rw [← he, SimpleGraph.dist_comm]
    exact (hm q).1
  let f : {q // q ∈ F} → Fin (2*t+4*δ+2) × {x // x ∈ B} := fun q =>
    (⟨m q,(hm q).2⟩, ⟨(r (m q))⁻¹ * (q.val*r n),hmem q⟩)
  have hf : Function.Injective f := by
    intro q q' he
    have hm' : m q = m q' := congrArg (fun p => p.1.val) he
    have hx : (r (m q))⁻¹ * (q.val*r n) = (r (m q'))⁻¹ * (q'.val*r n) :=
      congrArg (fun p => p.2.val) he
    rw [hm'] at hx
    exact Subtype.ext (mul_right_cancel (mul_left_cancel hx))
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf
end CannonGraph
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.Words ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) (hthin : D.ThinTriangles)
local instance boundaryStabilizerWordsSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_stabilizer_linear (b : Boundary D) :
    ∃ C : ℕ, ∀ (F : Finset G) (t : ℕ),
      (∀ g ∈ F, boundaryTranslate D hthin g b = b) →
      (∀ g ∈ F, D.graph.dist 1 g ≤ t) → F.card ≤ C*(t+1) := by
  classical
  obtain ⟨δ,hδ⟩ := hthin
  let B := (CannonGraph.finite_graph_ball D.connected
    (CannonGraph.finite_cayley_neighbors D.generators) 1 (2*δ)).toFinset
  refine ⟨(4*δ+2)*B.card, ?_⟩
  induction b using Quotient.inductionOn with
  | h r =>
    intro F t hF ht
    have hfix : ∀ q ∈ F, ∃ C : ℕ, ∀ n, D.graph.dist (q*r.val n) (r.val n) ≤ C := by
      intro q hq
      have he : Quotient.mk' (translateRay D ⟨δ,hδ⟩ q r) = (Quotient.mk' r : Boundary D) :=
        hF q hq
      have he' : Asymptotic D (translateRay D ⟨δ,hδ⟩ q r).val r.val := Quotient.exact he
      exact Asymptotic.trans D (Asymptotic.symm D (translateRay_spec D ⟨δ,hδ⟩ q r)) he'
    have hcard := CannonGraph.asymptotic_translate_card_bound D.connected
      D.dist_mul_left hδ r.val r.property.1 r.property.2 B
      (fun x hx => by simpa [B] using hx) F t ht hfix
    calc
      F.card ≤ (2*t+4*δ+2)*B.card := hcard
      _ ≤ ((4*δ+2)*(t+1))*B.card := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((4*δ+2)*B.card)*(t+1) := by ring
end CannonRelease
namespace CannonStabilizer
open Set
private def words {G : Type*} [Group G] [DecidableEq G] (a b : G) : ℕ → Finset G
  | 0 => {1}
  | n+1 => (words a b n).image (a*·) ∪ (words a b n).image (b*·)
private lemma words_preserve {G X : Type*} [Group G] [DecidableEq G]
    [MulAction G X] (a b : G) (T : Set X)
    (ha : ∀ x ∈ T, a • x ∈ T) (hb : ∀ x ∈ T, b • x ∈ T) :
    ∀ n g, g ∈ words a b n → ∀ x ∈ T, g • x ∈ T := by
  intro n
  induction n with
  | zero =>
    intro g hg x hx
    have : g = 1 := by simpa [words] using hg
    simpa [this] using hx
  | succ n ih =>
    intro g hg x hx
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hg
      simpa only [mul_smul] using ha (v • x) (ih v hv x hx)
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hg
      simpa only [mul_smul] using hb (v • x) (ih v hv x hx)
private lemma words_card {G X : Type*} [Group G] [DecidableEq G]
    [MulAction G X] (a b : G) (T U V : Set X) (hne : T.Nonempty)
    (hUT : U ⊆ T) (hVT : V ⊆ T) (hdis : Disjoint U V)
    (ha : ∀ x ∈ T, a • x ∈ U) (hb : ∀ x ∈ T, b • x ∈ V) :
    ∀ n, (words a b n).card = 2^n := by
  have hap : ∀ x ∈ T, a • x ∈ T := fun x hx => hUT (ha x hx)
  have hbp : ∀ x ∈ T, b • x ∈ T := fun x hx => hVT (hb x hx)
  intro n
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have hd : Disjoint ((words a b n).image (a*·)) ((words a b n).image (b*·)) := by
      apply Finset.disjoint_left.mpr
      intro g hga hgb
      obtain ⟨u,hu,he₁⟩ := Finset.mem_image.mp hga
      obtain ⟨v,hv,he₂⟩ := Finset.mem_image.mp hgb
      obtain ⟨x,hx⟩ := hne
      have ha' : g • x ∈ U := by
        rw [← he₁,mul_smul]
        exact ha _ (words_preserve a b T hap hbp n u hu x hx)
      have hb' : g • x ∈ V := by
        rw [← he₂,mul_smul]
        exact hb _ (words_preserve a b T hap hbp n v hv x hx)
      exact Set.disjoint_left.mp hdis ha' hb'
    rw [words,Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h),
      Finset.card_image_of_injective _ (fun x y h => mul_left_cancel h),ih,pow_succ]
    omega
private lemma words_mem {G : Type*} [Group G] [DecidableEq G]
    (E : Subgroup G) (a b : G) (ha : a ∈ E) (hb : b ∈ E) :
    ∀ n g, g ∈ words a b n → g ∈ E := by
  intro n
  induction n with
  | zero =>
    intro g hg
    have : g = 1 := Finset.mem_singleton.mp hg
    subst g
    exact E.one_mem
  | succ n ih =>
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
      exact E.mul_mem ha (ih u hu)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
      exact E.mul_mem hb (ih u hu)
private lemma words_length {G : Type*} [Group G] [DecidableEq G]
    (len : G → ℕ) (h₁ : len 1 = 0)
    (hsub : ∀ g h, len (g*h) ≤ len g + len h) (a b : G) :
    ∀ n g, g ∈ words a b n → len g ≤ n * (len a + len b) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    have : g = 1 := by simpa [words] using hg
    simp [this,h₁]
  | succ n ih =>
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
      have := ih u hu
      have := hsub a u
      rw [Nat.succ_mul]
      omega
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
      have := ih u hu
      have := hsub b u
      rw [Nat.succ_mul]
      omega
lemma exists_exponential_gt_linear (C L : ℕ) : ∃ n : ℕ, C*(n*L+1) < 2^n := by
  let k := C*(L+1)+1
  refine ⟨2*k, ?_⟩
  have hpow := Nat.two_mul_sq_add_one_le_two_pow_two_mul k
  have hk : C*L+1 ≤ k := by dsimp [k]; nlinarith
  have hC : C ≤ k := by dsimp [k]; nlinarith
  have hm := Nat.mul_le_mul_left (2*k) hk
  have hkpos : 0 < k := by dsimp [k]; positivity
  nlinarith
theorem no_disjoint_contractions {G X : Type*} [Group G] [MulAction G X]
    (E : Subgroup G) (len : G → ℕ) (h₁ : len 1 = 0)
    (hsub : ∀ g h, len (g*h) ≤ len g + len h)
    (C : ℕ) (hlinear : ∀ (F : Finset G) (t : ℕ),
      (∀ g ∈ F, g ∈ E) → (∀ g ∈ F, len g ≤ t) → F.card ≤ C*(t+1))
    (a b : G) (haE : a ∈ E) (hbE : b ∈ E)
    (T U V : Set X) (hne : T.Nonempty) (hUT : U ⊆ T) (hVT : V ⊆ T)
    (hdis : Disjoint U V) (ha : ∀ x ∈ T, a • x ∈ U)
    (hb : ∀ x ∈ T, b • x ∈ V) : False := by
  classical
  obtain ⟨n,hn⟩ := exists_exponential_gt_linear C (len a+len b)
  have hc := hlinear (words a b n) (n*(len a+len b))
    (words_mem E a b haE hbE n) (words_length len h₁ hsub a b n)
  rw [words_card a b T U V hne hUT hVT hdis ha hb n] at hc
  omega
public def ContractingDirection {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] (E : Subgroup G) (b x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set X, IsOpen V → b ∈ V →
    ∃ g ∈ E, MapsTo (g • ·) Vᶜ U
theorem contracting_direction_unique {G X : Type*} [Group G] [MulAction G X]
    [MetricSpace X] (E : Subgroup G) (len : G → ℕ) (h₁ : len 1 = 0)
    (hsub : ∀ g h, len (g*h) ≤ len g + len h)
    (C : ℕ) (hlinear : ∀ (F : Finset G) (t : ℕ),
      (∀ g ∈ F, g ∈ E) → (∀ g ∈ F, len g ≤ t) → F.card ≤ C*(t+1))
    {b x y : X} (hxb : x ≠ b) (hyb : y ≠ b)
    (hx : ContractingDirection E b x) (hy : ContractingDirection E b y) : x = y := by
  by_contra hxy
  let r := min (dist x y) (min (dist x b) (dist y b)) / 3
  have hr : 0 < r := div_pos (lt_min (dist_pos.mpr hxy)
    (lt_min (dist_pos.mpr hxb) (dist_pos.mpr hyb))) (by norm_num)
  have hxy' : r+r ≤ dist x y := by
    have := min_le_left (dist x y) (min (dist x b) (dist y b))
    dsimp [r] at *
    linarith
  have hxb' : r+r ≤ dist x b := by
    have := (min_le_right (dist x y) (min (dist x b) (dist y b))).trans
      (min_le_left (dist x b) (dist y b))
    dsimp [r] at *
    linarith
  have hyb' : r+r ≤ dist y b := by
    have := (min_le_right (dist x y) (min (dist x b) (dist y b))).trans
      (min_le_right (dist x b) (dist y b))
    dsimp [r] at *
    linarith
  obtain ⟨g,hg,hgc⟩ := hx (Metric.ball x r) Metric.isOpen_ball
    (Metric.mem_ball_self hr) (Metric.ball b r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨h,hh,hhc⟩ := hy (Metric.ball y r) Metric.isOpen_ball
    (Metric.mem_ball_self hr) (Metric.ball b r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hUT : Metric.ball x r ⊆ (Metric.ball b r)ᶜ :=
    (Metric.ball_disjoint_ball hxb').subset_compl_right
  have hVT : Metric.ball y r ⊆ (Metric.ball b r)ᶜ :=
    (Metric.ball_disjoint_ball hyb').subset_compl_right
  exact no_disjoint_contractions E len h₁ hsub C hlinear g h hg hh
    (Metric.ball b r)ᶜ (Metric.ball x r) (Metric.ball y r)
    ⟨x,hUT (Metric.mem_ball_self hr)⟩ hUT hVT
    (Metric.ball_disjoint_ball hxy') (fun z hz => hgc hz) (fun z hz => hhc hz)
end CannonStabilizer
namespace CannonStabilizer
open CannonMagnification
public abbrev homAction {G X : Type*} [Group G] [TopologicalSpace X]
    (ρ : G →* (X ≃ₜ X)) : MulAction G X where
  smul g x := ρ g x
  one_smul x := by change ρ 1 x = x; rw [map_one]; rfl
  mul_smul g h x := by change ρ (g*h) x = ρ g (ρ h x); rw [map_mul]; rfl
theorem contracting_direction_of_fixed_puncture
    {G X : Type*} [Group G] [MetricSpace X]
    (ρ : G →* (X ≃ₜ X)) (b y : X) (v₀ : G) (v : ℕ → G)
    (x : ℕ → X) (r : ℕ → ℝ) (C L : ℝ)
    (hdiam : ∀ z w : X, dist z w ≤ 1)
    (hC : 0 ≤ C) (hr : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0))
    (hxlim : Tendsto x atTop (𝓝 y)) (hyb : y ≠ b)
    (hexp : ∀ i, Expansion (ρ ((v i)⁻¹)) (x i) (r i) C L)
    (hp : ∀ i, ρ ((v i)⁻¹) b = ρ (v₀⁻¹) b) :
    let _ : MulAction G X := homAction ρ
    ContractingDirection (MulAction.stabilizer G b) b y := by
  let _ : MulAction G X := homAction ρ
  dsimp only [ContractingDirection]
  intro U hU hyU V hV hbV
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU y hyU
  let p := ρ (v₀⁻¹) b
  have h₀ : ρ v₀ p = b := by
    dsimp [p]
    change ((ρ v₀)*(ρ (v₀⁻¹))) b = b
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have hpre : IsOpen ((ρ v₀) ⁻¹' V) := hV.preimage (ρ v₀).continuous
  obtain ⟨e,he,hepre⟩ := Metric.isOpen_iff.mp hpre p (by simpa [h₀] using hbV)
  have hsep : ∀ z ∉ V, e ≤ dist (ρ (v₀⁻¹) z) p := by
    intro z hz
    by_contra hez
    have hmem := hepre (show ρ (v₀⁻¹) z ∈ ball p e by exact lt_of_not_ge hez)
    have hid : ρ v₀ (ρ (v₀⁻¹) z) = z := by
      change ((ρ v₀)*(ρ (v₀⁻¹))) z = z
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    exact hz (by simpa only [Set.mem_preimage,hid] using hmem)
  let d := dist y b / 2
  have hd : 0 < d := div_pos (dist_pos.mpr hyb) (by norm_num)
  have hdlim : Tendsto (fun i => dist (x i) b) atTop (𝓝 (dist y b)) :=
    hxlim.dist tendsto_const_nhds
  have hdlate : ∀ᶠ i in atTop, d ≤ dist (x i) b :=
    (hdlim.eventually (eventually_gt_nhds (show d < dist y b by dsimp [d]; linarith [dist_pos.mpr hyb]))).mono
      (fun _ hi => hi.le)
  have hxlate : ∀ᶠ i in atTop, dist (x i) y < ε/2 :=
    hxlim.eventually (Metric.ball_mem_nhds y (by positivity))
  have hrlim' : Tendsto (fun i => (C/(e*d))*r i) atTop (𝓝 0) := by
    simpa using hrlim.const_mul (C/(e*d))
  have hrlate : ∀ᶠ i in atTop, (C/(e*d))*r i < ε/2 :=
    hrlim'.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨i,hiD,hiX,hiR⟩ := (hdlate.and (hxlate.and hrlate)).exists
  refine ⟨v i * v₀⁻¹, ?_, ?_⟩
  · change ρ (v i * v₀⁻¹) b = b
    rw [map_mul]
    change ρ (v i) (ρ (v₀⁻¹) b) = b
    rw [← hp i]
    change ((ρ (v i))*(ρ ((v i)⁻¹))) b = b
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  · intro z hz
    apply hεU
    have hnear := preimage_distance_bound (ρ ((v i)⁻¹)) (x i) b
      (ρ (v₀⁻¹) z) (r i) C L e d (hr i) hC he hd (hexp i) hdiam hiD
      (by rw [hp i]; exact hsep z hz)
    have hinv : (ρ ((v i)⁻¹)).symm (ρ (v₀⁻¹) z) = ρ (v i * v₀⁻¹) z := by
      rw [map_inv,map_mul]
      rfl
    rw [hinv] at hnear
    change dist (ρ (v i * v₀⁻¹) z) y < ε
    have ht := dist_triangle (ρ (v i * v₀⁻¹) z) (x i) y
    rw [dist_comm (ρ (v i * v₀⁻¹) z) (x i)] at ht
    linarith
end CannonStabilizer
namespace CannonStabilizer
open CannonMagnification
theorem puncture_fibers_finite {G X : Type*} [Group G] [MetricSpace X]
    (ρ : G →* (X ≃ₜ X)) (b : X) (v : ℕ → G) (x : ℕ → X) (r : ℕ → ℝ)
    (C L : ℝ) (hdiam : ∀ z w : X, dist z w ≤ 1)
    (hC : 0 ≤ C) (hr : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0))
    (hexp : ∀ i, Expansion (ρ ((v i)⁻¹)) (x i) (r i) C L)
    (K : Set X) (hK : IsCompact K) (hxK : ∀ i, x i ∈ K) (hbK : b ∉ K)
    (hgood : let _ : MulAction G X := homAction ρ
      ∀ y ∈ K, ¬ ContractingDirection (MulAction.stabilizer G b) b y) :
    ∀ p : X, {i | ρ ((v i)⁻¹) b = p}.Finite := by
  let _ : MulAction G X := homAction ρ
  intro p
  by_contra hfin
  have hinf : Set.Infinite {i | ρ ((v i)⁻¹) b = p} := hfin
  obtain ⟨s,hs,hsp⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr hinf)
  obtain ⟨y,hy,t,ht,hyLim⟩ := hK.tendsto_subseq (fun i => hxK (s i))
  have hp : ∀ i, ρ ((v (s (t i)))⁻¹) b = ρ ((v (s (t 0)))⁻¹) b :=
    fun i => (hsp (t i)).trans (hsp (t 0)).symm
  have hyb : y ≠ b := fun h => hbK (h ▸ hy)
  have hc := contracting_direction_of_fixed_puncture ρ b y (v (s (t 0)))
    (fun i => v (s (t i))) (fun i => x (s (t i))) (fun i => r (s (t i)))
    C L hdiam hC (fun i => hr (s (t i)))
    (hrlim.comp (hs.comp ht).tendsto_atTop) hyLim hyb (fun i => hexp (s (t i))) hp
  exact hgood y hy hc
theorem injective_subsequence_of_finite_fibers {X : Type*} (p : ℕ → X)
    (hfib : ∀ x : X, {i | p i = x}.Finite) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Function.Injective (p ∘ s) := by
  classical
  have hRange : (range p).Infinite := by
    intro hfin
    have hU : (univ : Set ℕ).Finite := Set.Finite.of_finite_fibers p
      (by simpa using hfin) (by intro x _; exact (hfib x).subset (by intro i hi; exact hi.2))
    exact Set.infinite_univ hU
  let e := hRange.natEmbedding (range p)
  have hp : ∀ i : ℕ, ∃ n : ℕ, p n = (e i).val := fun i => (e i).property
  choose f hf using hp
  have hpf : Function.Injective (p ∘ f) := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    exact (hf i).symm.trans (h.trans (hf j))
  have hfij : Function.Injective f := fun i j h => hpf (congrArg p h)
  obtain ⟨s,hs,hfs⟩ := strictMono_subseq_of_tendsto_atTop hfij.nat_tendsto_atTop
  exact ⟨f ∘ s,hfs,hpf.comp hs.injective⟩
end CannonStabilizer
open Set unitInterval
namespace CannonVariation
open Filter Topology Metric
public def NonconstantAt {X : Type*} [TopologicalSpace X] (F : X → ℝ) (x : X) : Prop :=
  ¬ ∀ᶠ y in 𝓝 x, F y = F x
theorem path_meets_variation {X : Type*} [TopologicalSpace X] (F : X → ℝ)
    {x y : X} (p : Path x y) (hxy : F x ≠ F y) :
    ∃ z ∈ range p, NonconstantAt F z := by
  by_contra h
  push Not at h
  have hlc : IsLocallyConstant (fun t : I => F (p t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro t
    have ht : ∀ᶠ z in 𝓝 (p t), F z = F (p t) := not_not.mp (h (p t) (mem_range_self t))
    exact p.continuous.continuousAt.tendsto.eventually ht
  have he := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (0 : I)) (mem_univ (1 : I))
  exact hxy (by simpa using he)
lemma nonconstantAt_normalize {X : Type*} [TopologicalSpace X] (F : X → ℝ)
    (A sig : ℝ) (hsig : sig ≠ 0) (x : X) :
    NonconstantAt (fun z => (F z - A) / sig) x ↔ NonconstantAt F x := by
  simp only [NonconstantAt, div_left_inj' hsig, sub_left_inj]
theorem value_subpath {X : Type*} [TopologicalSpace X] (F : X → ℝ)
    {x y : X} (p : Path x y) (hF : ContinuousOn F (range p))
    (a b : ℝ) (hab : a < b) (hxa : F x ≤ a) (hby : b ≤ F y) :
    ∃ v w : X, ∃ q : Path v w, range q ⊆ range p ∧ F v = a ∧ F w = b ∧
      ∀ z ∈ range q, F z ∈ Icc a b := by
  have hc : Continuous (fun t => F (p t)) := hF.comp_continuous p.continuous (fun t => mem_range_self t)
  obtain ⟨s,t,hst,hs,ht,hbt⟩ := CannonAnnular.radial_subinterval
    (fun t => F (p t)) hc a b hab (by simpa using hxa) (by simpa using hby)
  refine ⟨p s,p t,p.subpath s t,?_,hs,ht,?_⟩
  · rw [Path.range_subpath_of_le _ _ _ hst.le]
    exact image_subset_range _ _
  · intro z hz
    rw [Path.range_subpath_of_le _ _ _ hst.le] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact hbt u hu
end CannonVariation
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.NormalizedComparison ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
open Set unitInterval
namespace CannonSecondMagnification
open Filter Topology Metric CannonVariation
theorem normalized_comparison {X : Type*} [TopologicalSpace X]
    (W : ℕ → X → ℝ) (p : ℕ → X) (A sig : ℕ → ℝ)
    (hsig : ∀ i, sig i ≠ 0)
    (hc : ∀ i j, p i ≠ p j → ∀ x, x ≠ p i → x ≠ p j →
      NonconstantAt (W i) x → W j x = W j (p i)) :
    ∀ i j, p i ≠ p j → ∀ x, x ≠ p i → x ≠ p j →
      NonconstantAt (fun z => (W i z - A i) / sig i) x →
      (W j x - A j) / sig j = (W j (p i) - A j) / sig j := by
  intro i j hij x hxi hxj hx
  rw [hc i j hij x hxi hxj ((nonconstantAt_normalize _ _ _ (hsig i) _).mp hx)]
theorem impossible_nonconstant_limit {X : Type*} [MetricSpace X]
    (F : ℕ → X → ℝ) (p : ℕ → X) (b : X) (W : X → ℝ)
    (hp : Tendsto p atTop (𝓝 b)) (hinj : Function.Injective p)
    (hW : ContinuousOn W ({b}ᶜ : Set X))
    (hlim : ∀ K : Set X, IsCompact K → b ∉ K → TendstoUniformlyOn F W atTop K)
    (hcomp : ∀ i j, p i ≠ p j → ∀ x, x ≠ p i → x ≠ p j →
      NonconstantAt (F i) x → F j x = F j (p i))
    {v w : X} (q : Path v w) (hqb : b ∉ range q) (hvar : W v < W w) : False := by
  let d := (W w - W v) / 5
  have hd : 0 < d := div_pos (sub_pos.mpr hvar) (by norm_num)
  have hWr : ContinuousOn W (range q) := hW.mono (by
    intro x hx hxb
    exact hqb (hxb ▸ hx))
  obtain ⟨v₁,w₁,q₁,hq₁,hv₁,hw₁,hW₁⟩ := value_subpath W q hWr
    (W v + d) (W v + 2*d) (by linarith) (by linarith) (by dsimp [d]; linarith)
  obtain ⟨v₂,w₂,q₂,hq₂,hv₂,hw₂,hW₂⟩ := value_subpath W q hWr
    (W v + 3*d) (W v + 4*d) (by linarith) (by linarith) (by dsimp [d]; linarith)
  let K := range q₁ ∪ range q₂
  have hK : IsCompact K := (isCompact_range q₁.continuous).union (isCompact_range q₂.continuous)
  have hbK : b ∉ K := by
    rintro (hb | hb)
    · exact hqb (hq₁ hb)
    · exact hqb (hq₂ hb)
  have havoid : ∀ᶠ n in atTop, p n ∉ K := hp.eventually (hK.isClosed.isOpen_compl.mem_nhds hbK)
  have he : ∀ᶠ n in atTop, ∀ z ∈ K, |W z - F n z| < d/4 := by
    simpa only [Real.dist_eq] using (Metric.tendstoUniformlyOn_iff.mp (hlim K hK hbK) (d/4) (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (havoid.and he)
  let i := N
  let j := N+1
  have hi := hN i le_rfl
  have hj := hN j (Nat.le_succ N)
  have hv₁K : v₁ ∈ K := Or.inl (q₁.source_mem_range)
  have hw₁K : w₁ ∈ K := Or.inl (q₁.target_mem_range)
  have hv₂K : v₂ ∈ K := Or.inr (q₂.source_mem_range)
  have hw₂K : w₂ ∈ K := Or.inr (q₂.target_mem_range)
  have hi₁ : F i v₁ < F i w₁ := by
    have ha := (abs_lt.mp (hi.2 v₁ hv₁K))
    have hb := (abs_lt.mp (hi.2 w₁ hw₁K))
    rw [hv₁] at ha
    rw [hw₁] at hb
    linarith
  have hi₂ : F i v₂ < F i w₂ := by
    have ha := (abs_lt.mp (hi.2 v₂ hv₂K))
    have hb := (abs_lt.mp (hi.2 w₂ hw₂K))
    rw [hv₂] at ha
    rw [hw₂] at hb
    linarith
  obtain ⟨z₁,hz₁,hz₁var⟩ := path_meets_variation (F i) q₁ hi₁.ne
  obtain ⟨z₂,hz₂,hz₂var⟩ := path_meets_variation (F i) q₂ hi₂.ne
  have hz₁K : z₁ ∈ K := Or.inl hz₁
  have hz₂K : z₂ ∈ K := Or.inr hz₂
  have hpi : p i ≠ p j := fun h => (Nat.ne_add_one N) (hinj h)
  have he₁ := hcomp i j hpi z₁ (fun h => hi.1 (h ▸ hz₁K)) (fun h => hj.1 (h ▸ hz₁K)) hz₁var
  have he₂ := hcomp i j hpi z₂ (fun h => hi.1 (h ▸ hz₂K)) (fun h => hj.1 (h ▸ hz₂K)) hz₂var
  have heq : F j z₁ = F j z₂ := he₁.trans he₂.symm
  have hb₁ := (hW₁ z₁ hz₁).2
  have hb₂ := (hW₂ z₂ hz₂).1
  have ha := abs_lt.mp (hj.2 z₁ hz₁K)
  have hb := abs_lt.mp (hj.2 z₂ hz₂K)
  linarith
end CannonSecondMagnification
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.IntervalAvoiding ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
open Set unitInterval
namespace CannonVariation
open Set Metric Filter Topology
lemma exists_interval_avoiding {u v : ℝ} (huv : u < v) (z : ℝ) :
    ∃ a d ε : ℝ, u < a ∧ a < d ∧ d < v ∧ 0 < ε ∧
      ∀ t ∈ Icc a d, ε ≤ |t-z| := by
  by_cases hz : z ≤ (u+v)/2
  · refine ⟨(u+3*v)/4,(u+7*v)/8,(v-u)/4,by linarith,by linarith,
      by linarith,by linarith,?_⟩
    intro t ht
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  · have hz' : (u+v)/2 ≤ z := (lt_of_not_ge hz).le
    refine ⟨(7*u+v)/8,(3*u+v)/4,(v-u)/4,by linarith,by linarith,
      by linarith,by linarith,?_⟩
    intro t ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]
theorem variation_region_avoiding {X : Type*} [MetricSpace X]
    (W : X → ℝ) (b c : X) (hW : ContinuousOn W ({b}ᶜ : Set X))
    {v w : X} (q : Path v w) (hqb : b ∉ range q) (hvar : W v < W w) :
    ∃ O P : Set X, IsOpen O ∧ Oᶜ.Nonempty ∧ IsCompact P ∧ IsConnected P ∧
      P ⊆ O ∧ closure O ⊆ ({b}ᶜ : Set X) ∧ c ∉ closure O ∧
      (∃ u ∈ P, ∃ v ∈ P, W u ≠ W v) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ x ∈ O, d ≤ dist x b := by
  obtain ⟨a,d,ε,hva,had,hdw,hε,havoid⟩ := exists_interval_avoiding hvar (W c)
  have hWr : ContinuousOn W (range q) := hW.mono (by
    intro x hx hxb
    exact hqb (hxb ▸ hx))
  obtain ⟨u,z,p,hpq,hu,hz,hslab⟩ := value_subpath W q hWr a d had hva.le hdw.le
  let P := range p
  have hP : IsCompact P := isCompact_range p.continuous
  have hbP : b ∉ P := fun h => hqb (hpq h)
  have hcP : c ∉ P := by
    intro hc
    have he := havoid (W c) (hslab c hc)
    simp only [sub_self,abs_zero] at he
    linarith
  let U : Set X := {b}ᶜ ∩ {c}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hPU : P ⊆ U := by
    intro x hx
    exact ⟨fun h => hbP (h ▸ hx),fun h => hcP (h ▸ hx)⟩
  obtain ⟨O,hO,hPO,hOU⟩ := hP.exists_isOpen_closure_subset
    (hU.mem_nhdsSet.mpr hPU)
  have hbO : b ∉ closure O := fun h => (hOU h).1 rfl
  have hOne : (closure O).Nonempty := ⟨u,subset_closure (hPO p.source_mem_range)⟩
  have hdpos : 0 < infDist b (closure O) :=
    isClosed_closure.notMem_iff_infDist_pos hOne |>.mp hbO
  refine ⟨O,P,hO,⟨b,fun h => hbO (subset_closure h)⟩,hP,
    (isConnected_range p.continuous),hPO,(fun x hx => (hOU hx).1),
    (fun h => (hOU h).2 rfl),⟨u,p.source_mem_range,z,p.target_mem_range,?_⟩,
    infDist b (closure O),hdpos,?_⟩
  · rw [hu,hz]
    exact had.ne
  · intro x hx
    exact (infDist_le_dist_of_mem (subset_closure hx)).trans_eq (dist_comm b x)
end CannonVariation
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.OrderedVariationPath ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
open Set unitInterval
namespace CannonVariation
open Set
lemma ordered_variation_path {X : Type*} [TopologicalSpace X]
    (Ω : Set X) (hΩ : IsPathConnected Ω) (W : X → ℝ)
    (hvar : ∃ v ∈ Ω, ∃ w ∈ Ω, W v ≠ W w) :
    ∃ v w : X, ∃ q : Path v w, range q ⊆ Ω ∧ W v < W w := by
  obtain ⟨v,hv,w,hw,hvw⟩ := hvar
  have hj := hΩ.joinedIn v hv w hw
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · exact ⟨v,w,hj.somePath,by rintro x ⟨t,rfl⟩; exact hj.somePath_mem t,hlt⟩
  · exact ⟨w,v,hj.symm.somePath,by rintro x ⟨t,rfl⟩; exact hj.symm.somePath_mem t,hgt⟩
end CannonVariation
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryPuncturedPathConnected ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Topology
open Set MeasureTheory
open scoped BigOperators
open scoped NNReal ENNReal
open Set Metric
open Set Filter Topology
open Set Filter Topology Metric
open Set Metric Topology
open Set unitInterval
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonStabilizer CannonVariation Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryPuncturedPathConnectedSetoid : Setoid (BasedRay D) := raySetoid D
omit [DiscreteTopology G] in
lemma boundary_punctured_pathConnected (φ : Boundary D ≃ₜ SphereTwo) (p : Boundary D) :
    IsPathConnected ({p}ᶜ : Set (Boundary D)) := by
  have hh := (CannonPaths.sphere_punctured_pathConnected (φ p)).image φ.symm.continuous
  convert hh using 1
  ext z
  constructor
  · intro hz
    refine ⟨φ z,?_,φ.symm_apply_apply z⟩
    exact fun h => hz (φ.injective h)
  · rintro ⟨w,hw,hwz⟩ heq
    apply hw
    apply φ.symm.injective
    change z = p at heq
    simpa only [φ.symm_apply_apply] using hwz.trans heq
theorem boundary_second_magnification_obstruction (φ : Boundary D ≃ₜ SphereTwo)
    (b : Boundary D) :
    let _ := visualMetricSpace D hδ
    ∀ (W : C(({b}ᶜ : Set (Boundary D)),ℝ)) (α : ℝ), 0 < α →
    (∀ K : Set (Boundary D), IsCompact K → K ⊆ ({b}ᶜ : Set (Boundary D)) → ∃ C ≥ 0,
      ∀ x y : ({b}ᶜ : Set (Boundary D)), x.val ∈ K → y.val ∈ K →
        |W x-W y| ≤ C*(dist x y)^α) →
    (∃ z w, W z ≠ W w) →
    (∀ s t : G, boundaryTranslate D ⟨δ,hδ⟩ s b ≠ boundaryTranslate D ⟨δ,hδ⟩ t b →
      ∀ z, z ≠ boundaryTranslate D ⟨δ,hδ⟩ s b → z ≠ boundaryTranslate D ⟨δ,hδ⟩ t b →
        NonconstantAt (fun z => onDomain W (boundaryTranslate D ⟨δ,hδ⟩ s⁻¹ z)) z →
        onDomain W (boundaryTranslate D ⟨δ,hδ⟩ t⁻¹ z) =
          onDomain W (boundaryTranslate D ⟨δ,hδ⟩ t⁻¹ (boundaryTranslate D ⟨δ,hδ⟩ s b))) → False := by
  let _ := visualMetricSpace D hδ
  dsimp only
  intro W α hα hholder hvar hcomp
  let ρ := boundaryAction D ⟨δ,hδ⟩
  let _ : MulAction G (Boundary D) := homAction ρ
  let E := MulAction.stabilizer G b
  obtain ⟨CG,hCG⟩ := boundary_stabilizer_linear D ⟨δ,hδ⟩ b
  have hlin : ∀ (F : Finset G) (t : ℕ), (∀ g ∈ F, g ∈ E) →
      (∀ g ∈ F, D.graph.dist 1 g ≤ t) → F.card ≤ CG*(t+1) := by
    intro F t hF ht
    exact hCG F t hF ht
  have hsub (g h : G) : D.graph.dist 1 (g*h) ≤ D.graph.dist 1 g + D.graph.dist 1 h := by
    calc
      _ ≤ D.graph.dist 1 g + D.graph.dist g (g*h) := D.connected.dist_triangle
      _ = _ := by rw [show D.graph.dist g (g*h) = D.graph.dist 1 h from
        by simpa only [mul_one] using D.dist_mul_left g 1 h]
  have hexcept : ∃ c : Boundary D, ∀ y, y ≠ b → ContractingDirection E b y → y = c := by
    by_cases he : ∃ c, c ≠ b ∧ ContractingDirection E b c
    · obtain ⟨c,hcb,hc⟩ := he
      refine ⟨c,fun y hy hdir => ?_⟩
      exact contracting_direction_unique E (D.graph.dist 1) (by simp) hsub CG hlin hy hcb hdir hc
    · refine ⟨b,fun y hy hdir => ?_⟩
      exact (he ⟨y,hy,hdir⟩).elim
  obtain ⟨c,hc⟩ := hexcept
  have hW : ContinuousOn (onDomain W) ({b}ᶜ : Set (Boundary D)) := continuousOn_onDomain W
  have hvar' : ∃ v ∈ ({b}ᶜ : Set (Boundary D)), ∃ w ∈ ({b}ᶜ : Set (Boundary D)),
      onDomain W v ≠ onDomain W w := by
    obtain ⟨v,w,hvw⟩ := hvar
    exact ⟨v.val,v.property,w.val,w.property,by simpa only [onDomain_eq _ _ v.property,onDomain_eq _ _ w.property] using hvw⟩
  obtain ⟨v₀,w₀,q,hq,hqw⟩ := ordered_variation_path _ (boundary_punctured_pathConnected D φ b)
    (onDomain W) hvar'
  have hbq : b ∉ range q := fun h => hq h rfl
  obtain ⟨O,P,hO,hOc,hP,hPc,hPO,hOb,hcO,hPv,d,hd,hdb⟩ :=
    variation_region_avoiding (onDomain W) b c hW q hbq hqw
  have hgood : ∀ y ∈ closure O, ¬ ContractingDirection E b y := by
    intro y hy hdir
    have hyb : y ≠ b := hOb hy
    exact hcO ((hc y hyb hdir) ▸ hy)
  obtain ⟨β,hβ,k,x,sig,p,F,hk,hx,hp,_hescape,_hdom,hFlim,_hFholder,hFvar⟩ :=
    boundary_holder_magnification D hδ φ {b}ᶜ O P isClosed_singleton.isOpen_compl hO hOc hOb
      hP hPc hPO W hPv α hα hholder b d hd hdb
  let v : ℕ → G := fun i => (boundaryBasedRay D (x i)).val (k i)
  let r : ℕ → ℝ := fun i => (Real.exp (2*visualExponent δ)^(k i))⁻¹
  let CE := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  have ha : 1 < Real.exp (2*visualExponent δ) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hk.tendsto_atTop
  have hfib := puncture_fibers_finite ρ b v x r CE LE (boundaryDist_le_one D hδ)
    (by dsimp [CE]; positivity) hr hrlim
    (fun i => boundaryExpansion_formula D hδ (x i) (k i)) (closure O) isClosed_closure.isCompact
    (fun i => subset_closure (hx i).1) (fun h => hOb h rfl) hgood
  obtain ⟨s,hs,hinj⟩ := injective_subsequence_of_finite_fibers (fun i => ρ ((v i)⁻¹) b) hfib
  let H : ℕ → Boundary D → ℝ := fun i =>
    normalized (onDomain W) (boundaryExpansion D hδ (x (s i)) (k (s i))) (x (s i)) (sig (s i))
  have hHcomp : ∀ i j, ρ ((v (s i))⁻¹) b ≠ ρ ((v (s j))⁻¹) b →
      ∀ z, z ≠ ρ ((v (s i))⁻¹) b → z ≠ ρ ((v (s j))⁻¹) b →
        NonconstantAt (H i) z → H j z = H j (ρ ((v (s i))⁻¹) b) := by
    intro i j hij z hzi hzj hz
    apply congrArg (fun a : ℝ => a / sig (s j))
    apply sub_left_inj.mpr
    exact hcomp ((v (s i))⁻¹) ((v (s j))⁻¹) hij z hzi hzj
      ((nonconstantAt_normalize _ _ _ (hx (s i)).2.ne' z).mp hz)
  have hHlim : ∀ K : Set (Boundary D), IsCompact K → p ∉ K →
      TendstoUniformlyOn H (onDomain F) atTop K := by
    intro K hK hpK
    have hh := uniform_onDomain
      (fun i => normalized (onDomain W) (boundaryExpansion D hδ (x i) (k i)) (x i) (sig i))
      F hFlim K hK (by intro z hz hzp; exact hpK (hzp ▸ hz))
    intro u hu
    exact hs.tendsto_atTop.eventually (hh u hu)
  have hFvar' : ∃ v ∈ ({p}ᶜ : Set (Boundary D)), ∃ w ∈ ({p}ᶜ : Set (Boundary D)),
      onDomain F v ≠ onDomain F w := by
    obtain ⟨v,w,hvw⟩ := hFvar
    exact ⟨v.val,v.property,w.val,w.property,by simpa only [onDomain_eq _ _ v.property,onDomain_eq _ _ w.property] using hvw⟩
  obtain ⟨v₁,w₁,q₁,hq₁,hq₁w⟩ := ordered_variation_path _ (boundary_punctured_pathConnected D φ p)
    (onDomain F) hFvar'
  exact CannonSecondMagnification.impossible_nonconstant_limit H
    (fun i => ρ ((v (s i))⁻¹) b) p (onDomain F) (hp.comp hs.tendsto_atTop) hinj
    (continuousOn_onDomain F) hHlim hHcomp q₁ (fun h => hq₁ h rfl) hq₁w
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


-- === MOD: OAI.Geometry.Cannon.Energy.MeshEnergySumFilter ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonApprox
open scoped Classical
open Set Metric CannonCrossEnergy
lemma meshEnergy_eq_sum_filter {X ι : Type*} [MetricSpace X] [Fintype ι]
    (p : ι → X) (r J : ℝ) (F : X → ℝ) (K : Set X) :
    meshEnergy p r J F K = ∑ i ∈ Finset.univ.filter
      (fun i => (ball (p i) (2*r) ∩ K).Nonempty),
      (oscillation F (closedBall (p i) (J*r)))^2 := by
  classical
  simpa only [meshEnergy, Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
    (s := Finset.univ) (p := fun i => (ball (p i) (2*r) ∩ K).Nonempty)
    (f := fun i => (oscillation F (closedBall (p i) (J*r)))^2))
lemma meshEnergy_mono_set {X ι : Type*} [MetricSpace X] [Fintype ι]
    (p : ι → X) (r J : ℝ) (F : X → ℝ) {K L : Set X} (hKL : K ⊆ L) :
    meshEnergy p r J F K ≤ meshEnergy p r J F L := by
  classical
  rw [meshEnergy_eq_sum_filter,meshEnergy_eq_sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi.mono (inter_subset_inter_right _ hKL)
  · intro i _ _
    exact sq_nonneg _
lemma oscillation_mono_of_bounded {X : Type*} (f : X → ℝ)
    (hhi : BddAbove (range f)) (hlo : BddBelow (range f))
    {A B : Set X} (hA : A.Nonempty) (hAB : A ⊆ B) :
    0 ≤ oscillation f A ∧ oscillation f A ≤ oscillation f B := by
  have hAn := hA.image f
  have hhiA := hhi.mono (image_subset_range f A)
  have hloA := hlo.mono (image_subset_range f A)
  have hhiB := hhi.mono (image_subset_range f B)
  have hloB := hlo.mono (image_subset_range f B)
  exact ⟨sub_nonneg.mpr (csInf_le_csSup hAn hloA hhiA),
    sub_le_sub (csSup_le_csSup hhiB hAn (image_mono hAB))
      (csInf_le_csInf hloB hAn (image_mono hAB))⟩
lemma meshEnergy_mono_radius {X ι : Type*} [MetricSpace X] [Fintype ι]
    (p : ι → X) (r : ℝ) (hr : 0 ≤ r) (F : X → ℝ)
    (hhi : BddAbove (range F)) (hlo : BddBelow (range F))
    (K : Set X) {J T : ℝ} (hJ : 0 ≤ J) (hJT : J ≤ T) :
    meshEnergy p r J F K ≤ meshEnergy p r T F K := by
  classical
  apply Finset.sum_le_sum
  intro i _
  have hh := oscillation_mono_of_bounded F hhi hlo
    (nonempty_closedBall.mpr (mul_nonneg hJ hr) :
      (closedBall (p i.val) (J*r)).Nonempty)
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hJT hr))
  exact pow_le_pow_left₀ hh.1 hh.2 2
end CannonApprox
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.AffineRangeBounded ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
open Set Metric Filter Topology
namespace CannonApprox
open Set Metric Filter Topology CannonCrossEnergy
lemma affine_range_bounded {X : Type*} (F : X → ℝ)
    (hhi : BddAbove (range F)) (hlo : BddBelow (range F))
    (c σ : ℝ) (hσ : 0 < σ) :
    BddAbove (range (fun x => (F x-c)/σ)) ∧ BddBelow (range (fun x => (F x-c)/σ)) := by
  obtain ⟨A,hA⟩ := hhi
  obtain ⟨B,hB⟩ := hlo
  constructor
  · refine ⟨(A-c)/σ,?_⟩
    rintro _ ⟨x,rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hA (mem_range_self x)) c) hσ.le
  · refine ⟨(B-c)/σ,?_⟩
    rintro _ ⟨x,rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hB (mem_range_self x)) c) hσ.le
lemma oscillation_affine_le {X : Type*} (F : X → ℝ)
    (hhi : BddAbove (range F)) (hlo : BddBelow (range F))
    (c σ : ℝ) (hσ : 0 < σ) (A : Set X) (hA : A.Nonempty) :
    0 ≤ oscillation (fun x => (F x-c)/σ) A ∧
      oscillation (fun x => (F x-c)/σ) A ≤ oscillation F A/σ := by
  have hbounded := affine_range_bounded F hhi hlo c σ hσ
  refine ⟨(oscillation_mono_of_bounded _ hbounded.1 hbounded.2 hA Subset.rfl).1,?_⟩
  have hupper : sSup ((fun x => (F x-c)/σ) '' A) ≤ (sSup (F '' A)-c)/σ := by
    apply csSup_le (hA.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (le_csSup (hhi.mono (image_subset_range F A)) (mem_image_of_mem F hx)) c) hσ.le
  have hlower : (sInf (F '' A)-c)/σ ≤ sInf ((fun x => (F x-c)/σ) '' A) := by
    apply le_csInf (hA.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (csInf_le (hlo.mono (image_subset_range F A)) (mem_image_of_mem F hx)) c) hσ.le
  calc
    _ ≤ (sSup (F '' A)-c)/σ - (sInf (F '' A)-c)/σ := sub_le_sub hupper hlower
    _ = _ := by unfold CannonCrossEnergy.oscillation; ring
lemma meshEnergy_affine_le {X ι : Type*} [MetricSpace X] [Fintype ι]
    (p : ι → X) (r J : ℝ) (hr : 0 ≤ r) (hJ : 0 ≤ J)
    (F : X → ℝ) (hhi : BddAbove (range F)) (hlo : BddBelow (range F))
    (c σ : ℝ) (hσ : 0 < σ) (K : Set X) :
    meshEnergy p r J (fun x => (F x-c)/σ) K ≤ (σ⁻¹)^2*meshEnergy p r J F K := by
  classical
  unfold meshEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := oscillation_affine_le F hhi hlo c σ hσ
    (closedBall (p i.val) (J*r)) (nonempty_closedBall.mpr (mul_nonneg hJ hr))
  calc
    _ ≤ (oscillation F (closedBall (p i.val) (J*r))/σ)^2 := pow_le_pow_left₀ hh.1 hh.2 2
    _ = _ := by ring
lemma meshEnergy_affine_tendsto {X : Type*} [MetricSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (J : ℝ) (hJ : 0 ≤ J)
    (F : ℕ → X → ℝ) (hF : ∀ n, BddAbove (range (F n)) ∧ BddBelow (range (F n)))
    (c σ : ℝ) (hσ : 0 < σ) (K : Set X)
    (hE : Tendsto (fun n => meshEnergy (p n) (r n) J (F n) K) atTop (𝓝 0)) :
    Tendsto (fun n => meshEnergy (p n) (r n) J (fun x => (F n x-c)/σ) K) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (σ⁻¹)^2*meshEnergy (p n) (r n) J (F n) K) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hE :
      Tendsto (fun n => (σ⁻¹)^2*meshEnergy (p n) (r n) J (F n) K) atTop (𝓝 ((σ⁻¹)^2*0)))
  exact squeeze_zero' (Eventually.of_forall (fun n => meshEnergy_nonneg _ _ _ _ _))
    (Eventually.of_forall (fun n => meshEnergy_affine_le (p n) (r n) J (hr n) hJ
      (F n) (hF n).1 (hF n).2 c σ hσ K)) ht
lemma uniformly_affine {X : Type*} (F : ℕ → X → ℝ) (f : X → ℝ) (K : Set X)
    (hf : TendstoUniformlyOn F f atTop K) (c σ : ℝ) (hσ : 0 < σ) :
    TendstoUniformlyOn (fun n x => (F n x-c)/σ) (fun x => (f x-c)/σ) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε*σ) (mul_pos hε hσ)] with n hn
  intro x hx
  have hdist : dist ((f x-c)/σ) ((F n x-c)/σ) = dist (f x) (F n x)/σ := by
    rw [Real.dist_eq,Real.dist_eq,show (f x-c)/σ-(F n x-c)/σ = (f x-F n x)/σ by ring,
      abs_div,abs_of_pos hσ]
  rw [hdist]
  exact (div_lt_iff₀ hσ).mpr (hn x hx)
end CannonApprox
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.MeshTransportBound ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonApprox
open Set Metric CannonCrossEnergy CannonPacking CannonTransfer
theorem exists_mesh_transport_bound {X : Type*} [MetricSpace X]
    (Q : ℕ) (CP H B : ℝ) (hpack : PolynomialPacking (X := X) Q CP)
    (hCP : 0 ≤ CP) (hH : 0 < H) (hB : 0 < B)
    (g : X ≃ₜ X)
    (hg : ∀ x y, dist (g x) (g y) ≤ H*dist x y)
    (hginv : ∀ x y, dist (g.symm x) (g.symm y) ≤ B*dist x y) :
    ∃ N : ℕ, ∀ (ι : Type*) [Fintype ι] (p : ι → X) (r J : ℝ),
      0 < r → 0 ≤ J → max H 1*r ≤ 1 →
      (∀ i j, i ≠ j → r ≤ dist (p i) (p j)) →
      (∀ x, ∃ i, dist (p i) x ≤ r) →
      ∀ (F : X → ℝ), BddAbove (range F) → BddBelow (range F) →
      ∀ K L : Set X,
      (∀ i, (ball (p i) (2*r) ∩ K).Nonempty →
        ∀ j, dist (p j) (g.symm (p i)) ≤ r → p j ∈ L) →
      meshEnergy p r J (F ∘ g.symm) K ≤ (N:ℝ)*meshEnergy p r (B*J+1) F L := by
  classical
  obtain ⟨N,hN⟩ := exists_overlap_bound Q CP H 1 hpack hCP hH (by norm_num)
  refine ⟨N,?_⟩
  intro ι hι p r J hr hJ hscale hpsep hpnet F hFhi hFlo K L hnear
  let α := {i : ι // (ball (p i) (2*r) ∩ K).Nonempty}
  let β := {j : ι // (ball (p j) (2*r) ∩ L).Nonempty}
  choose q hq using fun i : α => hpnet (g.symm (p i.val))
  have hqL (i : α) : p (q i) ∈ L := hnear i.val i.property (q i) (hq i)
  let σ : α → β := fun i => ⟨q i,⟨p (q i), by simp [hr],hqL i⟩⟩
  let w : β → ℝ := fun j => oscillation F (closedBall (p j.val) ((B*J+1)*r))
  have hosci (i : α) :
      (oscillation (F ∘ g.symm) (closedBall (p i.val) (J*r)))^2 ≤ (w (σ i))^2 := by
    have hsub : g.symm '' closedBall (p i.val) (J*r) ⊆
        closedBall (p (q i)) ((B*J+1)*r) := by
      rintro z ⟨y,hy,rfl⟩
      apply mem_closedBall.mpr
      have hd := dist_triangle (g.symm y) (g.symm (p i.val)) (p (q i))
      have h₁ := hginv y (p i.val)
      have h₂ := mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hB.le
      have h₃ : dist (g.symm (p i.val)) (p (q i)) ≤ r := by
        simpa only [dist_comm] using hq i
      nlinarith
    have hh := oscillation_mono_of_bounded F hFhi hFlo
      ((nonempty_closedBall.mpr (mul_nonneg hJ hr.le) :
        (closedBall (p i.val) (J*r)).Nonempty).image g.symm) hsub
    have heq : oscillation F (g.symm '' closedBall (p i.val) (J*r)) =
        oscillation (F ∘ g.symm) (closedBall (p i.val) (J*r)) := by
      simp only [CannonCrossEnergy.oscillation,image_image,Function.comp_def]
    rw [heq] at hh
    exact pow_le_pow_left₀ hh.1 hh.2 2
  have hcol (j : β) : (Finset.univ.filter (fun i : α => j ∈ ({σ i} : Finset β))).card ≤ N := by
    have hh := hN (fun i : α => p i.val) Finset.univ (g (p j.val)) r hr hscale (by
      intro i _ k _ hik
      simpa only [one_mul] using hpsep i.val k.val (fun heq => hik (Subtype.ext heq)))
    apply (Finset.card_le_card (s := Finset.univ.filter (fun i : α => j ∈ ({σ i} : Finset β))) ?_).trans hh
    intro i hi
    obtain ⟨_,hi⟩ := Finset.mem_filter.mp hi
    have heq : j = σ i := Finset.mem_singleton.mp hi
    have hqj : dist (p j.val) (g.symm (p i.val)) ≤ r := by
      rw [heq]
      exact hq i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
    calc
      dist (g (p j.val)) (p i.val) = dist (g (p j.val)) (g (g.symm (p i.val))) := by simp
      _ ≤ H*dist (p j.val) (g.symm (p i.val)) := hg _ _
      _ ≤ H*r := mul_le_mul_of_nonneg_left hqj hH.le
  have he := overlap_energy (fun i : α => ({σ i} : Finset β)) w 1 N (by simp) hcol
  simp only [Finset.sum_singleton,Nat.cast_one,one_mul] at he
  exact (Finset.sum_le_sum (fun i _ => hosci i)).trans he
end CannonApprox
namespace CannonApprox
open Set Metric Filter Topology CannonPacking
theorem transported_mesh_energy_tendsto {X : Type*} [MetricSpace X] [CompactSpace X]
    (Q : ℕ) (CP H B : ℝ) (hpack : PolynomialPacking (X := X) Q CP)
    (hCP : 0 ≤ CP) (hH : 0 < H) (hB : 0 < B) (g : X ≃ₜ X)
    (hg : ∀ x y, dist (g x) (g y) ≤ H*dist x y)
    (hginv : ∀ x y, dist (g.symm x) (g.symm y) ≤ B*dist x y)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpsep : ∀ n i j, i ≠ j → r n ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (F : ℕ → X → ℝ) (hF : ∀ n, BddAbove (range (F n)) ∧ BddBelow (range (F n)))
    (b : X)
    (hE : ∀ L : Set X, IsCompact L → b ∉ L → ∀ J : ℝ, 0 < J →
      Tendsto (fun n => meshEnergy (p n) (r n) J (F n) L) atTop (𝓝 0))
    (K : Set X) (hK : IsCompact K) (hbK : g b ∉ K) (J : ℝ) (hJ : 0 < J) :
    Tendsto (fun n => meshEnergy (p n) (r n) J (F n ∘ g.symm) K) atTop (𝓝 0) := by
  classical
  by_cases hKn : K.Nonempty
  · let K₀ := g.symm '' K
    have hK₀ : IsCompact K₀ := hK.image g.symm.continuous
    obtain ⟨x,hx,hmin⟩ := hK₀.exists_isMinOn (hKn.image g.symm)
      (continuous_id.dist continuous_const).continuousOn
    have hxb : x ≠ b := by
      intro hxb
      obtain ⟨y,hy,heq⟩ := hx
      have heq' : y = g b := by simpa only [g.apply_symm_apply] using congrArg g (heq.trans hxb)
      exact hbK (heq' ▸ hy)
    have hd : 0 < dist x b := dist_pos.mpr hxb
    let L : Set X := {y | dist x b/2 ≤ dist y b}
    have hL : IsCompact L := (isClosed_le continuous_const
      (continuous_id.dist continuous_const)).isCompact
    have hbL : b ∉ L := by change ¬ dist x b/2 ≤ dist b b; rw [dist_self]; linarith
    obtain ⟨N,hN⟩ := exists_mesh_transport_bound Q CP H B hpack hCP hH hB g hg hginv
    have ht₁ : ∀ᶠ n in atTop, (1+2*B)*r n < dist x b/2 := by
      have hh : Tendsto (fun n => (1+2*B)*r n) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.mul hrlim :
          Tendsto (fun n => (1+2*B)*r n) atTop (𝓝 ((1+2*B)*0)))
      exact hh.eventually_lt_const (by positivity)
    have ht₂ : ∀ᶠ n in atTop, max H 1*r n ≤ 1 := by
      have hh : Tendsto (fun n => max H 1*r n) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.mul hrlim :
          Tendsto (fun n => max H 1*r n) atTop (𝓝 (max H 1*0)))
      exact (hh.eventually_lt_const zero_lt_one).mono (fun _ h => h.le)
    have hbound : ∀ᶠ n in atTop,
        meshEnergy (p n) (r n) J (F n ∘ g.symm) K ≤
          (N:ℝ)*meshEnergy (p n) (r n) (B*J+1) (F n) L := by
      filter_upwards [ht₁,ht₂] with n hn₁ hn₂
      apply hN (ι n) (p n) (r n) J (hr n) hJ.le hn₂ (hpsep n) (hpnet n)
        (F n) (hF n).1 (hF n).2 K L
      intro i hi j hj
      obtain ⟨y,hy,hyK⟩ := hi
      have hymem : g.symm y ∈ K₀ := mem_image_of_mem _ hyK
      have hdy : dist x b ≤ dist (g.symm y) b := hmin hymem
      have hyball : dist (p n i) y < 2*r n := by simpa only [mem_ball,dist_comm] using hy
      have hdist := dist_triangle (p n j) (g.symm (p n i)) (g.symm y)
      have hginvy := hginv (p n i) y
      have hmul := mul_lt_mul_of_pos_left hyball hB
      have hdj := dist_triangle (g.symm y) (p n j) b
      rw [dist_comm (g.symm y) (p n j)] at hdj
      change dist x b/2 ≤ dist (p n j) b
      nlinarith
    have hlim : Tendsto (fun n => (N:ℝ)*meshEnergy (p n) (r n) (B*J+1) (F n) L)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul (hE L hL hbL (B*J+1) (by positivity)) :
        Tendsto (fun n => (N:ℝ)*meshEnergy (p n) (r n) (B*J+1) (F n) L)
          atTop (𝓝 ((N:ℝ)*0)))
    exact squeeze_zero' (Eventually.of_forall (fun n => meshEnergy_nonneg _ _ _ _ _)) hbound hlim
  · have hKempty : K = ∅ := not_nonempty_iff_eq_empty.mp hKn
    simp [hKempty,meshEnergy_eq_sum_filter]
end CannonApprox
open Set Metric Filter Topology
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.Exhaustion ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonDiagonal
open Set Metric Filter Topology CannonApprox
lemma select_strictMono_of_eventually (P : ℕ → ℕ → Prop)
    (hP : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j (φ j) := by
  classical
  choose m hm using fun j => eventually_atTop.mp (hP j)
  let φ : ℕ → ℕ := fun j => Nat.rec (m 0) (fun k x => max (x+1) (m (k+1))) j
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun j =>
    (Nat.lt_succ_self (φ j)).trans_le (Nat.le_max_left _ _))
  refine ⟨φ,hφ,fun j => hm j (φ j) ?_⟩
  cases j with
  | zero => exact le_rfl
  | succ j => exact Nat.le_max_right _ _
public def exhaustion {X : Type*} [MetricSpace X] (b : X) (j : ℕ) : Set X :=
  {x | 1/((j:ℝ)+1) ≤ dist x b}
lemma exhaustion_isCompact {X : Type*} [MetricSpace X] [CompactSpace X]
    (b : X) (j : ℕ) : IsCompact (exhaustion b j) :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
lemma not_mem_exhaustion {X : Type*} [MetricSpace X] (b : X) (j : ℕ) :
    b ∉ exhaustion b j := by
  simp only [exhaustion,mem_ofPred_eq,dist_self,not_le]
  positivity
lemma compact_eventually_subset_exhaustion {X : Type*} [MetricSpace X]
    (b : X) {K : Set X} (hK : IsCompact K) (hb : b ∉ K) :
    ∀ᶠ j in atTop, K ⊆ exhaustion b j := by
  by_cases hKn : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hKn (continuous_id.dist continuous_const).continuousOn
    have hpos : 0 < dist x b := dist_pos.mpr (fun h => hb (h ▸ hx))
    have ht : ∀ᶠ j : ℕ in atTop, 1/((j:ℝ)+1) < dist x b :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hpos
    filter_upwards [ht] with j hj
    intro y hy
    exact hj.le.trans (hmin hy)
  · simp only [not_nonempty_iff_eq_empty] at hKn
    simp [hKn]
lemma enlarged_cells_eventually_subset {X : Type*} [MetricSpace X]
    (ι : ℕ → Type*) (p : ∀ n, ι n → X) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (J : ℝ)
    {K S : Set X} (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) :
    ∀ᶠ n in atTop, ∀ i, (ball (p n i) (2*r n) ∩ K).Nonempty →
      closedBall (p n i) (J*r n) ⊆ S := by
  obtain ⟨δ,hδ,hδS⟩ := hK.exists_thickening_subset_open hS hKS
  have ht : Tendsto (fun n => (J+2)*r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hr :
      Tendsto (fun n => (J+2)*r n) atTop (𝓝 ((J+2)*0)))
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  intro i hi z hz
  obtain ⟨x,hxi,hxK⟩ := hi
  apply hδS
  refine mem_thickening_iff.mpr ⟨x,hxK,?_⟩
  have hzx := dist_triangle z (p n i) x
  have hxball : dist (p n i) x < 2*r n := by
    simpa only [mem_ball,dist_comm] using hxi
  have hzball : dist z (p n i) ≤ J*r n := mem_closedBall.mp hz
  linarith
theorem common_mesh_diagonal {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (b : X) (S : ℕ → Set X) (hS : ∀ i, IsOpen (S i))
    (F : ℕ → X → ℝ) (W : X → ℝ) (G : ℕ → ℕ → X → ℝ)
    (hF : ∀ K : Set X, IsCompact K → b ∉ K →
      TendstoUniformlyOn F W atTop K)
    (hdom : ∀ K : Set X, IsCompact K → b ∉ K → ∀ᶠ i in atTop, K ⊆ S i)
    (hG : ∀ i K, IsCompact K → K ⊆ S i →
      TendstoUniformlyOn (G i) (F i) atTop K)
    (hGbounded : ∀ i n, BddAbove (range (G i n)) ∧ BddBelow (range (G i n)))
    (hE : ∀ i K, IsCompact K → K ⊆ S i → ∀ J : ℝ, 0 < J →
      Tendsto (fun n => meshEnergy (p n) (r n) J (G i n) K) atTop (𝓝 0)) :
    ∃ α N : ℕ → ℕ, StrictMono α ∧ StrictMono N ∧
      (∀ K : Set X, IsCompact K → b ∉ K →
        TendstoUniformlyOn (fun j => G (α j) (N j)) W atTop K) ∧
      (∀ K : Set X, IsCompact K → b ∉ K → ∀ J : ℝ, 0 < J →
        Tendsto (fun j => meshEnergy (p (N j)) (r (N j)) J (G (α j) (N j)) K)
          atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, ∀ i, (ball (p (N j) i) (2*r (N j)) ∩ K).Nonempty →
          closedBall (p (N j) i) (J*r (N j)) ⊆ S (α j)) := by
  classical
  let ε : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hε : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let K : ℕ → Set X := exhaustion b
  have hK : ∀ j, IsCompact (K j) := exhaustion_isCompact b
  have hbK : ∀ j, b ∉ K j := not_mem_exhaustion b
  obtain ⟨α,hα,hαspec⟩ := select_strictMono_of_eventually
    (fun j i => K j ⊆ S i ∧ ∀ x ∈ K j, dist (W x) (F i x) < ε j) (by
      intro j
      exact (hdom _ (hK j) (hbK j)).and
        (Metric.tendstoUniformlyOn_iff.mp (hF _ (hK j) (hbK j)) _ (hε j)))
  obtain ⟨N,hN,hNspec⟩ := select_strictMono_of_eventually
    (fun j n => (∀ x ∈ K j, dist (F (α j) x) (G (α j) n x) < ε j) ∧
      meshEnergy (p n) (r n) ((j:ℝ)+1) (G (α j) n) (K j) < ε j ∧
      ∀ i, (ball (p n i) (2*r n) ∩ K j).Nonempty →
        closedBall (p n i) (((j:ℝ)+1)*r n) ⊆ S (α j)) (by
      intro j
      exact (Metric.tendstoUniformlyOn_iff.mp
          (hG (α j) _ (hK j) (hαspec j).1) _ (hε j)).and
        (((hE (α j) _ (hK j) (hαspec j).1 ((j:ℝ)+1) (by positivity)).eventually_lt_const
          (hε j)).and (enlarged_cells_eventually_subset ι p r hrlim _ (hK j)
          (hS (α j)) (hαspec j).1)))
  refine ⟨α,N,hα,hN,?_,?_⟩
  · intro T hT hbT
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    have ht : ∀ᶠ j in atTop, 2*ε j < η := by
      have hh : Tendsto (fun j => 2*ε j) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.mul hεlim :
          Tendsto (fun j => 2*ε j) atTop (𝓝 (2*0)))
      exact hh.eventually_lt_const hη
    filter_upwards [compact_eventually_subset_exhaustion b hT hbT,ht] with j hj hjη
    intro x hx
    exact (dist_triangle (W x) (F (α j) x) (G (α j) (N j) x)).trans_lt
      ((add_lt_add ((hαspec j).2 x (hj hx)) ((hNspec j).1 x (hj hx))).trans_le
        (by linarith))
  · intro T hT hbT J hJ
    have htJ : ∀ᶠ j : ℕ in atTop, J ≤ (j:ℝ)+1 := by
      obtain ⟨m,hm⟩ := exists_nat_ge J
      filter_upwards [eventually_ge_atTop m] with j hj
      have hh : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
      linarith
    have hsmall : ∀ᶠ j in atTop,
        meshEnergy (p (N j)) (r (N j)) J (G (α j) (N j)) T ≤ ε j := by
      filter_upwards [compact_eventually_subset_exhaustion b hT hbT,htJ] with j hj hjJ
      exact (meshEnergy_mono_set _ _ _ _ hj).trans
        ((meshEnergy_mono_radius _ _ (hr (N j)).le _ (hGbounded _ _).1
          (hGbounded _ _).2 _ hJ.le hjJ).trans (hNspec j).2.1.le)
    refine ⟨squeeze_zero' (Eventually.of_forall (fun j => meshEnergy_nonneg _ _ _ _ _))
      hsmall hεlim,?_⟩
    filter_upwards [compact_eventually_subset_exhaustion b hT hbT,htJ] with j hj hjJ
    intro i hi
    exact (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hjJ (hr (N j)).le)).trans
      ((hNspec j).2.2 i (hi.mono (inter_subset_inter_right _ hj)))
end CannonDiagonal
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.FarDiam ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
open Set Metric Filter Topology
namespace CannonMagnification
lemma exists_far_of_diam {X : Type*} [MetricSpace X] (A : Set X)
    (d : ℝ) (hd : 0 < d) (hdiam : d ≤ diam A) (x : X) :
    ∃ y ∈ A, d/3 ≤ dist x y := by
  by_contra hn
  push Not at hn
  have hh : diam A ≤ 2*d/3 := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro y hy z hz
    have ht := dist_triangle y x z
    rw [dist_comm y x] at ht
    linarith [hn y hy,hn z hz]
  linarith
theorem wide_level_images_escape {X : Type*} [MetricSpace X]
    (h : ℕ → X ≃ₜ X) (x : ℕ → X) (z₀ b : X) (r : ℕ → ℝ)
    (C L d d₀ : ℝ) (hC : 0 ≤ C) (hd : 0 < d) (hd₀ : 0 < d₀)
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hexp : ∀ n, Expansion (h n) (x n) (r n) C L)
    (hz₀ : ∀ n, d₀ ≤ dist (x n) z₀)
    (hdiam : ∀ y z : X, dist y z ≤ 1)
    (hb : Tendsto (fun n => h n z₀) atTop (𝓝 b)) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, ∀ A : Set X,
      d ≤ diam A → ∃ y ∈ (h n) '' A, dist y b < ρ := by
  intro ρ hρ
  have ht : Tendsto (fun n => C*r n/((d/3)*d₀)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((tendsto_const_nhds.mul hrlim).div_const ((d/3)*d₀))
  have hp : Tendsto (fun n => dist (h n z₀) b) atTop (𝓝 0) := by
    simpa only [dist_self] using hb.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b))
  have hsum : Tendsto (fun n => C*r n/((d/3)*d₀)+dist (h n z₀) b) atTop (𝓝 0) := by
    simpa only [add_zero] using ht.add hp
  filter_upwards [hsum.eventually_lt_const hρ] with n hn
  intro A hA
  obtain ⟨y,hy,hyfar⟩ := exists_far_of_diam A d hd hA (x n)
  refine ⟨h n y,mem_image_of_mem _ hy,?_⟩
  have hm : dist (h n y) (h n z₀)*((d/3)*d₀) ≤ C*r n := by
    calc
      _ = dist (h n y) (h n z₀)*(d/3)*d₀ := by ring
      _ ≤ dist (h n y) (h n z₀)*max (r n) (dist (x n) y)*
          max (r n) (dist (x n) z₀) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hyfar.trans (le_max_right _ _)) dist_nonneg
        · exact (hz₀ n).trans (le_max_right _ _)
        · exact hd₀.le
        · positivity
      _ ≤ C*r n*dist y z₀ := (hexp n y z₀).1
      _ ≤ C*r n := by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hdiam y z₀) (mul_nonneg hC (hr n).le)
  have hynear : dist (h n y) (h n z₀) ≤ C*r n/((d/3)*d₀) := (le_div_iff₀ (mul_pos (div_pos hd (by norm_num)) hd₀)).mpr hm
  exact (dist_triangle (h n y) (h n z₀) b).trans_lt
    ((add_le_add hynear (le_refl (dist (h n z₀) b))).trans_lt hn)
end CannonMagnification
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.NoVanishingLocalMesh ===
section
section
section
section
noncomputable section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
namespace CannonCrossEnergyLocal
open Set Metric Filter Topology CannonApprox CannonCrossEnergy
theorem no_vanishing_local_mesh {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (f w : ℕ → X → ℝ) (S : ℕ → Set X) (K : Set X)
    (hKS : ∀ᶠ n in atTop, K ⊆ S n)
    (hCS : ∀ᶠ n in atTop, ∀ i, (ball (p n i) (2*r n) ∩ K).Nonempty →
      closedBall (p n i) (2*r n) ⊆ S n)
    (hf : ∀ᶠ n in atTop, ContinuousOn (f n) (S n))
    (hw : ∀ᶠ n in atTop, ContinuousOn (w n) (S n))
    (a b q : ℝ) (hab : a < b) (hq : 0 < q)
    (hlevels : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∃ D : Set X,
      IsCompact D ∧ D.Nonempty ∧ IsPreconnected D ∧ D ⊆ K ∧
      (∀ x ∈ D, f n x = t) ∧ q ≤ CannonCrossEnergy.oscillation (w n) D)
    (hfe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (f n) K) atTop (𝓝 0))
    (hwe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (w n) K) atTop (𝓝 0)) :
    False := by
  classical
  have he := hfe.mul hwe
  simp only [mul_zero] at he
  have hlow : (q*(b-a))^2 ≤ (0:ℝ) := by
    apply ge_of_tendsto he
    filter_upwards [hlevels,hf,hw,hKS,hCS] with n hn hfn hwn hKSn hCSn
    let α := {i : ι n // (ball (p n i) (2*r n) ∩ K).Nonempty}
    let C : α → Set X := fun i => closedBall (p n i.val) (2*r n)
    have hcover : ∀ x ∈ K, ∃ i : α, x ∈ C i := by
      intro x hx
      obtain ⟨i,hi⟩ := hpnet n x
      have hxi : x ∈ ball (p n i) (2*r n) := by
        rw [mem_ball,dist_comm]
        linarith [hr n]
      exact ⟨⟨i,⟨x,hxi,hx⟩⟩, ball_subset_closedBall hxi⟩
    have hsum := finite_cell_level_comparison C (fun _ => isCompact_closedBall _ _)
      (fun _ => nonempty_closedBall.mpr (mul_nonneg (by norm_num) (hr n).le)) K hcover (f n) (w n)
      (S n) hKSn (fun i => hCSn i.val i.property) hfn hwn a b q hab.le hn
    calc
      (q*(b-a))^2 ≤ (∑ i, CannonCrossEnergy.oscillation (f n) (C i)*
          CannonCrossEnergy.oscillation (w n) (C i))^2 :=
        pow_le_pow_left₀ (mul_nonneg hq.le (sub_nonneg.mpr hab.le)) hsum 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  exact (not_le_of_gt (sq_pos_of_pos (mul_pos hq (sub_pos.mpr hab)))) hlow
end CannonCrossEnergyLocal
open Set Topology
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.EscapingLevelEnergyObstruction ===
section
section
section
section
noncomputable section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonCrossEnergyLocal
open Set Metric Filter Topology CannonApprox CannonCrossEnergy CannonContinuum
theorem escaping_level_energy_obstruction {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (f w : ℕ → X → ℝ) (S : ℕ → Set X)
    (b c : X) (ρ ε : ℝ) (P : Set X)
    (hP : ∀ x ∈ P, ρ < dist x b)
    (a d q : ℝ) (had : a < d) (hq : 0 < q)
    (hKS : ∀ᶠ n in atTop, {z | ρ ≤ dist z b ∧ ε ≤ dist z c} ⊆ S n)
    (hCS : ∀ᶠ n in atTop, ∀ i,
      (ball (p n i) (2*r n) ∩ {z | ρ ≤ dist z b ∧ ε ≤ dist z c}).Nonempty →
      closedBall (p n i) (2*r n) ⊆ S n)
    (hf : ∀ᶠ n in atTop, ContinuousOn (f n) (S n))
    (hw : ∀ᶠ n in atTop, ContinuousOn (w n) (S n))
    (hgap : ∀ᶠ n in atTop, ∀ x ∈ P, ∀ z, dist z b = ρ →
      q ≤ |w n x-w n z|)
    (hlevels : ∀ᶠ n in atTop, ∀ t ∈ Icc a d, ∃ D : Set X,
      IsCompact D ∧ IsConnected D ∧ (D ∩ P).Nonempty ∧
      (∀ x ∈ D, f n x = t) ∧ (∃ z ∈ D, dist z b < ρ) ∧
      ∀ z ∈ D, ε ≤ dist z c)
    (hfe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (f n)
      {z | ρ ≤ dist z b ∧ ε ≤ dist z c}) atTop (𝓝 0))
    (hwe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (w n)
      {z | ρ ≤ dist z b ∧ ε ≤ dist z c}) atTop (𝓝 0)) : False := by
  apply no_vanishing_local_mesh ι p r hr hpnet f w S _ hKS hCS hf hw a d q had hq _ hfe hwe
  filter_upwards [hlevels,hgap,hw,hKS] with n hn hgn hwn hKSn
  intro t ht
  obtain ⟨D,hD,hDconn,⟨x,hxD,hxP⟩,hfD,hin,havoid⟩ := hn t ht
  obtain ⟨C,hC,hCconn,hCD,hxC,⟨z,hzC,hzr⟩,hout⟩ :=
    stop_continuum hD hDconn hxD (hP x hxP) hin
  have hCK : C ⊆ {z | ρ ≤ dist z b ∧ ε ≤ dist z c} :=
    fun v hv => ⟨hout v hv,havoid v (hCD hv)⟩
  have hwC : ContinuousOn (w n) C := hwn.mono (hCK.trans hKSn)
  have hxx := mem_rangeInterval hwC hC hxC
  have hzz := mem_rangeInterval hwC hC hzC
  have habs : |w n x-w n z| ≤ CannonCrossEnergy.oscillation (w n) C := by
    apply abs_le.mpr
    rcases hxx with ⟨hxlo,hxhi⟩
    rcases hzz with ⟨hzlo,hzhi⟩
    constructor <;> dsimp [CannonCrossEnergy.oscillation] <;> linarith
  exact ⟨C,hC,hCconn.nonempty,hCconn.isPreconnected,hCK,
    fun v hv => hfD v (hCD hv),(hgn x hxP z hzr).trans habs⟩
end CannonCrossEnergyLocal
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.EscapingLevelsAlong ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonVariation
open Set Metric Filter Topology
theorem exists_variation_path {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (F : X → ℝ) (x : X) (hx : NonconstantAt F x)
    (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ v w : X, ∃ γ : Path v w, range γ ⊆ U ∧ F v < F w := by
  classical
  let V := pathComponentIn U x
  have hVo : IsOpen V := hU.pathComponentIn x
  have hxV : x ∈ V := mem_pathComponentIn_self hxU
  have hy : ∃ y ∈ V, F y ≠ F x := by
    by_contra h
    push Not at h
    exact hx (Filter.mem_of_superset (hVo.mem_nhds hxV) h)
  obtain ⟨y,hyV,hyF⟩ := hy
  have hxy : JoinedIn U x y := hyV
  rcases lt_or_gt_of_ne hyF with hlt | hgt
  · exact ⟨y,x,hxy.symm.somePath,by
      rintro _ ⟨t,rfl⟩
      exact hxy.symm.somePath_mem t,hlt⟩
  · exact ⟨x,y,hxy.somePath,by
      rintro _ ⟨t,rfl⟩
      exact hxy.somePath_mem t,hgt⟩
end CannonVariation
namespace CannonComparison
open Set Metric Filter Topology CannonApprox CannonCrossEnergyLocal CannonVariation
public def EscapingLevelsAlong {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (W : X → ℝ) (b : X) : Prop :=
  ∀ v w : X, ∀ γ : Path v w, ∀ a d ρ : ℝ,
    range γ ⊆ ({b}ᶜ : Set X) → W v < a → a < d → d < W w → 0 < ρ →
    ∀ᶠ n in atTop, ∀ t ∈ Icc a d, ∃ D : Set X,
      IsCompact D ∧ IsConnected D ∧ (D ∩ range γ).Nonempty ∧
      (∀ x ∈ D, f n x = t) ∧ ∃ z ∈ D, dist z b < ρ
theorem comparison_across_punctures {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (f w : ℕ → X → ℝ) (W V : X → ℝ) (b c : X) (hbc : b ≠ c)
    (hW : ContinuousOn W ({b}ᶜ : Set X)) (hV : ContinuousOn V ({c}ᶜ : Set X))
    (hfcont : ∀ K : Set X, IsCompact K → b ∉ K →
      ∀ᶠ n in atTop, ContinuousOn (f n) K)
    (hwcont : ∀ K : Set X, IsCompact K → c ∉ K →
      ∀ᶠ n in atTop, ContinuousOn (w n) K)
    (hflim : ∀ K : Set X, IsCompact K → b ∉ K → TendstoUniformlyOn f W atTop K)
    (hwlim : ∀ K : Set X, IsCompact K → c ∉ K → TendstoUniformlyOn w V atTop K)
    (hfe : ∀ K : Set X, IsCompact K → b ∉ K →
      Tendsto (fun n => meshEnergy (p n) (r n) 2 (f n) K) atTop (𝓝 0))
    (hwe : ∀ K : Set X, IsCompact K → c ∉ K →
      Tendsto (fun n => meshEnergy (p n) (r n) 2 (w n) K) atTop (𝓝 0))
    (hlevels : EscapingLevelsAlong f W b)
    (x : X) (hxb : x ≠ b) (hxc : x ≠ c) (hx : NonconstantAt W x) : V x = V b := by
  classical
  by_contra hneq
  let η := |V x-V b|/8
  have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (by norm_num)
  have hVx : ContinuousAt V x := hV.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hxc)
  obtain ⟨δx,hδx,hδxV⟩ := Metric.continuousAt_iff.mp hVx η hη
  let U : Set X := ball x δx ∩ {b}ᶜ ∩ {c}ᶜ
  have hU : IsOpen U := (isOpen_ball.inter isClosed_singleton.isOpen_compl).inter
    isClosed_singleton.isOpen_compl
  obtain ⟨v₀,v₁,γ,hγU,hγvar⟩ := exists_variation_path W x hx U hU ⟨⟨mem_ball_self hδx,hxb⟩,hxc⟩
  let P : Set X := range γ
  have hP : IsCompact P := isCompact_range γ.continuous
  have hbP : b ∉ P := fun h => (hγU h).1.2 rfl
  have hcP : c ∉ P := fun h => (hγU h).2 rfl
  have hPV : ∀ y ∈ P, 4*η ≤ |V y-V b| := by
    intro y hy
    have hxy := hδxV (hγU hy).1.1
    rw [Real.dist_eq] at hxy
    have hh := abs_sub_le (V x) (V y) (V b)
    rw [abs_sub_comm (V x) (V y)] at hh
    have ha := abs_nonneg (V x-V b)
    dsimp [η] at hxy ⊢
    linarith
  obtain ⟨a,d,e,hva,had,hdv,he,hegap⟩ := exists_interval_avoiding hγvar (W c)
  have hWc : ContinuousAt W c := hW.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hbc.symm)
  obtain ⟨δc,hδc,hδcW⟩ := Metric.continuousAt_iff.mp hWc (e/4) (by positivity)
  let ε := min (δc/2) (dist c b/4)
  have hε : 0 < ε := lt_min (by positivity) (div_pos (dist_pos.mpr hbc.symm) (by norm_num))
  have hεδ : ε < δc := (min_le_left _ _).trans_lt (by linarith)
  have hεdist : ε < dist c b := (min_le_right _ _).trans_lt (by have := dist_pos.mpr hbc.symm; linarith)
  let Cc : Set X := closedBall c ε
  have hCc : IsCompact Cc := isClosed_closedBall.isCompact
  have hbCc : b ∉ Cc := by
    intro h
    have hh := mem_closedBall.mp h
    rw [dist_comm] at hh
    exact (not_le_of_gt hεdist) hh
  have hcW : ∀ z ∈ Cc, |W z-W c| < e/4 := by
    intro z hz
    exact hδcW ((mem_closedBall.mp hz).trans_lt hεδ)
  have hcFn : ∀ᶠ n in atTop, ∀ t ∈ Icc a d, ∀ z ∈ Cc, f n z ≠ t := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hflim Cc hCc hbCc) (e/4) (by positivity)] with n hn
    intro t ht z hz hzt
    have hh := hn z hz
    rw [Real.dist_eq,hzt,abs_sub_comm] at hh
    have hh' := abs_sub_le t (W z) (W c)
    have hg := hegap t ht
    have hwz := hcW z hz
    linarith
  obtain ⟨y,hyP,hymin⟩ := hP.exists_isMinOn (range_nonempty _) (continuous_id.dist continuous_const).continuousOn
  have hyb : y ≠ b := fun h => hbP (h ▸ hyP)
  have hydist : 0 < dist y b := dist_pos.mpr hyb
  have hVb : ContinuousAt V b := hV.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hbc)
  obtain ⟨δb,hδb,hδbV⟩ := Metric.continuousAt_iff.mp hVb η hη
  let ρ := min (δb/2) (min (dist b c/4) (dist y b/2))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min
    (div_pos (dist_pos.mpr hbc) (by norm_num)) (by positivity))
  have hρδ : ρ < δb := (min_le_left _ _).trans_lt (by linarith)
  have hρdist : ρ < dist b c := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (by have := dist_pos.mpr hbc; linarith)
  have hρP : ∀ z ∈ P, ρ < dist z b := by
    intro z hz
    have hρy : ρ < dist y b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    exact hρy.trans_le (hymin hz)
  let Cb : Set X := closedBall b ρ
  have hCb : IsCompact Cb := isClosed_closedBall.isCompact
  have hcCb : c ∉ Cb := by
    intro h
    have hh := mem_closedBall.mp h
    rw [dist_comm] at hh
    exact (not_le_of_gt hρdist) hh
  have hbV : ∀ z ∈ Cb, |V z-V b| < η := by
    intro z hz
    exact hδbV ((mem_closedBall.mp hz).trans_lt hρδ)
  have hgap : ∀ᶠ n in atTop, ∀ z ∈ P, ∀ t, dist t b = ρ → η ≤ |w n z-w n t| := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hwlim P hP hcP) η hη,
      Metric.tendstoUniformlyOn_iff.mp (hwlim Cb hCb hcCb) η hη] with n hnP hnB
    intro z hz t ht
    have htB : t ∈ Cb := mem_closedBall.mpr ht.le
    have he₁ := hnP z hz
    have he₂ := hnB t htB
    rw [Real.dist_eq] at he₁ he₂
    have he₃ := hbV t htB
    have he₄ := hPV z hz
    have ha₁ := abs_sub_le (V z) (w n z) (V b)
    have ha₂ := abs_sub_le (w n t) (V t) (V b)
    rw [abs_sub_comm (w n t) (V t)] at ha₂
    have ha₃ := abs_sub_le (w n z) (w n t) (V b)
    linarith
  let K : Set X := {z | ρ ≤ dist z b ∧ ε ≤ dist z c}
  let L : Set X := {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c}
  have hK : IsCompact K := ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le continuous_const (continuous_id.dist continuous_const))).isCompact
  have hL : IsCompact L := ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le continuous_const (continuous_id.dist continuous_const))).isCompact
  have hbK : b ∉ K := by rintro ⟨h,_⟩; simp only [dist_self] at h; linarith
  have hcK : c ∉ K := by rintro ⟨_,h⟩; simp only [dist_self] at h; linarith
  have hbL : b ∉ L := by rintro ⟨h,_⟩; simp only [dist_self] at h; linarith
  have hcL : c ∉ L := by rintro ⟨_,h⟩; simp only [dist_self] at h; linarith
  have hKL : K ⊆ L := by rintro z ⟨h₁,h₂⟩; constructor <;> linarith
  have hCS : ∀ᶠ n in atTop, ∀ i, (ball (p n i) (2*r n) ∩ K).Nonempty →
      closedBall (p n i) (2*r n) ⊆ L := by
    have ht : ∀ᶠ n in atTop, 4*r n < min ρ ε/2 := by
      have hh : Tendsto (fun n => 4*r n) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.mul hrlim :
          Tendsto (fun n => 4*r n) atTop (𝓝 (4*0)))
      exact hh.eventually_lt_const (div_pos (lt_min hρ hε) (by norm_num))
    filter_upwards [ht] with n hn
    intro i hi z hz
    obtain ⟨t,hti,htK⟩ := hi
    have htz := dist_triangle t (p n i) z
    have hti' := mem_ball.mp hti
    have hzi := mem_closedBall.mp hz
    rw [dist_comm (p n i) z] at htz
    have hbtri := dist_triangle t z b
    have hctri := dist_triangle t z c
    have hbmin := min_le_left ρ ε
    have hcmin := min_le_right ρ ε
    obtain ⟨htb,htc⟩ := htK
    constructor <;> linarith
  apply escaping_level_energy_obstruction ι p r hr hpnet f w (fun _ => L) b c ρ ε P hρP a d η had hη
    (Eventually.of_forall (fun _ => hKL)) hCS (hfcont L hL hbL) (hwcont L hL hcL) hgap _
    (hfe K hK hbK) (hwe K hK hcK)
  filter_upwards [hlevels v₀ v₁ γ a d ρ (fun z hz => (hγU hz).1.2) hva had hdv hρ,hcFn] with n hn hnC
  intro t ht
  obtain ⟨D,hD,hDconn,hDP,hDlev,hDesc⟩ := hn t ht
  refine ⟨D,hD,hDconn,hDP,hDlev,hDesc,?_⟩
  intro z hz
  by_contra hnz
  have hzC : z ∈ Cc := mem_closedBall.mpr (lt_of_not_ge hnz).le
  exact hnC t ht z hzC (hDlev z hz)
end CannonComparison
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.NormalizedLevelsEscape ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
open Set Metric Filter Topology
namespace CannonComparison
open Set Metric Filter Topology CannonMagnification
theorem normalized_levels_escape {X : Type*} [MetricSpace X]
    (H : ℕ → X → ℝ) (Ω : Set X)
    (hH : ∀ n y, y ∈ Ω → H n y ∈ Icc (0:ℝ) 1)
    (d₁ : ℝ) (hd₁ : 0 < d₁)
    (hlevels : ∀ n τ, τ ∈ Ioo (0:ℝ) 1 →
      ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ d₁ ≤ diam A ∧
        (∀ y ∈ A, H n y = τ) ∧
        ∀ v w : X, ∀ γ : Path v w, range γ ⊆ Ω → H n v < τ → τ < H n w →
          (A ∩ range γ).Nonempty)
    (h : ℕ → X ≃ₜ X) (x : ℕ → X) (z₀ b : X) (r : ℕ → ℝ)
    (C L d₀ : ℝ) (hC : 0 ≤ C) (hd₀ : 0 < d₀)
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hexp : ∀ n, Expansion (h n) (x n) (r n) C L)
    (hz₀ : ∀ n, d₀ ≤ dist (x n) z₀)
    (hdiam : ∀ y z : X, dist y z ≤ 1)
    (hb : Tendsto (fun n => h n z₀) atTop (𝓝 b))
    (c σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n) (W : X → ℝ)
    (hpre : ∀ K : Set X, IsCompact K → b ∉ K →
      ∀ᶠ n in atTop, (h n).symm '' K ⊆ Ω)
    (hlim : ∀ K : Set X, IsCompact K → b ∉ K →
      TendstoUniformlyOn (fun n z => (H n ((h n).symm z)-c n)/σ n) W atTop K) :
    EscapingLevelsAlong (fun n z => (H n ((h n).symm z)-c n)/σ n) W b := by
  intro v w γ a d ρ hγ hva had hdw hρ
  have hP : IsCompact (range γ) := isCompact_range γ.continuous
  have hbP : b ∉ range γ := fun h => by simpa using hγ h
  have hvP : v ∈ range γ := ⟨0,γ.source⟩
  have hwP : w ∈ range γ := ⟨1,γ.target⟩
  have hvl : Tendsto (fun n => (H n ((h n).symm v)-c n)/σ n) atTop (𝓝 (W v)) :=
    (hlim _ hP hbP).tendsto_at hvP
  have hwl : Tendsto (fun n => (H n ((h n).symm w)-c n)/σ n) atTop (𝓝 (W w)) :=
    (hlim _ hP hbP).tendsto_at hwP
  filter_upwards [hvl.eventually_lt_const hva,hwl.eventually_const_lt hdw,hpre _ hP hbP,
    wide_level_images_escape h x z₀ b r C L d₁ d₀ hC hd₁ hd₀ hr hrlim hexp hz₀ hdiam hb ρ hρ]
    with n hnv hnw hnpre hnesc
  intro t ht
  let τ := c n+σ n*t
  have hvτ : H n ((h n).symm v) < τ := by
    have hh := (div_lt_iff₀ (hσ n)).mp (hnv.trans_le ht.1)
    dsimp [τ]; nlinarith
  have hτw : τ < H n ((h n).symm w) := by
    have hh := (lt_div_iff₀ (hσ n)).mp (ht.2.trans_lt hnw)
    dsimp [τ]; nlinarith
  have hτ : τ ∈ Ioo (0:ℝ) 1 :=
    ⟨(hH n _ (hnpre (mem_image_of_mem _ hvP))).1.trans_lt hvτ,
      hτw.trans_le (hH n _ (hnpre (mem_image_of_mem _ hwP))).2⟩
  obtain ⟨A,hA,hAconn,hAd,hAlev,hAhit⟩ := hlevels n τ hτ
  let γ' := γ.map (h n).symm.continuous
  have hγ' : range γ' ⊆ Ω := by
    rintro _ ⟨s,rfl⟩
    exact hnpre (mem_image_of_mem _ (mem_range_self s))
  obtain ⟨y,hyA,s,hs⟩ := hAhit _ _ γ' hγ' hvτ hτw
  refine ⟨(h n) '' A,hA.image (h n).continuous,
    hAconn.image _ (h n).continuous.continuousOn,?_,?_,hnesc A hAd⟩
  · refine ⟨h n y,mem_image_of_mem _ hyA,s,?_⟩
    have hh : (h n).symm (γ s) = y := hs
    exact ((h n).apply_symm_apply (γ s)).symm.trans (congrArg (h n) hh)
  · rintro z ⟨y,hy,rfl⟩
    rw [(h n).symm_apply_apply,hAlev y hy]
    apply (div_eq_iff (ne_of_gt (hσ n))).mpr
    dsimp [τ]
    ring
end CannonComparison
end
end
end
end
end
end
end
end
end
end
end
-- === MOD: OAI.Geometry.Cannon.ScalarLimits.UniformlyImage ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
open Set Metric Filter Topology
namespace CannonComparison
open Set Metric Filter Topology CannonPacking CannonApprox CannonVariation CannonDiagonal
lemma uniformly_on_image {X Y : Type*} (g : Y → X) (F : ℕ → X → ℝ)
    (W : X → ℝ) (K : Set Y) (h : TendstoUniformlyOn F W atTop (g '' K)) :
    TendstoUniformlyOn (fun n => F n ∘ g) (W ∘ g) atTop K :=
  (h.comp g).mono (fun _ hx => mem_image_of_mem _ hx)
theorem fixed_transform_comparison {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X]
    (Q : ℕ) (CP : ℝ) (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpsep : ∀ n i j, i ≠ j → r n ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (f : ℕ → X → ℝ) (W : X → ℝ) (b : X)
    (hW : ContinuousOn W ({b}ᶜ : Set X))
    (hfbounded : ∀ n, BddAbove (range (f n)) ∧ BddBelow (range (f n)))
    (hfcont : ∀ K : Set X, IsCompact K → b ∉ K → ∀ᶠ n in atTop, ContinuousOn (f n) K)
    (hflim : ∀ K : Set X, IsCompact K → b ∉ K → TendstoUniformlyOn f W atTop K)
    (hfe : ∀ K : Set X, IsCompact K → b ∉ K → ∀ J : ℝ, 0 < J →
      Tendsto (fun n => meshEnergy (p n) (r n) J (f n) K) atTop (𝓝 0))
    (hlevels : EscapingLevelsAlong f W b)
    (g : X ≃ₜ X) (H B : ℝ) (hH : 0 < H) (hB : 0 < B)
    (hg : ∀ x y, dist (g x) (g y) ≤ H*dist x y)
    (hginv : ∀ x y, dist (g.symm x) (g.symm y) ≤ B*dist x y)
    (hgb : g b ≠ b) (z : X) (hzb : z ≠ b) (hzgb : z ≠ g b)
    (hz : NonconstantAt W z) : W (g.symm z) = W (g.symm b) := by
  have hpre (K : Set X) (hbK : g b ∉ K) : b ∉ g.symm '' K := by
    rintro ⟨y,hy,heq⟩
    have heq' : y = g b := by simpa only [g.apply_symm_apply] using congrArg g heq
    exact hbK (heq' ▸ hy)
  have hV : ContinuousOn (W ∘ g.symm) ({g b}ᶜ : Set X) := by
    apply hW.comp g.symm.continuous.continuousOn
    intro y hy heq
    change y ≠ g b at hy
    exact hy (by simpa only [g.apply_symm_apply] using congrArg g heq)
  have hwcont : ∀ K : Set X, IsCompact K → g b ∉ K →
      ∀ᶠ n in atTop, ContinuousOn (f n ∘ g.symm) K := by
    intro K hK hbK
    filter_upwards [hfcont (g.symm '' K) (hK.image g.symm.continuous) (hpre K hbK)] with n hn
    exact hn.comp g.symm.continuous.continuousOn (fun y hy => mem_image_of_mem _ hy)
  exact comparison_across_punctures ι p r hr hrlim hpnet f (fun n => f n ∘ g.symm)
    W (W ∘ g.symm) b (g b) hgb.symm hW hV hfcont hwcont hflim
    (fun K hK hbK => uniformly_on_image g.symm f W K
      (hflim _ (hK.image g.symm.continuous) (hpre K hbK)))
    (fun K hK hbK => hfe K hK hbK 2 (by norm_num))
    (fun K hK hbK => transported_mesh_energy_tendsto Q CP H B hpack hCP hH hB g hg hginv
      ι p r hr hrlim hpsep hpnet f hfbounded b hfe K hK hbK 2 (by norm_num))
    hlevels z hzb hzgb hz
end CannonComparison
namespace CannonComparison
open Set Metric Filter Topology CannonPacking CannonApprox CannonVariation CannonDiagonal CannonMagnification
theorem magnified_transform_comparison {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X]
    (Q : ℕ) (CP : ℝ) (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpsep : ∀ n i j, i ≠ j → r n ≤ dist (p n i) (p n j))
    (hpnet : ∀ n y, ∃ i, dist (p n i) y ≤ r n)
    (Ω : Set X) (hΩ : IsOpen Ω) (U : X → ℝ) (H : ℕ → X → ℝ)
    (hHrange : ∀ n y, H n y ∈ Icc (0:ℝ) 1)
    (hHcont : ∀ n, ContinuousOn (H n) Ω)
    (hHlim : ∀ K : Set X, IsCompact K → K ⊆ Ω → TendstoUniformlyOn H U atTop K)
    (d₁ : ℝ) (hd₁ : 0 < d₁)
    (hlevels : ∀ n τ, τ ∈ Ioo (0:ℝ) 1 →
      ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ d₁ ≤ diam A ∧
        (∀ y ∈ A, H n y = τ) ∧
        ∀ v w : X, ∀ γ : Path v w, range γ ⊆ Ω → H n v < τ → τ < H n w →
          (A ∩ range γ).Nonempty)
    (h : ℕ → X ≃ₜ X) (x : ℕ → X) (z₀ b : X) (q : ℕ → ℝ)
    (C L d₀ : ℝ) (hC : 0 ≤ C) (hd₀ : 0 < d₀)
    (hq : ∀ n, 0 < q n) (hqlim : Tendsto q atTop (𝓝 0))
    (hexp : ∀ n, Expansion (h n) (x n) (q n) C L)
    (hz₀ : ∀ n, d₀ ≤ dist (x n) z₀) (hdiam : ∀ y z : X, dist y z ≤ 1)
    (hb : Tendsto (fun n => h n z₀) atTop (𝓝 b))
    (c sig : ℕ → ℝ) (hsig : ∀ n, 0 < sig n) (W : X → ℝ)
    (hW : ContinuousOn W ({b}ᶜ : Set X))
    (hpre : ∀ K : Set X, IsCompact K → b ∉ K → ∀ᶠ n in atTop, (h n).symm '' K ⊆ Ω)
    (hFlim : ∀ K : Set X, IsCompact K → b ∉ K →
      TendstoUniformlyOn (fun n z => (U ((h n).symm z)-c n)/sig n) W atTop K)
    (hE : ∀ i K, IsCompact K → K ⊆ (h i) '' Ω → ∀ J : ℝ, 0 < J →
      Tendsto (fun n => meshEnergy (p n) (r n) J (H n ∘ (h i).symm) K) atTop (𝓝 0)) :
    ∀ (g : X ≃ₜ X) (A B : ℝ), 0 < A → 0 < B →
      (∀ y z, dist (g y) (g z) ≤ A*dist y z) →
      (∀ y z, dist (g.symm y) (g.symm z) ≤ B*dist y z) →
      g b ≠ b → ∀ z, z ≠ b → z ≠ g b → NonconstantAt W z →
        W (g.symm z) = W (g.symm b) := by
  let S : ℕ → Set X := fun i => h i '' Ω
  let F : ℕ → X → ℝ := fun i z => (U ((h i).symm z)-c i)/sig i
  let G : ℕ → ℕ → X → ℝ := fun i n z => (H n ((h i).symm z)-c i)/sig i
  have hHbounded (n : ℕ) : BddAbove (range (H n)) ∧ BddBelow (range (H n)) := by
    constructor
    · exact ⟨1,by rintro _ ⟨z,rfl⟩; exact (hHrange n z).2⟩
    · exact ⟨0,by rintro _ ⟨z,rfl⟩; exact (hHrange n z).1⟩
  have hcompbounded (i n : ℕ) : BddAbove (range (H n ∘ (h i).symm)) ∧
      BddBelow (range (H n ∘ (h i).symm)) :=
    ⟨(hHbounded n).1.range_comp_right _,(hHbounded n).2.range_comp_right _⟩
  have hGbounded (i n : ℕ) : BddAbove (range (G i n)) ∧ BddBelow (range (G i n)) :=
    affine_range_bounded _ (hcompbounded i n).1 (hcompbounded i n).2 (c i) (sig i) (hsig i)
  have hpreimage (i : ℕ) (K : Set X) (hK : K ⊆ S i) : (h i).symm '' K ⊆ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hK hz
    simpa only [(h i).symm_apply_apply] using hw
  have hdom : ∀ K : Set X, IsCompact K → b ∉ K → ∀ᶠ i in atTop, K ⊆ S i := by
    intro K hK hbK
    filter_upwards [hpre K hK hbK] with i hi
    intro z hz
    exact ⟨(h i).symm z,hi (mem_image_of_mem _ hz),(h i).apply_symm_apply z⟩
  have hG : ∀ i K, IsCompact K → K ⊆ S i → TendstoUniformlyOn (G i) (F i) atTop K := by
    intro i K hK hKS
    exact uniformly_affine _ _ K
      (uniformly_on_image (h i).symm H U K
        (hHlim _ (hK.image (h i).symm.continuous) (hpreimage i K hKS)))
      (c i) (sig i) (hsig i)
  have hGE : ∀ i K, IsCompact K → K ⊆ S i → ∀ J : ℝ, 0 < J →
      Tendsto (fun n => meshEnergy (p n) (r n) J (G i n) K) atTop (𝓝 0) := by
    intro i K hK hKS J hJ
    exact meshEnergy_affine_tendsto ι p r (fun n => (hr n).le) J hJ.le
      (fun n => H n ∘ (h i).symm) (hcompbounded i) (c i) (sig i) (hsig i) K (hE i K hK hKS J hJ)
  obtain ⟨α,N,hα,hN,hlim,henergy⟩ := common_mesh_diagonal ι p r hr hrlim b S
    (fun i => (h i).isOpenMap _ hΩ) F W G hFlim hdom hG hGbounded hGE
  have hpre' : ∀ K : Set X, IsCompact K → b ∉ K →
      ∀ᶠ j in atTop, (h (α j)).symm '' K ⊆ Ω := by
    intro K hK hbK
    exact hα.tendsto_atTop.eventually (hpre K hK hbK)
  have hcont' : ∀ K : Set X, IsCompact K → b ∉ K →
      ∀ᶠ j in atTop, ContinuousOn (G (α j) (N j)) K := by
    intro K hK hbK
    filter_upwards [hpre' K hK hbK] with j hj
    exact ((hHcont (N j)).comp (h (α j)).symm.continuous.continuousOn
      (fun z hz => hj (mem_image_of_mem _ hz))).sub continuousOn_const |>.div_const _
  have hlevels' : EscapingLevelsAlong (fun j => G (α j) (N j)) W b :=
    normalized_levels_escape (fun j => H (N j)) Ω (fun j y _ => hHrange (N j) y)
      d₁ hd₁ (fun j => hlevels (N j)) (fun j => h (α j)) (x ∘ α) z₀ b (q ∘ α)
      C L d₀ hC hd₀ (fun j => hq (α j)) (hqlim.comp hα.tendsto_atTop)
      (fun j => hexp (α j)) (fun j => hz₀ (α j)) hdiam (hb.comp hα.tendsto_atTop)
      (c ∘ α) (sig ∘ α) (fun j => hsig (α j)) W hpre' hlim
  intro g A B hA hB hg hginv hgb z hzb hzgb hz
  exact fixed_transform_comparison Q CP hpack hCP (fun j => ι (N j))
    (fun j => p (N j)) (r ∘ N) (fun j => hr (N j)) (hrlim.comp hN.tendsto_atTop)
    (fun j => hpsep (N j)) (fun j => hpnet (N j)) (fun j => G (α j) (N j)) W b hW
    (fun j => hGbounded (α j) (N j)) hcont' hlim
    (fun K hK hbK J hJ => (henergy K hK hbK J hJ).1) hlevels'
    g A B hA hB hg hginv hgb z hzb hzgb hz
end CannonComparison
namespace CannonComparison
open Set Filter Topology CannonVariation
lemma nonconstantAt_pullback {X : Type*} [TopologicalSpace X] (F : X → ℝ)
    (s : X ≃ₜ X) (z : X) (hz : NonconstantAt (F ∘ s) z) : NonconstantAt F (s z) := by
  intro he
  apply hz
  exact s.continuous.continuousAt.tendsto.eventually he
theorem all_two_transform_comparison {G X : Type*} [Group G] [TopologicalSpace X]
    (ρ : G →* (X ≃ₜ X)) (W : X → ℝ) (b : X)
    (hc : ∀ g : G, ρ g b ≠ b → ∀ z, z ≠ b → z ≠ ρ g b → NonconstantAt W z →
      W (ρ g⁻¹ z) = W (ρ g⁻¹ b)) :
    ∀ s t : G, ρ s b ≠ ρ t b → ∀ z, z ≠ ρ s b → z ≠ ρ t b →
      NonconstantAt (fun z => W (ρ s⁻¹ z)) z → W (ρ t⁻¹ z) = W (ρ t⁻¹ (ρ s b)) := by
  intro s t hst z hzs hzt hz
  have hsimp (u : X) : ρ s⁻¹ (ρ s u) = u := by
    simp only [map_inv, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
  have hsimp' (u : X) : ρ s (ρ s⁻¹ u) = u := by
    simp only [map_inv, Homeomorph.inv_apply, Homeomorph.apply_symm_apply]
  have hgb : ρ (s⁻¹*t) b ≠ b := by
    intro he
    apply hst
    have hh := congrArg (ρ s) he
    simpa only [map_mul,Homeomorph.mul_apply,hsimp'] using hh.symm
  have hzb : ρ s⁻¹ z ≠ b := by
    intro he
    apply hzs
    simpa only [hsimp'] using congrArg (ρ s) he
  have hzg : ρ s⁻¹ z ≠ ρ (s⁻¹*t) b := by
    intro he
    apply hzt
    have hh := congrArg (ρ s) he
    simpa only [map_mul,Homeomorph.mul_apply,hsimp'] using hh
  have hnc := nonconstantAt_pullback W (ρ s⁻¹) z hz
  have hh := hc (s⁻¹*t) hgb (ρ s⁻¹ z) hzb hzg hnc
  simpa only [mul_inv_rev,inv_inv,map_mul,Homeomorph.mul_apply,hsimp'] using hh
end CannonComparison
end
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonVariation CannonComparison
open CannonPacking CannonApprox CannonCrossEnergy CannonCrossEnergyLocal Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance uniformlyImageSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_holder_scalar_impossible (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D)
    (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    (∀ n i j, i ≠ j → r n ≤ dist (p n i) (p n j)) →
    (∀ n y, ∃ i, dist (p n i) y ≤ r n) →
    ∀ (Ω O P : Set (Boundary D)), IsOpen Ω → IsOpen O → Oᶜ.Nonempty →
    closure O ⊆ Ω → IsCompact P → IsConnected P → P ⊆ O →
    ∀ f : C(Ω,ℝ), (∃ u ∈ P, ∃ v ∈ P, onDomain f u ≠ onDomain f v) →
    ∀ α : ℝ, 0 < α →
    (∀ K : Set (Boundary D), IsCompact K → K ⊆ Ω → ∃ C ≥ 0,
      ∀ x y : Ω, x.val ∈ K → y.val ∈ K → |f x-f y| ≤ C*(dist x y)^α) →
    ∀ (z₀ : Boundary D) (d₀ : ℝ), 0 < d₀ → (∀ x ∈ O, d₀ ≤ dist x z₀) →
    ∀ H : ℕ → Boundary D → ℝ,
    (∀ n y, H n y ∈ Icc (0:ℝ) 1) → (∀ n, ContinuousOn (H n) Ω) →
    (∀ K : Set (Boundary D), IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn H (onDomain f) atTop K) →
    ∀ d₁ : ℝ, 0 < d₁ →
    (∀ n τ, τ ∈ Ioo (0:ℝ) 1 →
      ∃ A : Set (Boundary D), IsCompact A ∧ IsConnected A ∧ d₁ ≤ diam A ∧
        (∀ y ∈ A, H n y = τ) ∧
        ∀ v w : Boundary D, ∀ γ : Path v w, range γ ⊆ Ω →
          H n v < τ → τ < H n w → (A ∩ range γ).Nonempty) →
    (∀ g : G, ∀ K, IsCompact K → K ⊆ boundaryHomeomorph D ⟨δ,hδ⟩ g '' Ω →
      ∀ J : ℝ, 0 < J → Tendsto
        (fun n => meshEnergy (p n) (r n) J
          (H n ∘ (boundaryHomeomorph D ⟨δ,hδ⟩ g).symm) K) atTop (𝓝 0)) → False := by
  let _ := visualMetricSpace D hδ
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  dsimp only
  intro ι hι p r hr hrlim hpsep hpnet Ω O P hΩ hO hOc hOΩ hP hPc hPO
    f hv α hα hholder z₀ d₀ hd₀ hsep H hHrange hHcont hHlim d₁ hd₁ hlevels hE
  obtain ⟨β,hβ,k,x,sig,b,W,hk,hx,hb,_hescape,hpre,hFlim,hWholder,hWvar⟩ :=
    boundary_holder_magnification D hδ φ Ω O P hΩ hO hOc hOΩ hP hPc hPO
      f hv α hα hholder z₀ d₀ hd₀ hsep
  let a := Real.exp (2*visualExponent δ)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  let q : ℕ → ℝ := fun i => (a^(k i))⁻¹
  have hq : ∀ i, 0 < q i := fun i => by dsimp [q,a]; positivity
  have hqlim : Tendsto q atTop (𝓝 0) := by
    simpa only [q,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hk.tendsto_atTop
  obtain ⟨Q,CP,_hQ,hCP,hpack⟩ := relative_polynomial_packing D hδ
  have hlim : ∀ K : Set (Boundary D), IsCompact K → b ∉ K →
      TendstoUniformlyOn
        (fun i z => (onDomain f ((boundaryExpansion D hδ (x i) (k i)).symm z)-onDomain f (x i))/sig i)
        (onDomain W) atTop K := by
    intro K hK hbK
    exact uniform_onDomain _ W hFlim K hK (by intro z hz hzb; exact hbK (hzb ▸ hz))
  have hcomp := magnified_transform_comparison Q CP hpack hCP.le ι p r hr hrlim hpsep hpnet
    Ω hΩ (onDomain f) H hHrange hHcont hHlim d₁ hd₁ hlevels
    (fun i => boundaryExpansion D hδ (x i) (k i)) x z₀ b q
    (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))
    (8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))) d₀ (by positivity) hd₀
    hq hqlim (fun i => boundaryExpansion_formula D hδ (x i) (k i))
    (fun i => hsep (x i) (hx i).1) (boundaryDist_le_one D hδ) hb
    (fun i => onDomain f (x i)) sig (fun i => (hx i).2) (onDomain W)
    (continuousOn_onDomain W)
    (fun K hK hbK => by
      filter_upwards [hpre K hK hbK] with i hi
      rintro z ⟨y,hy,rfl⟩
      exact hi y hy) hlim
    (fun i K hK hKS J hJ => hE ((boundaryBasedRay D (x i)).val (k i))⁻¹ K hK hKS J hJ)
  have hall := all_two_transform_comparison (boundaryAction D ⟨δ,hδ⟩) (onDomain W) b (by
    intro g hgb z hzb hzgb hz
    exact hcomp (boundaryHomeomorph D ⟨δ,hδ⟩ g)
      (2*Real.exp (visualExponent δ * (2*(3*D.graph.dist 1 g+4*δ):ℕ)))
      (2*Real.exp (visualExponent δ * (2*(3*D.graph.dist 1 g⁻¹+4*δ):ℕ)))
      (by positivity) (by positivity) (boundaryTranslate_lipschitz_bound D hδ g)
      (boundaryTranslate_lipschitz_bound D hδ g⁻¹) hgb z hzb hzgb hz)
  apply boundary_second_magnification_obstruction D hδ φ b W
    (Real.log β/Real.log a) (div_pos (Real.log_pos hβ) (Real.log_pos ha)) ?_ hWvar hall
  intro K hK hKb
  let K' : Set ({b}ᶜ : Set (Boundary D)) := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (by simpa only [Subtype.range_coe] using hKb)
  obtain ⟨C,hC,hCh⟩ := hWholder K' hK'
  refine ⟨C,hC,?_⟩
  intro z w hz hw
  simpa only [Real.dist_eq] using hCh z hz w hw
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


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.CompactVariationRegion ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology Metric unitInterval
namespace CannonVariation
open Filter
lemma compact_variation_region {X : Type*} [MetricSpace X] (Ω : Set X)
    (hΩ : IsOpen Ω) (P : Set X) (hP : IsCompact P) (hPne : P.Nonempty)
    (hPΩ : P ⊆ Ω) (z₀ : X) (hz₀ : z₀ ∉ Ω) :
    ∃ O : Set X, IsOpen O ∧ Oᶜ.Nonempty ∧ closure O ⊆ Ω ∧ P ⊆ O ∧
      ∃ d : ℝ, 0 < d ∧ ∀ x ∈ O, d ≤ dist x z₀ := by
  obtain ⟨O,hO,hPO,hOΩ⟩ := hP.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hPΩ)
  have hzO : z₀ ∉ closure O := fun h => hz₀ (hOΩ h)
  have hOne : (closure O).Nonempty := hPne.mono (hPO.trans subset_closure)
  have hd : 0 < infDist z₀ (closure O) := isClosed_closure.notMem_iff_infDist_pos hOne |>.mp hzO
  refine ⟨O,hO,⟨z₀,fun h => hzO (subset_closure h)⟩,hOΩ,hPO,
    infDist z₀ (closure O),hd,?_⟩
  intro x hx
  exact (infDist_le_dist_of_mem (subset_closure hx)).trans_eq (dist_comm z₀ x)
end CannonVariation
end
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonVariation CannonComparison
open CannonPacking CannonApprox CannonGrid CannonChart CannonCharts CannonCells CannonPlanar
open Set Metric Filter Topology MeasureTheory
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_exponential_records_impossible (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    let a := Real.exp (2*visualExponent δ)
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ d : ℝ, 0 < d → d < diam (univ : Set (Boundary D)) → d ≤ 1/(LE*3^2) →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D),
    (∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j)) →
    (∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹) →
    ∀ lam : ℝ, 1 < lam →
    (∀ B : ℝ, ∃ n,
      B < modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)/lam^n) → False := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
  let _ : BorelSpace (Boundary D) := ⟨rfl⟩
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  dsimp only
  intro d hd hdia hdc ι hι p hpsep hpnet lam hlam hunbounded
  let a := Real.exp (2*visualExponent δ)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  let M := fun n => modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  obtain ⟨e,he,A,hA,N,hN,hMlim,hrecord,ρ,m,hm,hρ,hadm,henergy,hmesh,u,hu,hvar,
      ν,_hν,ψ,hψ,hflim,hμlim⟩ :=
    boundary_record_scalar_limit D hδ φ d hd hdia hdc ι p hpsep hpnet lam hlam.le hunbounded
  let E := e ∘ squareMap
  have hE : IsEmbedding E := he.isEmbedding.comp squareMap_embedding
  let Ns := N ∘ ψ
  have hNs : StrictMono Ns := hN.comp hψ
  let w := fun n => ρ (ψ n)
  let ms := m ∘ ψ
  have hms : ∀ n, 0 < ms n := fun n => hm (ψ n)
  have hw : ∀ n i, 0 ≤ w n i := fun n => hρ (ψ n)
  have hadms : ∀ n, Admissible (fun i => E ⁻¹' ball (p (Ns n) i) (2*(a^(Ns n))⁻¹)) (w n) :=
    fun n => hadm (ψ n)
  obtain ⟨Q,CP,_hQ,hCP,hpack⟩ := relative_polynomial_packing D hδ
  obtain ⟨L,hL,hpaths⟩ := boundary_controlled_paths D hδ φ
  obtain ⟨_C,_hC,_hmeasure,hholder⟩ := geometric_limit_measure_holder φ d hd hdia a ha Q CP
    (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))
    (1/((8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*3^2)) L
    hpack hCP.le (by positivity) (by positivity) hL hdc hpaths
    (boundary_smallball_expansion D hδ) ι p hpsep hpnet E hE Ns w hw hadms ms hms
    (fun n => hmesh (ψ n)) lam hlam.le (fun n => hrecord (ψ n)) hNs A hA.le
    (fun n => henergy (ψ n)) u ν hu hflim hμlim
  obtain ⟨hα,huholder⟩ := hholder hlam
  let Ω := interior (range E)
  obtain ⟨top,bot,htop,hbot⟩ := hvar
  have hv : ∃ v ∈ Ω, ∃ w ∈ Ω, onDomain u v ≠ onDomain u w := by
    refine ⟨top,top.property,bot,bot.property,?_⟩
    simpa only [onDomain_eq u top top.property,onDomain_eq u bot bot.property,htop,hbot] using
      (zero_ne_one : (0:ℝ) ≠ 1)
  obtain ⟨v₀,w₀,q,hq,hqvar⟩ := ordered_variation_path Ω (chart_square_pathConnected e he) (onDomain u) hv
  let P := range q
  have hP : IsCompact P := isCompact_range q.continuous
  have hPc : IsConnected P := isConnected_range q.continuous
  let z₀ := e (0,0)
  have hz₀ : z₀ ∉ Ω := chart_origin_outside_square e he
  obtain ⟨O,hO,hOc,hOΩ,hPO,d₀,hd₀,hsep⟩ :=
    compact_variation_region Ω isOpen_interior P hP hPc.nonempty hq z₀ hz₀
  let r : ℕ → ℝ := fun n => (a^(Ns n))⁻¹
  have hr : ∀ n, 0 < r n := fun n => inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hNs.tendsto_atTop
  let f := fun n => scalar (fun i => E ⁻¹' ball (p (Ns n) i) (2*r n)) (w n) (ms n) (hms n)
  let H := fun n => CannonChart.extend E (f n)
  have hfprop (n : ℕ) := scalar_properties _ (w n) (hw n) (hadms n) (ms n) (hms n)
  have hHrange : ∀ n y, H n y ∈ Icc (0:ℝ) 1 := by
    intro n y
    by_cases hy : y ∈ range E
    · obtain ⟨z,rfl⟩ := hy
      change CannonChart.extend E (f n) (E z) ∈ Icc (0:ℝ) 1
      rw [CannonChart.extend_apply E hE.injective]
      exact (hfprop n).2.1 z
    · change Function.extend E (f n) (fun _ => 0) y ∈ Icc (0:ℝ) 1
      rw [Function.extend_apply' _ _ y hy]
      norm_num
  have hHcont (n : ℕ) : ContinuousOn (H n) Ω :=
    (continuousOn_extend E hE (f n) (hfprop n).1).mono interior_subset
  have hHlim : ∀ K : Set (Boundary D), IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn H (onDomain u) atTop K := by
    intro K hK hKΩ
    apply uniform_onDomain H u ?_ K hK hKΩ
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hflim
  obtain ⟨d₁,hd₁,hlateral⟩ := exists_chart_lateral_diameter E hE
  have hlevels : ∀ n τ, τ ∈ Ioo (0:ℝ) 1 →
      ∃ S : Set (Boundary D), IsCompact S ∧ IsConnected S ∧ d₁ ≤ diam S ∧
        (∀ y ∈ S, H n y = τ) ∧
        ∀ v w : Boundary D, ∀ γ : Path v w, range γ ⊆ Ω →
          H n v < τ → τ < H n w → (S ∩ range γ).Nonempty := by
    intro n τ hτ
    obtain ⟨S,hS,hSc,_hSU,hSd,hSH,hhit⟩ := scalar_ambient_level E hE
      (fun i => E ⁻¹' ball (p (Ns n) i) (2*r n)) (w n) (hw n) (hadms n)
      (ms n) (hms n) d₁ hlateral τ hτ
    refine ⟨S,hS,hSc,hSd,hSH,?_⟩
    intro v w γ hγ hv hw'
    obtain ⟨v',rfl⟩ := interior_subset (hγ γ.source_mem_range)
    obtain ⟨w',rfl⟩ := interior_subset (hγ γ.target_mem_range)
    have hv' : f n v' < τ := by simpa only [H,CannonChart.extend_apply E hE.injective] using hv
    have hw'' : τ < f n w' := by simpa only [H,CannonChart.extend_apply E hE.injective] using hw'
    obtain ⟨t,ht⟩ := hhit γ (fun t => interior_subset (hγ (mem_range_self t))) hv' hw''
    exact ⟨γ t,ht,mem_range_self t⟩
  apply boundary_holder_scalar_impossible D hδ φ (fun n => ι (Ns n)) (fun n => p (Ns n)) r
    hr hrlim (fun n => hpsep (Ns n)) (fun n => hpnet (Ns n)) Ω O P isOpen_interior hO hOc hOΩ
    hP hPc hPO u ⟨v₀,q.source_mem_range,w₀,q.target_mem_range,hqvar.ne⟩
    (Real.log lam/(2*Real.log a)) hα huholder z₀ d₀ hd₀ hsep H hHrange hHcont hHlim d₁ hd₁ hlevels
  intro g K hK hKU J hJ
  let gg := boundaryHomeomorph D ⟨δ,hδ⟩ g
  let B := 2*Real.exp (visualExponent δ*(2*(3*D.graph.dist 1 g⁻¹+4*δ):ℕ))
  let Ag := 2*Real.exp (visualExponent δ*(2*(3*D.graph.dist 1 g+4*δ):ℕ))
  have hAg : 0 < Ag := by dsimp [Ag]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hupper : ∀ x y, dist (gg.symm x) (gg.symm y) ≤ B*dist x y :=
    boundaryTranslate_lipschitz_bound D hδ g⁻¹
  have hlower : ∀ x y, Ag⁻¹*dist x y ≤ dist (gg.symm x) (gg.symm y) := by
    intro x y
    have hh : dist (gg (gg.symm x)) (gg (gg.symm y)) ≤ Ag*dist (gg.symm x) (gg.symm y) :=
      boundaryTranslate_lipschitz_bound D hδ g (gg.symm x) (gg.symm y)
    simp only [gg.apply_symm_apply] at hh
    calc Ag⁻¹*dist x y = dist x y/Ag := by ring
         _ ≤ dist (gg.symm x) (gg.symm y) := (div_le_iff₀ hAg).mpr (by simpa only [mul_comm] using hh)
  obtain ⟨_C,_hC,_htail,hzero⟩ := transformed_scalar_energy_tail Q CP L J B Ag⁻¹ hpack hCP.le hL
    hJ hB (inv_pos.mpr hAg) hpaths E hE gg hlower hupper (fun n => ι (Ns n))
    (fun n => p (Ns n)) r hr hrlim (fun n => hpsep (Ns n)) w hw hadms ms hms
    (fun n => hmesh (ψ n)) (M ∘ Ns) (hMlim.comp hψ.tendsto_atTop) A hA.le
    (fun n => henergy (ψ n)) K hK hKU
  exact hzero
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


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryModulusSubexponential ===
section
section
section
section
noncomputable section
section
section
section
section
namespace CannonRelease
open CannonGraph CannonVisual CannonCells CannonCharts Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_modulus_subexponential (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    let a := Real.exp (2*visualExponent δ)
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ d : ℝ, 0 < d → d < diam (univ : Set (Boundary D)) → d ≤ 1/(LE*3^2) →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D),
    (∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j)) →
    (∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹) →
    ∀ lam : ℝ, 1 < lam → ∃ B : ℝ, 0 < B ∧ ∀ n,
      modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d) ≤ B*lam^n := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  intro d hd hdia hdc ι hι p hsep hnet lam hlam
  have hn := boundary_exponential_records_impossible D hδ φ d hd hdia hdc ι p hsep hnet lam hlam
  have hbnd : ∃ B : ℝ, ∀ n,
      modulus (fun i => ball (p n i) (2*(Real.exp (2*visualExponent δ)^n)⁻¹))
        (largeFamily d)/lam^n ≤ B := by
    by_contra h
    apply hn
    intro B
    by_contra hB
    apply h
    refine ⟨B,fun n => ?_⟩
    exact le_of_not_gt (fun hh => hB ⟨n,hh⟩)
  obtain ⟨B,hB⟩ := hbnd
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun n => ?_⟩
  have hh := hB n
  have hl : 0 < lam^n := pow_pos (lt_trans zero_lt_one hlam) n
  exact (div_le_iff₀ hl).mp (hh.trans (le_max_left ..))
end CannonRelease
end
section
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonScalarLocal
open CannonGrid CannonCells CannonRegularization CannonChart
variable {X ι : Type*} [MetricSpace X] [Fintype ι]
local instance : LocallyPathConnectedSpace unitInterval :=
  (isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).locallyPathConnectedSpace
local instance : PathConnectedSpace Square :=
  pathConnectedSpace_iff_connectedSpace.mpr inferInstance
end CannonScalarLocal
namespace CannonApprox
open CannonGrid CannonRegularization CannonLevel CannonCells CannonBands
variable {ι : Type*} [Fintype ι]
local instance : PathConnectedSpace (Strip height (1 / 3) (2 / 3)) :=
  strip_pathConnected _ _ (by norm_num) (by norm_num) (by norm_num)
end CannonApprox
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CannonAtomic
open scoped Classical
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
end CannonAtomic
namespace CannonAtomic
open Set MeasureTheory
open scoped Classical
end CannonAtomic
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace CannonScalarLimit
open CannonAtomic CannonAnnularCompactness CannonScales Set Filter Metric Topology MeasureTheory
open scoped Classical
end CannonScalarLimit
namespace CannonScalarLimit
open CannonAtomic CannonAnnularCompactness Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal
open scoped Classical
end CannonScalarLimit
open Set Filter Topology TopologicalSpace Metric
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.DomainImage ===
section
section
section
section
noncomputable section
section
section
section
namespace CannonApprox
open CannonMagnification CannonCrossEnergy Set Metric Filter Topology MeasureTheory
lemma onDomain_image_eq {X : Type*} [TopologicalSpace X] {Ω : Set X}
    (u : C(Ω,ℝ)) (A : Set X) (hA : A ⊆ Ω) :
    onDomain u '' A = u '' (Subtype.val ⁻¹' A) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hA hx⟩,hx,(onDomain_eq u x (hA hx)).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,onDomain_eq u x x.property⟩
end CannonApprox
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.RecordData ===
section
section
section
section
noncomputable section
section
section
section
namespace CannonApprox
open CannonMagnification CannonCrossEnergy Set Metric Filter Topology MeasureTheory
public structure RecordData {X Γ : Type*} [MetricSpace X] [MeasurableSpace X]
    (action : Γ → X ≃ₜ X) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (p : ∀ n, ι n → X) (r : ℕ → ℝ) where
  Ω : Set X
  isOpen : IsOpen Ω
  f : X → ℝ
  continuous : ContinuousOn f Ω
  unit : ∀ x ∈ Ω, f x ∈ Icc (0:ℝ) 1
  x₀ : X
  x₀mem : x₀ ∈ Ω
  variation : ∀ s : ℝ, 0 < s → ∃ y ∈ ball x₀ s, f y ≠ f x₀
  z₀ : X
  z₀not : z₀ ∉ Ω
  ν : FiniteMeasure X
  E : ℝ
  E_nonneg : 0 ≤ E
  Cμ : ℝ
  Cμ_pos : 0 < Cμ
  measure_bound : ∀ K : Set X, IsCompact K → K ⊆ Ω → ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ x ∈ K,
      closedBall x s ⊆ Ω ∧ (CannonCrossEnergy.oscillation f (closedBall x s))^2 ≤
        E*(ν (closedBall x (Cμ*s)) : ℝ)
  level : ℝ → Set X
  diameter : ℝ
  diameter_pos : 0 < diameter
  level_properties : ∀ t ∈ Ioo (0:ℝ) 1,
    IsCompact (level t) ∧ IsConnected (level t) ∧ diameter ≤ diam (level t) ∧
      ∀ y ∈ level t, y ∈ Ω → f y=t
  level_hits : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u v, ∀ γ : Path u v, range γ ⊆ Ω →
    f u < t → t < f v → (level t ∩ range γ).Nonempty
  H : ℕ → X → ℝ
  H_unit : ∀ n x, H n x ∈ Icc (0:ℝ) 1
  H_continuous : ∀ n, ContinuousOn (H n) Ω
  H_limit : ∀ K : Set X, IsCompact K → K ⊆ Ω → TendstoUniformlyOn H f atTop K
  H_diameter : ℝ
  H_diameter_pos : 0 < H_diameter
  H_level : ∀ n t, t ∈ Ioo (0:ℝ) 1 → ∃ K : Set X,
    IsCompact K ∧ IsConnected K ∧ H_diameter ≤ diam K ∧ (∀ y ∈ K, H n y=t) ∧
    ∀ u v, ∀ γ : Path u v, range γ ⊆ Ω → H n u < t → t < H n v →
      (K ∩ range γ).Nonempty
  energy : ∀ g : Γ, ∀ K : Set X, IsCompact K → K ⊆ action g '' Ω →
    ∀ J : ℝ, 0 < J → Tendsto (fun n => meshEnergy (p n) (r n) J
      (H n ∘ (action g).symm) K) atTop (𝓝 0)
end CannonApprox
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryRecordData ===
section
section
section
section
noncomputable section
section
section
section
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification
open CannonPacking CannonApprox CannonGrid CannonChart CannonCharts CannonCells CannonPlanar
open Set Metric Filter Topology MeasureTheory
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryRecordDataSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_record_data (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
    let a := Real.exp (2*visualExponent δ)
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ d : ℝ, 0 < d → d < diam (univ : Set (Boundary D)) → d ≤ 1/(LE*3^2) →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D),
    (∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j)) →
    (∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹) →
    (∀ B : ℝ, ∃ n, B < modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)) →
    ∃ Ns : ℕ → ℕ, StrictMono Ns ∧ Nonempty (RecordData
      (boundaryHomeomorph D ⟨δ,hδ⟩) (fun n => ι (Ns n)) (fun n => p (Ns n))
        (fun n => (a^(Ns n))⁻¹)) := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
  let _ : BorelSpace (Boundary D) := ⟨rfl⟩
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  dsimp only
  intro d hd hdia hdc ι hι p hpsep hpnet hunbounded
  let a := Real.exp (2*visualExponent δ)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  let M := fun n => modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  obtain ⟨e,he,A,hA,N,hN,hMlim,hrecord,ρ,m,hm,hρ,hadm,henergy,hmesh,u,hu,hvar,
      ν,_hν,ψ,hψ,hflim,hμlim⟩ :=
    boundary_record_scalar_limit D hδ φ d hd hdia hdc ι p hpsep hpnet 1 le_rfl
      (by simpa only [one_pow,div_one] using hunbounded)
  let E := e ∘ squareMap
  have hE : IsEmbedding E := he.isEmbedding.comp squareMap_embedding
  let Ns := N ∘ ψ
  have hNs : StrictMono Ns := hN.comp hψ
  let w := fun n => ρ (ψ n)
  let ms := m ∘ ψ
  have hms : ∀ n, 0 < ms n := fun n => hm (ψ n)
  have hw : ∀ n i, 0 ≤ w n i := fun n => hρ (ψ n)
  have hadms : ∀ n, Admissible (fun i => E ⁻¹' ball (p (Ns n) i) (2*(a^(Ns n))⁻¹)) (w n) :=
    fun n => hadm (ψ n)
  obtain ⟨Q,CP,_hQ,hCP,hpack⟩ := relative_polynomial_packing D hδ
  obtain ⟨L,hL,hpaths⟩ := boundary_controlled_paths D hδ φ
  obtain ⟨Cm,hCm,hmeasure,_hholder⟩ := geometric_limit_measure_holder φ d hd hdia a ha Q CP
    (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))
    (1/((8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*3^2)) L
    hpack hCP.le (by positivity) (by positivity) hL hdc hpaths
    (boundary_smallball_expansion D hδ) ι p hpsep hpnet E hE Ns w hw hadms ms hms
    (fun n => hmesh (ψ n)) 1 le_rfl (fun n => hrecord (ψ n)) hNs A hA.le
    (fun n => henergy (ψ n)) u ν hu hflim hμlim
  let Ω := interior (range E)
  have hf : ContinuousOn (onDomain u) Ω := continuousOn_onDomain u
  obtain ⟨top,bot,htop,hbot⟩ := hvar
  have hv : ∃ v ∈ Ω, ∃ w ∈ Ω, onDomain u v ≠ onDomain u w := by
    refine ⟨top,top.property,bot,bot.property,?_⟩
    simpa only [onDomain_eq u top top.property,onDomain_eq u bot bot.property,htop,hbot] using
      (zero_ne_one : (0:ℝ) ≠ 1)
  obtain ⟨x₀,hx₀,hroot⟩ := CannonNode.exists_nonlocally_constant (onDomain u) Ω
    (chart_square_pathConnected e he).isConnected.isPreconnected hv
  obtain ⟨dK,hdK,hK⟩ := constructed_scalar_continua E hE (fun n => ι (Ns n))
    (fun n => p (Ns n)) (fun n => (a^(Ns n))⁻¹) w hw hadms ms hms u hflim
  let K : ℝ → Set (Boundary D) := fun t => if ht : t ∈ Ioo (0:ℝ) 1 then (hK t ht).choose else ∅
  have hKprop (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := (hK t ht).choose_spec
  let r : ℕ → ℝ := fun n => (a^(Ns n))⁻¹
  have hr : ∀ n, 0 < r n := fun n => inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r,inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hNs.tendsto_atTop
  let f := fun n => scalar (fun i => E ⁻¹' ball (p (Ns n) i) (2*r n)) (w n) (ms n) (hms n)
  let H := fun n => CannonChart.extend E (f n)
  have hfprop (n : ℕ) := scalar_properties _ (w n) (hw n) (hadms n) (ms n) (hms n)
  have hHrange : ∀ n y, H n y ∈ Icc (0:ℝ) 1 := by
    intro n y
    by_cases hy : y ∈ range E
    · obtain ⟨z,rfl⟩ := hy
      change CannonChart.extend E (f n) (E z) ∈ Icc (0:ℝ) 1
      rw [CannonChart.extend_apply E hE.injective]
      exact (hfprop n).2.1 z
    · change Function.extend E (f n) (fun _ => 0) y ∈ Icc (0:ℝ) 1
      rw [Function.extend_apply' _ _ y hy]
      norm_num
  have hHcont (n : ℕ) : ContinuousOn (H n) Ω :=
    (continuousOn_extend E hE (f n) (hfprop n).1).mono interior_subset
  have hHlim : ∀ K : Set (Boundary D), IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn H (onDomain u) atTop K := by
    intro K hK hKΩ
    apply uniform_onDomain H u ?_ K hK hKΩ
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hflim
  obtain ⟨d₁,hd₁,hlateral⟩ := exists_chart_lateral_diameter E hE
  have hlevels : ∀ n τ, τ ∈ Ioo (0:ℝ) 1 →
      ∃ S : Set (Boundary D), IsCompact S ∧ IsConnected S ∧ d₁ ≤ diam S ∧
        (∀ y ∈ S, H n y = τ) ∧
        ∀ v w : Boundary D, ∀ γ : Path v w, range γ ⊆ Ω →
          H n v < τ → τ < H n w → (S ∩ range γ).Nonempty := by
    intro n τ hτ
    obtain ⟨S,hS,hSc,_hSU,hSd,hSH,hhit⟩ := scalar_ambient_level E hE
      (fun i => E ⁻¹' ball (p (Ns n) i) (2*r n)) (w n) (hw n) (hadms n)
      (ms n) (hms n) d₁ hlateral τ hτ
    refine ⟨S,hS,hSc,hSd,hSH,?_⟩
    intro v w γ hγ hv hw'
    obtain ⟨v',rfl⟩ := interior_subset (hγ γ.source_mem_range)
    obtain ⟨w',rfl⟩ := interior_subset (hγ γ.target_mem_range)
    have hv' : f n v' < τ := by simpa only [H,CannonChart.extend_apply E hE.injective] using hv
    have hw'' : τ < f n w' := by simpa only [H,CannonChart.extend_apply E hE.injective] using hw'
    obtain ⟨t,ht⟩ := hhit γ (fun t => interior_subset (hγ (mem_range_self t))) hv' hw''
    exact ⟨γ t,ht,mem_range_self t⟩
  refine ⟨Ns,hNs,⟨{
    Ω := Ω
    isOpen := isOpen_interior
    f := onDomain u
    continuous := hf
    unit := fun x hx => by simpa only [onDomain_eq u x hx] using hu ⟨x,hx⟩
    x₀ := x₀
    x₀mem := hx₀
    variation := hroot
    z₀ := e (0,0)
    z₀not := chart_origin_outside_square e he
    ν := ν
    E := Cm
    E_nonneg := hCm
    Cμ := 8*a*L
    Cμ_pos := by have := zero_lt_one.trans_le hL; positivity
    measure_bound := ?_
    level := K
    diameter := dK
    diameter_pos := hdK
    level_properties := ?_
    level_hits := ?_
    H := H
    H_unit := hHrange
    H_continuous := hHcont
    H_limit := hHlim
    H_diameter := d₁
    H_diameter_pos := hd₁
    H_level := hlevels
    energy := ?_
  }⟩⟩
  · intro T hT hTΩ
    obtain ⟨s₀,hs₀,hbound⟩ := hmeasure T hT hTΩ
    refine ⟨s₀,hs₀,fun s hs hss x hx => ?_⟩
    obtain ⟨hball,hb⟩ := hbound s hs hss x hx
    refine ⟨hball,?_⟩
    simpa only [CannonCrossEnergy.oscillation,CannonScalarLimit.osc,onDomain_image_eq u _ hball] using hb
  · intro t ht
    have hh := hKprop t ht
    simp only [K,dif_pos ht]
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1,fun y hy hyΩ => by
      rw [onDomain_eq u y hyΩ]
      exact hh.2.2.2.2.1 ⟨y,hyΩ⟩ hy⟩
  · intro t ht v w γ hγ hv hw'
    let γ' : Path (⟨v,hγ γ.source_mem_range⟩ : Ω) ⟨w,hγ γ.target_mem_range⟩ :=
      { toFun := fun s => ⟨γ s,hγ (mem_range_self s)⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have hv' : u ⟨v,hγ γ.source_mem_range⟩ < t := by
      simpa only [onDomain_eq u v (hγ γ.source_mem_range)] using hv
    have hw'' : t < u ⟨w,hγ γ.target_mem_range⟩ := by
      simpa only [onDomain_eq u w (hγ γ.target_mem_range)] using hw'
    obtain ⟨s,hs⟩ := (hKprop t ht).2.2.2.2.2 γ' hv' hw''
    change γ s ∈ (hK t ht).choose at hs
    exact ⟨γ s,by simpa only [K,dif_pos ht] using hs,mem_range_self s⟩
  · intro g K hK hKU J hJ
    let gg := boundaryHomeomorph D ⟨δ,hδ⟩ g
    let B := 2*Real.exp (visualExponent δ*(2*(3*D.graph.dist 1 g⁻¹+4*δ):ℕ))
    let Ag := 2*Real.exp (visualExponent δ*(2*(3*D.graph.dist 1 g+4*δ):ℕ))
    have hAg : 0 < Ag := by dsimp [Ag]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hupper : ∀ x y, dist (gg.symm x) (gg.symm y) ≤ B*dist x y :=
      boundaryTranslate_lipschitz_bound D hδ g⁻¹
    have hlower : ∀ x y, Ag⁻¹*dist x y ≤ dist (gg.symm x) (gg.symm y) := by
      intro x y
      have hh : dist (gg (gg.symm x)) (gg (gg.symm y)) ≤ Ag*dist (gg.symm x) (gg.symm y) :=
        boundaryTranslate_lipschitz_bound D hδ g (gg.symm x) (gg.symm y)
      simp only [gg.apply_symm_apply] at hh
      calc Ag⁻¹*dist x y = dist x y/Ag := by ring
           _ ≤ dist (gg.symm x) (gg.symm y) := (div_le_iff₀ hAg).mpr (by simpa only [mul_comm] using hh)
    obtain ⟨_C,_hC,_htail,hzero⟩ := transformed_scalar_energy_tail Q CP L J B Ag⁻¹ hpack hCP.le hL
      hJ hB (inv_pos.mpr hAg) hpaths E hE gg hlower hupper (fun n => ι (Ns n))
      (fun n => p (Ns n)) r hr hrlim (fun n => hpsep (Ns n)) w hw hadms ms hms
      (fun n => hmesh (ψ n)) (M ∘ Ns) (hMlim.comp hψ.tendsto_atTop) A hA.le
      (fun n => henergy (ψ n)) K hK hKU
    exact hzero
end CannonRelease
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.FlowSetup ===
section
section
section
section
noncomputable section
section
section
section
namespace CannonApprox
open Set Metric Filter Topology MeasureTheory CannonNode CannonMagnification CannonPacking CannonAnnular
public structure FlowSetup {X Γ : Type*} [MetricSpace X] [MeasurableSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ} (R : RecordData action ι p r)
    (ell L CE LE : ℝ) (Q : ℕ) where
  ε : ℝ
  εpos : 0 < ε
  local_domain : closedBall R.x₀ (2*ε) ⊆ R.Ω
  c₀ : ℝ
  A : ℝ
  B : ℝ
  cPat : ℝ
  H : ℝ
  core : 2*L+2 < c₀
  inner : A=4*L*c₀+20
  outer : B=A+10
  pattern : cPat=2*CE*(2*L)/(A-2)^2
  pattern_pos : 0 < cPat
  margin : 12*cPat*(B+2)^2*LE < c₀
  separation : max (4*(B+1)) (max (4*R.Cμ*c₀) 2) < H
  ρ : ℝ
  ρpos : 0 < ρ
  small : (B+2)*ρ ≤ ε
  cutoff : ρ ≤ ε/2
  n : ℕ
  npos : 0 < n
  decay : radius ell (160*(Q+1)*n) < 1/4
  S : SourceConstruction R.f R.x₀ ε ell c₀ A B H ρ Q n
  energy : ∀ g, ∑ i, (S.len g i)^2 ≤ R.E * (R.ν univ : ℝ)
  good : ∀ N : ℕ, ∃ g ≥ N, (1/2:ℝ) ≤ S.flow.goodMass g
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {p : ∀ n, ι n → X} {r : ℕ → ℝ}
theorem RecordData.make_flow (R : RecordData action ι p r)
    (Q : ℕ) (CP CE LE ell L d₀ : ℝ)
    (hpack : PolynomialPacking (X:=X) Q CP) (hCP : 0 ≤ CP)
    (hCE : 0 < CE) (hLE : 0 < LE) (hell : 0 < ell) (hL : 1 ≤ L)
    (hdc : d₀ ≤ 1/(9*LE))
    (M : ℕ → ℝ) (hMnon : ∀ j, 0 ≤ M j)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j)
    (δ : ℕ → Type*) [∀ j, Fintype (δ j)] (ξ : ∀ j, δ j → X)
    (hξ : ∀ j i i', i ≠ i' → radius ell j ≤ dist (ξ j i) (ξ j i'))
    (ω : ∀ j, δ j → ℝ) (hω : ∀ j, MacroscopicAdmissible (ξ j) (radius ell j) d₀ (ω j))
    (hωmass : ∀ j, (∑ i, (ω j i)^2) ≤ M j)
    (h : X → ℕ → X ≃ₜ X)
    (hexp : ∀ x k, Expansion (h x k) x (radius ell k) CE LE)
    (hpaths : ∀ x u v : X, ∀ s : ℝ, 0 < s → dist u x ≤ s → dist v x ≤ s →
      JoinedIn (ball x (L*s)) u v) :
    Nonempty (FlowSetup R ell L CE LE Q) := by
  classical
  obtain ⟨e,he,heΩ⟩ := Metric.isOpen_iff.mp R.isOpen R.x₀ R.x₀mem
  let ε := e/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hloc : closedBall R.x₀ (2*ε) ⊆ R.Ω :=
    (closedBall_subset_ball (by dsimp [ε]; linarith only [he])).trans heΩ
  have hKΩ : closedBall R.x₀ ε ⊆ R.Ω :=
    (closedBall_subset_closedBall (by linarith only [hε])).trans hloc
  obtain ⟨s₀,hs₀,hmeasure⟩ := R.measure_bound (closedBall R.x₀ ε) isClosed_closedBall.isCompact hKΩ
  obtain ⟨c₀,A,B,cPat,H,hcore,hinner,houter,hpattern,hcPat,hmargin,hsep⟩ :=
    exists_flow_constants hL hCE hLE R.Cμ_pos.le
  have hc₀ : 2 ≤ c₀ := by linarith only [hcore,hL]
  have hc₀pos : 0 < c₀ := by linarith only [hc₀]
  have hA : 1 ≤ A := by rw [hinner]; nlinarith only [hL,hc₀]
  have hAB : A+3 ≤ B := by rw [houter]; linarith
  have hB : 0 ≤ B+1 := by linarith only [hA,hAB]
  have hB₂ : 0 < B+2 := by linarith only [hB]
  have hH : 0 < H := lt_trans (by norm_num : (0:ℝ) < 2)
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hsep))
  have hLc : L*c₀ ≤ A := by rw [hinner]; nlinarith only [mul_pos (zero_lt_one.trans_le hL) hc₀pos]
  let ρ := min (s₀/c₀) (min (ε/(B+2)) (ε/2))
  have hρ : 0 < ρ := lt_min (div_pos hs₀ hc₀pos)
    (lt_min (div_pos hε hB₂) (by positivity))
  have hρs : c₀*ρ ≤ s₀ := by
    have hh := (le_div_iff₀ hc₀pos).mp (min_le_left (s₀/c₀) (min (ε/(B+2)) (ε/2)))
    simpa only [mul_comm,ρ] using hh
  have hρB : (B+2)*ρ ≤ ε := by
    have hmin : ρ ≤ ε/(B+2) := (min_le_right _ _).trans (min_le_left _ _)
    have hh := (le_div_iff₀ hB₂).mp hmin
    simpa only [mul_comm,ρ] using hh
  have hρcut : ρ ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n,hn,hθ,⟨S⟩⟩ := exists_source_construction Q CP A B H c₀ CE LE d₀ ell L
    hpack hCP hA hAB hH hc₀ hCE.le hLE hdc hell hL hLc M hMnon hM δ ξ hξ ω hω hωmass
    h hexp hpaths R.Ω R.f R.continuous R.unit R.level R.diameter R.diameter_pos
    (fun t ht => ⟨(R.level_properties t ht).2.1.isPreconnected,
      (R.level_properties t ht).2.2.1,(R.level_properties t ht).2.2.2⟩)
    R.level_hits R.x₀ ε ρ hε hρ hloc R.variation
  have hE : ∀ g, ∑ i, (S.len g i)^2 ≤ R.E*(R.ν univ : ℝ) := by
    apply S.level_energy R.ν.toMeasure R.Cμ R.E R.E_nonneg hB hc₀pos.le hθ
      (lt_of_le_of_lt (le_max_left _ _) hsep) ?_ ?_ ?_
    · have hh := lt_of_le_of_lt (le_max_left (4*R.Cμ*c₀) 2)
        (lt_of_le_of_lt (le_max_right (4*(B+1)) _) hsep)
      nlinarith only [hh,mul_pos R.Cμ_pos hc₀pos]
    · intro x hx s hs hsr
      have hh := hmeasure (c₀*s) (mul_pos hc₀pos hs)
        ((mul_le_mul_of_nonneg_left hsr hc₀pos.le).trans hρs) x hx
      exact R.continuous.mono hh.1
    · intro x hx s hs hsr y hy z hz
      have hh := hmeasure (c₀*s) (mul_pos hc₀pos hs)
        ((mul_le_mul_of_nonneg_left hsr hc₀pos.le).trans hρs) x hx
      have hb := (isCompact_closedBall x (c₀*s)).image_of_continuousOn (R.continuous.mono hh.1)
      have hyl := csInf_le hb.bddBelow (mem_image_of_mem R.f hy)
      have hyu := le_csSup hb.bddAbove (mem_image_of_mem R.f hy)
      have hzl := csInf_le hb.bddBelow (mem_image_of_mem R.f hz)
      have hzu := le_csSup hb.bddAbove (mem_image_of_mem R.f hz)
      have hd : |R.f y-R.f z| ≤ CannonCrossEnergy.oscillation R.f (closedBall x (c₀*s)) := by
        unfold CannonCrossEnergy.oscillation
        exact abs_le.mpr ⟨by linarith only [hyl,hzu],by linarith only [hzl,hyu]⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
      change (R.f y-R.f z)^2 ≤ R.E*(R.ν (closedBall x (R.Cμ*(c₀*s))) : ℝ)
      simpa only [sq_abs] using hsq.trans hh.2
  exact ⟨{
    ε := ε, εpos := hε, local_domain := hloc, c₀ := c₀, A := A, B := B,
    cPat := cPat, H := H, core := hcore, inner := hinner, outer := houter,
    pattern := hpattern, pattern_pos := hcPat, margin := hmargin, separation := hsep,
    ρ := ρ, ρpos := hρ, small := hρB, cutoff := hρcut, n := n, npos := hn, decay := hθ,
    S := S, energy := hE, good := S.arbitrarily_late_good hell hn _ hE }⟩
end CannonApprox
end
section
section
section
open Set Topology
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G)
variable (hthin : D.ThinTriangles)
local instance flowSetupRaySetoid1 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) (hthin : D.ThinTriangles)
local instance flowSetupRaySetoid2 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid3 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid4 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid5 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid6 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid7 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid8 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid9 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid10 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid11 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid12 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid13 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid14 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid15 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid16 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid17 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
open Set Metric Topology
namespace CannonRelease
open CannonGraph CannonVisual CannonPaths Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowSetupRaySetoid18 : Setoid (BasedRay D) := raySetoid D
end CannonRelease
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.BoundaryRecordFlow ===
section
section
section
section
noncomputable section
section
section
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonPacking CannonApprox CannonCells CannonCharts
open CannonNode CannonAnnular Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_record_flow (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
    let ell := 2*visualExponent δ
    let a := Real.exp ell
    let CE := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ d : ℝ, 0 < d → d < diam (univ : Set (Boundary D)) → d ≤ 1/(LE*3^2) →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D),
    (∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j)) →
    (∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹) →
    (∀ B : ℝ, ∃ n, B < modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)) →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∃ CP : ℝ, 0 < CP ∧ PolynomialPacking (X:=Boundary D) Q CP ∧
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ x u v : Boundary D, ∀ s : ℝ, 0 < s → dist u x ≤ s → dist v x ≤ s →
        JoinedIn (ball x (L*s)) u v) ∧
    ∃ Ns : ℕ → ℕ, StrictMono Ns ∧ ∃ R : RecordData
      (boundaryHomeomorph D ⟨δ,hδ⟩) (fun n => ι (Ns n)) (fun n => p (Ns n))
        (fun n => (a^(Ns n))⁻¹), Nonempty (FlowSetup R ell L CE LE Q) := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
  let _ : BorelSpace (Boundary D) := ⟨rfl⟩
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  dsimp only
  intro d hd hdia hdc ι hι p hpsep hpnet hunbounded
  let ell := 2*visualExponent δ
  let a := Real.exp ell
  let CE := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  have hell : 0 < ell := mul_pos (by norm_num) (visualExponent_pos δ)
  have hr (j : ℕ) : 0 < (a^j)⁻¹ := inv_pos.mpr (pow_pos (Real.exp_pos _) _)
  let M := fun j => modulus (fun i => ball (p j i) (2*(a^j)⁻¹)) (largeFamily d)
  have hmin (j : ℕ) : 0 < M j ∧ ∃ ω : ι j → ℝ,
      MacroscopicAdmissible (p j) ((a^j)⁻¹) d ω ∧ (∑ i, (ω i)^2)=M j := by
    apply sphere_macro_modulus_minimum φ d hd hdia (p j) ((a^j)⁻¹)
    intro x
    obtain ⟨i,hi⟩ := hpnet j x
    exact ⟨i,mem_ball.mpr (by rw [dist_comm]; linarith only [hi,hr j])⟩
  choose ω hω using fun j => (hmin j).2
  obtain ⟨Q,CP,hQ,hCP,hpack⟩ := relative_polynomial_packing D hδ
  obtain ⟨L,hL,hpaths⟩ := boundary_controlled_paths D hδ φ
  have hp : ∀ x u v : Boundary D, ∀ s : ℝ, 0 < s → dist u x ≤ s → dist v x ≤ s →
      JoinedIn (ball x (L*s)) u v := by
    intro x u v s hs hu hv
    convert hpaths x u v s hs (by simpa only [dist_comm] using hu) (by simpa only [dist_comm] using hv) using 1
    ext z
    simp only [mem_ball,mem_ofPred_eq,dist_comm]
  obtain ⟨Ns,hNs,⟨R⟩⟩ := boundary_record_data D hδ φ d hd hdia hdc ι p hpsep hpnet hunbounded
  refine ⟨Q,hQ,CP,hCP,hpack,L,hL,hp,Ns,hNs,R,?_⟩
  apply R.make_flow Q CP CE LE ell L d hpack hCP.le (by dsimp [CE]; positivity)
    (by dsimp [LE]; positivity) hell hL (by
      change d ≤ 1/(LE*3^2) at hdc
      simpa only [show (3:ℝ)^2=9 by norm_num,mul_comm LE 9] using hdc)
    M (fun j => (hmin j).1.le)
    (boundary_modulus_subexponential D hδ φ d hd hdia hdc ι p hpsep hpnet) ι p
    (fun j i i' hne => by simpa only [radius_eq_power] using hpsep j i i' hne) ω
    (fun j => by simpa only [radius_eq_power] using (hω j).1)
    (fun j => (hω j).2.le) (boundaryExpansion D hδ)
    (fun x j => by simpa only [radius_eq_power] using boundaryExpansion_formula D hδ x j) hp
end CannonRelease
end
section
open Set Topology
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G)
variable (hthin : D.ThinTriangles)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) (hthin : D.ThinTriangles)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.IntervalAvoidingShortRange ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
namespace CannonPairs
open Set Metric Filter Topology CannonApprox CannonCrossEnergyLocal
lemma interval_avoiding_short_range {u v l h : ℝ} (huv : u < v)
    (hshort : h-l < (v-u)/4) :
    ∃ a d e : ℝ, u < a ∧ a < d ∧ d < v ∧ 0 < e ∧
      ∀ t ∈ Icc a d, ∀ z ∈ Icc l h, e ≤ |t-z| := by
  by_cases hl : u+(v-u)/4 < l
  · refine ⟨u+(v-u)/12,u+(v-u)/6,(v-u)/12,by linarith,by linarith,
      by linarith,by linarith,?_⟩
    intro t ht z hz
    have hh : (v-u)/12 ≤ z-t := by linarith only [hl,ht.2,hz.1]
    exact hh.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hl' := le_of_not_gt hl
    refine ⟨u+2*(v-u)/3,u+5*(v-u)/6,(v-u)/12,by linarith,by linarith,
      by linarith,by linarith,?_⟩
    intro t ht z hz
    exact (show (v-u)/12 ≤ t-z by linarith only [huv,hshort,hl',ht.1,hz.2]).trans
      (le_abs_self _)
lemma cells_into_puncture_exterior {X : Type*} [MetricSpace X]
    (ι : ℕ → Type*) (p : ∀ n, ι n → X) (r : ℕ → ℝ)
    (hrlim : Tendsto r atTop (𝓝 0)) (b c : X) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i,
      (ball (p n i) (2*r n) ∩ {z | ρ ≤ dist z b ∧ ε ≤ dist z c}).Nonempty →
      closedBall (p n i) (2*r n) ⊆ {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c} := by
  have ht : ∀ᶠ n in atTop, 4*r n < min ρ ε/2 := by
    have hh : Tendsto (fun n => 4*r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul hrlim :
        Tendsto (fun n => 4*r n) atTop (𝓝 (4*0)))
    exact hh.eventually_lt_const (div_pos (lt_min hρ hε) (by norm_num))
  filter_upwards [ht] with n hn
  intro i hi z hz
  obtain ⟨t,hti,htK⟩ := hi
  have htz := dist_triangle t (p n i) z
  have hti' := mem_ball.mp hti
  have hzi := mem_closedBall.mp hz
  rw [dist_comm (p n i) z] at htz
  have hbtri := dist_triangle t z b
  have hctri := dist_triangle t z c
  have hbmin := min_le_left ρ ε
  have hcmin := min_le_right ρ ε
  obtain ⟨htb,htc⟩ := htK
  constructor <;> linarith
theorem path_forces_opposite_oscillation {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (f w : ℕ → X → ℝ) (W V : X → ℝ) (b c : X)
    (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (v₀ v₁ : X) (γ : Path v₀ v₁) (hvar : W v₀ < W v₁)
    (hP : ∀ x ∈ range γ, ρ < dist x b)
    (q : ℝ) (hq : 0 < q)
    (hgap : ∀ x ∈ range γ, ∀ z ∈ closedBall b ρ, q ≤ |V x-V z|)
    (hW : ContinuousOn W (closedBall c ε))
    (hflim : TendstoUniformlyOn f W atTop (closedBall c ε))
    (hwlimP : TendstoUniformlyOn w V atTop (range γ))
    (hwlimB : TendstoUniformlyOn w V atTop (closedBall b ρ))
    (hfcont : ∀ᶠ n in atTop,
      ContinuousOn (f n) {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c})
    (hwcont : ∀ᶠ n in atTop,
      ContinuousOn (w n) {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c})
    (hfe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (f n)
      {z | ρ ≤ dist z b ∧ ε ≤ dist z c}) atTop (𝓝 0))
    (hwe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (w n)
      {z | ρ ≤ dist z b ∧ ε ≤ dist z c}) atTop (𝓝 0))
    (hlevels : ∀ a d : ℝ, W v₀ < a → a < d → d < W v₁ →
      ∀ᶠ n in atTop, ∀ t ∈ Icc a d, ∃ D : Set X,
        IsCompact D ∧ IsConnected D ∧ (D ∩ range γ).Nonempty ∧
        (∀ x ∈ D, f n x = t) ∧ ∃ z ∈ D, dist z b < ρ) :
    (W v₁-W v₀)/4 ≤ CannonCrossEnergy.oscillation W (closedBall c ε) := by
  by_contra hn
  have hshort : sSup (W '' closedBall c ε)-sInf (W '' closedBall c ε) <
      (W v₁-W v₀)/4 := lt_of_not_ge hn
  obtain ⟨a,d,e,hva,had,hdv,he,hegap⟩ := interval_avoiding_short_range hvar hshort
  have hCc : IsCompact (closedBall c ε) := isClosed_closedBall.isCompact
  have havoid : ∀ᶠ n in atTop, ∀ t ∈ Icc a d, ∀ z ∈ closedBall c ε, f n z ≠ t := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hflim e he] with n hn
    intro t ht z hz hzt
    have hwr := CannonCrossEnergyLocal.mem_rangeInterval hW hCc hz
    have hg := hegap t ht (W z) hwr
    have hh := hn z hz
    rw [Real.dist_eq,hzt,abs_sub_comm] at hh
    exact (not_lt_of_ge hg) hh
  have hwgap : ∀ᶠ n in atTop, ∀ x ∈ range γ, ∀ z, dist z b = ρ →
      q/2 ≤ |w n x-w n z| := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hwlimP (q/4) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hwlimB (q/4) (by positivity)] with n hnP hnB
    intro x hx z hz
    have hzB : z ∈ closedBall b ρ := mem_closedBall.mpr hz.le
    have hxerr := hnP x hx
    have hzerr := hnB z hzB
    rw [Real.dist_eq] at hxerr hzerr
    have hg := hgap x hx z hzB
    have ha := abs_sub_le (V x) (w n x) (V z)
    have hb := abs_sub_le (w n x) (w n z) (V z)
    rw [abs_sub_comm (w n z) (V z)] at hb
    linarith
  apply escaping_level_energy_obstruction ι p r hr hpnet f w
    (fun _ => {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c}) b c ρ ε (range γ) hP a d (q/2)
    had (by positivity) (Eventually.of_forall (by
      intro n z hz
      constructor <;> linarith [hz.1,hz.2]))
    (cells_into_puncture_exterior ι p r hrlim b c hρ hε) hfcont hwcont hwgap _ hfe hwe
  filter_upwards [hlevels a d hva had hdv,havoid] with n hn hnA
  intro t ht
  obtain ⟨D,hD,hDconn,hDP,hDlev,hDesc⟩ := hn t ht
  refine ⟨D,hD,hDconn,hDP,hDlev,hDesc,?_⟩
  intro z hz
  by_contra hnz
  exact hnA t ht z (mem_closedBall.mpr (lt_of_not_ge hnz).le) (hDlev z hz)
end CannonPairs
namespace CannonPairs
open Set Metric Filter Topology CannonApprox CannonCrossEnergyLocal
lemma separated_paths_avoid_short_range {X : Type*} [TopologicalSpace X]
    (V : X → ℝ) (P₀ P₁ E : Set X) (hP₀ : IsCompact P₀) (hne : P₀.Nonempty)
    (hE : IsCompact E) (hVP : ContinuousOn V P₀) (hVE : ContinuousOn V E)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ P₀, ∀ y ∈ P₁, V x+δ ≤ V y)
    (hshort : CannonCrossEnergy.oscillation V E < δ/4) :
    (∀ x ∈ P₀, ∀ z ∈ E, δ/4 ≤ |V x-V z|) ∨
    (∀ x ∈ P₁, ∀ z ∈ E, δ/4 ≤ |V x-V z|) := by
  let u₀ := sSup (V '' P₀)
  have hbound₀ : ∀ x ∈ P₀, V x ≤ u₀ := by
    intro x hx
    exact le_csSup (hP₀.image_of_continuousOn hVP).bddAbove (mem_image_of_mem V hx)
  have hbound₁ : ∀ y ∈ P₁, u₀+δ ≤ V y := by
    intro y hy
    have hh : u₀ ≤ V y-δ := csSup_le (hne.image V) (by
      rintro _ ⟨x,hx,rfl⟩
      linarith only [hsep x hx y hy])
    linarith only [hh]
  by_cases hhi : sSup (V '' E) ≤ u₀+δ/2
  · right
    intro x hx z hz
    have hzx := (CannonCrossEnergyLocal.mem_rangeInterval hVE hE hz).2
    have hxx := hbound₁ x hx
    exact (show δ/4 ≤ V x-V z by linarith only [hhi,hzx,hxx,hδ]).trans (le_abs_self _)
  · left
    have hhi' := lt_of_not_ge hhi
    intro x hx z hz
    have hzx := (CannonCrossEnergyLocal.mem_rangeInterval hVE hE hz).1
    have hxx := hbound₀ x hx
    dsimp [CannonCrossEnergy.oscillation] at hshort
    have hh : δ/4 ≤ V z-V x := by linarith only [hhi',hzx,hxx,hshort]
    exact hh.trans (by rw [abs_sub_comm]; exact le_abs_self _)
theorem two_path_pair_alternative {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (f w : ℕ → X → ℝ) (W V : X → ℝ) (b c : X)
    (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (v₀ v₁ : Bool → X) (γ : ∀ s, Path (v₀ s) (v₁ s))
    (gap δ : ℝ) (hgap : 0 < gap) (hδ : 0 < δ)
    (hvar : ∀ s, gap ≤ W (v₁ s)-W (v₀ s))
    (hP : ∀ s, ∀ x ∈ range (γ s), ρ < dist x b)
    (hsep : ∀ x ∈ range (γ false), ∀ y ∈ range (γ true), V x+δ ≤ V y)
    (hVP : ContinuousOn V (range (γ false)))
    (hVE : ContinuousOn V (closedBall b ρ))
    (hW : ContinuousOn W (closedBall c ε))
    (hflim : TendstoUniformlyOn f W atTop (closedBall c ε))
    (hwlimP : ∀ s, TendstoUniformlyOn w V atTop (range (γ s)))
    (hwlimB : TendstoUniformlyOn w V atTop (closedBall b ρ))
    (hfcont : ∀ᶠ n in atTop,
      ContinuousOn (f n) {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c})
    (hwcont : ∀ᶠ n in atTop,
      ContinuousOn (w n) {z | ρ/2 ≤ dist z b ∧ ε/2 ≤ dist z c})
    (hfe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (f n)
      {z | ρ ≤ dist z b ∧ ε ≤ dist z c}) atTop (𝓝 0))
    (hwe : Tendsto (fun n => meshEnergy (p n) (r n) 2 (w n)
      {z | ρ ≤ dist z b ∧ ε ≤ dist z c}) atTop (𝓝 0))
    (hlevels : ∀ s, ∀ a d : ℝ, W (v₀ s) < a → a < d → d < W (v₁ s) →
      ∀ᶠ n in atTop, ∀ t ∈ Icc a d, ∃ D : Set X,
        IsCompact D ∧ IsConnected D ∧ (D ∩ range (γ s)).Nonempty ∧
        (∀ x ∈ D, f n x = t) ∧ ∃ z ∈ D, dist z b < ρ) :
    gap/4 ≤ CannonCrossEnergy.oscillation W (closedBall c ε) ∨
      δ/4 ≤ CannonCrossEnergy.oscillation V (closedBall b ρ) := by
  by_cases hv : δ/4 ≤ CannonCrossEnergy.oscillation V (closedBall b ρ)
  · exact Or.inr hv
  left
  have hor := separated_paths_avoid_short_range V (range (γ false)) (range (γ true))
    (closedBall b ρ) (isCompact_range (γ false).continuous) (range_nonempty _)
    isClosed_closedBall.isCompact hVP hVE δ hδ hsep (lt_of_not_ge hv)
  obtain ⟨s,hs⟩ : ∃ s : Bool, ∀ x ∈ range (γ s), ∀ z ∈ closedBall b ρ,
      δ/4 ≤ |V x-V z| := by
    rcases hor with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hh := path_forces_opposite_oscillation ι p r hr hrlim hpnet f w W V b c ρ ε
    hρ hε (v₀ s) (v₁ s) (γ s) (by linarith only [hgap,hvar s]) (hP s) (δ/4)
    (by positivity) hs hW hflim (hwlimP s) hwlimB hfcont hwcont hfe hwe (hlevels s)
  linarith only [hh,hvar s]
end CannonPairs
end
namespace CannonPairs
open Set Metric Filter Topology CannonMagnification CannonApprox
lemma uniformly_on_preimage {X : Type*} [MetricSpace X] (h : X ≃ₜ X)
    (H : ℕ → X → ℝ) (f : X → ℝ) (Ω T : Set X)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ Ω → TendstoUniformlyOn H f atTop K)
    (hT : IsCompact T) (hTΩ : h.symm '' T ⊆ Ω) :
    TendstoUniformlyOn (fun n => H n ∘ h.symm) (f ∘ h.symm) atTop T :=
  ((hlim (h.symm '' T) (hT.image h.symm.continuous) hTΩ).comp h.symm).mono
    (fun _ hx => mem_image_of_mem _ hx)
lemma continuousOn_preimage {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    (f : X → ℝ) (Ω T : Set X) (hf : ContinuousOn f Ω) (hTΩ : h.symm '' T ⊆ Ω) :
    ContinuousOn (f ∘ h.symm) T :=
  hf.comp h.symm.continuous.continuousOn (fun _ hx => hTΩ (mem_image_of_mem _ hx))
lemma puncture_exterior_domain {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x p : X) (R U A ε : ℝ) (Ω : Set X)
    (hR : 0 < R) (hA : 0 < A) (hroom : 2*U/A ≤ ε)
    (hΩ : closedBall x ε ⊆ Ω)
    (hupper : ∀ y, dist (h y) p*denominator x R y ≤ U*R) :
    h.symm '' {z | A*R/2 ≤ dist z p} ⊆ Ω := by
  rintro y ⟨z,hz,rfl⟩
  apply hΩ
  rw [mem_closedBall,dist_comm]
  have hD : 0 ≤ denominator x R (h.symm z) := hR.le.trans (le_max_left _ _)
  have hm := mul_le_mul_of_nonneg_right hz hD
  have hu := hupper (h.symm z)
  rw [h.apply_symm_apply] at hu
  have hd : denominator x R (h.symm z) ≤ 2*U/A := by
    apply (le_div_iff₀ hA).mpr
    have hh : R*(A*denominator x R (h.symm z)) ≤ R*(2*U) := by
      nlinarith only [hm,hu]
    simpa only [mul_comm A] using (mul_le_mul_iff_right₀ hR).mp hh
  exact (le_max_right _ _).trans (hd.trans hroom)
lemma pattern_puncture_distance {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x p : X) (R V B cutoff : ℝ)
    (hR : 0 < R) (hV : 0 < V) (hB : 1 ≤ B) (hsmall : B*R ≤ cutoff)
    (hlower : ∀ y, denominator x R y ≤ cutoff →
      R ≤ V*dist (h y) p*denominator x R y)
    (T : Set X) (hT : h.symm '' T ⊆ closedBall x (B*R)) :
    ∀ z ∈ T, 1/(V*B) ≤ dist z p := by
  intro z hz
  have hd := mem_closedBall.mp (hT (mem_image_of_mem _ hz))
  have hD : denominator x R (h.symm z) ≤ B*R := by
    apply max_le (by nlinarith only [hB,hR])
    simpa only [dist_comm] using hd
  have hh := hlower (h.symm z) (hD.trans hsmall)
  rw [h.apply_symm_apply] at hh
  have hm := mul_le_mul_of_nonneg_left hD (mul_nonneg hV.le (dist_nonneg (x:=z) (y:=p)))
  have hh' : R*1 ≤ R*(V*B*dist z p) := by nlinarith only [hh,hm]
  have hz' := (mul_le_mul_iff_right₀ hR).mp hh'
  exact (div_le_iff₀ (mul_pos hV (zero_lt_one.trans_le hB))).mpr (by nlinarith only [hz'])
lemma wide_image_enters {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x p : X) (R U A d : ℝ) (hR : 0 < R)
    (hd : 0 < d) (hA : 3*U/d < A)
    (hupper : ∀ y, dist (h y) p*denominator x R y ≤ U*R)
    (K : Set X) (hK : d ≤ diam K) :
    ∃ z ∈ h '' K, dist z p < A*R := by
  obtain ⟨y,hy,hyfar⟩ := exists_far_of_diam K d hd hK x
  have hm := mul_le_mul_of_nonneg_left (hyfar.trans (le_max_right R (dist x y)))
    (dist_nonneg (x:=h y) (y:=p))
  change dist (h y) p*(d/3) ≤ dist (h y) p*denominator x R y at hm
  have hh : dist (h y) p ≤ (3*U/d)*R := by
    apply (mul_le_mul_iff_left₀ (show 0 < d/3 by positivity)).mp
    calc
      _ ≤ U*R := hm.trans (hupper y)
      _ = ((3*U/d)*R)*(d/3) := by field_simp
  exact ⟨h y,mem_image_of_mem h hy,hh.trans_lt (mul_lt_mul_of_pos_right hA hR)⟩
theorem transformed_level_paths {X : Type*} [MetricSpace X] [CompactSpace X]
    (Ω : Set X) (H : ℕ → X → ℝ) (f : X → ℝ)
    (hfunit : ∀ x ∈ Ω, f x ∈ Icc (0:ℝ) 1)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ Ω → TendstoUniformlyOn H f atTop K)
    (d : ℝ) (hd : 0 < d)
    (hlevels : ∀ n t, t ∈ Ioo (0:ℝ) 1 → ∃ K : Set X,
      IsCompact K ∧ IsConnected K ∧ d ≤ diam K ∧ (∀ y ∈ K, H n y=t) ∧
      ∀ u v, ∀ γ : Path u v, range γ ⊆ Ω → H n u < t → t < H n v →
        (K ∩ range γ).Nonempty)
    (h : X ≃ₜ X) (x p : X) (R U A : ℝ) (hR : 0 < R) (hA : 3*U/d < A)
    (hupper : ∀ y, dist (h y) p*denominator x R y ≤ U*R)
    (v₀ v₁ : X) (γ : Path v₀ v₁) (hγ : h.symm '' range γ ⊆ Ω)
    (a b : ℝ) (ha : f (h.symm v₀) < a) (_hab : a < b) (hb : b < f (h.symm v₁)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∃ D : Set X,
      IsCompact D ∧ IsConnected D ∧ (D ∩ range γ).Nonempty ∧
      (∀ y ∈ D, (H n ∘ h.symm) y=t) ∧ ∃ y ∈ D, dist y p < A*R := by
  let π : Path (h.symm v₀) (h.symm v₁) := γ.map h.symm.continuous
  have hπ : range π ⊆ Ω := by
    rintro y ⟨s,rfl⟩
    exact hγ (mem_image_of_mem _ (mem_range_self s))
  have huv₀ : 0 ≤ f (h.symm v₀) := (hfunit _ (hπ π.source_mem_range)).1
  have huv₁ : f (h.symm v₁) ≤ 1 := (hfunit _ (hπ π.target_mem_range)).2
  have hconv := hlim (range π) (isCompact_range π.continuous) hπ
  have ht₀ : ∀ᶠ n in atTop, H n (h.symm v₀) < a :=
    (hconv.tendsto_at π.source_mem_range).eventually_lt_const ha
  have ht₁ : ∀ᶠ n in atTop, b < H n (h.symm v₁) :=
    (hconv.tendsto_at π.target_mem_range).eventually_const_lt hb
  filter_upwards [ht₀,ht₁] with n hn₀ hn₁
  intro t ht
  have htt : t ∈ Ioo (0:ℝ) 1 := ⟨huv₀.trans_lt (ha.trans_le ht.1),ht.2.trans_lt (hb.trans_le huv₁)⟩
  obtain ⟨K,hK,hKc,hKd,hKt,hhit⟩ := hlevels n t htt
  obtain ⟨z,hz,⟨s,hs⟩⟩ := hhit _ _ π hπ (hn₀.trans_le ht.1) (ht.2.trans_lt hn₁)
  refine ⟨h '' K,hK.image h.continuous,hKc.image h h.continuous.continuousOn,?_,?_,
    wide_image_enters h x p R U A d hR hd hA hupper K hKd⟩
  · refine ⟨γ s,?_,mem_range_self s⟩
    refine ⟨z,hz,?_⟩
    rw [← hs]
    exact h.apply_symm_apply (γ s)
  · rintro y ⟨z,hz,rfl⟩
    simpa only [Function.comp_apply,h.symm_apply_apply] using hKt z hz
end CannonPairs
open Set Filter Metric Topology CannonMagnification CannonApprox
namespace CannonPairs
theorem fixed_source_pair {X : Type*} [MetricSpace X] [CompactSpace X]
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (Ω : Set X) (H : ℕ → X → ℝ) (f : X → ℝ)
    (hf : ContinuousOn f Ω) (hH : ∀ n, ContinuousOn (H n) Ω)
    (hfunit : ∀ x ∈ Ω, f x ∈ Icc (0:ℝ) 1)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ Ω → TendstoUniformlyOn H f atTop K)
    (d : ℝ) (hd : 0 < d)
    (hlevels : ∀ n t, t ∈ Ioo (0:ℝ) 1 → ∃ K : Set X,
      IsCompact K ∧ IsConnected K ∧ d ≤ diam K ∧ (∀ y ∈ K, H n y=t) ∧
      ∀ u v, ∀ γ : Path u v, range γ ⊆ Ω → H n u < t → t < H n v →
        (K ∩ range γ).Nonempty)
    (hi hj : X ≃ₜ X) (xi xj pi pj : X) (R U A ε : ℝ)
    (hR : 0 < R) (hA : 0 < A) (hwide : 3*U/d < A)
    (hroom : 2*U/A ≤ ε) (hΩi : closedBall xi ε ⊆ Ω) (hΩj : closedBall xj ε ⊆ Ω)
    (hui : ∀ y, dist (hi y) pi*denominator xi R y ≤ U*R)
    (huj : ∀ y, dist (hj y) pj*denominator xj R y ≤ U*R)
    (hfar : 2*A*R ≤ dist pi pj)
    (v₀ v₁ : Bool → X) (γ : ∀ s, Path (v₀ s) (v₁ s))
    (hP : ∀ s z, z ∈ range (γ s) → A*R < dist z pi ∧ A*R < dist z pj)
    (gap δ : ℝ) (hgap : 0 < gap) (hδ : 0 < δ)
    (hvar : ∀ s, gap ≤ f (hi.symm (v₁ s))-f (hi.symm (v₀ s)))
    (hsep : ∀ x ∈ range (γ false), ∀ y ∈ range (γ true),
      f (hj.symm x)+δ ≤ f (hj.symm y))
    (hei : ∀ K : Set X, IsCompact K → hi.symm '' K ⊆ Ω →
      Tendsto (fun n => meshEnergy (p n) (r n) 2 (H n ∘ hi.symm) K) atTop (𝓝 0))
    (hej : ∀ K : Set X, IsCompact K → hj.symm '' K ⊆ Ω →
      Tendsto (fun n => meshEnergy (p n) (r n) 2 (H n ∘ hj.symm) K) atTop (𝓝 0)) :
    gap/4 ≤ CannonCrossEnergy.oscillation f (hi.symm '' closedBall pj (A*R)) ∨
      δ/4 ≤ CannonCrossEnergy.oscillation f (hj.symm '' closedBall pi (A*R)) := by
  have hρ : 0 < A*R := mul_pos hA hR
  have hDi := puncture_exterior_domain hi xi pi R U A ε Ω hR hA hroom hΩi hui
  have hDj := puncture_exterior_domain hj xj pj R U A ε Ω hR hA hroom hΩj huj
  have hbi : hi.symm '' closedBall pj (A*R) ⊆ Ω := by
    apply Subset.trans (image_mono ?_) hDi
    intro z hz
    have hz' := mem_closedBall.mp hz
    have htri := dist_triangle pi z pj
    rw [dist_comm pi z] at htri
    change A*R/2 ≤ dist z pi
    linarith only [hfar,htri,hz',hρ]
  have hbj : hj.symm '' closedBall pi (A*R) ⊆ Ω := by
    apply Subset.trans (image_mono ?_) hDj
    intro z hz
    have hz' := mem_closedBall.mp hz
    have htri := dist_triangle pi z pj
    rw [dist_comm pi z] at htri
    change A*R/2 ≤ dist z pj
    linarith only [hfar,htri,hz',hρ]
  have hpathi (s : Bool) : hi.symm '' range (γ s) ⊆ Ω := by
    apply Subset.trans (image_mono ?_) hDi
    intro z hz
    change A*R/2 ≤ dist z pi
    linarith only [(hP s z hz).1,hρ]
  have hpathj (s : Bool) : hj.symm '' range (γ s) ⊆ Ω := by
    apply Subset.trans (image_mono ?_) hDj
    intro z hz
    change A*R/2 ≤ dist z pj
    linarith only [(hP s z hz).2,hρ]
  let T : Set X := {z | A*R/2 ≤ dist z pi ∧ A*R/2 ≤ dist z pj}
  let K : Set X := {z | A*R ≤ dist z pi ∧ A*R ≤ dist z pj}
  have hTi : hi.symm '' T ⊆ Ω :=
    (image_mono (fun _ hz => hz.1)).trans hDi
  have hTj : hj.symm '' T ⊆ Ω :=
    (image_mono (fun _ hz => hz.2)).trans hDj
  have hKT : K ⊆ T := by
    intro z hz
    exact ⟨(by linarith only [hρ] : A*R/2 ≤ A*R).trans hz.1,
      (by linarith only [hρ] : A*R/2 ≤ A*R).trans hz.2⟩
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hh := two_path_pair_alternative ι p r hr hrlim hpnet
    (fun n => H n ∘ hi.symm) (fun n => H n ∘ hj.symm)
    (f ∘ hi.symm) (f ∘ hj.symm) pi pj (A*R) (A*R) hρ hρ v₀ v₁ γ gap δ
    hgap hδ hvar (fun s z hz => (hP s z hz).1) hsep
    (continuousOn_preimage hj f Ω _ hf (hpathj false))
    (continuousOn_preimage hj f Ω _ hf hbj)
    (continuousOn_preimage hi f Ω _ hf hbi)
    (uniformly_on_preimage hi H f Ω _ hlim isClosed_closedBall.isCompact hbi)
    (fun s => uniformly_on_preimage hj H f Ω _ hlim (isCompact_range (γ s).continuous) (hpathj s))
    (uniformly_on_preimage hj H f Ω _ hlim isClosed_closedBall.isCompact hbj)
    (Eventually.of_forall (fun n => continuousOn_preimage hi (H n) Ω T (hH n) hTi))
    (Eventually.of_forall (fun n => continuousOn_preimage hj (H n) Ω T (hH n) hTj))
    (hei K hK ((image_mono hKT).trans hTi))
    (hej K hK ((image_mono hKT).trans hTj))
    (fun s a b ha hab hb => transformed_level_paths Ω H f hfunit hlim d hd hlevels
      hi xi pi R U A hR hwide hui (v₀ s) (v₁ s) (γ s) (hpathi s) a b ha hab hb)
  simpa only [CannonCrossEnergy.oscillation, image_comp] using hh
end CannonPairs
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.FlowPatternSetup ===
section
section
section
section
noncomputable section
section
section
section
section
namespace CannonApprox
open Set Metric Filter Topology CannonNode CannonMagnification CannonPairs
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ}
omit [CompactSpace X] in
lemma FlowSetup.margins {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hL : 1 ≤ L) (_hCE : 0 ≤ CE) (hLE : 0 ≤ LE) :
    2 < F.A ∧ 0 ≤ F.B ∧ 0 < F.c₀ ∧ 2*L ≤ F.c₀ ∧
      CE*(2*L) ≤ (F.cPat/2)*(F.A-2)^2 ∧
      LE*(10*F.cPat)*(F.B+1)*(F.B+2) < F.c₀ ∧ 4*(F.B+1) < F.H := by
  have hc : 0 < F.c₀ := by linarith only [F.core,hL]
  have hA : 2 < F.A := by rw [F.inner]; nlinarith only [hc,hL]
  have hB : 0 ≤ F.B := by rw [F.outer]; linarith only [hA]
  have hpat : CE*(2*L) = (F.cPat/2)*(F.A-2)^2 := by
    rw [F.pattern]
    field_simp [ne_of_gt (sub_pos.mpr hA)]
  have hm : LE*(10*F.cPat)*(F.B+1)*(F.B+2) ≤ 12*F.cPat*(F.B+2)^2*LE := by
    have hb : 0 ≤ F.B+2 := by positivity
    have hnorm : LE*(10*F.cPat)*(F.B+1)*(F.B+2) =
        (10*(F.B+1))*((F.cPat*LE)*(F.B+2)) := by ring
    rw [hnorm]
    calc
      _ ≤ (12*(F.B+2))*((F.cPat*LE)*(F.B+2)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hB])
          (mul_nonneg (mul_nonneg F.pattern_pos.le hLE) hb)
      _ = _ := by ring
  exact ⟨hA,hB,hc,by linarith only [F.core],hpat.le,hm.trans_lt F.margin,
    (le_max_left _ _).trans_lt F.separation⟩
omit [CompactSpace X] in
lemma FlowSetup.center_puncture {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hB : 0 ≤ F.B+1) (g : ℕ) (i : Fin (F.S.flow.size g)) :
    F.ε ≤ dist (F.S.center g i) T.z₀ := by
  by_contra hn
  have hi := mem_closedBall.mp (F.S.center_mem hB g i)
  apply T.z₀not (F.local_domain ?_)
  rw [mem_closedBall]
  have ht := dist_triangle T.z₀ (F.S.center g i) T.x₀
  rw [dist_comm T.z₀ (F.S.center g i)] at ht
  linarith only [ht,hi,lt_of_not_ge hn]
theorem RecordData.pattern_pair (T : RecordData action ι p r)
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (gi gj : Γ) (xi xj pi pj : X) (R U V A B cutoff ε : ℝ)
    (hR : 0 < R) (hV : 0 < V) (hA : 0 < A) (hB : 1 ≤ B)
    (hwide : 3*U/T.H_diameter < A) (hroom : 2*U/A ≤ ε)
    (hΩi : closedBall xi ε ⊆ T.Ω) (hΩj : closedBall xj ε ⊆ T.Ω)
    (hui : ∀ y, dist (action gi y) pi*denominator xi R y ≤ U*R)
    (huj : ∀ y, dist (action gj y) pj*denominator xj R y ≤ U*R)
    (hli : ∀ y, denominator xi R y ≤ cutoff →
      R ≤ V*dist (action gi y) pi*denominator xi R y)
    (hlj : ∀ y, denominator xj R y ≤ cutoff →
      R ≤ V*dist (action gj y) pj*denominator xj R y)
    (hsmall : B*R ≤ cutoff) (havoid : A*R < 1/(V*B)) (hfar : 2*A*R ≤ dist pi pj)
    (Pat : Bool → Set X)
    (hPati : ∀ s, (action gi).symm '' Pat s ⊆ closedBall xi (B*R))
    (hPatj : ∀ s, (action gj).symm '' Pat s ⊆ closedBall xj (B*R))
    (v₀ v₁ : Bool → X) (γ : ∀ s, Path (v₀ s) (v₁ s))
    (hγ : ∀ s, range (γ s) ⊆ Pat s)
    (κ li lj : ℝ) (hκ : 0 < κ) (hli_pos : 0 < li) (hlj_pos : 0 < lj)
    (hgap : ∀ s, κ*li ≤ T.f ((action gi).symm (v₁ s))-T.f ((action gi).symm (v₀ s)))
    (hsep : ∀ x ∈ Pat false, ∀ y ∈ Pat true,
      T.f ((action gj).symm x)+lj/4 ≤ T.f ((action gj).symm y)) :
    (min (κ/4) (1/16))*li ≤ CannonCrossEnergy.oscillation T.f
      ((action gi).symm '' closedBall pj (A*R)) ∨
    (min (κ/4) (1/16))*lj ≤ CannonCrossEnergy.oscillation T.f
      ((action gj).symm '' closedBall pi (A*R)) := by
  have hP : ∀ s z, z ∈ range (γ s) → A*R < dist z pi ∧ A*R < dist z pj := by
    intro s z hz
    exact ⟨havoid.trans_le (pattern_puncture_distance (action gi) xi pi R V B cutoff
      hR hV hB hsmall hli (Pat s) (hPati s) z (hγ s hz)),
      havoid.trans_le (pattern_puncture_distance (action gj) xj pj R V B cutoff
      hR hV hB hsmall hlj (Pat s) (hPatj s) z (hγ s hz))⟩
  have henergy (g : Γ) (K : Set X) (hK : IsCompact K) (hKΩ : (action g).symm '' K ⊆ T.Ω) :
      Tendsto (fun n => meshEnergy (p n) (r n) 2 (T.H n ∘ (action g).symm) K) atTop (𝓝 0) := by
    apply T.energy g K hK _ 2 (by norm_num)
    intro z hz
    exact ⟨(action g).symm z,hKΩ (mem_image_of_mem _ hz),(action g).apply_symm_apply z⟩
  have hh := fixed_source_pair ι p r hr hrlim hpnet T.Ω T.H T.f T.continuous T.H_continuous
    T.unit T.H_limit T.H_diameter T.H_diameter_pos T.H_level
    (action gi) (action gj) xi xj pi pj R U A ε hR hA hwide hroom hΩi hΩj hui huj hfar
    v₀ v₁ γ hP (κ*li) (lj/4) (mul_pos hκ hli_pos) (by positivity) hgap
    (fun x hx y hy => hsep x (hγ false hx) y (hγ true hy)) (henergy gi) (henergy gj)
  rcases hh with hh | hh
  · left
    calc
      _ ≤ (κ/4)*li := mul_le_mul_of_nonneg_right (min_le_left _ _) hli_pos.le
      _ = (κ*li)/4 := by ring
      _ ≤ _ := hh
  · right
    calc
      _ ≤ (1/16)*lj := mul_le_mul_of_nonneg_right (min_le_right _ _) hlj_pos.le
      _ = (lj/4)/4 := by ring
      _ ≤ _ := hh
end CannonApprox
end
section
section
section
section
section
section
section
section
section
namespace CannonCapacity
open Finset Set
open scoped Classical
end CannonCapacity
end
section
open Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
section
open Set Metric Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Finset
open scoped Classical
end CannonCapacity
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow
open scoped Classical
end CannonNode
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification
open scoped Classical
end CannonNode
end
section
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
namespace CannonNode
open Set Metric Finset CannonFlow
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification CannonFlow
open scoped Classical
end CannonNode
end
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
end CannonPairCost
end
namespace CannonNode.SourceConstruction
open Set Metric Finset Filter Topology CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
namespace CannonNode.SourceConstruction
open Set Metric Finset MeasureTheory CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
end
namespace CannonNode
open Set Metric CannonCapacity CannonMagnification
namespace SourceConstruction
open scoped Classical
variable {X : Type*} [MetricSpace X] [ProperSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end SourceConstruction
end CannonNode
end
namespace CannonApprox
open Set Metric CannonNode CannonMagnification
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ}
public structure FlowPatternSetup (T : RecordData action ι p r) {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q)
    (h : ∀ g, Fin (F.S.flow.size g) → X ≃ₜ X) where
  net : Finset X
  net_nonempty : net.Nonempty
  pat : ∀ g, Fin (F.S.flow.size g) → Bool → net
  data : ∀ g i, F.S.good (F.S.state g i) →
    ∃ v₀ v₁ : Bool → X, ∃ γ : ∀ s, Path (v₀ s) (v₁ s),
      (∀ s, range (γ s) ⊆ closedBall ((pat g i s : net) : X)
        (3*F.cPat*radius ell (160*(Q+1)*F.n))) ∧
      (∀ s, F.S.κ*F.S.len g i ≤ T.f ((h g i).symm (v₁ s))-T.f ((h g i).symm (v₀ s))) ∧
      (∀ s, (h g i).symm '' closedBall ((pat g i s : net) : X)
        (3*F.cPat*radius ell (160*(Q+1)*F.n)) ⊆ closedBall (F.S.center g i) ((F.B+2)*F.S.scale g)) ∧
      ∀ z ∈ closedBall ((pat g i false : net) : X) (3*F.cPat*radius ell (160*(Q+1)*F.n)),
        ∀ w ∈ closedBall ((pat g i true : net) : X) (3*F.cPat*radius ell (160*(Q+1)*F.n)),
          T.f ((h g i).symm z)+F.S.len g i/4 ≤ T.f ((h g i).symm w)
theorem exists_flow_patterns (T : RecordData action ι p r) {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hL : 1 ≤ L) (hCE : 0 ≤ CE) (hLE : 0 ≤ LE)
    (hpaths : ∀ x u w : X, ∀ r : ℝ, 0 < r → dist u x ≤ r → dist w x ≤ r →
      JoinedIn (ball x (L*r)) u w)
    (h : ∀ g, Fin (F.S.flow.size g) → X ≃ₜ X)
    (hexp : ∀ g i, Expansion (h g i) (F.S.center g i) (F.S.scale g) CE LE) :
    Nonempty (FlowPatternSetup T F h) := by
  classical
  obtain ⟨hA,hB,hc,hcore,hcoef₁,hcoef₂,hH⟩ := F.margins hL hCE hLE
  obtain ⟨Z,_,hnet,_⟩ := CannonNet.exists_compact_net (X:=X)
    (F.cPat*radius ell (160*(Q+1)*F.n)) (mul_pos F.pattern_pos (radius_pos _ _))
  obtain ⟨z,hz,_⟩ := hnet T.x₀
  have hZ : Z.Nonempty := ⟨z,hz⟩
  let ballOf : (Bool → Z) → Bool → Set X := fun pat s =>
    closedBall (pat s : X) (3*F.cPat*radius ell (160*(Q+1)*F.n))
  let HasPattern (g : ℕ) (i : Fin (F.S.flow.size g)) (pat : Bool → Z) : Prop :=
    ∃ v₀ v₁ : Bool → X, ∃ γ : ∀ s, Path (v₀ s) (v₁ s),
      (∀ s, range (γ s) ⊆ ballOf pat s) ∧
      (∀ s, F.S.κ*F.S.len g i ≤ T.f ((h g i).symm (v₁ s))-T.f ((h g i).symm (v₀ s))) ∧
      (∀ s, (h g i).symm '' ballOf pat s ⊆ closedBall (F.S.center g i) ((F.B+2)*F.S.scale g)) ∧
      ∀ z ∈ ballOf pat false, ∀ w ∈ ballOf pat true,
        T.f ((h g i).symm z)+F.S.len g i/4 ≤ T.f ((h g i).symm w)
  have hp : ∀ g i, F.S.good (F.S.state g i) → ∃ pat, HasPattern g i pat := by
    intro g i hi
    have hexp' : Expansion (h g i) (F.S.state g i).center
        (radius ell (F.S.state g i).depth) CE LE := by
      rw [F.S.state_depth g i]
      exact hexp g i
    obtain ⟨pat,v₀,v₁,γ,hγ,hgap,hball,hsep⟩ := F.S.node_pattern (fun z : Z => (z:X))
      T.Ω T.continuous F.local_domain L CE LE F.cPat hL hCE hLE F.pattern_pos
      hA hB hcore hcoef₁ hcoef₂ F.small
      (fun x => by obtain ⟨z,hz,hd⟩ := hnet x; exact ⟨⟨z,hz⟩,hd⟩) hpaths
      (F.S.state g i) hi (h g i) hexp'
    refine ⟨pat,v₀,v₁,γ,hγ,hgap,?_,hsep⟩
    intro s y hy
    obtain ⟨w,hw,hball⟩ := hball s
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨u,hu,huv⟩ := hball hv
    rw [← huv,(h g i).symm_apply_apply]
    have hloc := (F.S.Yloc (F.S.state g i) w hw).2
    have hsm := mul_le_mul_of_nonneg_right F.S.pattern_small (radius_pos ell (F.S.state g i).depth).le
    have ht := dist_triangle u w (F.S.center g i)
    change dist u w < F.c₀*radius ell ((F.S.state g i).depth+160*(Q+1)*F.n) at hu
    rw [radius_add] at hu
    rw [mem_closedBall]
    rw [F.S.state_depth g i] at hu hloc hsm
    change F.c₀*radius ell (160*(Q+1)*F.n)*F.S.scale g ≤ 1*F.S.scale g at hsm
    change dist w (F.S.center g i) ≤ (F.B+1)*F.S.scale g at hloc
    change dist u w < F.c₀*(radius ell (160*(Q+1)*F.n)*F.S.scale g) at hu
    nlinarith only [ht,hu,hloc,hsm]
  let pat : ∀ g, Fin (F.S.flow.size g) → Bool → Z := fun g i =>
    if hi : F.S.good (F.S.state g i) then (hp g i hi).choose else fun _ => ⟨z,hz⟩
  refine ⟨⟨Z,hZ,pat,?_⟩⟩
  intro g i hi
  dsimp only [pat]
  rw [dif_pos hi]
  exact (hp g i hi).choose_spec
end CannonApprox
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.NearProbabilityBound ===
section
section
section
section
noncomputable section
section
section
namespace CannonPairs
open Finset
open scoped Classical
theorem near_probability_bound {ι α : Type*} [Fintype α]
    (S : Finset ι) (ancestor : ι → α) (P : ι → ℝ) (W : α → ℝ)
    (N : ℕ) (c : ℝ) (hc : 0 ≤ c) (hW : ∀ a, 0 ≤ W a)
    (hcount : ∀ a, (S.filter (fun i => ancestor i = a)).card ≤ N)
    (hweight : ∀ i ∈ S, P i ≤ c*W (ancestor i)) :
    ∑ i ∈ S, P i ≤ (N:ℝ)*c*∑ a, W a := by
  classical
  have heq : ∑ i ∈ S, c*W (ancestor i) =
      ∑ a, ((S.filter (fun i => ancestor i = a)).card : ℝ)*(c*W a) := by
    calc
      _ = ∑ i ∈ S, ∑ a : α, if ancestor i = a then c*W a else 0 := by
        apply sum_congr rfl
        intro i hi
        simp
      _ = ∑ a, ∑ i ∈ S.filter (fun i => ancestor i = a), c*W a := by
        rw [sum_comm]
        simp only [sum_filter]
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ i ∈ S, c*W (ancestor i) := sum_le_sum hweight
    _ = _ := heq
    _ ≤ ∑ a, (N:ℝ)*(c*W a) := by
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount a) (mul_nonneg hc (hW a))
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro a _; ring
lemma card_filter_product {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (rel : ι → κ → Prop) :
    ((S ×ˢ T).filter (fun p => rel p.1 p.2)).card =
      ∑ i ∈ S, (T.filter (rel i)).card := by
  classical
  simp only [card_eq_sum_ones,sum_filter,sum_product]
theorem far_pairs_card {ι : Type*} (S : Finset ι) (P : ι → ℝ)
    (near : ι → ι → Prop) (pstar ε : ℝ) (hpstar : 0 < pstar)
    (hlower : ∀ i ∈ S, pstar ≤ P i)
    (hnearmass : ∀ i ∈ S, ∑ j ∈ S.filter (near i), P j ≤ ε)
    (hsmall : 2*ε ≤ (S.card:ℝ)*pstar) :
    (S.card:ℝ)^2/2 ≤ (((S ×ˢ S).filter (fun p => ¬ near p.1 p.2)).card : ℝ) := by
  classical
  have hnear (i : ι) (hi : i ∈ S) :
      ((S.filter (near i)).card:ℝ)*pstar ≤ ε := by
    calc
      _ = ∑ j ∈ S.filter (near i), pstar := by simp
      _ ≤ ∑ j ∈ S.filter (near i), P j := sum_le_sum (fun j hj => hlower j (mem_filter.mp hj).1)
      _ ≤ ε := hnearmass i hi
  have hfar (i : ι) (hi : i ∈ S) :
      (S.card:ℝ)/2 ≤ ((S.filter (fun j => ¬ near i j)).card:ℝ) := by
    have heq := card_filter_add_card_filter_not (s:=S) (p:=near i)
    have heq' : ((S.filter (near i)).card:ℝ)+((S.filter (fun j => ¬ near i j)).card:ℝ) = S.card := by
      exact_mod_cast heq
    have hh := hnear i hi
    nlinarith only [hsmall,heq',hh,hpstar]
  have heq : (((S ×ˢ S).filter (fun p => ¬ near p.1 p.2)).card : ℝ) =
      ∑ i ∈ S, ((S.filter (fun j => ¬ near i j)).card : ℝ) := by
    simp only [card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,sum_filter,sum_product,
      Nat.cast_ite,Nat.cast_zero]
  calc
    _ = ∑ _i ∈ S, (S.card:ℝ)/2 := by simp; ring
    _ ≤ ∑ i ∈ S, ((S.filter (fun j => ¬ near i j)).card : ℝ) := sum_le_sum hfar
    _ = _ := heq.symm
theorem pair_orientation_fiber {ι : Type*} (S : Finset (ι × ι))
    (orient : ι × ι → ι × ι)
    (horient : ∀ p ∈ S, orient p = p ∨ orient p = p.swap)
    (q : ι × ι) :
    (S.filter (fun p => orient p = q)).card ≤ 2 := by
  classical
  have hsub : S.filter (fun p => orient p = q) ⊆ {q,q.swap} := by
    intro p hp
    obtain ⟨hp,heq⟩ := mem_filter.mp hp
    rcases horient p hp with h | h
    · have : p=q := h.symm.trans heq
      simp [this]
    · have : p=q.swap := by have hh := congrArg Prod.swap (h.symm.trans heq); simpa using hh
      simp [this]
  calc
    _ ≤ ( {q,q.swap} : Finset (ι × ι)).card := Finset.card_le_card hsub
    _ ≤ ({q.swap} : Finset (ι × ι)).card + 1 := card_insert_le _ _
    _ = 2 := by simp
theorem ordered_cost_multiplicity {X ι : Type*} (S : Finset ι)
    (B : ι → ι → Set X) (A : ι → Set X) (N M : ℕ)
    (hsource : ∀ i ∈ S, ∀ j ∈ S, B i j ⊆ A i)
    (hfirst : ∀ x, (S.filter (fun i => x ∈ A i)).card ≤ N)
    (hsecond : ∀ i ∈ S, ∀ x, (S.filter (fun j => x ∈ B i j)).card ≤ M) :
    ∀ x, ((S ×ˢ S).filter (fun p => x ∈ B p.1 p.2)).card ≤ N*M := by
  classical
  intro x
  rw [card_filter_product S S (fun i j => x ∈ B i j)]
  have heq : ∑ i ∈ S, (S.filter (fun j => x ∈ B i j)).card =
      ∑ i ∈ S.filter (fun i => x ∈ A i), (S.filter (fun j => x ∈ B i j)).card := by
    symm
    apply sum_subset (filter_subset _ _) ?_
    intro i hi hnot
    have hx : x ∉ A i := by simpa only [mem_filter,hi,true_and] using hnot
    have hf : S.filter (fun j => x ∈ B i j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj,hxB⟩ := mem_filter.mp hj
      exact hx (hsource i hi j hj hxB)
    simp [hf]
  rw [heq]
  calc
    _ ≤ ∑ _i ∈ S.filter (fun i => x ∈ A i), M :=
      sum_le_sum (fun i hi => hsecond i (mem_filter.mp hi).1 x)
    _ = (S.filter (fun i => x ∈ A i)).card*M := by simp
    _ ≤ N*M := Nat.mul_le_mul_right M (hfirst x)
end CannonPairs
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.DyadicBin ===
section
section
section
section
noncomputable section
section
section
section
section
namespace CannonPairs
open Finset
open scoped Classical
lemma dyadic_bin {p : ℝ} (m : ℕ) (hp : (2:ℝ)^(-(m:ℤ)) ≤ p) (hp1 : p ≤ 1) :
    ∃ j : Fin (m+1), (2:ℝ)^(-((j.val+1:ℕ):ℤ)) ≤ p ∧
      p ≤ 2*(2:ℝ)^(-((j.val+1:ℕ):ℤ)) := by
  let S : Finset ℕ := (range (m+1)).filter (fun j => p ≤ (2:ℝ)^(-(j:ℤ)))
  have hS : S.Nonempty := ⟨0,by simp [S,hp1]⟩
  let j := S.max' hS
  have hjS : j ∈ S := max'_mem _ _
  have hjm : j ≤ m := by have := (mem_filter.mp hjS).1; simp only [mem_range] at this; omega
  have hjp : p ≤ (2:ℝ)^(-(j:ℤ)) := (mem_filter.mp hjS).2
  have hpow : (2:ℝ)^(-(j:ℤ)) = 2*(2:ℝ)^(-((j+1:ℕ):ℤ)) := by
    rw [Nat.cast_add,Nat.cast_one,neg_add,zpow_add₀ (by norm_num)]
    norm_num
    ring
  refine ⟨⟨j,by omega⟩,?_,by simpa only [hpow] using hjp⟩
  by_cases hj : j = m
  · simpa only [hj] using (le_trans (by
      rw [Nat.cast_add,Nat.cast_one,neg_add,zpow_add₀ (by norm_num)]
      norm_num) hp)
  · by_contra hn
    have hjnext : j+1 ∈ S := by
      simp only [S,mem_filter,mem_range]
      exact ⟨by omega,(lt_of_not_ge hn).le⟩
    have hh : j+1 ≤ j := le_max' S (j+1) hjnext
    omega
theorem probability_pattern_class {ι π : Type*} [Fintype ι] [Fintype π]
    [Nonempty π] (P : ι → ℝ) (pattern : ι → π) (good : ι → Prop)
    (m : ℕ) (mass : ℝ) (_hP : ∀ i, 0 ≤ P i) (hP1 : ∀ i, P i ≤ 1)
    (hmass : mass ≤ ∑ i ∈ univ.filter (fun i => good i ∧ (2:ℝ)^(-(m:ℤ)) ≤ P i), P i) :
    ∃ S : Finset ι, ∃ pat : π, ∃ Pstar : ℝ, 0 < Pstar ∧
      (∀ i ∈ S, good i ∧ pattern i = pat ∧ Pstar ≤ P i ∧ P i ≤ 2*Pstar) ∧
      mass/((Fintype.card π : ℝ)*(m+1)) ≤ ∑ i ∈ S, P i := by
  classical
  let eligible : Finset ι := univ.filter (fun i => good i ∧ (2:ℝ)^(-(m:ℤ)) ≤ P i)
  have hbin : ∀ i ∈ eligible, ∃ j : Fin (m+1), (2:ℝ)^(-((j.val+1:ℕ):ℤ)) ≤ P i ∧
      P i ≤ 2*(2:ℝ)^(-((j.val+1:ℕ):ℤ)) :=
    fun i hi => dyadic_bin m (mem_filter.mp hi).2.2 (hP1 i)
  let bin : ι → Fin (m+1) := fun i => if hi : i ∈ eligible then (hbin i hi).choose else 0
  let cls : π × Fin (m+1) → Finset ι := fun k => eligible.filter (fun i => (pattern i,bin i) = k)
  have hsum : ∑ k : π × Fin (m+1), ∑ i ∈ cls k, P i = ∑ i ∈ eligible, P i := by
    simp only [cls,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp
  have hcpos : 0 < (Fintype.card π : ℝ)*(m+1) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (by positivity)
  have hcls : ∃ k : π × Fin (m+1), mass/((Fintype.card π : ℝ)*(m+1)) ≤ ∑ i ∈ cls k, P i := by
    by_contra hn
    have hlt : (∑ k : π × Fin (m+1), ∑ i ∈ cls k, P i) <
        ∑ _k : π × Fin (m+1), mass/((Fintype.card π : ℝ)*(m+1)) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun k _ => lt_of_not_ge (fun hk => hn ⟨k,hk⟩))
    have heq : (∑ _k : π × Fin (m+1), mass/((Fintype.card π : ℝ)*(m+1))) = mass := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    rw [hsum,heq] at hlt
    exact (not_lt_of_ge hmass) hlt
  obtain ⟨⟨pat,j⟩,hk⟩ := hcls
  refine ⟨cls (pat,j),pat,(2:ℝ)^(-((j.val+1:ℕ):ℤ)),zpow_pos (by norm_num) _,?_,hk⟩
  intro i hi
  obtain ⟨hei,heq⟩ := mem_filter.mp hi
  have hbini : bin i = j := congrArg Prod.snd heq
  have hselect := (hbin i hei).choose_spec
  have hbinEq : bin i = (hbin i hei).choose := dif_pos hei
  rw [← hbinEq,hbini] at hselect
  exact ⟨(mem_filter.mp hei).2.1,congrArg Prod.fst heq,hselect⟩
lemma discarded_weight_bound {ι : Type*} [Fintype ι] (P : ι → ℝ)
    (good : ι → Prop) (threshold mass : ℝ) (ht : 0 ≤ threshold)
    (hmass : mass ≤ ∑ i ∈ Finset.univ.filter good, P i) :
    mass-(Fintype.card ι : ℝ)*threshold ≤
      ∑ i ∈ Finset.univ.filter (fun i => good i ∧ threshold ≤ P i), P i := by
  classical
  have hh : ∑ i ∈ Finset.univ.filter good, P i ≤
      (∑ i ∈ Finset.univ.filter (fun i => good i ∧ threshold ≤ P i), P i)+
        (Fintype.card ι : ℝ)*threshold := by
    calc
      _ ≤ ∑ i : ι, ((if good i ∧ threshold ≤ P i then P i else 0)+threshold) := by
        rw [sum_filter]
        apply sum_le_sum
        intro i _
        by_cases hg : good i <;> by_cases hi : threshold ≤ P i <;>
          simp only [hg,hi,and_self,and_true,and_false,ite_true,ite_false,zero_add]
        · exact le_add_of_nonneg_right ht
        · exact (lt_of_not_ge hi).le
        · exact ht
        · exact ht
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp
  linarith only [hmass,hh]
end CannonPairs
end
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
end CannonPairCost
end
namespace CannonPairs
open Finset Filter Topology
open scoped Classical
theorem eventually_probability_class {ι : ℕ → Type*} [∀ g, Fintype (ι g)]
    {π : Type*} [Fintype π] [Nonempty π]
    (P : ∀ g, ι g → ℝ) (pat : ∀ g, ι g → π) (good : ∀ g, ι g → Prop)
    (depth : ℕ → ℕ) (hdepth : Tendsto depth atTop atTop)
    (C a : ℝ) (_hC : 0 ≤ C)
    (hcard : ∀ g, (Fintype.card (ι g) : ℝ) ≤ C*Real.exp (a*depth g))
    (hP : ∀ g i, 0 ≤ P g i) (hP1 : ∀ g i, P g i ≤ 1) :
    ∃ J : ℕ, ∀ᶠ g in atTop,
      (1/2:ℝ) ≤ ∑ i ∈ univ.filter (good g), P g i →
      ∃ S : Finset (ι g), ∃ v : π, ∃ pstar : ℝ, 0 < pstar ∧
        (∀ i ∈ S, good g i ∧ pat g i=v ∧ pstar ≤ P g i ∧ P g i ≤ 2*pstar) ∧
        1/(6*(Fintype.card π : ℝ)*((J*depth g:ℕ)+1)) ≤ (S.card:ℝ)*pstar := by
  classical
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (Real.exp a) (by norm_num : (1:ℝ)<2)
  let q := Real.exp a/(2:ℝ)^J
  have hq : 0 ≤ q := (div_pos (Real.exp_pos _) (by positivity)).le
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr hJ
  have hlim : Tendsto (fun g => C*q^(depth g)) atTop (𝓝 0) := by
    have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).comp hdepth).const_mul C
    simpa only [mul_zero,Function.comp_def] using hh
  have hevent := hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))
  refine ⟨J,hevent.mono ?_⟩
  intro g hg hgood
  let th : ℝ := (2:ℝ)^(-((J*depth g:ℕ):ℤ))
  have hth : 0 ≤ th := (zpow_pos (by norm_num) _).le
  have hdisc : (Fintype.card (ι g) : ℝ)*th ≤ 1/6 := by
    calc
      _ ≤ (C*Real.exp (a*depth g))*th := mul_le_mul_of_nonneg_right (hcard g) hth
      _ = C*q^(depth g) := by
        dsimp [th,q]
        rw [zpow_neg, zpow_mul, zpow_natCast, zpow_natCast]
        rw [mul_comm a, Real.exp_nat_mul, div_pow]
        ring
      _ ≤ _ := hg.le
  have hmass : (1/3:ℝ) ≤ ∑ i ∈ univ.filter (fun i => good g i ∧ th ≤ P g i), P g i := by
    have hh := discarded_weight_bound (P g) (good g) th (1/2) hth hgood
    linarith only [hh,hdisc]
  obtain ⟨S,v,pstar,hp,hclass,hm⟩ := probability_pattern_class (P g) (pat g) (good g)
    (J*depth g) (1/3) (hP g) (hP1 g) hmass
  refine ⟨S,v,pstar,hp,hclass,?_⟩
  have hupper : (∑ i ∈ S, P g i) ≤ (S.card:ℝ)*(2*pstar) := by
    calc
      _ ≤ ∑ _i ∈ S, 2*pstar := sum_le_sum (fun i hi => (hclass i hi).2.2.2)
      _ = _ := by simp
  have hc : 0 < (Fintype.card π : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < ((J*depth g:ℕ):ℝ)+1 := by positivity
  have heq : (1/3:ℝ)/((Fintype.card π:ℝ)*((J*depth g:ℕ)+1)) =
      2*(1/(6*(Fintype.card π:ℝ)*((J*depth g:ℕ)+1))) := by
    field_simp
    norm_num
  rw [heq] at hm
  linarith only [hm,hupper]
end CannonPairs
end
section
namespace CannonPairs
open Filter Topology
lemma division_difference_tendsto {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun g : ℕ => g-g/q) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (2*N)] with g hg
  have hm := Nat.mul_div_le g q
  have h2 : 2*(g/q) ≤ g := by nlinarith
  omega
theorem division_geometric_tail {q : ℕ} (hq : 0 < q) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (k D : ℝ) (hk : 0 ≤ k) (hD : 0 ≤ D) :
    Tendsto (fun g : ℕ => (k+D*g)*r^(g/q)) atTop (𝓝 0) := by
  have hm := Nat.tendsto_div_const_atTop (ne_of_gt hq)
  have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp hm
  have h₁ := (tendsto_self_mul_const_pow_of_lt_one hr hr1).comp hm
  have hlim : Tendsto (fun g : ℕ => (k+D*(q:ℝ))*r^(g/q)+
      (D*(q:ℝ))*((g/q:ℕ):ℝ)*r^(g/q)) atTop (𝓝 0) := by
    have hh := (h₀.const_mul (k+D*(q:ℝ))).add (h₁.const_mul (D*(q:ℝ)))
    simpa only [mul_zero,add_zero,Function.comp_def,mul_assoc] using hh
  apply squeeze_zero (fun g => mul_nonneg (by positivity) (pow_nonneg hr _))
    (fun g => ?_) hlim
  have hgn : g < q*(g/q+1) := Nat.lt_mul_div_succ g hq
  have hg : (g:ℝ) ≤ (q:ℝ)*((g/q:ℕ)+1) := by exact_mod_cast hgn.le
  calc
    _ ≤ (k+D*((q:ℝ)*((g/q:ℕ)+1)))*r^(g/q) := by gcongr
    _ = _ := by ring
lemma division_exp_tail {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (k D : ℝ) (hk : 0 ≤ k) (hD : 0 ≤ D) :
    Tendsto (fun g : ℕ => (k+D*g)*Real.exp (-c)^ (g/q)) atTop (𝓝 0) :=
  division_geometric_tail hq (Real.exp_pos _).le
    (by rw [Real.exp_lt_one_iff]; linarith only [hc]) k D hk hD
lemma depth_difference_tendsto {q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D) (k : ℕ) :
    Tendsto (fun g : ℕ => k+D*g-D*(g/q)) atTop atTop := by
  have hm := division_difference_tendsto hq
  apply tendsto_atTop.2
  intro N
  filter_upwards [hm.eventually (eventually_ge_atTop N)] with g hg
  have hgm := Nat.div_le_self g q
  have hmul := Nat.mul_le_mul_left D hgm
  have hge : g-g/q ≤ D*(g-g/q) := Nat.le_mul_of_pos_left _ hD
  rw [Nat.mul_sub_left_distrib] at hge
  omega
lemma pair_split_exponent (Q n g : ℕ) (_hQ : 0 < Q) :
    Q*(160*(Q+1)*n*(g/(160*Q*(Q+1)))) ≤ n*g := by
  have hh := Nat.mul_div_le g (160*Q*(Q+1))
  have hh' := Nat.mul_le_mul_left n hh
  convert hh' using 1
  ring
lemma pair_split_ratio (Q : ℕ) (hQ : 0 < Q) : 2 ≤ 160*Q*(Q+1) := by
  nlinarith
lemma pair_overlap_exponential {ell : ℝ} (hell : 0 ≤ ell)
    (Q n g : ℕ) (hQ : 0 < Q) :
    Real.exp ((Q:ℝ)*ell*(160*(Q+1)*n*(g/(160*Q*(Q+1))):ℕ)) ≤
      Real.exp (ell*n*g) := by
  apply Real.exp_le_exp.mpr
  have hn : ((Q*(160*(Q+1)*n*(g/(160*Q*(Q+1)))):ℕ):ℝ) ≤ ((n*g:ℕ):ℝ) :=
    by exact_mod_cast pair_split_exponent Q n g hQ
  have hh := mul_le_mul_of_nonneg_left hn hell
  push_cast at hh ⊢
  nlinarith only [hh]
end CannonPairs
end
namespace CannonApprox
open Set Metric Finset Filter Topology CannonNode CannonPacking CannonPairs
open scoped Classical
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ}
omit [CompactSpace X] in
lemma FlowSetup.depth_tendsto {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) :
    Tendsto (fun g : ℕ => F.S.kmin+160*(Q+1)*F.n*g) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun g : ℕ => g)
  · intro g
    have hh := Nat.le_mul_of_pos_left g (by have := F.npos; positivity : 0 < 160*(Q+1)*F.n)
    omega
  · exact tendsto_id
omit [CompactSpace X] in
theorem FlowSetup.card_exponential {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hell : 0 ≤ ell)
    (hB : 0 ≤ F.B+1) (hH : 4*(F.B+1) < F.H)
    (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X:=X) Q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
      (Fintype.card (Fin (F.S.flow.size g)):ℝ) ≤
        C*Real.exp (((Q:ℝ)*ell)*(F.S.kmin+160*(Q+1)*F.n*g:ℕ)) := by
  classical
  have hHp : 0 < F.H := by linarith only [hB,hH]
  let b := min F.H 1
  have hb : 0 < b := lt_min hHp zero_lt_one
  refine ⟨CP*(b⁻¹)^Q,by positivity,fun g => ?_⟩
  have hr1 : F.S.scale g ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hell) (Nat.cast_nonneg _)
  have hs : 0 < b*F.S.scale g := mul_pos hb (radius_pos _ _)
  have hs1 : b*F.S.scale g ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right F.H 1) (radius_pos _ _).le).trans
      (by simpa only [one_mul] using hr1)
  have hh := indexed_packing Q CP hpack (F.S.center g) univ T.x₀ 1 (b*F.S.scale g)
    hs hs1 le_rfl (fun i _ => hdiam _ _) (fun i _ j _ hij =>
      (mul_le_mul_of_nonneg_right (min_le_left F.H 1) (radius_pos _ _).le).trans
        (F.S.centers_separated F.decay hB hH g i j hij))
  have heq : (1/(b*F.S.scale g))^Q = b⁻¹^Q *
      Real.exp (((Q:ℝ)*ell)*(F.S.kmin+160*(Q+1)*F.n*g:ℕ)) := by
    rw [one_div,mul_inv_rev,mul_comm,mul_pow]
    rw [CannonNode.SourceConstruction.scale,radius,← Real.exp_neg,neg_mul,neg_neg]
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  rw [heq] at hh
  simpa only [card_univ,mul_assoc] using hh
omit [CompactSpace X] in
theorem FlowSetup.pattern_class {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hell : 0 ≤ ell)
    (hB : 0 ≤ F.B+1) (hH : 4*(F.B+1) < F.H)
    (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X:=X) Q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    {h : ∀ g, Fin (F.S.flow.size g) → X ≃ₜ X} (P : FlowPatternSetup T F h) :
    ∃ J : ℕ, ∀ᶠ g in atTop, (1/2:ℝ) ≤ F.S.flow.goodMass g →
      ∃ S : Finset (Fin (F.S.flow.size g)), ∃ v : Bool → P.net, ∃ pstar : ℝ, 0 < pstar ∧
        (∀ i ∈ S, F.S.good (F.S.state g i) ∧ P.pat g i=v ∧
          pstar ≤ F.S.flow.weight g i ∧ F.S.flow.weight g i ≤ 2*pstar) ∧
        1/(6*(Fintype.card (Bool → P.net):ℝ)*((J*(F.S.kmin+160*(Q+1)*F.n*g):ℕ)+1)) ≤
          (S.card:ℝ)*pstar := by
  classical
  let _ : Nonempty P.net := ⟨⟨P.net_nonempty.choose,P.net_nonempty.choose_spec⟩⟩
  obtain ⟨C,hC,hcard⟩ := F.card_exponential hell hB hH CP hCP hpack hdiam
  obtain ⟨J,hJ⟩ := eventually_probability_class F.S.flow.weight P.pat
    (fun g i => F.S.good (F.S.state g i)) (fun g => F.S.kmin+160*(Q+1)*F.n*g)
    F.depth_tendsto C ((Q:ℝ)*ell) hC hcard F.S.flow.nonneg F.S.flow.weight_le_one
  refine ⟨J,hJ.mono fun g hg hgood => hg ?_⟩
  change (1/2:ℝ) ≤ ∑ i ∈ (univ : Finset (Fin (F.S.rule.generation F.S.root g).size)).filter
    (fun i => F.S.good ((F.S.rule.generation F.S.root g).state i)), F.S.rule.weights F.S.root g i
  rw [Finset.sum_filter]
  change (1/2:ℝ) ≤ ∑ i : Fin (F.S.rule.generation F.S.root g).size,
    F.S.rule.weights F.S.root g i * if F.S.good ((F.S.rule.generation F.S.root g).state i) then 1 else 0 at hgood
  simpa only [mul_ite,mul_one,mul_zero] using hgood
end CannonApprox
end
section
section
section
namespace CannonPairs
open Finset
open scoped Classical
end CannonPairs
end
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
end CannonPairCost
end
namespace CannonPairs
open Finset Set Metric CannonPacking
open scoped Classical
theorem ordered_cost_real_multiplicity {X ι : Type*} (S : Finset ι)
    (P : Finset (ι × ι)) (B : ι × ι → Set X) (A : ι → Set X) (K : ℝ) (M : ℕ)
    (hP : P ⊆ S ×ˢ S) (hsource : ∀ p ∈ P, B p ⊆ A p.1)
    (hfirst : ∀ x, ((S.filter (fun i => x ∈ A i)).card:ℝ) ≤ K)
    (hsecond : ∀ i ∈ S, ∀ x,
      (S.filter (fun j => (i,j) ∈ P ∧ x ∈ B (i,j))).card ≤ M) :
    ∀ x, ((P.filter (fun p => x ∈ B p)).card:ℝ) ≤ K*M := by
  classical
  intro x
  let T := P.filter (fun p => x ∈ B p)
  have him : T.image Prod.fst ⊆ S.filter (fun i => x ∈ A i) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (hP hp)).1,hsource p hp hx⟩
  have hfib (i : ι) (hi : i ∈ T.image Prod.fst) :
      (T.filter (fun p => p.1=i)).card ≤ M := by
    have hiS := (mem_filter.mp (him hi)).1
    apply le_trans (card_le_card_of_injOn Prod.snd (t:=S.filter
      (fun j => (i,j) ∈ P ∧ x ∈ B (i,j))) ?_ ?_) (hsecond i hiS x)
    · intro p hp
      obtain ⟨hp,heq⟩ := mem_filter.mp hp
      obtain ⟨hp,hx⟩ := mem_filter.mp hp
      apply mem_filter.mpr
      refine ⟨(mem_product.mp (hP hp)).2,?_,?_⟩
      · simpa only [← heq,Prod.mk.eta] using hp
      · simpa only [← heq,Prod.mk.eta] using hx
    · intro p hp q hq heq
      apply Prod.ext
      · exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      · exact heq
  have hh : (T.card:ℝ) ≤ (M:ℝ)*((T.image Prod.fst).card:ℝ) := by
    exact_mod_cast card_le_mul_card_image T M hfib
  calc
    _ ≤ (M:ℝ)*((T.image Prod.fst).card:ℝ) := hh
    _ ≤ (M:ℝ)*((S.filter (fun i => x ∈ A i)).card:ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card him) (Nat.cast_nonneg _)
    _ ≤ (M:ℝ)*K := mul_le_mul_of_nonneg_left (hfirst x) (Nat.cast_nonneg _)
    _ = K*M := mul_comm _ _
theorem oriented_cost_real_multiplicity {X ι : Type*}
    (P : Finset (ι × ι)) (B : ι × ι → Set X) (orient : ι × ι → ι × ι) (K : ℝ)
    (horient : ∀ p ∈ P, orient p=p ∨ orient p=p.swap)
    (hmap : ∀ p ∈ P, orient p ∈ P)
    (hcount : ∀ x, ((P.filter (fun p => x ∈ B p)).card:ℝ) ≤ K) :
    ∀ x, ((P.filter (fun p => x ∈ B (orient p))).card:ℝ) ≤ 2*K := by
  classical
  intro x
  let T := P.filter (fun p => x ∈ B (orient p))
  have hfib (p : ι × ι) : (T.filter (fun q => orient q=p)).card ≤ 2 :=
    pair_orientation_fiber T orient (fun q hq => horient q (mem_filter.mp hq).1) p
  have him : T.image orient ⊆ P.filter (fun p => x ∈ B p) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hx⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hmap q hq,hx⟩
  have hh : (T.card:ℝ) ≤ 2*((P.filter (fun p => x ∈ B p)).card:ℝ) := by
    exact_mod_cast (card_le_mul_card_image T 2 (fun p _ => hfib p)).trans
      (Nat.mul_le_mul_left 2 (card_le_card him))
  exact hh.trans (mul_le_mul_of_nonneg_left (hcount x) (by norm_num))
theorem geometric_cost_multiplicity {X ι : Type*} [MetricSpace X]
    (Q : ℕ) (CP H R d Csrc Cimg : ℝ) (hpack : PolynomialPacking (X:=X) Q CP)
    (hH : 0 < H) (hR : 0 < R) (hd : 0 < d) (hCs : H ≤ Csrc)
    (hd1 : d ≤ 1) (hsmall : Csrc*R/d ≤ 1)
    (S : Finset ι) (P : Finset (ι × ι)) (x p : ι → X) (h : ι → X ≃ₜ X)
    (B : ι × ι → Set X) (M : ℕ) (hP : P ⊆ S ×ˢ S)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*R ≤ dist (x i) (x j))
    (hsource : ∀ ij ∈ P, B ij ⊆ closedBall (x ij.1) (Csrc*R/d))
    (himage : ∀ ij ∈ P, h ij.1 '' B ij ⊆ closedBall (p ij.2) (Cimg*R))
    (hpunctures : ∀ b, (S.filter (fun j => dist (p j) b ≤ Cimg*R)).card ≤ M) :
    ∀ z, ((P.filter (fun ij => z ∈ B ij)).card:ℝ) ≤
      CP*(Csrc/H/d)^Q*M := by
  classical
  apply ordered_cost_real_multiplicity S P B (fun i => closedBall (x i) (Csrc*R/d))
    (CP*(Csrc/H/d)^Q) M hP hsource
  · intro z
    have hh := indexed_packing Q CP hpack x
      (S.filter (fun i => z ∈ closedBall (x i) (Csrc*R/d))) z (Csrc*R/d) (H*R)
      (mul_pos hH hR) ?_ hsmall
      (fun i hi => by simpa only [mem_closedBall] using (mem_filter.mp hi).2)
      (fun i hi j hj hne => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne)
    · convert hh using 1
      congr 2
      field_simp
    · apply (le_div_iff₀ hd).mpr
      calc (H*R)*d ≤ H*R := by nlinarith only [hd1,mul_pos hH hR]
           _ ≤ Csrc*R := mul_le_mul_of_nonneg_right hCs hR.le
  · intro i hi z
    apply (card_le_card ?_).trans (hpunctures (h i z))
    intro j hj
    obtain ⟨hj,hij,hz⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    have hh := mem_closedBall.mp (himage (i,j) hij (mem_image_of_mem _ hz))
    simpa only [dist_comm] using hh
end CannonPairs
end
namespace CannonPairs
open Set Metric Finset MeasureTheory CannonPacking CannonPairCost
open scoped Classical
theorem geometric_pair_comparison {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : FiniteMeasure X) (Q : ℕ) (CP H R d Csrc Cimg : ℝ)
    (hpack : PolynomialPacking (X:=X) Q CP) (hH : 0 < H) (hR : 0 < R)
    (hd : 0 < d) (hCs : H ≤ Csrc) (hd1 : d ≤ 1) (hsmall : Csrc*R/d ≤ 1)
    (S : Finset ι) (pairs : Finset (ι × ι)) (x p : ι → X) (h : ι → X ≃ₜ X)
    (B : ι × ι → Set X) (M : ℕ)
    (hP : pairs ⊆ S ×ˢ S) (hswap : ∀ ij ∈ pairs, ij.swap ∈ pairs)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*R ≤ dist (x i) (x j))
    (hm : ∀ ij ∈ pairs, MeasurableSet (B ij))
    (hsource : ∀ ij ∈ pairs, B ij ⊆ closedBall (x ij.1) (Csrc*R/d))
    (himage : ∀ ij ∈ pairs, h ij.1 '' B ij ⊆ closedBall (p ij.2) (Cimg*R))
    (hpunctures : ∀ b, (S.filter (fun j => dist (p j) b ≤ Cimg*R)).card ≤ M)
    (Δ weight : ι → ℝ) (c A pstar k : ℝ)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hpstar : 0 ≤ pstar) (hk : 0 < k)
    (hweight : ∀ i ∈ S, pstar ≤ weight i)
    (hgap : ∀ i ∈ S, A*weight i ≤ Δ i)
    (hcost : ∀ ij ∈ pairs, c*(Δ ij.1)^2 ≤ (ν (B ij):ℝ) ∨
      c*(Δ ij.2)^2 ≤ (ν (B ij.swap):ℝ))
    (hfar : (S.card:ℝ)^2/2 ≤ (pairs.card:ℝ))
    (hclass : 1/k ≤ (S.card:ℝ)*pstar) :
    (1/2:ℝ)*c*A^2 ≤ (2*(CP*(Csrc/H/d)^Q*M))*(ν univ:ℝ)*k^2 := by
  classical
  let orient : ι × ι → ι × ι := fun ij =>
    if c*(Δ ij.1)^2 ≤ (ν (B ij):ℝ) then ij else ij.swap
  have horient (ij : ι × ι) (_hij : ij ∈ pairs) : orient ij=ij ∨ orient ij=ij.swap := by
    dsimp only [orient]
    split_ifs <;> simp
  have hmap (ij : ι × ι) (hij : ij ∈ pairs) : orient ij ∈ pairs := by
    rcases horient ij hij with hh | hh
    · simpa only [hh] using hij
    · simpa only [hh] using hswap ij hij
  have hpay (ij : ι × ι) (hij : ij ∈ pairs) :
      c*(Δ (orient ij).1)^2 ≤ (ν (B (orient ij)):ℝ) := by
    dsimp only [orient]
    split_ifs with hh
    · exact hh
    · exact (hcost ij hij).resolve_left hh
  have hmult := geometric_cost_multiplicity Q CP H R d Csrc Cimg hpack hH hR hd hCs hd1
    hsmall S pairs x p h B M hP hsep hsource himage hpunctures
  have hmult' := oriented_cost_real_multiplicity pairs B orient (CP*(Csrc/H/d)^Q*M)
    horient hmap hmult
  have hb : (pairs.card:ℝ)*c*A^2*pstar^2 ≤
      (2*(CP*(Csrc/H/d)^Q*M))*(ν univ:ℝ) := by
    have hh := finite_pair_bound (ν:Measure X) pairs (fun ij => (orient ij).1)
      (fun ij => B (orient ij)) Δ weight (fun ij hij => hm _ (hmap ij hij)) hc hA hpstar
      (fun ij hij => hweight _ (mem_product.mp (hP (hmap ij hij))).1)
      (fun ij hij => hgap _ (mem_product.mp (hP (hmap ij hij))).1)
      (fun ij hij => hpay ij hij)
      hmult'
    exact hh
  apply cost_comparison hc hA hpstar (by norm_num : (0:ℝ)≤1/2)
    (Nat.cast_nonneg _) hk ?_ hclass hb
  nlinarith only [hfar]
end CannonPairs
namespace CannonPairs
open Set Metric Finset MeasureTheory CannonPacking CannonPairCost
open scoped Classical
theorem charged_pair_comparison {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : FiniteMeasure X) (Q : ℕ) (CP H R d Csrc Cimg : ℝ)
    (hpack : PolynomialPacking (X:=X) Q CP) (hH : 0 < H) (hR : 0 < R)
    (hd : 0 < d) (hCs : H ≤ Csrc) (hd1 : d ≤ 1) (hsmall : Csrc*R/d ≤ 1)
    (S : Finset ι) (pairs : Finset (ι × ι)) (x p : ι → X) (h : ι → X ≃ₜ X)
    (M : ℕ) (hP : pairs ⊆ S ×ˢ S) (hswap : ∀ ij ∈ pairs, ij.swap ∈ pairs)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*R ≤ dist (x i) (x j))
    (hpunctures : ∀ b, (S.filter (fun j => dist (p j) b ≤ Cimg*R)).card ≤ M)
    (Δ weight : ι → ℝ) (c A pstar k : ℝ)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hpstar : 0 ≤ pstar) (hk : 0 < k)
    (hweight : ∀ i ∈ S, pstar ≤ weight i)
    (hgap : ∀ i ∈ S, A*weight i ≤ Δ i)
    (paid : ι × ι → Prop) (hpaid : ∀ ij ∈ pairs, paid ij ∨ paid ij.swap)
    (hcharge : ∀ ij ∈ pairs, paid ij → ∃ B : Set X, MeasurableSet B ∧
      c*(Δ ij.1)^2 ≤ (ν B:ℝ) ∧ B ⊆ closedBall (x ij.1) (Csrc*R/d) ∧
      h ij.1 '' B ⊆ closedBall (p ij.2) (Cimg*R))
    (hfar : (S.card:ℝ)^2/2 ≤ (pairs.card:ℝ))
    (hclass : 1/k ≤ (S.card:ℝ)*pstar) :
    (1/2:ℝ)*c*A^2 ≤ (2*(CP*(Csrc/H/d)^Q*M))*(ν univ:ℝ)*k^2 := by
  classical
  let eligible := pairs.filter paid
  have he (ij : ι × ι) (hij : ij ∈ eligible) : ∃ B : Set X, MeasurableSet B ∧
      c*(Δ ij.1)^2 ≤ (ν B:ℝ) ∧ B ⊆ closedBall (x ij.1) (Csrc*R/d) ∧
      h ij.1 '' B ⊆ closedBall (p ij.2) (Cimg*R) :=
    hcharge ij (mem_filter.mp hij).1 (mem_filter.mp hij).2
  let B : ι × ι → Set X := fun ij => if hij : ij ∈ eligible then (he ij hij).choose else ∅
  have hdata (ij : ι × ι) (hij : ij ∈ eligible) : MeasurableSet (B ij) ∧
      c*(Δ ij.1)^2 ≤ (ν (B ij):ℝ) ∧ B ij ⊆ closedBall (x ij.1) (Csrc*R/d) ∧
      h ij.1 '' B ij ⊆ closedBall (p ij.2) (Cimg*R) := by
    dsimp only [B]
    rw [dif_pos hij]
    exact (he ij hij).choose_spec
  apply geometric_pair_comparison ν Q CP H R d Csrc Cimg hpack hH hR hd hCs hd1 hsmall
    S pairs x p h B M hP hswap hsep ?_ ?_ ?_ hpunctures Δ weight c A pstar k
    hc hA hpstar hk hweight hgap ?_ hfar hclass
  · intro ij _
    by_cases hij : ij ∈ eligible
    · exact (hdata ij hij).1
    · simp only [B,dif_neg hij,MeasurableSet.empty]
  · intro ij _
    by_cases hij : ij ∈ eligible
    · exact (hdata ij hij).2.2.1
    · simp only [B,dif_neg hij,Set.empty_subset]
  · intro ij _
    by_cases hij : ij ∈ eligible
    · exact (hdata ij hij).2.2.2
    · simp only [B,dif_neg hij,Set.image_empty,Set.empty_subset]
  · intro ij hij
    rcases hpaid ij hij with hh | hh
    · exact Or.inl (hdata ij (mem_filter.mpr ⟨hij,hh⟩)).2.1
    · exact Or.inr (hdata ij.swap (mem_filter.mpr ⟨hswap ij hij,hh⟩)).2.1
end CannonPairs
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.SplitRadiusRatioTendsto ===
section
section
section
section
noncomputable section
section
section
namespace CannonPairs
open Filter Topology CannonNode
lemma split_radius_ratio_tendsto (Q n k : ℕ) (hQ : 0 < Q) (hn : 0 < n)
    {ell : ℝ} (hell : 0 < ell) :
    Tendsto (fun g : ℕ => radius ell (k+160*(Q+1)*n*g) /
      radius ell (160*(Q+1)*n*(g/(160*Q*(Q+1))))) atTop (𝓝 0) := by
  have ht := (radius_tendsto hell).comp
    (depth_difference_tendsto (pair_split_ratio Q hQ) (by positivity : 0 < 160*(Q+1)*n) k)
  convert ht using 1
  funext g
  have hm : 160*(Q+1)*n*(g/(160*Q*(Q+1))) ≤ k+160*(Q+1)*n*g :=
    (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (Nat.le_add_left _ _)
  simp only [Function.comp_def,radius,← Real.exp_sub,Nat.cast_sub hm]
  congr 1
  ring
lemma eventually_near_class_threshold {q : ℕ} (hq : 0 < q)
    {ell : ℝ} (hell : 0 < ell) (n : ℕ) (hn : 0 < n)
    (N K J k D : ℝ) (hK : 0 < K) (hJ : 0 ≤ J) (hk : 0 ≤ k) (hD : 0 ≤ D) :
    ∀ᶠ g : ℕ in atTop, 2*N*Real.exp (-ell*n)^(g/q) ≤
      1/(K*(J*(k+D*g)+1)) := by
  have hc : 0 < ell*n := mul_pos hell (Nat.cast_pos.mpr hn)
  have ht := (division_exp_tail hq hc (J*k+1) (J*D) (by positivity) (by positivity)).const_mul (2*N*K)
  have ht' : Tendsto (fun g : ℕ => (2*N*Real.exp (-ell*n)^(g/q))*(K*(J*(k+D*g)+1)))
      atTop (𝓝 0) := by
    convert ht using 1 <;> try simp only [mul_zero]
    funext g
    rw [neg_mul]
    ring
  filter_upwards [ht'.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))] with g hg
  exact (le_div_iff₀ (mul_pos hK (by positivity : 0 < J*(k+D*g)+1))).mpr hg
lemma radius_inverse_pow (ell : ℝ) (k Q : ℕ) :
    (radius ell k)⁻¹^Q = Real.exp ((Q:ℝ)*ell*k) := by
  rw [radius,← Real.exp_neg,← Real.exp_nat_mul]
  congr 1
  ring
theorem pair_cost_exponential_bound (Q n g : ℕ) (hQ : 0 < Q)
    {ell c lam CP Cs H mass k : ℝ} (hell : 0 ≤ ell)
    (hc : 0 < c) (hlam : 0 < lam) (hCP : 0 ≤ CP) (hCs : 0 ≤ Cs)
    (hH : 0 < H) (hmass : 0 ≤ mass) (M : ℕ)
    (hcost : (1/2:ℝ)*c*(lam*Real.exp (ell*n*g))^2 ≤
      (2*(CP*(Cs/H/radius ell (160*(Q+1)*n*(g/(160*Q*(Q+1)))))^Q*M))*mass*k^2) :
    Real.exp ((ell*n)*g) ≤
      ((2*CP*(Cs/H)^Q*M*mass)/(c*lam^2/2))*k^2 := by
  let e := Real.exp (ell*n*g)
  have he : 0 < e := Real.exp_pos _
  have hover : (Cs/H/radius ell (160*(Q+1)*n*(g/(160*Q*(Q+1)))))^Q ≤
      (Cs/H)^Q*e := by
    rw [div_eq_mul_inv,mul_pow,radius_inverse_pow]
    exact mul_le_mul_of_nonneg_left (pair_overlap_exponential hell Q n g hQ) (by positivity)
  have hh : (c*lam^2/2)*e^2 ≤ (2*CP*(Cs/H)^Q*M*mass)*e*k^2 := by
    calc _ = (1/2:ℝ)*c*(lam*e)^2 := by ring
         _ ≤ (2*(CP*(Cs/H/radius ell (160*(Q+1)*n*(g/(160*Q*(Q+1)))))^Q*M))*mass*k^2 := hcost
         _ ≤ (2*(CP*((Cs/H)^Q*e)*M))*mass*k^2 := by gcongr
         _ = _ := by ring
  have hh' : ((c*lam^2/2)*e)*e ≤ ((2*CP*(Cs/H)^Q*M*mass)*k^2)*e := by
    nlinarith only [hh]
  have hc' : 0 < c*lam^2/2 := div_pos (mul_pos hc (sq_pos_of_pos hlam)) (by norm_num)
  have hh'' := (mul_le_mul_iff_left₀ he).mp hh'
  calc _ = e := rfl
       _ ≤ ((2*CP*(Cs/H)^Q*M*mass)*k^2)/(c*lam^2/2) :=
         (le_div_iff₀ hc').mpr (by simpa only [mul_comm] using hh'')
       _ = _ := by ring
end CannonPairs
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.FlowPaid ===
section
section
section
section
noncomputable section
section
namespace CannonApprox
open Set Metric Filter Topology MeasureTheory CannonNode CannonMagnification CannonPairs CannonPacking Finset
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ}
public def FlowPaid {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (gi : ∀ g, Fin (F.S.flow.size g) → Γ)
    (c Cs Ci d : ℝ) (g : ℕ) (i j : Fin (F.S.flow.size g)) : Prop :=
  ∃ B : Set X, MeasurableSet B ∧ c*(F.S.len g i)^2 ≤ (T.ν B:ℝ) ∧
    B ⊆ closedBall (F.S.center g i) (Cs*F.S.scale g/d) ∧
    action (gi g i) '' B ⊆ closedBall (action (gi g j) T.z₀) (Ci*F.S.scale g)
omit [CompactSpace X] [BorelSpace X] in
theorem FlowSetup.no_pair_data {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hell : 0 < ell) (hQ : 0 < Q)
    (hB : 0 ≤ F.B+1) (hH : 4*(F.B+1) < F.H)
    (CP : ℝ) (hCP : 0 ≤ CP) (hpack : PolynomialPacking (X:=X) Q CP)
    (hdiam : ∀ x y : X, dist x y ≤ 1)
    (gi : ∀ g, Fin (F.S.flow.size g) → Γ)
    (P : FlowPatternSetup T F (fun g i => action (gi g i)))
    (c Cs Ci τ : ℝ) (hc : 0 < c) (hCs : 0 < Cs) (hτ : 0 < τ)
    (hHCs : F.H ≤ Cs) (hCsτ : Cs*τ ≤ 1)
    (N M : ℕ)
    (hmulti : ∀ g b, ((univ : Finset (Fin (F.S.flow.size g))).filter
      (fun i => dist (action (gi g i) T.z₀) b ≤ Ci*F.S.scale g)).card ≤ M)
    (hnear : ∀ g b, ∑ i ∈ (univ : Finset (Fin (F.S.flow.size g))).filter
      (fun i => dist (action (gi g i) T.z₀) b ≤ radius ell (160*(Q+1)*F.n*(g/(160*Q*(Q+1))))),
      F.S.flow.weight g i ≤ (N:ℝ)*Real.exp (-ell*F.n)^(g/(160*Q*(Q+1))))
    (hcost : ∀ g i j, F.S.good (F.S.state g i) → F.S.good (F.S.state g j) → P.pat g i=P.pat g j →
      ∀ d : ℝ, 0 < d → d ≤ 1 → F.S.scale g/d ≤ τ →
      d < dist (action (gi g i) T.z₀) (action (gi g j) T.z₀) →
        FlowPaid F gi c Cs Ci d g i j ∨ FlowPaid F gi c Cs Ci d g j i) : False := by
  classical
  have hHpos : 0 < F.H := by linarith only [hB,hH]
  let _ : Nonempty P.net := ⟨⟨P.net_nonempty.choose,P.net_nonempty.choose_spec⟩⟩
  obtain ⟨J,hJ⟩ := F.pattern_class hell.le hB hH CP hCP hpack hdiam P
  let K : ℝ := 6*(Fintype.card (Bool → P.net):ℝ)
  have hK : 0 < K := mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  let D := 160*(Q+1)*F.n
  let q := 160*Q*(Q+1)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num : 0 < 2) (pair_split_ratio Q hQ)
  let kval (g : ℕ) : ℝ := K*((J:ℝ)*(F.S.kmin+(D:ℝ)*g)+1)
  have hkval (g : ℕ) : 0 < kval g := mul_pos hK (by dsimp only [D]; positivity)
  have hsmall : ∀ᶠ g : ℕ in atTop,
      F.S.scale g/radius ell (D*(g/q)) ≤ τ :=
    (split_radius_ratio_tendsto Q F.n F.S.kmin hQ F.npos hell).eventually (eventually_le_nhds hτ)
  have hnearSmall : ∀ᶠ g : ℕ in atTop,
      2*(N:ℝ)*Real.exp (-ell*F.n)^(g/q) ≤ 1/kval g :=
    eventually_near_class_threshold hq hell F.n F.npos (N:ℝ) K J F.S.kmin D hK
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let C := (2*CP*(Cs/F.H)^Q*M*(T.ν univ:ℝ))/(c*F.S.root.length^2/2)
  have hfreq : ∃ᶠ g : ℕ in atTop, (1/2:ℝ) ≤ F.S.flow.goodMass g :=
    frequently_atTop.mpr F.good
  apply CannonPairCost.not_frequently_exp_le_quadratic
    (mul_pos hell (Nat.cast_pos.mpr F.npos)) C (K*((J:ℝ)*F.S.kmin+1)) (K*J*D)
  apply (hfreq.and_eventually (hJ.and (hsmall.and hnearSmall))).mono
  intro g hg
  obtain ⟨S,v,pstar,hpstar,hclass,hsize⟩ := hg.2.1 hg.1
  have hsize' : 1/kval g ≤ (S.card:ℝ)*pstar := by
    convert hsize using 1
    dsimp only [kval,K,D]
    push_cast
    ring
  let d := radius ell (D*(g/q))
  have hd : 0 < d := radius_pos _ _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hell.le) (Nat.cast_nonneg _))
  let near (i j : Fin (F.S.flow.size g)) : Prop :=
    dist (action (gi g j) T.z₀) (action (gi g i) T.z₀) ≤ d
  let pairs := (S ×ˢ S).filter (fun ij => ¬ near ij.1 ij.2)
  have hfar : (S.card:ℝ)^2/2 ≤ (pairs.card:ℝ) := by
    apply far_pairs_card S (F.S.flow.weight g) near pstar
      ((N:ℝ)*Real.exp (-ell*F.n)^(g/q)) hpstar (fun i hi => (hclass i hi).2.2.1)
    · intro i _
      apply le_trans ?_ (hnear g (action (gi g i) T.z₀))
      apply sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => F.S.flow.nonneg g j)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · have hh := hg.2.2.2.trans hsize'
      nlinarith only [hh]
  have hP : pairs ⊆ S ×ˢ S := filter_subset _ _
  have hswap : ∀ ij ∈ pairs, ij.swap ∈ pairs := by
    intro ij hij
    obtain ⟨hm,hn⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    apply mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,?_⟩
    simpa only [near,Prod.fst_swap,Prod.snd_swap,dist_comm] using hn
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F.H*F.S.scale g ≤
      dist (F.S.center g i) (F.S.center g j) :=
    fun i _ j _ hij => F.S.centers_separated F.decay hB hH g i j hij
  have hmultS (b : X) : (S.filter (fun j => dist (action (gi g j) T.z₀) b ≤ Ci*F.S.scale g)).card ≤ M :=
    (Finset.card_le_card (filter_subset_filter _ (subset_univ S))).trans (hmulti g b)
  have hpaid (ij : Fin (F.S.flow.size g) × Fin (F.S.flow.size g)) (hij : ij ∈ pairs) :
      FlowPaid F gi c Cs Ci d g ij.1 ij.2 ∨ FlowPaid F gi c Cs Ci d g ij.2 ij.1 := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    apply hcost g ij.1 ij.2 (hclass _ hi).1 (hclass _ hj).1
      ((hclass _ hi).2.1.trans (hclass _ hj).2.1.symm) d hd hd1 hg.2.2.1
    simpa only [near,not_le,dist_comm] using hn
  have hgap (i : Fin (F.S.flow.size g)) (_hi : i ∈ S) :
      (F.S.root.length*Real.exp (ell*F.n*g))*F.S.flow.weight g i ≤ F.S.len g i := by
    have heq : Real.exp (ell*F.n*g)*(Real.exp (-ell*F.n))^g=1 := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      convert Real.exp_zero using 1
      congr 1
      ring
    calc _ = Real.exp (ell*F.n*g)*(F.S.root.length*F.S.flow.weight g i) := by ring
         _ ≤ Real.exp (ell*F.n*g)*((Real.exp (-ell*F.n))^g*F.S.len g i) :=
           mul_le_mul_of_nonneg_left (F.S.weight_linear g i) (Real.exp_pos _).le
         _ = _ := by rw [← mul_assoc,heq,one_mul]
  have hscaleSmall : Cs*F.S.scale g/d ≤ 1 := by
    calc _ = Cs*(F.S.scale g/d) := by ring
         _ ≤ Cs*τ := mul_le_mul_of_nonneg_left hg.2.2.1 hCs.le
         _ ≤ 1 := hCsτ
  have hcomparison := charged_pair_comparison T.ν Q CP F.H (F.S.scale g) d Cs Ci hpack
    hHpos (radius_pos _ _) hd hHCs hd1 hscaleSmall S pairs (F.S.center g)
    (fun i => action (gi g i) T.z₀) (fun i => action (gi g i)) M hP hswap hsep hmultS
    (F.S.len g) (F.S.flow.weight g) c (F.S.root.length*Real.exp (ell*F.n*g)) pstar (kval g)
    hc.le (mul_pos F.S.root.length_pos (Real.exp_pos _)).le hpstar.le (hkval g)
    (fun i hi => (hclass i hi).2.2.1) hgap (fun ij => FlowPaid F gi c Cs Ci d g ij.1 ij.2)
    hpaid (fun _ _ hh => hh) hfar hsize'
  have hbound := pair_cost_exponential_bound Q F.n g hQ hell.le hc F.S.root.length_pos
    hCP hCs.le hHpos (by positivity : 0 ≤ (T.ν univ:ℝ)) M hcomparison
  convert hbound using 1
  · dsimp only [C,kval]
    congr 2
    ring
end CannonApprox
end
section
section
section
section
section
section
section
section
section
section
section
section
section
namespace CannonCapacity
open Finset Set
open scoped Classical
end CannonCapacity
end
section
open Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
section
open Set Metric Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Finset
open scoped Classical
end CannonCapacity
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow
open scoped Classical
end CannonNode
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification
open scoped Classical
end CannonNode
end
section
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
namespace CannonNode
open Set Metric Finset CannonFlow
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification CannonFlow
open scoped Classical
end CannonNode
end
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
end CannonPairCost
end
namespace CannonNode.SourceConstruction
open Set Metric Finset Filter Topology CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
namespace CannonNode.SourceConstruction
open Set Metric Finset MeasureTheory CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
end
namespace CannonNode
open Set Metric CannonCapacity CannonMagnification
namespace SourceConstruction
open scoped Classical
variable {X : Type*} [MetricSpace X] [ProperSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end SourceConstruction
end CannonNode
end
end
end
section
section
section
section
section
section
section
section
section
namespace CannonCapacity
open Finset Set
open scoped Classical
end CannonCapacity
end
section
open Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
section
open Set Metric Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Finset
open scoped Classical
end CannonCapacity
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow
open scoped Classical
end CannonNode
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification
open scoped Classical
end CannonNode
end
section
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
namespace CannonNode
open Set Metric Finset CannonFlow
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification CannonFlow
open scoped Classical
end CannonNode
end
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
end CannonPairCost
end
namespace CannonNode.SourceConstruction
open Set Metric Finset Filter Topology CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
namespace CannonNode.SourceConstruction
open Set Metric Finset MeasureTheory CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
end
namespace CannonNode
open Set Metric CannonCapacity CannonMagnification
namespace SourceConstruction
open scoped Classical
variable {X : Type*} [MetricSpace X] [ProperSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end SourceConstruction
end CannonNode
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.VisualSynchronousPrefix ===
section
section
section
section
noncomputable section
section
section
open Set Topology
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance visualSynchronousPrefixSetoid : Setoid (BasedRay D) := raySetoid D
theorem visual_synchronous_prefix (C : ℝ) (_hC : 0 ≤ C) :
    ∃ B : ℕ, ∀ (r s : BasedRay D) (j : ℕ),
      boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' s) ≤ C*visualScale δ j →
      D.graph.dist (r.val j) (s.val j) ≤ B := by
  have hε := visualExponent_pos δ
  have hexp : Tendsto (fun n : ℕ => Real.exp (visualExponent δ*(n:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  obtain ⟨A,hA⟩ := (hexp.eventually (eventually_gt_atTop (2*C))).exists
  refine ⟨2*(A+(8*δ+6))+4*δ+2,fun r s j hj => ?_⟩
  have hc := (visualMetric_comparison D hδ r s).2
  have hp : (preDist (visualExponent δ) r s : ℝ) <
      Real.exp (visualExponent δ*(A:ℝ)-2*visualExponent δ*j) := by
    calc
      _ ≤ 2*boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' s) := hc
      _ ≤ 2*(C*visualScale δ j) := mul_le_mul_of_nonneg_left hj (by norm_num)
      _ < Real.exp (visualExponent δ*(A:ℝ))*visualScale δ j := by
        nlinarith only [mul_lt_mul_of_pos_right hA (visualScale_pos δ j)]
      _ = _ := by rw [visualScale,← Real.exp_add]; congr 1; push_cast; ring
  have hlim : Tendsto (fun n => (decay (visualExponent δ) r s n : ℝ)) atTop
      (𝓝 (preDist (visualExponent δ) r s : ℝ)) :=
    NNReal.continuous_coe.tendsto _ |>.comp
      (tendsto_decay D.connected hε.le r s)
  obtain ⟨n,hn,hdec⟩ := ((eventually_ge_atTop j).and (hlim.eventually_lt_const hp)).exists
  change Real.exp (-visualExponent δ*(product2 (G:=D.graph) 1 (r.val n) (s.val n):ℝ)) < _ at hdec
  have hprod : 2*j ≤ product2 (G:=D.graph) 1 (r.val n) (s.val n)+A := by
    have he := Real.exp_lt_exp.mp hdec
    have he' : (2*j:ℕ) ≤ product2 (G:=D.graph) 1 (r.val n) (s.val n)+A := by
      have hh : ((2*j:ℕ):ℝ) ≤ ((product2 (G:=D.graph) 1 (r.val n) (s.val n)+A:ℕ):ℝ) := by
        push_cast
        nlinarith only [he,hε]
      exact_mod_cast hh
    exact he'
  have hpref := (product2_prefix D.connected hδ r s hn).2
  have hr : D.graph.dist 1 (r.val j) = j := by
    simpa only [r.property.1,Nat.dist_zero_left] using r.property.2 0 j
  dsimp only [CayleyData.graph] at *
  have hv := vertex_close_to_ray D.connected hδ s (r.val j) n (A+(8*δ+6))
    (by simpa only [hr] using hn) (by rw [hr]; omega)
  simpa only [hr] using hv
theorem separated_ray_products {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, ∀ (r s : BasedRay D),
      e ≤ boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' s) →
      ∀ n, product2 (G:=D.graph) 1 (r.val n) (s.val n) ≤ C := by
  have hε := visualExponent_pos δ
  have ht : Tendsto (fun n : ℕ => Real.exp (-visualExponent δ*(n:ℝ))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_mul,Function.comp_def] using tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  obtain ⟨C,hC⟩ := (ht.eventually_lt_const he).exists
  refine ⟨C,fun r s hsep n => ?_⟩
  have hc := (visualMetric_comparison D hδ r s).1
  have hd := preDist_le_decay (visualExponent δ) r s n
  have hd' : (preDist (visualExponent δ) r s : ℝ) ≤
      Real.exp (-visualExponent δ*(product2 (G:=D.graph) 1 (r.val n) (s.val n):ℝ)) := hd
  by_contra hn
  have hCN : (C:ℝ) ≤ product2 (G:=D.graph) 1 (r.val n) (s.val n) := by exact_mod_cast (lt_of_not_ge hn).le
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hCN (neg_nonpos.mpr hε.le))
  exact (not_lt_of_ge (hsep.trans (hc.trans hd'))) (hm.trans_lt hC)
theorem inverse_puncture_prefix {e : ℝ} (he : 0 < e) :
    ∃ B : ℕ, ∀ (r z : BasedRay D) (k : ℕ),
      e ≤ boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' z) →
      D.graph.dist (r.val k)⁻¹
        ((translateRay D ⟨δ,hδ⟩ (r.val k)⁻¹ z).val k) ≤ B := by
  obtain ⟨C,hC⟩ := separated_ray_products D hδ he
  refine ⟨2*(C+(8*δ+6))+4*δ+2,fun r z k hz => ?_⟩
  let g := (r.val k)⁻¹
  let p := translateRay D ⟨δ,hδ⟩ g z
  have hk : D.graph.dist 1 (r.val k) = k := by
    simpa only [r.property.1,Nat.dist_zero_left] using r.property.2 0 k
  have hg : D.graph.dist 1 g = k := by
    have hh := D.dist_mul_left g (r.val k) 1
    simpa [g,SimpleGraph.dist_comm,hk] using hh
  obtain ⟨n,hn,hbig⟩ := ((eventually_ge_atTop k).and
    (translated_mixed_product_large D hδ g z (2*D.graph.dist 1 g))).exists
  have hrepl := product2_replace_one D.connected hδ 1 g (g*z.val n) (p.val n) hbig
  have hpref := (product2_prefix D.connected hδ r z hn).1
  have hbound := hC r z hz n
  have hcomp := product2_complement D.connected 1 (r.val k) (z.val n)
  have hmul : product2 (G:=D.graph) 1 g (g*z.val n) =
      product2 (G:=D.graph) (r.val k) 1 (z.val n) := by
    have hh := product2_mul D g (r.val k) 1 (z.val n)
    simpa [g] using hh
  change product2 (G:=D.graph) (r.val k) 1 (z.val n) +
    product2 (G:=D.graph) 1 (r.val k) (z.val n) = 2*D.graph.dist 1 (r.val k) at hcomp
  rw [hk,← hmul] at hcomp
  dsimp only [CayleyData.graph] at *
  have hprod : 2*D.graph.dist 1 g ≤ product2 (G:=D.graph) 1 g (p.val n)+(C+(8*δ+6)) := by
    dsimp only [CayleyData.graph]
    rw [hg]
    omega
  have hh := vertex_close_to_ray D.connected hδ p g n (C+(8*δ+6)) (hg ▸ hn) hprod
  simpa only [hg] using hh
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Finset
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance visualSynchronousGraphBallSetoid : Setoid (BasedRay D) := raySetoid D
local instance visualSynchronousGraphBallDecidable : ∀ p : Prop, Decidable p :=
  Classical.propDecidable
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma uniform_graph_ball_card (B : ℕ) :
    ∃ N : ℕ, ∀ (x : G) (S : Finset G),
      (∀ y ∈ S, D.graph.dist x y ≤ B) → S.card ≤ N := by
  classical
  let T := (finite_graph_ball D.connected (finite_cayley_neighbors D.generators) 1 B).toFinset
  refine ⟨T.card,fun x S hS => ?_⟩
  apply card_le_card_of_injOn (fun y => x⁻¹*y) ?_ (by intro a _ b _ hab; exact mul_left_cancel hab)
  intro y hy
  change x⁻¹*y ∈ (finite_graph_ball D.connected (finite_cayley_neighbors D.generators) 1 B).toFinset
  rw [Set.Finite.mem_toFinset]
  have hh := D.dist_mul_left x 1 (x⁻¹*y)
  simp only [mul_one,mul_inv_cancel_left] at hh
  change D.graph.dist 1 (x⁻¹*y) ≤ B
  rw [← hh]
  exact hS y hy
theorem vertex_assignment_multiplicity {H : ℝ} (hH : 0 < H) :
    ∃ N : ℕ, ∀ {ι : Type*} (S : Finset ι) (r : ι → BasedRay D) (k : ℕ),
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*visualScale δ k ≤
        boundaryDist D hδ (Quotient.mk' (r i)) (Quotient.mk' (r j))) →
      ∀ v : G, (S.filter (fun i => (r i).val k = v)).card ≤ N := by
  classical
  let _ := visualMetricSpace D hδ
  obtain ⟨N,hN⟩ := relative_packing_bound D hδ hH
  refine ⟨N,fun {ι} S r k hsep v => ?_⟩
  let T := S.filter (fun i => (r i).val k = v)
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi⟩ := hT
    let x : ι → Boundary D := fun j => Quotient.mk' (r j)
    have hinj : Set.InjOn x (T : Set ι) := by
      intro j hj j' hj' heq
      by_contra hne
      have hh := hsep j (mem_filter.mp hj).1 j' (mem_filter.mp hj').1 hne
      change H*visualScale δ k ≤ dist (x j) (x j') at hh
      rw [heq,dist_self] at hh
      exact (not_le_of_gt (mul_pos hH (visualScale_pos δ k))) hh
    have hh := hN (x i) (visualScale δ k) (visualScale_pos δ k)
      (by rw [visualScale]; apply Real.exp_le_one_iff.mpr; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (visualExponent_pos δ).le) (Nat.cast_nonneg _)) (T.image x) (by
        intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact boundaryDist_le_of_prefix D hδ (r i) (r j)
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) (by
        intro y hy y' hy' hne
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        obtain ⟨j',hj',rfl⟩ := mem_image.mp hy'
        exact hsep j (mem_filter.mp hj).1 j' (mem_filter.mp hj').1
          (fun he => hne (congrArg x he)))
    rwa [card_image_of_injOn hinj] at hh
  · change T.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hT,Finset.card_empty]
    exact Nat.zero_le _
theorem puncture_ball_multiplicity {e H C : ℝ} (he : 0 < e) (hH : 0 < H) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ {ι : Type*} (S : Finset ι) (r : ι → BasedRay D) (z : BasedRay D) (k : ℕ),
      (∀ i ∈ S, e ≤ boundaryDist D hδ (Quotient.mk' (r i)) (Quotient.mk' z)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*visualScale δ k ≤
        boundaryDist D hδ (Quotient.mk' (r i)) (Quotient.mk' (r j))) →
      ∀ b : Boundary D, (S.filter (fun i => boundaryDist D hδ
        (boundaryTranslate D ⟨δ,hδ⟩ ((r i).val k)⁻¹ (Quotient.mk' z)) b ≤ C*visualScale δ k)).card ≤ N := by
  classical
  let _ := visualMetricSpace D hδ
  obtain ⟨B,hB⟩ := inverse_puncture_prefix D hδ he
  obtain ⟨B',hB'⟩ := visual_synchronous_prefix D hδ (2*C) (by positivity)
  obtain ⟨Ng,hNg⟩ := uniform_graph_ball_card D (B+B')
  obtain ⟨Nv,hNv⟩ := vertex_assignment_multiplicity D hδ hH
  refine ⟨Nv*Ng,fun {ι} S r z k hsep hcent b => ?_⟩
  let p : ι → BasedRay D := fun i => translateRay D ⟨δ,hδ⟩ ((r i).val k)⁻¹ z
  let T := S.filter (fun i => boundaryDist D hδ (Quotient.mk' (p i)) b ≤ C*visualScale δ k)
  change T.card ≤ Nv*Ng
  by_cases hT : T.Nonempty
  · obtain ⟨i₀,hi₀⟩ := hT
    have hnear (i : ι) (hi : i ∈ T) :
        D.graph.dist ((r i).val k)⁻¹ ((p i₀).val k) ≤ B+B' := by
      have h₁ := hB (r i) z k (hsep i (mem_filter.mp hi).1)
      have hpd : boundaryDist D hδ (Quotient.mk' (p i)) (Quotient.mk' (p i₀)) ≤
          (2*C)*visualScale δ k := by
        have hh := @dist_triangle (Boundary D) _ (Quotient.mk' (p i)) b (Quotient.mk' (p i₀))
        rw [@dist_comm (Boundary D) _ b (Quotient.mk' (p i₀))] at hh
        change boundaryDist D hδ (Quotient.mk' (p i)) (Quotient.mk' (p i₀)) ≤
          boundaryDist D hδ (Quotient.mk' (p i)) b + boundaryDist D hδ (Quotient.mk' (p i₀)) b at hh
        linarith only [hh,(mem_filter.mp hi).2,(mem_filter.mp hi₀).2]
      have h₂ := hB' (p i) (p i₀) k hpd
      have ht := @SimpleGraph.Connected.dist_triangle _ D.graph
        ((r i).val k)⁻¹ ((p i).val k) ((p i₀).val k) D.connected
      exact ht.trans (Nat.add_le_add h₁ h₂)
    have hcard := hNg ((p i₀).val k) (T.image (fun i => ((r i).val k)⁻¹)) (by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [SimpleGraph.dist_comm]
      exact hnear i hi)
    have hfib : ∀ v ∈ T.image (fun i => ((r i).val k)⁻¹),
        (T.filter (fun i => ((r i).val k)⁻¹ = v)).card ≤ Nv := by
      intro v _
      have hh := hNv T r k (fun i hi j hj hij => hcent i (mem_filter.mp hi).1
        j (mem_filter.mp hj).1 hij) v⁻¹
      simpa only [inv_eq_iff_eq_inv] using hh
    exact (card_le_mul_card_image T Nv hfib).trans (Nat.mul_le_mul_left Nv hcard)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT,Finset.card_empty]
    exact Nat.zero_le _
end CannonRelease
namespace CannonGraph
open SimpleGraph CannonVisual
variable {V : Type*} {Γ : SimpleGraph V} {o : V}
lemma prefix_of_near_ray (hΓ : Γ.Connected) {δ : ℕ} (hδ : Thin Γ δ)
    (p : Ray Γ o) (v w : V) (k l B : ℕ) (hl : l ≤ k)
    (_hv : Γ.dist o v = k) (hw : Γ.dist o w = l)
    (hwv : Γ.dist w v = k-l) (hvp : Γ.dist v (p.val k) ≤ B) :
    Γ.dist w (p.val l) ≤ 2*B+4*δ+2 := by
  have hp : Γ.dist o (p.val k) = k := by
    simpa only [p.property.1,Nat.dist_zero_left] using p.property.2 0 k
  have ht := @Connected.dist_triangle _ Γ w v (p.val k) hΓ
  have hprod := product2_add_dist hΓ o w (p.val k)
  have hlarge : 2*Γ.dist o w ≤ product2 (G:=Γ) o w (p.val k)+B := by
    rw [hwv] at ht
    rw [hw,hp] at hprod
    rw [hw]
    omega
  have hh := vertex_close_to_ray hΓ hδ p w k B (by simpa only [hw] using hl) hlarge
  simpa only [hw] using hh
end CannonGraph
namespace CannonRelease
open CannonGraph CannonVisual Finset
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance visualSynchronousInverseRaySetoid : Setoid (BasedRay D) := raySetoid D
local instance visualSynchronousInverseRayDecidable : ∀ p : Prop, Decidable p :=
  Classical.propDecidable
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma inverse_ray_prefix (r : BasedRay D) {k l : ℕ} (hl : l ≤ k) :
    D.graph.dist 1 ((r.val k)⁻¹*r.val (k-l)) = l ∧
    D.graph.dist ((r.val k)⁻¹*r.val (k-l)) (r.val k)⁻¹ = k-l := by
  have h₁ := D.dist_mul_left (r.val k) 1 ((r.val k)⁻¹*r.val (k-l))
  have h₂ := D.dist_mul_left (r.val k) ((r.val k)⁻¹*r.val (k-l)) (r.val k)⁻¹
  simp only [mul_one,mul_inv_cancel_left,mul_inv_cancel] at h₁ h₂
  have hkk := r.property.2 k (k-l)
  have hk₀ := r.property.2 (k-l) 0
  rw [r.property.1,Nat.dist_zero_right] at hk₀
  dsimp only [CayleyData.graph] at h₁ h₂ hkk hk₀ ⊢
  constructor
  · rw [← h₁,hkk,Nat.dist_eq_sub_of_le_right (Nat.sub_le _ _)]
    omega
  · rw [← h₂,hk₀]
theorem near_puncture_descendant_count {e H C : ℝ}
    (he : 0 < e) (hH : 0 < H) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ {ι : Type*} (S : Finset ι) (r : ι → BasedRay D)
      (z a b : BasedRay D) (k l : ℕ), l ≤ k →
      (∀ i ∈ S, e ≤ boundaryDist D hδ (Quotient.mk' (r i)) (Quotient.mk' z)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*visualScale δ k ≤
        boundaryDist D hδ (Quotient.mk' (r i)) (Quotient.mk' (r j))) →
      (∀ i ∈ S, boundaryDist D hδ (Quotient.mk' (r i)) (Quotient.mk' a) ≤
        C*visualScale δ (k-l)) →
      (∀ i ∈ S, boundaryDist D hδ
        (boundaryTranslate D ⟨δ,hδ⟩ ((r i).val k)⁻¹ (Quotient.mk' z))
        (Quotient.mk' b) ≤ visualScale δ l) →
      S.card ≤ N := by
  classical
  obtain ⟨B,hB⟩ := inverse_puncture_prefix D hδ he
  obtain ⟨B₁,hB₁⟩ := visual_synchronous_prefix D hδ 1 (by norm_num)
  obtain ⟨B₂,hB₂⟩ := visual_synchronous_prefix D hδ C hC
  obtain ⟨N₁,hN₁⟩ := uniform_graph_ball_card D (2*B+4*δ+2+B₁)
  obtain ⟨N₂,hN₂⟩ := uniform_graph_ball_card D B₂
  obtain ⟨Nv,hNv⟩ := vertex_assignment_multiplicity D hδ hH
  refine ⟨Nv*(N₁*N₂),fun {ι} S r z a b k l hl hsep hcent hanc hpunc => ?_⟩
  let u : ι → G := fun i => (r i).val (k-l)
  let w : ι → G := fun i => ((r i).val k)⁻¹*u i
  let p : ι → BasedRay D := fun i => translateRay D ⟨δ,hδ⟩ ((r i).val k)⁻¹ z
  have hw (i : ι) (hi : i ∈ S) :
      D.graph.dist (w i) (b.val l) ≤ 2*B+4*δ+2+B₁ := by
    have hg : D.graph.dist 1 ((r i).val k)⁻¹ = k := by
      have hh := D.dist_mul_left ((r i).val k) 1 ((r i).val k)⁻¹
      have hk := (r i).property.2 k 0
      rw [(r i).property.1,Nat.dist_zero_right] at hk
      simpa only [mul_one,mul_inv_cancel,hk] using hh.symm
    have hpre := inverse_ray_prefix D (r i) hl
    have hnear := hB (r i) z k (hsep i hi)
    have hh := prefix_of_near_ray D.connected hδ (p i) ((r i).val k)⁻¹ (w i)
      k l B hl hg hpre.1 hpre.2 hnear
    have hpi := hpunc i hi
    have heq : boundaryTranslate D ⟨δ,hδ⟩ ((r i).val k)⁻¹ (Quotient.mk' z) =
        Quotient.mk' (p i) := rfl
    rw [heq] at hpi
    have hsync := hB₁ (p i) b l (by simpa only [one_mul] using hpi)
    exact (@SimpleGraph.Connected.dist_triangle _ D.graph (w i) ((p i).val l) (b.val l)
      D.connected).trans (Nat.add_le_add hh hsync)
  have hu (i : ι) (hi : i ∈ S) : D.graph.dist (u i) (a.val (k-l)) ≤ B₂ :=
    hB₂ (r i) a (k-l) (hanc i hi)
  have hwcard : (S.image w).card ≤ N₁ := hN₁ (b.val l) (S.image w) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [SimpleGraph.dist_comm]
    exact hw i hi)
  have hucard : (S.image u).card ≤ N₂ := hN₂ (a.val (k-l)) (S.image u) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [SimpleGraph.dist_comm]
    exact hu i hi)
  let f : ι → G × G := fun i => (w i,u i)
  have hfcard : (S.image f).card ≤ N₁*N₂ := by
    have hsub : S.image f ⊆ (S.image w) ×ˢ (S.image u) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_image.mpr ⟨i,hi,rfl⟩⟩
    exact (Finset.card_le_card hsub).trans (by rw [card_product]; exact Nat.mul_le_mul hwcard hucard)
  have hfib : ∀ y ∈ S.image f, (S.filter (fun i => f i = y)).card ≤ Nv := by
    intro y _
    apply (Finset.card_le_card (show S.filter (fun i => f i = y) ⊆
      S.filter (fun i => (r i).val k = y.2*y.1⁻¹) from ?_)).trans (hNv S r k hcent _)
    intro i hi
    obtain ⟨hi,heq⟩ := mem_filter.mp hi
    have hw := congrArg Prod.fst heq
    have hu := congrArg Prod.snd heq
    change w i = y.1 at hw
    change u i = y.2 at hu
    refine mem_filter.mpr ⟨hi,?_⟩
    rw [← hw,← hu]
    simp only [w,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  exact (card_le_mul_card_image S Nv hfib).trans (Nat.mul_le_mul_left Nv hfcard)
end CannonRelease
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.FlowPuncture ===
section
section
section
section
noncomputable section
section
namespace CannonRelease
open CannonGraph CannonVisual CannonApprox CannonNode CannonPairs Set Metric Filter Topology Finset
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance flowPunctureSetoid : Setoid (BasedRay D) := raySetoid D
local instance flowPunctureMeasurableSpace : MeasurableSpace (Boundary D) := borel (Boundary D)
local instance flowPunctureBorelSpace : BorelSpace (Boundary D) := ⟨rfl⟩
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {p : ∀ n, ι n → Boundary D} {r : ℕ → ℝ}
lemma flow_scale_visual :
    let _ := visualMetricSpace D hδ
    ∀ (T : RecordData (boundaryHomeomorph D ⟨δ,hδ⟩) ι p r)
      {L CE LE : ℝ} {Q : ℕ} (F : FlowSetup T (2*visualExponent δ) L CE LE Q), ∀ g : ℕ,
    F.S.scale g=visualScale δ (F.S.kmin+160*(Q+1)*F.n*g) := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  intro T L CE LE Q F g
  dsimp [CannonNode.SourceConstruction.scale,CannonNode.radius,CannonVisual.visualScale]
  congr 1
  push_cast
  ring
lemma flow_center_z₀ :
    let _ := visualMetricSpace D hδ
    ∀ (T : RecordData (boundaryHomeomorph D ⟨δ,hδ⟩) ι p r)
      {L CE LE : ℝ} {Q : ℕ} (F : FlowSetup T (2*visualExponent δ) L CE LE Q),
    0 ≤ F.B+1 → ∀ (g : ℕ) (i : Fin (F.S.flow.size g)),
    F.ε ≤ dist (F.S.center g i) T.z₀ := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  intro T L CE LE Q F hB g i
  by_contra hn
  have hi := mem_closedBall.mp (F.S.center_mem hB g i)
  apply T.z₀not (F.local_domain ?_)
  rw [mem_closedBall]
  have ht := dist_triangle T.z₀ (F.S.center g i) T.x₀
  rw [dist_comm T.z₀ (F.S.center g i)] at ht
  linarith only [ht,hi,lt_of_not_ge hn]
public def flowPuncture :
    let _ := visualMetricSpace D hδ
    ∀ (T : RecordData (boundaryHomeomorph D ⟨δ,hδ⟩) ι p r)
      {L CE LE : ℝ} {Q : ℕ} (F : FlowSetup T (2*visualExponent δ) L CE LE Q),
    ∀ (g : ℕ), Fin (F.S.flow.size g) → Boundary D := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  intro T L CE LE Q F g i
  exact boundaryExpansion D hδ (F.S.center g i) (F.S.kmin+160*(Q+1)*F.n*g) T.z₀
theorem flow_puncture_multiplicity :
    let _ := visualMetricSpace D hδ
    ∀ (T : RecordData (boundaryHomeomorph D ⟨δ,hδ⟩) ι p r)
      {L CE LE : ℝ} {Q : ℕ} (F : FlowSetup T (2*visualExponent δ) L CE LE Q),
    0 ≤ F.B+1 → 4*(F.B+1) < F.H → ∀ C : ℝ, 0 ≤ C →
    ∃ N : ℕ, ∀ g b, ((univ : Finset (Fin (F.S.flow.size g))).filter
      (fun i => dist (flowPuncture D hδ T F g i) b ≤ C*F.S.scale g)).card ≤ N := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  intro T L CE LE Q F hB hH C hC
  have hep (g : ℕ) (i : Fin (F.S.flow.size g)) : flowPuncture D hδ T F g i =
      boundaryTranslate D ⟨δ,hδ⟩ ((boundaryBasedRay D (F.S.center g i)).val
        (F.S.kmin+160*(Q+1)*F.n*g))⁻¹ T.z₀ := rfl
  have hdistance (x y : Boundary D) : dist x y=boundaryDist D hδ x y := rfl
  have hHp : 0 < F.H := by linarith only [hB,hH]
  obtain ⟨N,hN⟩ := puncture_ball_multiplicity D hδ F.εpos hHp hC
  refine ⟨N,fun g b => ?_⟩
  have hh := hN (univ : Finset (Fin (F.S.flow.size g)))
    (fun i => boundaryBasedRay D (F.S.center g i)) (boundaryBasedRay D T.z₀)
    (F.S.kmin+160*(Q+1)*F.n*g)
    (fun i _ => by simpa only [boundaryBasedRay_rep] using flow_center_z₀ D hδ T F hB g i)
    (fun i _ j _ hij => by simpa only [boundaryBasedRay_rep,← flow_scale_visual D hδ T F g]
      using F.S.centers_separated F.decay hB hH g i j hij) b
  simpa only [boundaryBasedRay_rep,← flow_scale_visual D hδ T F g,hep,hdistance] using hh
theorem flow_near_probability :
    let _ := visualMetricSpace D hδ
    ∀ (T : RecordData (boundaryHomeomorph D ⟨δ,hδ⟩) ι p r)
      {L CE LE : ℝ} {Q : ℕ} (F : FlowSetup T (2*visualExponent δ) L CE LE Q),
    0 ≤ F.B+1 → 4*(F.B+1) < F.H →
    ∃ N : ℕ, ∀ g m (b : Boundary D),
      ∑ i ∈ (univ : Finset (Fin (F.S.flow.size (g+m)))).filter
        (fun i => dist (flowPuncture D hδ T F (g+m) i) b ≤ visualScale δ (160*(Q+1)*F.n*m)),
        F.S.flow.weight (g+m) i ≤ (N:ℝ)*(Real.exp (-(2*visualExponent δ)*F.n))^m := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  intro T L CE LE Q F hB hH
  have hep (g : ℕ) (i : Fin (F.S.flow.size g)) : flowPuncture D hδ T F g i =
      boundaryTranslate D ⟨δ,hδ⟩ ((boundaryBasedRay D (F.S.center g i)).val
        (F.S.kmin+160*(Q+1)*F.n*g))⁻¹ T.z₀ := rfl
  have hdistance (x y : Boundary D) : dist x y=boundaryDist D hδ x y := rfl
  have hHp : 0 < F.H := by linarith only [hB,hH]
  obtain ⟨N,hN⟩ := near_puncture_descendant_count D hδ F.εpos hHp (by positivity : 0 ≤ 2*(F.B+1))
  refine ⟨N,fun g m b => ?_⟩
  let S := (univ : Finset (Fin (F.S.flow.size (g+m)))).filter
    (fun i => dist (flowPuncture D hδ T F (g+m) i) b ≤ visualScale δ (160*(Q+1)*F.n*m))
  have hcount (a : Fin (F.S.flow.size g)) :
      (S.filter (fun i => F.S.flow.ancestor g m i=a)).card ≤ N := by
    let V := S.filter (fun i => F.S.flow.ancestor g m i=a)
    have hd : F.S.kmin+160*(Q+1)*F.n*(g+m)-160*(Q+1)*F.n*m =
        F.S.kmin+160*(Q+1)*F.n*g := by simp only [Nat.mul_add]; omega
    apply hN V (fun i => boundaryBasedRay D (F.S.center (g+m) i))
      (boundaryBasedRay D T.z₀) (boundaryBasedRay D (F.S.center g a)) (boundaryBasedRay D b)
      (F.S.kmin+160*(Q+1)*F.n*(g+m)) (160*(Q+1)*F.n*m) (by simp only [Nat.mul_add]; omega)
    · intro i _
      simpa only [boundaryBasedRay_rep] using flow_center_z₀ D hδ T F hB (g+m) i
    · intro i _ j _ hij
      simpa only [boundaryBasedRay_rep,← flow_scale_visual D hδ T F (g+m)]
        using F.S.centers_separated F.decay hB hH (g+m) i j hij
    · intro i hi
      have hia := (mem_filter.mp hi).2
      have hx := F.S.descendant_displacement F.decay hB g m i
      rw [hia,flow_scale_visual D hδ T F g] at hx
      simpa only [boundaryBasedRay_rep,hd] using hx
    · intro i hi
      have hip := (mem_filter.mp (mem_filter.mp hi).1).2
      simpa only [boundaryBasedRay_rep,hep,hdistance] using hip
  have hh := near_probability_bound S (F.S.flow.ancestor g m) (F.S.flow.weight (g+m))
    (F.S.flow.weight g) N ((Real.exp (-(2*visualExponent δ)*F.n))^m)
    (pow_nonneg (Real.exp_pos _).le _) (F.S.flow.nonneg g) (fun a => by
      convert hcount a using 1
      congr 1
      ext i
      simp only [mem_filter])
    (fun i _ => F.S.weight_conditional g m i)
  simpa only [F.S.flow.total_mass,mul_one] using hh
end CannonRelease
end
section
section
section
section
section
section
section
section
section
section
section
section
section
section
namespace CannonCapacity
open Finset Set
open scoped Classical
end CannonCapacity
end
section
open Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
section
open Set Metric Finset
namespace CannonCapacity
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonCapacity
end
namespace CannonCapacity
open Set Finset
open scoped Classical
end CannonCapacity
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow
open scoped Classical
end CannonNode
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow CannonPacking CannonAnnular Filter Topology
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification
open scoped Classical
end CannonNode
end
section
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
namespace CannonNode
open Set Metric Finset CannonFlow
open scoped Classical
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification CannonFlow
open scoped Classical
end CannonNode
end
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
end
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
end CannonPairCost
end
namespace CannonNode.SourceConstruction
open Set Metric Finset Filter Topology CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
namespace CannonNode.SourceConstruction
open Set Metric Finset MeasureTheory CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end CannonNode.SourceConstruction
end
namespace CannonNode
open Set Metric CannonCapacity CannonMagnification
namespace SourceConstruction
open scoped Classical
variable {X : Type*} [MetricSpace X] [ProperSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
end SourceConstruction
end CannonNode
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.CenterNeighborhood ===
section
section
section
section
noncomputable section
section
section
namespace CannonApprox
open Set Metric Filter Topology CannonNode CannonMagnification CannonPairs
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ}
omit [CompactSpace X] in
lemma FlowSetup.center_neighborhood {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hB : 0 ≤ F.B+1) (g : ℕ) (i : Fin (F.S.flow.size g)) :
    closedBall (F.S.center g i) F.ε ⊆ T.Ω := by
  intro y hy
  apply F.local_domain
  have hx := mem_closedBall.mp (F.S.center_mem hB g i)
  rw [mem_closedBall] at hy ⊢
  linarith only [dist_triangle y (F.S.center g i) T.x₀,hy,hx]
theorem FlowPatternSetup.paid_alternative (T : RecordData action ι p r)
    {ell L CE LE : ℝ} {Q : ℕ} (F : FlowSetup T ell L CE LE Q)
    (gi : ∀ g, Fin (F.S.flow.size g) → Γ)
    (P : FlowPatternSetup T F (fun g i => action (gi g i)))
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n)
    (hB : 0 ≤ F.B) (U V A cutoff : ℝ) (hV : 0 < V) (hA : 0 < A)
    (hwide : 3*U/T.H_diameter < A) (hroom : 2*U/A ≤ F.ε)
    (g : ℕ) (i j : Fin (F.S.flow.size g))
    (hi : F.S.good (F.S.state g i)) (hj : F.S.good (F.S.state g j))
    (hpat : P.pat g i=P.pat g j)
    (hui : ∀ y, dist (action (gi g i) y) (action (gi g i) T.z₀)*
      denominator (F.S.center g i) (F.S.scale g) y ≤ U*F.S.scale g)
    (huj : ∀ y, dist (action (gi g j) y) (action (gi g j) T.z₀)*
      denominator (F.S.center g j) (F.S.scale g) y ≤ U*F.S.scale g)
    (hli : ∀ y, denominator (F.S.center g i) (F.S.scale g) y ≤ cutoff →
      F.S.scale g ≤ V*dist (action (gi g i) y) (action (gi g i) T.z₀)*
        denominator (F.S.center g i) (F.S.scale g) y)
    (hlj : ∀ y, denominator (F.S.center g j) (F.S.scale g) y ≤ cutoff →
      F.S.scale g ≤ V*dist (action (gi g j) y) (action (gi g j) T.z₀)*
        denominator (F.S.center g j) (F.S.scale g) y)
    (hsmall : (F.B+2)*F.S.scale g ≤ cutoff)
    (havoid : A*F.S.scale g < 1/(V*(F.B+2)))
    (hfar : 2*A*F.S.scale g ≤ dist (action (gi g i) T.z₀) (action (gi g j) T.z₀)) :
    (min (F.S.κ/4) (1/16))*F.S.len g i ≤ CannonCrossEnergy.oscillation T.f
      ((action (gi g i)).symm '' closedBall (action (gi g j) T.z₀) (A*F.S.scale g)) ∨
    (min (F.S.κ/4) (1/16))*F.S.len g j ≤ CannonCrossEnergy.oscillation T.f
      ((action (gi g j)).symm '' closedBall (action (gi g i) T.z₀) (A*F.S.scale g)) := by
  obtain ⟨v₀,v₁,γ,hγ,hgap,hball,hsep⟩ := P.data g i hi
  obtain ⟨w₀,w₁,γ',hγ',hgap',hball',hsep'⟩ := P.data g j hj
  apply T.pattern_pair hr hrlim hpnet (gi g i) (gi g j) (F.S.center g i) (F.S.center g j)
    (action (gi g i) T.z₀) (action (gi g j) T.z₀) (F.S.scale g) U V A (F.B+2) cutoff F.ε
    (radius_pos _ _) hV hA (by linarith only [hB]) hwide hroom
    (F.center_neighborhood (by linarith only [hB]) g i)
    (F.center_neighborhood (by linarith only [hB]) g j)
    hui huj hli hlj hsmall havoid hfar
    (fun s => closedBall (P.pat g i s : X) (3*F.cPat*radius ell (160*(Q+1)*F.n)))
    hball (by intro s; simpa only [hpat] using hball' s)
    v₀ v₁ γ hγ F.S.κ (F.S.len g i) (F.S.len g j) F.S.κpos
    (F.S.len_pos g i) (F.S.len_pos g j) hgap
  simpa only [hpat] using hsep'
end CannonApprox
end
section
namespace CannonPairs
open Set Metric CannonMagnification CannonCrossEnergy MeasureTheory
theorem exists_cost_measure_threshold {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (Ω : Set X) (f : X → ℝ) (ν : FiniteMeasure X) (E B ε C L U V cutoff A S : ℝ)
    (x₀ : X) (hε : 0 < ε) (hB : 0 < B) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hU : 0 < U) (hV : 0 < V)
    (hcut : 0 < cutoff) (hA : 0 < A) (hS : 0 < S) (hcoef : 2*L*A*U^2 ≤ S)
    (hf : ContinuousOn f Ω) (hloc : closedBall x₀ (2*ε) ⊆ Ω)
    (hmeasure : ∀ K : Set X, IsCompact K → K ⊆ Ω → ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ x ∈ K,
        closedBall x s ⊆ Ω ∧ (oscillation f (closedBall x s))^2 ≤ E*(ν (closedBall x (B*s)) : ℝ)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (h : X ≃ₜ X) (x p p' : X) (R t lam : ℝ),
      x ∈ closedBall x₀ ε → 0 < R → 0 < t → t ≤ t₀ →
      Expansion h x R C L →
      (∀ y, dist (h y) p*denominator x R y ≤ U*R) →
      (∀ y, denominator x R y ≤ cutoff → R ≤ V*dist (h y) p*denominator x R y) →
      R=dist p' p*t → 2*A*R ≤ dist p' p → 0 ≤ lam →
      lam ≤ oscillation f (h.symm '' closedBall p' (A*R)) →
      lam^2/(E+1) ≤ (ν (closedBall (h.symm p') (B*(S*t^2))) : ℝ) ∧
      h '' closedBall (h.symm p') (B*(S*t^2)) ⊆ closedBall p' ((2*C*V^2*B*S)*R) ∧
      closedBall (h.symm p') (B*(S*t^2)) ⊆ closedBall x ((U+B*S)*t) := by
  have hKΩ : closedBall x₀ (3*ε/2) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith only [hε])).trans hloc
  obtain ⟨s₀,hs₀,hbound⟩ := hmeasure _ isClosed_closedBall.isCompact hKΩ
  let t₀ := min 1 (min (s₀/S) (min (ε/(2*U)) (min (cutoff/U) (1/(2*V*B*S)))))
  have ht₀ : 0 < t₀ := lt_min zero_lt_one (lt_min (div_pos hs₀ hS)
    (lt_min (div_pos hε (by positivity)) (lt_min (div_pos hcut hU) (by positivity))))
  refine ⟨t₀,ht₀,?_⟩
  intro h x p p' R t lam hx hR ht htt hexp hu hl hscale hfar hlam hosc
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  have hts : t ≤ s₀/S := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hte : t ≤ ε/(2*U) := htt.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htc : t ≤ cutoff/U := htt.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have htb : t ≤ 1/(2*V*B*S) := htt.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlocal : U*t ≤ cutoff := by simpa only [mul_comm] using (le_div_iff₀ hU).mp htc
  have hsmall : 2*V*B*S*t ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2*V*B*S)).mp htb
  have hgeom := cost_ball_geometry h x p p' R C L U V cutoff A B S t hR hC hL hU hV hA hB hS
    ht ht1 hexp hu hl hscale hfar hlocal hcoef hsmall
  have hd : 0 < dist p' p := by
    by_contra hn
    have heq := le_antisymm (le_of_not_gt hn) dist_nonneg
    rw [heq,zero_mul] at hscale
    exact (ne_of_gt hR) hscale
  have hzx : dist (h.symm p') x ≤ U*t := by
    have hh := hu (h.symm p')
    rw [h.apply_symm_apply] at hh
    nth_rewrite 2 [hscale] at hh
    have hh' : denominator x R (h.symm p') ≤ U*t :=
      (mul_le_mul_iff_right₀ hd).mp (by nlinarith only [hh])
    rw [dist_comm]
    exact (le_max_right _ _).trans hh'
  have hUt : U*t ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*U)).mp hte
    linarith only [hh]
  have hzK : h.symm p' ∈ closedBall x₀ (3*ε/2) := by
    rw [mem_closedBall] at hx ⊢
    linarith only [dist_triangle (h.symm p') x x₀,hzx,hUt,hx]
  have hs : 0 < S*t^2 := mul_pos hS (sq_pos_of_pos ht)
  have hss : S*t^2 ≤ s₀ := by
    have hh := (le_div_iff₀ hS).mp hts
    have hsq : t^2 ≤ t := by nlinarith only [ht,ht1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hsq hS.le]
  obtain ⟨hball,hmeas⟩ := hbound _ hs hss _ hzK
  have hb := (isCompact_closedBall (h.symm p') (S*t^2)).image_of_continuousOn (hf.mono hball)
  have hsub : f '' (h.symm '' closedBall p' (A*R)) ⊆ f '' closedBall (h.symm p') (S*t^2) :=
    image_mono hgeom.1
  have hne : (h.symm '' closedBall p' (A*R)).Nonempty :=
    (nonempty_closedBall.mpr (mul_pos hA hR).le).image h.symm
  have hosc' := hosc.trans (oscillation_mono_range hne hb.bddAbove hb.bddBelow hsub).2
  have hsq := (pow_le_pow_left₀ hlam hosc' 2).trans hmeas
  refine ⟨(div_le_iff₀ (by linarith only [hE] : 0 < E+1)).mpr ?_,hgeom.2⟩
  have hn : 0 ≤ (ν (closedBall (h.symm p') (B*(S*t^2))) : ℝ) := NNReal.coe_nonneg _
  nlinarith only [hsq,hn]
end CannonPairs
end
namespace CannonApprox
open Set Metric Filter Topology MeasureTheory CannonNode CannonMagnification CannonPairs
variable {X Γ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {action : Γ → X ≃ₜ X} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : ∀ n, ι n → X} {r : ℕ → ℝ}
theorem FlowPatternSetup.cost_data {T : RecordData action ι p r} {ell L CE LE : ℝ} {Q : ℕ}
    (F : FlowSetup T ell L CE LE Q) (hell : 0 ≤ ell) (hL : 1 ≤ L)
    (hCE : 0 < CE) (hLE : 0 < LE) (hdiam : ∀ x y : X, dist x y ≤ 1)
    (gi : ∀ g, Fin (F.S.flow.size g) → Γ)
    (P : FlowPatternSetup T F (fun g i => action (gi g i)))
    (hexp : ∀ g i, Expansion (action (gi g i)) (F.S.center g i) (F.S.scale g) CE LE)
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ r n) :
    ∃ c Cs Ci τ : ℝ, 0 < c ∧ 0 < Cs ∧ 0 < Ci ∧ 0 < τ ∧ F.H ≤ Cs ∧ Cs*τ ≤ 1 ∧
      ∀ g i j, F.S.good (F.S.state g i) → F.S.good (F.S.state g j) → P.pat g i=P.pat g j →
      ∀ d : ℝ, 0 < d → d ≤ 1 → F.S.scale g/d ≤ τ →
      d < dist (action (gi g i) T.z₀) (action (gi g j) T.z₀) →
        FlowPaid F gi c Cs Ci d g i j ∨ FlowPaid F gi c Cs Ci d g j i := by
  obtain ⟨_,hB,_,_,_,_,hH⟩ := F.margins hL hCE.le hLE.le
  have hB0 : 0 ≤ F.B := by linarith only [hB]
  have hB1 : 0 ≤ F.B+1 := by linarith only [hB]
  have hB2 : 0 < F.B+2 := by linarith only [hB]
  let U := CE/F.ε
  let V := 2*LE/F.ε
  have hU : 0 < U := div_pos hCE F.εpos
  have hV : 0 < V := div_pos (by positivity) F.εpos
  let A := 1+3*U/T.H_diameter+2*U/F.ε
  have hAA : 0 ≤ 3*U/T.H_diameter := (div_pos (by positivity) T.H_diameter_pos).le
  have hAB : 0 ≤ 2*U/F.ε := (div_pos (by positivity) F.εpos).le
  have hA : 0 < A := by dsimp only [A]; linarith only [hAA,hAB]
  have hwide : 3*U/T.H_diameter < A := by dsimp only [A]; linarith only [hAB]
  have hroom : 2*U/A ≤ F.ε := by
    apply (div_le_iff₀ hA).mpr
    have hh : 2*U/F.ε ≤ A := by dsimp only [A]; linarith only [hAA]
    have hh' := (div_le_iff₀ F.εpos).mp hh
    linarith only [hh']
  let Scoef := 1+2*LE*A*U^2
  have hS : 0 < Scoef := by dsimp only [Scoef]; positivity
  have hcoef : 2*LE*A*U^2 ≤ Scoef := le_add_of_nonneg_left zero_le_one
  obtain ⟨t₀,ht₀,hcost⟩ := exists_cost_measure_threshold T.Ω T.f T.ν T.E T.Cμ F.ε
    CE LE U V (F.ε/2) A Scoef T.x₀ F.εpos T.Cμ_pos T.E_nonneg hCE.le hLE.le hU hV
    (by have := F.εpos; positivity) hA hS hcoef T.continuous F.local_domain T.measure_bound
  let Cs := max F.H (U+T.Cμ*Scoef)
  let Ci := 2*CE*V^2*T.Cμ*Scoef
  have hCμ := T.Cμ_pos
  have hCs : 0 < Cs := (by positivity : 0 < U+T.Cμ*Scoef).trans_le (le_max_right _ _)
  have hCi : 0 < Ci := by dsimp only [Ci]; positivity
  let τ := min t₀ (min (F.ε/(2*(F.B+2)))
    (min (1/(2*A*V*(F.B+2))) (min (1/(2*A)) (1/Cs))))
  have hτ : 0 < τ := lt_min ht₀ (lt_min (div_pos F.εpos (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have τ₀ : τ ≤ t₀ := min_le_left _ _
  have τ₁ : τ ≤ F.ε/(2*(F.B+2)) := (min_le_right _ _).trans (min_le_left _ _)
  have τ₂ : τ ≤ 1/(2*A*V*(F.B+2)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have τ₃ : τ ≤ 1/(2*A) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have τ₄ : τ ≤ 1/Cs := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let cp := min (F.S.κ/4) (1/16)
  have hcp : 0 < cp := lt_min (div_pos F.S.κpos (by norm_num)) (by norm_num)
  let c := cp^2/(T.E+1)
  have hEn : 0 < T.E+1 := by linarith only [T.E_nonneg]
  refine ⟨c,Cs,Ci,τ,div_pos (sq_pos_of_pos hcp) hEn,hCs,hCi,hτ,le_max_left _ _,?_,?_⟩
  · have hh := (le_div_iff₀ hCs).mp τ₄
    exact (mul_comm Cs τ).le.trans hh
  intro g i j hi hj hpat d hd hd1 hsmall hfar
  have hR : 0 < F.S.scale g := radius_pos _ _
  have hR1 : F.S.scale g ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hell) (Nat.cast_nonneg _))
  have hRratio : F.S.scale g ≤ F.S.scale g/d :=
    (le_div_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left hd1 hR.le).trans_eq (mul_one _))
  have hRτ := hRratio.trans hsmall
  have hbounds (v : Fin (F.S.flow.size g)) := puncture_bounds (action (gi g v))
    (F.S.center g v) T.z₀ (F.S.scale g) CE LE F.ε hR hCE.le hLE F.εpos hR1
    (F.center_puncture hB1 g v) hdiam (hexp g v)
  have hsmall' : (F.B+2)*F.S.scale g ≤ F.ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(F.B+2))).mp (hRτ.trans τ₁)
    linarith only [hh]
  have havoid : A*F.S.scale g < 1/(V*(F.B+2)) := by
    apply (lt_div_iff₀ (mul_pos hV hB2)).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < 2*A*V*(F.B+2))).mp (hRτ.trans τ₂)
    nlinarith only [hh]
  have hfar' : 2*A*F.S.scale g ≤ d := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (hsmall.trans τ₃)
    have hh' := mul_le_mul_of_nonneg_right hh hd.le
    field_simp at hh'
    nlinarith only [hh']
  have hpaid := P.paid_alternative T F gi hr hrlim hpnet hB0 U V A (F.ε/2) hV hA
    hwide hroom g i j hi hj hpat (hbounds i).1 (hbounds j).1 (hbounds i).2
    (hbounds j).2 hsmall' havoid (hfar'.trans hfar.le)
  have hcharge (i j : Fin (F.S.flow.size g))
      (hfj : d < dist (action (gi g i) T.z₀) (action (gi g j) T.z₀))
      (hpay : cp*F.S.len g i ≤ CannonCrossEnergy.oscillation T.f
        ((action (gi g i)).symm '' closedBall (action (gi g j) T.z₀) (A*F.S.scale g))) :
      FlowPaid F gi c Cs Ci d g i j := by
    let δij := dist (action (gi g j) T.z₀) (action (gi g i) T.z₀)
    have hdi : d ≤ δij := by simpa only [δij,dist_comm] using hfj.le
    have hδ : 0 < δij := hd.trans_le hdi
    let t := F.S.scale g/δij
    have ht : 0 < t := div_pos hR hδ
    have htt : t ≤ F.S.scale g/d := div_le_div_of_nonneg_left hR.le hd hdi
    have hscale : F.S.scale g=δij*t := by dsimp only [t]; field_simp
    have hlam : 0 ≤ cp*F.S.len g i := (mul_pos hcp (F.S.len_pos g i)).le
    obtain ⟨hm,him,hsrc⟩ := hcost (action (gi g i)) (F.S.center g i)
      (action (gi g i) T.z₀) (action (gi g j) T.z₀) (F.S.scale g) t (cp*F.S.len g i)
      (F.S.center_mem hB1 g i) hR ht (htt.trans (hsmall.trans τ₀))
      (hexp g i) (hbounds i).1 (hbounds i).2 hscale (hfar'.trans hdi) hlam hpay
    refine ⟨closedBall ((action (gi g i)).symm (action (gi g j) T.z₀)) (T.Cμ*(Scoef*t^2)),
      measurableSet_closedBall,?_,?_,him⟩
    · convert hm using 1
      dsimp only [c]
      ring
    · apply hsrc.trans (closedBall_subset_closedBall ?_)
      calc (U+T.Cμ*Scoef)*t ≤ Cs*t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
           _ ≤ Cs*(F.S.scale g/d) := mul_le_mul_of_nonneg_left htt hCs.le
           _ = Cs*F.S.scale g/d := by ring
  rcases hpaid with hp | hp
  · exact Or.inl (hcharge i j hfar hp)
  · exact Or.inr (hcharge j i (by simpa only [dist_comm] using hfar) hp)
end CannonApprox
end
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonPacking CannonApprox
open CannonNode CannonAnnular Set Metric Filter Topology Finset MeasureTheory
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance centerNeighborhoodSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_no_record_flow :
    let _ := visualMetricSpace D hδ
    let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
    let ell := 2*visualExponent δ
    let CE := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D) (r : ℕ → ℝ),
    (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    (∀ n x, ∃ i, dist (p n i) x ≤ r n) →
    ∀ (T : RecordData (boundaryHomeomorph D ⟨δ,hδ⟩) ι p r)
      (Q : ℕ), 0 < Q → ∀ CP : ℝ, 0 ≤ CP → PolynomialPacking (X:=Boundary D) Q CP →
    ∀ L : ℝ, 1 ≤ L →
      (∀ x u w : Boundary D, ∀ s : ℝ, 0 < s → dist u x ≤ s → dist w x ≤ s →
        JoinedIn (ball x (L*s)) u w) →
    FlowSetup T ell L CE LE Q → False := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
  let _ : BorelSpace (Boundary D) := ⟨rfl⟩
  dsimp only
  intro ι hι p r hr hrlim hpnet T Q hQ CP hCP hpack L hL hpaths F
  let ell := 2*visualExponent δ
  let CE := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  have hell : 0 < ell := mul_pos (by norm_num) (visualExponent_pos δ)
  have hCE : 0 < CE := by dsimp [CE]; positivity
  have hLE : 0 < LE := by dsimp [LE]; positivity
  let gi (g : ℕ) (i : Fin (F.S.flow.size g)) :=
    ((boundaryBasedRay D (F.S.center g i)).val (F.S.kmin+160*(Q+1)*F.n*g))⁻¹
  have hexp (g : ℕ) (i : Fin (F.S.flow.size g)) :
      Expansion (boundaryHomeomorph D ⟨δ,hδ⟩ (gi g i)) (F.S.center g i) (F.S.scale g) CE LE := by
    simpa only [CannonNode.radius_eq_power, boundaryExpansion, gi, CE, LE] using
      boundaryExpansion_formula D hδ (F.S.center g i) (F.S.kmin+160*(Q+1)*F.n*g)
  have hdiam (x y : Boundary D) : dist x y ≤ 1 := boundaryDist_le_one D hδ x y
  obtain ⟨P⟩ := exists_flow_patterns T F hL hCE.le hLE.le hpaths
    (fun g i => boundaryHomeomorph D ⟨δ,hδ⟩ (gi g i)) hexp
  obtain ⟨c,Cs,Ci,τ,hc,hCs,hCi,hτ,hHCs,hCsτ,hcost⟩ :=
    P.cost_data F hell.le hL hCE hLE hdiam gi hexp hr hrlim hpnet
  obtain ⟨_,hB,_,_,_,_,hH⟩ := F.margins hL hCE.le hLE.le
  have hB1 : 0 ≤ F.B+1 := by linarith only [hB]
  obtain ⟨M,hM⟩ := flow_puncture_multiplicity D hδ T F hB1 hH Ci hCi.le
  obtain ⟨N,hN⟩ := flow_near_probability D hδ T F hB1 hH
  apply F.no_pair_data hell hQ hB1 hH CP hCP hpack hdiam gi P c Cs Ci τ hc hCs hτ
    hHCs hCsτ N M hM ?_ hcost
  intro g b
  let m := g/(160*Q*(Q+1))
  have hsum : g-m+m=g := Nat.sub_add_cancel (Nat.div_le_self _ _)
  have hh := hN (g-m) m b
  rw [hsum] at hh
  have hscale (k : ℕ) : visualScale δ k=radius ell k := by
    dsimp only [visualScale,radius,ell]
    congr 1
    push_cast
    ring
  simpa only [hscale, flowPuncture, boundaryExpansion, gi, ell, m, id_eq] using hh
end CannonRelease
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryModulusBounded ===
section
section
section
section
noncomputable section
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification CannonPacking CannonApprox CannonCells CannonCharts
open CannonNode CannonAnnular Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_modulus_bounded (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    let a := Real.exp (2*visualExponent δ)
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ d : ℝ, 0 < d → d < diam (univ : Set (Boundary D)) → d ≤ 1/(LE*3^2) →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → Boundary D),
    (∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j)) →
    (∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹) →
    ∃ B : ℝ, ∀ n, modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d) ≤ B := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : MeasurableSpace (Boundary D) := borel (Boundary D)
  dsimp only
  intro d hd hdia hdc ι hι p hpsep hpnet
  by_contra! hunbounded
  obtain ⟨Q,hQ,CP,hCP,hpack,L,hL,hpaths,Ns,hNs,R,⟨F⟩⟩ :=
    boundary_record_flow D hδ φ d hd hdia hdc ι p hpsep hpnet hunbounded
  let a := Real.exp (2*visualExponent δ)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  have hrlim : Tendsto (fun n => (a^(Ns n))⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
        (inv_lt_one_of_one_lt₀ ha)).comp hNs.tendsto_atTop
  exact boundary_no_record_flow D hδ (fun n => ι (Ns n)) (fun n => p (Ns n))
    (fun n => (a^(Ns n))⁻¹) (fun _ => inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _))
    hrlim (fun n => hpnet (Ns n)) R Q (lt_of_lt_of_le (by norm_num : 0 < 2) hQ)
    CP hCP.le hpack L hL hpaths F
end CannonRelease
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.ApproxSelfSimilar ===
section
section
section
section
noncomputable section
namespace CannonGeometry
open Set Metric
variable (X : Type*) [MetricSpace X]
public def ApproxSelfSimilar : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ diam (univ : Set X) →
    ∃ f : X ≃ₜ X, ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      dist (f y) (f z)*r ≤ C*dist y z ∧ dist y z ≤ C*dist (f y) (f z)*r
end CannonGeometry
namespace CannonRelease
open CannonGraph CannonVisual CannonGeometry Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance approxSelfSimilarSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_approx_self_similar :
    let _ := visualMetricSpace D hδ
    ApproxSelfSimilar (Boundary D) := by
  let _ := visualMetricSpace D hδ
  let U := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let L := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hU : 0 < U := by dsimp [U]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < A := Real.exp_pos _
  have hLA : 0 < L*A := mul_pos hL hA
  refine ⟨1+U+L*A,by linarith,?_⟩
  intro x r hr hrdia
  have hdia : diam (univ : Set (Boundary D)) ≤ 1 :=
    diam_le_of_forall_dist_le zero_le_one (fun x _ y _ => boundaryDist_le_one D hδ x y)
  obtain ⟨k,hk,hk'⟩ := visualScale_near δ hr (hrdia.trans hdia)
  obtain ⟨ray,hrep⟩ := Quotient.exists_rep x
  subst x
  let f := boundaryHomeomorph D ⟨δ,hδ⟩ (ray.val k)⁻¹
  refine ⟨f,?_⟩
  intro y hy z hz
  have hy' : boundaryDist D hδ (Quotient.mk' ray) y ≤ visualScale δ k := by
    exact (dist_comm _ _).le.trans ((mem_ball.mp hy).le.trans hk)
  have hz' : boundaryDist D hδ (Quotient.mk' ray) z ≤ visualScale δ k := by
    exact (dist_comm _ _).le.trans ((mem_ball.mp hz).le.trans hk)
  have hh := visual_ball_expansion D hδ ray k y z hy' hz'
  change dist (f y) (f z)*visualScale δ k ≤ U*dist y z ∧
    dist y z ≤ L*dist (f y) (f z)*visualScale δ k at hh
  constructor
  · calc
      dist (f y) (f z)*r ≤ dist (f y) (f z)*visualScale δ k := mul_le_mul_of_nonneg_left hk dist_nonneg
      _ ≤ U*dist y z := hh.1
      _ ≤ (1+U+L*A)*dist y z := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · calc
      dist y z ≤ L*dist (f y) (f z)*visualScale δ k := hh.2
      _ ≤ L*dist (f y) (f z)*(A*r) := mul_le_mul_of_nonneg_left hk'
        (mul_nonneg hL.le dist_nonneg)
      _ = (L*A)*dist (f y) (f z)*r := by ring
      _ ≤ (1+U+L*A)*dist (f y) (f z)*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg) hr.le
end CannonRelease
namespace CannonNet
open Set Metric
variable {X : Type*} [MetricSpace X]
public def IsApproximation {ι : Type*} (p : ι → X) (C : ι → Set X) (s κ : ℝ) : Prop :=
  (∀ i, IsOpen (C i)) ∧ (∀ x, ∃ i, x ∈ C i) ∧
  (∀ i, ball (p i) (s/κ) ⊆ C i) ∧
  (∀ i, C i ⊆ ball (p i) (κ*s)) ∧
  (∀ i j, i ≠ j → Disjoint (ball (p i) (s/κ)) (ball (p j) (s/κ)))
lemma exists_scale_below {a s : ℝ} (ha : 1 < a) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ n : ℕ, s/a < (a^n)⁻¹ ∧ (a^n)⁻¹ ≤ s := by
  have hap : 0 < a := zero_lt_one.trans ha
  have hq : 0 < a⁻¹ := inv_pos.mpr hap
  have hq1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hs hs1 hq hq1
  rcases lt_or_eq_of_le hn' with hlt | heq
  · refine ⟨n+1,?_,?_⟩
    · rw [← inv_pow,pow_succ,div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right hlt hq
    · simpa only [inv_pow] using hn.le
  · refine ⟨n,?_,?_⟩
    · rw [← inv_pow,← heq]
      exact (div_lt_self hs ha)
    · simpa only [inv_pow] using heq.ge
lemma balls_isApproximation {ι : Type*} (p : ι → X) {a r s κ : ℝ}
    (ha : 1 < a) (hs : 0 < s) (hκ : 2*a < κ) (hlow : s/a < r) (hupp : r ≤ s)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (hcover : ∀ x, ∃ i, dist (p i) x ≤ r) :
    IsApproximation p (fun i => ball (p i) (2*r)) s κ := by
  have hap : 0 < a := zero_lt_one.trans ha
  have hκ2 : 2 < κ := by linarith
  have hκp : 0 < κ := by linarith
  have hr : 0 < r := (div_pos hs hap).trans hlow
  have h2inner : 2*(s/κ) < r := by
    apply lt_trans ?_ hlow
    calc
      2*(s/κ) = (2*s)/κ := by ring
      _ < s/a := (div_lt_div_iff₀ hκp hap).mpr (by nlinarith)
  have hinner : s/κ ≤ 2*r := by have := div_pos hs hκp; linarith
  have houter : 2*r ≤ κ*s := by nlinarith
  refine ⟨fun _ => isOpen_ball,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hcover x
    exact ⟨i,by change dist x (p i) < 2*r; rw [dist_comm]; linarith⟩
  · exact fun _ => ball_subset_ball hinner
  · exact fun _ => ball_subset_ball houter
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have htri := dist_triangle (p i) x (p j)
    have hxi' := mem_ball.mp hxi
    have hxj' := mem_ball.mp hxj
    rw [dist_comm x (p i)] at hxi'
    have hd := hsep i j hij
    linarith
theorem exists_net_sequence [CompactSpace X] {a : ℝ} (ha : 1 < a) :
    ∃ T : ℕ → Finset X, ∀ n,
      (∀ x ∈ T n, ∀ y ∈ T n, x ≠ y → (a^n)⁻¹ ≤ dist x y) ∧
      (∀ x : X, ∃ y ∈ T n, dist y x ≤ (a^n)⁻¹) := by
  classical
  have h (n : ℕ) := exists_compact_net (X:=X) ((a^n)⁻¹)
    (inv_pos.mpr (pow_pos (zero_lt_one.trans ha) n))
  choose T hs hc _ using h
  exact ⟨T,fun n => ⟨hs n,by intro x; simpa only [dist_comm] using hc n x⟩⟩
end CannonNet
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ModulusSerialBound ===
section
section
section
section
section
noncomputable section
open scoped InnerProductSpace
open Set
namespace CannonCells
open Set CannonDuality
variable {X ι J : Type*} [Fintype ι] [Fintype J]
theorem modulus_serial_bound [Nonempty J]
    (C : ι → Set X) (F : Set (Set X)) (H : J → Set (Set X))
    (w : J → Weights ι) (hw : ∀ j, Admissible (familyVectors C (H j) : Set (Weights ι)) (w j))
    (horth : ∀ i j k, j ≠ k → w j i*w k i=0)
    (hcross : ∀ A ∈ F, ∀ j, ∃ B ∈ H j, B ⊆ A) :
    modulus C F ≤ (∑ j, ‖w j‖^2)/(Fintype.card J : ℝ)^2 := by
  classical
  have hcard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  let W : Weights ι := (Fintype.card J : ℝ)⁻¹ • ∑ j, w j
  have hw' (j : J) := (admissible_iff C (H j) (w j)).mp (hw j)
  have hpoint (i : ι) : W i=(Fintype.card J : ℝ)⁻¹ * ∑ j, w j i := by simp [W]
  have hW : Admissible (familyVectors C F : Set (Weights ι)) W := by
    rw [admissible_iff]
    refine ⟨?_,?_⟩
    · intro i
      rw [hpoint]
      exact mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg (fun j _ => (hw' j).1 i))
    · intro A hA
      have hsum (j : J) : 1 ≤ ∑ i ∈ indices C A, w j i := by
        obtain ⟨B,hB,hBA⟩ := hcross A hA j
        exact ((hw' j).2 B hB).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (indices_mono C hBA) (fun i _ _ => (hw' j).1 i))
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hsum j)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
      calc
        1 = (Fintype.card J : ℝ)⁻¹ * Fintype.card J := (inv_mul_cancel₀ (ne_of_gt hcard)).symm
        _ ≤ (Fintype.card J : ℝ)⁻¹ * ∑ j, ∑ i ∈ indices C A, w j i :=
          mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hcard.le)
        _ = ∑ i ∈ indices C A, W i := by
          simp only [hpoint,Finset.mul_sum]
          rw [Finset.sum_comm]
  have hsquare (i : ι) : (∑ j, w j i)^2=∑ j, (w j i)^2 := by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single j]
    · rw [pow_two]
    · intro k hk hkj
      exact horth i j k hkj.symm
    · simp
  have henergy : ‖W‖^2=(∑ j, ‖w j‖^2)/(Fintype.card J : ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hpoint,mul_pow,hsquare]
    rw [← Finset.mul_sum]
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [Finset.sum_comm]
    simp only [div_eq_mul_inv,inv_pow,mul_comm]
  exact (modulus_le_energy C F W hW).trans henergy.le
theorem modulus_serial_uniform [Nonempty J]
    (C : ι → Set X) (F : Set (Set X)) (H : J → Set (Set X))
    (w : J → Weights ι) (hw : ∀ j, Admissible (familyVectors C (H j) : Set (Weights ι)) (w j))
    (horth : ∀ i j k, j ≠ k → w j i*w k i=0)
    (hcross : ∀ A ∈ F, ∀ j, ∃ B ∈ H j, B ⊆ A)
    {B : ℝ} (henergy : ∀ j, ‖w j‖^2 ≤ B) :
    modulus C F ≤ B/(Fintype.card J : ℝ) := by
  have hcard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (∑ j, ‖w j‖^2)/(Fintype.card J : ℝ)^2 :=
      modulus_serial_bound C F H w hw horth hcross
    _ ≤ ((Fintype.card J : ℝ)*B)/(Fintype.card J : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=Finset.univ) (fun j _ => henergy j)
    _ = _ := by field_simp
end CannonCells
end
end
section
noncomputable section
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
end CannonCapacity
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Uniformization.LayerFamily ===
section
section
section
section
namespace CannonUniformization
open Set Metric unitInterval CannonDuality CannonCells CannonCharts
noncomputable section
variable {X : Type*} [MetricSpace X]
public def layerFamily (o : X) (s : ℝ) : Set (Set X) :=
  {A | ∃ u v : X, ∃ p : Path u v, A = range p ∧
    dist u o = s ∧ dist v o = 2*s ∧ ∀ t, dist (p t) o ∈ Icc s (2*s)}
theorem exists_layer_transfer_constant (Q : ℕ) (CP K c : ℝ)
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q CP)
    (hCP : 0 ≤ CP) (hK : 0 < K) (hc : 0 < c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ι β : Type*} [Fintype ι] [Fintype β]
      (q : ι → X) (ξ : β → X) (h : X ≃ₜ X) (o : X) (r s d : ℝ),
      0 < r → 0 < s → r ≤ s/2 → d ≤ c →
      max (2+2*K) (max c 1)*(r/s) ≤ 1 →
      (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
      (∀ x, ∃ i, dist (q i) x ≤ r) →
      (∀ i j, i ≠ j → r/s ≤ dist (ξ i) (ξ j)) →
      (∀ x y, dist x o ≤ 3*s → dist y o ≤ 3*s →
        c/s*dist x y ≤ dist (h x) (h y) ∧ dist (h x) (h y) ≤ K/s*dist x y) →
      ∀ ω : Weights β,
      Admissible (familyVectors (fun j => ball (ξ j) (2*(r/s))) (largeFamily d) :
        Set (Weights β)) ω →
      ∃ w : Weights ι,
        Admissible (familyVectors (fun i => ball (q i) (2*r)) (layerFamily o s) :
          Set (Weights ι)) w ∧
        (∀ i, dist (q i) o < s/2 ∨ 3*s < dist (q i) o → w i = 0) ∧
        ‖w‖^2 ≤ E*‖ω‖^2 := by
  classical
  obtain ⟨E,hE,hbound⟩ := CannonCapacity.exists_local_transfer_constant Q CP (2+2*K) c
    hpack hCP (by linarith) hc
  refine ⟨E,hE,?_⟩
  intro ι β _ _ q ξ h o r s d hr hs hrs hdc hscale hq hcover hξ hexp ω hω
  have hnω := (admissible_iff _ _ _).mp hω
  let band (i : ι) : Prop := s/2 ≤ dist (q i) o ∧ dist (q i) o ≤ 3*s
  let rel (i : ι) : Finset β := if band i then
    Finset.univ.filter (fun j => dist (ξ j) (h (q i)) ≤ (2+2*K)*(r/s)) else ∅
  let w : Weights ι := WithLp.toLp 2 (fun i => ∑ j ∈ rel i, ω j)
  have hwpoint (i : ι) : w i = ∑ j ∈ rel i, ω j := rfl
  have hw0 (i : ι) : 0 ≤ w i := Finset.sum_nonneg (fun j _ => hnω.1 j)
  refine ⟨w,?_,?_,?_⟩
  · rw [admissible_iff]
    refine ⟨hw0,?_⟩
    rintro A ⟨u,v,p,rfl,hu,hv,hp⟩
    have huB : dist u o ≤ 3*s := by rw [hu]; linarith
    have hvB : dist v o ≤ 3*s := by rw [hv]; linarith
    have hsep : s ≤ dist u v := by
      have hh := dist_triangle v u o
      rw [hu,hv,dist_comm v u] at hh
      linarith
    have hmacro : h '' range p ∈ largeFamily d := by
      refine ⟨h ∘ p,h.continuous.comp p.continuous,?_,?_⟩
      · exact Set.range_comp h p |>.symm
      · have hdiam : dist (h u) (h v) ≤ diam (h '' range p) :=
          dist_le_diam_of_mem ((isCompact_range p.continuous).image h.continuous).isBounded
            ⟨u,⟨0,p.source⟩,rfl⟩ ⟨v,⟨1,p.target⟩,rfl⟩
        have hh := (hexp u v huB hvB).1
        have hmul := mul_le_mul_of_nonneg_left hsep (div_nonneg hc.le hs.le)
        have hid : c/s*s=c := div_mul_cancel₀ c hs.ne'
        rw [hid] at hmul
        exact hdc.trans (hmul.trans (hh.trans hdiam))
    have hline := hnω.2 (h '' range p) hmacro
    have hcharge : ∀ j ∈ indices (fun j => ball (ξ j) (2*(r/s))) (h '' range p),
        ∃ i ∈ indices (fun i => ball (q i) (2*r)) (range p), j ∈ rel i := by
      intro j hj
      obtain ⟨z,⟨x,⟨t,rfl⟩,rfl⟩,hz⟩ := (mem_indices _ _ _).mp hj
      obtain ⟨i,hi⟩ := hcover (p t)
      have hiB : band i := by
        have htri := dist_triangle (p t) (q i) o
        have htri' := dist_triangle (q i) (p t) o
        rw [dist_comm (p t) (q i)] at htri
        dsimp only [band]
        constructor <;> linarith [(hp t).1,(hp t).2]
      refine ⟨i,(mem_indices _ _ _).mpr ⟨p t,mem_range_self t,?_⟩,?_⟩
      · change dist (p t) (q i) < 2*r
        rw [dist_comm]
        linarith
      · change j ∈ if band i then _ else _
        rw [if_pos hiB,Finset.mem_filter]
        refine ⟨Finset.mem_univ _,?_⟩
        have hxB : dist (p t) o ≤ 3*s := by linarith [(hp t).2]
        have hmap := (hexp (q i) (p t) hiB.2 hxB).2
        have hmul := mul_le_mul_of_nonneg_left hi (div_nonneg hK.le hs.le)
        have hz' : dist (ξ j) (h (p t)) < 2*(r/s) := by simpa only [mem_ball,dist_comm] using hz
        have ht := dist_triangle (ξ j) (h (p t)) (h (q i))
        rw [dist_comm (h (p t)) (h (q i))] at ht
        have hnon : 0 ≤ K*(r/s) := mul_nonneg hK.le (div_nonneg hr.le hs.le)
        have hid : K/s*r=K*(r/s) := by ring
        rw [hid] at hmul
        nlinarith
    exact hline.trans (CannonAnnular.finite_charge_cover _ _ rel ω hnω.1 hcharge)
  · intro i hi
    rw [hwpoint]
    have hn : ¬ band i := by rcases hi with hi | hi <;> intro hh <;> linarith [hh.1,hh.2]
    simp [rel,hn]
  · have hb := hbound q ξ h o r s hr hs hscale hq hξ (fun x y hx hy => (hexp x y hx hy).1) ω
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro i _
    rw [hwpoint]
    by_cases hi : band i
    · simp only [rel,if_pos hi,if_pos hi.2,le_refl]
    · simp only [rel,if_neg hi,Finset.sum_empty,zero_pow (by omega : 2 ≠ 0)]
      exact sq_nonneg _
end
end CannonUniformization
namespace CannonUniformization
open Set Metric unitInterval CannonDuality CannonCells CannonCharts
noncomputable section
variable {X : Type*} [MetricSpace X]
theorem annulus_modulus_serial {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty J]
    (q : ι → X) (o : X) (mesh r R : ℝ) (s : J → ℝ)
    (hs : ∀ j, 0 < s j) (hinner : ∀ j, r ≤ s j) (houter : ∀ j, 2*s j ≤ R)
    (hdisj : ∀ j k, j ≠ k → 3*s j < s k/2 ∨ 3*s k < s j/2)
    (w : J → Weights ι)
    (hw : ∀ j, Admissible (familyVectors (fun i => ball (q i) (2*mesh))
      (layerFamily o (s j)) : Set (Weights ι)) (w j))
    (hws : ∀ j i, dist (q i) o < s j/2 ∨ 3*s j < dist (q i) o → w j i = 0)
    {B : ℝ} (hE : ∀ j, ‖w j‖^2 ≤ B) :
    modulus (fun i => ball (q i) (2*mesh)) (annulusFamily o r R) ≤ B/(Fintype.card J : ℝ) := by
  apply modulus_serial_uniform _ _ (fun j => layerFamily o (s j)) w hw ?_ ?_ hE
  · intro i j k hjk
    by_cases hj : w j i = 0
    · rw [hj,zero_mul]
    by_cases hk : w k i = 0
    · rw [hk,mul_zero]
    have hjlo : s j/2 ≤ dist (q i) o := le_of_not_gt (fun hh => hj (hws j i (.inl hh)))
    have hjhi : dist (q i) o ≤ 3*s j := le_of_not_gt (fun hh => hj (hws j i (.inr hh)))
    have hklo : s k/2 ≤ dist (q i) o := le_of_not_gt (fun hh => hk (hws k i (.inl hh)))
    have hkhi : dist (q i) o ≤ 3*s k := le_of_not_gt (fun hh => hk (hws k i (.inr hh)))
    rcases hdisj j k hjk with hh | hh <;> linarith
  · rintro A ⟨u,v,p,rfl,hu,hv⟩ j
    obtain ⟨x,y,t,ht,hx,hy,_,hbet⟩ := CannonAnnular.radial_subpath o u v p (s j) (2*s j)
      (by linarith [hs j]) (hu.trans (hinner j)) ((houter j).trans hv)
    exact ⟨range t,⟨x,y,t,rfl,hx,hy,hbet⟩,ht⟩
theorem exists_annulus_transfer_constant (Q : ℕ) (CP K c : ℝ)
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q CP)
    (hCP : 0 ≤ CP) (hK : 0 < K) (hc : 0 < c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty J]
      (β : J → Type*) [∀ j, Fintype (β j)]
      (q : ι → X) (ξ : ∀ j, β j → X) (h : J → X ≃ₜ X)
      (o : X) (mesh r R d B : ℝ) (s : J → ℝ),
      0 < mesh → (∀ j, 0 < s j) → (∀ j, mesh ≤ s j/2) → d ≤ c →
      (∀ j, max (2+2*K) (max c 1)*(mesh/s j) ≤ 1) →
      (∀ i j, i ≠ j → mesh ≤ dist (q i) (q j)) →
      (∀ x, ∃ i, dist (q i) x ≤ mesh) →
      (∀ j i k, i ≠ k → mesh/s j ≤ dist (ξ j i) (ξ j k)) →
      (∀ j x y, dist x o ≤ 3*s j → dist y o ≤ 3*s j →
        c/s j*dist x y ≤ dist (h j x) (h j y) ∧ dist (h j x) (h j y) ≤ K/s j*dist x y) →
      (∀ j, r ≤ s j) → (∀ j, 2*s j ≤ R) →
      (∀ j k, j ≠ k → 3*s j < s k/2 ∨ 3*s k < s j/2) →
      (∀ j, ∃ ω : Weights (β j),
        Admissible (familyVectors (fun i => ball (ξ j i) (2*(mesh/s j))) (largeFamily d) :
          Set (Weights (β j))) ω ∧ ‖ω‖^2 ≤ B) →
      modulus (fun i => ball (q i) (2*mesh)) (annulusFamily o r R) ≤ E*B/(Fintype.card J : ℝ) := by
  classical
  obtain ⟨E,hE,htrans⟩ := exists_layer_transfer_constant Q CP K c hpack hCP hK hc
  refine ⟨E,hE,?_⟩
  intro ι J _ _ _ β _ q ξ h o mesh r R d B s hm hs hms hd hscale hq hcover hξ hexp hi ho hdisj hω
  choose ω hωadm hωE using hω
  have hweights (j : J) : ∃ w : Weights ι,
      Admissible (familyVectors (fun i => ball (q i) (2*mesh)) (layerFamily o (s j)) :
        Set (Weights ι)) w ∧
      (∀ i, dist (q i) o < s j/2 ∨ 3*s j < dist (q i) o → w i = 0) ∧ ‖w‖^2 ≤ E*B := by
    obtain ⟨w,hw,hws,hwE⟩ := htrans q (ξ j) (h j) o mesh (s j) d hm (hs j) (hms j)
      hd (hscale j) hq hcover (hξ j) (hexp j) (ω j) (hωadm j)
    exact ⟨w,hw,hws,hwE.trans (mul_le_mul_of_nonneg_left (hωE j) hE)⟩
  choose w hw hws hwE using hweights
  exact annulus_modulus_serial q o mesh r R s hs hi ho hdisj w hw hws hwE
end
end CannonUniformization
namespace CannonUniformization
open Set Metric Filter Topology unitInterval CannonDuality CannonCells CannonCharts
noncomputable section
lemma inverse_power_ratio {a : ℝ} (ha : 0 < a) {k m : ℕ} (hkm : k ≤ m) :
    (a^m)⁻¹/(a^k)⁻¹ = (a^(m-k))⁻¹ := by
  have he : a^m=a^(m-k)*a^k := by rw [← pow_add,Nat.sub_add_cancel hkm]
  rw [he,mul_inv]
  field_simp
lemma inverse_power_antitone {a : ℝ} (ha : 1 < a) {k m : ℕ} (hkm : k ≤ m) :
    (a^m)⁻¹ ≤ (a^k)⁻¹ := by
  exact inv_le_inv₀ (pow_pos (zero_lt_one.trans ha) _) (pow_pos (zero_lt_one.trans ha) _)
    |>.mpr (pow_le_pow_right₀ ha.le hkm)
lemma spaced_inverse_powers {a : ℝ} (ha : 1 < a) (ℓ k₀ : ℕ) (hℓ : 8 ≤ a^ℓ)
    {j k : ℕ} (hjk : j < k) :
    3*(a^(k₀+ℓ*k))⁻¹ < (a^(k₀+ℓ*j))⁻¹/2 := by
  have hp : 0 < (a^(k₀+ℓ*j))⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _)
  have hs : (a^(k₀+ℓ*k))⁻¹ ≤ (a^(k₀+ℓ*j+ℓ))⁻¹ :=
    inverse_power_antitone ha (by
      have hh := Nat.add_le_add_left (Nat.mul_le_mul_left ℓ (Nat.succ_le_of_lt hjk)) k₀
      simpa only [Nat.mul_succ,Nat.add_assoc] using hh)
  have he : (a^(k₀+ℓ*j+ℓ))⁻¹=(a^(k₀+ℓ*j))⁻¹*(a^ℓ)⁻¹ := by rw [pow_add,mul_inv]
  have hi : (a^ℓ)⁻¹ ≤ (8:ℝ)⁻¹ := (inv_le_inv₀ (pow_pos (zero_lt_one.trans ha) ℓ) (by norm_num : (0:ℝ) < 8)).mpr hℓ
  rw [he] at hs
  have hh := hs.trans (mul_le_mul_of_nonneg_left hi hp.le)
  norm_num at hh
  linarith
variable {X : Type*} [MetricSpace X] [PathConnectedSpace X]
theorem annular_modulus_decay (Q : ℕ) (CP L a : ℝ)
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q CP) (hCP : 0 ≤ CP)
    (hL : 1 ≤ L) (ha : 1 < a)
    (hsim : ∀ o : X, ∀ s : ℝ, 0 < s → s ≤ diam (univ : Set X) →
      ∃ f : X ≃ₜ X, ∀ x ∈ ball o s, ∀ y ∈ ball o s,
        dist (f x) (f y)*s ≤ L*dist x y ∧ dist x y ≤ L*dist (f x) (f y)*s)
    (ι : ℕ → Type*) [∀ m, Fintype (ι m)] (p : ∀ m, ι m → X)
    (hpsep : ∀ m i j, i ≠ j → (a^m)⁻¹ ≤ dist (p m i) (p m j))
    (hpnet : ∀ m x, ∃ i, dist (p m i) x ≤ (a^m)⁻¹)
    (d B : ℝ) (hd : 0 < d) (hdiam : d < diam (univ : Set X)) (hdL : d ≤ 1/(4*L))
    (hB : ∀ m, modulus (fun i => ball (p m i) (2*(a^m)⁻¹)) (largeFamily d) ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ℓ k₀ n : ℕ, 8 ≤ a^ℓ →
      4*(a^k₀)⁻¹ ≤ diam (univ : Set X) →
      ∀ᶠ m : ℕ in atTop, ∀ o : X,
        modulus (fun i => ball (p m i) (2*(a^m)⁻¹))
          (annulusFamily o (a^(k₀+ℓ*n))⁻¹ (2*(a^k₀)⁻¹)) ≤ E*B/(n+1:ℝ) := by
  classical
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hap : 0 < a := zero_lt_one.trans ha
  have hc : 0 < 1/(4*L) := by positivity
  obtain ⟨E,hE,htrans⟩ := exists_annulus_transfer_constant Q CP L (1/(4*L)) hpack hCP hLp hc
  refine ⟨E,hE,?_⟩
  intro ℓ k₀ n hℓ hk₀
  let k (j : Fin (n+1)) := k₀+ℓ*j.val
  let s (j : Fin (n+1)) : ℝ := (a^(k j))⁻¹
  have hs (j : Fin (n+1)) : 0 < s j := inv_pos.mpr (pow_pos hap _)
  have hk (j : Fin (n+1)) : k j ≤ k₀+ℓ*n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left ℓ (Nat.le_of_lt_succ j.isLt)) k₀
  have hsmall (j : Fin (n+1)) : s j ≤ (a^k₀)⁻¹ := inverse_power_antitone ha (by dsimp [k]; omega)
  have hlim : Tendsto (fun m : ℕ => (a^m)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hap).le
      (inv_lt_one_of_one_lt₀ ha)
  have ht (j : Fin (n+1)) : ∀ᶠ m : ℕ in atTop,
      (a^m)⁻¹ ≤ s j/2 ∧ max (2+2*L) (max (1/(4*L)) 1)*((a^m)⁻¹/s j) ≤ 1 := by
    have h₁ := hlim.eventually (eventually_lt_nhds (show 0 < s j/2 by positivity))
    have h₂lim : Tendsto (fun m : ℕ => max (2+2*L) (max (1/(4*L)) 1)*((a^m)⁻¹/s j))
        atTop (𝓝 0) := by simpa using (hlim.div_const (s j)).const_mul (max (2+2*L) (max (1/(4*L)) 1))
    have h₂ := h₂lim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))
    exact (h₁.and h₂).mono (fun _ hh => ⟨hh.1.le,hh.2.le⟩)
  have htall : ∀ᶠ m : ℕ in atTop, ∀ j : Fin (n+1),
      (a^m)⁻¹ ≤ s j/2 ∧ max (2+2*L) (max (1/(4*L)) 1)*((a^m)⁻¹/s j) ≤ 1 :=
    Filter.eventually_all.mpr ht
  filter_upwards [htall,eventually_ge_atTop (k₀+ℓ*n)] with m hm hmge
  intro o
  have hexists (j : Fin (n+1)) : ∃ f : X ≃ₜ X, ∀ x y,
      dist x o ≤ 3*s j → dist y o ≤ 3*s j →
      (1/(4*L))/s j*dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ L/s j*dist x y := by
    obtain ⟨f,hf⟩ := hsim o (4*s j) (by positivity)
      ((mul_le_mul_of_nonneg_left (hsmall j) (by norm_num)).trans hk₀)
    refine ⟨f,?_⟩
    intro x y hx hy
    have hh := hf x (show x ∈ ball o (4*s j) by change dist x o < _; linarith [hs j])
      y (show y ∈ ball o (4*s j) by change dist y o < _; linarith [hs j])
    constructor
    · have hid : (1/(4*L))/s j*dist x y=dist x y/(L*(4*s j)) := by ring
      rw [hid,div_le_iff₀ (mul_pos hLp (by positivity))]
      nlinarith [hh.2]
    · rw [div_mul_eq_mul_div,le_div_iff₀ (hs j)]
      have hn := mul_nonneg (dist_nonneg (x:=f x) (y:=f y)) (hs j).le
      nlinarith [hh.1]
  choose f hf using hexists
  let β (j : Fin (n+1)) := ι (m-k j)
  let ξ (j : Fin (n+1)) : β j → X := p (m-k j)
  have hratio (j : Fin (n+1)) : (a^m)⁻¹/s j=(a^(m-k j))⁻¹ :=
    inverse_power_ratio hap ((hk j).trans hmge)
  have htarget (j : Fin (n+1)) : ∃ ω : Weights (β j),
      Admissible (familyVectors (fun i => ball (ξ j i) (2*((a^m)⁻¹/s j))) (largeFamily d) :
        Set (Weights (β j))) ω ∧ ‖ω‖^2 ≤ B := by
    obtain ⟨_,ω,hω,hωE⟩ := modulus_minimum
      (fun i => ball (p (m-k j) i) (2*(a^(m-k j))⁻¹)) (by
        intro x
        obtain ⟨i,hi⟩ := hpnet (m-k j) x
        refine ⟨i,?_⟩
        change dist x (p (m-k j) i) < _
        rw [dist_comm]
        have hh : 0 < (a^(m-k j))⁻¹ := by positivity
        linarith) (largeFamily_nonempty hd hdiam)
          (fun A hA => by obtain ⟨p,_,rfl,_⟩ := hA; exact range_nonempty p)
    refine ⟨ω,?_,hωE.le.trans (hB (m-k j))⟩
    simpa only [ξ,hratio] using hω
  have hres := htrans β (p m) ξ f o (a^m)⁻¹ (a^(k₀+ℓ*n))⁻¹ (2*(a^k₀)⁻¹) d B s
    (by positivity) hs (fun j => (hm j).1) hdL (fun j => (hm j).2) (hpsep m) (hpnet m)
    (fun j i l hil => by rw [hratio]; exact hpsep _ i l hil) hf
    (fun j => inverse_power_antitone ha (hk j))
    (fun j => mul_le_mul_of_nonneg_left (hsmall j) (by norm_num))
    (fun j l hjl => by
      rcases lt_or_gt_of_ne (show j.val ≠ l.val from fun he => hjl (Fin.ext he)) with hh | hh
      · exact Or.inr (spaced_inverse_powers ha ℓ k₀ hℓ hh)
      · exact Or.inl (spaced_inverse_powers ha ℓ k₀ hℓ hh)) htarget
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hres
end
end CannonUniformization
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ModulusFamilyMono ===
section
section
section
section
namespace CannonCells
open Set CannonDuality
noncomputable section
variable {X ι : Type*} [Fintype ι]
lemma modulus_family_mono (C : ι → Set X) (hC : ∀ x, ∃ i, x ∈ C i)
    {F H : Set (Set X)} (hFH : F ⊆ H) (hH : ∀ A ∈ H, A.Nonempty) :
    modulus C F ≤ modulus C H := by
  classical
  let w : Weights ι := WithLp.toLp 2 (fun _ => (1:ℝ))
  have hw : Admissible (familyVectors C H : Set (Weights ι)) w := by
    rw [admissible_iff]
    refine ⟨fun _ => zero_le_one,?_⟩
    intro A hA
    obtain ⟨x,hx⟩ := hH A hA
    obtain ⟨i,hi⟩ := hC x
    have hm : i ∈ indices C A := (mem_indices C A i).mpr ⟨x,hx,hi⟩
    exact Finset.single_le_sum (fun _ _ => zero_le_one) hm
  unfold modulus Modulus
  apply csInf_le_csInf
  · refine ⟨0,?_⟩
    rintro e ⟨z,_,rfl⟩
    exact sq_nonneg _
  · exact ⟨‖w‖^2,w,hw,rfl⟩
  · rintro e ⟨z,hz,rfl⟩
    refine ⟨z,?_,rfl⟩
    rw [admissible_iff] at hz ⊢
    exact ⟨hz.1,fun A hA => hz.2 A (hFH hA)⟩
end
end CannonCells
namespace CannonUniformization
open Set Metric Filter Topology unitInterval CannonDuality CannonCells CannonCharts
noncomputable section
variable {X : Type*} [MetricSpace X] [PathConnectedSpace X]
theorem annular_modulus_smallness (Q : ℕ) (CP L a : ℝ)
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q CP) (hCP : 0 ≤ CP)
    (hL : 1 ≤ L) (ha : 1 < a) (hdiam1 : diam (univ : Set X) ≤ 1)
    (hsim : ∀ o : X, ∀ s : ℝ, 0 < s → s ≤ diam (univ : Set X) →
      ∃ f : X ≃ₜ X, ∀ x ∈ ball o s, ∀ y ∈ ball o s,
        dist (f x) (f y)*s ≤ L*dist x y ∧ dist x y ≤ L*dist (f x) (f y)*s)
    (ι : ℕ → Type*) [∀ m, Fintype (ι m)] (p : ∀ m, ι m → X)
    (hpsep : ∀ m i j, i ≠ j → (a^m)⁻¹ ≤ dist (p m i) (p m j))
    (hpnet : ∀ m x, ∃ i, dist (p m i) x ≤ (a^m)⁻¹)
    (d B : ℝ) (hd : 0 < d) (hdiam : d < diam (univ : Set X)) (hdL : d ≤ 1/(4*L))
    (hB : ∀ m, modulus (fun i => ball (p m i) (2*(a^m)⁻¹)) (largeFamily d) ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ ratio : ℝ, 1 < ratio ∧ ∀ R : ℝ,
      0 < R → R ≤ diam (univ : Set X) → ∀ᶠ m : ℕ in atTop, ∀ o : X,
        modulus (fun i => ball (p m i) (2*(a^m)⁻¹)) (annulusFamily o (R/ratio) R) < ε := by
  classical
  obtain ⟨E,hE,hdecay⟩ := annular_modulus_decay Q CP L a hpack hCP hL ha hsim
    ι p hpsep hpnet d B hd hdiam hdL hB
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (E*B/ε)
  have hnε : E*B/(n+1:ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < n+1)]
    have hh := (div_lt_iff₀ hε).mp hn
    nlinarith
  obtain ⟨ℓ,hℓ⟩ := pow_unbounded_of_one_lt (8:ℝ) ha
  let ratio := 8*a*a^(ℓ*n)
  have hap : 0 < a := zero_lt_one.trans ha
  have hpow : 1 ≤ a^(ℓ*n) := one_le_pow₀ ha.le
  have hratio : 1 < ratio := by dsimp [ratio]; nlinarith
  refine ⟨ratio,hratio,?_⟩
  intro R hR hRdia
  obtain ⟨k₀,hklo,hkhi⟩ := CannonNet.exists_scale_below ha
    (show 0 < R/4 by positivity) (show R/4 ≤ 1 by linarith [hRdia.trans hdiam1])
  have hk₀ : 4*(a^k₀)⁻¹ ≤ diam (univ : Set X) := by linarith
  have hr : R/ratio ≤ (a^(k₀+ℓ*n))⁻¹ := by
    rw [pow_add,mul_inv]
    have h₁ : R/(8*a) ≤ (a^k₀)⁻¹ := by
      have hid : R/4/a=R/(4*a) := by ring
      rw [hid] at hklo
      have hh : R/(8*a) ≤ R/(4*a) := div_le_div_of_nonneg_left hR.le (by positivity) (by nlinarith)
      exact hh.trans hklo.le
    have hh := mul_le_mul_of_nonneg_right h₁ (inv_nonneg.mpr (pow_nonneg hap.le (ℓ*n)))
    calc
      R/ratio = (R/(8*a))*(a^(ℓ*n))⁻¹ := by dsimp [ratio]; ring
      _ ≤ (a^k₀)⁻¹*(a^(ℓ*n))⁻¹ := hh
  have ht := hdecay ℓ k₀ n hℓ.le hk₀
  filter_upwards [ht] with m hm
  intro o
  have hmono : modulus (fun i => ball (p m i) (2*(a^m)⁻¹)) (annulusFamily o (R/ratio) R) ≤
      modulus (fun i => ball (p m i) (2*(a^m)⁻¹))
        (annulusFamily o (a^(k₀+ℓ*n))⁻¹ (2*(a^k₀)⁻¹)) := by
    apply modulus_family_mono _ ?_ ?_ ?_
    · intro x
      obtain ⟨i,hi⟩ := hpnet m x
      refine ⟨i,?_⟩
      change dist x (p m i) < _
      rw [dist_comm]
      have hh : 0 < (a^m)⁻¹ := inv_pos.mpr (pow_pos hap _)
      linarith
    · rintro A ⟨u,v,p,rfl,hu,hv⟩
      exact ⟨u,v,p,rfl,hu.trans hr,(show 2*(a^k₀)⁻¹ ≤ R by linarith).trans hv⟩
    · rintro A ⟨u,v,p,rfl,_,_⟩
      exact range_nonempty p
  exact (hmono.trans (hm o)).trans_lt hnε
end
end CannonUniformization
end
namespace CannonRelease
open CannonGraph CannonVisual CannonGeometry CannonNet CannonCells CannonCharts
open Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_annular_modulus_smallness (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    let a := Real.exp (2*visualExponent δ)
    ∃ T : ℕ → Finset (Boundary D),
      (∀ n, (∀ x ∈ T n, ∀ y ∈ T n, x ≠ y → (a^n)⁻¹ ≤ dist x y) ∧
        (∀ x, ∃ y ∈ T n, dist y x ≤ (a^n)⁻¹)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ ratio : ℝ, 1 < ratio ∧ ∀ R : ℝ,
        0 < R → R ≤ diam (univ : Set (Boundary D)) →
        ∀ᶠ m : ℕ in atTop, ∀ o : Boundary D,
          modulus (fun i : T m => ball i.val (2*(a^m)⁻¹))
            (CannonUniformization.annulusFamily o (R/ratio) R) < ε := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : PathConnectedSpace SphereTwo := CannonCharts.sphere_pathConnected
  let _ : PathConnectedSpace (Boundary D) :=
    φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  dsimp only
  let a := Real.exp (2*visualExponent δ)
  let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  have hLE : 0 < LE := by dsimp [LE]; positivity
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  obtain ⟨T,hT⟩ := exists_net_sequence (X:=Boundary D) ha
  obtain ⟨L,hL,hsim⟩ := boundary_approx_self_similar D hδ
  obtain ⟨Q,CP,hQ,hCP,hpack⟩ := relative_polynomial_packing D hδ
  have hdia1 : diam (univ : Set (Boundary D)) ≤ 1 :=
    diam_le_of_forall_dist_le zero_le_one (fun x _ y _ => boundaryDist_le_one D hδ x y)
  have hdia : 0 < diam (univ : Set (Boundary D)) := by
    apply diam_pos ?_ (isCompact_univ.isBounded)
    let v : SphereTwo := ⟨EuclideanSpace.single 0 1,by simp⟩
    let w : SphereTwo := ⟨EuclideanSpace.single 0 (-1),by simp⟩
    refine ⟨φ.symm v,mem_univ _,φ.symm w,mem_univ _,?_⟩
    intro hh
    have he := congrArg (fun z : SphereTwo => z.val 0) (φ.symm.injective hh)
    norm_num [v,w] at he
  let d := min (diam (univ : Set (Boundary D))/2) (min (1/(LE*3^2)) (1/(4*L)))
  have hd : 0 < d := by dsimp [d]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hddia : d < diam (univ : Set (Boundary D)) :=
    (min_le_left _ _).trans_lt (by linarith)
  have hdLE : d ≤ 1/(LE*3^2) := (min_le_right _ _).trans (min_le_left _ _)
  have hdL : d ≤ 1/(4*L) := (min_le_right _ _).trans (min_le_right _ _)
  have hsep (n : ℕ) (i j : T n) (hij : i ≠ j) : (a^n)⁻¹ ≤ dist i.val j.val :=
    (hT n).1 i.val i.property j.val j.property (fun hh => hij (Subtype.ext hh))
  have hnet (n : ℕ) (x : Boundary D) : ∃ i : T n, dist i.val x ≤ (a^n)⁻¹ := by
    obtain ⟨y,hy,hh⟩ := (hT n).2 x
    exact ⟨⟨y,hy⟩,hh⟩
  obtain ⟨B,hB⟩ := boundary_modulus_bounded D hδ φ d hd hddia hdLE
    (fun n => ↥(T n)) (fun n i => i.val) hsep hnet
  exact ⟨T,hT,CannonUniformization.annular_modulus_smallness Q CP L a hpack hCP.le hL ha
    hdia1 hsim (fun n => ↥(T n)) (fun n i => i.val) hsep hnet d B hd hddia hdL hB⟩
end CannonRelease
end
end
end


-- === MOD: OAI.Geometry.Cannon.Uniformization.EventualRelativeShrink ===
section
section
section
section
section
section
noncomputable section
namespace CannonRealization
open Set Filter Topology Metric
variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
  [MetricSpace Y] [CompactSpace Y]
public def EventualRelativeShrink (F : ℕ → C(X,Y)) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ τ : ℝ, 0<τ ∧ ∀ R : ℝ, 0<R →
    ∀ᶠ n : ℕ in atTop, ∀ x a b : X,
      dist x a ≤ τ*R → R ≤ dist x b →
        dist (F n x) (F n a) ≤ ε*dist (F n x) (F n b)
public def RelativeShrink (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ τ : ℝ, 0<τ ∧ ∀ x a b : X,
    dist x a ≤ τ*dist x b →
      dist (f x) (f a) ≤ ε*dist (f x) (f b)
omit [CompactSpace X] in
lemma EventualRelativeShrink.equicontinuous {F : ℕ → C(X,Y)}
    (hF : EventualRelativeShrink F) {p q : X} (hpq : p≠q) :
    Equicontinuous (fun n x => F n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let B := diam (univ : Set Y)+1
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨τ,hτ,hτF⟩ := hF (ε/(2*B)) (by positivity)
  let R := dist p q/2
  have hR : 0<R := half_pos (dist_pos.mpr hpq)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hτF R hR)
  have hb : ∃ b : X, R≤dist x b := by
    by_cases hp : R≤dist x p
    · exact ⟨p,hp⟩
    · refine ⟨q,?_⟩
      have hh := dist_triangle p x q
      rw [dist_comm p x] at hh
      dsimp [R] at *
      linarith
  obtain ⟨b,hb⟩ := hb
  have hfinite : ∀ᶠ a in 𝓝 x, ∀ n ∈ Finset.range N, dist (F n x) (F n a)<ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    simpa only [mem_ball,dist_comm] using
      (F n).continuous.continuousAt.eventually (ball_mem_nhds (F n x) hε)
  filter_upwards [hfinite,ball_mem_nhds x (mul_pos hτ hR)] with a ha hnear n
  by_cases hn : n<N
  · exact ha n (by simpa using hn)
  · have hsmall : dist x a≤τ*R := by simpa only [mem_ball,dist_comm] using (mem_ball.mp hnear).le
    have hh := hN n (le_of_not_gt hn) x a b hsmall hb
    have hdist : dist (F n x) (F n b)≤B :=
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans (by dsimp [B]; linarith)
    have hh' := mul_le_mul_of_nonneg_left hdist (show 0≤ε/(2*B) by positivity)
    have he : (ε/(2*B))*B=ε/2 := by field_simp
    rw [he] at hh'
    exact (hh.trans hh').trans_lt (half_lt_self hε)
lemma compact_map_subsequence (F : ℕ → C(X,Y))
    (heq : Equicontinuous (fun n x => F n x)) :
    ∃ f : C(X,Y), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 f) := by
  classical
  have : T2Space (UniformOnFun X Y {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(X,Y) => (g : X → Y)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
    · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      have hindex : ∀ g : range F, ∃ n, F n=g.val := fun g => g.property
      choose index hindex using hindex
      have heq' := heq.comp index
      have heq'' : Equicontinuous (fun g : range F => (g.val : X → Y)) := by
        convert heq' using 1
        funext g x
        exact congrArg (fun h : C(X,Y) => h x) (hindex g).symm
      exact heq''.equicontinuousOn K
    · intro K _ x _
      exact ⟨univ,isCompact_univ,subset_univ _⟩
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨f,φ,hφ,ht⟩
omit [CompactSpace X] [CompactSpace Y] in
lemma EventualRelativeShrink.limit {F : ℕ → C(X,Y)} (hF : EventualRelativeShrink F)
    {f : C(X,Y)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ht : Tendsto (F ∘ φ) atTop (𝓝 f)) : RelativeShrink f := by
  intro ε hε
  obtain ⟨τ,hτ,hbound⟩ := hF ε hε
  refine ⟨τ,hτ,?_⟩
  intro x a b hdist
  by_cases hb : x=b
  · subst b
    have ha : x=a := dist_le_zero.mp (by simpa using hdist)
    simp [←ha]
  · have heval (z : X) : Tendsto (fun n => F (φ n) z) atTop (𝓝 (f z)) :=
      (continuous_eval_const z).tendsto f |>.comp ht
    apply le_of_tendsto_of_tendsto ((heval x).dist (heval a))
      (((heval x).dist (heval b)).const_mul ε)
    exact (hφ.tendsto_atTop.eventually (hbound (dist x b) (dist_pos.mpr hb))).mono
      (fun n hn => hn x a b hdist le_rfl)
omit [CompactSpace X] [CompactSpace Y] in
theorem RelativeShrink.injective [PreconnectedSpace X] {f : C(X,Y)}
    (hf : RelativeShrink f) {p q : X} (hpq : f p≠f q) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  let S : Set X := {z | f z=f x}
  have hxS : x∈S := rfl
  have hyS : y∈S := hxy.symm
  have hSc : IsClosed S := isClosed_eq f.continuous continuous_const
  obtain ⟨τ,hτ,hbound⟩ := hf 1 zero_lt_one
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hw : ∃ w : X, w∈S ∧ z≠w := by
      by_cases hzx : z=x
      · exact ⟨y,hyS,by simpa [hzx] using hne⟩
      · exact ⟨x,hxS,hzx⟩
    obtain ⟨w,hw,hzw⟩ := hw
    apply mem_of_superset (ball_mem_nhds z (mul_pos hτ (dist_pos.mpr hzw)))
    intro a ha
    have hh := hbound z a w (by simpa only [mem_ball,dist_comm] using (mem_ball.mp ha).le)
    have hzw' : f z=f w := hz.trans hw.symm
    rw [hzw',dist_self,mul_zero] at hh
    have he : f w=f a := dist_le_zero.mp hh
    exact he.symm.trans hw
  have hSu : S=univ := IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨x,hxS⟩
  have hp : p∈S := hSu ▸ mem_univ p
  have hq : q∈S := hSu ▸ mem_univ q
  exact hpq (hp.trans hq.symm)
omit [CompactSpace Y] in
lemma surjective_limit {F : ℕ → C(X,Y)} (hF : ∀ n, Function.Surjective (F n))
    {f : C(X,Y)} {φ : ℕ → ℕ} (ht : Tendsto (F ∘ φ) atTop (𝓝 f)) :
    Function.Surjective f := by
  intro y
  choose x hx using fun n => hF (φ n) y
  obtain ⟨z,_,ψ,hψ,hz⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (x n))
  have ht' := ht.comp hψ.tendsto_atTop
  have he := continuous_eval.tendsto (f,z) |>.comp (ht'.prodMk_nhds hz)
  have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 (f z)) := by
    simpa only [Function.comp_def,hx] using he
  exact ⟨z,tendsto_nhds_unique hy tendsto_const_nhds⟩
theorem realization_homeomorph_limit [PreconnectedSpace X]
    (F : ℕ → C(X,Y)) (hsurj : ∀ n, Function.Surjective (F n))
    (hshrink : EventualRelativeShrink F)
    {p q : X} {u v : Y} (huv : u≠v)
    (hp : ∀ n, F n p=u) (hq : ∀ n, F n q=v) :
    ∃ f : X ≃ₜ Y, RelativeShrink f ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 (⟨f,f.continuous⟩ : C(X,Y))) := by
  have hpq : p≠q := fun h => huv ((hp 0).symm.trans ((congrArg (F 0) h).trans (hq 0)))
  obtain ⟨f,φ,hφ,ht⟩ := compact_map_subsequence F (hshrink.equicontinuous hpq)
  have hf := hshrink.limit hφ ht
  have hfp : f p=u := by
    have he := (continuous_eval_const p).tendsto f |>.comp ht
    have he' : Tendsto (fun _ : ℕ => u) atTop (𝓝 (f p)) := by simpa [Function.comp_def,hp] using he
    exact tendsto_nhds_unique he' tendsto_const_nhds
  have hfq : f q=v := by
    have he := (continuous_eval_const q).tendsto f |>.comp ht
    have he' : Tendsto (fun _ : ℕ => v) atTop (𝓝 (f q)) := by simpa [Function.comp_def,hq] using he
    exact tendsto_nhds_unique he' tendsto_const_nhds
  have hn : f p≠f q := by rwa [hfp,hfq]
  let H := (Equiv.ofBijective f ⟨hf.injective hn,surjective_limit hsurj ht⟩).toHomeomorphOfContinuousClosed
    f.continuous f.continuous.isClosedMap
  exact ⟨H,hf,φ,hφ,ht⟩
end CannonRealization
end
end
section
noncomputable section
open Set Metric
namespace CannonRealization
open Set Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
public def WeakQS (f : X → Y) (H : ℝ) : Prop :=
  ∀ x a b, dist x a ≤ dist x b → dist (f x) (f a) ≤ H*dist (f x) (f b)
lemma radial_point [PreconnectedSpace Y] (u v : Y) {r : ℝ}
    (hr : 0≤r) (hrv : r≤dist u v) : ∃ w : Y, dist u w=r := by
  have hh := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ v)
    ((continuous_const.dist continuous_id).continuousOn : ContinuousOn (fun w : Y => dist u w) univ)
  obtain ⟨w,_,hw⟩ := hh (by simpa only [id_eq,dist_self,mem_Icc] using And.intro hr hrv)
  exact ⟨w,hw⟩
theorem inverse_weakQS_ratio_bound [PreconnectedSpace Y]
    (f : X ≃ₜ Y) {Q : ℕ} {C H : ℝ}
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C)
    (hdiam : ∀ x y : X, dist x y≤1) (hH : 1≤H)
    (hf : WeakQS f.symm H) {t : ℝ} (ht : 1≤t) :
    ∃ K : ℝ, 0<K ∧ ∀ x a b : X, dist x a≤t*dist x b →
      dist (f x) (f a)≤K*dist (f x) (f b) := by
  classical
  have hHp : 0<H := zero_lt_one.trans_le hH
  have htp : 0<t := zero_lt_one.trans_le ht
  obtain ⟨N,hN⟩ := exists_nat_ge (C*(H^3*t)^Q)
  refine ⟨(2:ℝ)^N,pow_pos (by norm_num) _,?_⟩
  intro x a b hab
  by_cases hxb : x=b
  · subst b
    have hxa : x=a := dist_le_zero.mp (by simpa only [dist_self,mul_zero] using hab)
    simp [←hxa]
  have hR : 0<dist x b := dist_pos.mpr hxb
  have hB : 0<dist (f x) (f b) := dist_pos.mpr (fun hh => hxb (f.injective hh))
  by_contra hn
  have hlarge : (2:ℝ)^N*dist (f x) (f b) ≤ dist (f x) (f a) := (lt_of_not_ge hn).le
  have hpoints (i : Fin (N+1)) : ∃ z : Y, dist (f x) z=(2:ℝ)^i.val*dist (f x) (f b) := by
    apply radial_point (f x) (f a) (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (Nat.le_of_lt_succ i.isLt)) hB.le).trans hlarge
  choose z hz using hpoints
  let p (i : Fin (N+1)) : X := f.symm (z i)
  let R := dist x b
  let r := min (H*t*R) 1
  let s := R/H^2
  have hs : 0<s := div_pos hR (sq_pos_of_pos hHp)
  have hH2 : 1≤H^2 := one_le_pow₀ hH
  have hsR : s≤R := by
    apply (div_le_iff₀ (sq_pos_of_pos hHp)).mpr
    exact le_mul_of_one_le_right hR.le hH2
  have hRHt : R≤H*t*R := by
    exact le_mul_of_one_le_left hR.le (one_le_mul_of_one_le_of_one_le hH ht)
  have hsr : s≤r := le_min (hsR.trans hRHt) (hsR.trans (hdiam x b))
  have hball (i : Fin (N+1)) : dist x (p i)≤r := by
    have htop : dist (f x) (z i)≤dist (f x) (f a) := by
      rw [hz]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
        (Nat.le_of_lt_succ i.isLt)) hB.le).trans hlarge
    have hh := hf (f x) (z i) (f a) htop
    simp only [f.symm_apply_apply] at hh
    have hh' : dist x (p i)≤H*t*R := by
      exact hh.trans (by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left hab hHp.le])
    exact le_min hh' (hdiam x (p i))
  have hlower (i : Fin (N+1)) : R≤H*dist x (p i) := by
    have hh := hf (f x) (f b) (z i) (by
      rw [hz]
      exact le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num)))
    simpa only [f.symm_apply_apply] using hh
  have hsep_le (i j : Fin (N+1)) (hij : i.val<j.val) : s≤dist (p i) (p j) := by
    have hpow : 2*((2:ℝ)^i.val) ≤ (2:ℝ)^j.val := by
      rw [mul_comm,←pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
    have hzi : dist (z i) (f x)≤dist (z i) (z j) := by
      have hh := dist_triangle (f x) (z i) (z j)
      rw [hz i,hz j] at hh
      rw [dist_comm, hz i]
      nlinarith [mul_le_mul_of_nonneg_right hpow hB.le]
    have hh := hf (z i) (f x) (z j) hzi
    simp only [f.symm_apply_apply] at hh
    change dist (p i) x≤H*dist (p i) (p j) at hh
    rw [dist_comm (p i) x] at hh
    apply (div_le_iff₀ (sq_pos_of_pos hHp)).mpr
    have hl := hlower i
    nlinarith [mul_le_mul_of_nonneg_left hh hHp.le]
  have hsep (i j : Fin (N+1)) (hij : i≠j) : s≤dist (p i) (p j) := by
    rcases lt_or_gt_of_ne (fun hh => hij (Fin.ext hh)) with hh|hh
    · exact hsep_le i j hh
    · simpa only [dist_comm] using hsep_le j i hh
  have hh := CannonPacking.indexed_packing Q C hpack p Finset.univ x r s hs hsr
    (min_le_right _ _) (fun i _ => hball i) (fun i _ j _ hij => hsep i j hij)
  have hratio : r/s≤H^3*t := by
    apply (div_le_iff₀ hs).mpr
    have he : H^3*t*s=H*t*R := by dsimp [s]; field_simp
    rw [he]
    exact min_le_left _ _
  have htotal : (N+1:ℕ)≤C*(H^3*t)^Q := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hs.le.trans hsr) hs.le) hratio Q) hC)
  have hhN : (N:ℝ)+1≤C*(H^3*t)^Q := by exact_mod_cast htotal
  linarith
end CannonRealization
end
end
noncomputable section
namespace CannonRealization
open Set Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
theorem RelativeShrink.inverse_weakQS (f : X ≃ₜ Y) (hf : RelativeShrink f) :
    ∃ H : ℝ, 1≤H ∧ WeakQS f.symm H := by
  obtain ⟨τ,hτ,hbound⟩ := hf (1/2) (by norm_num)
  refine ⟨max 1 τ⁻¹,le_max_left _ _,?_⟩
  intro x a b hab
  by_cases ha : x=a
  · subst a
    simp only [dist_self]
    positivity
  have hA : 0<dist x a := dist_pos.mpr ha
  have hh : τ*dist (f.symm x) (f.symm a)≤dist (f.symm x) (f.symm b) := by
    by_contra! hn
    have hz := hbound (f.symm x) (f.symm b) (f.symm a) hn.le
    simp only [f.apply_symm_apply] at hz
    linarith
  have hh' : dist (f.symm x) (f.symm a)≤τ⁻¹*dist (f.symm x) (f.symm b) := by
    have hz := (le_div_iff₀ hτ).mpr (show dist (f.symm x) (f.symm a)*τ≤dist (f.symm x) (f.symm b) by nlinarith [hh])
    simpa only [div_eq_mul_inv,mul_comm] using hz
  exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
theorem RelativeShrink.forward_ratio_bounds [PreconnectedSpace Y]
    (f : X ≃ₜ Y) (hf : RelativeShrink f) {Q : ℕ} {C : ℝ}
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C)
    (hdiam : ∀ x y : X, dist x y≤1) :
    ∀ t : ℝ, 1≤t → ∃ K : ℝ, 0<K ∧ ∀ x a b : X,
      dist x a≤t*dist x b → dist (f x) (f a)≤K*dist (f x) (f b) := by
  obtain ⟨H,hH,hInv⟩ := hf.inverse_weakQS f
  intro t ht
  exact inverse_weakQS_ratio_bound f hpack hC hdiam hH hInv ht
theorem RelativeShrink.forward_weakQS [PreconnectedSpace Y]
    (f : X ≃ₜ Y) (hf : RelativeShrink f) {Q : ℕ} {C : ℝ}
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C)
    (hdiam : ∀ x y : X, dist x y≤1) :
    ∃ H : ℝ, 1≤H ∧ WeakQS f H := by
  obtain ⟨K,hK,hbound⟩ := hf.forward_ratio_bounds f hpack hC hdiam 1 le_rfl
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro x a b hab
  exact (hbound x a b (by simpa only [one_mul] using hab)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end CannonRealization
namespace CannonRealization
open Set Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
lemma small_scale_geometric [PreconnectedSpace X] {f : X → Y} {H τ : ℝ}
    (_hH : 0≤H) (hf : WeakQS f H) (hτ : 0<τ) (hτ1 : τ≤1)
    (hc : ∀ x a b, dist x a≤τ*dist x b →
      dist (f x) (f a)≤(1/2:ℝ)*dist (f x) (f b))
    (n : ℕ) (x a b : X) (ha : dist x a≤τ^n*dist x b) :
    dist (f x) (f a)≤H*(1/2:ℝ)^n*dist (f x) (f b) := by
  induction n generalizing a with
  | zero => simpa only [pow_zero,mul_one,one_mul] using hf x a b (by simpa using ha)
  | succ n ih =>
    obtain ⟨c,hcR⟩ := radial_point x b (show 0≤τ^n*dist x b by positivity)
      (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hτ.le hτ1))
    have hh := hc x a c (by rw [hcR]; simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using ha)
    have hh' := ih c hcR.le
    rw [pow_succ]
    nlinarith
lemma large_scale_geometric [PreconnectedSpace X] {f : X → Y} {K : ℝ}
    (hK : 0≤K)
    (hf : ∀ x a b, dist x a≤2*dist x b → dist (f x) (f a)≤K*dist (f x) (f b))
    (n : ℕ) (x a b : X) (ha : dist x a≤(2:ℝ)^n*dist x b) :
    dist (f x) (f a)≤K^(n+1)*dist (f x) (f b) := by
  induction n generalizing a with
  | zero =>
    simpa only [zero_add,pow_one] using hf x a b (by simp only [pow_zero,one_mul] at ha; nlinarith [dist_nonneg (x:=x) (y:=b)])
  | succ n ih =>
    obtain ⟨c,hc⟩ := radial_point x a (show 0≤dist x a/2 by positivity) (by nlinarith [dist_nonneg (x:=x) (y:=a)])
    have h1 := hf x a c (by rw [hc]; linarith)
    have h2 := ih c (by rw [hc]; rw [pow_succ] at ha; nlinarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    rw [pow_succ K (n+1)]
    nlinarith
theorem relative_small_power [PreconnectedSpace X] {f : X → Y} {H : ℝ}
    (hH : 0<H) (hf : WeakQS f H) (hshrink : RelativeShrink f) :
    ∃ α : ℝ, 0<α ∧ α≤1 ∧ ∀ t : ℝ, 0<t → t≤1 → ∀ x a b : X,
      dist x a≤t*dist x b →
      dist (f x) (f a)≤2*H*t^α*dist (f x) (f b) := by
  obtain ⟨τ,hτ,hc⟩ := hshrink (1/2) (by norm_num)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (lt_min hτ (by norm_num : (0:ℝ)<1)) (by norm_num : (1/2:ℝ)<1)
  have hk0 : k≠0 := by intro h; subst k; norm_num at hk
  have hkpos : 0<k := Nat.pos_of_ne_zero hk0
  let σ : ℝ := (1/2:ℝ)^k
  have hσ : 0<σ := pow_pos (by norm_num) _
  have hστ : σ≤τ := hk.le.trans (min_le_left _ _)
  have hσ1 : σ<1 := hk.trans_le (min_le_right _ _)
  have hak : 0<(k:ℝ) := by exact_mod_cast hkpos
  have ha : 0<(k:ℝ)⁻¹ := inv_pos.mpr hak
  refine ⟨(k:ℝ)⁻¹,ha,?_,?_⟩
  · apply inv_le_one_of_one_le₀
    exact_mod_cast hkpos
  · intro t ht ht1 x a b hab
    obtain ⟨n,hnlow,hnup⟩ := exists_nat_pow_near_of_lt_one ht ht1 hσ hσ1
    have hgeom := small_scale_geometric hH.le hf hσ hσ1.le (fun x a b hh =>
      hc x a b (hh.trans (mul_le_mul_of_nonneg_right hστ dist_nonneg))) n x a b
      (hab.trans (mul_le_mul_of_nonneg_right hnup dist_nonneg))
    have hid : σ^(k:ℝ)⁻¹=(1/2:ℝ) := Real.pow_rpow_inv_natCast (by norm_num) hk0
    have hp : (1/2:ℝ)^(n+1)≤t^(k:ℝ)⁻¹ := by
      have hh := Real.rpow_le_rpow (pow_nonneg hσ.le _) hnlow.le ha.le
      rw [←Real.rpow_pow_comm hσ.le,hid] at hh
      exact hh
    have hp' : (1/2:ℝ)^n≤2*t^(k:ℝ)⁻¹ := by rw [pow_succ] at hp; linarith
    exact hgeom.trans (by nlinarith [mul_le_mul_of_nonneg_left hp' (mul_nonneg hH.le (dist_nonneg (x:=f x) (y:=f b)))])
theorem relative_large_power [PreconnectedSpace X] {f : X → Y} {K : ℝ}
    (hK : 0<K)
    (hf : ∀ x a b, dist x a≤2*dist x b → dist (f x) (f a)≤K*dist (f x) (f b)) :
    ∃ β : ℕ, 0<β ∧ ∀ t : ℝ, 1≤t → ∀ x a b : X,
      dist x a≤t*dist x b →
      dist (f x) (f a)≤K^2*t^β*dist (f x) (f b) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max K 1) (by norm_num : (1:ℝ)<2)
  have hk0 : 0<k := by
    by_contra! h
    have hz : k=0 := Nat.eq_zero_of_le_zero h
    rw [hz,pow_zero] at hk
    exact (not_lt_of_ge (le_max_right K 1)) hk
  have hkK : K≤(2:ℝ)^k := (le_max_left _ _).trans hk.le
  refine ⟨k,hk0,?_⟩
  intro t ht x a b hab
  obtain ⟨n,hnlow,hnup⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ)<2)
  have hgeom := large_scale_geometric hK.le hf (n+1) x a b
    (hab.trans (mul_le_mul_of_nonneg_right hnup.le dist_nonneg))
  have hpow : K^n≤t^k := by
    calc
      _ ≤ ((2:ℝ)^k)^n := pow_le_pow_left₀ hK.le hkK _
      _ = ((2:ℝ)^n)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ t^k := pow_le_pow_left₀ (by positivity) hnlow _
  have hbound := mul_le_mul_of_nonneg_left hpow (sq_nonneg K)
  have he : K^(n+1+1)=K^2*K^n := by rw [show n+1+1=2+n by omega,pow_add]
  rw [he] at hgeom
  exact hgeom.trans (by nlinarith [mul_le_mul_of_nonneg_right hbound (dist_nonneg (x:=f x) (y:=f b))])
end CannonRealization
end
end
section
noncomputable section
namespace CannonDistortion
open Set
open scoped NNReal
public def maxIso {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f g : A ≃o B) : A ≃o B :=
  StrictMono.orderIsoOfSurjective (fun x => max (f x) (g x))
    (fun a b hab => max_lt_iff.mpr ⟨(f.strictMono hab).trans_le (le_max_left _ _),
      (g.strictMono hab).trans_le (le_max_right _ _)⟩) (by
    intro y
    rcases le_total (f.symm y) (g.symm y) with h|h
    · refine ⟨f.symm y,?_⟩
      change max (f (f.symm y)) (g (f.symm y))=y
      rw [f.apply_symm_apply]
      exact max_eq_left ((g.monotone h).trans_eq (g.apply_symm_apply y))
    · refine ⟨g.symm y,?_⟩
      change max (f (g.symm y)) (g (g.symm y))=y
      rw [g.apply_symm_apply]
      exact max_eq_right ((f.monotone h).trans_eq (f.apply_symm_apply y)))
@[simp] lemma maxIso_apply {A B : Type*} [LinearOrder A] [LinearOrder B]
    (f g : A ≃o B) (x : A) : maxIso f g x=max (f x) (g x) := rfl
public def powerGauge (α β t : ℝ) : ℝ := max (t^α) (t^β)
public def powerIso (C : ℝ≥0) (hC : 0<C) (α β : ℝ) (hα : 0<α) (hβ : 0<β) : ℝ≥0 ≃o ℝ≥0 :=
  (maxIso (NNReal.orderIsoRpow α hα) (NNReal.orderIsoRpow β hβ)).trans (OrderIso.mulLeft₀ C hC)
lemma powerIso_coe (C : ℝ≥0) (hC : 0<C) (α β : ℝ) (hα : 0<α) (hβ : 0<β) (t : ℝ≥0) :
    ((powerIso C hC α β hα hβ t : ℝ≥0) : ℝ)=(C:ℝ)*powerGauge α β t := by
  rfl
lemma powerGauge_nonneg {α β t : ℝ} (ht : 0 ≤ t) : 0 ≤ powerGauge α β t :=
  (Real.rpow_nonneg ht α).trans (le_max_left _ _)
lemma powerGauge_monotone {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : powerGauge α β s ≤ powerGauge α β t :=
  max_le_max (Real.rpow_le_rpow hs hst hα) (Real.rpow_le_rpow hs hst hβ)
theorem mixed_power_bound {α β r : ℝ} (_hα : 0<α) (_hβ : 0<β) (hab : α ≤ β) (hr : 0<r) :
    powerGauge α β (Real.sqrt r)*powerGauge α β (5*max r 1)  ≤
      (5:ℝ)^β*powerGauge (α/2) (3*β/2) r := by
  have hs : 0<Real.sqrt r := Real.sqrt_pos.mpr hr
  have hbig : 1 ≤ 5*max r 1 := by nlinarith [le_max_right r 1]
  have hgb : powerGauge α β (5*max r 1)=(5*max r 1)^β :=
    max_eq_right (Real.rpow_le_rpow_of_exponent_le hbig hab)
  rw [hgb]
  rcases le_total r 1 with hr1|h1r
  · have hs1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1
    have hgs : powerGauge α β (Real.sqrt r)=(Real.sqrt r)^α :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_ge hs hs1 hab)
    rw [hgs,max_eq_right hr1,mul_one]
    have he : (Real.sqrt r)^α=r^(α/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr.le]
      congr 1
      ring
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (by norm_num) β)
  · have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr h1r
    have hgs : powerGauge α β (Real.sqrt r)=(Real.sqrt r)^β :=
      max_eq_right (Real.rpow_le_rpow_of_exponent_le hs1 hab)
    rw [hgs,max_eq_left h1r,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hr.le]
    have he : (Real.sqrt r)^β*(5^β*r^β)=5^β*r^(3*β/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr.le]
      calc
        _ = 5^β*(r^((1/2:ℝ)*β)*r^β) := by ring
        _ = 5^β*r^((1/2:ℝ)*β+β) := by rw [Real.rpow_add hr]
        _ = _ := by congr 2; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg (by norm_num) β)
end CannonDistortion
end
end
namespace CannonRealization
open CannonDistortion Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
theorem RelativeShrink.power_control [PreconnectedSpace X] [PreconnectedSpace Y]
    (f : X ≃ₜ Y) (hf : RelativeShrink f) {Q : ℕ} {P : ℝ}
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q P) (hP : 0 ≤ P)
    (hdiam : ∀ x y : X, dist x y ≤ 1) :
    ∃ C α β : ℝ, 0<C ∧ 0<α ∧ α ≤ β ∧ 0<β ∧ ∀ t : ℝ, 0 ≤ t → ∀ x a b : X,
      dist x a ≤ t*dist x b →
      dist (f x) (f a) ≤ C*powerGauge α β t*dist (f x) (f b) := by
  obtain ⟨H,hH,hweak⟩ := hf.forward_weakQS f hpack hP hdiam
  have hHp : 0<H := zero_lt_one.trans_le hH
  obtain ⟨α,hα,hα1,hsmall⟩ := relative_small_power hHp hweak hf
  obtain ⟨K,hK,hKbound⟩ := hf.forward_ratio_bounds f hpack hP hdiam 2 (by norm_num)
  obtain ⟨β,hβ,hlarge⟩ := relative_large_power hK hKbound
  have hβ1 : (1:ℝ) ≤ (β:ℝ) := by exact_mod_cast hβ
  let C := max (2*H) (K^2)
  have hC : 0<C := (mul_pos (by norm_num) hHp).trans_le (le_max_left _ _)
  refine ⟨C,α,(β:ℝ),hC,hα,hα1.trans hβ1,zero_lt_one.trans_le hβ1,?_⟩
  intro t ht x a b hab
  by_cases ht0 : t=0
  · subst t
    have hxa : x=a := dist_le_zero.mp (by simpa only [zero_mul] using hab)
    rw [←hxa,dist_self]
    exact mul_nonneg (mul_nonneg hC.le (powerGauge_nonneg (by norm_num))) dist_nonneg
  have htp : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
  rcases le_total t 1 with ht1|h1t
  · have hh := hsmall t htp ht1 x a b hab
    apply hh.trans
    have hleft : 2*H*t^α ≤ C*powerGauge α (β:ℝ) t :=
      mul_le_mul (le_max_left _ _) (le_max_left _ _) (Real.rpow_nonneg ht _) hC.le
    exact mul_le_mul_of_nonneg_right hleft dist_nonneg
  · have hh := hlarge t h1t x a b hab
    apply hh.trans
    have hright : K^2*t^β ≤ C*powerGauge α (β:ℝ) t := by
      rw [←Real.rpow_natCast t β]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.rpow_nonneg ht _) hC.le
    exact mul_le_mul_of_nonneg_right hright dist_nonneg
end CannonRealization
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryEventualRelativeShrink ===
section
section
noncomputable section
namespace CannonRelease
open Set Metric Filter Topology CannonGraph CannonVisual CannonMobius CannonCells CannonUniformization
open CannonRealization
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_eventual_relative_shrink (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ F : ℕ → C(Boundary D,Sphere),(∀ n,Function.Surjective (F n)) ∧
      EventualRelativeShrink F := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨L,LI,σ,s,r₀,Z,hL,hLI,hσ,hσ1,hs,hr₀,hZ,V,hV,htests⟩ :=
    boundary_packing_relative_tests D hδ φ
  obtain ⟨T,hT,hmod⟩ := boundary_annular_modulus_smallness D hδ φ
  let α := Real.exp (2*visualExponent δ)
  have hα : 1<α := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  let mesh : ℕ → ℝ := fun n => (α^n)⁻¹
  have hmpos (n : ℕ) : 0 < mesh n := inv_pos.mpr (pow_pos (zero_lt_one.trans hα) _)
  have hmt : Tendsto mesh atTop (𝓝 0) := by
    simpa only [mesh,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr (zero_lt_one.trans hα)).le (inv_lt_one_of_one_lt₀ hα)
  have hmaps : ∀ n : ℕ, ∃ g : C(Boundary D,Sphere),Function.Surjective g ∧
      (mesh n ≤ r₀ → (∀ x y,g x=g y → dist x y ≤ 2*(L*mesh n)) ∧
      ∀ (o a b : Boundary D) (r R ε : ℝ),0<r → 0<R → R ≤ s →
        dist o a ≤ r → R ≤ dist o b → 0<dist (g o) (g b) → 0<ε →
        ε*dist (g o) (g b)<dist (g o) (g a) →
      V ε ≤ Z*modulus (fun i : T n =>ball i.val (2*mesh n)) (annulusFamily o (LI*r) (σ*R))) := by
    intro n
    by_cases hn : mesh n ≤ r₀
    · obtain ⟨g,hgs,hgf,hgc⟩ := htests (mesh n) (hmpos n) hn (T n) (hT n).1
        (fun x=>by obtain ⟨y,hy,hyx⟩ := (hT n).2 x; exact ⟨y,hy,by rwa [dist_comm]⟩)
      exact ⟨g,hgs,fun _=>⟨hgf,hgc⟩⟩
    · let g := φ.trans roundChart.symm
      exact ⟨⟨g,g.continuous⟩,g.surjective,fun h=>False.elim (hn h)⟩
  choose F hsurj hprops using hmaps
  refine ⟨F,hsurj,?_⟩
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hLIp : 0<LI := zero_lt_one.trans_le hLI
  have hdia1 : diam (univ : Set (Boundary D)) ≤ 1 :=
    diam_le_of_forall_dist_le zero_le_one (fun x _ y _=>boundaryDist_le_one D hδ x y)
  intro ε hε
  let tol := V ε/(Z+1)
  have htol : 0<tol := div_pos (hV ε hε) (by linarith)
  obtain ⟨ratio,hratio,hsmall⟩ := hmod tol htol
  have hratiop : 0<ratio := zero_lt_one.trans hratio
  let k := min 1 s
  have hk : 0<k := lt_min zero_lt_one hs
  let τ := σ*k/(ratio*LI)
  have hτ : 0<τ := div_pos (mul_pos hσ hk) (mul_pos hratiop hLIp)
  refine ⟨τ,hτ,?_⟩
  intro R hR
  by_cases hRD : R ≤ diam (univ : Set (Boundary D))
  · let S := min R s
    have hS : 0<S := lt_min hR hs
    have hSR : S ≤ R := min_le_left _ _
    have hSs : S ≤ s := min_le_right _ _
    have hR1 : R ≤ 1 := hRD.trans hdia1
    have hkR : k*R ≤ S := by
      apply le_min
      · exact mul_le_of_le_one_left hR.le (min_le_left _ _)
      · calc
          k*R ≤ s*R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
          _ ≤ s := mul_le_of_le_one_right hs.le hR1
    let outer := σ*S
    have hout : 0<outer := mul_pos hσ hS
    have houtR : outer ≤ R := (mul_le_of_le_one_left hS.le hσ1).trans hSR
    let r := (outer/ratio)/LI
    have hr : 0<r := div_pos (div_pos hout hratiop) hLIp
    have hrad : LI*r = outer/ratio := by dsimp [r]; field_simp
    have hnear : τ*R ≤ r := by
      calc
        τ*R = (σ*(k*R)/ratio)/LI := by dsimp [τ]; ring
        _ ≤ (σ*S/ratio)/LI := by gcongr
    have hgood : ∀ᶠ n : ℕ in atTop,mesh n ≤ r₀ :=
      (hmt.eventually (gt_mem_nhds hr₀)).mono (fun _ h=>h.le)
    have hfine : ∀ᶠ n : ℕ in atTop,mesh n < R/(2*L) :=
      hmt.eventually (gt_mem_nhds (div_pos hR (by positivity)))
    filter_upwards [hgood,hfine,hsmall outer hout (houtR.trans hRD)] with n hn hnf hnm
    intro o a b hoa hob
    have hden : 0<dist (F n o) (F n b) := by
      apply dist_pos.mpr
      intro heq
      have hf := (hprops n hn).1 o b heq
      have hm := (lt_div_iff₀ (show 0<2*L by positivity)).mp hnf
      nlinarith
    by_contra hfail
    have hcost := (hprops n hn).2 o a b r S ε hr hS hSs (hoa.trans hnear) (hSR.trans hob)
      hden hε (lt_of_not_ge hfail)
    rw [hrad] at hcost
    have hbound := mul_le_mul_of_nonneg_left (hnm o).le hZ
    have hid : tol*(Z+1)=V ε := by dsimp [tol]; field_simp
    nlinarith
  · filter_upwards [] with n o a b hoa hob
    exact False.elim (hRD (hob.trans (dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ _) (mem_univ _))))
end CannonRelease
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.Distinct ===
section
section
section
section
section
noncomputable section
namespace CannonQM
open Metric
open scoped NNReal
public def Distinct {X : Type*} (x y z w : X) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w
lemma Distinct.map {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    {x y z w : X} (h : Distinct x y z w) : Distinct (f x) (f y) (f z) (f w) := by
  rcases h with ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩
  exact ⟨fun h => hxy (hf h),fun h => hxz (hf h),fun h => hxw (hf h),
    fun h => hyz (hf h),fun h => hyw (hf h),fun h => hzw (hf h)⟩
lemma Distinct.flip {X : Type*} {x y z w : X} (h : Distinct x y z w) : Distinct x w z y := by
  rcases h with ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩
  exact ⟨hxw,hxz,hxy,hzw.symm,hyw.symm,hyz.symm⟩
lemma nndist_pos {X : Type*} [MetricSpace X] {x y : X} : 0 < nndist x y ↔ x ≠ y := by
  rw [pos_iff_ne_zero,ne_eq,nndist_eq_zero]
public def crossRatio {X : Type*} [MetricSpace X] (x y z w : X) : ℝ≥0 :=
  nndist x y * nndist z w / (nndist x w * nndist y z)
lemma crossRatio_pos {X : Type*} [MetricSpace X] {x y z w : X}
    (h : Distinct x y z w) : 0 < crossRatio x y z w := by
  exact div_pos (mul_pos (nndist_pos.mpr h.1) (nndist_pos.mpr h.2.2.2.2.2))
    (mul_pos (nndist_pos.mpr h.2.2.1) (nndist_pos.mpr h.2.2.2.1))
lemma crossRatio_flip {X : Type*} [MetricSpace X] (x y z w : X) :
    crossRatio x w z y = (crossRatio x y z w)⁻¹ := by
  simp only [crossRatio,inv_div,nndist_comm z y,nndist_comm w z]
public abbrev Distortion := ℝ≥0 ≃o ℝ≥0
lemma distortion_zero (η : Distortion) : η 0 = 0 := η.map_bot
public def reciprocal (η : Distortion) : Distortion where
  toFun t := (η t⁻¹)⁻¹
  invFun t := (η.symm t⁻¹)⁻¹
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' := by
    intro x y
    change (η x⁻¹)⁻¹ ≤ (η y⁻¹)⁻¹ ↔ x ≤ y
    by_cases hx : x=0
    · subst x
      simp only [inv_zero,distortion_zero,zero_le]
    by_cases hy : y=0
    · subst y
      have hη : η x⁻¹ ≠ 0 := by
        rw [← distortion_zero η]
        exact fun hh => hx (inv_eq_zero.mp (η.injective hh))
      simp only [inv_zero,distortion_zero,le_zero_iff,inv_eq_zero]
      exact ⟨fun hh => (hη hh).elim,fun hh => (hx hh).elim⟩
    have hxpos : 0 < x := pos_iff_ne_zero.mpr hx
    have hypos : 0 < y := pos_iff_ne_zero.mpr hy
    have hηx : 0 < η x⁻¹ := by simpa only [distortion_zero] using η.strictMono (inv_pos.mpr hxpos)
    have hηy : 0 < η y⁻¹ := by simpa only [distortion_zero] using η.strictMono (inv_pos.mpr hypos)
    rw [inv_le_inv₀ hηx hηy,η.le_iff_le,inv_le_inv₀ hypos hxpos]
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
public def Controlled (f : X → Y) (η : Distortion) : Prop :=
  ∀ x y z w, Distinct x y z w →
    crossRatio (f x) (f y) (f z) (f w) ≤ η (crossRatio x y z w)
public def QuasiMobius (f : X → Y) : Prop := ∃ η : Distortion, Controlled f η
lemma Controlled.comp {f : X → Y} {g : Y → Z} {η θ : Distortion}
    (hg : Controlled g θ) (hf : Controlled f η) (hinj : Function.Injective f) :
    Controlled (g ∘ f) (η.trans θ) := by
  intro x y z w hh
  exact (hg _ _ _ _ (hh.map hinj)).trans (θ.monotone (hf _ _ _ _ hh))
lemma Controlled.inverse (f : X ≃ₜ Y) {η : Distortion} (hf : Controlled f η) :
    Controlled f.symm (reciprocal η.symm) := by
  intro x y z w hh
  have hh' := hh.map f.symm.injective
  have H := hf _ _ _ _ hh'.flip
  simp only [f.apply_symm_apply] at H
  rw [crossRatio_flip x y z w, crossRatio_flip (f.symm x) (f.symm y) (f.symm z) (f.symm w)] at H
  have H' := η.symm.monotone H
  simp only [OrderIso.symm_apply_apply] at H'
  change crossRatio (f.symm x) (f.symm y) (f.symm z) (f.symm w) ≤ (η.symm (crossRatio x y z w)⁻¹)⁻¹
  have hpos : 0 < η.symm (crossRatio x y z w)⁻¹ := by
    simpa only [distortion_zero] using η.symm.strictMono (inv_pos.mpr (crossRatio_pos hh))
  have hi := (inv_le_inv₀ (inv_pos.mpr (crossRatio_pos hh')) hpos).mpr H'
  simpa only [inv_inv] using hi
lemma QuasiMobius.inverse (f : X ≃ₜ Y) (hf : QuasiMobius f) : QuasiMobius f.symm := by
  obtain ⟨η,hη⟩ := hf
  exact ⟨reciprocal η.symm,hη.inverse f⟩
lemma QuasiMobius.comp {f : X → Y} {g : Y → Z} (hg : QuasiMobius g)
    (hf : QuasiMobius f) (hinj : Function.Injective f) : QuasiMobius (g ∘ f) := by
  obtain ⟨η,hη⟩ := hf
  obtain ⟨θ,hθ⟩ := hg
  exact ⟨η.trans θ,hθ.comp hη hinj⟩
lemma controlled_conjugates {ι : Type*} (ψ : X ≃ₜ Y) {η θ : Distortion}
    (hψ : Controlled ψ η) (f : ι → X ≃ₜ X) (hf : ∀ i, Controlled (f i) θ) :
    ∀ i, Controlled (ψ ∘ (f i) ∘ ψ.symm)
      (((reciprocal η.symm).trans θ).trans η) := by
  intro i
  exact hψ.comp ((hf i).comp (hψ.inverse ψ) ψ.symm.injective)
    ((f i).injective.comp ψ.symm.injective)
end CannonQM
namespace CannonQM
open scoped NNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
lemma controlled_of_product_bound (f : X → Y) (hf : Function.Injective f)
    (C : ℝ≥0) (hC : 0 < C)
    (h : ∀ x y z w, Distinct x y z w →
      nndist (f x) (f y)*nndist (f z) (f w)*nndist x w*nndist y z ≤
      C*(nndist (f x) (f w)*nndist (f y) (f z)*nndist x y*nndist z w)) :
    Controlled f (OrderIso.mulLeft₀ C hC) := by
  intro x y z w hh
  have hhf := hh.map hf
  change crossRatio (f x) (f y) (f z) (f w) ≤ C*crossRatio x y z w
  unfold crossRatio
  rw [← mul_div_assoc,div_le_div_iff₀
    (mul_pos (nndist_pos.mpr hhf.2.2.1) (nndist_pos.mpr hhf.2.2.2.1))
    (mul_pos (nndist_pos.mpr hh.2.2.1) (nndist_pos.mpr hh.2.2.2.1))]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h x y z w hh
end CannonQM
end
end
namespace CannonMetricQC
open Metric CannonQM
lemma cycle_sorted_bounds {a b c d T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hT : 1  ≤  T)
    (hab : a  ≤  b) (hcd : c  ≤  d) (hp : a*b  ≤  T*(c*d))
    (hbt : b  ≤  a+c+d) (hdt : d  ≤  a+b+c) :
    a  ≤  (2*T+3)*c ∧ b  ≤  (2*T+3)*d := by
  have hT0 : 0 < T := by linarith
  constructor
  · by_contra hn
    have hn' : (2*T+3)*c < a := lt_of_not_ge hn
    have hhdt : d  ≤  2*b+c := by linarith
    have hm := mul_le_mul_of_nonneg_left hhdt (mul_nonneg hT0.le hc.le)
    have hTb : T*c < b := by nlinarith
    have hm1 := mul_pos (sub_pos.mpr hn') hb
    have hm2 := mul_pos (sub_pos.mpr hTb) hc
    nlinarith
  · by_contra hn
    have hn' : (2*T+3)*d < b := lt_of_not_ge hn
    have hha : T*d < a := by nlinarith
    have hhb : d < b := by nlinarith
    have hm1 := mul_pos (sub_pos.mpr hha) hb
    have hm2 := mul_nonneg (mul_nonneg hT0.le hd.le) (sub_nonneg.mpr hhb.le)
    have hm3 := mul_le_mul_of_nonneg_left hcd (mul_nonneg hT0.le hd.le)
    nlinarith
lemma crossRatio_pair_bounds {X : Type*} [MetricSpace X] (x y z w : X)
    (hh : Distinct x y z w) {T : ℝ} (hT : 1  ≤  T)
    (hp : dist x y*dist z w  ≤  T*(dist x w*dist y z)) :
    (dist x y  ≤  (2*T+3)*dist x w ∧ dist z w  ≤  (2*T+3)*dist y z) ∨
    (dist x y  ≤  (2*T+3)*dist y z ∧ dist z w  ≤  (2*T+3)*dist x w) := by
  let a := dist x y
  let b := dist z w
  let c := dist x w
  let d := dist y z
  have ha : 0 < a := dist_pos.mpr hh.1
  have hb : 0 < b := dist_pos.mpr hh.2.2.2.2.2
  have hc : 0 < c := dist_pos.mpr hh.2.2.1
  have hd : 0 < d := dist_pos.mpr hh.2.2.2.1
  have ht1 : a  ≤  b+c+d := by
    have h1 := dist_triangle x w y
    have h2 := dist_triangle w z y
    dsimp [a,b,c,d]
    rw [dist_comm w z,dist_comm z y] at h2
    linarith
  have ht2 : b  ≤  a+c+d := by
    have h1 := dist_triangle z y w
    have h2 := dist_triangle y x w
    dsimp [a,b,c,d]
    rw [dist_comm z y] at h1
    rw [dist_comm y x] at h2
    linarith
  have ht3 : c  ≤  a+b+d := by
    have h1 := dist_triangle x y w
    have h2 := dist_triangle y z w
    dsimp [a,b,c,d]
    linarith
  have ht4 : d  ≤  a+b+c := by
    have h1 := dist_triangle y x z
    have h2 := dist_triangle x w z
    dsimp [a,b,c,d]
    rw [dist_comm y x] at h1
    rw [dist_comm w z] at h2
    linarith
  change (a  ≤  (2*T+3)*c ∧ b  ≤  (2*T+3)*d) ∨
    (a  ≤  (2*T+3)*d ∧ b  ≤  (2*T+3)*c)
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (cycle_sorted_bounds ha hb hc hd hT hab hcd hp ht2 ht4)
  · exact Or.inr (cycle_sorted_bounds ha hb hd hc hT hab hdc (by nlinarith [hp])
      (by linarith) ht3)
  · have hh := cycle_sorted_bounds hb ha hc hd hT hba hcd (by nlinarith [hp])
      (by linarith) (by linarith)
    exact Or.inr ⟨hh.2,hh.1⟩
  · have hh := cycle_sorted_bounds hb ha hd hc hT hba hdc (by nlinarith [hp])
      (by linarith) (by linarith)
    exact Or.inl ⟨hh.2,hh.1⟩
end CannonMetricQC
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Uniformization.ProductFactorSmall ===
section
section
section
section
namespace CannonDistortion
open CannonQM Metric
open scoped NNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
lemma product_factor_small {a b c d r : ℝ}
    (ha : 0<a) (_hb : 0<b) (_hc : 0<c) (hd : 0<d) (hr : 0<r)
    (hp : a*b ≤ r*(c*d)) :
    a ≤ Real.sqrt r*c ∨ b ≤ Real.sqrt r*d := by
  by_contra! hn
  have hs : 0<Real.sqrt r := Real.sqrt_pos.mpr hr
  have hm := mul_lt_mul hn.1 hn.2.le (mul_pos hs hd) ha.le
  have he : (Real.sqrt r*c)*(Real.sqrt r*d)=r*(c*d) := by
    calc
      _ = (Real.sqrt r)^2*(c*d) := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]
  rw [he] at hm
  exact (not_lt_of_ge hp) hm
lemma bounded_product {a b c d S L : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (_hd : 0 ≤ d) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hLa : a ≤ L*c) (hLb : b ≤ L*d) (hs : a ≤ S*c ∨ b ≤ S*d) :
    a*b ≤ S*L*(c*d) := by
  rcases hs with h|h
  · have hh := mul_le_mul h hLb hb (mul_nonneg hS hc)
    nlinarith
  · have hh := mul_le_mul hLa h hb (mul_nonneg hL hc)
    nlinarith
theorem power_control_crossRatio (f : X → Y) (hf : Function.Injective f)
    {K α β : ℝ} (hK : 0<K) (hα : 0<α) (hβ : 0<β) (hab : α ≤ β)
    (hcontrol : ∀ t : ℝ, 0 ≤ t → ∀ x a b : X, dist x a ≤ t*dist x b →
      dist (f x) (f a) ≤ K*powerGauge α β t*dist (f x) (f b))
    (x y z w : X) (hh : Distinct x y z w) :
    (crossRatio (f x) (f y) (f z) (f w) : ℝ)  ≤
      (K^2*5^β)*powerGauge (α/2) (3*β/2) (crossRatio x y z w) := by
  let r : ℝ := crossRatio x y z w
  have hr : 0<r := by exact_mod_cast crossRatio_pos hh
  have hden : 0<dist x w*dist y z := mul_pos (dist_pos.mpr hh.2.2.1) (dist_pos.mpr hh.2.2.2.1)
  have hprod : dist x y*dist z w=r*(dist x w*dist y z) := by
    exact (div_mul_cancel₀ _ hden.ne').symm
  have hprod' : dist x y*dist z w ≤ max r 1*(dist x w*dist y z) := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le
  have hfh := hh.map hf
  have hfden : 0<dist (f x) (f w)*dist (f y) (f z) :=
    mul_pos (dist_pos.mpr hfh.2.2.1) (dist_pos.mpr hfh.2.2.2.1)
  let s := Real.sqrt r
  let L := 5*max r 1
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; nlinarith [le_max_right r 1]
  have hbig : 2*max r 1+3 ≤ L := by dsimp [L]; nlinarith [le_max_right r 1]
  have hKs : 0 ≤ K*powerGauge α β s := mul_nonneg hK.le (powerGauge_nonneg hs)
  have hKL : 0 ≤ K*powerGauge α β L := mul_nonneg hK.le (powerGauge_nonneg hL)
  have htarget : dist (f x) (f y)*dist (f z) (f w)  ≤
      (K*powerGauge α β s)*(K*powerGauge α β L)*(dist (f x) (f w)*dist (f y) (f z)) := by
    rcases CannonMetricQC.crossRatio_pair_bounds x y z w hh (le_max_right _ _) hprod' with hpair|hpair
    · have haL := hcontrol L hL x y w (hpair.1.trans (mul_le_mul_of_nonneg_right hbig dist_nonneg))
      have hbL := hcontrol L hL z w y (by
        rw [dist_comm z y]
        exact hpair.2.trans (mul_le_mul_of_nonneg_right hbig dist_nonneg))
      rw [dist_comm (f z) (f y)] at hbL
      have hsmall := product_factor_small (dist_pos.mpr hh.1) (dist_pos.mpr hh.2.2.2.2.2)
        (dist_pos.mpr hh.2.2.1) (dist_pos.mpr hh.2.2.2.1) hr hprod.le
      apply bounded_product dist_nonneg dist_nonneg dist_nonneg dist_nonneg hKs hKL haL hbL
      rcases hsmall with h|h
      · exact Or.inl (hcontrol s hs x y w h)
      · exact Or.inr (by simpa only [dist_comm] using hcontrol s hs z w y (by simpa only [dist_comm] using h))
    · have haL := hcontrol L hL y x z (by
        rw [dist_comm y x]
        exact hpair.1.trans (mul_le_mul_of_nonneg_right hbig dist_nonneg))
      have hbL := hcontrol L hL w z x (by
        rw [dist_comm w z,dist_comm w x]
        exact hpair.2.trans (mul_le_mul_of_nonneg_right hbig dist_nonneg))
      rw [dist_comm (f y) (f x)] at haL
      rw [dist_comm (f w) (f z),dist_comm (f w) (f x)] at hbL
      have hsmall := product_factor_small (dist_pos.mpr hh.1) (dist_pos.mpr hh.2.2.2.2.2)
        (dist_pos.mpr hh.2.2.2.1) (dist_pos.mpr hh.2.2.1) hr (by nlinarith [hprod])
      have he := bounded_product (a:=dist (f x) (f y)) (b:=dist (f z) (f w))
        dist_nonneg dist_nonneg dist_nonneg dist_nonneg hKs hKL haL hbL (by
        rcases hsmall with h|h
        · exact Or.inl (by simpa only [dist_comm] using hcontrol s hs y x z (by simpa only [dist_comm] using h))
        · exact Or.inr (by simpa only [dist_comm] using hcontrol s hs w z x (by simpa only [dist_comm] using h)))
      simpa only [mul_comm (dist (f y) (f z)) (dist (f x) (f w))] using he
  have hratio : (crossRatio (f x) (f y) (f z) (f w) : ℝ) ≤
      K^2*(powerGauge α β s*powerGauge α β L) := by
    change dist (f x) (f y)*dist (f z) (f w)/(dist (f x) (f w)*dist (f y) (f z)) ≤ _
    apply (div_le_iff₀ hfden).mpr
    calc
      _ ≤ (K*powerGauge α β s)*(K*powerGauge α β L)*(dist (f x) (f w)*dist (f y) (f z)) := htarget
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_left (mixed_power_bound hα hβ hab hr) (sq_nonneg K)
  exact hratio.trans (by simpa only [s,L,mul_assoc] using hm)
theorem power_control_quasiMobius (f : X → Y) (hf : Function.Injective f)
    {K α β : ℝ} (hK : 0<K) (hα : 0<α) (hβ : 0<β) (hab : α ≤ β)
    (hcontrol : ∀ t : ℝ, 0 ≤ t → ∀ x a b : X, dist x a ≤ t*dist x b →
      dist (f x) (f a) ≤ K*powerGauge α β t*dist (f x) (f b)) : QuasiMobius f := by
  let C : ℝ≥0 := ⟨K^2*5^β,by positivity⟩
  have hC : 0<C := by change (0:ℝ)<K^2*5^β; positivity
  refine ⟨powerIso C hC (α/2) (3*β/2) (by positivity) (by positivity),?_⟩
  intro x y z w hh
  apply NNReal.coe_le_coe.mp
  rw [powerIso_coe]
  exact power_control_crossRatio f hf hK hα hβ hab hcontrol x y z w hh
end CannonDistortion
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.QuasiMobius ===
section
section
section
namespace CannonRealization
open Filter Topology Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
theorem RelativeShrink.quasiMobius [PreconnectedSpace X] [PreconnectedSpace Y]
    (f : X ≃ₜ Y) (hf : RelativeShrink f) {Q : ℕ} {P : ℝ}
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q P) (hP : 0 ≤ P)
    (hdiam : ∀ x y : X, dist x y ≤ 1) : CannonQM.QuasiMobius f := by
  obtain ⟨C,α,β,hC,hα,hab,hβ,hcontrol⟩ := hf.power_control f hpack hP hdiam
  exact CannonDistortion.power_control_quasiMobius f f.injective hC hα hβ hab hcontrol
theorem realization_quasiMobius_limit [CompactSpace X] [CompactSpace Y]
    [PreconnectedSpace X] [PreconnectedSpace Y]
    {Q : ℕ} {P : ℝ} (hpack : CannonPacking.PolynomialPacking (X:=X) Q P)
    (hP : 0 ≤ P) (hdiam : ∀ x y : X, dist x y ≤ 1)
    (F : ℕ → C(X,Y)) (hsurj : ∀ n, Function.Surjective (F n))
    (hshrink : EventualRelativeShrink F)
    {p q : X} {u v : Y} (huv : u≠v)
    (hp : ∀ n, F n p=u) (hq : ∀ n, F n q=v) :
    ∃ f : X ≃ₜ Y, CannonQM.QuasiMobius f ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 (⟨f,f.continuous⟩ : C(X,Y))) := by
  obtain ⟨f,hf,φ,hφ,ht⟩ := realization_homeomorph_limit F hsurj hshrink huv hp hq
  exact ⟨f,hf.quasiMobius f hpack hP hdiam,φ,hφ,ht⟩
end CannonRealization
end
end
end


-- === MOD: OAI.Geometry.Cannon.Uniformization.SurjectiveRealizationHomeomorphLimit ===
section
section
section
namespace CannonRealization
open Set Filter Topology Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [CompactSpace X] [CompactSpace Y] [PreconnectedSpace X] [Nontrivial Y]
theorem surjective_realization_homeomorph_limit
    (F : ℕ → C(X,Y)) (hsurj : ∀ n, Function.Surjective (F n))
    (hshrink : EventualRelativeShrink F) :
    ∃ f : X ≃ₜ Y, RelativeShrink f ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 (⟨f,f.continuous⟩ : C(X,Y))) := by
  obtain ⟨u,v,huv⟩ := exists_pair_ne Y
  obtain ⟨p,hp⟩ := hsurj 0 u
  obtain ⟨q,hq⟩ := hsurj 0 v
  have hpq : p≠q := by intro h; exact huv (hp.symm.trans ((congrArg (F 0) h).trans hq))
  obtain ⟨f,φ,hφ,ht⟩ := compact_map_subsequence F (hshrink.equicontinuous hpq)
  have hf := hshrink.limit hφ ht
  have hfs := surjective_limit hsurj ht
  obtain ⟨p',hp'⟩ := hfs u
  obtain ⟨q',hq'⟩ := hfs v
  have hn : f p'≠f q' := by rwa [hp',hq']
  let H := (Equiv.ofBijective f ⟨hf.injective hn,hfs⟩).toHomeomorphOfContinuousClosed
    f.continuous f.continuous.isClosedMap
  exact ⟨H,hf,φ,hφ,ht⟩
theorem surjective_realization_quasiMobius_limit [PreconnectedSpace Y]
    {Q : ℕ} {P : ℝ} (hpack : CannonPacking.PolynomialPacking (X:=X) Q P)
    (hP : 0 ≤ P) (hdiam : ∀ x y : X, dist x y ≤ 1)
    (F : ℕ → C(X,Y)) (hsurj : ∀ n, Function.Surjective (F n))
    (hshrink : EventualRelativeShrink F) :
    ∃ f : X ≃ₜ Y, CannonQM.QuasiMobius f ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 (⟨f,f.continuous⟩ : C(X,Y))) := by
  obtain ⟨f,hf,φ,hφ,ht⟩ := surjective_realization_homeomorph_limit F hsurj hshrink
  exact ⟨f,hf.quasiMobius f hpack hP hdiam,φ,hφ,ht⟩
end CannonRealization
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.PreservesProducts ===
section
section
noncomputable section
namespace CannonRelease
open Set Metric Filter Topology CannonGraph CannonVisual CannonMobius CannonRealization
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_quasiMobius_uniformizer (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ ψ : Boundary D ≃ₜ Sphere,CannonQM.QuasiMobius ψ := by
  let _ := visualMetricSpace D hδ
  let _ : PathConnectedSpace SphereTwo := CannonCharts.sphere_pathConnected
  let _ : PathConnectedSpace (Boundary D) :=
    φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  let _ : PathConnectedSpace Sphere :=
    roundChart.symm.surjective.pathConnectedSpace roundChart.symm.continuous
  dsimp only
  obtain ⟨F,hF,hshrink⟩ := boundary_eventual_relative_shrink D hδ φ
  obtain ⟨Q,P,hQ,hP,hpack⟩ := relative_polynomial_packing D hδ
  obtain ⟨ψ,hψ,rest⟩ := surjective_realization_quasiMobius_limit hpack hP.le
    (boundaryDist_le_one D hδ) F hF hshrink
  exact ⟨ψ,hψ⟩
end CannonRelease
end
end
section
section
section
section
section
section
section
section
section
section
section
section
noncomputable section
namespace CannonStereo
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma stereo_crossRatio {v : E} (hv : ‖v‖=1) (x y z w : (ℝ ∙ v)ᗮ) :
    CannonQM.crossRatio (stereoInvFun hv x) (stereoInvFun hv y)
      (stereoInvFun hv z) (stereoInvFun hv w)=CannonQM.crossRatio x y z w := by
  apply NNReal.coe_injective
  change dist (stereoInvFun hv x) (stereoInvFun hv y)*
    dist (stereoInvFun hv z) (stereoInvFun hv w) /
    (dist (stereoInvFun hv x) (stereoInvFun hv w)*
      dist (stereoInvFun hv y) (stereoInvFun hv z)) =
      dist x y*dist z w/(dist x w*dist y z)
  simp only [stereo_dist]
  have hp (u : (ℝ ∙ v)ᗮ) : Real.sqrt (‖u‖^2+4) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  by_cases hxw : x=w
  · subst w; simp
  by_cases hyz : y=z
  · subst z; simp
  have h1 : dist x w ≠ 0 := (dist_pos.mpr hxw).ne'
  have h2 : dist y z ≠ 0 := (dist_pos.mpr hyz).ne'
  field_simp
end CannonStereo
end
end
noncomputable section
namespace CannonMobius
open Metric Topology
open scoped OnePoint
lemma coe_dist (z w : ℂ) : dist (z:Sphere) (w:Sphere)=
    4*dist z w/(Real.sqrt (‖z‖^2+4)*Real.sqrt (‖w‖^2+4)) := by
  rw [sphere_dist,roundChart_coe,roundChart_coe,CannonStereo.stereo_dist]
  simp only [planeHyperplane.isometry.dist_eq,planeHyperplane.norm_map]
lemma coe_crossRatio (x y z w : ℂ) :
    CannonQM.crossRatio (x:Sphere) (y:Sphere) (z:Sphere) (w:Sphere)=
      CannonQM.crossRatio x y z w := by
  have hh := CannonStereo.stereo_crossRatio north_norm
    (planeHyperplane x) (planeHyperplane y) (planeHyperplane z) (planeHyperplane w)
  simpa only [CannonQM.crossRatio,← roundChart_coe,roundChart_isometry.nndist_eq,
    planeHyperplane.isometry.nndist_eq] using hh
lemma roundChart_crossRatio (p q r s : Sphere) :
    CannonQM.crossRatio (roundChart p) (roundChart q) (roundChart r) (roundChart s)=
      CannonQM.crossRatio p q r s := by
  simp only [CannonQM.crossRatio,roundChart_isometry.nndist_eq]
end CannonMobius
namespace CannonMobius
open Set Metric Topology
open scoped OnePoint
public def PreservesProducts (f : Sphere → Sphere) : Prop := ∀ p : Fin 4 → Sphere,
  dist (f (p 0)) (f (p 1))*dist (f (p 2)) (f (p 3))*(dist (p 0) (p 3)*dist (p 1) (p 2)) =
  dist (p 0) (p 1)*dist (p 2) (p 3)*(dist (f (p 0)) (f (p 3))*dist (f (p 1)) (f (p 2)))
lemma preservesProducts_dense {α : Type*} (e : α → Sphere) (he : DenseRange e)
    {f : Sphere → Sphere} (hf : Continuous f)
    (h : ∀ p : Fin 4 → α,
      dist (f (e (p 0))) (f (e (p 1)))*dist (f (e (p 2))) (f (e (p 3)))*
        (dist (e (p 0)) (e (p 3))*dist (e (p 1)) (e (p 2))) =
      dist (e (p 0)) (e (p 1))*dist (e (p 2)) (e (p 3))*
        (dist (f (e (p 0))) (f (e (p 3)))*dist (f (e (p 1))) (f (e (p 2))))) :
    PreservesProducts f := by
  have hd : DenseRange (fun p : Fin 4 → α => fun i => e (p i)) := DenseRange.piMap (fun _ => he)
  let l : (Fin 4 → Sphere) → ℝ := fun p =>
    dist (f (p 0)) (f (p 1))*dist (f (p 2)) (f (p 3))*(dist (p 0) (p 3)*dist (p 1) (p 2))
  let r : (Fin 4 → Sphere) → ℝ := fun p =>
    dist (p 0) (p 1)*dist (p 2) (p 3)*(dist (f (p 0)) (f (p 3))*dist (f (p 1)) (f (p 2)))
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hr : Continuous r := by dsimp [r]; fun_prop
  exact fun p => congrFun (hd.equalizer hl hr (funext h)) p
lemma PreservesProducts.crossRatio {f : Sphere → Sphere} (hf : PreservesProducts f)
    (hi : Function.Injective f) (x y z w : Sphere) (hh : CannonQM.Distinct x y z w) :
    CannonQM.crossRatio (f x) (f y) (f z) (f w)=CannonQM.crossRatio x y z w := by
  apply NNReal.coe_injective
  change dist (f x) (f y)*dist (f z) (f w)/(dist (f x) (f w)*dist (f y) (f z))=
    dist x y*dist z w/(dist x w*dist y z)
  have h1 : dist (f x) (f w)*dist (f y) (f z) ≠ 0 := mul_ne_zero
    (dist_ne_zero.mpr (fun h => hh.2.2.1 (hi h)))
    (dist_ne_zero.mpr (fun h => hh.2.2.2.1 (hi h)))
  have h2 : dist x w*dist y z ≠ 0 := mul_ne_zero
    (dist_ne_zero.mpr hh.2.2.1) (dist_ne_zero.mpr hh.2.2.2.1)
  exact (div_eq_div_iff h1 h2).mpr (hf ![x,y,z,w])
lemma PreservesProducts.controlled {f : Sphere → Sphere} (hf : PreservesProducts f)
    (hi : Function.Injective f) : CannonQM.Controlled f (OrderIso.refl _) :=
  fun x y z w hh => (hf.crossRatio hi x y z w hh).le
lemma inversion_preservesProducts : PreservesProducts inversion := by
  let e : {z : ℂ // z ≠ 0} → Sphere := fun z => (z.val:Sphere)
  have he : DenseRange e := (OnePoint.denseRange_coe (X:=ℂ)).comp
    (denseRange_subtype_val.mpr (dense_compl_singleton (0:ℂ))) OnePoint.continuous_coe
  apply preservesProducts_dense e he inversion.continuous
  intro p
  have hinv (i : Fin 4) : inversion (e (p i))=((p i).val⁻¹:ℂ) := inv_coe (p i).2
  simp only [hinv,e,coe_dist,dist_inv_inv₀ (p _).2 (p _).2]
  have hn (i : Fin 4) : ‖(p i).val‖ ≠ 0 := norm_ne_zero_iff.mpr (p i).2
  have hp (z : ℂ) : Real.sqrt (‖z‖^2+4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
lemma affine_preservesProducts (a b : ℂ) (ha : a ≠ 0) : PreservesProducts (affine a b ha) := by
  apply preservesProducts_dense (fun z : ℂ => (z:Sphere)) OnePoint.denseRange_coe
    (affine a b ha).continuous
  intro p
  have hdist (i j : Fin 4) : dist (a*p i+b) (a*p j+b)=‖a‖*dist (p i) (p j) := by
    rw [dist_add_right,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
  have haffi (z : ℂ) : affine a b ha (z:Sphere)=((a*z+b:ℂ):Sphere) := rfl
  simp only [haffi,coe_dist,hdist]
  have hp (z : ℂ) : Real.sqrt (‖z‖^2+4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
lemma inversion_controlled : CannonQM.Controlled inversion (OrderIso.refl _) :=
  inversion_preservesProducts.controlled inversion.injective
lemma affine_controlled (a b : ℂ) (ha : a ≠ 0) :
    CannonQM.Controlled (affine a b ha) (OrderIso.refl _) :=
  (affine_preservesProducts a b ha).controlled (affine a b ha).injective
end CannonMobius
end
end
section
noncomputable section
namespace CannonMetricQC
public def WeakQS (f : ℂ → ℂ) (H : ℝ) : Prop :=
  ∀ x y z, dist x y ≤ dist x z → dist (f x) (f y) ≤ H*dist (f x) (f z)
end CannonMetricQC
namespace CannonQM
open Set Metric Filter Bornology
lemma eventually_dist_large (x : ℂ) (R : ℝ) :
    ∀ᶠ w : ℂ in cobounded ℂ, R < dist w x := by
  have hh := (isBounded_closedBall (x:=x) (r:=R)).compl
  have ht : (closedBall x R)ᶜ ∈ cobounded ℂ := hh
  filter_upwards [ht] with w hw
  exact lt_of_not_ge hw
theorem Controlled.plane_weakQS (f : ℂ ≃ₜ ℂ) {η : Distortion}
    (hf : Controlled f η) : CannonMetricQC.WeakQS f (1+2*(η 2 : ℝ)) := by
  intro x y z hxyz
  have hη0 : 0 ≤ (η 2 : ℝ) := (η 2).coe_nonneg
  have hH : 1 ≤ 1+2*(η 2 : ℝ) := by linarith
  by_cases hxy : x=y
  · subst y; simp; positivity
  by_cases hxz : x=z
  · subst z
    have : x=y := dist_eq_zero.mp (le_antisymm (by simpa using hxyz) dist_nonneg)
    exact (hxy this).elim
  by_cases hyz : y=z
  · subst z
    exact le_mul_of_one_le_left dist_nonneg hH
  have ht : Tendsto f (cobounded ℂ) (cobounded ℂ) := by
    simpa only [cobounded_eq_cocompact] using f.isClosedEmbedding.tendsto_cocompact
  have hs := eventually_dist_large y (dist z y)
  have hi := ht.eventually (eventually_dist_large (f z) (dist (f y) (f z)))
  obtain ⟨w,hw,hwi,hwx⟩ := (hs.and (hi.and (eventually_ne_cobounded x))).exists
  have hwy : w ≠ y := by intro he; rw [he,dist_self] at hw; exact not_lt_of_ge dist_nonneg hw
  have hwz : w ≠ z := by intro he; rw [he] at hw; exact (lt_irrefl _ hw)
  have hquad : Distinct x y w z := ⟨hxy,hwx.symm,hxz,hwy.symm,hyz,hwz⟩
  have hsource : dist w z ≤ 2*dist y w := by
    have hh := dist_triangle w y z
    rw [dist_comm z y] at hw
    rw [dist_comm w y] at hw hh
    linarith
  have htarget : dist (f y) (f w) ≤ 2*dist (f w) (f z) := by
    have hh := dist_triangle (f y) (f z) (f w)
    rw [dist_comm (f z) (f w)] at hh
    linarith
  have hp : 0 < dist x z := dist_pos.mpr hxz
  have hpy : 0 < dist y w := dist_pos.mpr hwy.symm
  have hrat : crossRatio x y w z ≤ 2 := by
    have hh : dist x y*dist w z ≤ 2*(dist x z*dist y w) := by
      calc
        _ ≤ dist x z*(2*dist y w) := mul_le_mul hxyz hsource dist_nonneg dist_nonneg
        _ = _ := by ring
    apply NNReal.coe_le_coe.mp
    change dist x y*dist w z/(dist x z*dist y w) ≤ (2:ℝ)
    exact (div_le_iff₀ (mul_pos hp hpy)).mpr hh
  have hc := (hf x y w z hquad).trans (η.monotone hrat)
  have hfxz : 0 < dist (f x) (f z) := dist_pos.mpr (fun he => hxz (f.injective he))
  have hfyw : 0 < dist (f y) (f w) := dist_pos.mpr (fun he => hwy (f.injective he).symm)
  have hfwz : 0 < dist (f w) (f z) := dist_pos.mpr (fun he => hwz (f.injective he))
  have hcR : dist (f x) (f y)*dist (f w) (f z) ≤
      (η 2 : ℝ)*(dist (f x) (f z)*dist (f y) (f w)) := by
    have hh := NNReal.coe_le_coe.mpr hc
    change dist (f x) (f y)*dist (f w) (f z)/(dist (f x) (f z)*dist (f y) (f w)) ≤ (η 2 : ℝ) at hh
    exact (div_le_iff₀ (mul_pos hfxz hfyw)).mp hh
  have he : dist (f x) (f y) ≤ 2*(η 2 : ℝ)*dist (f x) (f z) := by
    apply (mul_le_mul_iff_left₀ hfwz).mp
    calc
      _ ≤ (η 2 : ℝ)*(dist (f x) (f z)*dist (f y) (f w)) := hcR
      _ ≤ (η 2 : ℝ)*(dist (f x) (f z)*(2*dist (f w) (f z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htarget dist_nonneg) hη0
      _ = _ := by ring
  nlinarith [dist_nonneg (x:=f x) (y:=f z)]
end CannonQM
end
end
noncomputable section
namespace CannonMobius
open Set Filter Topology
open scoped OnePoint
public def sendToInfty (p : Sphere) : Sphere ≃ₜ Sphere := by
  classical
  exact if p=∞ then 1 else inversion*affine 1 (-coordinate p) one_ne_zero
lemma sendToInfty_apply (p : Sphere) : sendToInfty p p=∞ := by
  by_cases hp : p=∞
  · simp [sendToInfty,hp]
  · rw [sendToInfty,if_neg hp,← coe_coordinate hp]
    change inv (((1*coordinate p + -coordinate p):ℂ):Sphere)=∞
    simp
lemma sendToInfty_controlled (p : Sphere) :
    CannonQM.Controlled (sendToInfty p) (OrderIso.refl _) := by
  by_cases hp : p=∞
  · simp only [sendToInfty,if_pos hp]
    exact fun _ _ _ _ _ => le_rfl
  · rw [sendToInfty,if_neg hp]
    exact inversion_controlled.comp (affine_controlled 1 (-coordinate p) one_ne_zero)
      (affine 1 (-coordinate p) one_ne_zero).injective
lemma restriction_controlled (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞)
    {η : CannonQM.Distortion} (hη : CannonQM.Controlled f η) :
    CannonQM.Controlled (finiteRestriction f hf) η := by
  intro x y z w hh
  have hcoe : Function.Injective (fun z : ℂ => (z:Sphere)) := OnePoint.coe_injective
  have h := hη (x:Sphere) (y:Sphere) (z:Sphere) (w:Sphere) (hh.map hcoe)
  have he (u : ℂ) : f (u:Sphere)=((finiteRestriction f hf u:ℂ):Sphere) :=
    (coe_coordinate (coe_map_ne_infty f hf u)).symm
  simpa only [he,coe_crossRatio] using h
theorem normalized_weakQS (f : Sphere ≃ₜ Sphere) {η : CannonQM.Distortion}
    (hf : CannonQM.Controlled f η) :
    ∃ (M : Sphere ≃ₜ Sphere) (hM : (M*f) ∞=∞),
      M ∈ biholomorphic ∧
      CannonMetricQC.WeakQS (finiteRestriction (M*f) hM) (1+2*(η 2:ℝ)) := by
  let M := sendToInfty (f ∞)
  have hM : (M*f) ∞=∞ := sendToInfty_apply (f ∞)
  refine ⟨M,hM,?_,?_⟩
  · by_cases hp : f ∞=∞
    · simp [M,sendToInfty,hp]
    · exact (by
        dsimp [M,sendToInfty]
        rw [if_neg hp]
        exact biholomorphic.mul_mem inversion_biholomorphic
          (affine_biholomorphic 1 (-coordinate (f ∞)) one_ne_zero))
  · apply CannonQM.Controlled.plane_weakQS
    apply restriction_controlled
    exact (sendToInfty_controlled (f ∞)).comp hf f.injective
end CannonMobius
end
end
section
noncomputable section
namespace CannonMetricQC
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal
public def DensityOne (s : Set ℂ) (x : ℂ) : Prop :=
  Tendsto (fun r : ℝ => volume (s ∩ closedBall x r)/volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)
theorem DensityOne.approximate {s : Set ℂ} (_hs : MeasurableSet s) {x : ℂ}
    (hx : x ∈ s) (hd : DensityOne s x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℂ, dist x y < δ →
      ∃ z ∈ s, dist y z ≤ ε*dist x y := by
  let e := min ε 1
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hlim : Tendsto (fun r : ℝ =>
      (volume (s ∩ closedBall x r)/volume (closedBall x r)).toReal)
      (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa only [ENNReal.toReal_one,Function.comp_def] using
      (ENNReal.tendsto_toReal (by norm_num : (1:ℝ≥0∞) ≠ ∞)).comp hd
  have hev := hlim.eventually (lt_mem_nhds (show (1:ℝ)-e^2/8 < 1 by nlinarith [sq_pos_of_pos he]))
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ/2,by positivity,?_⟩
  intro y hy
  by_cases hxy : x=y
  · subst y
    exact ⟨x,hx,by simp⟩
  have hp : 0 < dist x y := dist_pos.mpr hxy
  by_contra! hhole
  have hdis : Disjoint (s ∩ closedBall x (2*dist x y)) (ball y (e*dist x y)) := by
    apply Set.disjoint_left.mpr
    intro z hzs hzb
    have h₁ := hhole z hzs.1
    have h₂ : dist y z < e*dist x y := by simpa only [mem_ball,dist_comm] using hzb
    have h₃ := mul_le_mul_of_nonneg_right heε hp.le
    linarith
  have hsub : (s ∩ closedBall x (2*dist x y)) ∪ ball y (e*dist x y) ⊆ closedBall x (2*dist x y) := by
    apply union_subset inter_subset_right
    intro z hz
    have hz' : dist z y < e*dist x y := mem_ball.mp hz
    have ht := dist_triangle z y x
    have hh := mul_le_mul_of_nonneg_right he1 hp.le
    rw [dist_comm y x] at ht
    change dist z x ≤ 2*dist x y
    linarith
  have hm := measure_mono (μ:=volume) hsub
  rw [measure_union hdis isOpen_ball.measurableSet] at hm
  have hfin : volume (closedBall x (2*dist x y)) ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hr := ENNReal.toReal_mono hfin hm
  have hsf : volume (s ∩ closedBall x (2*dist x y)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
  have hbf : volume (ball y (e*dist x y)) ≠ ∞ := measure_ball_ne_top
  rw [ENNReal.toReal_add hsf hbf] at hr
  have hvc (r : ℝ) (hr : 0 ≤ r) : (volume (closedBall x r)).toReal=r^2*Real.pi := by
    simp only [Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr,ENNReal.coe_toReal,NNReal.coe_real_pi]
  have hvb : (volume (ball y (e*dist x y))).toReal=(e*dist x y)^2*Real.pi := by
    simp only [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg he.le hp.le),ENNReal.coe_toReal,NNReal.coe_real_pi]
  rw [hvc _ (by positivity),hvb] at hr
  have hmem : 2*dist x y ∈ ball (0:ℝ) δ ∩ Ioi 0 := by
    constructor
    · have h2p : 0 < 2*dist x y := by linarith
      simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos h2p] using
        (show 2*dist x y < δ by linarith)
    · change 0 < 2*dist x y
      positivity
  have hnear := hδb hmem
  change 1-e^2/8 < (volume (s ∩ closedBall x (2*dist x y))/volume (closedBall x (2*dist x y))).toReal at hnear
  rw [ENNReal.toReal_div,hvc _ (by positivity)] at hnear
  have hvp : 0 < (2*dist x y)^2*Real.pi := by positivity
  have hh := (lt_div_iff₀ hvp).mp hnear
  have hp' : 0 < e^2*(dist x y)^2*Real.pi := by positivity
  nlinarith
end CannonMetricQC
namespace CannonMetricQC
open Set Metric MeasureTheory Filter Asymptotics
open scoped Topology ENNReal NNReal
theorem derivative_of_density {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hlip : ∀ z ∈ s, ∀ y, dist z y < r → dist (f z) (f y) ≤ C*dist z y)
    {x : ℂ} (hx : x ∈ s) (hd : DensityOne s x) {A : ℂ →L[ℝ] ℂ}
    (ha : HasFDerivWithinAt f A s x) : HasFDerivAt f A x := by
  apply HasFDerivAt.of_isLittleO
  apply isLittleO_iff.mpr
  intro ε hε
  let P := C+‖A‖+1
  have hP : 0 < P := by dsimp [P]; positivity
  let e := min (1/2:ℝ) (ε/(4*P))
  have he : 0 < e := lt_min (by norm_num) (div_pos hε (by positivity))
  have he1 : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have heP : (C+‖A‖)*e ≤ ε/4 := by
    have h := min_le_right (1/2:ℝ) (ε/(4*P))
    have hh := (le_div_iff₀ (show 0 < 4*P by positivity)).mp h
    have hsmall : (C+‖A‖)*e ≤ P*e := mul_le_mul_of_nonneg_right (by dsimp [P]; linarith) he.le
    nlinarith
  obtain ⟨d,hdp,hda⟩ := hd.approximate hs hx he
  have hev := (isLittleO_iff.mp ha.isLittleO) (show 0 < ε/4 by positivity)
  obtain ⟨b,hbp,hba⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t := min d (min (b/2) (r/2))
  have htp : 0 < t := lt_min hdp (lt_min (by positivity) (by positivity))
  filter_upwards [ball_mem_nhds x htp] with y hy
  have hxy : dist x y < t := by simpa only [mem_ball,dist_comm] using hy
  have hyd : dist x y < d := hxy.trans_le (min_le_left _ _)
  have hyb : dist x y < b/2 := hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyr : dist x y < r/2 := hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z,hzs,hz⟩ := hda y hyd
  have hyz : dist y z ≤ dist x y := hz.trans (by nlinarith [dist_nonneg (x:=x) (y:=y)])
  have hxz : dist x z ≤ 2*dist x y := (dist_triangle x y z).trans (by linarith)
  have hzb : z ∈ ball x b ∩ s := by
    refine ⟨?_,hzs⟩
    change dist z x < b
    rw [dist_comm]
    linarith
  have hrem := hba hzb
  change ‖f z-f x-A (z-x)‖ ≤ ε/4*‖z-x‖ at hrem
  have hzy : dist z y < r := by rw [dist_comm]; linarith
  have hfl := hlip z hzs y hzy
  have hid : f y-f x-A (y-x)=(f y-f z)+(f z-f x-A (z-x))-A (y-z) := by
    simp only [map_sub]
    abel
  have hnorm : ‖f y-f x-A (y-x)‖ ≤ dist (f y) (f z)+ε/4*dist x z+‖A‖*dist y z := by
    rw [hid]
    calc
      _ ≤ ‖f y-f z‖+‖f z-f x-A (z-x)‖+‖A (y-z)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [← dist_eq_norm z x, dist_comm z x] at hrem
        rw [← dist_eq_norm (f y) (f z)]
        exact add_le_add (add_le_add le_rfl hrem)
          (by simpa only [dist_eq_norm] using A.le_opNorm (y-z))
  have hmult := mul_le_mul_of_nonneg_right heP (dist_nonneg (x:=x) (y:=y))
  have hzlin := mul_le_mul_of_nonneg_left hz (add_nonneg hC (norm_nonneg A))
  have hxzlin := mul_le_mul_of_nonneg_left hxz (show 0 ≤ ε/4 by positivity)
  rw [dist_comm (f z) (f y),dist_comm z y] at hfl
  change ‖f y-f x-A (y-x)‖ ≤ ε*‖y-x‖
  rw [← dist_eq_norm y x,dist_comm y x]
  nlinarith [dist_nonneg (x:=x) (y:=y)]
end CannonMetricQC
namespace CannonMetricQC
open Set Metric MeasureTheory Filter
open scoped Topology NNReal ENNReal
public def PointwiseLip (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y, dist x y < r → dist (f x) (f y) ≤ C*dist x y
public def lipPiece (f : ℂ → ℂ) (n : ℕ) : Set ℂ :=
  {x | ‖x‖ ≤ (n:ℝ)+1 ∧ ∀ y, dist x y < 1/((n:ℝ)+1) →
    dist (f x) (f y) ≤ (n:ℝ)*dist x y}
lemma lipPiece_closed {f : ℂ → ℂ} (hf : Continuous f) (n : ℕ) : IsClosed (lipPiece f n) := by
  have hy (y : ℂ) : IsClosed {x | dist x y < 1/((n:ℝ)+1) →
      dist (f x) (f y) ≤ (n:ℝ)*dist x y} := by
    have h₁ : IsClosed {x : ℂ | 1/((n:ℝ)+1) ≤ dist x y} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have h₂ : IsClosed {x : ℂ | dist (f x) (f y) ≤ (n:ℝ)*dist x y} :=
      isClosed_le (hf.dist continuous_const) (continuous_const.mul (continuous_id.dist continuous_const))
    have hh := h₁.union h₂
    convert hh using 1
    ext x
    simp only [mem_ofPred_eq,mem_union,← not_lt]
    tauto
  have h₁ : IsClosed {x : ℂ | ‖x‖ ≤ (n:ℝ)+1} := isClosed_le continuous_norm continuous_const
  have hh := h₁.inter (isClosed_iInter hy)
  convert hh using 1
  ext x
  simp only [lipPiece,mem_ofPred_eq,mem_inter_iff,mem_iInter]
lemma lipPiece_lipschitz {f : ℂ → ℂ} (hf : Continuous f) (n : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (lipPiece f n) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) ((n:ℝ)+1)).exists_bound_of_continuousOn hf.continuousOn
  have hMp : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (by simp; positivity))
  let L : ℝ≥0 := ⟨(n:ℝ)+2*M*((n:ℝ)+1),by positivity⟩
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hnx : ‖f x‖ ≤ M := hM x (by simpa only [mem_closedBall,dist_zero_right] using hx.1)
  have hny : ‖f y‖ ≤ M := hM y (by simpa only [mem_closedBall,dist_zero_right] using hy.1)
  change dist (f x) (f y) ≤ ((n:ℝ)+2*M*((n:ℝ)+1))*dist x y
  by_cases hd : dist x y < 1/((n:ℝ)+1)
  · exact (hx.2 y hd).trans (mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg)
  · have hd' : 1 ≤ ((n:ℝ)+1)*dist x y := by
      have hn : 0 < (n:ℝ)+1 := by positivity
      exact (div_le_iff₀ hn).mp (le_of_not_gt hd) |>.trans_eq (mul_comm _ _)
    have ht : dist (f x) (f y) ≤ 2*M := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2*M by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (dist_nonneg (x:=x) (y:=y))]
lemma PointwiseLip.mem_lipPiece {f : ℂ → ℂ} {x : ℂ} (hx : PointwiseLip f x) :
    ∃ n : ℕ, x ∈ lipPiece f n := by
  obtain ⟨C,r,hC,hr,h⟩ := hx
  obtain ⟨n,hn⟩ := exists_nat_gt (max C (max (1/r) ‖x‖))
  have hnC : C < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hnr : 1/r < (n:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hnx : ‖x‖ < (n:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hrad : 1/((n:ℝ)+1) ≤ r := by
    apply (div_le_iff₀ hn1).mpr
    have hh := (div_lt_iff₀ hr).mp hnr
    nlinarith
  refine ⟨n, ?_⟩
  change ‖x‖ ≤ (n:ℝ)+1 ∧ _
  refine ⟨by linarith, ?_⟩
  intro y hy
  exact (h y (hy.trans_le hrad)).trans (mul_le_mul_of_nonneg_right hnC.le dist_nonneg)
theorem continuous_ae_differentiable_of_pointwiseLip {f : ℂ → ℂ} (hf : Continuous f)
    (hp : ∀ᵐ x ∂volume, PointwiseLip f x) : ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := by
  have hpiece (n : ℕ) : ∀ᵐ x ∂volume, x ∈ lipPiece f n → DifferentiableAt ℝ f x := by
    obtain ⟨L,hL⟩ := lipPiece_lipschitz hf n
    have hm := (lipPiece_closed hf n).measurableSet
    filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ:=volume),
      Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm] with x hdx hdens hx
    have hd : DensityOne (lipPiece f n) x := by
      simpa only [DensityOne,indicator_of_mem hx,Pi.one_apply] using hdens
    exact (derivative_of_density hm (Nat.cast_nonneg n) (by positivity)
      (fun z hz y hy => hz.2 y hy) hx hd (hdx hx).hasFDerivWithinAt).differentiableAt
  filter_upwards [ae_all_iff.mpr hpiece,hp] with x hx hp
  obtain ⟨n,hn⟩ := hp.mem_lipPiece
  exact hx n hn
end CannonMetricQC
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.ImageArea ===
section
section
section
section
section
section
section
section
section
section
section
noncomputable section
namespace CannonMetricQC
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal
lemma image_ball_contains (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (x y : ℂ) :
    ball (f x) (dist (f x) (f y)/H) ⊆ f '' closedBall x (dist x y) := by
  intro z hz
  refine ⟨f.symm z,?_,f.apply_symm_apply z⟩
  by_contra hh
  have hd : dist x y < dist x (f.symm z) := by
    simpa only [mem_closedBall,dist_comm,not_le] using hh
  have h := hf x y (f.symm z) hd.le
  rw [f.apply_symm_apply] at h
  have hz' : dist (f x) z < dist (f x) (f y)/H := by simpa only [mem_ball,dist_comm] using hz
  have hh' := (lt_div_iff₀ hH).mp hz'
  nlinarith
public def imageArea (f : ℂ ≃ₜ ℂ) : Measure ℂ := volume.map f.symm
lemma imageArea_apply (f : ℂ ≃ₜ ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    imageArea f s=volume (f '' s) := by
  rw [imageArea,Measure.map_apply f.symm.continuous.measurable hs]
  congr 1
  exact (f.toEquiv.image_eq_preimage_symm s).symm
public instance imageArea_locallyFinite (f : ℂ ≃ₜ ℂ) : IsLocallyFiniteMeasure (imageArea f) where
  finiteAtNhds x := by
    refine ⟨closedBall x 1,closedBall_mem_nhds x (by norm_num),?_⟩
    rw [imageArea_apply f isClosed_closedBall.measurableSet]
    exact ((isCompact_closedBall x 1).image f.continuous).measure_lt_top
lemma area_controls_dist (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (x y : ℂ) :
    (dist (f x) (f y)/H)^2*Real.pi ≤
      (imageArea f (closedBall x (dist x y))).toReal := by
  have h := measure_mono (μ:=volume) (image_ball_contains f hH hf x y)
  rw [← imageArea_apply f isClosed_closedBall.measurableSet] at h
  have hm : imageArea f (closedBall x (dist x y)) ≠ ∞ :=
    (isCompact_closedBall x (dist x y)).measure_ne_top
  have hr := ENNReal.toReal_mono hm h
  simpa only [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_nonneg dist_nonneg hH.le),ENNReal.coe_toReal,
    NNReal.coe_real_pi] using hr
theorem weakQS_ae_pointwiseLip (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) : ∀ᵐ x ∂volume, PointwiseLip f x := by
  have hlim := Besicovitch.ae_tendsto_rnDeriv (imageArea f) volume
  filter_upwards [hlim,Measure.rnDeriv_lt_top (imageArea f) volume] with x hx hfin
  let c : ℝ≥0∞ := (imageArea f).rnDeriv volume x
  have hc : c ≠ ∞ := hfin.ne
  have ht : Tendsto (fun r =>
      ((imageArea f (closedBall x r))/(volume (closedBall x r))).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 c.toReal) := ENNReal.tendsto_toReal hc |>.comp hx
  have hev := ht.eventually (gt_mem_nhds (show c.toReal < c.toReal+1 by linarith))
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let B := c.toReal+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨H*(B+1),r,mul_nonneg hH.le (by positivity),hr,?_⟩
  intro y hy
  by_cases heq : x=y
  · subst y
    simp
  have hd : 0 < dist x y := dist_pos.mpr heq
  have hmem : dist x y ∈ ball (0:ℝ) r := by
    simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hd] using hy
  have hbound := hrb ⟨hmem,hd⟩
  change ((imageArea f (closedBall x (dist x y)))/(volume (closedBall x (dist x y)))).toReal < B at hbound
  have harea := area_controls_dist f hH hf x y
  have hv : (volume (closedBall x (dist x y))).toReal=(dist x y)^2*Real.pi := by
    simp only [Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal dist_nonneg,ENNReal.coe_toReal,NNReal.coe_real_pi]
  rw [ENNReal.toReal_div,hv] at hbound
  have hp : 0 < (dist x y)^2*Real.pi := mul_pos (sq_pos_of_pos hd) Real.pi_pos
  have hm : (imageArea f (closedBall x (dist x y))).toReal < B*((dist x y)^2*Real.pi) :=
    (div_lt_iff₀ hp).mp hbound
  have hs : (dist (f x) (f y)/H)^2 < B*(dist x y)^2 := by
    nlinarith [Real.pi_pos]
  have hb : B ≤ (B+1)^2 := by nlinarith
  have hv' : dist (f x) (f y)/H ≤ (B+1)*dist x y := by
    have hpos : 0 ≤ (B+1)*dist x y := by positivity
    have hm' := mul_le_mul_of_nonneg_right hb (sq_nonneg (dist x y))
    nlinarith [sq_nonneg (dist (f x) (f y)/H+(B+1)*dist x y)]
  have h := (div_le_iff₀ hH).mp hv'
  nlinarith
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory
theorem weakQS_ae_differentiable (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) : ∀ᵐ x ∂volume, DifferentiableAt ℝ f x :=
  continuous_ae_differentiable_of_pointwiseLip f.continuous (weakQS_ae_pointwiseLip f hH hf)
end CannonMetricQC
noncomputable section
namespace CannonMetricQC
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
lemma measurable_ballArea (ν : Measure ℂ) [SFinite ν] (r : ℝ) :
    Measurable (fun x : ℂ => ν (closedBall x r)) := by
  let F : ℂ × ℂ → ℝ≥0∞ := {p | dist p.1 p.2 ≤ r}.indicator 1
  have hF : Measurable F := measurable_const.indicator
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have h := hF.lintegral_prod_right' (ν:=ν)
  convert h using 1
  ext x
  have he : (fun y => F (x,y)) = (closedBall x r).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext y
    by_cases h : dist x y ≤ r
    · simp [F, h, indicator_of_mem, show y ∈ closedBall x r by simpa [mem_closedBall, dist_comm] using h]
    · simp [F, h, indicator_of_notMem, show y ∉ closedBall x r by simpa [mem_closedBall, dist_comm] using h]
  rw [he,lintegral_indicator_const isClosed_closedBall.measurableSet]
  simp
theorem integrated_ballArea (ν : Measure ℂ) [SFinite ν] (c : ℂ) (R r : ℝ) :
    (∫⁻ x in closedBall c R, ν (closedBall x r)) ≤
      (volume (closedBall (0:ℂ) r))*ν (closedBall c (R+r)) := by
  let F : ℂ → ℂ → ℝ≥0∞ := fun x y => if dist x y ≤ r then 1 else 0
  have hF : Measurable (Function.uncurry F) := by
    exact measurable_const.ite (measurableSet_le
      (measurable_fst.dist measurable_snd) measurable_const) measurable_const
  have he (x : ℂ) : (∫⁻ y, F x y ∂ν)=ν (closedBall x r) := by
    have hh : F x = (closedBall x r).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext y
      by_cases h : dist x y ≤ r
      · simp [F, h, show y ∈ closedBall x r by simpa [mem_closedBall, dist_comm] using h]
      · simp [F, h, show y ∉ closedBall x r by simpa [mem_closedBall, dist_comm] using h]
    rw [hh,lintegral_indicator_const isClosed_closedBall.measurableSet]
    simp
  simp_rw [← he]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc
    _ ≤ ∫⁻ y, (closedBall c (R+r)).indicator
        (fun _ => volume (closedBall (0:ℂ) r)) y ∂ν := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ closedBall c (R+r)
      · rw [indicator_of_mem hy]
        have hh : (fun x => F x y)=(closedBall y r).indicator (fun _ => (1:ℝ≥0∞)) := by
          funext x
          by_cases h : dist x y ≤ r
          · simp [F, h, show x ∈ closedBall y r from h]
          · simp [F, h, show x ∉ closedBall y r from h]
        change (∫⁻ x in closedBall c R, F x y) ≤ _
        rw [hh,lintegral_indicator_const isClosed_closedBall.measurableSet,one_mul]
        calc
          (volume.restrict (closedBall c R)) (closedBall y r) ≤ volume (closedBall y r) :=
            Measure.restrict_apply_le _ _
          _ = volume (closedBall (0:ℂ) r) := by rw [Complex.volume_closedBall,Complex.volume_closedBall]
      · rw [indicator_of_notMem hy]
        apply le_of_eq
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
        have hh : ¬ dist x y ≤ r := by
          intro hxy
          apply hy
          change dist y c ≤ R+r
          have hx' : dist x c ≤ R := hx
          calc
            dist y c ≤ dist y x + dist x c := dist_triangle _ _ _
            _ ≤ R+r := by rw [dist_comm y x]; linarith
        simp [F,hh]
    _ = _ := lintegral_indicator_const isClosed_closedBall.measurableSet _
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric
open scoped ENNReal NNReal
lemma square_dist_le_area (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (x y : ℂ) :
    ‖f y-f x‖ₑ^2 ≤ ENNReal.ofReal (H^2/Real.pi)*imageArea f (closedBall x (dist x y)) := by
  have hm : imageArea f (closedBall x (dist x y)) ≠ ∞ :=
    (isCompact_closedBall x (dist x y)).measure_ne_top
  have h := area_controls_dist f hH hf x y
  have hh : dist (f x) (f y)^2 ≤ (H^2/Real.pi)*(imageArea f (closedBall x (dist x y))).toReal := by
    have he : (dist (f x) (f y)/H)^2*H^2=dist (f x) (f y)^2 := by
      rw [←mul_pow,div_mul_cancel₀ _ hH.ne']
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg H)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ Real.pi_pos).mpr
    rw [mul_assoc, mul_comm Real.pi (H^2), ← mul_assoc, he] at hmul
    nlinarith
  have hr := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) Real.pi_pos.le),ENNReal.ofReal_toReal hm] at hr
  simpa only [dist_comm (f x) (f y),dist_eq_norm,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hr
theorem weakQS_increment_energy (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (c w : ℂ) (R : ℝ) :
    (∫⁻ x in closedBall c R, ‖f (x+w)-f x‖ₑ^2) ≤
      ENNReal.ofReal (H^2*‖w‖^2)*imageArea f (closedBall c (R+‖w‖)) := by
  have hpt (x : ℂ) := square_dist_le_area f hH hf x (x+w)
  have hd (x : ℂ) : dist x (x+w)=‖w‖ := by simp [dist_eq_norm]
  have harea := integrated_ballArea (imageArea f) c R ‖w‖
  calc
    _ ≤ ∫⁻ x in closedBall c R, ENNReal.ofReal (H^2/Real.pi)*
        imageArea f (closedBall x ‖w‖) := by
      apply lintegral_mono
      intro x
      simpa only [hd] using hpt x
    _ = ENNReal.ofReal (H^2/Real.pi)*(∫⁻ x in closedBall c R, imageArea f (closedBall x ‖w‖)) :=
      lintegral_const_mul _ (measurable_ballArea _ _)
    _ ≤ ENNReal.ofReal (H^2/Real.pi)*(volume (closedBall (0:ℂ) ‖w‖)*
        imageArea f (closedBall c (R+‖w‖))) := mul_le_mul le_rfl harea zero_le zero_le
    _ = _ := by
      rw [Complex.volume_closedBall,← mul_assoc]
      congr 1
      have hp : (NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi := by rw [← NNReal.coe_real_pi]; exact ENNReal.ofReal_coe_nnreal.symm
      rw [hp,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) Real.pi_pos.le)]
      congr 1
      field_simp
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric
open scoped ENNReal NNReal
lemma eLpNorm_two_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (g : X → E) (μ : Measure X) :
    (eLpNorm' g (2:ℝ) μ)^2=∫⁻ x, ‖g x‖ₑ^2 ∂μ := by
  simpa only [ENNReal.rpow_two] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f:=g) (μ:=μ) (by norm_num : (0:ℝ) < 2)).symm
lemma continuous_memLp_compact {g : ℂ → ℂ}
    (hg : Continuous g) {S : Set ℂ} (hS : IsCompact S) : MemLp g 2 (volume.restrict S) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (hS.image hg).isBounded
  apply MemLp.of_bound hg.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
  exact hB _ ⟨z,hz,rfl⟩
theorem weakQS_increment_lp (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (c : ℂ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => f (x+w)-f x) 2 (volume.restrict (closedBall c R)) ≤
        ENNReal.ofReal (C*‖w‖) := by
  let T := imageArea f (closedBall c (R+1))
  have hT : T ≠ ∞ := (isCompact_closedBall c (R+1)).measure_ne_top
  let C := H*(Real.sqrt T.toReal)
  have hC : 0 ≤ C := mul_nonneg hH.le (Real.sqrt_nonneg _)
  refine ⟨C,hC,fun w hw => ?_⟩
  have he := weakQS_increment_energy f hH hf c w R
  have hm : imageArea f (closedBall c (R+‖w‖)) ≤ T :=
    measure_mono (closedBall_subset_closedBall (by linarith))
  have hb : (eLpNorm (fun x => f (x+w)-f x) 2 (volume.restrict (closedBall c R)))^2 ≤
      (ENNReal.ofReal (C*‖w‖))^2 := by
    have hincrement : Continuous (fun x : ℂ => f (x+w)-f x) :=
      (f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat,eLpNorm_two_sq]
    apply he.trans
    calc
      _ ≤ ENNReal.ofReal (H^2*‖w‖^2)*T := mul_le_mul le_rfl hm zero_le zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_toReal hT,← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          ← ENNReal.ofReal_pow (mul_nonneg hC (norm_nonneg _))]
        congr 1
        dsimp only [C]
        rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
        ring
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp (by simpa only [ENNReal.rpow_two] using hb)
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology
theorem cutoff_increment_bound (f : ℂ → ℂ) (hf : Continuous f)
    (χ : ℂ → ℂ) {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (hχb : ∀ x, ‖χ x‖ ≤ 1) {R : ℝ} (_hR : 0 ≤ R)
    (hs : ∀ x, R < ‖x‖ → χ x=0)
    (hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => f (x+w)-f x) 2 (volume.restrict (closedBall 0 (R+1))) ≤
        ENNReal.ofReal (C*‖w‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => χ (x+w)*f (x+w)-χ x*f x) 2 volume ≤
        ENNReal.ofReal (C*‖w‖) := by
  obtain ⟨E,hE,hi⟩ := hi
  let S : Set ℂ := closedBall 0 (R+1)
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall 0 (R+1)).measure_ne_top
  obtain ⟨B,hB0,hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ‖f x‖ ≤ B := by
    obtain ⟨b,hb⟩ := (isCompact_closedBall (0:ℂ) (R+1)).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max b 0,le_max_right _ _,fun x hx => (hb x hx).trans (le_max_left _ _)⟩
  let K := eLpNorm (fun _ : ℂ => (1:ℂ)) 2 μ
  have hK : K ≠ ∞ := (memLp_const (1:ℂ) (p:=2) (μ:=μ)).eLpNorm_lt_top.ne
  let C := E + (L:ℝ)*B*K.toReal
  have hC : 0 ≤ C := add_nonneg hE (mul_nonneg (mul_nonneg L.coe_nonneg hB0) ENNReal.toReal_nonneg)
  refine ⟨C,hC,fun w hw => ?_⟩
  let A (x : ℂ) := χ (x+w)*(f (x+w)-f x)
  let D (x : ℂ) := (χ (x+w)-χ x)*f x
  have hA : Continuous A := (hχ.continuous.comp (continuous_id.add continuous_const)).mul
    ((hf.comp (continuous_id.add continuous_const)).sub hf)
  have hD : Continuous D := ((hχ.continuous.comp (continuous_id.add continuous_const)).sub hχ.continuous).mul hf
  have hsum : (fun x => χ (x+w)*f (x+w)-χ x*f x)=A+D := by
    funext x
    dsimp [A,D]
    ring
  have hzero (x : ℂ) (hx : x ∉ S) : (A+D) x=0 := by
    have hx' : R+1 < ‖x‖ := by simpa [S,mem_closedBall,dist_zero_right,not_le] using hx
    have hxw : R < ‖x+w‖ := by
      have hn : ‖x‖ ≤ ‖x+w‖+‖w‖ := by simpa using norm_sub_le (x+w) w
      linarith
    dsimp [A,D]
    rw [hs x (by linarith), hs (x+w) hxw]
    simp
  have hind : S.indicator (A+D)=A+D := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx,hzero x hx]
  have ha : eLpNorm A 2 μ ≤ ENNReal.ofReal (E*‖w‖) := by
    have he : eLpNorm A 2 μ ≤ eLpNorm (fun x => f (x+w)-f x) 2 μ :=
      eLpNorm_mono (fun x => by
        dsimp [A]
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχb _))
    exact he.trans (hi w hw)
  have hd : eLpNorm D 2 μ ≤ ENNReal.ofReal ((L:ℝ)*B*‖w‖)*K := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet)] with x hx
    have hl : ‖χ (x+w)-χ x‖ ≤ (L:ℝ)*‖w‖ := by
      simpa [dist_eq_norm] using hχ.dist_le_mul (x+w) x
    dsimp [D]
    simp only [norm_mul,norm_one,mul_one]
    calc
      _ ≤ ((L:ℝ)*‖w‖)*B := mul_le_mul hl (hB x hx) (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))
      _ = _ := by ring
  calc
    _ = eLpNorm (A+D) 2 μ := by
      rw [hsum]
      calc
        _ = eLpNorm (S.indicator (A+D)) 2 volume := congrArg (fun g => eLpNorm g 2 volume) hind.symm
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closedBall.measurableSet
    _ ≤ eLpNorm A 2 μ+eLpNorm D 2 μ := eLpNorm_add_le hA.aestronglyMeasurable hD.aestronglyMeasurable (by norm_num)
    _ ≤ ENNReal.ofReal (E*‖w‖)+ENNReal.ofReal ((L:ℝ)*B*‖w‖)*K := add_le_add ha hd
    _ = ENNReal.ofReal (C*‖w‖) := by
      rw [← ENNReal.ofReal_toReal hK,← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg L.coe_nonneg hB0) (norm_nonneg _)),
        ← ENNReal.ofReal_add (mul_nonneg hE (norm_nonneg _)) (by positivity)]
      congr 1
      dsimp [C]
      ring
lemma cutoff_hasCompactSupport (χ : ℂ → ℂ) {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → χ x=0) : HasCompactSupport χ := by
  apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset (isClosed_tsupport χ)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hh
  have hz := hs x (by simpa [mem_closedBall,dist_zero_right,not_le] using hh)
  exact hx hz
theorem weakQS_cutoff_increment_bound (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (χ : ℂ → ℂ) {L : ℝ≥0} (hχ : LipschitzWith L χ)
    (hχb : ∀ x, ‖χ x‖ ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x, R < ‖x‖ → χ x=0) :
    MemLp (fun x => χ x*f x) 2 volume ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => χ (x+w)*f (x+w)-χ x*f x) 2 volume ≤
        ENNReal.ofReal (C*‖w‖) := by
  refine ⟨(hχ.continuous.mul f.continuous).memLp_of_hasCompactSupport
    ((cutoff_hasCompactSupport χ hs).mul_right),?_⟩
  exact cutoff_increment_bound f f.continuous χ hχ hχb hR hs
    (weakQS_increment_lp f hH hf 0 (R+1))
end CannonMetricQC
end
end
end
end
end
end
end
end
end
end
end
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m27 : Prop := ∀ (η : OAI.CannonQM.Distortion), η 0 = 0
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m27
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → OAI.CD_SM.m26 → OAI.CD_SM.m27 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
