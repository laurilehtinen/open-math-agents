import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.Limit ===
section
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance flG1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance flS1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
local instance flG2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS2 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flG3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS3 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flG4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
local instance flS4 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
theorem exists_holder_field_half_of_bounds {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap X F (α/2), (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x=f x) ∧ ‖U‖ ≤ 2*M := by
  obtain ⟨U,eU,hU⟩ := exists_holder_field_of_continuous_bounds hα hM f hf hb hh
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα U,eU,
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα U).trans
      (mul_le_mul_of_nonneg_left hU (by norm_num))⟩
theorem BanachPathLimit.contDiffOn_four_closed_of_holder_fields
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    {γ M₃ M₄ : ℝ} (hγ : 0 < γ) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hthird : ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) γ,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M₃)
    (hfourth : ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} γ (fun y => B₀ y+a.u y) M₄) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  have h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_value (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets (s j))).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le _).trans (d.jet_norm _))
  have h₁ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_first (s j) ⟨x,hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (d.jets (s j))).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le _).trans (d.jet_norm _))
  have h₂ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ d.normBound := by
    intro j x hx
    rw [← d.jet_second (s j) ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets (s j))) _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le _).trans (d.jet_norm _))
  apply L.contDiffOn_four_closed hn hr hB₀ hreg hγ
    d.normBound_pos.le d.normBound_pos.le hM₃ hM₄ h₀ h₁ h₂
  · intro j x hx
    obtain ⟨T,eT,hT⟩ := hthird (s j)
    rw [← eT ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hT
  · intro j x hx
    obtain ⟨T,eT,hT⟩ := hfourth (s j)
    rw [← eT ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hT
  · intro j x hx y hy
    obtain ⟨T,eT,hT⟩ := hthird (s j)
    rw [← eT ⟨x,hx⟩,← eT ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg dist_nonneg _))
  · intro j x hx y hy
    obtain ⟨T,eT,hT⟩ := hfourth (s j)
    rw [← eT ⟨x,hx⟩,← eT ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg dist_nonneg _))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ThirdHolderHalf ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance thirdHolderFirstGroup :
    NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance thirdHolderFirstSpace :
    NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance thirdHolderSecondGroup :
    NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance thirdHolderSecondSpace :
    NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance thirdHolderThirdGroup :
    NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance thirdHolderThirdSpace :
    NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance

theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_third_holder_fields_half
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (d.exponent/2),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y))) x) ∧ ‖T‖ ≤ M := by
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  refine ⟨2*R,mul_pos (by norm_num) hR,?_⟩
  intro a
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+a.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add a.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  exact exists_holder_field_half_of_bounds d.exponent_pos.le hR.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird a).1 x x.property)
    (fun x y => (hthird a).2 x x.property y y.property)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.UniformLimit ===
section
noncomputable section
open Set Module
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem BanachPathLimit.contDiffOn_four_closed_of_uniform_fourth
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    {β t : ℝ} {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfourth : ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+a.u y) M) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_holder_fields_half hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  obtain ⟨M,hM,hfourth⟩ := hfourth
  exact L.contDiffOn_four_closed_of_holder_fields hn d (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hreg
    (half_pos d.exponent_pos) hR.le hM.le hthird hfourth
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Compact ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem hasC4PathLimits_of_uniform_fourth
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfourth : ∃ M > 0, ∀ a : SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+a.u y) M) :
    HasC4PathLimits e lat d := by
  intro s t L
  exact L.contDiffOn_four_closed_of_uniform_fourth (by omega) hK d hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ hfourth
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Initial ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem contDiff_initialDensity_infty {n : ℕ}
    {B₀ r : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ ∞ B₀) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (initialDensity B₀ r) := by
  exact (OAI.LinearAlgebra.Moore.contDiff_mooreDet n ∞).comp
    (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_infty OAI.Analysis.Calculus.Quaternion.fourSlots (hB₀.add hr))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.UniformDefining ===
section
noncomputable section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem gradientMap_fourSlots_surjective {n : ℕ} :
    Function.Surjective (fun v : CoordinateSpace n 4 => OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v) := by
  intro z
  refine ⟨WithLp.toLp 2 (fun i : Fin n × Fin 4 =>
    ![(z i.1).re, (z i.1).imI, (z i.1).imJ, (z i.1).imK] i.2), ?_⟩
  funext i
  dsimp only
  rw [OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots]
  ext <;> rfl
theorem quaternionForm_one_gradient {n : ℕ} (v : CoordinateSpace n 4) :
    (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re =
      ‖v‖ ^ 2 := by
  rw [OAI.LinearAlgebra.Moore.quaternionForm_eq_dotProduct, Matrix.one_mulVec]
  change (quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re = _
  rw [quaternionPairing_gradient_re, real_inner_self_eq_norm_sq]
theorem compact_positive_quaternion_shift
    {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (A : X → Matrix (Fin n) (Fin n) Q) (hA : Continuous A)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      (OAI.LinearAlgebra.Moore.complexify (A x - c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  obtain ⟨c,hc,hlower⟩ := inversePrincipalSymbol_uniform_bound hn hK hne A hA hpos
  refine ⟨c,hc,fun x hx => ?_⟩
  have hH : (A x - c • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    (OAI.LinearAlgebra.Moore.isHermitian_of_complexify (hpos x hx).isHermitian).sub
      (by
        change (c • (1 : Matrix (Fin n) (Fin n) Q))ᴴ = c • 1
        rw [OAI.LinearAlgebra.Moore.quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one])
  apply (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff hH).mpr
  intro z
  obtain ⟨v,rfl⟩ := gradientMap_fourSlots_surjective z
  have h := hlower x hx v
  rw [quaternionForm_sub, quaternionForm_smul_matrix]
  change 0 ≤ (quaternionForm (A x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re -
    c * (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)).re
  rw [quaternionForm_one_gradient]
  exact sub_nonneg.mpr h
theorem uniform_defining_hessian_shift
    {n : ℕ} (hn : 1 ≤ n) {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
        c • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef := by
  have hcell : (latticeSublevelCell e lat K r).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨latticeRepresentative e lat x,
      latticeRepresentative_mem_sublevelCell e lat hrp hbounded hx⟩
  obtain ⟨c,hc,hshift⟩ := compact_positive_quaternion_shift hn
    (isCompact_latticeSublevelCell e lat hK hr.continuous) hcell
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    (fun x hx => hpos x hx.2)
  refine ⟨c,hc,fun x hx => ?_⟩
  have hy := latticeRepresentative_mem_sublevelCell e lat hrp hbounded hx
  have h := hshift (latticeRepresentative e lat x) hy
  rwa [(hrp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative x] at h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Data ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem nonempty_initialPathData
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    Nonempty (OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ (initialDensity B₀ r) F hΩK) := by
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hbase x hx) (hrpos x hx)
  obtain ⟨r₀,hr₀,hshift⟩ := uniform_defining_hessian_shift (by omega) e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded hne hrpos
  exact OAI.Analysis.PDE.Schauder.nonempty_interiorThirdPathData e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hrp hBp hp₀ hFp hbounded hne hreg hr₀ hpos₀ hpos hbase hdet hshift
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderQuaternionPeriodicity ===
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
theorem quaternionHessianField_latticePeriodic {n s : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {Ω K : Set (CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    LatticePeriodic e b
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots f))) := by
  apply OAI.Analysis.Normed.Function.Holder.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper (hf.quaternionHessian slots)
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
  exact quaternionHessianField_eq hΩ hΩK α slots f hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderHermitian ===
section
open Set
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
theorem quaternionHessianField_isHermitian {n s : ℕ}
    {Ω K : Set (CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (x : K) :
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f) x).IsHermitian := by
  let a := OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f)
  have hc := OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension a
  have hstar : Continuous (fun A : Matrix (Fin n) (Fin n) Q ↦ Aᴴ) := by fun_prop
  have hi : EqOn (fun y ↦ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y)ᴴ) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a) Ω := by
    intro y hy
    change (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y)ᴴ = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply a (hΩK hy)]
    have hH := quaternionHessian_isHermitian e
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ f).contDiffAt (hΩ.mem_nhds hy))
    simpa only [a, quaternionHessianField_eq hΩ hΩK α e f hy, Matrix.IsHermitian] using hH
  have hk := hi.of_subset_closure (hstar.comp_continuousOn hc) hc hΩK hKΩ
  change (a x)ᴴ = a x
  simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply a x.property] using hk x.property
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PositiveOpen ===
section
open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
theorem isOpen_positive_compact_family {Z P : Type*} [TopologicalSpace Z]
    [TopologicalSpace P] [CompactSpace P] (q : Z → P → ℝ)
    (hq : Continuous (fun p : Z × P ↦ q p.1 p.2)) :
    IsOpen {z | ∀ p, 0 < q z p} := by
  classical
  have hc : IsClosed (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have he : {z | ∀ p, 0 < q z p} =
      (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0})ᶜ := by
    ext z
    change (∀ p, 0 < q z p) ↔ ¬ z ∈ Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}
    constructor
    · intro hz ⟨⟨z', p⟩, hp, heq⟩
      change z' = z at heq
      subst z'
      exact (not_le_of_gt (hz p)) hp
    · intro hz p
      apply lt_of_not_ge
      intro hp
      exact hz ⟨(z, p), hp, rfl⟩
  rw [he]
  exact hc.isOpen_compl
theorem complexify_posDef_iff_unit_sphere {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : A.IsHermitian) :
    (OAI.LinearAlgebra.Moore.complexify A).PosDef ↔
      ∀ z ∈ sphere (0 : Fin n → Q) 1, 0 < (quaternionForm A z).re := by
  rw [OAI.LinearAlgebra.Moore.complexify_posDef_iff hA]
  constructor
  · intro h z hz
    apply h z
    intro hzero
    simp [hzero] at hz
  · intro h z hz
    let u : Fin n → Q := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
    have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    have hpos : 0 < (quaternionForm A u).re := h u (by simpa [mem_sphere, dist_zero_right] using hu)
    have hs := congrArg (fun q : Q ↦ q.re) (quaternionForm_smul_vector A ‖z‖ u)
    rw [hzu] at hs
    change (quaternionForm A z).re = ‖z‖ ^ 2 * (quaternionForm A u).re at hs
    rw [hs]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hpos
theorem isOpen_positive_hessian_on_compact {n : ℕ}
    {Ω K S : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (hS : IsCompact S) (hSK : S ⊆ K) :
    IsOpen {f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α | ∀ x : S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, hSK x.property⟩)).PosDef} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Q) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (X := K) (F := Matrix (Fin n) (Fin n) Q) (α := α)).comp
    (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots)
  let q : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α → (S × sphere (0 : Fin n → Q) 1) → ℝ :=
    fun f p ↦ (quaternionForm (J f ⟨p.1, hSK p.1.property⟩) p.2).re
  have hq : Continuous (fun p : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α ×
      (S × sphere (0 : Fin n → Q) 1) ↦ q p.1 p.2) := by
    have hJ : Continuous (fun p : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α ×
        (S × sphere (0 : Fin n → Q) 1) ↦ J p.1 ⟨p.2.1, hSK p.2.1.property⟩) :=
      continuous_eval.comp ((J.continuous.comp continuous_fst).prodMk (by fun_prop))
    exact continuous_quaternionForm_re hJ (by fun_prop)
  have hopen := isOpen_positive_compact_family q hq
  have he : {f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α | ∀ x : S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, hSK x.property⟩)).PosDef} = {f | ∀ p, 0 < q f p} := by
    ext f
    constructor
    · intro hf p
      exact (complexify_posDef_iff_unit_sphere _
        (quaternionHessianField_isHermitian hΩ hKΩ OAI.Analysis.Calculus.Quaternion.fourSlots f _)).mp (hf p.1)
          p.2 p.2.property
    · intro hf x
      apply (complexify_posDef_iff_unit_sphere _
        (quaternionHessianField_isHermitian hΩ hKΩ OAI.Analysis.Calculus.Quaternion.fourSlots f _)).mpr
      intro z hz
      exact hf (x, ⟨z, hz⟩)
  rw [he]
  exact hopen
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PositiveContinuation ===
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K S : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem periodicMooreDirichlet_positive_continuation
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (hS : IsCompact S) (hSK : S ⊆ K)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hu : ∀ x : S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hSK x.property⟩)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
      L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv
    ∀ᶠ g in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      (∀ x : S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
        (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + w.val)) ⟨x, hSK x.property⟩)).PosDef) ∧
      F w = g := by
  let U : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :=
    {w | ∀ x : S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + w.val)) ⟨x, hSK x.property⟩)).PosDef}
  have htranslate : Continuous (fun w :
      OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ↦ v + w.val) :=
    continuous_const.add continuous_subtype_val
  have hopen : IsOpen U := (isOpen_positive_hessian_on_compact
    (hΩK := hΩK) (α := α) hΩ hKΩ hS hSK).preimage htranslate
  exact periodicMooreDirichlet_image_mem_nhds hΩ hKΩ hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv u L hL
    (hopen.mem_nhds hu)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PositiveLattice ===
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω : Set (CoordinateSpace n 4)} {r : CoordinateSpace n 4 → ℝ}
  {hΩK : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P} {C : Set V}
theorem positive_hessian_iff_latticeCell
    (hΩ : IsOpen Ω) (hKΩ : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hrper : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    (∀ x : {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)).PosDef) ↔
    (∀ x : latticeSublevelCell e b C r,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, x.property.2⟩)).PosDef) := by
  constructor
  · exact fun h x ↦ h ⟨x, x.property.2⟩
  · intro h x
    let y := latticeRepresentative e b x
    have hy : y ∈ latticeSublevelCell e b C r :=
      latticeRepresentative_mem_sublevelCell e b hrper hbounded x.property
    have heq := (quaternionHessianField_latticePeriodic hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) OAI.Analysis.Calculus.Quaternion.fourSlots f hf).representative x
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ y =
      OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ (x : CoordinateSpace n 4) at heq
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hy.2, OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at heq
    rw [← heq]
    exact h ⟨y, hy⟩
theorem periodicMooreDirichlet_positive_lattice_continuation
    (hΩ : IsOpen Ω) (hKΩ : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hr : Continuous r) (hrper : LatticePeriodic e b r)
    (hC : IsCompact C) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hu : ∀ x : {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u = L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv
    ∀ᶠ g in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      (∀ x : {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
        (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + w.val)) x)).PosDef) ∧ F w = g := by
  have he := periodicMooreDirichlet_positive_continuation hΩ hKΩ
    (isCompact_latticeSublevelCell e b hC hr) inter_subset_right hΩper
    (hrper.comp (fun t ↦ t ≤ 0)) hα v hv u (fun x ↦ hu ⟨x, x.property.2⟩) L hL
  filter_upwards [he] with g hg
  obtain ⟨w, hw, hFw⟩ := hg
  refine ⟨w, ?_, hFw⟩
  apply (positive_hessian_iff_latticeCell hΩ hKΩ hΩper hrper hbounded (v + w.val) ?_).mpr hw
  change LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v + OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hv.add w.property.2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Boundary.Invertibility ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
section General
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem isOpen_derivative_invertible {F : X → Y} (hF : ContDiff ℝ 2 F) :
    IsOpen {x | (fderiv ℝ F x).IsInvertible} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hc : ContinuousAt (fderiv ℝ F) x := (hF.fderiv_right (m := 0) (by norm_num)).continuous.continuousAt
  obtain ⟨e, he⟩ := hx
  have hcont : ContinuousAt (fun y => (e.symm.toContinuousLinearMap).comp (fderiv ℝ F y)) x :=
    (ContinuousLinearMap.compL ℝ X Y X e.symm.toContinuousLinearMap).continuous.continuousAt.comp hc
  have h1 : (e.symm.toContinuousLinearMap).comp (fderiv ℝ F x) = 1 := by
    rw [← he]; ext v; simp
  have hnorm : ContinuousAt (fun y => ‖1 - (e.symm.toContinuousLinearMap).comp (fderiv ℝ F y)‖) x :=
    (continuousAt_const.sub hcont).norm
  filter_upwards [hnorm.eventually (gt_mem_nhds (by simpa [h1] using zero_lt_one))] with y hy
  let u : (X →L[ℝ] X)ˣ := Units.oneSub (1 - (e.symm.toContinuousLinearMap).comp (fderiv ℝ F y)) hy
  have hu : (u : X →L[ℝ] X) = (e.symm.toContinuousLinearMap).comp (fderiv ℝ F y) := by
    change 1 - (1 - (e.symm.toContinuousLinearMap).comp (fderiv ℝ F y)) = _
    abel
  refine ⟨{
    toFun := fderiv ℝ F y
    map_add' := (fderiv ℝ F y).map_add
    map_smul' := (fderiv ℝ F y).map_smul
    invFun := fun w => ((↑u⁻¹ : X →L[ℝ] X) (e.symm w))
    left_inv := fun v => by
      change ((↑u⁻¹ : X →L[ℝ] X) ((e.symm.toContinuousLinearMap.comp (fderiv ℝ F y)) v)) = v
      rw [← hu]
      exact congrArg (fun T : X →L[ℝ] X => T v) u.inv_mul
    right_inv := fun w => by
      apply e.symm.injective
      change ((e.symm.toContinuousLinearMap.comp (fderiv ℝ F y)) ((↑u⁻¹ : X →L[ℝ] X) (e.symm w))) = e.symm w
      rw [← hu]
      exact congrArg (fun T : X →L[ℝ] X => T (e.symm w)) u.mul_inv
    continuous_toFun := (fderiv ℝ F y).continuous
    continuous_invFun := (↑u⁻¹ : X →L[ℝ] X).continuous.comp e.symm.continuous
  }, rfl⟩
theorem eventually_derivative_invertible {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).IsInvertible :=
  (isOpen_derivative_invertible hF).eventually_mem hx
theorem inverse_branch_eventually_invertible {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) {G : Y → X}
    (hG : ContinuousAt G (F x)) (hGx : G (F x) = x)
    (hr : ∀ᶠ y in 𝓝 (F x), F (G y) = y) :
    ∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible := by
  have ht : Tendsto G (𝓝 (F x)) (𝓝 x) := by
    simpa only [ContinuousAt,hGx] using hG
  exact hr.and (ht.eventually (eventually_derivative_invertible hF hx))
theorem smooth_localInverse_with_invertible_derivative
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (x : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F x = L.toContinuousLinearMap) :
    ∃ G : Y → X, ContDiffAt ℝ ∞ G (F x) ∧ G (F x) = x ∧
      (∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible) ∧
      (∀ᶠ z in 𝓝 x, G (F z) = z) := by
  have hd : HasFDerivAt F L.toContinuousLinearMap x := by
    rw [← hL]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have hs := hF.contDiffAt.hasStrictFDerivAt' hd (by simp)
  let G := hF.contDiffAt.localInverse hd (by simp)
  have hG : ContDiffAt ℝ ∞ G (F x) := hF.contDiffAt.to_localInverse hd (by simp)
  have hGx : G (F x) = x := hF.contDiffAt.localInverse_apply_image hd (by simp)
  have hi : (fderiv ℝ F x).IsInvertible := by
    rw [hL]
    exact ⟨L,rfl⟩
  exact ⟨G,hG,hGx,inverse_branch_eventually_invertible (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hi hG.continuousAt hGx hs.eventually_right_inverse,hs.eventually_left_inverse⟩
end General
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance invertibleFirstGroup : NormedAddCommGroup (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance invertibleFirstSpace : NormedSpace ℝ (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance invertibleSecondGroup : NormedAddCommGroup
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance invertibleSecondSpace : NormedSpace ℝ
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
local instance invertibleHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance invertibleHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem periodicMooreDirichlet_invertible_neighborhood
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hinv : (fderiv ℝ
      (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u).IsInvertible) :
    ∃ O : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b),
      IsOpen O ∧ u ∈ O ∧ ∀ w ∈ O, (fderiv ℝ
        (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) w).IsInvertible := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hF : ContDiff ℝ 2 F :=
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  exact ⟨{w | (fderiv ℝ F w).IsInvertible},isOpen_derivative_invertible hF,hinv,
    fun _ hw ↦ hw⟩
omit [Fintype ι] in
theorem periodicMooreDirichlet_localInverse_invertible
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u =
      L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
    ∃ G : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b →
      OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      ContDiffAt ℝ ∞ G (F u) ∧ G (F u) = u ∧
      (∀ᶠ y in 𝓝 (F u), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible) ∧
      (∀ᶠ z in 𝓝 u, G (F z) = z) := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  dsimp only
  exact smooth_localInverse_with_invertible_derivative
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u L hL
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Isometry ===
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance firstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance firstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance secondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance firstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance firstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance secondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem first_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : Differentiable ℝ f) (x : E) :
    ‖fderiv ℝ (f ∘ L) x‖ ≤ ‖fderiv ℝ f (L x)‖ := by
  have he : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (L x)).comp L.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [he]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,L.norm_map] using (fderiv ℝ f (L x)).le_opNorm (L v)
theorem first_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x y : E) :
    ‖fderiv ℝ (f ∘ L) x-fderiv ℝ (g ∘ L) y‖ ≤
      ‖fderiv ℝ f (L x)-fderiv ℝ g (L y)‖ := by
  have hf' := ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hg' := ((hg (L y)).hasFDerivAt.comp y L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ L) x = _ at hf'
  change fderiv ℝ (g ∘ L) y = _ at hg'
  rw [hf',hg']
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖fderiv ℝ f (L x) (L v)-fderiv ℝ g (L y) (L v)‖ ≤ _
  simpa only [sub_apply,L.norm_map] using
    (fderiv ℝ f (L x)-fderiv ℝ g (L y)).le_opNorm (L v)
theorem second_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (L x)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
  intro v w
  exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w
theorem second_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x-fderiv ℝ (fderiv ℝ (g ∘ L)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (L x)-fderiv ℝ (fderiv ℝ g) (L y)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between g hg L.toContinuousLinearEquiv.toContinuousLinearMap y v w)
theorem first_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, Differentiable ℝ (u j)) (hf : Differentiable ℝ f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j ∘ L)) (fderiv ℝ (f ∘ L)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := first_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  simpa only [dist_eq_norm] using
    hn.trans_lt (by simpa only [dist_eq_norm] using hj (L x) ⟨x,hx,rfl⟩)
theorem second_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, ContDiff ℝ 2 (u j)) (hf : ContDiff ℝ 2 f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j ∘ L)))
      (fderiv ℝ (fderiv ℝ (f ∘ L))) atTop K := by
  refine (Metric.tendstoUniformlyOn_iff (α := E →L[ℝ] E →L[ℝ] ℝ)).mpr ?_
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := second_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  have hjx := hj (L x) ⟨x,hx,rfl⟩
  rw [dist_eq_norm] at hjx ⊢
  exact hn.trans_lt hjx
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.FourSlots ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_isometric_periodic_smooth_potential_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : E → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (v j)) ∧
      ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) := by
  let f' := f ∘ L.symm
  let e' := L.symm.toContinuousLinearEquiv.trans e
  have hf' : ContDiff ℝ 3 f' := hf.comp L.symm.contDiff
  have hp' : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e' b f' := by
    intro x l
    simpa [e',f'] using hfp (L.symm x) l
  have heq : f' ∘ L = f := by funext x; simp [f']
  obtain ⟨u,hu,hup,hudata⟩ := exists_periodic_smooth_potential_approximation e' b f' hf' hp' hα hα1
  refine ⟨fun j ↦ u j ∘ L,fun j ↦ (hu j).comp L.contDiff,?_,?_⟩
  · intro j x l
    have h := hup j (L x) l
    simpa [e'] using h
  · intro K hK
    obtain ⟨h₀,h₁,h₂,B,hB,hB₀,hB₁,hB₂,hBH⟩ := hudata (L '' K) (hK.image L.continuous)
    refine ⟨?_,?_,?_,B,hB,?_,?_,?_,?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₀ ε hε] with j hj
      intro x hx
      simpa [f'] using hj (L x) ⟨x,hx,rfl⟩
    · have h := first_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).differentiable (by simp)) (hf'.differentiable (by norm_num)) h₁
      rwa [heq] at h
    · have h := second_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hf'.of_le (by norm_num)) h₂
      rwa [heq] at h
    · intro j x hx
      exact hB₀ j (L x) ⟨x,hx,rfl⟩
    · intro j x hx
      exact (first_fderiv_isometric_norm_le L (u j) ((hu j).differentiable (by simp)) x).trans
        (hB₁ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx
      exact (second_fderiv_isometric_norm_le L (u j) ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x).trans
        (hB₂ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx y hy
      apply (second_fderiv_isometric_sub_norm_le L (u j) (u j)
        ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x y).trans
      simpa only [L.isometry.dist_eq] using hBH j (L x) ⟨x,hx,rfl⟩ (L y) ⟨y,hy,rfl⟩
theorem exists_fourSlot_periodic_smooth_potential_approximation {n : ℕ}
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (v j)) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) :=
  exists_isometric_periodic_smooth_potential_approximation (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n) e b f hf hfp hα hα1
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Cofactor ===
section
open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance coefficientFirstNormedGroup : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientFirstNormedSpace : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientSecondNormedGroup : NormedAddCommGroup
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientSecondNormedSpace : NormedSpace ℝ
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem quaternionHessian_composition_approximation
    (Φ : Matrix (Fin n) (Fin n) (Quaternion ℝ) → G) (hΦ : ContDiff ℝ 1 Φ)
    (u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hf : ContDiff ℝ 2 f) {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (hc : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop K)
    {B α : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ B)
    (hh : ∀ j x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u j)) x-fderiv ℝ (fderiv ℝ (u j)) y‖ ≤ B*dist x y^α) :
    TendstoUniformlyOn (fun j x ↦ Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ K → ‖Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, x ∈ K → ∀ y, y ∈ K →
        ‖Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-Φ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖
          ≤ C*dist x y^α) := by
  let J := OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots
  have hfD : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hfD.continuousOn
  have huR j x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ max B M :=
    (hu j x hx).trans (le_max_left _ _)
  have hfR x (hx : x ∈ K) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max B M :=
    (hM x hx).trans (le_max_right _ _)
  exact smooth_composition_uniform_holder (Φ ∘ J) (hΦ.comp J.contDiff)
    (fun j ↦ fderiv ℝ (fderiv ℝ (u j))) (fderiv ℝ (fderiv ℝ f)) hc
    (hB.trans (le_max_left _ _)) hB huR hfR hh
theorem contDiff_quaternionHessian_smooth
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hD₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by simp)
  exact (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.comp hD₂
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_smooth_cofactor_approximation
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      (∀ j, ContDiff ℝ ∞ (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))) ∧
      (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))) ∧
      (∀ j x q, (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_fourSlot_periodic_smooth_potential_approximation e b f hf hfp hα hα1
  refine ⟨u,hu,hup,?_,?_,?_,?_⟩
  · intro j
    exact (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n ∞).comp (contDiff_quaternionHessian_smooth (hu j))
  · intro j
    exact ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
  · intro j x q
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_divergence ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x q
  · intro K hK
    obtain ⟨_,_,hc,B,hB,_,_,hBD,hBH⟩ := hdata K hK
    obtain ⟨hcM,M,hM,hMB,hMH⟩ := quaternionHessian_composition_approximation
      OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 1) u f (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
    obtain ⟨hcA,A,hA,hAB,hAH⟩ := quaternionHessian_composition_approximation
      OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) u f (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
    refine ⟨hcM,hcA,M+A,by positivity,?_,?_,?_,?_⟩
    · exact fun j x hx ↦ (hMB j x hx).trans (by linarith)
    · exact fun j x hx ↦ (hAB j x hx).trans (by linarith)
    · intro j x hx y hy
      exact (hMH j x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
    · intro j x hx y hy
      exact (hAH j x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Positive ===
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
theorem compact_positive_cofactor_lower {n : ℕ} (hn : 1 ≤ n)
    {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hK : IsCompact K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K, ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
      lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v) := by
  by_cases hne : K.Nonempty
  · have hA : Continuous (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) :=
      (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
    apply OAI.Analysis.PDE.Dirichlet.uniform_positive_quadratic_lower hK hne (OAI.Analysis.PDE.Dirichlet.fourSlot_unitSphere_nonempty hn)
      (fun x v ↦ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    · exact (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd)).continuousOn
    · intro x hx v hv
      rw [OAI.Analysis.PDE.Dirichlet.detRealOperator_symbol_eq_log _ (hpos x hx)]
      exact mul_pos (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx))
        (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol_pos _ (hpos x hx) v hv)
    · intro x hx t v
      simp only [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
      ring
  · exact ⟨1,zero_lt_one,fun x hx ↦ (hne ⟨x,hx⟩).elim⟩
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.Bilinear ===
section
open Set InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mooreRealMatrix_bilinear {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v w : CoordinateSpace n 4) :
    (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (w : Fin n × Fin 4 → ℝ)) =
      inner ℝ v (detRealOperator A w) := by
  have hv := mooreRealMatrix_dotProduct A v
  have hw := mooreRealMatrix_dotProduct A w
  have hs := mooreRealMatrix_dotProduct A (v + w)
  simp only [star_trivial] at hv hw hs
  change ((v : Fin n × Fin 4 → ℝ) + (w : Fin n × Fin 4 → ℝ)) ⬝ᵥ
    (mooreRealMatrix A *ᵥ ((v : Fin n × Fin 4 → ℝ) + (w : Fin n × Fin 4 → ℝ))) =
      inner ℝ (v + w) (detRealOperator A (v + w)) at hs
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, map_add,
    inner_add_left, inner_add_right] at hs
  have hm : (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (w : Fin n × Fin 4 → ℝ)) =
      (w : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij := congr_fun (congr_fun (mooreRealMatrix_isSymm A).eq j) i
    simp only [Matrix.transpose_apply] at hij
    rw [hij]; ring
  have ht : inner ℝ w (detRealOperator A v) = inner ℝ v (detRealOperator A w) := by
    calc
      inner ℝ w (detRealOperator A v) = inner ℝ (detRealOperator A v) w :=
        real_inner_comm _ _
      _ = _ := detRealOperator_isSymmetric A v w
  linarith
theorem mooreRealMatrix_bilinear_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v w : CoordinateSpace n 4) :
    (∑ p, ∑ q, mooreRealMatrix A p q * v p * w q) =
      inner ℝ v (detRealOperator A w) := by
  rw [← mooreRealMatrix_bilinear]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring
theorem operatorCoordinateMatrix_detRealOperator {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) :
    operatorCoordinateMatrix (detRealOperator A) = mooreRealMatrix A := by
  apply Matrix.ext
  intro p q
  have h := mooreRealMatrix_bilinear A (coordinateVector q) (coordinateVector p)
  have he : (coordinateVector q : Fin n × Fin 4 → ℝ) ⬝ᵥ
      (mooreRealMatrix A *ᵥ (coordinateVector p : Fin n × Fin 4 → ℝ)) =
        mooreRealMatrix A q p := by
    simp [dotProduct, Matrix.mulVec, coordinateVector, PiLp.single_apply]
  rw [he] at h
  change inner ℝ (detRealOperator A (coordinateVector p)) (coordinateVector q) = _
  rw [real_inner_comm, ← h]
  exact congrFun (congrFun (mooreRealMatrix_isSymm A) p) q
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.CoefficientMooreSmooth ===
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.Coefficients
theorem toEuclideanCLM_mooreRealMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A) =
      detRealOperator A := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro w
  simpa only [Matrix.inner_toEuclideanCLM,star_trivial] using mooreRealMatrix_bilinear A w v
theorem contDiff_toEuclideanCLM_mooreRealMatrix (n : ℕ) (q : ℕ∞ω) :
    ContDiff ℝ q (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
      Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A)) := by
  simpa only [toEuclideanCLM_mooreRealMatrix] using contDiff_detRealOperator n q
theorem contDiff_smooth_mooreCoefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) :=
  (contDiff_toEuclideanCLM_mooreRealMatrix n ∞).comp (OAI.Analysis.Calculus.Coefficients.contDiff_quaternionHessian_smooth hψ)
variable {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem LatticePeriodic.mooreCoefficient
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : LatticePeriodic e b ψ) :
    LatticePeriodic e b (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) :=
  (hψ.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp
    (fun A ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (mooreRealMatrix A))
theorem smooth_mooreCoefficient_elliptic_neighborhood
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ O : Set (CoordinateSpace n 4), ∃ lam : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧
      ∀ x ∈ O, ∀ v : CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v
          (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
            (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) v) := by
  let A := fun x ↦ detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let S := latticeSublevelCell e b K r
  have hS : IsCompact S := isCompact_latticeSublevelCell e b hK hr
  have hAc : Continuous A :=
    (contDiff_detRealOperator n ∞).continuous.comp (OAI.Analysis.Calculus.Coefficients.contDiff_quaternionHessian_smooth hψ).continuous
  have hAp : LatticePeriodic e b A := (hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp detRealOperator
  obtain ⟨lam,hlam,hell⟩ := OAI.Analysis.Calculus.Coefficients.compact_positive_cofactor_lower hn hS ψ (hψ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (fun x hx ↦ hpos x hx.2)
  have hc : TendstoUniformlyOn (fun _ : ℕ ↦ A) A atTop (cthickening 1 S) := by
    refine (Metric.tendstoUniformlyOn_iff (α := CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4)).mpr ?_
    intro ε hε
    exact Eventually.of_forall (fun j x hx ↦ by simpa using hε)
  obtain ⟨O,hO,hDO,N,hN⟩ := OAI.Analysis.Calculus.Coefficients.periodic_elliptic_neighborhood e b A hAc (fun _ : ℕ ↦ A)
    (fun _ ↦ hAp) hS (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    hc hlam hell
  refine ⟨O,lam/2,hO,hDO,by positivity,?_⟩
  intro x hx v
  simpa only [toEuclideanCLM_mooreRealMatrix] using hN N le_rfl x hx v
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.GlobalSchauderCoefficient ===
section
open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
theorem inner_operator_upper_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) {M : ℝ} (hA : ‖A‖ ≤ M) (v : E) :
    inner ℝ v (A v) ≤ M * ‖v‖ ^ 2 := by
  calc
    inner ℝ v (A v) ≤ |inner ℝ v (A v)| := le_abs_self _
    _ ≤ ‖v‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (M * ‖v‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v)))
      (norm_nonneg v)
    _ = M * ‖v‖ ^ 2 := by ring
theorem continuous_moore_schauder_coefficient {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun x => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) :=
  (contDiff_detRealOperator n 0).continuous.comp
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
theorem moore_schauder_coefficient_symmetric {n : ℕ}
    (ψ : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) :
    (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).toLinearMap.IsSymmetric :=
  detRealOperator_isSymmetric _
theorem moore_schauder_coefficient_quadratic_bounds {n : ℕ}
    (ψ : CoordinateSpace n 4 → ℝ) {D : Set (CoordinateSpace n 4)} {lam M : ℝ}
    (hlower : ∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v
        (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v))
    (hupper : ∀ x ∈ D, ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ ≤ M) :
    ∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v
        (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v) ∧
      inner ℝ v (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v) ≤ M * ‖v‖ ^ 2 := by
  intro x hx v
  exact ⟨hlower x hx v, inner_operator_upper_of_norm_le _ (hupper x hx) v⟩
theorem ellipticTrace_eq_of_moore_jet_equation {n : ℕ}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU2 : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (F : CoordinateSpace n 4 → ℝ)
    (heq : ∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x) = F x) :
    ∀ x ∈ D, OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => detRealOperator (A y)) u x = F x := by
  intro x hx
  rw [detRealOperator_linearization A hu x]
  have h := heq ⟨x, hx⟩
  rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots U u ⟨x, hx⟩
    (hU2 ⟨x, hx⟩)] at h
  exact h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.PeriodicMooreBarrierPositive ===
section
open Set Filter Module Metric
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem eventually_positive_of_compact_uniform_limit
    {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X} (hK : IsCompact K)
    (A : ℕ → X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (B : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : ∀ j, ContinuousOn (A j) K) (hB : ContinuousOn B K)
    (hHerm : ∀ j x, x ∈ K → (A j x).IsHermitian)
    (hpos : ∀ x, x ∈ K → (OAI.LinearAlgebra.Moore.complexify (B x)).PosDef)
    (hc : TendstoUniformlyOn A B atTop K) :
    ∀ᶠ j in atTop, ∀ x, x ∈ K → (OAI.LinearAlgebra.Moore.complexify (A j x)).PosDef := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (sphere (0 : Fin n → Quaternion ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let a : ℕ → K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    fun j ↦ BoundedContinuousFunction.mkOfCompact ⟨_, (hA j).domRestrict⟩
  let b : K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hB.domRestrict⟩
  have hab : Tendsto a atTop (𝓝 b) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc ε hε] with j hj
    intro x
    exact hj x x.property
  let q : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) →
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) → ℝ :=
    fun f p ↦ (OAI.Analysis.PDE.Dirichlet.quaternionForm (f p.1) p.2).re
  have hq : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
      (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ q p.1 p.2) := by
    have heval : Continuous (fun p : (K →ᵇ Matrix (Fin n) (Fin n) (Quaternion ℝ)) ×
        (K × sphere (0 : Fin n → Quaternion ℝ) 1) ↦ p.1 p.2.1) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact OAI.Analysis.PDE.Dirichlet.continuous_quaternionForm_re heval (by fun_prop)
  have hopen := OAI.Analysis.PDE.Dirichlet.isOpen_positive_compact_family q hq
  have hb : b ∈ {z | ∀ p, 0 < q z p} := by
    intro p
    exact (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _
      (OAI.LinearAlgebra.Moore.isHermitian_of_complexify (hpos p.1 p.1.property).isHermitian)).mp
        (hpos p.1 p.1.property) p.2 p.2.property
  filter_upwards [hab (hopen.mem_nhds hb)] with j hj
  intro x hx
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ (hHerm j x hx)).mpr
  intro z hz
  exact hj (⟨x, hx⟩, ⟨z, hz⟩)
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.PeriodicMooreBarrierApproximation ===
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_smooth_hessian_cofactor_approximation
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
          (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop K ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
              OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_fourSlot_periodic_smooth_potential_approximation
    e b f hf hfp hα hα1
  refine ⟨u,hu,hup,?_⟩
  intro K hK
  obtain ⟨_,_,hc,B,hB,_,_,hBD,hBH⟩ := hdata K hK
  have hH := (quaternionHessian_composition_approximation
    (fun H : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ H) contDiff_id u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH).1
  obtain ⟨hcM,M,hM,hMB,hMH⟩ := quaternionHessian_composition_approximation
    OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  obtain ⟨hcA,A,hA,hAB,hAH⟩ := quaternionHessian_composition_approximation
    OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) u f
    (hf.of_le (by norm_num)) hK hc hB.le hBD hBH
  refine ⟨hH,hcM,hcA,M+A,by positivity,?_,?_,?_,?_⟩
  · exact fun j x hx ↦ (hMB j x hx).trans (by linarith)
  · exact fun j x hx ↦ (hAB j x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx y hy
    exact (hAH j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.PeriodicMooreBarrierAdmissible ===
section
open Set Filter Module Metric InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_admissible_cofactor_approximation
    (hn : 1 ≤ n) (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ, ∃ O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ∃ lam C : ℝ,
      IsOpen O ∧ {x | r x ≤ 0} ⊆ O ∧ 0 < lam ∧ 0 < C ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) ∧
      (∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) ∧
      (∀ j x q, (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∧
      (∀ j x, x ∈ O → ∀ v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4,
        lam*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) v)) ∧
      (∀ j x, r x ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      (∀ j x, r x ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)-
          OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) y)‖ ≤ C*dist x y^α) ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) atTop {x | r x ≤ 0} := by
  obtain ⟨u,hu,hup,hdata⟩ := exists_periodic_smooth_hessian_cofactor_approximation
    e b f hf hfp hα hα1
  let a := fun j x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
  let A := fun x ↦ OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)
  have hap j : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j) := ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.detRealOperator
  have hAp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b A := (hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.detRealOperator
  have hAc : Continuous A :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hf).continuous
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨Npos,hNpos⟩ := eventually_atTop.1
    (eventually_positive_of_compact_uniform_limit hS
      (fun j ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f)
      (fun j ↦ (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).continuousOn)
      (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hf.of_le (by norm_num))).continuousOn
      (fun j x _ ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots ((hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffAt)
      (fun x hx ↦ hpos x hx.2) (hdata S hS).1)
  have hpositive j (hj : Npos ≤ j) x (hx : r x ≤ 0) :
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef := by
    have h := hNpos j hj (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)
      (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    rwa [((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative] at h
  obtain ⟨lam,hlam,hell⟩ := compact_positive_cofactor_lower hn hS f hf
    (fun x hx ↦ hpos x hx.2)
  obtain ⟨O,hO,hDO,Nell,hNell⟩ := periodic_elliptic_neighborhood e b A hAc a hap hS
    (fun x hx ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)
    (hdata (cthickening 1 S) hS.cthickening).2.2.1 hlam hell
  obtain ⟨C,hC,hCB,hCH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded a hap hα (by
    intro T hT
    obtain ⟨_,_,_,B,hB,_,hB₀,_,hBH⟩ := hdata T hT
    exact ⟨B,hB,hB₀,hBH⟩)
  have hmp j : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)) :=
    ((hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix
  obtain ⟨M,hM,hMB,hMH⟩ := periodic_global_bound_holder_of_compact_bounds e b hK hr hrp hbounded
    (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)) hmp hα (by
      intro T hT
      obtain ⟨_,_,_,B,hB,hB₀,_,hBH,_⟩ := hdata T hT
      exact ⟨B,hB,hB₀,hBH⟩)
  have hcH := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j ↦ OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f)
    (fun j ↦ (hup j).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) (hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) (hdata S hS).1
  have hcA := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded a A hap hAp (hdata S hS).2.2.1
  have hcM := periodic_tendstoUniformlyOn_sublevel e b hrp hbounded
    (fun j x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
    (fun x ↦ OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) hmp
    ((hfp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp OAI.Analysis.PDE.Dirichlet.mooreRealMatrix) (hdata S hS).2.1
  let N := max Npos Nell
  refine ⟨fun j ↦ u (N+j),O,lam/2,C+M,hO,hDO,by positivity,by positivity,
    fun j ↦ hu (N+j),fun j ↦ hup (N+j),?_,?_,?_,?_,?_,?_,?_,
    tendstoUniformlyOn_nat_add hcH N,tendstoUniformlyOn_nat_add hcA N,
    tendstoUniformlyOn_nat_add hcM N⟩
  · intro j x hx
    exact hpositive (N+j) (by dsimp [N]; omega) x hx
  · intro j x q
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_divergence ((hu (N+j)).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x q
  · intro j x hx v
    exact hNell (N+j) (by dsimp [N]; omega) x hx v
  · intro j x hx
    exact (hCB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hCH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · intro j x hx
    exact (hMB (N+j) x hx).trans (by linarith)
  · intro j x hx y hy
    exact (hMH (N+j) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.MooreBarrier ===
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem abs_matrix_pairing_le {I : Type*} [Fintype I]
    (A R : Matrix I I ℝ) :
    |∑ i, ∑ j, A i j * R i j| ≤ (Fintype.card I : ℝ)^2 * ‖A‖ * ‖R‖ := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, |A i j * R i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : I, ∑ _j : I, ‖A‖ * ‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul
        ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
        ((norm_le_pi_norm (R i) j).trans (norm_le_pi_norm R i))
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring
theorem abs_mooreLinearization_sub_le {n : ℕ}
    (A B : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r) (x : CoordinateSpace n 4) :
    |mooreLinearization A r x - mooreLinearization B r x| ≤
      (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
        ‖mooreRealMatrix (A x) - mooreRealMatrix (B x)‖ * ‖realHessian r x‖ := by
  rw [← mooreRealMatrix_linearization_at A hr.contDiffAt,
    ← mooreRealMatrix_linearization_at B hr.contDiffAt]
  change |(∑ p, ∑ q, mooreRealMatrix (A x) p q * realHessian r x p q) -
    (∑ p, ∑ q, mooreRealMatrix (B x) p q * realHessian r x p q)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  exact abs_matrix_pairing_le _ _
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_moore_defining_positive_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
  by_cases hne : ({x | r x ≤ 0} : Set (CoordinateSpace n 4)).Nonempty
  · have hp : Continuous (fun x : CoordinateSpace n 4 ↦
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) :=
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ).prodMk
        (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    have hc : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r) :=
      (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp
        (f := fun x : CoordinateSpace n 4 ↦
          (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) hp
    apply exists_lattice_positive_lower e lat hK hr.continuous hrp hbounded hne hc.continuousOn
    · intro x l
      unfold mooreLinearization
      rw [(hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) x l, (hrp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots) x l]
    · intro x hx
      apply OAI.LinearAlgebra.Moore.mooreDifferential_pos_of_posDef _ _ (hψpos x hx) (hrpos x hx).posSemidef
      intro hz
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hh := (hrpos x hx).det_pos
      simp only [hz, OAI.LinearAlgebra.Moore.complexify_zero, Matrix.det_zero, lt_self_iff_false] at hh
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
theorem eventually_periodic_moore_defining_lower
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ x, r x ≤ 0 →
      c ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) r x := by
  obtain ⟨c, hcpos, hcmin⟩ := periodic_moore_defining_positive_lower hn e lat hK
    hr hrp hbounded hψ hψp hrpos hψpos
  have hRp : LatticePeriodic e lat (realHessian r) := by
    intro x l
    unfold realHessian
    rw [hrp.fderiv.fderiv x l]
  obtain ⟨M, hM, hRM⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    (continuous_realHessian hr).continuousOn hRp
  let D : ℝ := (Fintype.card (Fin n × Fin 4) : ℝ)^2 * M + 1
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hc (c / (2 * D)) (by positivity))
  refine ⟨c/2, by positivity, N, ?_⟩
  intro j hj x hx
  have he : ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
      mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ < c / (2 * D) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN j hj x hx
  have hb := abs_mooreLinearization_sub_le (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j))
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) hr x
  have hbound : |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) r x -
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x| ≤ c/2 := by
    calc
      _ ≤ (Fintype.card (Fin n × Fin 4) : ℝ)^2 *
          ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ * M :=
        hb.trans (mul_le_mul_of_nonneg_left (hRM x hx) (by positivity))
      _ ≤ D * ‖mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
            mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ := by
        dsimp [D]
        nlinarith [norm_nonneg (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) -
          mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))]
      _ ≤ D * (c / (2 * D)) := mul_le_mul_of_nonneg_left he.le hD.le
      _ = c/2 := by field_simp
  have hbase := hcmin x hx
  have habs := (abs_le.mp hbound).1
  linarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.MooreBarrierBound ===
section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_moore_C0_bound_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ),
      (∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) →
      (∀ x, r x < 0 → c ≤ mooreLinearization A r x) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨R, hR, hRb⟩ := exists_lattice_norm_bound e lat hK hr.continuous hrp hbounded
    hr.continuous.continuousOn hrp
  refine ⟨R/c, div_pos hR hc, ?_⟩
  intro A hA hAr G hG f hf hfp hf0 hLf x hx
  have hbound := moore_linearized_barrier_estimate_lattice e lat hK hr hf hrp hfp
    hbounded hA (B := 0) (c := G/c) (fun y hy ↦ ?_)
    (fun y hy ↦ hc.trans_le (hAr y hy)) (fun y hy ↦ by simp [hf0 y hy]) x hx
  · calc
      |f x| ≤ 0 - (G/c) * r x := hbound
      _ = (G/c) * (-r x) := by ring
      _ ≤ (G/c) * R := mul_le_mul_of_nonneg_left
        ((neg_le_abs (r x)).trans (hRb x hx)) (div_nonneg hG hc.le)
      _ = (R/c)*G := by ring
  · calc
      |mooreLinearization A f y| ≤ G := hLf y hy
      _ = (G/c)*c := (div_mul_cancel₀ G hc.ne').symm
      _ ≤ (G/c)*mooreLinearization A r y :=
        mul_le_mul_of_nonneg_left (hAr y hy) (div_nonneg hG hc.le)
theorem eventually_periodic_moore_C0_bound
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e lat ψ)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hc : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      (∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) →
      ∀ G : ℝ, 0 ≤ G → ∀ f : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 f → LatticePeriodic e lat f →
      (∀ x, r x = 0 → f x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j)) f x| ≤ G) →
      ∀ x, r x ≤ 0 → |f x| ≤ B * G := by
  obtain ⟨c, hcc, N, hN⟩ := eventually_periodic_moore_defining_lower hn e lat hK hr hrp
    hbounded hψ hψp hrpos hψpos u hc
  obtain ⟨B, hB, hBd⟩ := periodic_moore_C0_bound_of_barrier e lat hK hr hrp hbounded hcc
  exact ⟨B, hB, N, fun j hj hpos ↦ hBd _ hpos (fun x hx ↦ hN j hj x hx.le)⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SmoothJetEquation ===
section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
theorem continuous_equality_on_regular_closed_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r f g : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x, r x < 0 → f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  have hcl := OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r hr hreg
  intro x hx
  have hxcl : x ∈ closure ({x | r x < 0} : Set E) := by
    rw [hcl]
    exact hx
  exact closure_minimal (s := {x | r x < 0})
    (t := {x | f x = g x}) heq (isClosed_eq hf hg) hxcl
theorem mooreLinearization_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x) :
    ∀ x, r x ≤ 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x := by
  have hp : Continuous (fun x : CoordinateSpace n 4 ↦
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) :=
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ).prodMk
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hc : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u) :=
    (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp
      (f := fun x : CoordinateSpace n 4 ↦
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) hp
  exact continuous_equality_on_regular_closed_sublevel hr hreg hc hF heq
theorem mooreDet_on_closed_sublevel {n : ℕ}
    {r u F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = F x) :
    ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = F x :=
  continuous_equality_on_regular_closed_sublevel hr hreg (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu) hF heq
theorem mooreLinearization_C2Holder_on_closed_sublevel {n : ℕ}
    {r ψ u F : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (hF : Continuous F)
    (heq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = F x)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) :
    ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x := by
  intro x
  rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots v u x (hv x)]
  exact mooreLinearization_on_closed_sublevel hr hreg hψ hu hF heq x x.property
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SmoothMooreJet ===
section
open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem periodic_moore_C2Holder_jet_of_solution
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r ψ u g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (hg : Continuous g)
    (hueq : ∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
        (∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = g x) := by
  obtain ⟨v, C, hC, hvnorm, hv0, hv1, hv2, hv⟩ :=
    exists_periodic_dirichlet_C2Holder_jet e lat hK hr.continuous hrp hbounded
      (hΩD := hΩD) u hu hup hu0 hα hα1
  refine ⟨v, hv, C, hC, hvnorm, hv0, hv1, hv2, ?_⟩
  exact mooreLinearization_C2Holder_on_closed_sublevel hr hreg hψ
    (hu.of_le (by norm_num)) hg hueq v hv2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.Flux ===
section
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder
variable {I : Type*} [Fintype I] [DecidableEq I]
public def indexedFlux (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1))
public def indexedDivergence (H : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1)
theorem contDiff_indexedFlux
    {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (indexedFlux A u) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  change ContDiff ℝ 1 (L ∘ fun x i ↦
    ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1))
  apply L.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
theorem indexedDivergence_flux
    {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ}
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ I) :
    indexedDivergence (indexedFlux A u) x =
      indexedNondivergenceOperator A u x +
        ∑ j, (∑ i, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have ha (i j : I) : DifferentiableAt ℝ (fun y ↦ A y i j) x :=
    (contDiff_pi.mp (contDiff_pi.mp hA i) j).differentiable one_ne_zero x
  have hg (j : I) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    (hd.clm_apply contDiff_const).differentiable one_ne_zero x
  have he (i : I) :
      fderiv ℝ (fun y ↦ indexedFlux A u y i) x (EuclideanSpace.single i 1) =
        ∑ j, (A x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    change fderiv ℝ (fun y ↦ ∑ j, A y i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) x _ = _
    have hs : fderiv ℝ (fun y ↦ ∑ j, A y i j *
        fderiv ℝ u y (EuclideanSpace.single j 1)) x =
        ∑ j, fderiv ℝ (fun y ↦ A y i j *
          fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
      fderiv_fun_sum (u := Finset.univ)
        (A := fun j y ↦ A y i j * fderiv ℝ u y (EuclideanSpace.single j 1))
        (fun j _ ↦ (ha i j).mul (hg j))
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (ha i j) (hg j)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x _ _ (hd.differentiable one_ne_zero x)]
    ring
  unfold indexedDivergence
  simp_rw [he, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
theorem moore_flux_divergence {n : ℕ} {ψ u : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u) (x : CoordinateSpace n 4) :
    indexedDivergence
      (indexedFlux (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) u) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x := by
  have hA : ContDiff ℝ 1
      (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  rw [indexedDivergence_flux hA hu]
  have hz (j : Fin n × Fin 4) :
      (∑ i, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) i j)
        x (EuclideanSpace.single i 1)) = 0 := mooreRealMatrix_divergence hψ x j
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
  exact mooreRealMatrix_linearization_at _ hu.contDiffAt
theorem indexedFlux_congr_germ
    {A B : EuclideanSpace ℝ I → Matrix I I ℝ} {u v : EuclideanSpace ℝ I → ℝ}
    {x : EuclideanSpace ℝ I} (hA : A =ᶠ[𝓝 x] B) (hu : u =ᶠ[𝓝 x] v) :
    indexedFlux A u =ᶠ[𝓝 x] indexedFlux B v := by
  filter_upwards [hA, hu.eventuallyEq_nhds] with y hy hv
  simp only [indexedFlux, hy, hv.fderiv_eq]
theorem indexedDivergence_congr_germ
    {H G : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : EuclideanSpace ℝ I}
    (h : H =ᶠ[𝓝 x] G) : indexedDivergence H x = indexedDivergence G x := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y ↦ H y i) =ᶠ[𝓝 x] (fun y ↦ G y i) := h.fun_comp (fun z ↦ z i)
  rw [hi.fderiv_eq]
theorem moore_flux_divergence_at {n : ℕ} {ψ u : CoordinateSpace n 4 → ℝ}
    {x : CoordinateSpace n 4} (hψ : ContDiffAt ℝ 3 ψ x) (hu : ContDiffAt ℝ 2 u x) :
    indexedDivergence
      (indexedFlux (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) u) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x := by
  obtain ⟨Ψ, hΨ, heΨ⟩ := exists_contDiff_extension_near_point hψ
  obtain ⟨v, hv, hev⟩ := exists_contDiff_extension_near_point hu
  have hH : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots Ψ =ᶠ[𝓝 x] quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ := by
    filter_upwards [heΨ.eventuallyEq_nhds] with y hy
    exact quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy
  have hflux := indexedFlux_congr_germ
    (hH.fun_comp (fun a ↦ mooreRealMatrix a)) hev
  simp only [Function.comp_def] at hflux
  rw [← indexedDivergence_congr_germ hflux, moore_flux_divergence hΨ hv]
  unfold mooreLinearization
  rw [hH.self_of_nhds, quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hev]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CellTransport ===
section
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion
variable {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
public def cellEuclideanReindex (e : Fin (m + 1) ≃ I) :
    OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.trans
    (coordinateReindex e).toContinuousLinearEquiv
@[simp] theorem cellEuclideanReindex_single (e : Fin (m + 1) ≃ I) (i : Fin (m + 1)) :
    cellEuclideanReindex e (Pi.single i 1) = EuclideanSpace.single (e i) 1 := by
  change coordinateReindex e (EuclideanSpace.single i 1) = _
  exact coordinateReindex_single e i 1
omit [DecidableEq I] in
@[simp] theorem coordinateReindex_apply_image (e : Fin (m + 1) ≃ I)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (m + 1)) : coordinateReindex e v (e i) = v i := by
  change v (e.symm (e i)) = v i
  rw [e.symm_apply_apply]
omit [DecidableEq I] in
@[simp] theorem coordinateReindex_symm_apply_coordinate (e : Fin (m + 1) ≃ I)
    (v : EuclideanSpace ℝ I) (i : Fin (m + 1)) : coordinateReindex e.symm v i = v (e i) := rfl
theorem cellGradient_comp_reindex (e : Fin (m + 1) ≃ I)
    {u : EuclideanSpace ℝ I → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellEuclideanReindex e x)) (i : Fin (m + 1)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x i =
      fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single (e i) 1) := by
  change fderiv ℝ (u ∘ cellEuclideanReindex e) x (Pi.single i 1) = _
  rw [fderiv_comp x hu (cellEuclideanReindex e).differentiableAt,
    (cellEuclideanReindex e).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    cellEuclideanReindex_single]
public def cellMatrixCoefficient (e : Fin (m + 1) ≃ I)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
    (fun i j ↦ A (cellEuclideanReindex e x) (e i) (e j))
theorem cellMatrixCoefficient_gradient (e : Fin (m + 1) ≃ I)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    {u : EuclideanSpace ℝ I → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellEuclideanReindex e x)) :
    cellMatrixCoefficient e A x (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x) =
      coordinateReindex e.symm (indexedFlux A u (cellEuclideanReindex e x)) := by
  apply PiLp.ext
  intro i
  change (∑ j, A (cellEuclideanReindex e x) (e i) (e j) *
      OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellEuclideanReindex e) x j) =
    ∑ j, A (cellEuclideanReindex e x) (e i) j *
      fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single j 1)
  simp_rw [cellGradient_comp_reindex e hu]
  exact e.sum_comp (fun j ↦ A (cellEuclideanReindex e x) (e i) j *
    fderiv ℝ u (cellEuclideanReindex e x) (EuclideanSpace.single j 1))
theorem classicalDivergence_reindex (e : Fin (m + 1) ≃ I)
    {H : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hH : DifferentiableAt ℝ H (cellEuclideanReindex e x)) :
    OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ coordinateReindex e.symm (H (cellEuclideanReindex e y))) x =
      indexedDivergence H (cellEuclideanReindex e x) := by
  have hi (i : Fin (m + 1)) :
      fderiv ℝ (fun y ↦ coordinateReindex e.symm (H (cellEuclideanReindex e y)) i)
        x (Pi.single i 1) =
      fderiv ℝ (fun y ↦ H y (e i)) (cellEuclideanReindex e x)
        (EuclideanSpace.single (e i) 1) := by
    change fderiv ℝ ((fun y ↦ H y (e i)) ∘ cellEuclideanReindex e) x (Pi.single i 1) = _
    have hh : DifferentiableAt ℝ (fun y ↦ H y (e i)) (cellEuclideanReindex e x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (e i)).differentiableAt.comp _ hH
    rw [fderiv_comp x hh (cellEuclideanReindex e).differentiableAt,
      (cellEuclideanReindex e).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      cellEuclideanReindex_single]
  unfold OAI.Analysis.PDE.Weak.classicalDivergence indexedDivergence
  simp_rw [hi]
  exact e.sum_comp (fun i ↦ fderiv ℝ (fun y ↦ H y i) (cellEuclideanReindex e x)
    (EuclideanSpace.single i 1))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.Divergence ===
section
open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem indexedDivergence_eq_trace
    {H : EuclideanSpace ℝ I → EuclideanSpace ℝ I} {x : EuclideanSpace ℝ I}
    (hH : DifferentiableAt ℝ H x) :
    indexedDivergence H x =
      LinearMap.trace ℝ (EuclideanSpace ℝ I) (fderiv ℝ H x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hd : fderiv ℝ (fun y ↦ H y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ H x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1) = _
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  rfl
theorem indexedDivergence_linear_pullback
    (L : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ J)
    {H : EuclideanSpace ℝ J → EuclideanSpace ℝ J} {x : EuclideanSpace ℝ I}
    (hH : DifferentiableAt ℝ H (L x)) :
    indexedDivergence (fun y ↦ L.symm (H (L y))) x = indexedDivergence H (L x) := by
  have hd : HasFDerivAt (fun y ↦ L.symm (H (L y)))
      (L.symm.toContinuousLinearMap.comp ((fderiv ℝ H (L x)).comp L.toContinuousLinearMap)) x :=
    L.symm.hasFDerivAt.comp x (hH.hasFDerivAt.comp x L.hasFDerivAt)
  rw [indexedDivergence_eq_trace hd.differentiableAt,
    indexedDivergence_eq_trace hH, hd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ I)
    (L.symm.toLinearEquiv.conj (fderiv ℝ H (L x)).toLinearMap) = _
  exact LinearMap.trace_conj' _ _
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.FluxTransport ===
section
open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
section LinearCoordinates
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem gradient_comp_linearEquiv (L : E ≃L[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (L x)) :
    gradient (u ∘ L) x = L.toContinuousLinearMap.adjoint (gradient u (L x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
  rw [fderiv_comp x hu L.differentiableAt, L.fderiv]
  rfl
theorem inverse_adjoint_cancel (L : E ≃L[ℝ] F) (v : F) :
    L.symm.toContinuousLinearMap.adjoint (L.toContinuousLinearMap.adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
public def linearPullbackCoefficient (L : E ≃L[ℝ] F) (A : F → F →L[ℝ] F) (x : E) : E →L[ℝ] E :=
  L.symm.toContinuousLinearMap.comp
    ((A (L x)).comp L.symm.toContinuousLinearMap.adjoint)
theorem linearPullbackCoefficient_flux (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {u : F → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u (L x)) :
    linearPullbackCoefficient L A x (gradient (u ∘ L) x) = L.symm (A (L x) (gradient u (L x))) := by
  simp only [linearPullbackCoefficient, ContinuousLinearMap.comp_apply,
    gradient_comp_linearEquiv L hu, inverse_adjoint_cancel, ContinuousLinearEquiv.coe_coe]
theorem linearPullbackCoefficient_quadratic (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x v : E) :
    inner ℝ (linearPullbackCoefficient L A x v) v =
      inner ℝ (A (L x) (L.symm.toContinuousLinearMap.adjoint v))
        (L.symm.toContinuousLinearMap.adjoint v) := by
  change inner ℝ (L.symm.toContinuousLinearMap
    (A (L x) (L.symm.toContinuousLinearMap.adjoint v))) v = _
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
end LinearCoordinates
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem divergence_linearPullbackCoefficient
    (L : EuclideanSpace ℝ I ≃L[ℝ] EuclideanSpace ℝ J)
    {A : EuclideanSpace ℝ J → EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J}
    {u : EuclideanSpace ℝ J → ℝ} (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ I) :
    indexedDivergence (fun y ↦ linearPullbackCoefficient L A y (gradient (u ∘ L) y)) x =
      indexedDivergence (fun y ↦ A y (gradient u y)) (L x) := by
  have hg : ContDiff ℝ 1 (gradient u) :=
    (toDual ℝ (EuclideanSpace ℝ J)).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have he : (fun y ↦ linearPullbackCoefficient L A y (gradient (u ∘ L) y)) =
      (fun y ↦ L.symm (A (L y) (gradient u (L y)))) := by
    funext y
    exact linearPullbackCoefficient_flux L A (hu.differentiable (by norm_num) _)
  rw [he]
  exact indexedDivergence_linear_pullback L ((hA.clm_apply hg).differentiable one_ne_zero _)
theorem indexedFlux_eq_matrix_gradient (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) :
    indexedFlux A u x = Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (A x) (gradient u x) := by
  apply PiLp.ext
  intro i
  change (∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) =
    ∑ j, A x i j * (gradient u x) j
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using
    (inner_gradient_left (f := u) (x := x) (y := EuclideanSpace.single j 1)).symm
theorem moore_flux_divergence_linear_pullback {n : ℕ}
    (L : EuclideanSpace ℝ I ≃L[ℝ] CoordinateSpace n 4)
    {ψ u : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ I) :
    indexedDivergence (fun y ↦ linearPullbackCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y
      (gradient (u ∘ L) y)) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (L x) := by
  let A := fun z ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z)
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  have he : (fun y ↦ linearPullbackCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (gradient (u ∘ L) y)) = (fun y ↦ L.symm (indexedFlux A u (L y))) := by
    funext y
    rw [linearPullbackCoefficient_flux L _ (hu.differentiable (by norm_num) _),
      ← indexedFlux_eq_matrix_gradient A u]
  change indexedDivergence (fun y ↦ linearPullbackCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (gradient (u ∘ L) y)) x = _
  rw [he, indexedDivergence_linear_pullback L
    ((contDiff_indexedFlux hA hu).differentiable one_ne_zero _)]
  exact moore_flux_divergence hψ hu _
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.CoefficientBounds ===
section
open Set Filter InnerProductSpace
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem contDiff_linearPullbackCoefficient (L : E ≃L[ℝ] F)
    {A : F → F →L[ℝ] F} {k : ℕ∞ω} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (linearPullbackCoefficient L A) := by
  unfold linearPullbackCoefficient
  exact contDiff_const.clm_comp ((hA.comp L.contDiff).clm_comp contDiff_const)
theorem norm_linearPullbackCoefficient_le (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x : E) :
    ‖linearPullbackCoefficient L A x‖ ≤
      ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖A (L x)‖ := by
  let T := L.symm.toContinuousLinearMap
  change ‖T.comp ((A (L x)).comp T.adjoint)‖ ≤ ‖T‖ ^ 2 * ‖A (L x)‖
  calc
    _ ≤ ‖T‖ * ‖(A (L x)).comp T.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ * (‖A (L x)‖ * ‖T.adjoint‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring
theorem norm_sub_linearPullbackCoefficient_le (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) (x y : E) :
    ‖linearPullbackCoefficient L A x - linearPullbackCoefficient L A y‖ ≤
      ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖A (L x) - A (L y)‖ := by
  have he : linearPullbackCoefficient L A x - linearPullbackCoefficient L A y =
      linearPullbackCoefficient L (fun z ↦ A z - A (L y)) x := by
    simp only [linearPullbackCoefficient, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
  rw [he]
  exact norm_linearPullbackCoefficient_le L _ x
theorem linearPullbackCoefficient_elliptic (L : E ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {x : E} {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A (L x) z) z) (v : E) :
    (lam / (‖L.toContinuousLinearMap‖ + 1) ^ 2) * ‖v‖ ^ 2 ≤
      inner ℝ (linearPullbackCoefficient L A x v) v := by
  let w := L.symm.toContinuousLinearMap.adjoint v
  let B := ‖L.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hrec : L.toContinuousLinearMap.adjoint w = v := by
    simpa only [w, ContinuousLinearEquiv.symm_symm] using inverse_adjoint_cancel L.symm v
  have hv : ‖v‖ ≤ ‖L.toContinuousLinearMap‖ * ‖w‖ := by
    calc
      ‖v‖ = ‖L.toContinuousLinearMap.adjoint w‖ := congrArg norm hrec.symm
      _ ≤ ‖L.toContinuousLinearMap.adjoint‖ * ‖w‖ :=
        L.toContinuousLinearMap.adjoint.le_opNorm w
      _ = _ := by rw [LinearIsometryEquiv.norm_map]
  have hvB : ‖v‖ ≤ B * ‖w‖ := hv.trans
    (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg w))
  have hsq : ‖v‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 ≤ (B * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvB 2
      _ = _ := mul_pow B ‖w‖ 2
  rw [linearPullbackCoefficient_quadratic]
  change (lam / B ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ (A (L x) w) w
  calc
    _ ≤ (lam / B ^ 2) * (B ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hlam (sq_nonneg _))
    _ = lam * ‖w‖ ^ 2 := by field_simp
    _ ≤ _ := hell w
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RawCellMoore ===
section
open Set Filter InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
public def rawCellEuclidean (m : ℕ) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  cellEuclideanReindex (Equiv.refl (Fin (m + 1)))
@[simp] theorem rawCellEuclidean_apply {m : ℕ} (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    rawCellEuclidean m x = WithLp.toLp 2 x := rfl
theorem cellGradient_comp_raw {m : ℕ} {u : OAI.Analysis.PDE.Variational.CellVectors m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (rawCellEuclidean m x)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ rawCellEuclidean m) x = gradient u (rawCellEuclidean m x) := by
  apply PiLp.ext
  intro i
  have hi : OAI.Analysis.PDE.Variational.cellGradient (u ∘ rawCellEuclidean m) x i =
      fderiv ℝ u (rawCellEuclidean m x) (EuclideanSpace.single i 1) :=
    cellGradient_comp_reindex (Equiv.refl (Fin (m + 1))) hu i
  rw [hi]
  change fderiv ℝ u (rawCellEuclidean m x) (EuclideanSpace.single i 1) = _
  simpa only [EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using
    (inner_gradient_left (f := u) (x := rawCellEuclidean m x)
      (y := EuclideanSpace.single i 1)).symm
theorem classicalDivergence_comp_raw {m : ℕ}
    {H : OAI.Analysis.PDE.Variational.CellVectors m → OAI.Analysis.PDE.Variational.CellVectors m} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hH : DifferentiableAt ℝ H (rawCellEuclidean m x)) :
    OAI.Analysis.PDE.Weak.classicalDivergence (H ∘ rawCellEuclidean m) x = indexedDivergence H (rawCellEuclidean m x) := by
  have hh := classicalDivergence_reindex (Equiv.refl (Fin (m + 1))) hH
  have he : (fun y ↦ coordinateReindex (Equiv.refl (Fin (m + 1))).symm
      (H (cellEuclideanReindex (Equiv.refl (Fin (m + 1))) y))) = H ∘ rawCellEuclidean m := rfl
  rw [he] at hh
  exact hh
section Coefficients
variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
public def cellPhysicalEquiv (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] F :=
  (rawCellEuclidean m).trans L
public def rawCellCoefficient (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F) (A : F → F →L[ℝ] F)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  linearPullbackCoefficient L A (rawCellEuclidean m x)
theorem contDiff_rawCellCoefficient (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    {A : F → F →L[ℝ] F} {k : ℕ∞ω} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (rawCellCoefficient L A) :=
  (contDiff_linearPullbackCoefficient L hA).comp (rawCellEuclidean m).contDiff
theorem rawCellCoefficient_flux (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {u : F → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hu : DifferentiableAt ℝ u (cellPhysicalEquiv L x)) :
    rawCellCoefficient L A x (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) x) =
      L.symm (A (cellPhysicalEquiv L x) (gradient u (cellPhysicalEquiv L x))) := by
  have hcomp : u ∘ cellPhysicalEquiv L = (u ∘ L) ∘ rawCellEuclidean m := rfl
  have hu' : DifferentiableAt ℝ u (L (rawCellEuclidean m x)) := hu
  have huL : DifferentiableAt ℝ (u ∘ L) (rawCellEuclidean m x) :=
    hu'.comp _ L.differentiableAt
  rw [hcomp, cellGradient_comp_raw huL]
  exact linearPullbackCoefficient_flux L A hu
theorem rawCellCoefficient_elliptic (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] F)
    (A : F → F →L[ℝ] F) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} {lam : ℝ} (hlam : 0 ≤ lam)
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A (cellPhysicalEquiv L x) z) z)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    (lam / (‖L.toContinuousLinearMap‖ + 1) ^ 2) * ‖v‖ ^ 2 ≤
      inner ℝ (rawCellCoefficient L A x v) v :=
  linearPullbackCoefficient_elliptic L A hlam hell v
end Coefficients
theorem rawCell_moore_flux_divergence {m n : ℕ}
    (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4)
    {ψ u : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y
      (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) x =
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (cellPhysicalEquiv L x) := by
  let A := fun z ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z)
  let H := fun y : OAI.Analysis.PDE.Variational.CellVectors m ↦ L.symm (indexedFlux A u (L y))
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  have hH : ContDiff ℝ 1 H :=
    L.symm.contDiff.comp ((contDiff_indexedFlux hA hu).comp L.contDiff)
  have he : (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) = H ∘ rawCellEuclidean m := by
    funext y
    rw [rawCellCoefficient_flux L _ (hu.differentiable (by norm_num) _),
      ← indexedFlux_eq_matrix_gradient A u]
    rfl
  change OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) (A z)) y
        (OAI.Analysis.PDE.Variational.cellGradient (u ∘ cellPhysicalEquiv L) y)) x = _
  rw [he, classicalDivergence_comp_raw (hH.differentiable one_ne_zero _)]
  change indexedDivergence (fun y ↦ L.symm (indexedFlux A u (L y))) _ = _
  rw [indexedDivergence_linear_pullback L
    ((contDiff_indexedFlux hA hu).differentiable one_ne_zero _)]
  exact moore_flux_divergence hψ hu _
theorem moore_linearization_of_rawCell_equation {m n : ℕ}
    (L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4)
    {ψ : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hv : ContDiff ℝ 2 v) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} {g : ℝ}
    (heq : -OAI.Analysis.PDE.Weak.classicalDivergence (fun y ↦ rawCellCoefficient L
      (fun z ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z))) y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = -g) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
      (v ∘ (cellPhysicalEquiv L).symm) (cellPhysicalEquiv L x) = g := by
  have hu := hv.comp (cellPhysicalEquiv L).symm.contDiff
  have hc : (v ∘ (cellPhysicalEquiv L).symm) ∘ cellPhysicalEquiv L = v := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h := rawCell_moore_flux_divergence L hψ hu x
  rw [hc] at h
  exact h.symm.trans (neg_injective heq)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeCell ===
section
open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]
public def latticeCellEquiv (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] E :=
  (((b.prod c).reindex d.symm).equivFun.symm.toContinuousLinearEquiv).trans e.symm
public def latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i ↦ (d i).isLeft)
omit [Fintype ι] [Fintype κ] in
@[simp] theorem inl_mem_latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) (i : ι) :
    d.symm (Sum.inl i) ∈ latticeCellIndices d := by
  simp [latticeCellIndices]
omit [Fintype ι] [Fintype κ] in
@[simp] theorem inr_not_mem_latticeCellIndices (d : Fin (m + 1) ≃ ι ⊕ κ) (i : κ) :
    d.symm (Sum.inr i) ∉ latticeCellIndices d := by
  simp [latticeCellIndices]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
theorem latticeCellEquiv_symm_apply (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : E) (i : Fin (m + 1)) :
    (latticeCellEquiv e b c d).symm x i = (b.prod c).repr (e x) (d i) := by
  change ((b.prod c).reindex d.symm).equivFun (e x) i = _
  simp only [Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
theorem latticeCellEquiv_inl_repr (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : ι) :
    b.repr (e (latticeCellEquiv e b c d x)).1 i = x (d.symm (Sum.inl i)) := by
  have h := latticeCellEquiv_symm_apply e b c d (latticeCellEquiv e b c d x)
    (d.symm (Sum.inl i))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Equiv.apply_symm_apply,
    Basis.prod_repr_inl] using h.symm
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Fintype ι] [Fintype κ] in
theorem latticeCellEquiv_inr_repr (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : κ) :
    c.repr (e (latticeCellEquiv e b c d x)).2 i = x (d.symm (Sum.inr i)) := by
  have h := latticeCellEquiv_symm_apply e b c d (latticeCellEquiv e b c d x)
    (d.symm (Sum.inr i))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Equiv.apply_symm_apply,
    Basis.prod_repr_inr] using h.symm
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem latticeCellEquiv_period (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    (L : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (z : latticeCellIndices d → ℤ) :
    ∃ l : Submodule.span ℤ (Set.range b),
      e (latticeCellEquiv e b c d (OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
        ((l : P), 0) := by
  classical
  let w : ι → ℤ := fun i ↦ z ⟨d.symm (Sum.inl i), inl_mem_latticeCellIndices d i⟩
  let l : P := ∑ i, w i • b i
  have hl : l ∈ Submodule.span ℤ (Set.range b) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨⟨l, hl⟩, Prod.ext ?_ ?_⟩
  · apply b.equivFun.injective
    funext i
    change b.repr _ i = b.repr l i
    rw [latticeCellEquiv_inl_repr]
    have he : l = b.equivFun.symm (fun i ↦ (w i : ℝ)) := by
      simp only [l, Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]
    rw [he]
    change OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z (d.symm (Sum.inl i)) =
      b.equivFun (b.equivFun.symm (fun i ↦ (w i : ℝ))) i
    rw [LinearEquiv.apply_symm_apply]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, hL _ (inl_mem_latticeCellIndices d i), w]
  · apply c.equivFun.injective
    funext i
    change c.repr _ i = c.repr 0 i
    rw [latticeCellEquiv_inr_repr]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, inr_not_mem_latticeCellIndices]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem LatticePeriodic.comp_latticeCellEquiv {W : Type*}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : E → W}
    (hf : LatticePeriodic e b f) (c : Basis κ ℝ V)
    (d : Fin (m + 1) ≃ ι ⊕ κ) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (z : latticeCellIndices d → ℤ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    f (latticeCellEquiv e b c d (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
      f (latticeCellEquiv e b c d x) := by
  obtain ⟨l, hl⟩ := latticeCellEquiv_period e b c d L hL z
  have he : latticeCellEquiv e b c d
      (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) =
      e.symm ((e (latticeCellEquiv e b c d x)).1 + (l : P),
        (e (latticeCellEquiv e b c d x)).2) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add, map_add, hl]
    apply Prod.ext <;> simp
  rw [he]
  exact hf _ l
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem latticeCellEquiv_period_surjective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    (L : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ latticeCellIndices d, L i = 1)
    (l : Submodule.span ℤ (Set.range b)) :
    ∃ z : latticeCellIndices d → ℤ,
      e (latticeCellEquiv e b c d (OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z)) =
        ((l : P), 0) := by
  classical
  have hw : ∀ i, ∃ z : ℤ, (z : ℝ) = b.repr (l : P) i := by
    intro i
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ (l : P)).mp l.property i
    exact ⟨z, hz⟩
  choose w hw using hw
  let z : latticeCellIndices d → ℤ := fun i ↦ Sum.elim w (fun _ ↦ 0) (d i)
  refine ⟨z, Prod.ext ?_ ?_⟩
  · apply b.equivFun.injective
    funext i
    change b.repr _ i = b.repr (l : P) i
    rw [latticeCellEquiv_inl_repr, ← hw i]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, hL _ (inl_mem_latticeCellIndices d i), z]
  · apply c.equivFun.injective
    funext i
    change c.repr _ i = c.repr 0 i
    rw [latticeCellEquiv_inr_repr]
    simp [OAI.Analysis.PDE.Variational.coordinatePeriodShift, inr_not_mem_latticeCellIndices]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem latticePeriodic_of_coordinate_periodic {W : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (c : Basis κ ℝ V)
    (d : Fin (m + 1) ≃ ι ⊕ κ) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ latticeCellIndices d, L i = 1) {v : OAI.Analysis.PDE.Variational.CellCoordinates m → W}
    (hv : ∀ z x, v (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) = v x) :
    LatticePeriodic e b (v ∘ (latticeCellEquiv e b c d).symm) := by
  intro x l
  obtain ⟨z, hz⟩ := latticeCellEquiv_period_surjective e b c d L hL l
  have he : latticeCellEquiv e b c d
      ((latticeCellEquiv e b c d).symm x + OAI.Analysis.PDE.Variational.coordinatePeriodShift (latticeCellIndices d) L z) =
      e.symm ((e x).1 + (l : P), (e x).2) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add,
      ContinuousLinearEquiv.apply_symm_apply, map_add, hz]
    apply Prod.ext <;> simp
  change v ((latticeCellEquiv e b c d).symm _) = v ((latticeCellEquiv e b c d).symm x)
  rw [← he, ContinuousLinearEquiv.symm_apply_apply]
  exact hv z _
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeCellGeometry ===
section
open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E P V ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ]
public def latticeCellLower (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  fun i ↦ if (d i).isLeft then 0 else -R
public def latticeCellUpper (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  fun i ↦ if (d i).isLeft then 1 else R
omit [Fintype ι] [Fintype κ] in
theorem latticeCellLower_le_upper (d : Fin (m + 1) ≃ ι ⊕ κ) {R : ℝ} (hR : 0 < R) :
    latticeCellLower d R ≤ latticeCellUpper d R := by
  intro i
  simp only [latticeCellLower, latticeCellUpper]
  split_ifs <;> linarith
omit [Fintype ι] [Fintype κ] in
theorem latticeCell_period_length (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ)
    (i : Fin (m + 1)) (hi : i ∈ latticeCellIndices d) :
    (latticeCellUpper d R - latticeCellLower d R) i = 1 := by
  have hid : (d i).isLeft := by simpa [latticeCellIndices] using hi
  simp [latticeCellUpper, latticeCellLower, hid]
omit [Fintype ι] [Fintype κ] in
theorem latticeCell_period_pos (d : Fin (m + 1) ≃ ι ⊕ κ) (R : ℝ)
    (i : Fin (m + 1)) (hi : i ∈ latticeCellIndices d) :
    latticeCellLower d R i < latticeCellUpper d R i := by
  have := latticeCell_period_length d R i hi
  change latticeCellUpper d R i - latticeCellLower d R i = 1 at this
  linarith
omit [FiniteDimensional ℝ P] [Fintype ι] in
theorem exists_latticeCell_transverse_bound (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ}
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) :
    ∃ R : ℝ, 0 < R ∧
      {x | r (latticeCellEquiv e b c d x) ≤ 0} ⊆
        OAI.Analysis.PDE.Variational.transverseInterior (latticeCellIndices d) (latticeCellLower d R) (latticeCellUpper d R) := by
  obtain ⟨R, hR, hRC⟩ :=
    (hC.image c.equivFun.toContinuousLinearEquiv.continuous).isBounded.exists_pos_norm_lt
  refine ⟨R, hR, ?_⟩
  intro x hx i hi
  have hnot : ¬(d i).isLeft := by simpa [latticeCellIndices] using hi
  obtain ⟨j, hj⟩ : ∃ j : κ, d i = Sum.inr j := by
    cases hd : d i with
    | inl j => simp [hd] at hnot
    | inr j => exact ⟨j, rfl⟩
  have hi' : d.symm (Sum.inr j) = i := by rw [← hj, Equiv.symm_apply_apply]
  have hnorm : ‖c.equivFun (e (latticeCellEquiv e b c d x)).2‖ < R :=
    hRC _ ⟨_, hbounded _ hx, rfl⟩
  have hcoord : |x i| < R := by
    have h := (norm_le_pi_norm (c.equivFun (e (latticeCellEquiv e b c d x)).2) j).trans_lt hnorm
    change ‖c.repr (e (latticeCellEquiv e b c d x)).2 j‖ < R at h
    rwa [latticeCellEquiv_inr_repr, hi', Real.norm_eq_abs] at h
  simpa [latticeCellLower, latticeCellUpper, hj] using abs_lt.mp hcoord
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SmoothMooreSolver ===
section
open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Weak OAI.Analysis.Calculus.Quaternion
variable {m n : ℕ} {P V ι κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [Fintype κ] [Nonempty κ]
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_moore_dirichlet_solution_of_elliptic
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (c : Basis κ ℝ V) (d : Fin (m + 1) ≃ ι ⊕ κ)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (hA : ContDiff ℝ ∞ (fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
      (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))))
    {U : Set (CoordinateSpace n 4)} (hU : IsOpen U)
    (hDU : {x | r x ≤ 0} ⊆ U) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ U, ∀ z : CoordinateSpace n 4, lam * ‖z‖ ^ 2 ≤
      inner ℝ (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
        (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) z) z)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x) := by
  let T := latticeCellEquiv e lat c d
  let L : OAI.Analysis.PDE.Variational.CellVectors m ≃L[ℝ] CoordinateSpace n 4 := (rawCellEuclidean m).symm.trans T
  have hLT : cellPhysicalEquiv L = T := by
    apply ContinuousLinearEquiv.ext
    funext x
    change T ((rawCellEuclidean m).symm (rawCellEuclidean m x)) = T x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let A := fun x ↦ Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)
    (mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))
  have hAp : LatticePeriodic e lat A :=
    ((hψp.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix).comp
      (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ))
  obtain ⟨R, hR, htrans⟩ := exists_latticeCell_transverse_bound e lat c d hC hbounded
  let a := latticeCellLower d R
  let b := latticeCellUpper d R
  let J := latticeCellIndices d
  have hlen : ∀ i ∈ J, (b - a) i = 1 := latticeCell_period_length d R
  have hrT : ∀ z x, r (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)) = r (T x) :=
    hrp.comp_latticeCellEquiv c d (b-a) hlen
  have hAT : ∀ z x, rawCellCoefficient L A (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) =
      rawCellCoefficient L A x := by
    intro z x
    have ha := hAp.comp_latticeCellEquiv c d (b-a) hlen z x
    change L.symm.toContinuousLinearMap.comp
        ((A (cellPhysicalEquiv L (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z))).comp
          L.symm.toContinuousLinearMap.adjoint) =
      L.symm.toContinuousLinearMap.comp
        ((A (cellPhysicalEquiv L x)).comp L.symm.toContinuousLinearMap.adjoint)
    rw [hLT]
    exact congrArg (fun B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 ↦ L.symm.toContinuousLinearMap.comp
      (B.comp L.symm.toContinuousLinearMap.adjoint)) ha
  have hgT : ∀ z x, -(g (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z))) = -(g (T x)) := by
    intro z x
    rw [hgp.comp_latticeCellEquiv c d (b-a) hlen]
  have hregT : ∀ x, (r ∘ T) x = 0 → fderiv ℝ (r ∘ T) x ≠ 0 := by
    intro x hx hz
    have hder : fderiv ℝ (r ∘ T) x = (fderiv ℝ r (T x)).comp T.toContinuousLinearMap := by
      rw [fderiv_comp x (hr.differentiable (by simp) _) T.differentiableAt, T.fderiv]
    apply hreg (T x) hx
    ext y
    have hy := congrArg (fun B : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ B (T.symm y)) hz
    rw [hder] at hy
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, zero_apply] using hy
  have hellT : ∀ x ∈ T ⁻¹' U, ∀ z : OAI.Analysis.PDE.Variational.CellVectors m,
      (lam / (‖L.toContinuousLinearMap‖ + 1)^2) * ‖z‖^2 ≤
        inner ℝ (rawCellCoefficient L A x z) z := by
    intro x hx z
    apply rawCellCoefficient_elliptic L A hlam.le
    simpa only [hLT] using hell (T x) hx
  have hlamT : 0 < lam / (‖L.toContinuousLinearMap‖ + 1)^2 := by positivity
  let k : Fin (m + 1) := d.symm (Sum.inr (Classical.choice (inferInstance : Nonempty κ)))
  have hk : k ∉ J := inr_not_mem_latticeCellIndices d _
  obtain ⟨v, hv, hvp, hvz, hve⟩ := OAI.Analysis.PDE.Weak.exists_smooth_periodic_dirichlet_solution J a b
    (latticeCellLower_le_upper d hR) (latticeCell_period_pos d R)
    (r ∘ T) (hr.comp T.contDiff) (fun z x hx ↦ by
      change r (T (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)) < 0 at hx
      rwa [hrT z x] at hx)
    k hk (rawCellCoefficient L A) (contDiff_rawCellCoefficient L hA) hAT
    (fun x ↦ -(g (T x))) (hg.comp T.contDiff).neg hgT
    (hU.preimage T.continuous) hlamT hellT hregT htrans
    (fun x hx ↦ hDU hx) q hq
  refine ⟨v ∘ T.symm, hv.comp T.symm.contDiff,
    latticePeriodic_of_coordinate_periodic e lat c d (b-a) hlen hvp, ?_, ?_⟩
  · intro x hx
    apply hvz
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
  · intro x hx
    have hxT : (r ∘ T) (T.symm x) < 0 := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
    have he := hve (T.symm x) hxT
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he
    have h := moore_linearization_of_rawCell_equation L (hψ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hv.of_le (by exact_mod_cast hq)) he
    simpa only [hLT, ContinuousLinearEquiv.apply_symm_apply] using h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SmoothMooreExistence ===
section
open Set Module InnerProductSpace
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_moore_dirichlet_solution
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ q u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      (∀ x, r x < 0 → mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u x = g x) := by
  classical
  let N := finrank ℝ V
  have hN : 0 < N := Module.finrank_pos (R := ℝ) (M := V)
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let c : Basis (Fin N) ℝ V := Module.finBasis ℝ V
  let m := Fintype.card ι + N - 1
  have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (ι ⊕ Fin N) := by
    simp only [Fintype.card_fin, Fintype.card_sum]
    dsimp [m]
    omega
  let d : Fin (m + 1) ≃ ι ⊕ Fin N := Fintype.equivOfCardEq hcard
  obtain ⟨U, lam, hU, hDU, hlam, hell⟩ :=
    smooth_mooreCoefficient_elliptic_neighborhood hn e lat hC hr.continuous hrp hbounded
      hψ hψp hpos
  apply exists_smooth_moore_dirichlet_solution_of_elliptic e lat c d hC
    hr hrp hbounded hreg hψ hψp hg hgp (contDiff_smooth_mooreCoefficient hψ)
    hU hDU hlam ?_ q hq
  intro x hx z
  simpa only [real_inner_comm] using hell x hx z
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SmoothMooreJetExistence ===
section
open Set Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_moore_dirichlet_C2Holder_solution
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r ψ g : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hψp : LatticePeriodic e lat ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hg : ContDiff ℝ ∞ g) (hgp : LatticePeriodic e lat g)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u ∧ LatticePeriodic e lat u ∧
      (∀ x, r x = 0 → u x = 0) ∧
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧ ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x =
            fderiv ℝ (fderiv ℝ u) x) ∧
          (∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
            (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = g x) := by
  obtain ⟨u, hu, hup, hu0, hueq⟩ := exists_smooth_moore_dirichlet_solution
    hn e lat hK hr hrp hbounded hreg hψ hψp hpos hg hgp 3 (by norm_num)
  refine ⟨u, hu, hup, hu0, ?_⟩
  exact periodic_moore_C2Holder_jet_of_solution e lat hK (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num))
    hrp hbounded hreg (hψ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hu hup hu0 hg.continuous hueq hα hα1
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderStrongLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α β M : ℝ}
local instance strongFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance strongFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance strongSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance strongSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem exists_original_exponent_of_jet_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK β)
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hv : ∀ x : K, Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)))
    (hG : ∀ x : K, Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)))
    (hH : ∀ x : K, Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x))) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧
      C2Holder.value u = C2Holder.value g ∧ C2Holder.firstDerivative u = C2Holder.firstDerivative g ∧
      C2Holder.secondDerivative u = C2Holder.secondDerivative g := by
  have hb₀ (x : K) : ‖C2Holder.value g x‖ ≤ M := by
    apply le_of_tendsto (hv x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.value (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_value_le (f k)).trans (hf k))
  have hb₁ (x : K) : ‖C2Holder.firstDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hG x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.firstDerivative (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_firstDerivative_le (f k)).trans (hf k))
  have hb₂ (x : K) : ‖C2Holder.secondDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hH x).norm
    exact Eventually.of_forall fun k ↦ (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (C2Holder.hessianCLM (f k)) x).trans
      ((C2Holder.norm_hessianCLM_apply_le (f k)).trans (hf k))
  have hh (x y : K) : ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤
      M * dist x y ^ α := by
    apply le_of_tendsto ((hH x).sub (hH y)).norm
    exact Eventually.of_forall fun k ↦ (C2Holder.secondDerivative_holder (f k) x y).trans
      (mul_le_mul_of_nonneg_right (hf k) (Real.rpow_nonneg dist_nonneg _))
  let u : C2Holder (F := F) hΩK α :=
    ⟨(C2Holder.value g, C2Holder.firstDerivative g, OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα (C2Holder.secondDerivative g) hh), g.property⟩
  refine ⟨u, ?_, rfl, rfl, rfl⟩
  exact C2Holder.norm_le_of_bounds hα hM u hb₀ hb₁ hb₂ hh
theorem jet_value_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
  have ht := ((C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).continuous.tendsto
    (C2Holder.value g)).comp ht
theorem jet_first_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop (𝓝 (C2Holder.firstDerivative g x)) := by
  have ht := ((C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] F)).continuous.tendsto
    (C2Holder.firstDerivative g)).comp ht
theorem jet_second_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop (𝓝 (C2Holder.secondDerivative g x)) := by
  have ht := ((C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] E →L[ℝ] F)).continuous.tendsto
    (C2Holder.secondDerivative g)).comp ht
theorem exists_original_exponent_of_lowerHalf_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK (α / 2))
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hlim : Tendsto (fun k ↦ C2Holder.lowerHalf hα (f k)) atTop (𝓝 g)) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧ C2Holder.lowerHalf hα u = g := by
  have hv (x : K) : Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
    simpa only [C2Holder.value_lowerHalf] using C2Holder.jet_value_tendsto hlim x
  have hG (x : K) : Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)) := by
    simpa only [C2Holder.firstDerivative_lowerHalf] using C2Holder.jet_first_tendsto hlim x
  have hH (x : K) : Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x)) := by
    simpa only [C2Holder.secondDerivative_lowerHalf] using C2Holder.jet_second_tendsto hlim x
  obtain ⟨u, hu, huv, huG, huH⟩ :=
    C2Holder.exists_original_exponent_of_jet_limit hα hM f g hf hv hG hH
  refine ⟨u, hu, ?_⟩
  apply Subtype.ext
  exact Prod.ext huv (Prod.ext huG (OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective huH))
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.CompactLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ}
local instance linearLimitFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance linearLimitFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance linearLimitSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance linearLimitSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
theorem exists_linear_dirichlet_solution_of_lowerHalf_limit
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : K → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : ℕ → K → ℝ) (f₀ : K → ℝ)
    (hf : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (f₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) = f j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = f₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hmem' : ∀ j, OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j) ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat := by
    intro j
    exact hmem j
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall hmem')
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat := by
    rw [← hug] at hg
    exact hg
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) atTop
      (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)) := by
    simpa only [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using OAI.Analysis.Normed.Function.Holder.C2Holder.jet_second_tendsto hlim x
  have hA := ((A x).continuous.tendsto (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)).comp hH
  have heqg : A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x) = f₀ x := by
    apply tendsto_nhds_unique hA
    simpa only [Function.comp_def, heq] using hf x
  simpa only [← hug, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using heqg
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.Approximation ===
section
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance approximationFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance approximationFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance approximationSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance approximationSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure SmoothLinearDirichletSolution
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {Ω D : Set E}
    (hΩD : Ω ⊆ D) (α M : ℝ)
    (A : D → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (F : E → ℝ) where
  u : E → ℝ
  smooth : ContDiff ℝ 2 u
  periodic : LatticePeriodic e lat u
  jet : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α
  bound : ‖jet‖ ≤ M
  dirichlet : jet ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat
  value : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.value jet x = u x
  first : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative jet x = fderiv ℝ u x
  second : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jet x = fderiv ℝ (fderiv ℝ u) x
  equation : ∀ x : D, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jet x) = F x
theorem exists_linear_dirichlet_solution_of_smooth_solutions {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (A : {x | r x ≤ 0} → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat)
    (hsolve : ∀ F : E → ℝ, ContDiff ℝ ∞ F → LatticePeriodic e lat F →
      (∀ x, |F x| ≤ ‖f‖) →
      (∀ x y, |F x - F y| ≤ ‖f‖ * dist x y ^ α) →
      Nonempty (SmoothLinearDirichletSolution e lat hΩD α (C * ‖f‖) A F)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ C * ‖f‖ ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set E)) :=
    hrper.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_isometric_periodic_smooth_holder_approximation L e lat hD hα hα1 f.val f.property
  let s (j : ℕ) : SmoothLinearDirichletSolution e lat hΩD α (C * ‖f‖) A (F j) :=
    Classical.choice (hsolve (F j) (hFs j) (hFp j) (hFB j) (hFH j))
  have hM : 0 ≤ C * ‖f‖ := mul_nonneg hC (norm_nonneg f)
  obtain ⟨g, φ, hφ, hlim⟩ := exists_closed_banach_subsequence e lat hK hr hrper hbounded hreg
    hα hM (fun j ↦ (s j).u) (fun j ↦ (s j).smooth) (fun j ↦ (s j).periodic)
    (fun j ↦ (s j).jet) (fun j ↦ (s j).bound) (fun j ↦ (s j).value)
    (fun j ↦ (s j).first) (fun j ↦ (s j).second)
  have hFsub (x : {x | r x ≤ 0}) :
      Tendsto (fun j ↦ F (φ j) x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x)) :=
    (hFlim.tendsto_at x).comp hφ.tendsto_atTop
  obtain ⟨u, hu, humem, hueq, _⟩ := exists_linear_dirichlet_solution_of_lowerHalf_limit
    e lat hα.le hM A (fun j x ↦ F (φ j) x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val) hFsub
    (fun j ↦ (s (φ j)).jet) (fun j ↦ (s (φ j)).bound)
    (fun j ↦ (s (φ j)).dirichlet) (fun j ↦ (s (φ j)).equation) g hlim
  exact ⟨u, hu, humem, hueq⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.VaryingCoefficientLimit ===
section
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ}
local instance varyingFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance varyingFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance varyingSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance varyingSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
theorem exists_linear_dirichlet_solution_of_varying_lowerHalf_limit
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → K → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (A₀ : K → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (f : ℕ → K → ℝ) (f₀ : K → ℝ)
    (hf : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (f₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, A j x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) = f j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, A₀ x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = f₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hmem' : ∀ j, OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j) ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat := by
    intro j
    exact hmem j
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall hmem')
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat := by
    rw [← hug] at hg
    exact hg
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) atTop
      (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)) := by
    simpa only [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using OAI.Analysis.Normed.Function.Holder.C2Holder.jet_second_tendsto hlim x
  have hcont : Continuous (fun p :
      ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hprod := (hcont.tendsto (A₀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)).comp
    ((hA x).prodMk_nhds hH)
  have heqg : A₀ x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x) = f₀ x := by
    apply tendsto_nhds_unique hprod
    simpa only [Function.comp_def, heq] using hf x
  simpa only [← hug, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using heqg
end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance varyingCompactFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance varyingCompactFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance varyingCompactSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance varyingCompactSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_linear_dirichlet_solution_of_smooth_approximants
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (A : ℕ → {x | r x ≤ 0} → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (A₀ : {x | r x ≤ 0} → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → E → ℝ) (f₀ : {x | r x ≤ 0} → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, Tendsto (fun j ↦ F j x) atTop (𝓝 (f₀ x)))
    (s : ∀ j, SmoothLinearDirichletSolution e lat hΩD α M (A j) (F j)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, A₀ x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = f₀ x := by
  obtain ⟨g, φ, hφ, hlim⟩ := exists_closed_banach_subsequence e lat hK hr hrper hbounded hreg
    hα hM (fun j ↦ (s j).u) (fun j ↦ (s j).smooth) (fun j ↦ (s j).periodic)
    (fun j ↦ (s j).jet) (fun j ↦ (s j).bound) (fun j ↦ (s j).value)
    (fun j ↦ (s j).first) (fun j ↦ (s j).second)
  obtain ⟨u, hu, humem, hueq, _⟩ := exists_linear_dirichlet_solution_of_varying_lowerHalf_limit
    e lat hα.le hM (fun j ↦ A (φ j)) A₀
    (fun x ↦ (hA x).comp hφ.tendsto_atTop)
    (fun j x ↦ F (φ j) x) f₀ (fun x ↦ (hF x).comp hφ.tendsto_atTop)
    (fun j ↦ (s (φ j)).jet) (fun j ↦ (s (φ j)).bound)
    (fun j ↦ (s (φ j)).dirichlet) (fun j ↦ (s (φ j)).equation) g hlim
  exact ⟨u, hu, humem, hueq⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.Limit ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance roughFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem quaternionHessianField_lowerHalf {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots u) x := rfl
omit [Fintype ι] in
theorem exists_moore_dirichlet_solution_of_lowerHalf_limit
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, OAI.LinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots u) x) = F₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall (fun j ↦ hmem j))
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat := by
    rw [← hug] at hg
    exact hg
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH := quaternionHessianField_tendsto OAI.Analysis.Calculus.Quaternion.fourSlots hlim x
  have hprod := ((OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).tendsto
    (A₀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).comp
    ((hA x).prodMk_nhds hH)
  have heqg : OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD (α / 2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = F₀ x := by
    apply tendsto_nhds_unique hprod
    simpa only [Function.comp_def, quaternionHessianField_lowerHalf, heq] using hF x
  simpa only [← hug, quaternionHessianField_lowerHalf] using heqg
omit [Fintype ι] in
theorem exists_moore_dirichlet_solution_of_subsequence
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : ℕ → D → Matrix (Fin n) (Fin n) Q)
    (A₀ : D → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → D → ℝ) (F₀ : D → ℝ)
    (hF : ∀ x, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, OAI.LinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x)
    (hcompact : ∃ g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD (α / 2), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ (φ j))) atTop (𝓝 g)) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F₀ x := by
  obtain ⟨g, φ, hφ, hlim⟩ := hcompact
  obtain ⟨v, hvnorm, hvmem, hveq, _⟩ := exists_moore_dirichlet_solution_of_lowerHalf_limit
    e lat hα hM (fun j ↦ A (φ j)) A₀
    (fun x ↦ (hA x).comp hφ.tendsto_atTop)
    (fun j x ↦ F (φ j) x) F₀ (fun x ↦ (hF x).comp hφ.tendsto_atTop)
    (fun j ↦ Φ (φ j)) (fun j ↦ hΦ (φ j)) (fun j ↦ hmem (φ j))
    (fun j ↦ heq (φ j)) g hlim
  exact ⟨v, hvnorm, hvmem, hveq⟩
theorem exists_moore_dirichlet_solution_of_smooth_approximants [NeZero n]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (A : ℕ → {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, Tendsto (fun j ↦ A j x) atTop (𝓝 (A₀ x)))
    (F : ℕ → CoordinateSpace n 4 → ℝ) (F₀ : {x | r x ≤ 0} → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, Tendsto (fun j ↦ F j x) atTop (𝓝 (F₀ x)))
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ j, ContDiff ℝ 2 (u j))
    (hup : ∀ j, LatticePeriodic e lat (u j))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hv : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ j) x = u j x)
    (hD : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ j) x = fderiv ℝ (u j) x)
    (hDD : ∀ j (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x = fderiv ℝ (fderiv ℝ (u j)) x)
    (heq : ∀ j x, OAI.LinearAlgebra.Moore.mooreDifferential n (A j x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (Φ j)) x) = F j x) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ M ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F₀ x := by
  apply exists_moore_dirichlet_solution_of_subsequence e lat hα.le hM A A₀ hA
    (fun j x ↦ F j x) F₀ hF Φ hΦ hmem heq
  exact exists_closed_banach_subsequence e lat hK hr hrp hbounded hreg
    hα hM u hu hup Φ hΦ hv hD hDD
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.Approximation ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance roughApproxFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughApproxFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughApproxSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughApproxSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
public def MooreDirichletSchauderEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ F : CoordinateSpace n 4 → ℝ,
    (∀ x : D, |F x| ≤ B) →
    (∀ x y : D, |F x - F y| ≤ B * dist x y ^ α) →
    ∀ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat →
      (∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) →
      ‖v‖ ≤ C * B
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_rough_moore_solution_of_positive_smooth_approximants
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (ψ : ℕ → CoordinateSpace n 4 → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψp : ∀ j, LatticePeriodic e lat (ψ j))
    (hpos : ∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x)).PosDef)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x : {x | r x ≤ 0}, Tendsto
      (fun j ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) atTop (𝓝 (A₀ x)))
    (hestimate : ∀ j, MooreDirichletSchauderEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) C)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  let : NeZero n := ⟨by omega⟩
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set (CoordinateSpace n 4))) :=
    hrp.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_fourSlot_periodic_smooth_holder_approximation e lat hD hα hα1 f.val f.property
  have hsol (j : ℕ) := exists_smooth_moore_dirichlet_C2Holder_solution hn e lat hK
    hr hrp hbounded hreg (hψ j) (hψp j) (hpos j) (hFs j) (hFp j) (hΩD := hΩD) hα.le hα1
  choose u hu hup hu0 v hv B hB hvB hv0 hv1 hv2 heq using hsol
  have hvnorm (j : ℕ) : ‖v j‖ ≤ C * ‖f‖ := by
    exact hestimate j ‖f‖ (norm_nonneg f) (F j) (fun x ↦ hFB j x)
      (fun x y ↦ hFH j x y) (v j) (hv j) (heq j)
  exact exists_moore_dirichlet_solution_of_smooth_approximants e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hrp hbounded hreg hα (mul_nonneg hC (norm_nonneg f))
    (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) A₀ hA F (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val)
    (fun x ↦ hFlim.tendsto_at x) u (fun j ↦ (hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hup v hvnorm hv
    hv0 hv1 hv2 heq
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.Schauder ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance roughSupFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance roughSupSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
public def MooreDirichletSchauderSupEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) (C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ F : CoordinateSpace n 4 → ℝ,
    (∀ x : D, |F x| ≤ B) →
    (∀ x y : D, |F x - F y| ≤ B * dist x y ^ α) →
    ∀ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u → LatticePeriodic e lat u →
      (∀ x, x ∈ D → x ∉ Ω → u x = 0) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) →
      (∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) →
      ‖v‖ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖)
omit [Fintype ι] in
theorem moore_schauder_bound_of_C0
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r : CoordinateSpace n 4 → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B G : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hest : MooreDirichletSchauderSupEstimate e lat hΩD α (fun x ↦ A x) C)
    (hbound : ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization A u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (F : CoordinateSpace n 4 → ℝ)
    (hF : ∀ x : {x | r x ≤ 0}, |F x| ≤ G)
    (hFH : ∀ x y : {x | r x ≤ 0}, |F x - F y| ≤ G * dist x y ^ α)
    (u : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hup : LatticePeriodic e lat u) (hu0 : ∀ x, r x = 0 → u x = 0)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (hv : v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hv0 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x)
    (hv1 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x)
    (hv2 : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x)
    (heq : ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = F x) :
    ‖v‖ ≤ (C * (1 + B)) * G := by
  have hLu (x : CoordinateSpace n 4) (hx : r x < 0) :
      |mooreLinearization A u x| ≤ G := by
    have hx' := heq ⟨x, hx.le⟩
    rw [quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots v u ⟨x, hx.le⟩
      (hv2 ⟨x, hx.le⟩)] at hx'
    change |OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)| ≤ G
    rw [hx']
    exact hF ⟨x, hx.le⟩
  have hvB : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖ ≤ B * G :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hB hG)).2 (fun x ↦ by
      simpa only [Real.norm_eq_abs, hv0] using
        hbound u (hu.of_le (by norm_num)) hup hu0 hLu x x.property)
  calc
    ‖v‖ ≤ C * (G + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value v‖) := hest G hG F hF hFH v hv u hu hup
      (fun x hx hx' ↦ hu0 x (le_antisymm hx (not_lt.mp hx'))) hv0 hv1 hv2 heq
    _ ≤ C * (G + B * G) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hvB) hC
    _ = (C * (1 + B)) * G := by ring
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_rough_moore_solution_of_schauder_and_C0
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C B : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ψ : ℕ → CoordinateSpace n 4 → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψp : ∀ j, LatticePeriodic e lat (ψ j))
    (hpos : ∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x)).PosDef)
    (A₀ : {x | r x ≤ 0} → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x : {x | r x ≤ 0}, Tendsto
      (fun j ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) atTop (𝓝 (A₀ x)))
    (hestimate : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) C)
    (hbound : ∀ j G, 0 ≤ G → ∀ u : CoordinateSpace n 4 → ℝ,
      ContDiff ℝ 2 u → LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 → |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j)) u x| ≤ G) →
      ∀ x, r x ≤ 0 → |u x| ≤ B * G)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ (C * (1 + B)) * ‖f‖ ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A₀ x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  let : NeZero n := ⟨by omega⟩
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set (CoordinateSpace n 4))) :=
    hrp.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_fourSlot_periodic_smooth_holder_approximation e lat hD hα hα1 f.val f.property
  have hsol (j : ℕ) := exists_smooth_moore_dirichlet_C2Holder_solution hn e lat hK
    hr hrp hbounded hreg (hψ j) (hψp j) (hpos j) (hFs j) (hFp j) (hΩD := hΩD) hα.le hα1
  choose u hu hup hu0 v hv D hDp hvD hv0 hv1 hv2 heq using hsol
  have hvnorm (j : ℕ) : ‖v j‖ ≤ (C * (1 + B)) * ‖f‖ :=
    moore_schauder_bound_of_C0 e lat hC hB (norm_nonneg f) _ (hestimate j)
      (hbound j ‖f‖ (norm_nonneg f)) (F j) (fun x ↦ hFB j x) (fun x y ↦ hFH j x y)
      (u j) (hu j) (hup j) (hu0 j) (v j) (hv j) (hv0 j) (hv1 j) (hv2 j) (heq j)
  exact exists_moore_dirichlet_solution_of_smooth_approximants e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hrp hbounded hreg hα
    (mul_nonneg (mul_nonneg hC (by linarith)) (norm_nonneg f))
    (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (ψ j) x) A₀ hA F (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val)
    (fun x ↦ hFlim.tendsto_at x) u (fun j ↦ (hu j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | norm_num)) hup v hvnorm hv
    hv0 hv1 hv2 heq
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def UniformPeriodicMooreSchauderEstimate
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) : Prop :=
  ∀ lam M : ℝ, 0 < lam → 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ ψ : CoordinateSpace n 4 → ℝ, ContDiff ℝ ∞ ψ → LatticePeriodic e lat ψ →
    (∀ x ∈ D, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
    (∀ x ∈ D, ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v)) →
    (∀ x ∈ D, ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ ≤ M) →
    (∀ x ∈ D, ∀ y ∈ D,
      ‖detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) -
        detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)‖ ≤ M * dist x y ^ α) →
    MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) C
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem exists_positive_schauder_approximation
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ u : ℕ → CoordinateSpace n 4 → ℝ, ∃ S : ℝ, 0 < S ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j, LatticePeriodic e lat (u j)) ∧
      (∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef) ∧
      TendstoUniformlyOn (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) atTop {x | r x ≤ 0} ∧
      TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
        (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0} ∧
      (∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
        (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) S) := by
  obtain ⟨u, O, lam, M, hO, hDO, hlam, hM, hu, hup, hupos, hdiv,
    hell, hnorm, hholder, hmatnorm, hmatholder, hHlim, hOlim, hMlim⟩ :=
    OAI.Analysis.Calculus.Coefficients.exists_periodic_admissible_cofactor_approximation hn e lat hK
      hr hrp hbounded ψ hψ hψp hψpos hα hα1
  obtain ⟨S, hS, hSb⟩ := hschauder lam M hlam hM
  refine ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, ?_⟩
  intro j
  exact hSb (u j) (hu j) (hup j) (hupos j)
    (fun x hx ↦ hell j x (hDO hx)) (hnorm j) (hholder j)
omit [FiniteDimensional ℝ P] in
theorem exists_rough_moore_solution_of_convergent_cofactor_family
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α S : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hS : 0 < S)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (u : ℕ → CoordinateSpace n 4 → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hup : ∀ j, LatticePeriodic e lat (u j))
    (hupos : ∀ j x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)).PosDef)
    (hHlim : TendstoUniformlyOn (fun j x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) atTop {x | r x ≤ 0})
    (hMlim : TendstoUniformlyOn (fun j x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x))
      (fun x ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) atTop {x | r x ≤ 0})
    (hSest : ∀ j, MooreDirichletSchauderSupEstimate e lat hΩD α
      (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u j) x) S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  obtain ⟨B, hB, N, hNb⟩ := eventually_periodic_moore_C0_bound hn e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded (hψ.of_le (by norm_num)) hψp hrpos hψpos u hMlim
  refine ⟨S * (1 + B), mul_pos hS (by linarith), ?_⟩
  intro f
  apply exists_rough_moore_solution_of_schauder_and_C0 hn e lat hK hr hrp hbounded hreg
    hα hα1 hS.le hB.le (fun j ↦ u (N + j)) (fun j ↦ hu (N + j))
    (fun j ↦ hup (N + j)) (fun j ↦ hupos (N + j))
    (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ?_ (fun j ↦ hSest (N + j)) ?_ f
  · intro x
    exact ((OAI.Analysis.Calculus.Coefficients.tendstoUniformlyOn_nat_add hHlim N).tendsto_at x.property)
  · intro j G hG
    exact hNb (N + j) (by omega) (fun x hx ↦ hupos (N + j) x hx.le) G hG
omit [FiniteDimensional ℝ P] in
theorem exists_C3_moore_dirichlet_solution_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  obtain ⟨u, S, hS, hu, hup, hupos, hHlim, hMlim, hSest⟩ :=
    exists_positive_schauder_approximation hn e lat hK hr.continuous hrp hbounded
      hα.le hα1 hschauder ψ hψ hψp hψpos
  exact exists_rough_moore_solution_of_convergent_cofactor_family hn e lat hK hr hrp hbounded
    hreg hrpos hα hα1 hS ψ hψ hψp hψpos u hu hup hupos hHlim hMlim hSest
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ChartForcing ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
theorem continuous_of_positive_holder_bound
    {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} {α B : ℝ}
    (hα : 0 < α) (hh : ∀ x y, |g x - g y| ≤ B * dist x y ^ α) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun y : X ↦ B * dist y x ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : X ↦ B * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  filter_upwards [ht (gt_mem_nhds hε)] with y hy
  have hd : dist (g y) (g x) ≤ B * dist y x ^ α := by
    simpa only [Real.dist_eq] using hh y x
  exact hd.trans_lt hy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem exists_compact_convex_chart_bound
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ∀ y ∈ S, dist (G x) (G y) ≤ L * dist x y := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro x hx y hy
  have hder z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ |M| + 1 :=
    (hM z hz).trans ((le_abs_self M).trans (by linarith))
  simpa only [dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hder hSc hy hx
theorem exists_chart_raw_forcing_extension
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set E, MapsTo G S K →
      ∀ B : ℝ, 0 ≤ B → ∀ g : E → ℝ,
      (∀ x ∈ K, |g x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ B * dist x y ^ α) →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = g (G x)) ∧ ‖F‖ ≤ C * B := by
  obtain ⟨L, hL, hLb⟩ := exists_compact_convex_chart_bound G hG hS hSc
  let C := 1 + L ^ α
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have := Real.rpow_nonneg hL.le α
    linarith
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro K hGK B hB g hgn hgh
  let f : S → ℝ := fun x ↦ g (G x)
  have hfn (x : S) : ‖f x‖ ≤ C * B := by
    change |g (G x)| ≤ C * B
    exact (hgn (G x) (hGK x.property)).trans (by nlinarith)
  have hfh (x y : S) : |f x - f y| ≤ (C * B) * dist x y ^ α := by
    calc
      |f x - f y| ≤ B * dist (G x) (G y) ^ α := hgh _ (hGK x.property) _ (hGK y.property)
      _ ≤ B * (L * dist (x : E) (y : E)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hLb x x.property y y.property) hα.le) hB
      _ = (L ^ α * B) * dist x y ^ α := by
        rw [Real.mul_rpow hL.le dist_nonneg]
        simp only [Subtype.dist_eq]
        ring
      _ ≤ (C * B) * dist x y ^ α := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg α)
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hB
  obtain ⟨F, hF, hFn⟩ := OAI.Analysis.PDE.Elliptic.exists_convex_holder_extension_of_bounds
    hne hS.isComplete hSc hα.le (mul_nonneg (zero_le_one.trans hC1) hB)
    f (continuous_of_positive_holder_bound hα hfh) hfn
    (fun x y ↦ by simpa only [Real.norm_eq_abs] using hfh x y)
  exact ⟨F, fun x hx ↦ hF ⟨x, hx⟩, hFn⟩
theorem exists_chart_forcing_extension
    (G : E → E) (hG : ContDiff ℝ 1 G) {S : Set E}
    (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set E, ∀ hGK : MapsTo G S K,
      ∀ f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α, ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
        (∀ x (hx : x ∈ S), OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f ⟨G x, hGK hx⟩) ∧
          ‖F‖ ≤ C * ‖f‖ := by
  classical
  obtain ⟨C, hC, hCe⟩ := exists_chart_raw_forcing_extension G hG hne hS hSc hα
  refine ⟨C, hC, ?_⟩
  intro K hGK f
  let g : E → ℝ := fun x ↦ if hx : x ∈ K then OAI.Analysis.Normed.Function.Holder.HolderMap.value f ⟨x, hx⟩ else 0
  have hgn x (hx : x ∈ K) : |g x| ≤ ‖f‖ := by
    simpa only [g, dif_pos hx, Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f ⟨x, hx⟩
  have hgh x (hx : x ∈ K) y (hy : y ∈ K) : |g x - g y| ≤ ‖f‖ * dist x y ^ α := by
    simpa only [g, dif_pos hx, dif_pos hy, Real.norm_eq_abs, Subtype.dist_eq] using
      OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨F, hF, hFn⟩ := hCe K hGK ‖f‖ (norm_nonneg f) g hgn hgh
  refine ⟨F, ?_, hFn⟩
  intro x hx
  rw [hF x hx]
  exact dif_pos (hGK hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.ChartSchauder ===
section
open Set Metric InnerProductSpace Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
theorem boundary_chart_schauder (hm : 3 ≤ m) (k : Fin m)
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ K}
    (himage : MapsTo G (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) K)
    (hinv : ∀ z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2),
      (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {C ell Λ N α : ℝ} (hC : 0 < C)
    (hDG : ‖fderiv ℝ G 0‖ ≤ C) (hDP : ‖fderiv ℝ P (G 0)‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ * ‖v‖^2) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N * dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2), z k = 0 → u (G z) = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
      (∀ x ∈ K, |F x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |F x-F y| ≤ B * dist x y^α) →
      (∀ x ∈ K, |u x| ≤ M) →
      (∀ x ∈ K, OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      SchauderJetBoundsOn (fun z => u (G z)) (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 δ)
        α (ε*‖U‖+D*(B+M)) := by
  let S := OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2)
  have hS0 : (0 : (EuclideanSpace ℝ (Fin m))) ∈ S := ⟨mem_closedBall_self (by norm_num), by simp⟩
  have hSc := OAI.Analysis.PDE.Elliptic.isCompact_closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2)
  have hSv := OAI.Analysis.PDE.Elliptic.convex_closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2)
  obtain ⟨CA, hCA, hfields⟩ := OAI.Analysis.PDE.Schauder.exists_chart_matrix_holder_fields G P hG
    (hP.of_le (by norm_num)) ⟨0, hS0⟩ hSc hSv (coordinate_half_patch_diameter k) hα.le hα1.le
  obtain ⟨CF, hCF, hforcing⟩ := exists_chart_raw_forcing_extension G
    (hG.of_le (by norm_num)) ⟨0, hS0⟩ hSc hSv hα
  let ell' := ell / C^2
  let Λ' := Λ * C^2
  have hell' : 0 < ell' := div_pos hell (sq_pos_of_pos hC)
  have hΛ' : 0 ≤ Λ' := mul_nonneg hΛ (sq_nonneg C)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell' hΛ'
      (mul_nonneg hCA.le hN) (mul_nonneg hCA.le hN) (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r * Real.sqrt Λ' < (1/2 : ℝ)/2 := by
    have hlt : r * (Real.sqrt Λ' + 1) < (1/8 : ℝ) :=
      (lt_div_iff₀ (by positivity)).mp hrnear
    nlinarith
  have himage' : MapsTo G ({x : (EuclideanSpace ℝ (Fin m)) | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact himage ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := exists_uniform_halfspace_equiv_chart_hessian_bound
    k G hG (by norm_num : (0 : ℝ) < 1/2) hr (Real.sqrt_nonneg Λ') hrK
      himage' (hΩK := hΩK) hα.le hα1.le
  have hnear (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ ball 0 (1/8)) (hzk : 0 ≤ z k) : z ∈ S := by
    exact ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hz), hzk⟩
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  let D := D₀*(CF+1)+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hz F B M hB hM hFn hFh hun heq U hU0 hU1 hU2
  obtain ⟨A', b, hA'n, hbn, hA', hb⟩ := hfields A hA N hN
    (fun z hz => hAn (G z) (himage hz)) (by
      intro x hx y hy
      simpa only [dist_eq_norm] using hAh (G x) (himage hx) (G y) (himage hy))
  obtain ⟨F', hF', hF'n⟩ := hforcing K himage B hB F hFn hFh
  have h0K : G 0 ∈ K := himage hS0
  have hji := (OAI.Analysis.PDE.Elliptic.chart_jacobians_inverse
    (hP.differentiable (by norm_num) (G 0)) (hG.differentiable (by norm_num) 0) (hinv 0 hS0)).1
  have helliptic := chart_matrix_ellipticity (fderiv ℝ P (G 0)) (fderiv ℝ G 0) (A (G 0))
    hji (hAs _ h0K) hC hDP hDG hell hΛ (hAl _ h0K) (hAu _ h0K)
  rw [← hA' 0 hS0] at helliptic
  obtain ⟨L, hLplane, hL, hLi, hLestimate⟩ := hestimate A' hA'n 0 (by simp)
    helliptic.1 helliptic.2.1 helliptic.2.2
  have hcut := (hcutoff L hL hLplane u (hu.of_le (by norm_num)) U hU0 hU1 hU2).2
  have hw : ContDiff ℝ 3 (fun z => u (G z)) := hu.comp hG
  have hflat := hLestimate b hbn (fun z => u (G z)) hw
    (fun z hzn hzk => hz z (hnear z hzn hzk.ge) hzk) F' (CH*‖U‖) M
    (mul_nonneg hCH.le (norm_nonneg U)) hM
    (fun z hzn hzk => hun (G z) (himage (hnear z hzn hzk))) (by
      intro z hzn hzk
      have hzs := hnear z hzn hzk
      rw [OAI.Analysis.PDE.Schauder.chart_nondivergence_equation A G P u (hG.of_le (by norm_num))
        (hP.of_le (by norm_num)) (hu.of_le (by norm_num)) A' b z
        (hAs _ (himage hzs)) (hinv z hzs) (hA' z hzs) (hb z hzs),
        hF' z hzs, heq _ (himage hzs)]) (by simpa only [zero_add] using hcut)
  have hsmall : ε/(CH+1) * (CH*‖U‖) ≤ ε*‖U‖ := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ = (CH/(CH+1))*(ε*‖U‖) := by ring
      _ ≤ 1*(ε*‖U‖) := mul_le_mul_of_nonneg_right hc (mul_nonneg hε.le (norm_nonneg U))
      _ = _ := one_mul _
  have hforce : D₀*(‖F'‖+M) ≤ D*(B+M) := by
    have hbase : ‖F'‖+M ≤ (CF+1)*(B+M) := by nlinarith
    have hDbase : D₀*(CF+1) ≤ D := by dsimp only [D]; linarith
    exact (mul_le_mul_of_nonneg_left hbase hD₀.le).trans
      ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDbase (add_nonneg hB hM)))
  have htotal : ε/(CH+1)*(CH*‖U‖)+D₀*(‖F'‖+M) ≤ ε*‖U‖+D*(B+M) :=
    add_le_add hsmall hforce
  have hvalue : M ≤ ε*‖U‖+D*(B+M) := by
    have hD1 : 1 ≤ D := by
      have hp : 0 ≤ D₀*(CF+1) := mul_nonneg hD₀.le (by positivity)
      dsimp only [D]
      linarith
    nlinarith [mul_nonneg hε.le (norm_nonneg U)]
  have hδnear (z : (EuclideanSpace ℝ (Fin m))) (hzn : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (δ/2)) : z ∈ ball 0 δ :=
    (closedBall_subset_ball (by linarith)) hzn.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).1).trans hvalue
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).2.1).trans htotal
  · intro z hzn
    exact ((hflat.1 z (hδnear z hzn) hzn.2).2.2).trans htotal
  · intro x hx y hy
    exact (hflat.2 x (hδnear x hx) hx.2 y (hδnear y hy) hy.2).trans
      (mul_le_mul_of_nonneg_right htotal (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.SchauderReturn ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_chart_schauder_return_bound
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {D S T : Set E} (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S)
    (hinv : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, G (P y) = y)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn (fun z ↦ u (G z)) S α M → SchauderJetBoundsOn u T α (C*M) := by
  obtain ⟨C,hC,hcomp⟩ := exists_schauder_composition_bound P hP hDc hDv hSv hTD hPS hα hα1
  refine ⟨C,hC,?_⟩
  intro u hu M hM hb
  have hw : ContDiff ℝ 2 (fun z ↦ u (G z)) := hu.comp (hG.of_le (by norm_num))
  have hbound := hcomp (fun z ↦ u (G z)) hw M hM hb
  apply hbound.congr_germ
  intro x hx
  filter_upwards [hinv x hx] with y hy
  exact congrArg u hy
theorem exists_chart_schauder_return_bound_of_open
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {D S T V : Set E} (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S) (hV : IsOpen V) (hTV : T ⊆ V)
    (hinv : ∀ x ∈ V, G (P x) = x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn (fun z ↦ u (G z)) S α M → SchauderJetBoundsOn u T α (C*M) := by
  apply exists_chart_schauder_return_bound G P hG hP hDc hDv hSv hTD hPS _ hα hα1
  intro x hx
  filter_upwards [hV.mem_nhds (hTV hx)] with y hy
  exact hinv y hy
theorem exists_closedBall_chart_schauder_return_bound
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (a : E) (R : ℝ) {K S V : Set E} (hSv : Convex ℝ S)
    (hPS : MapsTo P (closedBall a R ∩ K) S) (hV : IsOpen V)
    (hTV : closedBall a R ∩ K ⊆ V) (hinv : ∀ x ∈ V, G (P x) = x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      (∀ z ∈ S, |u (G z)| ≤ M) →
      (∀ z ∈ S, ‖fderiv ℝ (fun y ↦ u (G y)) z‖ ≤ M) →
      (∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z‖ ≤ M) →
      (∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ u (G z))) y‖ ≤ M*‖x-y‖^α) →
      (∀ x ∈ closedBall a R ∩ K, |u x| ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ‖fderiv ℝ u x‖ ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ∀ y ∈ closedBall a R ∩ K,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ C*M*‖x-y‖^α) := by
  obtain ⟨C,hC,hreturn⟩ := exists_chart_schauder_return_bound_of_open G P hG hP
    (isCompact_closedBall a R) (convex_closedBall a R) hSv (fun _ hx ↦ hx.1)
    hPS hV hTV hinv hα hα1
  refine ⟨C,hC,?_⟩
  intro u hu M hM h0 h1 h2 hH
  have hh := hreturn u hu M hM ⟨h0,h1,h2,hH⟩
  exact ⟨hh.value,hh.first,hh.second,hh.second_holder⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DirichletCoordinateChart ===
section
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem exists_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ 3 r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v, c, C₀, G₀, P₀, hv, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    exists_bounded_normalized_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ 3 G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ 3 P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁, hC₁, hB₁⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C₂, _, hB₂⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨c, max C₁ C₂, G, P, hc, hC₁.trans (le_max_left _ _), hG, hP, ?_, ?_⟩
  · simpa only [G, map_zero] using hGzero
  intro z hz
  have hzQ : Q z ∈ Metric.closedBall 0 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Q.norm_map] using hz
  have hch := hchart (Q z) hzQ
  have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
    have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
    filter_upwards [hh] with y hy
    change Q.symm (P₀ (G₀ (Q y))) = y
    change P₀ (G₀ (Q y)) = Q y at hy
    rw [hy, Q.symm_apply_apply]
  have hnormal : inner ℝ v (Q z) = z k := by
    rw [← hQ, Q.inner_map_map]
    change inner ℝ (EuclideanSpace.single k (1 : ℝ)) z = z k
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hB := hB₁ z hz
  have hBP := hB₂ (G z) ⟨z, hz, rfl⟩
  refine ⟨hch.1, hinv, ?_, hB.1.trans (le_max_left _ _),
    hB.2.1.trans (le_max_left _ _), hB.2.2.trans (le_max_left _ _),
    hBP.1.trans (le_max_right _ _)⟩
  exact hch.2.2.1.trans (congrArg (fun t : ℝ => -c * t) hnormal)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Pointwise ===
section
open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
theorem boundary_pointwise_schauder (hm : 3 ≤ m) (k : Fin m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (a : (EuclideanSpace ℝ (Fin m)))
    (hra : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {ell Λ N α : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ * ‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N * dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B * dist x y^α) →
      (∀ x, r x ≤ 0 → |u x| ≤ M) →
      (∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      SchauderJetBoundsOn u (closedBall a δ ∩ {x | r x ≤ 0})
        α (ε*‖U‖+D*(B+M)) := by
  obtain ⟨c, C, G, P, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_coordinate_chart k hr a hreg isOpen_univ (mem_univ a)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have h0 : (0 : (EuclideanSpace ℝ (Fin m))) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  have hsmall (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) :
      z ∈ closedBall 0 2 := (closedBall_subset_closedBall (by norm_num)) hz.1
  have hlevel (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ closedBall 0 2) : r (G z) = -c*z k := by
    simpa only [hra, sub_zero] using (hchart z hz).2.2.1
  have himage : MapsTo G (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) {x | r x ≤ 0} := by
    intro z hz
    change r (G z) ≤ 0
    rw [hlevel z (hsmall z hz)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hz.2
  obtain ⟨δ₀, hδ₀, hlocal⟩ := boundary_chart_schauder hm k G P hG hP
    (hΩK := hΩD) himage (fun z hz => (hchart z (hsmall z hz)).2.1)
    hCpos (hchart 0 h0).2.2.2.1 (hchart 0 h0).2.2.2.2.2.2
    hell hΛ hN hα hα1
  obtain ⟨_, δ, hδ, V, hV, _, hδV, hGP, _, hPS⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_coordinate_chart_coverage k hc hP hG hG0 (hchart 0 h0).2.1
      (fun z hz => (hchart z hz).2.2.1) hra hδ₀
  have hPSc : MapsTo P (closedBall a δ ∩ {x | r x ≤ 0})
      (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 δ₀) := by
    intro x hx
    exact ⟨ball_subset_closedBall (hPS hx).1, (hPS hx).2⟩
  obtain ⟨CR, hCR, hreturn⟩ := exists_closedBall_chart_schauder_return_bound G P hG hP a δ
    (OAI.Analysis.PDE.Elliptic.convex_closedCoordinateHalfPatch k 0 δ₀) hPSc hV (fun x hx => hδV hx.1) hGP hα.le hα1.le
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D, hD, hestimate⟩ := hlocal (ε/(CR+1)) (div_pos hε (by positivity))
  refine ⟨CR*D, mul_pos hCR hD, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hu0 F B M hB hM hFn hFh hun heq U hU0 hU1 hU2
  have hzero (z : (EuclideanSpace ℝ (Fin m))) (hz : z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)) (hzk : z k = 0) :
      u (G z) = 0 := by
    apply hu0
    rw [hlevel z (hsmall z hz), hzk, mul_zero]
  have hb := hestimate A hA hAs hAl hAu hAn hAh u hu hzero F B M hB hM
    hFn hFh hun heq U hU0 hU1 hU2
  have hbound : 0 ≤ ε/(CR+1)*‖U‖+D*(B+M) := by positivity
  obtain ⟨h0, h1, h2, hH⟩ := hreturn u (hu.of_le (by norm_num)) _ hbound
    hb.value hb.first hb.second hb.second_holder
  have hback : SchauderJetBoundsOn u (closedBall a δ ∩ {x | r x ≤ 0}) α
      (CR*(ε/(CR+1)*‖U‖+D*(B+M))) := ⟨h0, h1, h2, hH⟩
  apply hback.mono_bound
  have hcsmall : CR/(CR+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hsmall' := mul_le_mul_of_nonneg_right hcsmall (mul_nonneg hε.le (norm_nonneg U))
  calc
    _ = (CR/(CR+1))*(ε*‖U‖)+(CR*D)*(B+M) := by ring
    _ ≤ ε*‖U‖+(CR*D)*(B+M) :=
      add_le_add (by simpa only [one_mul] using hsmall') le_rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.JetAbsorption ===
section
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance periodicAbsorbFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance periodicAbsorbFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance periodicAbsorbSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance periodicAbsorbSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem lattice_C2Holder_norm_absorption
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (ρ : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}) → ℝ)
    (hρ : ∀ x, 0 < ρ x)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (u : I → E → F) (hup : ∀ i, LatticePeriodic e b (u i))
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (v : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv₀ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x = u i x)
    (hv₁ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x = fderiv ℝ (u i) x)
    (hv₂ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (v i) x = fderiv ℝ (fderiv ℝ (u i)) x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i
      (x y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ x →
        ‖u i y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (u i) y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ x →
          ‖fderiv ℝ (fderiv ℝ (u i)) y - fderiv ℝ (fderiv ℝ (u i)) z‖ ≤
            (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA, hcover⟩ := OAI.Analysis.PDE.Schauder.compact_fixed_cover_holder_constant
    (E := E →L[ℝ] E →L[ℝ] F) ρ hρ hα
  let J := 3*A+1
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨D, hD, hloc⟩ := hlocal (1/(2*J)) (by positivity)
  refine ⟨2*J*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  let M := (1/(2*J))*‖v i‖+D*N i
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint (x : S) := hloc i x x (by simpa using (hρ x).le)
  have hzero := lattice_norm_le_of_thickened_cell e b hrp hbounded (u i) (hup i)
    (fun x hx => (hpoint ⟨x, hx⟩).1)
  have hfirst := lattice_norm_le_of_thickened_cell e b hrp hbounded
    (fderiv ℝ (u i)) (hup i).fderiv (fun x hx => (hpoint ⟨x, hx⟩).2.1)
  obtain ⟨hn, hh⟩ := hcover (fun x : S => fderiv ℝ (fderiv ℝ (u i)) x) M hM
    (fun x y hy => (hloc i x y hy).2.2)
  have htop : ‖(v i).val.2.2‖ ≤ 3*(A*M) :=
    lattice_holder_norm_le_of_thickened_cell e b hrp hbounded hα.le
      (mul_nonneg hA.le hM) (fderiv ℝ (fderiv ℝ (u i))) (hup i).fderiv.fderiv
      (v i).val.2.2 (hv₂ i) (fun x hx => hn ⟨x, hx⟩)
      (fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩)
  have hzeroN : ‖(v i).val.1‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr (by
    intro x
    change ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x‖ ≤ M
    rw [hv₀]
    exact hzero x x.property)
  have hfirstN : ‖(v i).val.2.1‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr (by
    intro x
    change ‖OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x‖ ≤ M
    rw [hv₁]
    exact hfirst x x.property)
  have hMJ : M ≤ J*M := by dsimp [J]; nlinarith
  have hAM : 3*(A*M) ≤ J*M := by dsimp [J]; nlinarith
  have hnorm : ‖v i‖ ≤ J*M :=
    max_le (hzeroN.trans hMJ) (max_le (hfirstN.trans hMJ) (htop.trans hAM))
  have hid : J*M = ‖v i‖/2+J*D*N i := by dsimp [M]; field_simp
  rw [hid] at hnorm
  nlinarith only [hnorm]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PointwiseSchauderAbsorption ===
section
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance pointwiseAbsorbFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance pointwiseAbsorbFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance pointwiseAbsorbSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance pointwiseAbsorbSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem lattice_C2Holder_norm_absorption_of_pointwise
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (u : I → E → F) (hup : ∀ i, LatticePeriodic e b (u i))
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (v : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv₀ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v i) x = u i x)
    (hv₁ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (v i) x = fderiv ℝ (u i) x)
    (hv₂ : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (v i) x = fderiv ℝ (fderiv ℝ (u i)) x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
      ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i
      (y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ →
        ‖u i y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (u i) y‖ ≤ ε * ‖v i‖ + D * N i ∧
        ‖fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ →
          ‖fderiv ℝ (fderiv ℝ (u i)) y - fderiv ℝ (fderiv ℝ (u i)) z‖ ≤
            (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨ρ, hρ, huniform⟩ := OAI.Analysis.PDE.Schauder.compact_pointwise_jet_constants
    (fun i (x : S) => u i x)
    (fun i (x : S) => fderiv ℝ (u i) x)
    (fun i (x : S) => fderiv ℝ (fderiv ℝ (u i)) x)
    α (fun i => ‖v i‖) N hN hlocal
  apply lattice_C2Holder_norm_absorption e b hK hr hrp hbounded ρ hρ hα
    u hup v hv₀ hv₁ hv₂ N hN
  intro ε hε
  obtain ⟨D, hD, hb⟩ := huniform ε hε
  exact ⟨D, hD, fun i x y hy => hb i x y hy⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SchauderFamily ===
section
open Set Metric Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {P V ι I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance periodicFamilyFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance periodicFamilyFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance periodicFamilySecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance periodicFamilySecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem periodic_schauder_family (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N)
    (A : I → (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (hA : ∀ i, Continuous (A i))
    (hAs : ∀ i x, r x ≤ 0 → (A i x).toLinearMap.IsSymmetric)
    (hAl : ∀ i x, r x ≤ 0 → ∀ z, ell*‖z‖^2 ≤ inner ℝ z (A i x z))
    (hAu : ∀ i x, r x ≤ 0 → ∀ z, inner ℝ z (A i x z) ≤ Λ*‖z‖^2)
    (hAn : ∀ i x, r x ≤ 0 → ‖A i x‖ ≤ N)
    (hAh : ∀ i x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖A i x-A i y‖ ≤ N*dist x y^α)
    (u : I → (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ∀ i, ContDiff ℝ 3 (u i))
    (hup : ∀ i, LatticePeriodic e b (u i))
    (hu0 : ∀ i x, r x = 0 → u i x = 0)
    (F : I → (EuclideanSpace ℝ (Fin m)) → ℝ) (B M : I → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hFn : ∀ i x, r x ≤ 0 → |F i x| ≤ B i)
    (hFh : ∀ i x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      |F i x-F i y| ≤ B i*dist x y^α)
    (hun : ∀ i x, r x ≤ 0 → |u i x| ≤ M i)
    (heq : ∀ i x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace (A i) (u i) x = F i x)
    (U : I → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU0 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (U i) x = u i x)
    (hU1 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U i) x = fderiv ℝ (u i) x)
    (hU2 : ∀ i x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U i) x = fderiv ℝ (fderiv ℝ (u i)) x) :
    ∃ C > 0, ∀ i, ‖U i‖ ≤ C*(B i+M i) := by
  apply lattice_C2Holder_norm_absorption_of_pointwise e b hK hr.continuous hrp hbounded hα
    u hup U hU0 hU1 hU2 (fun i => B i+M i) (fun i => add_nonneg (hB i) (hM i))
  intro x
  have hx : r (x : (EuclideanSpace ℝ (Fin m))) ≤ 0 := x.property.2
  rcases lt_or_eq_of_le hx with hxi | hxb
  · have hopen : IsOpen {z : (EuclideanSpace ℝ (Fin m)) | r z < 0} := isOpen_lt hr.continuous continuous_const
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp hopen x hxi
    have hρclosed : closedBall (x : (EuclideanSpace ℝ (Fin m))) (ρ/2) ⊆ {z : (EuclideanSpace ℝ (Fin m)) | r z ≤ 0} := by
      intro z hz
      have hzb : z ∈ ball (x : (EuclideanSpace ℝ (Fin m))) ρ := lt_of_le_of_lt hz (half_lt_self hρ)
      have hzneg : r z < 0 := hρball hzb
      exact hzneg.le
    obtain ⟨δ, hδ, hlocal⟩ := interior_pointwise_schauder (hΩK := hΩD)
      hm hα hα1 hell hΛ hN (half_pos hρ) x hρclosed
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hestimate⟩ := hlocal ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    obtain ⟨hjets, hholder⟩ := hestimate (A i) (hAs i) (hAn i)
      (by simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hAh i) (hAl i x hx) (hAu i x hx)
      (u i) (hu i) (F i) (U i) (hU0 i) (hU1 i) (hU2 i) (B i) (M i) (hB i) (hM i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hun i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hFn i)
      (by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, dist_eq_norm] using hFh i) (heq i)
    have hyball : (y : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ := hy
    obtain ⟨h0, h1, h2⟩ := hjets y hyball
    refine ⟨h0, h1, h2, ?_⟩
    intro z hz
    have hzball : (z : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ := hz
    simpa only [Subtype.dist_eq, dist_eq_norm] using hholder y hyball z hzball
  · let k : Fin m := ⟨0, by omega⟩
    obtain ⟨δ, hδ, hlocal⟩ := boundary_pointwise_schauder (hΩD := hΩD)
      hm k r hr x hxb (hreg x hxb) hell hΛ hN hα hα1
    refine ⟨δ, hδ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hestimate⟩ := hlocal ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    have hjet := hestimate (A i) (hA i) (hAs i) (hAl i) (hAu i) (hAn i) (hAh i)
      (u i) (hu i) (hu0 i) (F i) (B i) (M i) (hB i) (hM i)
      (hFn i) (hFh i) (hun i) (heq i) (U i) (hU0 i) (hU1 i) (hU2 i)
    have hyball : (y : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ ∩ {z | r z ≤ 0} := ⟨hy, y.property.2⟩
    refine ⟨?_, hjet.first y hyball, hjet.second y hyball, ?_⟩
    · simpa only [Real.norm_eq_abs] using hjet.value y hyball
    intro z hz
    have hzball : (z : (EuclideanSpace ℝ (Fin m))) ∈ closedBall (x : (EuclideanSpace ℝ (Fin m))) δ ∩ {z | r z ≤ 0} := ⟨hz, z.property.2⟩
    simpa only [Subtype.dist_eq, dist_eq_norm] using hjet.second_holder y hyball z hzball
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SchauderData ===
section
open Set Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public structure PeriodicSchauderData
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α ell Λ N : ℝ) where
  coefficient : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))
  coefficient_continuous : Continuous coefficient
  coefficient_symmetric : ∀ x, r x ≤ 0 → (coefficient x).toLinearMap.IsSymmetric
  elliptic_lower : ∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)),
    ell*‖v‖^2 ≤ inner ℝ v (coefficient x v)
  elliptic_upper : ∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)),
    inner ℝ v (coefficient x v) ≤ Λ*‖v‖^2
  coefficient_norm : ∀ x, r x ≤ 0 → ‖coefficient x‖ ≤ N
  coefficient_holder : ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖coefficient x-coefficient y‖ ≤ N*dist x y^α
  solution : (EuclideanSpace ℝ (Fin m)) → ℝ
  solution_smooth : ContDiff ℝ 3 solution
  solution_periodic : LatticePeriodic e b solution
  solution_zero : ∀ x, r x = 0 → solution x = 0
  forcing : (EuclideanSpace ℝ (Fin m)) → ℝ
  forcingBound : ℝ
  forcingBound_nonneg : 0 ≤ forcingBound
  forcing_norm : ∀ x, r x ≤ 0 → |forcing x| ≤ forcingBound
  forcing_holder : ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    |forcing x-forcing y| ≤ forcingBound*dist x y^α
  equation : ∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace coefficient solution x = forcing x
  jets : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α
  jets_value : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value jets x = solution x
  jets_first : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative jets x = fderiv ℝ solution x
  jets_second : ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jets x = fderiv ℝ (fderiv ℝ solution) x
omit [Fintype ι] in
theorem PeriodicSchauderData.solution_bound
    {e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : (EuclideanSpace ℝ (Fin m)) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α ell Λ N : ℝ}
    (d : PeriodicSchauderData e b r hΩD α ell Λ N)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : r x ≤ 0) : |d.solution x| ≤ ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖ := by
  have hv := (OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets).norm_coe_le_norm ⟨x, hx⟩
  simpa only [d.jets_value, Real.norm_eq_abs] using hv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.Schauder ===
section
open Set Module InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_periodic_schauder_data (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ d : PeriodicSchauderData e b r hΩD α ell Λ N,
      ‖d.jets‖ ≤ C*(d.forcingBound+‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖) := by
  let I := PeriodicSchauderData e b r hΩD α ell Λ N
  exact periodic_schauder_family hm e b hK r hr hrp hbounded hreg
    hα hα1 hell hΛ hN
    (fun d : I => d.coefficient) (fun d => d.coefficient_continuous)
    (fun d => d.coefficient_symmetric) (fun d => d.elliptic_lower)
    (fun d => d.elliptic_upper) (fun d => d.coefficient_norm) (fun d => d.coefficient_holder)
    (fun d => d.solution) (fun d => d.solution_smooth) (fun d => d.solution_periodic)
    (fun d => d.solution_zero) (fun d => d.forcing) (fun d => d.forcingBound)
    (fun d => ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value d.jets‖) (fun d => d.forcingBound_nonneg)
    (fun d => norm_nonneg _) (fun d => d.forcing_norm) (fun d => d.forcing_holder)
    (fun d => d.solution_bound) (fun d => d.equation) (fun d => d.jets)
    (fun d => d.jets_value) (fun d => d.jets_first) (fun d => d.jets_second)
theorem uniform_periodic_schauder (hm : 3 ≤ m)
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {α ell Λ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A →
      (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x, r x ≤ 0 → ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N*dist x y^α) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → LatticePeriodic e b u →
      (∀ x, r x = 0 → u x = 0) →
      ∀ (F : (EuclideanSpace ℝ (Fin m)) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, r x ≤ 0 → |F x| ≤ B) →
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B*dist x y^α) →
      (∀ x, r x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ‖U‖ ≤ C*(B+‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖) := by
  obtain ⟨C, hC, hdata⟩ := uniform_periodic_schauder_data hm e b hK r hr hrp hbounded hreg
    (hΩD := hΩD) hα hα1 hell hΛ hN
  refine ⟨C, hC, ?_⟩
  intro A hA hAs hAl hAu hAn hAh u hu hup hu0 F B hB hFn hFh heq U hU0 hU1 hU2
  exact hdata {
    coefficient := A
    coefficient_continuous := hA
    coefficient_symmetric := hAs
    elliptic_lower := hAl
    elliptic_upper := hAu
    coefficient_norm := hAn
    coefficient_holder := hAh
    solution := u
    solution_smooth := hu
    solution_periodic := hup
    solution_zero := hu0
    forcing := F
    forcingBound := B
    forcingBound_nonneg := hB
    forcing_norm := hFn
    forcing_holder := hFh
    equation := heq
    jets := U
    jets_value := hU0
    jets_first := hU1
    jets_second := hU2 }
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.GlobalSchauder ===
section
open Set Module InnerProductSpace
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance mooreGlobalFirstGroup : NormedAddCommGroup (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance mooreGlobalFirstSpace : NormedSpace ℝ (CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance mooreGlobalSecondGroup : NormedAddCommGroup
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance mooreGlobalSecondSpace : NormedSpace ℝ
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
theorem uniform_periodic_moore_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    (r : CoordinateSpace n 4 → ℝ) (hr : ContDiff ℝ 3 r)
    (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    UniformPeriodicMooreSchauderEstimate e b hΩD α := by
  intro lam M hlam hM
  let L := (flattenFourSlots n).symm
  let e' := L.toContinuousLinearEquiv.trans e
  let r' := r ∘ L
  have hgeometry := fourSlot_schauder_geometry e b hr hrp hbounded hreg
  have hΩD' : L ⁻¹' {x | r x < 0} ⊆ L ⁻¹' {x | r x ≤ 0} := preimage_mono hΩD
  obtain ⟨C, hC, hest⟩ := uniform_periodic_schauder (m := n * 4) (by omega)
    e' b hK r' hgeometry.1 hgeometry.2.1 hgeometry.2.2.1 hgeometry.2.2.2
    (hΩD := hΩD') hα hα1 hlam hM.le hM.le
  refine ⟨C, hC, ?_⟩
  intro ψ hψ _hψp _hpos hlower hnorm hholder B hB F hFn hFh U _hUD u hu hup hu0 hU0 hU1 hU2 heq
  let A := fun x => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let A' := fun x => isometryConjugate L (A (L x))
  have hAc : Continuous A := continuous_moore_schauder_coefficient (hψ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hA'c : Continuous A' := continuous_isometryConjugate_field L A hAc
  have hA's : ∀ x, r' x ≤ 0 → (A' x).toLinearMap.IsSymmetric := by
    intro x _
    exact isometryConjugate_isSymmetric L _ (detRealOperator_isSymmetric _)
  have hA'l : ∀ x, r' x ≤ 0 → ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A' x v) := by
    intro x hx v
    calc
      lam * ‖v‖ ^ 2 = lam * ‖L v‖ ^ 2 := by rw [L.norm_map]
      _ ≤ inner ℝ (L v) (A (L x) (L v)) := hlower (L x) hx (L v)
      _ = inner ℝ (A (L x) (L v)) (L v) := real_inner_comm _ _
      _ = inner ℝ (A' x v) v := (inner_isometryConjugate L (A (L x)) v v).symm
      _ = inner ℝ v (A' x v) := real_inner_comm _ _
  have hA'n : ∀ x, r' x ≤ 0 → ‖A' x‖ ≤ M := by
    intro x hx
    simpa only [A', norm_isometryConjugate] using hnorm (L x) hx
  have hA'u : ∀ x, r' x ≤ 0 → ∀ v, inner ℝ v (A' x v) ≤ M * ‖v‖ ^ 2 := by
    intro x hx v
    exact inner_operator_upper_of_norm_le _ (hA'n x hx) v
  have hA'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      ‖A' x - A' y‖ ≤ M * dist x y ^ α := by
    intro x hx y hy
    exact isometryConjugate_holder L A hholder hx hy
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  obtain ⟨W, hwu, hWnorm, hW0, hW1, hW2⟩ :=
    exists_C2Holder_isometry_pullback hΩ hΩD hα.le L u hu U hU0 hU1 hU2
  have hwperiodic : LatticePeriodic e' b (u ∘ L) := hup.comp_domain_equiv L.toContinuousLinearEquiv
  have hwzero : ∀ x, r' x = 0 → (u ∘ L) x = 0 := by
    intro x hx
    change r (L x) = 0 at hx
    exact hu0 (L x) hx.le (not_lt.mpr hx.ge)
  have hF'n : ∀ x, r' x ≤ 0 → |(F ∘ L) x| ≤ B := by
    intro x hx
    exact hFn ⟨L x, hx⟩
  have hF'h : ∀ x, r' x ≤ 0 → ∀ y, r' y ≤ 0 →
      |(F ∘ L) x - (F ∘ L) y| ≤ B * dist x y ^ α := by
    intro x hx y hy
    simpa only [Function.comp_apply, Subtype.dist_eq, L.isometry.dist_eq] using
      hFh ⟨L x, hx⟩ ⟨L y, hy⟩
  have heq' : ∀ x, r' x ≤ 0 → OAI.Analysis.PDE.Elliptic.ellipticTrace A' (u ∘ L) x = (F ∘ L) x := by
    intro x hx
    rw [ellipticTrace_isometry_pullback L A u (hu.of_le (by norm_num))]
    exact ellipticTrace_eq_of_moore_jet_equation
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) u (hu.of_le (by norm_num)) U hU2 F heq (L x) hx
  have hWvalue : ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value W‖ ≤ ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    rw [hW0, ← hU0 ⟨L x, x.property⟩]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _
  calc
    ‖U‖ = ‖W‖ := hWnorm.symm
    _ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value W‖) :=
      hest A' hA'c hA's hA'l hA'u hA'n hA'h (u ∘ L) hwu hwperiodic hwzero
        (F ∘ L) B hB hF'n hF'h heq' W hW0 hW1 hW2
    _ ≤ C * (B + ‖OAI.Analysis.Normed.Function.Holder.C2Holder.value U‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hWvalue) hC.le
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderPeriodicDerivativeValue ===
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance closedC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance closedC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance closedC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem fderiv_mooreDirichletOperator_eq
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :
    fderiv ℝ (mooreDirichletOperator hα slots) f =
      (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m) (quaternionHessianField hΩK α slots f)).comp
        (quaternionHessianField hΩK α slots) := by
  let J := quaternionHessianField hΩK α slots
  have hF := ((OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField (X := K) hα m 1).differentiable
    (by norm_num) (J f)).hasFDerivAt
  have hchain : HasFDerivAt (mooreDirichletOperator hα slots)
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m) (J f)).comp J) f :=
    hF.comp f J.hasFDerivAt
  exact hchain.fderiv
theorem fderiv_mooreDirichletOperator_closed_value
    (hα : 0 ≤ α) (slots : Fin s → Q) (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (x : K) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα slots) f w) x =
      OAI.LinearAlgebra.Moore.mooreDifferential m
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots f) x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots w) x) := by
  rw [fderiv_mooreDirichletOperator_eq, ContinuousLinearMap.comp_apply]
  exact OAI.Analysis.Normed.Function.Holder.fderiv_mooreDetField_value hα m
    (quaternionHessianField hΩK α slots f) (quaternionHessianField hΩK α slots w) x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderSubtypeDerivative ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem derivative_commuting_inclusions
    {X Y E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : X →L[ℝ] E) (j : Y →L[ℝ] G)
    (F : X → Y) (H : E → G) (v : E) (u w : X)
    (hF : DifferentiableAt ℝ F u) (hH : DifferentiableAt ℝ H (v + i u))
    (heq : ∀ z, j (F z) = H (v + i z)) :
    j (fderiv ℝ F u w) = fderiv ℝ H (v + i u) (i w) := by
  have hleft : HasFDerivAt (fun z ↦ j (F z)) (j.comp (fderiv ℝ F u)) u :=
    j.hasFDerivAt.comp u hF.hasFDerivAt
  have hin : HasFDerivAt (fun z ↦ v + i z) i u := i.hasFDerivAt.const_add v
  have hright : HasFDerivAt (fun z ↦ j (F z))
      ((fderiv ℝ H (v + i u)).comp i) u := by
    simp_rw [heq]
    exact hH.hasFDerivAt.comp u hin
  exact congrArg (fun T : X →L[ℝ] G ↦ T w) (hleft.unique hright)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderPeriodicDerivative ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance derivativeC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance derivativeC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance derivativeC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_coe
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val =
      fderiv ℝ (mooreDirichletOperator hα slots) (v + u.val) w.val := by
  let X := OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let Y := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b
  let iX : X →L[ℝ] OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  let iY : Y →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α := (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := K) (α := α) e b).subtypeL
  let F : X → Y := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hF : DifferentiableAt ℝ F u :=
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv).differentiable
      (by simp) u
  have hout : DifferentiableAt ℝ (mooreDirichletOperator hα slots) (v + u.val) :=
    (contDiff_mooreDirichletOperator hα slots 1).differentiable (by norm_num) _
  exact derivative_commuting_inclusions iX iY F (mooreDirichletOperator hα slots)
    v u w hF hout (fun _ ↦ rfl)
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_closed_value
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : K) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u w).val x =
      OAI.LinearAlgebra.Moore.mooreDifferential m
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots (v + u.val)) x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots w.val) x) := by
  rw [fderiv_periodicMooreDirichletOperator_coe]
  exact fderiv_mooreDirichletOperator_closed_value hα slots (v + u.val) w.val x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.Local ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mooreLinearization_congr_germ {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (h : f =ᶠ[𝓝 x] g) : mooreLinearization A f x = mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots h]
theorem mooreLinearization_add_smul_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  have heq : (fun y ↦ f' y + c • g' y) =ᶠ[𝓝 x] (fun y ↦ f y + c • g y) := by
    filter_upwards [hfeq, hgeq] with y hfy hgy
    rw [hfy, hgy]
  rw [← mooreLinearization_congr_germ A heq, mooreLinearization_add_smul A hf' hg',
    mooreLinearization_congr_germ A hfeq, mooreLinearization_congr_germ A hgeq]
theorem mooreLinearization_nonpos_of_localMax_at {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hA : (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) : mooreLinearization A f x ≤ 0 := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  have hm : IsLocalMax f' x := by
    filter_upwards [hmax, hfeq] with y hy hfy
    rw [hfy, hfeq.self_of_nhds]
    exact hy
  obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A x) hA
  have hn := mooreLinearization_nonpos_of_localMax C hA hAC hCA
    (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A x) hA).le hf' hm
  rwa [mooreLinearization_congr_germ A hfeq] at hn
theorem mooreLinearization_smul_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  have heq : (fun y ↦ c • f' y) =ᶠ[𝓝 x] (fun y ↦ c • f y) := by
    filter_upwards [hfeq] with y hy
    rw [hy]
  rw [← mooreLinearization_congr_germ A heq, mooreLinearization_smul A hf',
    mooreLinearization_congr_germ A hfeq]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.Continuous ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem moore_strict_maximum_continuous_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hfc.mono hKD)
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
    have hnonpos := mooreLinearization_nonpos_of_localMax_at (hA y hyneg)
      (hf.contDiffAt (hΩ.mem_nhds hyneg)) hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_maximum_continuous_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_continuous_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.contDiffOn.const_smul ε))
      (hfc.add (hr.continuous.continuousOn.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul_at A (hf.contDiffAt (hΩ.mem_nhds hz)) hr.contDiffAt]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
theorem moore_linearized_zero_continuous_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiffOn ℝ 2 f {x | r x < 0})
    (hfc : ContinuousOn f {x | r x ≤ 0})
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → mooreLinearization A f x = 0)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x = 0) : ∀ x, r x ≤ 0 → f x = 0 := by
  have hp := moore_maximum_continuous_lattice e lat hC hr hf hfc hrper hfper hbounded hA
    (fun x hx ↦ (hL x hx).ge) hrL (fun x hx ↦ (hbd x hx).le)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hm := moore_maximum_continuous_lattice (M := 0) e lat hC hr (hf.const_smul (-1 : ℝ))
    (hfc.const_smul (-1 : ℝ)) hrper (hfper.smul (-1)) hbounded hA
    (by
      intro x hx
      rw [mooreLinearization_smul_at A (hf.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      simp)
    hrL (by intro x hx; simp only [hbd x hx, smul_zero, le_refl])
  intro x hx
  have h₁ := hp x hx
  have h₂ := hm x hx
  change -1 * f x ≤ 0 at h₂
  linarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linear.BanachUniqueness ===
section
open Set Module
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_linearized_banach_eq_zero
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hu : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (hLu : ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots u) x) = 0) :
    u = 0 := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hL (x) (hx : r x < 0) :
      mooreLinearization A (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) x = 0 := by
    unfold mooreLinearization
    rw [← quaternionHessianField_eq hΩ hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots u hx]
    exact hLu ⟨x, hΩK hx⟩
  have hb (x) (hx : r x = 0) : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) x = 0 := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) hx.le]
    exact hu.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false, not_false_eq_true])
  have hz := moore_linearized_zero_continuous_lattice e lat hC hr
    (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ u) (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _) hrper hu.2
    hbounded hA hL hrL hb
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective hclosure
  apply BoundedContinuousFunction.ext
  intro x
  change OAI.Analysis.Normed.Function.Holder.C2Holder.value u x = 0
  have h := hz x x.property
  simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.DerivativeInjective ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance injectiveC2NormedGroup {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance injectiveC2NormedSpace {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance injectiveC2Module {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance injectiveC2BoundedSMul {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance injectiveC2ContinuousSMul {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem periodic_linearMap_injective_of_barrier
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat →L[ℝ] Z)
    (hL : ∀ w, L w = 0 → ∀ x : {x | r x ≤ 0},
      OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots w.val) x) = 0) :
    Function.Injective L := by
  have hker (w) (hw : L w = 0) : w = 0 := by
    apply Subtype.ext
    exact moore_linearized_banach_eq_zero e lat hC hr hrper hbounded hclosure
      A hA hrL w.val w.property (hL w hw)
  intro w z hwz
  apply sub_eq_zero.mp
  apply hker (w - z)
  rw [map_sub, hwz, sub_self]
theorem fderiv_periodicMooreDirichletOperator_injective_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : LatticePeriodic e lat (fun x ↦ r x < 0))
    (hKper : LatticePeriodic e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (OAI.LinearAlgebra.Moore.complexify
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hbarrier : ∀ x (hx : r x < 0), 0 < OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) :
    Function.Injective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let F := periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv
  let A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q :=
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)))
  have hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef := by
    intro x hx
    dsimp [A]
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
    exact hpos x hx
  have hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x := by
    intro x hx
    change 0 < OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)
    dsimp [A]
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
    exact hbarrier x hx
  change Function.Injective (fderiv ℝ F u)
  refine periodic_linearMap_injective_of_barrier e lat hC hr hrper hbounded hclosure
    A hA hrL (hΩK := hΩK) (α := α) (fderiv ℝ F u) ?_
  intro w hw x
  dsimp [A]
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property]
  have heq := fderiv_periodicMooreDirichletOperator_closed_value
    hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv u w x
  have heq0 : OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ F u w).val x = 0 := by
    rw [hw]
    rfl
  exact heq.symm.trans heq0
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.DerivativePositive ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem fderiv_periodicMooreDirichletOperator_injective
    (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : LatticePeriodic e lat (fun x ↦ r x < 0))
    (hKper : LatticePeriodic e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (OAI.LinearAlgebra.Moore.complexify
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    Function.Injective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  apply fderiv_periodicMooreDirichletOperator_injective_of_barrier
    e lat hC hr hrper hbounded hclosure hΩper hKper hα v hv u hpos
  intro x hx
  apply OAI.LinearAlgebra.Moore.mooreDifferential_pos_of_posDef _ _ (hpos x hx) (hrpos x hx).posSemidef
  intro he
  have hd := (hrpos x hx).diag_pos (i := (⟨0, hn⟩, 0))
  rw [he, OAI.LinearAlgebra.Moore.complexify_zero] at hd
  exact (lt_irrefl 0) (by simp at hd)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.Solvability ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def MooreDirichletSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ)
    (A : D → Matrix (Fin n) (Fin n) Q) : Prop :=
  ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat,
    ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, w ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots w) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x
omit [Fintype ι] in
theorem MooreDirichletSolvable.congr
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    {A B : D → Matrix (Fin n) (Fin n) Q}
    (h : MooreDirichletSolvable e lat hΩD α A) (hAB : ∀ x, B x = A x) :
    MooreDirichletSolvable e lat hΩD α B := by
  have he : B = A := funext hAB
  rwa [he]
omit [Fintype ι] in
theorem mooreDirichletSolvable_of_bounded
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (A : D → Matrix (Fin n) (Fin n) Q)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat,
      ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖w‖ ≤ C * ‖f‖ ∧
        w ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x, OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots w) x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x) :
    MooreDirichletSolvable e lat hΩD α A := by
  obtain ⟨C, hC, h⟩ := h
  intro f
  obtain ⟨w, hwC, hw, hwe⟩ := h f
  exact ⟨w, hw, hwe⟩
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem mooreDirichletSolvable_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    MooreDirichletSolvable e lat hΩD α (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :=
  mooreDirichletSolvable_of_bounded e lat _
    (exists_C3_moore_dirichlet_solution_of_uniform_schauder
      hn e lat hK hr hrp hbounded hreg hrpos hα hα1 hschauder ψ hψ hψp hψpos)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.Inverse ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance inverseC2NormedGroup {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseC2NormedSpace {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseC2Module {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseC2BoundedSMul {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :=
  NormedSpace.toIsBoundedSMul
local instance inverseC2ContinuousSMul {Ω D : Set (CoordinateSpace n 4)}
    {hΩD : Ω ⊆ D} {α : ℝ} : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem fderiv_periodicMooreDirichletOperator_surjective_of_solvability
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x ↦ x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x ↦ x ∈ D))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hsolve : MooreDirichletSolvable e lat hΩD α
      (fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x)) :
    Function.Surjective (fderiv ℝ
      (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  intro f
  obtain ⟨w, hw, hwe⟩ := hsolve f
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  ext x
  rw [fderiv_periodicMooreDirichletOperator_closed_value]
  exact hwe x
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem fderiv_periodicMooreDirichletOperator_surjective_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    Function.Surjective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  apply fderiv_periodicMooreDirichletOperator_surjective_of_solvability
    e lat (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
  exact (mooreDirichletSolvable_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hα hα1 hschauder ψ hψ hψp hψpos).congr hH
omit [FiniteDimensional ℝ P] in
theorem fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    Function.Bijective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  refine ⟨?_, fderiv_periodicMooreDirichletOperator_surjective_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 hschauder ψ hψ hψp hψpos v hv u hH⟩
  apply fderiv_periodicMooreDirichletOperator_injective hn e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le v hv u
  · intro x hx
    rw [hH]
    exact hψpos x hx.le
  · intro x hx
    exact hrpos x hx.le
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.Equiv ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_periodicMooreDirichlet_derivative_equiv_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    ∃ L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (periodicMooreDirichletOperator
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
          L.toContinuousLinearMap := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr.continuous continuous_const⟩
  let X := OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat
  let Y := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat
  let T : X →L[ℝ] Y := fderiv ℝ (periodicMooreDirichletOperator
    (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u
  have hbij : Function.Bijective T :=
    fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder
      hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 hschauder ψ hψ hψp hψpos v hv u hH
  let L : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective
    (E := X) (F := Y) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.UnconditionalLinear ===
section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_C3_moore_dirichlet_solution_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖v‖ ≤ C * ‖f‖ ∧
        v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  exact exists_C3_moore_dirichlet_solution_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos
omit [FiniteDimensional ℝ P] in
theorem mooreDirichletSolvable_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    MooreDirichletSolvable e lat hΩD α (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :=
  mooreDirichletSolvable_of_bounded e lat _
    (exists_C3_moore_dirichlet_solution_unconditional
      hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos)
omit [FiniteDimensional ℝ P] in
theorem exists_periodicMooreDirichlet_derivative_equiv_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    ∃ L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (periodicMooreDirichletOperator
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
          L.toContinuousLinearMap := by
  exact exists_periodicMooreDirichlet_derivative_equiv_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos v hv u hH
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Inverse ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
theorem smooth_invertible_image_mem_nhds
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F u = L.toContinuousLinearMap)
    {O : Set X} (hO : IsOpen O) (hu : u ∈ O) :
    ∀ᶠ f in 𝓝 (F u), ∃ w ∈ O, F w = f ∧ (fderiv ℝ F w).IsInvertible := by
  obtain ⟨G,hG,hGu,hbranch,_⟩ := smooth_localInverse_with_invertible_derivative hF u L hL
  have hGt : Tendsto G (𝓝 (F u)) (𝓝 u) := by
    simpa only [ContinuousAt,hGu] using hG.continuousAt
  filter_upwards [hbranch,hGt.eventually (hO.mem_nhds hu)] with f hf hp
  exact ⟨G f,hp,hf⟩
private theorem continuousAdd_of_normed (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance continuityInverseFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityInverseFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityInverseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityInverseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityInverseC2Group {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityInverseC2Space {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityInverseC2Module {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityInverseC2Bounded {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance continuityInverseC2Continuous {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
local instance continuityInverseC2Add {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousAdd (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := continuousAdd_of_normed _
public def PositiveInvertibleMooreNeighborhood
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ}
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hvp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  let F := periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  ∀ᶠ f in 𝓝 (F u), ∃ w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
    (∀ x : D, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+w.val)) x)).PosDef) ∧
    F w = f ∧ (fderiv ℝ F w).IsInvertible
theorem periodicMooreDirichlet_positive_invertible_continuation
    {Ω : Set (CoordinateSpace n 4)} {r : (CoordinateSpace n 4) → ℝ} {hΩD : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V}
    (hΩ : IsOpen Ω) (hclosure : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hK : IsCompact K) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hvp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hpos : ∀ x : {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+u.val)) x)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp) u = L.toContinuousLinearMap) :
    PositiveInvertibleMooreNeighborhood e lat hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα v hvp u := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  let F := periodicMooreDirichletOperator hΩ hclosure hΩp
    (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  let O : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) :=
    {w | ∀ x : latticeSublevelCell e lat K r, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+w.val)) ⟨x,x.property.2⟩)).PosDef}
  have hO : IsOpen O := (isOpen_positive_hessian_on_compact
    (hΩK := hΩD) (α := α) hΩ hclosure
    (isCompact_latticeSublevelCell e lat hK hr) inter_subset_right).preimage
      (continuous_const.add continuous_subtype_val)
  have huO : u ∈ O := fun x => hpos ⟨x,x.property.2⟩
  have hF : ContDiff ℝ ∞ F := contDiff_periodicMooreDirichletOperator
    hΩ hclosure hΩp (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  have he := smooth_invertible_image_mem_nhds hF u L hL hO huO
  filter_upwards [he] with f hf
  obtain ⟨w,hp,hf⟩ := hf
  refine ⟨w,?_,hf⟩
  apply (positive_hessian_iff_latticeCell hΩ hclosure hΩp hrp hbounded (v+w.val) ?_).mpr hp
  change LatticePeriodic e lat
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v+OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hvp.add w.property.2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Base ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance continuityBaseFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityBaseFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityBaseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityBaseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem SmoothPathSolution.closed_equation
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁) :
    ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) = densityPath F₀ F₁ s.t x := by
  apply equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hB₀.add (s.smooth.of_le (by norm_num))))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
  intro x hx
  exact s.equation x (neg_of_mem_interior_regular_sublevel hreg hx)
theorem SmoothPathSolution.closed_positive
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)).PosDef :=
  quaternionHessian_posDef_on_regular_sublevel hr hreg
    (hB₀.add (s.smooth.of_le (by norm_num)))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter) s.positive s.equation
public def IsPathBanachBase
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) : Prop :=
  ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value
    (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x
theorem SmoothPathSolution.exists_banach_base
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hB₀ : ContDiff ℝ 2 B₀) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
      IsPathBanachBase e lat B s u := by
  obtain ⟨U,_,_,_,_,_,hU₂,hU⟩ := exists_periodic_dirichlet_C2Holder_jet e lat hK hr hrp hbounded
    s.u (s.smooth.of_le (by norm_num)) s.periodic s.zero hα hα1
  refine ⟨⟨U,hU⟩,?_⟩
  intro x
  apply quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+U) _ x
  change OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x+OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = _
  rw [hB₂,hU₂]
  exact (second_fderiv_add hB₀ (s.smooth.of_le (by norm_num)) x).symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Endpoint ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem SmoothPathSolvable.classical_endpoint
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (hs : SmoothPathSolvable e lat r B₀ F₀ F₁ 1)
    (hr : ContDiff ℝ 1 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    (hBp : LatticePeriodic e lat B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 ψ ∧ LatticePeriodic e lat ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F₁ x) := by
  obtain ⟨s,hs⟩ := hs
  refine ⟨fun x => B₀ x+s.u x, hB₀.add s.smooth,
    hBp.add s.periodic, (fun x hx => by dsimp only; rw [s.zero x hx,add_zero]), ?_, ?_⟩
  · exact s.closed_positive hr hreg (hB₀.of_le (by norm_num)) hF₀ hF₁ hpos₀ hpos₁
  · intro x hx
    have heq := s.closed_equation hr hreg (hB₀.of_le (by norm_num)) hF₀ hF₁ x hx
    rw [hs] at heq
    simpa [densityPath] using heq
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.LocalHolder ===
section
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem exists_uniform_periodic_holder_fields_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : A → E → F) (hg : ∀ a, Continuous (g a)) (hgp : ∀ a, LatticePeriodic e b (g a))
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C > 0,
      ∀ a y, y ∈ closedBall x δ → r y ≤ 0 →
        ‖g a y‖ ≤ C ∧ ∀ z, z ∈ closedBall x δ → r z ≤ 0 →
          ‖g a y-g a z‖ ≤ C*dist y z^α) :
    ∃ M > 0, ∀ a, ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = g a x) ∧ ‖T‖ ≤ M := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ x ∈ S, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ a y, y ∈ S → dist y x ≤ δ →
        ‖g a y‖ ≤ C*1 ∧ ∀ z, z ∈ S → dist z x ≤ δ →
          ‖g a y-g a z‖ ≤ C*1*dist y z^α := by
    intro x hx
    obtain ⟨δ,hδ,C,hC,hloc⟩ := hlocal x hx.2
    refine ⟨δ,C,hδ,hC,?_⟩
    intro a y hy hyx
    obtain ⟨hn,hh⟩ := hloc a y hyx hy.2
    refine ⟨by simpa only [mul_one] using hn,?_⟩
    intro z hz hzx
    simpa only [mul_one] using hh z hzx hz.2
  obtain ⟨C,hC,hn,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS
    g (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hα hloc
  have hnorm (a) : ∀ x, r x ≤ 0 → ‖g a x‖ ≤ C :=
    lattice_norm_le_of_thickened_cell e b hrp hbounded (g a) (hgp a)
      (fun x hx => by simpa only [mul_one] using hn a x hx)
  have hholder := lattice_holder_of_thickened_cell e b hrp hbounded g hgp hα.le hC.le hC.le
    hnorm (fun a x hx y hy => by simpa only [mul_one] using hh a x hx y hy)
  refine ⟨3*C,by positivity,?_⟩
  intro a
  let g₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => g a x) ((hg a).comp continuous_subtype_val) C (fun x => hnorm a x x.property)
  have hg₀ : ∀ x y, ‖g₀ x-g₀ y‖ ≤ (C+2*C)*dist x y^α :=
    fun x y => hholder a x x.property y y.property
  let T := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le g₀ hg₀
  refine ⟨T,fun _ => rfl,?_⟩
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
  · intro x
    exact (hnorm a x x.property).trans (by linarith)
  · intro x y
    change ‖g₀ x-g₀ y‖ ≤ 3*C*dist x y^α
    calc
      _ ≤ (C+2*C)*dist x y^α := hg₀ x y
      _ = _ := by ring
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.FourthLocal ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
variable {E P V ι A : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance fourthLocal1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthLocal4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem uniform_fourth_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : A → E → ℝ) (hu : ∀ a, ContDiff ℝ 4 (u a)) (hup : ∀ a, LatticePeriodic e b (u a))
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C > 0, ∀ a,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall x δ ∩ {y | r y ≤ 0}) α (u a) C) :
    ∃ M > 0, ∀ a, OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} α (u a) M := by
  let g (a : A) := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u a))))
  have hg (a : A) : Continuous (g a) := by
    have h₁ : ContDiff ℝ 3 (fderiv ℝ (u a)) := (hu a).fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u a))) := h₁.fderiv_right (by norm_num)
    have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u a)))) := h₂.fderiv_right (by norm_num)
    exact h₃.continuous_fderiv one_ne_zero
  have hgp (a : A) : LatticePeriodic e b (g a) := (hup a).fderiv.fderiv.fderiv.fderiv
  apply exists_uniform_periodic_holder_fields_of_local e b hK hr hrp hbounded g hg hgp hα
  intro x hx
  obtain ⟨δ,hδ,C,hC,hlocal⟩ := hlocal x hx
  refine ⟨δ,hδ,C,hC,?_⟩
  intro a y hy hry
  obtain ⟨T,hT,hTn⟩ := hlocal a
  have hv (z) (hz : z ∈ closedBall x δ ∩ {y | r y ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨z,hz⟩ = g a z := hT _
  constructor
  · rw [← hv y ⟨hy,hry⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro z hz hrz
    rw [← hv y ⟨hy,hry⟩,← hv z ⟨hz,hrz⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.TangentPeriodization ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]
public def vectorPeriodization (L : T →+ E) (f : E → F) (x : E) : F :=
  ∑' z, f (x + L z)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem locallyFinite_vector_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ f (x + L z))) := by
  obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) (subset_tsupport _ hy)
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith
theorem contDiff_vectorPeriodization (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} {q : ℕ∞} (hf : ContDiff ℝ q f) (hc : HasCompactSupport f) :
    ContDiff ℝ q (vectorPeriodization L f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hfin⟩ := locallyFinite_vector_translates L hL hc x
  have heq : vectorPeriodization L f =ᶠ[𝓝 x]
      (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑ z ∈ hfin.toFinset, f (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hf.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem vectorPeriodization_add (L : T →+ E) (f : E → F) (k : T) (x : E) :
    vectorPeriodization L f (x + L k) = vectorPeriodization L f x := by
  classical
  simpa only [vectorPeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ f (x + L z))
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem vectorPeriodization_eq_self (L : T →+ E) (f : E → F) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → f (x + L z) = 0) :
    vectorPeriodization L f x = f x := by
  classical
  unfold vectorPeriodization
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp
omit [NormedSpace ℝ E] in
theorem continuousLinearMap_vectorPeriodization_eq_zero (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {f : E → F} (hc : HasCompactSupport f) (A : F →L[ℝ] ℝ) (x : E)
    (hz : ∀ z : T, A (f (x + L z)) = 0) : A (vectorPeriodization L f x) = 0 := by
  classical
  have hs := (locallyFinite_vector_translates L hL hc).point_finite x
  have heq : vectorPeriodization L f x = ∑ z ∈ hs.toFinset, f (x + L z) := by
    apply tsum_eq_sum
    intro z hz
    by_contra hn
    exact hz (hs.mem_toFinset.mpr hn)
  rw [heq, map_sum]
  simp only [hz, Finset.sum_const_zero]
omit [NormedSpace ℝ E] in
theorem exists_positive_period_gap (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : T, z ≠ 0 → d ≤ ‖L z‖ := by
  classical
  have hfinite (s : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ s, z ≠ 0 → d ≤ ‖L z‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hs⟩ := ih
      by_cases haz : a = 0
      · refine ⟨d, hd, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hn haz).elim
        · exact hs z hz hn
      · have hna : 0 < ‖L a‖ := norm_pos_iff.mpr (by
          intro h
          exact haz (hLi (h.trans (map_zero L).symm)))
        refine ⟨min d ‖L a‖, lt_min hd hna, ?_⟩
        intro z hz hn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs z hz hn)
  obtain ⟨d, hd, hs⟩ := hfinite (hL 1).toFinset
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz
  by_cases hn : ‖L z‖ ≤ 1
  · exact (min_le_left _ _).trans (hs z ((hL 1).mem_toFinset.mpr hn) hz)
  · exact (min_le_right _ _).trans (le_of_not_ge hn)
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.TangentExtension ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T]
theorem exists_periodic_kernel_extension
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : ∀ x ∈ S, ∀ z : T, x + L z ∈ S)
    (A : E → F →L[ℝ] ℝ) (hAp : ∀ x z, A (x + L z) = A x)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hAf : ∀ x ∈ U ∩ S, A x (f x) = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ (∀ x ∈ S, A x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  obtain ⟨d, hd, hgap⟩ := exists_positive_period_gap L hLi hL
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a ha
  let R : ℝ := min (ε/2) (d/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRd : R ≤ d/4 := min_le_right _ _
  let b : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  let φ : E → F := fun x ↦ b x • f x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.smul hf
  have hφzero (x : E) (hx : R ≤ dist x a) : φ x = 0 := by
    simp only [φ, b.zero_of_le_dist hx, zero_smul]
  have hφc : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_closedBall a R)
    intro x hx
    exact hφzero x (le_of_not_ge hx)
  have hφA (x : E) (hx : x ∈ S) : A x (φ x) = 0 := by
    by_cases hdist : dist x a < R
    · have hxU : x ∈ U := hεU (hdist.trans hRε)
      simp only [φ, map_smul, hAf x ⟨hxU, hx⟩, smul_zero]
    · rw [hφzero x (le_of_not_gt hdist), map_zero]
  refine ⟨vectorPeriodization L φ, contDiff_vectorPeriodization L hL hφ hφc,
    fun x z ↦ vectorPeriodization_add L φ z x, ?_, ball a (R/2), isOpen_ball,
    mem_ball_self (by positivity), ?_, ?_⟩
  · intro x hx
    apply continuousLinearMap_vectorPeriodization_eq_zero L hL hφc (A x) x
    intro z
    rw [← hAp x z]
    exact hφA (x + L z) (hS x hx z)
  · intro x hx
    apply hεU
    change dist x a < ε
    have hxR : dist x a < R/2 := hx
    linarith
  · intro x hx
    have hself : φ x = f x := by
      change b x • f x = f x
      rw [b.one_of_mem_closedBall (show dist x a ≤ R/2 from le_of_lt hx), one_smul]
    rw [← hself]
    apply vectorPeriodization_eq_self
    intro z hz
    apply hφzero
    have htriangle : ‖L z‖ ≤ dist (x + L z) a + dist x a := by
      have ht := dist_triangle (x + L z) a x
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_sub_rev] using ht
    have hzlower := hgap z hz
    have hxR : dist x a < R/2 := hx
    linarith
variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_latticePeriodic_tangent_extension
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (f : E → E) (hf : ContDiff ℝ ∞ f)
    (htan : ∀ x ∈ U, r x = 0 → fderiv ℝ r x (f x) = 0) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat g ∧
      (∀ x, r x = 0 → fderiv ℝ r x (g x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧ EqOn g f O := by
  let L := latticeShiftHom e lat
  have hshift (x : E) (z : Submodule.span ℤ (Set.range lat)) :
      x + L z = e.symm ((e x).1 + (z : P), (e x).2) := by
    change x + e.symm ((z : P), 0) = _
    simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hLi : Function.Injective L := by
    intro z w h
    apply Subtype.ext
    have he := congrArg (fun x : E ↦ (e x).1) h
    simpa only [L, latticeShiftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply] using he
  obtain ⟨g, hg, hgp, hgt, hlocal⟩ := exists_periodic_kernel_extension L hLi
    (finite_latticeShiftHom_norm e lat) {x | r x = 0}
    (by
      intro x hx z
      change r (x + L z) = 0
      rw [hshift, hrp x z]
      exact hx)
    (fderiv ℝ r) (by intro x z; rw [hshift]; exact hrp.fderiv x z)
    hU ha f hf (fun x hx ↦ htan x hx.1 hx.2)
  refine ⟨g, hg, ?_, hgt, hlocal⟩
  intro x z
  rw [← hshift]
  exact hgp x z
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.TangentChart ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem contDiff_chartTangentField_infty {G P : E → E}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P) (v : E) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) := by
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  exact (hDG.comp hP).clm_apply contDiff_const
omit [FiniteDimensional ℝ E] in
theorem chartTangentField_tangent_of_linear_level
    {G P : E → E} {r : E → ℝ} (hG : Differentiable ℝ G) (hr : Differentiable ℝ r)
    {U W : Set E} (hW : IsOpen W) (hmap : MapsTo P U W)
    (hinv : ∀ x ∈ U, G (P x) = x)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hlevel : ∀ z ∈ W, r (G z) = c + ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∀ x ∈ U, fderiv ℝ r x (OAI.Analysis.PDE.Elliptic.chartTangentField G P v x) = 0 := by
  intro x hx
  have hlocal : (fun z ↦ r (G z)) =ᶠ[𝓝 (P x)] (fun z ↦ c + ℓ z) := by
    filter_upwards [hW.mem_nhds (hmap hx)] with z hz
    exact hlevel z hz
  have hleft : HasFDerivAt (fun z ↦ r (G z))
      ((fderiv ℝ r (G (P x))).comp (fderiv ℝ G (P x))) (P x) :=
    (hr (G (P x))).hasFDerivAt.comp (P x) (hG (P x)).hasFDerivAt
  have hright : HasFDerivAt (fun z ↦ c + ℓ z) ℓ (P x) := by
    exact ℓ.hasFDerivAt.const_add c
  have hd : (fderiv ℝ r (G (P x))).comp (fderiv ℝ G (P x)) = ℓ :=
    hleft.fderiv.symm.trans (hlocal.fderiv_eq.trans hright.fderiv)
  have he := congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hd
  simpa only [ContinuousLinearMap.comp_apply, hinv x hx, OAI.Analysis.PDE.Elliptic.chartTangentField, hv] using he
variable {m : ℕ} {P₀ V₀ ι : Type*}
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [Fintype ι]
theorem exists_latticePeriodic_chart_tangent
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀)
    (k : Fin m) {r : EuclideanSpace ℝ (Fin m) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : EuclideanSpace ℝ (Fin m)} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin m))] id)
    (c : ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z) - r a = -c * z k)
    (v : EuclideanSpace ℝ (Fin m)) (hv : v k = 0) :
    ∃ T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ a ∈ O ∧
        EqOn T (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) O := by
  obtain ⟨hPa, R, hR, U, hU, haU, hRU, hGP, hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  have ht := chartTangentField_tangent_of_linear_level
    (hG.differentiable (by simp)) (hr.differentiable (by simp)) isOpen_ball hPU hGP
    ((-c) • EuclideanSpace.proj k) (r a) (by
      intro z hz
      have hz2 : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 2 :=
        ball_subset_closedBall ((ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num)) hz)
      have he := hlevel z hz2
      change r (G z) = r a + -c * z k
      linarith) v (by simp [hv])
  obtain ⟨T, hT, hTp, hTtan, O, hO, haO, hOU, heq⟩ :=
    exists_latticePeriodic_tangent_extension e lat r hrp hU haU
      (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) (contDiff_chartTangentField_infty hG hP v)
      (fun x hx _ ↦ ht x hx)
  exact ⟨T, hT, hTp, hTtan, O, hO, haO, heq⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.ChartFiniteFields ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Dirichlet
variable {E I P₀ V₀ ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [Fintype ι]
theorem exists_latticePeriodic_field_extension
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀)
    (a : E) (f : E → E) (hf : ContDiff ℝ ∞ f) :
    ∃ T : E → E, ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T f O := by
  obtain ⟨T,hT,hTp,_,O,hO,haO,_,heq⟩ :=
    exists_latticePeriodic_tangent_extension e lat (fun _ => (-1 : ℝ))
      (fun _ _ => rfl) isOpen_univ (mem_univ a) f hf (by
        intro x hx hz
        norm_num at hz)
  exact ⟨T,hT,hTp,O,hO,haO,heq⟩
theorem exists_latticePeriodic_linear_level_tangent
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a) (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∃ T : E → E, ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) O := by
  obtain ⟨_,R,hR,U,hU,haU,hRU,hGP,hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  have ht := chartTangentField_tangent_of_linear_level
    (hG.differentiable (by simp)) (hr.differentiable (by simp)) isOpen_ball hPU hGP
    ℓ (r a) (by
      intro z hz
      have hz2 : z ∈ closedBall (0 : E) 2 :=
        ball_subset_closedBall ((ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num)) hz)
      have he := hlevel z hz2
      linarith) v hv
  obtain ⟨T,hT,hTp,hTtan,O,hO,haO,_,heq⟩ :=
    exists_latticePeriodic_tangent_extension e lat r hrp hU haU
      (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) (contDiff_chartTangentField_infty hG hP v)
      (fun x hx _ => ht x hx)
  exact ⟨T,hT,hTp,hTtan,O,hO,haO,heq⟩
theorem exists_latticePeriodic_chart_frame
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a) (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z)
    (k : I) (v : I → E) (hv : ∀ i, i ≠ k → ℓ (v i) = 0) :
    ∃ δ > 0, δ < 1 ∧ ∃ T : I → E → E,
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i, i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i z, z ∈ closedBall 0 δ →
        T i =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P (v i)) := by
  classical
  have hex (i : I) : ∃ T : E → E, ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      (i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T (OAI.Analysis.PDE.Elliptic.chartTangentField G P (v i)) O := by
    by_cases hik : i = k
    · obtain ⟨T,hT,hTp,O,hO,haO,heq⟩ := exists_latticePeriodic_field_extension e lat a
        (OAI.Analysis.PDE.Elliptic.chartTangentField G P (v i)) (contDiff_chartTangentField_infty hG hP (v i))
      exact ⟨T,hT,hTp,fun h => (h hik).elim,O,hO,haO,heq⟩
    · obtain ⟨T,hT,hTp,hTtan,O,hO,haO,heq⟩ :=
        exists_latticePeriodic_linear_level_tangent e lat hr hrp hG hP hG0 hinv
          ℓ hlevel (v i) (hv i hik)
      exact ⟨T,hT,hTp,fun _ => hTtan,O,hO,haO,heq⟩
  choose T hT hTp hTtan O hO haO hTO using hex
  let W := G ⁻¹' (⋂ i, O i)
  have hW : IsOpen W := (isOpen_iInter_of_finite hO).preimage hG.continuous
  have h0W : (0 : E) ∈ W := by
    change G 0 ∈ ⋂ i, O i
    rw [hG0]
    exact mem_iInter.mpr haO
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ,hδ,hδ1,T,hT,hTp,hTtan,?_⟩
  intro i z hz
  have hzW : z ∈ W := hεW (lt_of_le_of_lt hz hδε)
  have hzi : G z ∈ O i := mem_iInter.mp hzW i
  filter_upwards [(hO i).mem_nhds hzi] with y hy
  exact hTO i hy
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.BoundaryFourthPeriodicChart ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic
variable {E P V ι : Type*} {m : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_periodic_fourth_boundary_chart
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (e₀ : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    (a : E) (hreg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G Q : E → E) (δ : ℝ) (T : Fin m → E → E),
      0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Q ∧ G 0 = a ∧
      (∀ z ∈ closedBall 0 2,
        ((fun y => Q (G y)) =ᶠ[𝓝 z] id) ∧ r (G z)-r a = -c*(e₀.symm z) k) ∧
      0 < δ ∧ (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0) ∧
      (∀ i z, z ∈ closedBall 0 δ →
        T i =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G Q (e₀ (EuclideanSpace.single i 1))) := by
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e₀ k hr a hreg
  have h0 : (0 : E) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  let ℓ : E →L[ℝ] ℝ := (-c) •
    ((EuclideanSpace.proj k).comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z := fun z hz => (hchart z hz).2
  have hv (i : Fin m) (hi : i ≠ k) : ℓ (e₀ (EuclideanSpace.single i 1)) = 0 := by
    simp [ℓ,Ne.symm hi]
  obtain ⟨δ,hδ,_,T,hT,hTp,htan,hTg⟩ := exists_latticePeriodic_chart_frame e lat hr hrp
    hG hQ hG0 (hchart 0 h0).1 ℓ hlevel k (fun i => e₀ (EuclideanSpace.single i 1)) hv
  exact ⟨c,G,Q,δ,T,hc,hG,hQ,hG0,hchart,hδ,hT,hTp,htan,hTg⟩
omit [FiniteDimensional ℝ E] in
theorem fourth_positive_chart_properties (e₀ : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} {a : E} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : E → E)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) {x | r x < 0} := by
  have hclosed (z : E) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      e₀.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch] at hz
    exact hz
  have hball (z : E) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall,dist_zero_right,e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall,dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz,?_,?_⟩
  · intro z hz
    have he := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra,sub_zero] at he
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have he := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra,sub_zero] at he
    nlinarith
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Subtract ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
private theorem exists_add_holder_bound {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (hT : ‖T‖ ≤ M) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap X F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = OAI.Analysis.Normed.Function.Holder.HolderMap.value T x+OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) ∧
      ‖Q‖ ≤ M+‖B‖ :=
  ⟨T+B,fun _ => rfl,(norm_add_le T B).trans (add_le_add hT le_rfl)⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance fourthSub1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthSub1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthSub2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSub4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_fixed_fourth_holder [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 5 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u)))) :=
    h₃.fderiv_right (by norm_num)
  exact OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hK _ h₄ hα hα1
theorem fourth_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y)))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 3 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := hu₂.fderiv_right (by norm_num)
  have hv₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) := hv₂.fderiv_right (by norm_num)
  have heq : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) =
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y := by
    funext y
    exact third_fderiv_sub (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) y
  rw [heq]
  exact fderiv_sub (hu₃.differentiable one_ne_zero x) (hv₃.differentiable one_ne_zero x)
theorem restored_fourth_holder {K : Set E} {α M : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hT : HasFourthHolderBound K α (fun y => u y-v y) M)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x) :
    HasFourthHolderBound K α u (M+‖B‖) := by
  obtain ⟨T,hT,hTn⟩ := hT
  obtain ⟨Q,hQ,hQn⟩ := exists_add_holder_bound T B hTn
  refine ⟨Q,?_,hQn⟩
  intro x
  rw [hQ,hT,hB,fourth_fderiv_sub hu hv]
  exact sub_add_cancel _ _
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.ChartJets ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance fourthFixed1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthFixed1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthFixed2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthFixed4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem exists_fixed_compact_fourth_chart_jets {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) := by
  have h₁ : ContDiff ℝ 4 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ P)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) := h₂.fderiv_right (by norm_num)
  have h₄ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P)))) := h₃.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₁.of_le (by norm_num)) hα hα1
  obtain ⟨K,hK⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₂.of_le (by norm_num)) hα hα1
  obtain ⟨L,hL⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ (h₃.of_le (by norm_num)) hα hα1
  obtain ⟨V,hV⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hS _ h₄ hα hα1
  exact ⟨J,K,L,V,hJ,hK,hL,hV⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.ChartBounds ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance fourthBound1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthBound1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthBound2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthBound4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem exists_bounded_fourth_chart_jets {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
      (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
      (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ P) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x) ∧
      ‖J‖ ≤ A ∧ ‖K‖ ≤ A ∧ ‖L‖ ≤ A ∧ ‖V‖ ≤ A := by
  obtain ⟨J,K,L,V,hJ,hK,hL,hV⟩ := exists_fixed_compact_fourth_chart_jets hS hP hα hα1
  let A := 1+‖J‖+‖K‖+‖L‖+‖V‖
  have hA : 1 ≤ A := by dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L,norm_nonneg V]
  refine ⟨A,hA,J,K,L,V,hJ,hK,hL,hV,?_,?_,?_,?_⟩
  · dsimp only [A]; linarith [norm_nonneg K,norm_nonneg L,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg L,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg V]
  · dsimp only [A]; linarith [norm_nonneg J,norm_nonneg K,norm_nonneg L]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.ChainRule ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance fourthChainFFirstGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance fourthChainFFirstSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance fourthChainFSecondGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFSecondSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFThirdGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainFThirdSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance fourthChainGFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance fourthChainGFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance fourthChainGSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainGThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fourthChainCFirstGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance fourthChainCFirstSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance fourthChainCSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance fourthChainCThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
public def fourthChainValue
    (f1 : F →L[ℝ] G)
    (f2 : F →L[ℝ] F →L[ℝ] G)
    (f3 : F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (f4 : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (g1 : E →L[ℝ] F)
    (g2 : E →L[ℝ] E →L[ℝ] F)
    (g3 : E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (g4 : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (q v w z : E) : G :=
      f4 (g1 q) (g1 v) (g1 w) (g1 z) +
      f3 (g2 q v) (g1 w) (g1 z) +
      f3 (g1 v) (g2 q w) (g1 z) +
      f3 (g1 v) (g1 w) (g2 q z) +
      f3 (g1 q) (g2 v w) (g1 z) +
      f2 (g3 q v w) (g1 z) +
      f2 (g2 v w) (g2 q z) +
      f3 (g1 q) (g1 w) (g2 v z) +
      f2 (g2 q w) (g2 v z) +
      f2 (g1 w) (g3 q v z) +
      f3 (g1 q) (g1 v) (g2 w z) +
      f2 (g2 q v) (g2 w z) +
      f2 (g1 v) (g3 q w z) +
      f2 (g1 q) (g3 v w z) +
      f1 (g4 q v w z)
public def thirdChainFunction (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)
private def thirdChainTerm1 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)
private theorem thirdChainTerm1_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm1 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm1 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ g x) w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := ((hF₃.clm_apply (hG₁ v)).clm_apply (hG₁ w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm1, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm2 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)
private theorem thirdChainTerm2_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm2 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm2 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v w) ((fderiv ℝ g x) z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) v w) ((fderiv ℝ (fderiv ℝ g) x) q z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₂ v w)).clm_apply (hG₁ z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm2, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm3 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)
private theorem thirdChainTerm3_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm3 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm3 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q w) ((fderiv ℝ (fderiv ℝ g) x) v z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) w) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q v z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ w)).clm_apply (hG₂ v z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm3, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm4 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)
private theorem thirdChainTerm4_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm4 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm4 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ (fderiv ℝ g) x) q v) ((fderiv ℝ (fderiv ℝ g) x) w z) +
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) v) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) q w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := (hF₂.clm_apply (hG₁ v)).clm_apply (hG₂ w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm4, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
private def thirdChainTerm5 (f : F → G) (g : E → F) (v w z : E) (y : E) : G :=
  fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)
private theorem thirdChainTerm5_derivative {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (v w z : E) :
    DifferentiableAt ℝ (thirdChainTerm5 f g v w z) x ∧ ∀ q,
      fderiv ℝ (thirdChainTerm5 f g v w z) x q =
        (fderiv ℝ (fderiv ℝ f) (g x)) ((fderiv ℝ g x) q) ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) v w z) +
        (fderiv ℝ f (g x)) ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z) := by
  have hgd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₁ : ContDiffAt ℝ 3 (fderiv ℝ f) (g x) := hf.fderiv_right (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) (g x) := hf₁.fderiv_right (by norm_num)
  have hf₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x) :=
    hf₂.fderiv_right (by norm_num)
  have hg₁ : ContDiffAt ℝ 3 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ g)) x := hg₁.fderiv_right (by norm_num)
  have hg₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x :=
    hg₂.fderiv_right (by norm_num)
  have hF₁ := (hf₁.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₂ := (hf₂.differentiableAt (by norm_num)).hasFDerivAt.comp x hgd
  have hF₃ := (hf₃.differentiableAt one_ne_zero).hasFDerivAt.comp x hgd
  have hG₁ (a : E) := (hg₁.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)
  have hG₂ (a b : E) := ((hg₂.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hG₃ (a b c : E) := (((hg₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have hright := hF₁.clm_apply (hG₃ v w z)
  refine ⟨hright.differentiableAt, ?_⟩
  intro q
  change fderiv ℝ (fun y => fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) x q = _
  have hval := congrArg (fun L => L q) hright.fderiv
  simpa only [thirdChainTerm5, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_apply, zero_apply, map_zero, zero_add, add_zero,
    add_assoc, add_left_comm, add_comm] using hval
theorem fderiv_thirdChainFunction {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (thirdChainFunction f g v w z) x q = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  obtain ⟨h1, d1⟩ := thirdChainTerm1_derivative hf hg v w z
  obtain ⟨h2, d2⟩ := thirdChainTerm2_derivative hf hg v w z
  obtain ⟨h3, d3⟩ := thirdChainTerm3_derivative hf hg v w z
  obtain ⟨h4, d4⟩ := thirdChainTerm4_derivative hf hg v w z
  obtain ⟨h5, d5⟩ := thirdChainTerm5_derivative hf hg v w z
  change fderiv ℝ (thirdChainTerm1 f g v w z + thirdChainTerm2 f g v w z +
    thirdChainTerm3 f g v w z + thirdChainTerm4 f g v w z + thirdChainTerm5 f g v w z) x q = _
  rw [fderiv_add (((h1.add h2).add h3).add h4) h5, fderiv_add ((h1.add h2).add h3) h4,
    fderiv_add (h1.add h2) h3, fderiv_add h1 h2]
  simp only [add_apply, d1, d2, d3, d4, d5, fourthChainValue]
  abel
theorem fourth_fderiv_comp {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 4 f (g x)) (hg : ContDiffAt ℝ 4 g x) (q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z = fourthChainValue
      (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g x)) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (g x))
      (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x) q v w z := by
  have hc₁ : ContDiffAt ℝ 3 (fderiv ℝ (fun y => f (g y))) x :=
    (hf.comp x hg).fderiv_right (by norm_num)
  have hc₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => f (g y)))) x :=
    hc₁.fderiv_right (by norm_num)
  have hc₃ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x :=
    hc₂.fderiv_right (by norm_num)
  have hleft := (((hc₃.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
  have heq : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) =ᶠ[𝓝 x]
      (fun y =>
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
          (fderiv ℝ g y v) (fderiv ℝ g y w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ (fderiv ℝ g) y v w) (fderiv ℝ g y z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y w) (fderiv ℝ (fderiv ℝ g) y v z) +
        fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℝ g y v) (fderiv ℝ (fderiv ℝ g) y w z) +
        fderiv ℝ f (g y) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y v w z)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact third_fderiv_comp (hfy.of_le (by norm_num)) (hgy.of_le (by norm_num)) v w z
  have hleftval := congrArg (fun L => L q) hleft.fderiv
  have hleftid : fderiv ℝ
      (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ (fun a => f (g a)))) y v w z) x q =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => f (g y))))) x q v w z := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      add_apply, zero_apply, map_zero, zero_add, add_zero] using hleftval
  rw [← hleftid]
  exact (congrArg (fun L : E →L[ℝ] G => L q) (heq.fderiv_eq (𝕜 := ℝ))).trans
    (fderiv_thirdChainFunction hf hg q v w z)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HolderActions ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance actionsFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance actionsFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance actionsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance actionsFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
public def holderAction₂ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα A a) b
public def holderAction₃ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderAction₂ hα A a b) c
public def holderAction₄ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderAction₃ hα A a b c) d
theorem holderAction_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (_ : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα A a‖ ≤ 2*R*N := by
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα A a).trans (by gcongr)
theorem holderAction₂_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
    ‖holderAction₂ hα A a b‖ ≤ (2*N)^2*R := by
  apply (holderAction_bound hα _ b (by positivity) hN
    (holderAction_bound hα A a hR hN hA ha) hb).trans
  exact le_of_eq (by ring)
theorem holderAction₃_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
    ‖holderAction₃ hα A a b c‖ ≤ (2*N)^3*R := by
  apply (holderAction_bound hα _ c (by positivity) hN
    (holderAction₂_bound hα A a b hR hN hA ha hb) hc).trans
  exact le_of_eq (by ring)
theorem holderAction₄_bound (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
    ‖holderAction₄ hα A a b c d‖ ≤ (2*N)^4*R := by
  apply (holderAction_bound hα _ d (by positivity) hN
    (holderAction₃_bound hα A a b c hR hN hA ha hb hc) hd).trans
  exact le_of_eq (by ring)
theorem holder_action_power_mono {N R : ℝ} (hN : 1 ≤ N) (hR : 0 ≤ R)
    {k : ℕ} (hk : k ≤ 4) : (2*N)^k*R ≤ (2*N)^4*R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 2*N) hk) hR
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.CompositionHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance fourthComposeScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeScalar4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeField1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthComposeField1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthComposeField2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeField4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
public def holderFourthComposeTerms (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (i : Fin 15) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  match i.val with
  | 0 => holderAction₄ hα Q (holderEvaluate (J) q) (holderEvaluate (J) v) (holderEvaluate (J) w) (holderEvaluate (J) z)
  | 1 => holderAction₃ hα T (holderEvaluate (holderEvaluate (K) q) v) (holderEvaluate (J) w) (holderEvaluate (J) z)
  | 2 => holderAction₃ hα T (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (K) q) w) (holderEvaluate (J) z)
  | 3 => holderAction₃ hα T (holderEvaluate (J) v) (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (K) q) z)
  | 4 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (holderEvaluate (K) v) w) (holderEvaluate (J) z)
  | 5 => holderAction₂ hα H (holderEvaluate (holderEvaluate (holderEvaluate (L) q) v) w) (holderEvaluate (J) z)
  | 6 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) v) w) (holderEvaluate (holderEvaluate (K) q) z)
  | 7 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (K) v) z)
  | 8 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) q) w) (holderEvaluate (holderEvaluate (K) v) z)
  | 9 => holderAction₂ hα H (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (holderEvaluate (L) q) v) z)
  | 10 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (K) w) z)
  | 11 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) q) v) (holderEvaluate (holderEvaluate (K) w) z)
  | 12 => holderAction₂ hα H (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (holderEvaluate (L) q) w) z)
  | 13 => holderAction₂ hα H (holderEvaluate (J) q) (holderEvaluate (holderEvaluate (holderEvaluate (L) v) w) z)
  | _ => OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate (holderEvaluate (V) q) v) w) z)
public def holderFourthComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i : Fin 15, holderFourthComposeTerms hα D H T Q J K L V q v w z i
omit [FiniteDimensional ℝ E] in
theorem holderFourthComposeTerms_bound (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (i : Fin 15) :
    ‖holderFourthComposeTerms hα D H T Q J K L V q v w z i‖ ≤ (2*N)^4*R := by
  have hN₀ : 0 ≤ N := le_trans zero_le_one hN
  have hj (a : E) (ha : ‖a‖ ≤ 1) : ‖holderEvaluate J a‖ ≤ N :=
    (holderEvaluate_norm_le J ha).trans hJ
  have hk (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate K a) b‖ ≤ N :=
    (holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le K ha).trans hK)
  have hl (a b c : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate (holderEvaluate L a) b) c‖ ≤ N :=
    (holderEvaluate_norm_le _ hc).trans
      ((holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le L ha).trans hL))
  have hvv (a b c d : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate (holderEvaluate (holderEvaluate V a) b) c) d‖ ≤ N :=
    (holderEvaluate_norm_le _ hd).trans ((holderEvaluate_norm_le _ hc).trans
      ((holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le V ha).trans hV)))
  have h1 (a : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D a‖ ≤ (2*N)^4*R := by
    calc
      _ ≤ 2*R*N := holderAction_bound hα D a hR hN₀ hD ha
      _ = (2*N)^1*R := by ring
      _ ≤ _ := holder_action_power_mono hN hR (by norm_num)
  have h2 (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
      ‖holderAction₂ hα H a b‖ ≤ (2*N)^4*R :=
    (holderAction₂_bound hα H a b hR hN₀ hH ha hb).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h3 (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
      ‖holderAction₃ hα T a b c‖ ≤ (2*N)^4*R :=
    (holderAction₃_bound hα T a b c hR hN₀ hT ha hb hc).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h4 (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
      ‖holderAction₄ hα Q a b c d‖ ≤ (2*N)^4*R :=
    holderAction₄_bound hα Q a b c d hR hN₀ hQ ha hb hc hd
  fin_cases i
  · exact h4 _ _ _ _ (hj q hq) (hj v hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hk q v hq hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hk q w hq hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hj w hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hk v w hv hw) (hj z hz)
  · exact h2 _ _ (hl q v w hq hv hw) (hj z hz)
  · exact h2 _ _ (hk v w hv hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hj w hw) (hk v z hv hz)
  · exact h2 _ _ (hk q w hq hw) (hk v z hv hz)
  · exact h2 _ _ (hj w hw) (hl q v z hq hv hz)
  · exact h3 _ _ _ (hj q hq) (hj v hv) (hk w z hw hz)
  · exact h2 _ _ (hk q v hq hv) (hk w z hw hz)
  · exact h2 _ _ (hj v hv) (hl q w z hq hw hz)
  · exact h2 _ _ (hj q hq) (hl v w z hv hw hz)
  · exact h1 _ (hvv q v w z hq hv hw hz)
omit [FiniteDimensional ℝ E] in
theorem holderFourthComposeComponent_bound (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖holderFourthComposeComponent hα D H T Q J K L V q v w z‖ ≤ 15*((2*N)^4*R) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 15, (2*N)^4*R := Finset.sum_le_sum (fun i _ =>
      holderFourthComposeTerms_bound hα D H T Q J K L V hR hN hD hH hT hQ hJ hK hL hV hq hv hw hz i)
    _ = _ := by simp
omit [FiniteDimensional ℝ E] in
theorem value_holderFourthComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderFourthComposeComponent hα D H T Q J K L V q v w z) x =
      fourthChainValue (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value H x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value T x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) q v w z := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderFourthComposeComponent hα D H T Q J K L V q v w z) x = _
  simp [holderFourthComposeComponent, holderFourthComposeTerms, Fin.sum_univ_succ,
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_add, holderAction₂, holderAction₃, holderAction₄, fourthChainValue, add_assoc]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.ComposeTensor ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
local instance fourthComposeTensor1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthComposeTensor4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem clm_norm_le_card_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] F) (M : ℝ)
    (h : ∀ i, ‖A (b i)‖ ≤ M) : ‖A‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖A (b i)‖ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b A
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp
omit [FiniteDimensional ℝ E] in
theorem quadrilinear_norm_le_of_coordinates
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (M : ℝ)
    (h : ∀ i j k l, ‖A (b i) (b j) (b k) (b l)‖ ≤ M) :
    ‖A‖ ≤ (Fintype.card I : ℝ)^4*M := by
  calc
    _ ≤ (Fintype.card I : ℝ)*((Fintype.card I : ℝ)*((Fintype.card I : ℝ)*((Fintype.card I : ℝ)*M))) :=
      clm_norm_le_card_mul b A _ (fun i =>
        clm_norm_le_card_mul b (A (b i)) _ (fun j =>
          clm_norm_le_card_mul b (A (b i) (b j)) _ (fun k =>
            clm_norm_le_card_mul b (A (b i) (b j) (b k)) M (h i j k))))
    _ = _ := by ring
omit [FiniteDimensional ℝ E] in
theorem exists_quadrilinear_holder_of_coordinates
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (t : S → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (ht : Continuous t)
    (R : I → I → I → I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (hRn : ∀ i j k l, ‖R i j k l‖ ≤ C)
    (hRv : ∀ i j k l (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i j k l) x = t x (b i) (b j) (b k) (b l)) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = t x) ∧ ‖Q‖ ≤ (Fintype.card I : ℝ)^4*C := by
  let N := (Fintype.card I : ℝ)^4*C
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hn (x : S) : ‖t x‖ ≤ N := by
    apply quadrilinear_norm_le_of_coordinates b
    intro i j k l
    rw [← hRv i j k l x]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hRn i j k l)
  have hh (x y : S) : ‖t x-t y‖ ≤ N*dist x y^α := by
    calc
      _ ≤ (Fintype.card I : ℝ)^4*(C*dist x y^α) := by
        apply quadrilinear_norm_le_of_coordinates b
        intro i j k l
        simp only [sub_apply]
        rw [← hRv i j k l x, ← hRv i j k l y]
        exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (hRn i j k l) (Real.rpow_nonneg dist_nonneg _))
      _ = N*dist x y^α := by dsimp only [N]; ring
  let Q₀ : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup t ht N hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα Q₀ hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα Q₀ hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le ht hN hn) le_rfl)
local instance fourthComposeMap1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance fourthComposeMap1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance fourthComposeMap2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance fourthComposeMap4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem exists_composed_fourth_holder
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 4 u) (hG : ContDiff ℝ 4 G)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hQ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (G x))
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) x)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hDn : ‖D‖ ≤ R) (hHn : ‖H‖ ≤ R) (hTn : ‖T‖ ≤ R) (hQn : ‖Q‖ ≤ R)
    (hJn : ‖J‖ ≤ N) (hKn : ‖K‖ ≤ N) (hLn : ‖L‖ ≤ N) (hVn : ‖V‖ ≤ N) :
    HasFourthHolderBound S α (fun y => u (G y)) ((Fintype.card I : ℝ)^4*(15*((2*N)^4*R))) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) :=
    h₂.fderiv_right (by norm_num)
  apply exists_quadrilinear_holder_of_coordinates b hα (by positivity) _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderFourthComposeComponent hα D H T Q J K L V (b i) (b j) (b k) (b l))
  · intro i j k l
    exact holderFourthComposeComponent_bound hα D H T Q J K L V hR hN
      hDn hHn hTn hQn hJn hKn hLn hVn
      (b.norm_eq_one i).le (b.norm_eq_one j).le (b.norm_eq_one k).le (b.norm_eq_one l).le
  · intro i j k l x
    rw [value_holderFourthComposeComponent, hD, hH, hT, hQ, hJ, hK, hL, hV]
    exact (fourth_fderiv_comp hu.contDiffAt hG.contDiffAt (b i) (b j) (b k) (b l)).symm
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Pullback ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
private abbrev fourthPullHolderNorm (X F : Type*) [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthPull1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthPullMap1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance fourthPullMap4Norm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) := fourthPullHolderNorm _ _ α
omit [DecidableEq I] in
theorem exists_fourth_holder_of_chart_jets
    {S K : Set (EuclideanSpace ℝ I)} {α A L : ℝ} (hα : 0 ≤ α) (hA : 1 ≤ A) (hL : 0 ≤ L)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 4 P) (hPK : MapsTo P S K)
    (hpl : ∀ x y : S, dist (P x) (P y) ≤ L*dist x y)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₂ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₃ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (J₄ : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x)
    (hJ₂ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₂ x = fderiv ℝ (fderiv ℝ P) x)
    (hJ₃ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₃ x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x)
    (hJ₄ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₄ x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x)
    (hJn : ‖J‖ ≤ A) (hJ₂n : ‖J₂‖ ≤ A) (hJ₃n : ‖J₃‖ ≤ A) (hJ₄n : ‖J₄‖ ≤ A)
    (v : (EuclideanSpace ℝ I) → ℝ) (hv : ContDiff ℝ 4 v) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hvb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ N*‖x-y‖^α)
    (hvfour : HasFourthHolderBound K α v M) :
    HasFourthHolderBound S α (fun y => v (P y))
      ((Fintype.card I : ℝ)^4*(15*((2*A)^4*(max 1 (L^α)*(N+M))))) := by
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let p : S → K := fun x => ⟨P x,hPK x.property⟩
  have hp : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨D',H',T',hD',hH',hT',hD'n,hH'n,hT'n⟩ :=
    exists_pulledback_jet_holders hα hL hN hN p hp hpl v (hv.of_le (by norm_num)) hvb hvn hvh
  obtain ⟨Q,hQ,hQn⟩ := hvfour
  obtain ⟨Q',hQ',hQ'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα Q p hp hL hpl
  have hNlarge : B*N ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM) hB
  have hMlarge : B*M ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) hB
  have hqval (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value Q' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) (P x) := (hQ' x).trans (hQ (p x))
  have hqnorm : ‖Q'‖ ≤ B*(N+M) :=
    hQ'n.trans ((mul_le_mul_of_nonneg_left hQn hB).trans hMlarge)
  exact exists_composed_fourth_holder (EuclideanSpace.basisFun I ℝ) hα hv hP
    D' H' T' Q' J J₂ J₃ J₄ hD' hH' hT' hqval hJ hJ₂ hJ₃ hJ₄
    (mul_nonneg hB (add_nonneg hN hM)) hA
    (hD'n.trans hNlarge) (hH'n.trans hNlarge) (hT'n.trans hNlarge) hqnorm hJn hJ₂n hJ₃n hJ₄n
end OAI.Analysis.PDE.Elliptic
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m17 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), (∑ p, ∑ q, OAI.Analysis.PDE.Dirichlet.mooreRealMatrix A p q * v p * w q) = inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A w)
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m17
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → OAI.LS_SM.m15 → OAI.LS_SM.m16 → OAI.LS_SM.m17 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
