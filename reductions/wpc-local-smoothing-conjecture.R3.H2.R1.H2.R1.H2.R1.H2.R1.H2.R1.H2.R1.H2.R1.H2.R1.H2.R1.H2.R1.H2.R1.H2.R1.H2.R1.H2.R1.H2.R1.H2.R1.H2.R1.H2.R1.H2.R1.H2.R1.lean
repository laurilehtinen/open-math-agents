import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.C4Regularity ===
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance roughC4DualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance roughC4DualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance roughC4SecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance roughC4SecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance roughC4C2Group : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance roughC4C2Space : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance roughC4C2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance roughC4C2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance roughC4C2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance roughC4C2AddZero : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
theorem exists_periodic_C4_representative_of_invertible [Nontrivial (CoordinateSpace n 4)]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hBp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hB₀v : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value B x = B₀ x)
    (hB₁ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative B x = fderiv ℝ B₀ x)
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hpos : ∀ x : {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x)).PosDef)
    (heq : ∀ x : {x | r x ≤ 0},
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 ψ ∧ LatticePeriodic e b ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (B+u.val) x = ψ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (B+u.val) x = fderiv ℝ ψ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x) := by
  obtain ⟨v,hv,hvp,hvbd,hv₀,hv₁,hv₂⟩ := exists_full_potential_C2_representative hn hK
    hr hrp hbounded hreg B₀ (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀p B hB₀v hB₁ hB₂ u
  have hH (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) v x (hv₂ x)
  have hvpos (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef := by
    rw [← hH ⟨x,hx⟩]
    exact hpos ⟨x,hx⟩
  have hveq (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) : OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = f x := by
    rw [← hH ⟨x,hx⟩]
    exact heq ⟨x,hx⟩
  have hc := hasGeometricSolutionCurves_of_invertible hn hK hr hrp hbounded hreg hrpos
    hα hα1 B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u v hv hvp hvbd hv₂ hvpos hveq hΩ hclosure hinv
  obtain ⟨ψ,hψ,hψp,hψ₀,hψ₁,hψ₂⟩ := hc.to_two.exists_periodic_C4_representative hn hK
    hr hrp hbounded hreg hv hvp hB₀ f hf hvpos hveq
  have hjet₂ (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := (hv₂ x).trans (hψ₂ x x.property).symm
  have hnew (x : {x | r x ≤ 0}) :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) ψ x (hjet₂ x)
  refine ⟨ψ,hψ,hψp,(fun x hx ↦ (hψ₀ x hx.le).trans (hvbd x hx)),
    (fun x ↦ (hv₀ x).trans (hψ₀ x x.property).symm),
    (fun x ↦ (hv₁ x).trans (hψ₁ x x.property).symm),hjet₂,?_,?_⟩
  · intro x hx
    rw [← hnew ⟨x,hx⟩]
    exact hpos ⟨x,hx⟩
  · intro x hx
    rw [← hnew ⟨x,hx⟩]
    exact heq ⟨x,hx⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Open ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance continuityOpenFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityOpenFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityOpenSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance continuityOpenSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem SmoothPathSolution.solvable_near
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀)
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (hrp : LatticePeriodic e lat r) (hB₀p : LatticePeriodic e lat B₀)
    (hF₀p : LatticePeriodic e lat F₀) (hF₁p : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ᶠ t in 𝓝 s.t, t ∈ Icc (0 : ℝ) 1 → SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  let : NeZero n := ⟨by omega⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  obtain ⟨B,_,_,_,hBv,hB₁,hB₂,hBp⟩ := exists_periodic_C2Holder_jet
    (hΩD := hΩD) (α := (1/2:ℝ)) e lat hK hr.continuous hrp hbounded B₀
    (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀p (by norm_num) (by norm_num)
  have hrough := s.rough_continuation hn e lat hK hr (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (hF₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF₁.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hB₀p hF₀p hF₁p hbounded
    hreg hrpos hpos₀ hpos₁ hΩ hclosure (by norm_num : (0:ℝ)<1/2) (by norm_num)
    B hBp hB₂
  filter_upwards [hrough] with t ht
  intro hparam
  obtain ⟨u,hupos,hueq,huinv⟩ := ht
  have hft : ContDiff ℝ ∞ (densityPath F₀ F₁ t) :=
    (contDiff_const.mul hF₀).add (contDiff_const.mul hF₁)
  obtain ⟨ψ,hψ,hψp,hψbd,_,_,_,hψpos,hψeq⟩ :=
    exists_periodic_C4_representative_of_invertible hn hK hr hrp hbounded hreg
      (fun x hx => hrpos x hx.le) (by norm_num : (0:ℝ)<1/2) (by norm_num)
      B₀ (densityPath F₀ F₁ t) hB₀ hft hB₀p (densityPath_periodic e lat hF₀p hF₁p t)
      B hBp hBv hB₁ hB₂ u hupos hueq hΩ hclosure huinv
  exact OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable.of_classical_potential e lat hparam (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀p
    ψ hψ hψp hψbd hψpos hψeq
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Existence ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
theorem moore_densityPath_solvable
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothPathSolvable e lat r B₀ (initialDensity B₀ r) F t := by
  let : Nonempty {x | r x ≤ 0} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have hF₀ : ContDiff ℝ ∞ (initialDensity B₀ r) := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hbase x hx) (hrpos x hx)
  apply moore_densityPath_solvable_of_open e lat hK hr hB₀ hF hrp hBp hFp
    hbounded hne hreg hrpos hbase hdet hpos
  intro s
  exact s.solvable_near (by omega) e lat hK hr hB₀ hF₀ hF hrp hBp hp₀ hFp
    hbounded hreg hrpos hpos₀ hpos
theorem exists_periodic_moore_dirichlet_C4
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ ψ : (CoordinateSpace (n+1) 4) → ℝ, ContDiff ℝ 4 ψ ∧ LatticePeriodic e lat ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) := by
  have hs := moore_densityPath_solvable e lat hK hr hB₀ hF hrp hBp hFp
    hbounded hne hreg hrpos hbase hdet hpos 1 (by constructor <;> norm_num)
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hbase x hx) (hrpos x hx)
  exact hs.classical_endpoint (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hF₀.continuous hF.continuous hBp hreg hpos₀ hpos
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.C4 ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
theorem PeriodicQuaternionicData.exists_C4_potential
    {m : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    ∃ ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ, ContDiff ℝ 4 ψ ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ ∧
      (∀ x, D.defining x = 0 → ψ x = D.background x) ∧
      (∀ x, D.defining x ≤ 0 →
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, D.defining x ≤ 0 →
        OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = D.density x) := by
  cases m with
  | zero => have hm := D.dimension; omega
  | succ n =>
    let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
    let : FiniteDimensional ℝ V := finiteDimensional_transverse_of_split (e := e)
    by_cases hne : {x | D.defining x ≤ 0}.Nonempty
    · exact OAI.Analysis.PDE.Dirichlet.exists_periodic_moore_dirichlet_C4 e b D.compact
        D.defining_smooth D.background_smooth D.density_smooth
        D.defining_periodic D.background_periodic D.density_periodic
        D.bounded hne D.regular D.defining_positive D.background_nonnegative
        D.background_degenerate D.density_positive
    · refine ⟨D.background, D.background_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)),
        D.background_periodic, ?_, ?_, ?_⟩
      · intro x hx; rfl
      · intro x hx; exact (hne ⟨x, hx⟩).elim
      · intro x hx; exact (hne ⟨x, hx⟩).elim
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.SmoothData ===
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance smoothDataDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance smoothDataC2Group : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance smoothDataC2Space : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance smoothDataC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance smoothDataC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance smoothDataC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance smoothDataC2AddZero : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem exists_smooth_moore_jet_data
    {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 < α) (hα1 : α < 1)
    (B₀ ψ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 3 B₀) (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : LatticePeriodic e b B₀) (hψp : LatticePeriodic e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x) :
    ∃ (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (_ : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B))),
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) := by
  obtain ⟨B,_,_,_,hBv,_,hB₂,hBp⟩ := exists_periodic_C2Holder_jet e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) B₀ hB₀ hB₀p hα.le hα1.le
  obtain ⟨g,_,_,_,hgv,_,hg₂,hgp⟩ := exists_periodic_C2Holder_jet e b hK hr.continuous
    hrp hbounded (hΩD := hΩK) ψ hψ hψp hα.le hα1.le
  have humem : g-B ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b := by
    constructor
    · intro x hx
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value g x - OAI.Analysis.Normed.Function.Holder.C2Holder.value B x = 0
      rw [hgv,hBv,hψbd x (le_antisymm x.property (not_lt.mp hx)),sub_self]
    · change LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g-OAI.Analysis.Normed.Function.Holder.C2Holder.value B))
      have hext : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g-OAI.Analysis.Normed.Function.Holder.C2Holder.value B) =
          fun x ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g) x -
            OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B) x := by
        funext x
        by_cases hx : r x ≤ 0 <;> simp [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension,zeroExtend,hx]
      rw [hext]
      intro x l
      dsimp only
      rw [hgp x l,hBp x l]
  let u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) := ⟨g-B,humem⟩
  have hfull : B+u.val = g := by
    change B+(g-B)=g
    abel
  have hjet (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := by
    rw [hfull]
    exact hg₂ x
  exact ⟨B,u,hBp,hB₂,hjet⟩
omit [FiniteDimensional ℝ P] in
theorem smooth_moore_data_invertible
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e b ψ)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hBp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hjet : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x) :
    (fderiv ℝ (periodicMooreDirichletOperator (isOpen_lt hr.continuous continuous_const)
      hclosure (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible := by
  have hH (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) ψ x (hjet x)
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional
    hn e b hK hr hrp hbounded hreg hrpos hclosure hα hα1 ψ hψ hψp hpos B hBp u hH
  rw [hL]
  exact ⟨L,rfl⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.HalfspaceMoments ===
section
noncomputable section
open Polynomial
open scoped BigOperators
namespace OAI.Analysis.Calculus.SmoothExtension
public def momentNode (n : ℕ) (j : Fin (n+1)) : ℝ := -((j.val : ℝ)+1)
public def topMomentWeight (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (Lagrange.basis Finset.univ (momentNode n) j).coeff n
theorem momentNode_neg (n : ℕ) (j : Fin (n+1)) : momentNode n j < 0 := by
  dsimp [momentNode]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]
theorem one_le_abs_momentNode (n : ℕ) (j : Fin (n+1)) : 1 ≤ |momentNode n j| := by
  rw [abs_of_neg (momentNode_neg n j)]
  dsimp [momentNode]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]
theorem momentNode_injective (n : ℕ) : Function.Injective (momentNode n) := by
  intro i j hij
  apply Fin.ext
  dsimp [momentNode] at hij
  have h : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast h
theorem topMomentWeight_moment (n q : ℕ) (hq : q ≤ n) :
    (∑ j : Fin (n+1), topMomentWeight n j * momentNode n j ^ q) =
      if q=n then 1 else 0 := by
  have hinj : Set.InjOn (momentNode n) (Finset.univ : Finset (Fin (n+1))) :=
    (momentNode_injective n).injOn
  have hdeg : ((X : ℝ[X])^q).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Polynomial.degree_X_pow]
    simpa using (show (q : WithBot ℕ) < n+1 by exact_mod_cast (Nat.lt_succ_of_le hq))
  have he := congrArg (fun p : ℝ[X] => p.coeff n) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  simpa [topMomentWeight, Polynomial.coeff_X_pow, eq_comm, mul_comm] using he.symm
public def scaledMomentNode (n : ℕ) (R : ℝ) (j : Fin (n+1)) : ℝ := R*momentNode n j
public def scaledMomentWeight (n : ℕ) (c R : ℝ) (j : Fin (n+1)) : ℝ :=
  c / R^n * topMomentWeight n j
theorem scaledMomentWeight_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : R ≠ 0) :
    (∑ j : Fin (n+1), scaledMomentWeight n c R j * scaledMomentNode n R j ^ q) =
      if q=n then c else 0 := by
  simp only [scaledMomentWeight, scaledMomentNode, mul_pow]
  have he : (∑ j : Fin (n+1), c/R^n*topMomentWeight n j*(R^q*momentNode n j^q)) =
      (c/R^n*R^q) * ∑ j : Fin (n+1), topMomentWeight n j*momentNode n j^q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,topMomentWeight_moment n q hq]
  by_cases hqn : q=n
  · simp only [hqn,ite_true,mul_one]
    field_simp
  · simp [hqn]
theorem scaledMomentWeight_abs_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : 0 < R) :
    (∑ j : Fin (n+1), |scaledMomentWeight n c R j| * |scaledMomentNode n R j| ^ q) =
      (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| * |momentNode n j| ^ q) /
        R^(n-q) := by
  simp only [scaledMomentWeight, scaledMomentNode, abs_mul, abs_div, abs_pow,
    abs_of_pos hR]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hn : R^n = R^q * R^(n-q) := by rw [← pow_add, Nat.add_sub_of_le hq]
  rw [hn]
  field_simp
  simp only [mul_pow]
  ring
theorem exists_scale_small_moments (n : ℕ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ q : ℕ, q < n →
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ q) ≤ ε := by
  open Filter in
  have he : ∀ q : Fin n, ∀ᶠ R : ℝ in atTop,
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ (q:ℕ)) ≤ ε := by
    intro q
    have ht : Tendsto (fun R : ℝ =>
        (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| *
          |momentNode n j|^(q:ℕ)) / R^(n-(q:ℕ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with R he hR
    rw [scaledMomentWeight_abs_moment n q q.isLt.le c R hR]
    exact he.le
  open Filter in
  obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Filter.eventually_all.2 he)).exists
  exact ⟨R,hR,fun q hq => h ⟨q,hq⟩⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.HalfspaceCoefficients ===
section
noncomputable section
open scoped BigOperators
open Filter
namespace OAI.Analysis.Calculus.SmoothExtension
public def momentScale (n : ℕ) (c : ℝ) : ℝ :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose
theorem momentScale_ge_one (n : ℕ) (c : ℝ) : 1 ≤ momentScale n c :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose_spec.1
public def blockWeight (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentWeight n c (momentScale n c) j
public def blockNode (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentNode n (momentScale n c) j
public def blockMoment (n : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  ∑ j : Fin (n+1), blockWeight n c j * blockNode n c j ^ q
theorem blockMoment_eq (n : ℕ) (c : ℝ) (q : ℕ) (hq : q ≤ n) :
    blockMoment n c q = if q=n then c else 0 :=
  scaledMomentWeight_moment n q hq c (momentScale n c)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (momentScale_ge_one n c)))
theorem block_abs_moment_small (n : ℕ) (c : ℝ) (q : ℕ) (hq : q < n) :
    (∑ j : Fin (n+1), |blockWeight n c j| * |blockNode n c j| ^ q) ≤ (1/2:ℝ)^n :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose_spec.2 q hq
public def momentResidual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, q => momentResidual n q - blockMoment n (momentResidual n n) q
theorem momentResidual_zero (n q : ℕ) (hq : q < n) : momentResidual n q = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [momentResidual]
    rw [blockMoment_eq n _ q (by omega)]
    by_cases h : q=n
    · simp [h]
    · rw [if_neg h, ih (by omega), sub_zero]
public def seeleyWeight (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockWeight i.1 (momentResidual i.1 i.1) i.2
public def seeleyNode (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockNode i.1 (momentResidual i.1 i.1) i.2
theorem seeleyNode_le_neg_one (i : Σ n : ℕ, Fin (n+1)) : seeleyNode i ≤ -1 := by
  have hR := momentScale_ge_one i.1 (momentResidual i.1 i.1)
  have hd := one_le_abs_momentNode i.1 i.2
  rw [abs_of_neg (momentNode_neg i.1 i.2)] at hd
  dsimp [seeleyNode,blockNode,scaledMomentNode]
  nlinarith
theorem block_abs_moments_summable (q : ℕ) :
    Summable (fun n : ℕ => ∑ j : Fin (n+1),
      |blockWeight n (momentResidual n n) j| * |blockNode n (momentResidual n n) j|^q) := by
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num))
  filter_upwards [eventually_gt_atTop q] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  exact block_abs_moment_small n _ q hn
theorem seeley_abs_moment_summable (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => |seeleyWeight i| * |seeleyNode i|^q) := by
  apply (summable_sigma_of_nonneg (fun i => by positivity)).2
  constructor
  · intro n
    exact Summable.of_finite
  · simpa only [tsum_fintype,seeleyWeight,seeleyNode] using block_abs_moments_summable q
theorem blockMoment_partial_sum (N q : ℕ) :
    (∑ n ∈ Finset.range N, blockMoment n (momentResidual n n) q) = 1-momentResidual N q := by
  induction N with
  | zero => simp [momentResidual]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [momentResidual]
    ring
theorem seeley_moment_summable (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => seeleyWeight i * seeleyNode i^q) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow] using seeley_abs_moment_summable q
theorem seeley_moment (q : ℕ) :
    (∑' i : Σ n : ℕ, Fin (n+1), seeleyWeight i * seeleyNode i^q) = 1 := by
  rw [(seeley_moment_summable q).tsum_sigma]
  have he : (fun n : ℕ => ∑' j : Fin (n+1), seeleyWeight ⟨n,j⟩ * seeleyNode ⟨n,j⟩^q) =
      fun n => blockMoment n (momentResidual n n) q := by
    funext n
    simp only [tsum_fintype,seeleyWeight,seeleyNode,blockMoment]
  rw [he, tsum_eq_sum (s := Finset.range (q+1))]
  · rw [blockMoment_partial_sum, momentResidual_zero (q+1) q (by omega),sub_zero]
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [blockMoment_eq n _ q (by omega), if_neg (by omega)]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.HalfspaceReflection ===
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.Calculus.FiniteExtension
public abbrev ReflectionIndex := Σ n : ℕ, Fin (n+1)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def seeleyReflection (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑' i : ReflectionIndex, seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)
theorem reflectionLinear_norm_le (ℓ : E →L[ℝ] ℝ) (ν : E) (i : ReflectionIndex) :
    ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖ ≤
      (‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |seeleyNode i| := by
  have hi : 1 ≤ |seeleyNode i| := by
    rw [abs_of_nonpos ((seeleyNode_le_neg_one i).trans (by norm_num))]
    linarith [seeleyNode_le_neg_one i]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      ‖seeleyNode i • ℓ.smulRight ν‖ := norm_add_le _ _
    _ = ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      |seeleyNode i| * ‖ℓ.smulRight ν‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν)]
theorem seeley_jet_summable (ℓ : E →L[ℝ] ℝ) (ν : E) (q : ℕ)
    (A : ReflectionIndex → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i, ‖A i‖ ≤ B) :
    Summable (fun i => seeleyWeight i • (A i).compContinuousLinearMap
      (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))) := by
  let C := ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply Summable.of_norm_bounded ((seeley_abs_moment_summable q).mul_left (B*C^q))
  intro i
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |seeleyWeight i| * (‖A i‖ * ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (A i).norm_compContinuousLinearMap_le
        (fun _ : Fin q => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))
    _ ≤ |seeleyWeight i| * (B * (C * |seeleyNode i|)^q) := by
      gcongr
      · exact hA i
      · exact reflectionLinear_norm_le ℓ ν i
    _ = _ := by rw [mul_pow]; ring
omit [CompleteSpace F] in
theorem seeley_multilinear_moments {q : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑' i : ReflectionIndex, seeleyWeight i •
      A (fun j => t j + seeleyNode i • v j)) = A (fun j => t j + v j) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he,A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact OAI.Analysis.Calculus.FiniteExtension.multilinear_piecewise_smul A t v s a
  simp_rw [hexpand,Finset.smul_sum,smul_smul]
  rw [Summable.tsum_finsetSum]
  · simp_rw [(seeley_moment_summable _).tsum_smul_const, seeley_moment, one_smul]
    have he : (fun i => t i+v i) = v+t := by funext i; simp [add_comm]
    rw [he,A.map_add_univ]
  · intro s _
    exact (seeley_moment_summable s.card).smul_const _
theorem seeley_jet_moments {q : ℕ} (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑' i : ReflectionIndex, seeleyWeight i • A.compContinuousLinearMap
      (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))) = A := by
  ext v
  rw [ContinuousMultilinearMap.tsum_eval
    (seeley_jet_summable ℓ ν q (fun _ => A) ‖A‖ (norm_nonneg _) (fun _ => le_rfl))]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_apply]
  have h := seeley_multilinear_moments A.toMultilinearMap
    (fun i => v i - ℓ (v i) • ν) (fun i => ℓ (v i) • ν)
  have heval (w : Fin q → E) : A.toMultilinearMap w = A w := rfl
  simpa only [heval,sub_add_cancel] using h
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.HalfspaceSeries ===
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.Calculus.FiniteExtension OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem seeleyTerm_iteratedFDeriv {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (i : ReflectionIndex) (x : E) :
    iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x =
      seeleyWeight i • (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).compContinuousLinearMap
        (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)) := by
  have hc : ContDiff ℝ q (fun y => f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) :=
    (hf.of_le (by exact_mod_cast hq)).comp (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).contDiff
  rw [iteratedFDeriv_const_smul_apply' (a := seeleyWeight i) hc.contDiffAt]
  exact congrArg (fun A => seeleyWeight i • A)
    ((OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).iteratedFDeriv_comp_right hf x (by exact_mod_cast hq))
omit [CompleteSpace F] in
theorem seeleyTerm_jet_bound {N q : ℕ} (hq : q ≤ N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B)
    (i : ReflectionIndex) (x : E) :
    ‖iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x‖ ≤
      (B*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
        (|seeleyWeight i| * |seeleyNode i|^q) := by
  rw [seeleyTerm_iteratedFDeriv hq ℓ ν hf i x,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |seeleyWeight i| * (‖iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)‖ *
        ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).norm_compContinuousLinearMap_le
        (fun _ : Fin q => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))
    _ ≤ |seeleyWeight i| * (B *
        ((‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |seeleyNode i|)^q) := by
      gcongr
      · exact hb _
      · exact reflectionLinear_norm_le ℓ ν i
    _ = _ := by rw [mul_pow]; ring
theorem seeleyReflection_contDiff_and_jet {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (seeleyReflection ℓ ν f) ∧
      ∀ q ≤ N, ∀ x,
        iteratedFDeriv ℝ q (seeleyReflection ℓ ν f) x =
          ∑' i : ReflectionIndex, seeleyWeight i •
            (iteratedFDeriv ℝ q f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)).compContinuousLinearMap
              (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)) := by
  let v (q : ℕ) (i : ReflectionIndex) :=
    (B q*(‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖)^q) *
      (|seeleyWeight i| * |seeleyNode i|^q)
  have hv (q : ℕ) (_ : (q : ℕ∞) ≤ N) : Summable (v q) :=
    (seeley_abs_moment_summable q).mul_left _
  have hs (i : ReflectionIndex) : ContDiff ℝ N
      (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) :=
    (hf.comp (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)).contDiff).const_smul _
  have hd (q : ℕ) (i : ReflectionIndex) (x : E) (hq : (q : ℕ∞) ≤ N) :
      ‖iteratedFDeriv ℝ q (fun y => seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) y)) x‖ ≤ v q i := by
    have hqn : q ≤ N := by exact_mod_cast hq
    exact seeleyTerm_jet_bound hqn ℓ ν hf (B q) (hB q hqn) (hb q hqn) i x
  constructor
  · exact contDiff_tsum (N := (N : ℕ∞)) hs hv hd
  · intro q hq x
    unfold seeleyReflection
    rw [iteratedFDeriv_tsum_apply (N := (N : ℕ∞)) hs hv hd (by exact_mod_cast hq)]
    apply tsum_congr
    intro i
    exact seeleyTerm_iteratedFDeriv hq ℓ ν hf i x
theorem seeleyExtension_contDiff_of_bounded_jets {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (B : ℕ → ℝ) (hB : ∀ q ≤ N, 0 ≤ B q)
    (hb : ∀ q ≤ N, ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B q) :
    ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  obtain ⟨hs,hjet⟩ := seeleyReflection_contDiff_and_jet ℓ ν hf B hB hb
  apply HasFTaylorSeriesUpTo.contDiff
  apply OAI.Analysis.Calculus.FiniteExtension.hasFTaylorSeriesUpTo_levelGlue ℓ ℓ.continuous f (seeleyReflection ℓ ν f)
    (ftaylorSeries ℝ f) (ftaylorSeries ℝ (seeleyReflection ℓ ν f))
    (hf.ftaylorSeries.hasFTaylorSeriesUpToOn _) (hs.ftaylorSeries.hasFTaylorSeriesUpToOn _)
  intro q hq x hx
  change iteratedFDeriv ℝ q f x = iteratedFDeriv ℝ q (seeleyReflection ℓ ν f) x
  rw [hjet q hq x]
  simp_rw [OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_boundary ℓ ν _ hx]
  exact (seeley_jet_moments ℓ ν (iteratedFDeriv ℝ q f x)).symm
theorem seeleyExtension_contDiff_of_compact {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) {f : E → F} (hf : ContDiff ℝ N f)
    (hc : HasCompactSupport f) : ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  have hb (q : ℕ) (hq : q ≤ N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast hq)).bounded_above_of_compact_support
      (hc.iteratedFDeriv q)
    exact ⟨max 0 B,le_max_left _ _,fun x => (hB x).trans (le_max_right _ _)⟩
  choose B hB0 hB using hb
  let C (q : ℕ) := if hq : q ≤ N then B q hq else 0
  apply seeleyExtension_contDiff_of_bounded_jets ℓ ν hf C
  · intro q hq
    simpa only [C,dif_pos hq] using hB0 q hq
  · intro q hq x
    simpa only [C,dif_pos hq] using hB q hq x
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.HalfspaceExtension ===
section
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.Calculus.FiniteExtension OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem exists_compact_finite_halfspace_extension {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  obtain ⟨g,hg,heq⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_of_contDiffOn_halfspace ℓ ν hν f hf
  obtain ⟨R,hR,hbound⟩ := hc.isBounded.exists_pos_norm_le
  let θ : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  refine ⟨fun x => θ x • g x, θ.contDiff.smul hg, θ.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  dsimp only
  rw [heq hx]
  by_cases hfx : f x = 0
  · simp [hfx]
  · rw [θ.one_of_mem_closedBall]
    · simp
    · change dist x 0 ≤ R
      rw [dist_zero_right]
      exact hbound x (subset_tsupport _ (Function.mem_support.mpr hfx))
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem seeleyExtension_congr_on_halfspace (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f g : E → F) (heq : EqOn f g {x | 0 ≤ ℓ x}) :
    OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f) = OAI.Analysis.PDE.Schauder.levelGlue ℓ g (seeleyReflection ℓ ν g) := by
  funext x
  by_cases hx : 0 ≤ ℓ x
  · simp only [OAI.Analysis.PDE.Schauder.levelGlue,if_pos hx,heq hx]
  · simp only [OAI.Analysis.PDE.Schauder.levelGlue,if_neg hx,seeleyReflection]
    apply tsum_congr
    intro i
    rw [heq]
    rw [Set.mem_ofPred_eq,OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_normal ℓ ν hν]
    exact mul_nonneg_of_nonpos_of_nonpos ((seeleyNode_le_neg_one i).trans (by norm_num))
      (le_of_not_ge hx)
omit [FiniteDimensional ℝ E] in
theorem seeleyExtension_contDiff_infty_of_finite_extensions
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ∀ N : ℕ, ∃ g : E → F,
      ContDiff ℝ N g ∧ HasCompactSupport g ∧ EqOn g f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f)) := by
  rw [contDiff_infty]
  intro N
  obtain ⟨g,hg,hgc,hgf⟩ := hf N
  rw [seeleyExtension_congr_on_halfspace ℓ ν hν f g hgf.symm]
  exact seeleyExtension_contDiff_of_compact ℓ ν hg hgc
theorem exists_smooth_compact_data_halfspace_extension
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f {x | 0 ≤ ℓ x}) (hc : HasCompactSupport f) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f {x | 0 ≤ ℓ x} := by
  refine ⟨OAI.Analysis.PDE.Schauder.levelGlue ℓ f (seeleyReflection ℓ ν f), ?_, ?_⟩
  · apply seeleyExtension_contDiff_infty_of_finite_extensions ℓ ν hν f
    intro N
    exact exists_compact_finite_halfspace_extension ℓ ν hν f
      (hf.of_le (by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top))) hc
  · intro x hx
    exact if_pos hx
theorem exists_smooth_extension_of_halfball
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (R : ℝ) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R ∩ {x | 0 ≤ ℓ x})) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      EqOn g f (ball 0 (R/4) ∩ {x | 0 ≤ ℓ x}) := by
  let η : ContDiffBump (0:E) := ⟨R/4,R/2,by positivity,by linarith⟩
  have hs : tsupport (η : E → ℝ) ⊆ ball 0 R := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [η]; linarith)
  have hlocal : ContDiffOn ℝ ∞ (fun x => η x • f x) {x | 0 ≤ ℓ x} := by
    rw [contDiffOn_infty]
    intro N
    have hfn : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
      simpa only [inter_comm] using
        (hf.of_le (show (N:ℕ∞ω) ≤ ∞ by exact_mod_cast (show (N:ℕ∞) ≤ ⊤ from le_top)))
    exact OAI.Analysis.Calculus.FiniteExtension.contDiffOn_cutoff_smul isOpen_ball f hfn (η : E → ℝ) η.contDiff hs
  obtain ⟨g,hg,heq⟩ := exists_smooth_compact_data_halfspace_extension ℓ ν hν
    (fun x => η x • f x) hlocal η.hasCompactSupport.smul_right
  refine ⟨g,hg,?_⟩
  intro x hx
  rw [heq hx.2]
  dsimp only
  rw [η.one_of_mem_closedBall (ball_subset_closedBall hx.1),one_smul]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Boundary.HigherBootstrap ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance higherBootstrapFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance higherBootstrapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def iteratedConstantDirectional (f : E → ℝ) : List E → E → ℝ
  | [] => f
  | v :: vs => iteratedConstantDirectional (constantDirectional f v) vs
omit [FiniteDimensional ℝ E] in
theorem contDiff_differentiatedResidual_order {k : ℕ}
    {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ (k+1) F) (hf : ContDiff ℝ (k+2) f) (v : E) :
    ContDiff ℝ k (differentiatedResidual F f v) := by
  exact ((hF.fderiv_right (m := k) (by norm_cast)).comp
    ((contDiff_nonlinearTwoJet hf).comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
theorem contDiffOn_higher_of_iterated_tangents (k : ℕ)
    (F : NonlinearJet E → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ}
    (hf : ContDiff ℝ (k+2) f)
    (ht : ∀ vs : List E, vs.length = k+1 → (∀ v ∈ vs, ℓ v = 0) →
      ContDiffOn ℝ 2 (iteratedConstantDirectional f vs) S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+3) f S := by
  induction k generalizing F f with
  | zero =>
      apply contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
        (k := 1) (by norm_num) hf.contDiffOn (fun x hx ↦ hf.contDiffAt)
      · intro v hv
        exact ht [v] rfl (by simpa using hv)
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
  | succ k ih =>
      have hf3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast (by omega : 3 ≤ k+1+2))
      have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (by omega : 2 ≤ k+1+1))
      have ht' (v : E) (hv : ℓ v = 0) :
          ContDiffOn ℝ (k+3) (constantDirectional f v) S := by
        have hg : ContDiff ℝ (k+2) (constantDirectional f v) :=
          (hf.fderiv_right (m := k+2) (by norm_cast)).clm_apply contDiff_const
        have hG : ContDiff ℝ (k+1) (differentiatedResidual F f v) :=
          contDiff_differentiatedResidual_order hF hf v
        apply ih (differentiatedResidual F f v) hG hg
        · intro vs hlen hvs
          exact ht (v::vs) (by simp only [List.length_cons,hlen])
            (by intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hv; exact hvs w hw)
        · exact fun x hx ↦ differentiatedResidual_equation hF2 hf3 hS he v hx
        · intro x hx
          rw [differentiatedResidual_normal_symbol hF2 hf3]
          exact hell x hx
      apply contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
        (k := k+2) (by omega) hf.contDiffOn (fun x hx ↦ hf3.contDiffAt.of_le (by norm_num))
      · exact ht'
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.MixedDirectional ===
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
public def reverseDirections : (vs : List E) → Fin vs.length → E
  | [] => Fin.elim0
  | v :: vs => Fin.snoc (reverseDirections vs) v
omit [FiniteDimensional ℝ E] in
theorem iteratedConstantDirectional_eq_tensor (vs : List E)
    {f : E → ℝ} (hf : ContDiff ℝ vs.length f) (x : E) :
    iteratedConstantDirectional f vs x =
      iteratedFDeriv ℝ vs.length f x (reverseDirections vs) := by
  induction vs generalizing f with
  | nil =>
      exact (iteratedFDeriv_zero_apply _).symm
  | cons v vs ih =>
      have hd : ContDiff ℝ vs.length (fderiv ℝ f) :=
        hf.fderiv_right (m := vs.length)
          (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; exact le_rfl)
      have hg : ContDiff ℝ vs.length (constantDirectional f v) :=
        hd.clm_apply contDiff_const
      rw [iteratedConstantDirectional, ih hg]
      change iteratedFDeriv ℝ vs.length (constantDirectional f v) x (reverseDirections vs) =
        iteratedFDeriv ℝ (vs.length+1) f x (Fin.snoc (reverseDirections vs) v)
      rw [iteratedFDeriv_succ_apply_right]
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact congrArg
        (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin vs.length ↦ E) ℝ ↦
          B (reverseDirections vs))
        ((ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
          hd.contDiffAt (i := vs.length) le_rfl)
omit [FiniteDimensional ℝ E] in
theorem iteratedFDeriv_affine_parameter {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {f : E → ℝ} (hf : ContDiff ℝ N f)
    (A : Z →L[ℝ] E) (x : E) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun t : Z ↦ f (x+A t)) 0 v =
      iteratedFDeriv ℝ N f x (fun i ↦ A (v i)) := by
  have hs : ContDiff ℝ N (fun y : E ↦ f (x+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he := A.iteratedFDeriv_comp_right hs (0 : Z) (i := N) le_rfl
  have hev := congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v) he
  simpa only [Function.comp_def, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left, add_zero] using hev
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.MixedTangentJets ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem reverseDirections_mem (vs : List E) (i : Fin vs.length) :
    reverseDirections vs i ∈ vs := by
  induction vs with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [reverseDirections, Fin.snoc_last, List.mem_cons, true_or]
      · simpa only [reverseDirections, Fin.snoc_castSucc] using List.mem_cons_of_mem v (ih j)
omit [FiniteDimensional ℝ E] in
theorem contDiffOn_iterated_tangent_of_parameter_tensors
    (ℓ : E →L[ℝ] ℝ) {S : Set E} {f : E → ℝ} (vs : List E)
    (hf : ContDiff ℝ vs.length f) (hvs : ∀ v ∈ vs, ℓ v = 0)
    (ht : ∀ v : Fin vs.length → ℓ.ker,
      ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ vs.length
        (fun t : ℓ.ker ↦ f (z+(t:E))) 0 v) S) :
    ContDiffOn ℝ 2 (iteratedConstantDirectional f vs) S := by
  let v : Fin vs.length → ℓ.ker := fun i ↦
    ⟨reverseDirections vs i, hvs _ (reverseDirections_mem vs i)⟩
  apply (ht v).congr
  intro z hz
  have he := iteratedFDeriv_affine_parameter hf ℓ.ker.subtypeL z v
  exact (iteratedConstantDirectional_eq_tensor vs hf z).trans he.symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.HigherLocalization ===
section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {m N : ℕ}
theorem exists_contDiff_extension_halfball_at
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {a : (EuclideanSpace ℝ (Fin m))} (ha : ℓ a = 0) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball a R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall a (R/2)) := by
  have hs : ContDiffOn ℝ N (fun z : (EuclideanSpace ℝ (Fin m)) ↦ f (a+z)) ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    constructor
    · simpa only [Set.mem_ofPred_eq, map_add, ha, zero_add, id_eq] using hz.1
    · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, id_eq] using hz.2
  obtain ⟨g,hg,he⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν hR _ hs
  refine ⟨fun x ↦ g (x-a), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x hx
  have hsub : x-a ∈ {z | 0 ≤ ℓ z} ∩ closedBall 0 (R/2) := by
    constructor
    · simpa only [Set.mem_ofPred_eq, map_sub, ha, sub_zero] using hx.1
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx.2
  change g (x-a) = f x
  rw [he hsub]
  simp only [← add_sub_assoc, add_sub_cancel_left]
theorem tangent_parameter_tensors_congr
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) {a : (EuclideanSpace ℝ (Fin m))} {R : ℝ} {f g : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (he : EqOn g f ({x | 0 ≤ ℓ x} ∩ ball a R))
    {x : (EuclideanSpace ℝ (Fin m))} (hx : x ∈ {x | 0 ≤ ℓ x} ∩ ball a R)
    (N : ℕ) (v : Fin N → ℓ.ker) :
    iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v =
      iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v := by
  have hgerm : (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) =ᶠ[𝓝 0]
      (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) := by
    have hc : Continuous (fun t : ℓ.ker ↦ x+(t:(EuclideanSpace ℝ (Fin m)))) :=
      continuous_const.add continuous_subtype_val
    have hb : ∀ᶠ t : ℓ.ker in 𝓝 0, x+(t:(EuclideanSpace ℝ (Fin m))) ∈ ball a R := by
      apply hc.continuousAt.eventually_mem
      simpa only [ZeroMemClass.coe_zero, add_zero] using isOpen_ball.mem_nhds hx.2
    filter_upwards [hb] with t ht
    apply he
    refine ⟨?_,ht⟩
    change 0 ≤ ℓ (x+(t:(EuclideanSpace ℝ (Fin m))))
    rw [map_add, show ℓ (t:(EuclideanSpace ℝ (Fin m))) = 0 from t.property, add_zero]
    exact hx.1
  exact congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ ℓ.ker) ℝ ↦ B v)
    ((hgerm.iteratedFDeriv ℝ N).eq_of_nhds)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.FixedDomainBootstrap ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
local instance fixedBootstrapFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedBootstrapSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem contDiffWithinAt_higher_at_boundary (k : ℕ)
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {a : (EuclideanSpace ℝ (Fin m))} (ha : a ∈ O) (hℓa : ℓ a = 0)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hh : ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O))
    (ht : ∀ v : Fin (k+1) → ℓ.ker, ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffWithinAt ℝ (k+3) f ({x | 0 ≤ ℓ x} ∩ O) a := by
  obtain ⟨R,hR,hRO⟩ := Metric.isOpen_iff.mp hO a ha
  have hRS : {x | 0 ≤ ℓ x} ∩ ball a R ⊆ {x | 0 ≤ ℓ x} ∩ O :=
    fun x hx ↦ ⟨hx.1,hRO hx.2⟩
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_halfball_at ℓ ν hν hℓa hR f (hh.mono hRS)
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball a (R/2)
  have hTS : T ⊆ {x | 0 ≤ ℓ x} ∩ O := fun x hx ↦
    hRS ⟨hx.1,ball_subset_ball (by linarith) hx.2⟩
  have hT : UniqueDiffOn ℝ T :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have h0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (by omega : 2 ≤ k+2))
  have h1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := eqOn_fderiv_of_uniqueDiff hT h0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg2.differentiable (by norm_num) x)
  have h2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    eqOn_fderiv_of_uniqueDiff hT h1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : nonlinearTwoJet g x = nonlinearTwoJet f x := by
    simp only [nonlinearTwoJet,h1 hx,h2 hx]
  have htensor (v : Fin (k+1) → ℓ.ker) : ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v) T := by
    apply ((ht v).mono hTS).congr
    intro z hz
    exact tangent_parameter_tensors_congr ℓ h0 hz (k+1) v
  have hgup : ContDiffOn ℝ (k+3) g T := by
    apply contDiffOn_higher_of_iterated_tangents k F hF ℓ ν hν hT hg
    · intro vs hlen hvs
      apply contDiffOn_iterated_tangent_of_parameter_tensors ℓ vs
        (hg.of_le (by rw [hlen]; exact_mod_cast (by omega : k+1 ≤ k+2))) hvs
      intro v
      have hall : ∀ (N : ℕ), N = k+1 → ∀ w : Fin N → ℓ.ker,
          ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N
            (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 w) T := by
        intro N hN
        subst N
        exact htensor
      exact hall vs.length hlen v
    · exact fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx)
    · exact fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx)
  have haT : a ∈ T := ⟨by simp only [Set.mem_ofPred_eq,hℓa,le_refl],mem_ball_self (half_pos hR)⟩
  have hfup : ContDiffWithinAt ℝ (k+3) f T a :=
    (hgup a haT).congr (fun x hx ↦ (h0 hx).symm) (h0 haT).symm
  apply hfup.mono_of_mem_nhdsWithin
  have hhalf : {x | 0 ≤ ℓ x} ∈ 𝓝[{x | 0 ≤ ℓ x} ∩ O] a :=
    Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left
  exact Filter.inter_mem hhalf (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hR)))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.FixedDomainSmooth ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
local instance fixedSmoothFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fixedSmoothSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem contDiffOn_infty_halfspace_of_mixed_tangents
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ ∞ F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hall : ∀ k : ℕ, ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O) := by
    intro k
    induction k with
    | zero => exact hf.contDiffOn
    | succ k ih =>
        intro x hx
        by_cases hx0 : ℓ x = 0
        · have h := contDiffWithinAt_higher_at_boundary k F (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
            ℓ ν hν hO hx.2 hx0 hf ih (ht (k+1)) he hell
          convert h using 1 ; norm_num [Nat.succ_eq_add_one, add_assoc]
        · have hpos : 0 < ℓ x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          exact ((hi x hx.2 hpos).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffWithinAt
  rw [contDiffOn_infty]
  intro N
  exact (hall N).of_le (by exact_mod_cast (by omega : N ≤ N+2))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.SmoothLocal ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {m n : ℕ}
local instance smoothLocalFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
local instance smoothLocalFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
local instance smoothLocalSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
local instance smoothLocalSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
theorem mooreChartMatrix_background_of_local_inverse
    {ψ B : (CoordinateSpace n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hB : ContDiffAt ℝ 2 B (G x))
    (hG : ContDiffAt ℝ 2 G x) (hP : ContDiffAt ℝ 2 P (G x))
    (hPG : P (G x) = x) (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    mooreChartMatrix (fderiv ℝ (fderiv ℝ B) (G x))
      (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (fun z ↦ ψ (G z) - B (G z)) x)
      (fderiv ℝ (fderiv ℝ (fun z ↦ ψ (G z) - B (G z))) x) =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (fun z ↦ ψ (G z) - B (G z)) (P (G x)) := by
    rw [hPG]
    exact (hψ.comp x hG).sub (hB.comp x hG)
  have hm := mooreChartMatrix_eq_quaternionHessian hB hf hP
  rw [hPG] at hm
  refine hm.trans (quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots ?_)
  filter_upwards [hGP] with y hy
  simp only [hy,id_eq]
  ring
theorem contDiffOn_infty_moore_halfpatch
    (Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hF := contDiff_mooreChartResidual hBg hJ hT hl
  apply contDiffOn_infty_halfspace_of_mixed_tangents
    (mooreChartResidual Bg J T load) hF ℓ ν hν hO hf hi ht
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (mooreChartResidual_normal_pos (nonlinearTwoJet f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by simp) _)).ne'
theorem contDiffOn_infty_moore_chart
    {ψ B : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ ψ (G x))
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N
        (fun t : ℓ.ker ↦ ψ (G (z+(t:(EuclideanSpace ℝ (Fin m))))) - B (G (z+(t:(EuclideanSpace ℝ (Fin m)))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ O) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ψ (G z) - B (G z)
  let Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (G x)
  let J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hBg : ContDiff ℝ ∞ Bg :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hJ : ContDiff ℝ ∞ J := (hP.fderiv_right (m := ∞) (by simp)).comp hG
  have hT : ContDiff ℝ ∞ T :=
    ((hP.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ O)) :
      mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x) = quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x) :=
    mooreChartMatrix_background_of_local_inverse hψ.contDiffAt
      (hB.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hP.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hPG x hx).eq_of_nhds (hGP x hx)
  have hf : ContDiff ℝ 2 f :=
    (hψ.comp (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).sub ((hB.comp hG).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  have hs : ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
    apply contDiffOn_infty_moore_halfpatch Bg J T (load ∘ G) hBg hJ hT (hl.comp hG)
      ℓ ν hν hO hf
    · intro x hx hp
      exact ((hi x hx hp).comp x hG.contDiffAt).sub (hB.comp hG).contDiffAt
    · exact ht
    · intro x hx
      exact fderiv_left_inverse_surjective (hG.differentiable (by simp) x)
        (hP.differentiable (by simp) (G x)) (hPG x hx)
    · intro x hx
      rw [hm x hx]
      exact hpos x hx
    · intro x hx
      rw [hm x hx]
      exact he x hx
  have heq : (ψ ∘ G) = fun z ↦ f z + B (G z) := by
    funext z
    simp [f]
  rw [heq]
  exact hs.add (hB.comp hG).contDiffOn
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.CompactDeformation ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace Z] [CompleteSpace E] in
theorem fderiv_slice_right {h : Z × E → E} (hh : Differentiable ℝ h) (t : Z) (x : E) :
    fderiv ℝ (fun y ↦ h (t, y)) x =
      (fderiv ℝ h (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hh (t, x)).hasFDerivAt.comp x hi).fderiv
omit [CompleteSpace Z] [CompleteSpace E] in
theorem eventually_uniform_fderiv_small
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Z), ∀ x, ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < ε := by
  let D : Z × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ Z E)
  have hD : Continuous D :=
    (hh.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice (t : Z) (x : E) : fderiv ℝ (fun y ↦ h (t, y)) x = D (t, x) :=
    ParameterDeformation.fderiv_slice_right (hh.differentiable (by simp)) t x
  have hDzero (x : E) : D (0, x) = 0 := by
    rw [← hslice]
    have he : (fun y ↦ h (0, y)) = fun _ ↦ (0 : E) := funext hzero
    rw [he]
    exact (hasFDerivAt_const (0 : E) x).fderiv
  have hk : ∀ᶠ t in 𝓝 (0 : Z), ∀ x ∈ K, ‖D (t, x)‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hD.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hDzero] using hε)
  filter_upwards [hk] with t ht x
  by_cases hx : x ∈ K
  · simpa only [hslice] using ht x hx
  · have he : (fun y ↦ h (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hs t y hy
    rw [he.fderiv_eq, (hasFDerivAt_const (0 : E) x).fderiv, norm_zero]
    exact hε
theorem exists_smooth_compact_deformation_inverse [Nontrivial E]
    {h : Z × E → E} (hh : ContDiff ℝ ∞ h) {K : Set E} (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ x + h (t, x))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (fun x ↦ x + h (p.1, x)) p.2)
        {p | ‖p.1‖ < d} := by
  let ε : ℝ := 1
  have hε : 0 < ε := one_pos
  let c : NNReal := ⟨min (1/2) ε, lt_min (by norm_num) hε |>.le⟩
  have hc : 0 < (c : ℝ) := lt_min (by norm_num) hε
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (ParameterDeformation.eventually_uniform_fderiv_small hh hK hs hzero hc)
  have hsmall (t : Z) (ht : ‖t‖ < d) (x : E) :
      ‖fderiv ℝ (fun y ↦ h (t, y)) x‖ < (c : ℝ) := by
    apply hb
    simpa only [mem_ball, dist_zero_right] using ht
  have hbij (t : Z) (ht : ‖t‖ < d) : Function.Bijective (fun x ↦ x + h (t, x)) := by
    have hl : LipschitzWith c (fun x ↦ h (t, x)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le
        ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      intro x
      exact (hsmall t ht x).le
    have hc1 : c < 1 := by
      change min (1/2 : ℝ) ε < 1
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨H, hH⟩ := exists_homeomorph_of_lipschitz_displacement _ hl hc1
    have he : (fun x ↦ x + h (t, x)) = H := funext (fun x ↦ (hH x).symm)
    rw [he]
    exact H.bijective
  refine ⟨d, hd, hbij, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametric_invFun (fun p : Z × E ↦ p.2 + h p) (by simp)
  · have hopen : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hp] with t ht
    exact hbij t ht
  · exact (contDiff_snd.add hh).contDiffAt
  · let x := Function.invFun (fun x ↦ x + h (p.1, x)) p.2
    change (fderiv ℝ (fun y ↦ y + h (p.1, y)) x).IsInvertible
    have hsmooth : Differentiable ℝ (fun y ↦ h (p.1, y)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hder : fderiv ℝ (fun y ↦ y + h (p.1, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (p.1, y)) x :=
      ((hasFDerivAt_id x).add (hsmooth x).hasFDerivAt).fderiv
    rw [hder]
    have hnorm : ‖-fderiv ℝ (fun y ↦ h (p.1, y)) x‖ < 1 := by
      rw [norm_neg]
      exact (hsmall p.1 hp _).trans_le (min_le_right _ _)
    let u : (E →L[ℝ] E)ˣ := Units.oneSub (-fderiv ℝ (fun y ↦ h (p.1, y)) x) hnorm
    refine ⟨ContinuousLinearEquiv.equivOfInverse u.val u.inv
      (fun y => congrArg (fun f : E →L[ℝ] E => f y) u.inv_val)
      (fun y => congrArg (fun f : E →L[ℝ] E => f y) u.val_inv), ?_⟩
    ext y
    simp [u, sub_neg_eq_add]
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.PeriodizationSmooth ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
omit [NormedSpace ℝ E] in
theorem locallyFinite_compact_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) :
    LocallyFinite (fun z : T ↦ {x | x + L z ∈ K}) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) hy
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith
theorem contDiffAt_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : Z × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := ParameterDeformation.locallyFinite_compact_translates L hL hK p.2
  have heq : (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : Z × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq
theorem contDiffOn_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set Z} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)
theorem contDiff_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p (fun _ ↦ hh.contDiffAt)
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.PeriodicInverse ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [AddCommGroup T]
theorem exists_smooth_periodic_deformation_inverse
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (h : Z × E → E) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) (hzero : ∀ x, h (0, x) = 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x)))) ∧
      ContDiffOn ℝ ∞
        (fun p : Z × E ↦ Function.invFun (periodicPerturbation L (fun x ↦ h (p.1, x))) p.2)
        {p | ‖p.1‖ < d} := by
  classical
  obtain ⟨d, hd, hbij, hInv⟩ := ParameterDeformation.exists_smooth_compact_deformation_inverse hh hK hs hzero
  let g : Z × E → E := fun p ↦
    if ‖p.1‖ < d then Function.invFun (fun x ↦ x + h (p.1, x)) p.2 - p.2 else 0
  have hfg (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + g (t, x)) + h (t, x + g (t, x)) = x := by
    have he := Function.invFun_eq ((hbij t ht).surjective x)
    simpa only [g, if_pos ht, add_sub_cancel] using he
  have hgf (t : Z) (ht : ‖t‖ < d) (x : E) :
      (x + h (t, x)) + g (t, x + h (t, x)) = x := by
    apply (hbij t ht).injective
    exact hfg t ht (x + h (t, x))
  have gs : ∀ t x, x ∉ K → g (t, x) = 0 := by
    intro t x hx
    by_cases ht : ‖t‖ < d
    · have he : x + g (t, x) = x := by
        apply (hbij t ht).injective
        dsimp only
        rw [hfg t ht, hs t x hx, add_zero]
      exact (add_eq_left.mp he)
    · simp [g, ht]
  have hI : IsOpen {t : Z | ‖t‖ < d} := isOpen_lt continuous_norm continuous_const
  have hg : ContDiffOn ℝ ∞ g {p | ‖p.1‖ < d} := by
    apply (hInv.sub contDiffOn_snd).congr
    intro p hp
    change ‖p.1‖ < d at hp
    simp [g, hp]
  have hperbij (t : Z) (ht : ‖t‖ < d) :
      Function.Bijective (periodicPerturbation L (fun x ↦ h (t, x))) :=
    periodicPerturbation_bijective L _ _ (hs t) (gs t) hdis (hgf t ht) (hfg t ht)
  refine ⟨d, hd, hperbij, ?_⟩
  have hpG : ContDiffOn ℝ ∞
      (fun p : Z × E ↦ periodicPerturbation L (fun x ↦ g (p.1, x)) p.2)
      {p | ‖p.1‖ < d} := by
    exact contDiffOn_snd.add (ParameterDeformation.contDiffOn_parametricPeriodization L hL hK g gs hI hg)
  apply hpG.congr
  intro p hp
  apply (hperbij p.1 hp).injective
  rw [Function.invFun_eq ((hperbij p.1 hp).surjective p.2)]
  exact (periodicPerturbation_leftInverse L _ _ (gs p.1) (hs p.1) hdis (hfg p.1 hp) p.2).symm
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.ChartShift ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Elliptic
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
theorem exists_periodic_chart_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : E) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] E) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × E ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : E))]
        (fun p ↦ G (p.2 + A p.1))) := by
  classical
  obtain ⟨hPa, R₀, hR₀, U, hU, haU, hRU, hGP, hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨gap, hgap, hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min R₀ (gap/4)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hRg : 2 * R < gap := by
    have : R ≤ gap/4 := min_le_right _ _
    linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  obtain ⟨ρ, η, hρ, hη, hηc, hρoff, hηW, hplateau, hρone, hηone⟩ :=
    exists_nested_chart_cutoffs hG.continuous hG0 hR
  have hρU : Function.support ρ ⊆ U := by
    intro x hx
    have hdist : dist x a < R := by
      by_contra hn
      exact hx (hρoff x (le_of_not_gt hn))
    exact hRU (hdist.le.trans hRR)
  let h : Z × E → E := fun p ↦ chartShiftDisplacement G P ρ η (A p.1) 1 p.2
  have hh : ContDiff ℝ ∞ h := by
    simp only [h, chartShiftDisplacement, cutoffShift, one_mul]
    fun_prop
  have hs : ∀ t x, x ∉ K → h (t, x) = 0 := by
    intro t x hx
    exact chartShiftDisplacement_eq_zero G P ρ η (A t) 1
      (hρoff x (le_of_not_ge hx))
  have hz : ∀ x, h (0, x) = 0 := by
    intro x
    simp only [h, chartShiftDisplacement, cutoffShift, map_zero, smul_zero,
      add_zero, sub_self]
  obtain ⟨d₀, hd₀, hb, hInv⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let s : Z × E → E := fun p ↦ η p.2 • A p.1
  have hsmooth : ContDiff ℝ ∞ s :=
    (hη.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hsoff : ∀ t x, x ∉ tsupport η → s (t, x) = 0 := by
    intro t x hx
    simp only [s, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hszero : ∀ x, s (0, x) = 0 := by
    intro x
    simp only [s, map_zero, smul_zero]
  obtain ⟨d₁, hd₁, hsb, _⟩ :=
    ParameterDeformation.exists_smooth_compact_deformation_inverse hsmooth hηc hsoff hszero
  let d : ℝ := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1, x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  refine ⟨Φ, d, hd, hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change x + (∑' z, h (0, x + L z)) = x
    simp only [hz, tsum_zero, add_zero]
  · intro t ht
    exact hb t (ht.trans_le (min_le_left _ _))
  · apply hInv.mono
    intro p hp
    change ‖p.1‖ < d₀
    exact (show ‖p.1‖ < d from hp).trans_le (min_le_left _ _)
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    apply periodicPerturbation_preserves_level L _ r (hs t) hdis hrp
    intro y
    apply chartShiftDisplacement_preserves_level G P ρ η r (A t) 1 hρU hηW hPU hGP
    · intro z hz hne
      rw [← hGP z hz]
      exact hplateau (P z) hne
    · change Function.Injective (fun x ↦ x + (1 * η x) • A t)
      simp only [one_mul]
      exact (hsb t (ht.trans_le (min_le_right _ _))).injective
    · exact hlevel
    · exact hA t
  · have hρG : (fun z ↦ ρ (G z)) =ᶠ[𝓝 (0 : E)] fun _ ↦ 1 := by
      exact hρone.comp_tendsto (by simpa only [hG0] using hG.continuous.tendsto (0 : E))
    have hGK : ∀ᶠ z in 𝓝 (0 : E), G z ∈ K := by
      have hbK : K ∈ 𝓝 a := closedBall_mem_nhds a hR
      exact (show Tendsto G (𝓝 (0 : E)) (𝓝 a) by
        simpa only [hG0] using hG.continuous.tendsto (0 : E)).eventually hbK
    filter_upwards [(continuous_snd.tendsto (0, (0 : E))).eventually hinv,
      (continuous_snd.tendsto (0, (0 : E))).eventually hρG,
      (continuous_snd.tendsto (0, (0 : E))).eventually hηone,
      (continuous_snd.tendsto (0, (0 : E))).eventually hGK] with p hpg hrho heta hgk
    change periodicPerturbation L (fun x ↦ h (p.1, x)) (G p.2) = _
    have he := periodicPerturbation_at L (fun x ↦ h (p.1, x)) (hs p.1) hdis
      (G p.2) 0 (by simpa only [map_zero, add_zero] using hgk)
    simp only [map_zero, add_zero] at he
    rw [he]
    change G p.2 + ρ (G p.2) • (G (cutoffShift η (A p.1) 1 (P (G p.2))) - G (P (G p.2))) = _
    change P (G p.2) = p.2 at hpg
    rw [hrho, one_smul, hpg]
    simp only [cutoffShift, heta, one_mul, one_smul, add_sub_cancel]
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.GermSlices ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
variable {Z E F : Type*} [TopologicalSpace Z] [Zero Z] [TopologicalSpace E]
theorem exists_open_parameter_germ_slices
    {f g : Z × E → F} {x : E} (h : f =ᶠ[𝓝 (0, x)] g) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      (fun t : Z ↦ f (t, y)) =ᶠ[𝓝 0] fun t ↦ g (t, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  refine ⟨O, hO, hxO, ?_⟩
  intro y hy
  filter_upwards [hU] with t ht
  exact hUV ⟨ht, hOV hy⟩
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.FamilyGerms ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem translation_curve_germs
    {Φ : Z × E → E} {G : V → E} {S : Set V} (hGS : MapsTo G S K)
    {ψ B : E → ℝ} {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {a : V} (A : Z →L[ℝ] V)
    (hvalue : ∀ᶠ t in 𝓝 (0 : Z), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (Φ (t,x)) - B (Φ (t,x)))
    (hflow : (fun p : Z × V ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      (fun p ↦ G (p.2 + A p.1))) :
    ∃ O : Set V, IsOpen O ∧ a ∈ O ∧ ∀ z (hz : z ∈ S ∩ O),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
        fun t ↦ ψ (G (z + A t)) - B (G (z + A t)) := by
  obtain ⟨O,hO,ha,hgerm⟩ := ParameterDeformation.exists_open_parameter_germ_slices hflow
  refine ⟨O,hO,ha,?_⟩
  intro z hz
  filter_upwards [hvalue,hgerm z hz.2] with t ht htz
  rw [ht ⟨G z,hGS hz.1⟩]
  change ψ (Φ (t,G z)) - B (Φ (t,G z)) = _
  rw [htz]
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.ChartIsometry ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {X E T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
theorem exists_periodic_chart_shift_isometry
    (e : X ≃ₗᵢ[ℝ] E) (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hrp : ∀ x z, r (x + L z) = r x)
    {G : X → E} {P : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t, x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1, x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t, x + L z) = Φ (t, x) + L z) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, r (Φ (t, x)) = r x) ∧
      ((fun p : Z × X ↦ Φ (p.1, G p.2)) =ᶠ[𝓝 (0, (0 : X))]
        (fun p ↦ G (p.2 + A p.1))) := by
  let G' : E → E := G ∘ e.symm
  let P' : E → E := e ∘ P
  let ℓ' : E →L[ℝ] ℝ := ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG' : ContDiff ℝ ∞ G' := hG.comp e.symm.toContinuousLinearEquiv.contDiff
  have hP' : ContDiff ℝ ∞ P' := e.toContinuousLinearEquiv.contDiff.comp hP
  have hzero : G' 0 = a := by simpa [G'] using hG0
  have hinv' : (fun z ↦ P' (G' z)) =ᶠ[𝓝 (0 : E)] id := by
    have ht : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto (0 : E)
    filter_upwards [ht.eventually hinv] with z hz
    change e (P (G (e.symm z))) = z
    change P (G (e.symm z)) = e.symm z at hz
    rw [hz,e.apply_symm_apply]
  have hlevel' (z : E) (hz : z ∈ ball (0 : E) 1) : r (G' z) = c + ℓ' z := by
    apply hlevel
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hz
  let A' : Z →L[ℝ] E := e.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  have hA' : ∀ t, ℓ' (A' t) = 0 := by
    intro t
    simpa [ℓ', A'] using hA t
  obtain ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,hgerm⟩ :=
    ParameterDeformation.exists_periodic_chart_shift L hLi hL r hrp hG' hP' hzero hinv' ℓ' c hlevel' A' hA'
  refine ⟨Φ,d,hd,hΦ,hΦ0,hbij,hi,hper,hlev,?_⟩
  have ht : Tendsto (fun p : Z × X ↦ (p.1,e p.2))
      (𝓝 (0,(0 : X))) (𝓝 (0,(0 : E))) := by
    simpa only [Function.comp_apply,map_zero] using
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).tendsto ((0 : Z),(0 : X))
  filter_upwards [ht.eventually hgerm] with p hp
  simpa only [G',A',ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,Function.comp_apply,e.symm_apply_apply,map_add] using hp
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.InteriorDeformation ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
open OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [AddCommGroup T]
omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem mem_iff_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) (x : E) : F x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (by simpa only [hoff x hn] using hx)
  · intro hx
    exact mapsTo_of_injective_eq_self_off hi hoff hx
theorem exists_periodic_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (S : Set E) (hS : IsOpen S) (hSp : ∀ x z, x + L z ∈ S ↔ x ∈ S)
    {a : E} (ha : a ∈ S) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, x ∉ S → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x, Φ (t,x) ∈ S ↔ x ∈ S) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  classical
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨gap,hgap,hgapL⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_positive_period_gap L hLi hL
  let R : ℝ := min (ε/2) (gap/4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRg : 2 * R < gap := by have := min_le_right (ε/2) (gap/4); dsimp [R]; linarith
  let K : Set E := closedBall a R
  have hK : IsCompact K := isCompact_closedBall a R
  have hKS : K ⊆ S := by
    intro x hx
    exact hεS (lt_of_le_of_lt hx hRε)
  have hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w :=
    disjoint_period_translates_of_radius L hgapL hRg a
  let b : ContDiffBump a := ⟨R/2,R,by positivity,by linarith⟩
  let h : Z × E → E := fun p ↦ b p.2 • A p.1
  have hh : ContDiff ℝ ∞ h := (b.contDiff.comp contDiff_snd).smul (A.contDiff.comp contDiff_fst)
  have hs (t : Z) (x : E) (hx : x ∉ K) : h (t,x) = 0 := by
    have hxb : b x = 0 := b.zero_of_le_dist (le_of_not_ge hx)
    simp only [h,hxb,zero_smul]
  have hz (x : E) : h (0,x) = 0 := by simp [h]
  obtain ⟨d,hd,hbij,hi⟩ := ParameterDeformation.exists_smooth_periodic_deformation_inverse L hL hK hdis h hh hs hz
  let Φ : Z × E → E := fun p ↦ periodicPerturbation L (fun x ↦ h (p.1,x)) p.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.add (ParameterDeformation.contDiff_parametricPeriodization L hL hK h hs hh)
  have hoff (t : Z) (x : E) (hx : x ∉ S) : Φ (t,x) = x := by
    apply periodicPerturbation_eq_self L _ (hs t) x
    intro z hz
    exact hx ((hSp x z).mp (hKS hz))
  refine ⟨Φ,d,hd,hΦ,?_,hbij,hi,?_,hoff,?_,?_⟩
  · intro x
    change x + (∑' z, h (0,x + L z)) = x
    simp only [hz,tsum_zero,add_zero]
  · intro t x z
    exact periodicPerturbation_add L _ z x
  · intro t ht x
    exact ParameterDeformation.mem_iff_of_injective_eq_self_off (hbij t ht).injective (hoff t) x
  · have hb : closedBall a (R/2) ∈ 𝓝 a := closedBall_mem_nhds a (by positivity)
    filter_upwards [(continuous_snd.tendsto ((0 : Z),a)).eventually hb] with p hp
    have hpK : p.2 ∈ K := le_trans hp (by linarith)
    have he := periodicPerturbation_at L (fun x ↦ h (p.1,x)) (hs p.1) hdis p.2 0
      (by simpa only [map_zero,add_zero] using hpK)
    change periodicPerturbation L (fun x ↦ h (p.1,x)) p.2 = _
    rw [he]
    simp only [map_zero,add_zero,h,b.one_of_mem_closedBall hp,one_smul]
theorem exists_periodic_sublevel_interior_shift
    (L : T →+ E) (hLi : Function.Injective L)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    (r : E → ℝ) (hr : Continuous r) (hrp : ∀ x z, r (x + L z) = r x)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ Φ : Z × E → E, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (0,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → Function.Bijective (fun x ↦ Φ (t,x))) ∧
      ContDiffOn ℝ ∞ (fun p : Z × E ↦ Function.invFun (fun x ↦ Φ (p.1,x)) p.2)
        {p | ‖p.1‖ < d} ∧
      (∀ t x z, Φ (t,x + L z) = Φ (t,x) + L z) ∧
      (∀ t x, 0 ≤ r x → Φ (t,x) = x) ∧
      (∀ t : Z, ‖t‖ < d → ∀ x,
        (r (Φ (t,x)) < 0 ↔ r x < 0) ∧ (r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)) ∧
      ((fun p : Z × E ↦ Φ p) =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_interior_shift L hLi hL {x | r x < 0}
      (isOpen_lt hr continuous_const) (by intro x z; simp only [Set.mem_ofPred_eq,hrp x z]) ha A
  refine ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,?_,?_,hgerm⟩
  · intro t x hx
    exact hoff t x (not_lt.mpr hx)
  · intro t ht x
    have hlt : r (Φ (t,x)) < 0 ↔ r x < 0 := hdom t ht x
    refine ⟨hlt,?_⟩
    by_cases hx : r x < 0
    · exact ⟨fun _ ↦ hx.le,fun _ ↦ (hlt.mpr hx).le⟩
    · rw [hoff t x hx]
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.InverseJets ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem fderiv_slice_right_at {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv
theorem contDiffOn_slice_fderiv {f : Z × E → F} {I : Set Z}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : Z × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact ParameterDeformation.fderiv_slice_right_at ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))
public def inverseFamily (Φ : Z × E → E) (t : Z) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x
public def inverseJacobian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E :=
  fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1) (Φ p)
public def inverseHessian (Φ : Z × E → E) (p : Z × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ p.1)) (Φ p)
theorem contDiffOn_inverseJacobian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseJacobian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)
theorem contDiffOn_inverseHessian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseHessian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI (ParameterDeformation.contDiffOn_slice_fderiv hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_equivariant {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseFamily Φ t (x + v) = ParameterDeformation.inverseFamily Φ t x + v := by
  apply hb.injective
  change Φ (t, ParameterDeformation.inverseFamily Φ t (x + v)) = Φ (t, ParameterDeformation.inverseFamily Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm
theorem fderiv_equivariant {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseJacobian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseJacobian Φ (t, x + v) = ParameterDeformation.inverseJacobian Φ (t, x) := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) _
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseHessian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseHessian Φ (t, x + v) = ParameterDeformation.inverseHessian Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply ParameterDeformation.fderiv_equivariant v 0
  intro y
  rw [add_zero]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) y
omit [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    ParameterDeformation.inverseFamily Φ 0 = id := by
  funext x
  change ParameterDeformation.inverseFamily Φ 0 x = x
  have he : Φ (0, ParameterDeformation.inverseFamily Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (ParameterDeformation.inverseFamily Φ 0 x)).symm.trans he
omit [NormedSpace ℝ Z] in
theorem inverseJacobian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseJacobian Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ 0) (Φ (0, x)) = _
  rw [ParameterDeformation.inverseFamily_zero hzero, fderiv_id]
omit [NormedSpace ℝ Z] in
theorem inverseHessian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseHessian Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ 0)) (Φ (0, x)) = 0
  rw [ParameterDeformation.inverseFamily_zero hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_preserves_level {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (r : E → ℝ)
    (hr : ∀ x, r (Φ (t, x)) = r x) (x : E) :
    r (ParameterDeformation.inverseFamily Φ t x) = r x := by
  have he := Function.invFun_eq (hb.surjective x)
  calc
    r (ParameterDeformation.inverseFamily Φ t x) = r (Φ (t, ParameterDeformation.inverseFamily Φ t x)) := (hr _).symm
    _ = r x := congrArg r he
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.GeometricFamilies ===
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
namespace ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance geometricCurvesFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance geometricCurvesHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
local instance geometricCurvesHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
public structure PeriodicDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) where
  map : Z × E → E
  radius : ℝ
  radius_pos : 0 < radius
  smooth : ContDiff ℝ ∞ map
  at_zero : ∀ x, map (0,x) = x
  bijective : ∀ t : Z, ‖t‖ < radius → Function.Bijective (fun x ↦ map (t,x))
  inverse_smooth : ContDiffOn ℝ ∞
    (fun p : Z × E ↦ ParameterDeformation.inverseFamily map p.1 p.2) {p | ‖p.1‖ < radius}
  equivariant : ∀ t (l : Submodule.span ℤ (Set.range b)) x,
    map (t,x+e.symm ((l:P),0)) = map (t,x)+e.symm ((l:P),0)
  open_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) < 0 ↔ r x < 0
  closed_domain : ∀ t : Z, ‖t‖ < radius → ∀ x, r (map (t,x)) ≤ 0 ↔ r x ≤ 0
public def HasGeometricSolutionFamilies
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r ψ B : E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
    ∃ U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) x = ψ (D.map (t,x)) - B (D.map (t,x))
omit [Fintype ι] in
theorem latticeShiftHom_injective (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Function.Injective (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun x : E ↦ (e x).1) h
  simpa only [OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply] using he
omit [Fintype ι] in
theorem latticePeriodic_add_shift {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : LatticePeriodic e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z) = f x := by
  have hshift : x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (lattice_translate_eq e x (z : P)).symm
  rw [hshift,hf x z]
section Geometry
variable [FiniteDimensional ℝ E] [Nontrivial E]
theorem exists_interior_periodicDomainDeformation
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) (A : Z →L[ℝ] E) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      D.map =ᶠ[𝓝 (0,a)] (fun p ↦ p.2 + A p.1) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hoff,hdom,hgerm⟩ :=
    ParameterDeformation.exists_periodic_sublevel_interior_shift (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r hr (ParameterDeformation.latticePeriodic_add_shift e b hrp) ha A
  exact ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),
    (fun t ht x ↦ (hdom t ht x).1),(fun t ht x ↦ (hdom t ht x).2)⟩,hgerm⟩
theorem exists_boundary_periodicDomainDeformation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) (hrp : LatticePeriodic e b r)
    {G : X → E} {P' : E → X} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    {a : E} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c + ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0) :
    ∃ D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r,
      (fun p : Z × X ↦ D.map (p.1,G p.2)) =ᶠ[𝓝 (0,(0 : X))]
        (fun p ↦ G (p.2 + A p.1)) := by
  obtain ⟨Φ,d,hd,hΦ,hzero,hbij,hi,hper,hlevel',hgerm⟩ :=
    ParameterDeformation.exists_periodic_chart_shift_isometry j (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b)
      (ParameterDeformation.latticeShiftHom_injective e b) (OAI.Analysis.Calculus.SmoothExtension.finite_latticeShiftHom_norm e b)
      r (ParameterDeformation.latticePeriodic_add_shift e b hrp) hG hP hG0 hinv ℓ c hlevel A hA
  refine ⟨⟨Φ,d,hd,hΦ,hzero,hbij,hi,(fun t l x ↦ hper t x l),?_,?_⟩,hgerm⟩
  · intro t ht x
    rw [hlevel' t ht x]
  · intro t ht x
    rw [hlevel' t ht x]
end Geometry
end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.JetExtraction ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem iteratedFDeriv_clm_family (L : X →L[ℝ] Y) {U : Z → X} {t : Z}
    (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun s ↦ L (U s)) t v =
      L (iteratedFDeriv ℝ N U t v) := by
  exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) Y ↦ A v)
    (L.iteratedFDeriv_comp_left hU (i := N) (WithTop.coe_le_coe.mpr (le_top : (N : ℕ∞) ≤ ⊤)))
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
local instance mixedParamFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance mixedParamFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance mixedParamSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mixedParamSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance mixedParamHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance mixedParamHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem value_iteratedFDeriv_family {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α}
    {t : Z} (hU : ContDiffAt ℝ ∞ U t) (N : ℕ) (v : Fin N → Z)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (iteratedFDeriv ℝ N U t v) x =
      iteratedFDeriv ℝ N (fun s ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) t v := by
  exact (ParameterDeformation.iteratedFDeriv_clm_family (jetValueEvaluation x) hU N v).symm
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem exists_mixed_tangent_jet_of_parameter_family
    {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} (G : V → E) (hG : MapsTo G S {x | r x ≤ 0})
    (f : V → ℝ) (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hG hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ∃ W : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∀ z (hz : z ∈ S),
      OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨G z,hG hz⟩ =
        iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v := by
  refine ⟨iteratedFDeriv ℝ N U 0 v,?_⟩
  intro z hz
  rw [ParameterDeformation.value_iteratedFDeriv_family hU]
  exact congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v)
    (((he z hz).iteratedFDeriv ℝ N).eq_of_nhds)
omit [Nontrivial E] in
theorem mixed_tangent_contDiffOn_of_parameter_family
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {U : Z → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α} (hU : ContDiffAt ℝ ∞ U 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S)
    (hGS : MapsTo G S {x | r x ≤ 0}) {f : V → ℝ} (A : Z →L[ℝ] V)
    (he : ∀ z (hz : z ∈ S),
      (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz⟩) =ᶠ[𝓝 0] fun t ↦ f (z+A t))
    (N : ℕ) (v : Fin N → Z) :
    ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N (fun t : Z ↦ f (z+A t)) 0 v) S := by
  obtain ⟨W,hW⟩ := ParameterDeformation.exists_mixed_tangent_jet_of_parameter_family hU G hGS f A he N v
  exact closed_tangent_contDiffOn_of_jet hr hreg hG hGS W hW
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.Regularity ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance parameterRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularityFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularitySecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularitySecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterRegularityHolderGroup {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
local instance parameterRegularityHolderSpace {Ω K : Set E} (h : Ω ⊆ K) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) h α) := inferInstance
theorem HasGeometricSolutionFamilies.all_mixed_tangent_orders
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B hΩD α)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun z ↦ P' (G z)) =ᶠ[𝓝 (0 : X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ z ∈ ball (0 : X) 1, r (G z) = c+ℓ z)
    (A : Z →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0)
    {S : Set X} (hGS : MapsTo G S {x | r x ≤ 0}) :
    ∃ O : Set X, IsOpen O ∧ (0 : X) ∈ O ∧
      ∀ (N : ℕ) (v : Fin N → Z), ContDiffOn ℝ 2
        (fun z ↦ iteratedFDeriv ℝ N
          (fun t : Z ↦ ψ (G (z+A t))-B (G (z+A t))) 0 v) (S ∩ O) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    hinv ℓ c hlevel A hA
  obtain ⟨U,hU,he⟩ := hc D
  obtain ⟨O,hO,hzero,hgerm⟩ := ParameterDeformation.translation_curve_germs hGS A he hD
  refine ⟨O,hO,hzero,?_⟩
  intro N v
  exact ParameterDeformation.mixed_tangent_contDiffOn_of_parameter_family (S := S ∩ O) (G := G)
    (f := fun z ↦ ψ (G z)-B (G z)) hr hreg hU
    (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn (fun z hz ↦ hGS hz.1) A hgerm N v
theorem HasGeometricSolutionFamilies.contDiffAt_interior
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : E → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := E) e b r ψ B hΩD α)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hB : ContDiff ℝ ∞ B) {a : E} (ha : r a < 0) :
    ContDiffAt ℝ ∞ ψ a := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_interior_periodicDomainDeformation e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,hU,hvalue⟩ := hc D
  have hgerm : (fun t : E ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨a,ha.le⟩) =ᶠ[𝓝 0]
      (fun t ↦ ψ (a+t)-B (a+t)) := by
    have ht : Tendsto (fun t : E ↦ (t,a)) (𝓝 0) (𝓝 (0,a)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hvalue,ht.eventually hD] with t hv hd
    rw [hv ⟨a,ha.le⟩]
    change ψ (D.map (t,a))-B (D.map (t,a)) = _
    rw [hd]
    rfl
  let L : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α →L[ℝ] ℝ := jetValueEvaluation ⟨a,ha.le⟩
  have hs : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)-B (a+t)) 0 :=
    (L.contDiff.contDiffAt.comp 0 hU).congr_of_eventuallyEq hgerm.symm
  have hsum : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) 0 := by
    have hb : ContDiffAt ℝ ∞ (fun t : E ↦ B (a+t)) 0 :=
      hB.contDiffAt.comp 0 (contDiffAt_const.add contDiffAt_id)
    simpa only [sub_add_cancel] using hs.add hb
  have hsuma : ContDiffAt ℝ ∞ (fun t : E ↦ ψ (a+t)) (a-a) := by
    simpa only [sub_self] using hsum
  have ht : ContDiffAt ℝ ∞ (fun x : E ↦ x-a) a := contDiffAt_id.sub contDiffAt_const
  convert hsuma.comp a (f := fun x : E ↦ x-a) ht using 1
  ext x
  congr 1
  simp only [← add_sub_assoc, add_sub_cancel_left]
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.MooreChart ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {m n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem HasGeometricSolutionFamilies.exists_smooth_chart_representative
    [Nontrivial (CoordinateSpace n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (CoordinateSpace n 4))
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := ℓ.ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hcpos : 0 < c)
    (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨O,hO,hzeroO,ht⟩ := hc.all_mixed_tangent_orders hr hrp hreg
    j G P' hG hP (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz)
    ℓ.ker.subtypeL (by
      intro t
      change (-c) * ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0
      rw [show ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0 from t.property,mul_zero]) hGS
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO 0 hzeroO
  let R₀ := min R ε
  have hR₀ : 0 < R₀ := lt_min hR hε
  have hsmall : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R :=
    fun x hx ↦ ⟨hx.1,ball_subset_ball (min_le_left _ _) hx.2⟩
  have hsmallO : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆
      ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O :=
    fun x hx ↦ ⟨hsmall hx,hεO (ball_subset_ball (min_le_right _ _) hx.2)⟩
  have hs : ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ ball 0 R₀) := by
    apply contDiffOn_infty_moore_chart hψ hB G P' hG hP load hl ℓ ν hν isOpen_ball
      (fun x hx ↦ hPG x (hsmall hx)) (fun x hx ↦ hGP x (hsmall hx))
    · intro x hx hp
      apply hi (G x)
      rw [hlevel x (ball_subset_ball ((min_le_left _ _).trans hR1) hx)]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hcpos) hp
    · intro N v
      exact (ht N v).mono hsmallO
    · exact fun x hx ↦ hpos x (hsmall hx)
    · exact fun x hx ↦ he x (hsmall hx)
  obtain ⟨g,hg,hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_smooth_extension_of_halfball
    ℓ ν hν (ψ ∘ G) R₀ hR₀ (by simpa only [inter_comm] using hs)
  refine ⟨R₀/8,by positivity,?_,g,hg,?_⟩
  · have hle : R₀ ≤ R := min_le_left _ _
    linarith
  · intro x hx
    exact hgeq ⟨closedBall_subset_ball (by linarith : R₀/8 < R₀/4) hx.2,hx.1⟩
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.BoundaryPoint ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_boundary_representative_of_parameter_families
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ∀ k : Fin (n*4), ParameterDeformation.HasGeometricSolutionFamilies
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = load x)
    {a : (CoordinateSpace n 4)} (ha : r a = 0) :
    ∃ O : Set (CoordinateSpace n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ O, r x ≤ 0 → g x = ψ x := by
  let j : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (CoordinateSpace n 4) := (flattenFourSlots n).symm
  let r' : (EuclideanSpace ℝ (Fin (n*4))) → ℝ := r ∘ j
  let a' : (EuclideanSpace ℝ (Fin (n*4))) := j.symm a
  let k : Fin (n*4) := ⟨0,by omega⟩
  have hr' : ContDiff ℝ ∞ r' := hr.comp j.toContinuousLinearEquiv.contDiff
  have ha' : r' a' = 0 := by simpa [r',a'] using ha
  have hreg' := regular_level_comp_equiv j.toContinuousLinearEquiv
    (hr.differentiable (by simp)) hreg
  obtain ⟨c,C,G₀,P₀,hcpos,hC,hG₀,hP₀,hGzero,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_smooth_bounded_coordinate_chart k hr' a' (hreg' a' ha') isOpen_univ (mem_univ a')
  have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
  obtain ⟨hPa,RV,hRV,W,hW,haW,hballW,hGP₀,hPW⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hGzero hinv (show (0 : ℝ) < 1 by norm_num)
  have hpre : IsOpen (G₀ ⁻¹' W) := hW.preimage hG₀.continuous
  have hzero : (0 : (EuclideanSpace ℝ (Fin (n*4)))) ∈ G₀ ⁻¹' W := by simpa only [mem_preimage,hGzero] using haW
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let R : ℝ := min 1 ε
  have hR : 0 < R := lt_min zero_lt_one hε
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRε : R ≤ ε := min_le_right _ _
  let G : (EuclideanSpace ℝ (Fin (n*4))) → (CoordinateSpace n 4) := j ∘ G₀
  let P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin (n*4))) := P₀ ∘ j.symm
  have hG : ContDiff ℝ ∞ G := j.toContinuousLinearEquiv.contDiff.comp hG₀
  have hP : ContDiff ℝ ∞ P' := hP₀.comp j.symm.toContinuousLinearEquiv.contDiff
  have hG0 : G 0 = a := by simp [G,hGzero,a']
  have hlevel (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ball 0 1) : r (G z) = -c * z k := by
    have hb : z ∈ closedBall 0 2 := ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have hh := (hchart z hb).2.2.1
    simpa only [ha',sub_zero,r',G,Function.comp_apply] using hh
  have hside (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) : r (G z) ≤ 0 := by
    rw [hlevel z (ball_subset_ball hR1 hz.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hz.1
  have hPG (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ P' (G y)) =ᶠ[𝓝 z] id := by
    have hb : z ∈ closedBall 0 2 :=
      ball_subset_closedBall (ball_subset_ball (hR1.trans (by norm_num)) hz.2)
    simpa only [G,P',Function.comp_apply,j.symm_apply_apply] using (hchart z hb).2.1
  have hGP (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ G (P' y)) =ᶠ[𝓝 (G z)] id := by
    have hzW : G₀ z ∈ W := hεW (ball_subset_ball hRε hz.2)
    have hw : G z ∈ j.symm ⁻¹' W := by simpa [G] using hzW
    filter_upwards [(hW.preimage j.symm.continuous).mem_nhds hw] with y hy
    change j (G₀ (P₀ (j.symm y))) = y
    rw [hGP₀ _ hy,j.apply_symm_apply]
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := (hc k).exists_smooth_chart_representative j
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hi
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hreg hψ hB G P' hG hP load hl hR hR1
    hside hPG hGP c hcpos hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp hP,?_⟩
  intro x hx hxr
  have hGPx : G (P' x) = x := by
    change j (G₀ (P₀ (j.symm x))) = x
    rw [hGP₀ _ hx.1,j.apply_symm_apply]
  have hPx1 : P' x ∈ ball 0 1 := ball_subset_ball (hρR.trans hR1) hx.2
  have hsign : 0 ≤ (P' x) k := by
    have hh := hlevel (P' x) hPx1
    rw [hGPx] at hh
    nlinarith
  exact (hgeq ⟨hsign,ball_subset_closedBall hx.2⟩).trans (congrArg ψ hGPx)
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.ExtensionInfinityLocal ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_smooth_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ ∞ g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Infinity ===
section
open Set Filter Module
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Variational
section Periodic
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem contDiff_discretePeriodization_infty (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Variational.discretePeriodization L φ) := by
  rw [contDiff_infty]
  intro q
  exact contDiff_discretePeriodization_order L hL (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc
theorem exists_smooth_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hg : ContDiff ℝ ∞ g) (hgu : ∀ x ∈ K, g x = u x)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∀ x ∈ K, ∃ z, ρ (x + L z) = 1) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x z, f (x + L z) = f x) ∧ ∀ x ∈ K, f x = u x := by
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ ∞ D := contDiff_discretePeriodization_infty L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B :=
    contDiff_discretePeriodization_infty L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    (contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑' z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]
theorem exists_smooth_periodic_extension_of_local_on [FiniteDimensional ℝ E]
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀ x ∈ K, ∀ z, x + L z ∈ K)
    (hcover : ∀ x ∈ K, ∃ z, x + L z ∈ C)
    (u : E → ℝ) (huper : ∀ x ∈ K, ∀ z, u (x + L z) = u x)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x z, g (x + L z) = g x) ∧ ∀ x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_smooth_extension_of_local_on hK u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_smooth_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    hρ hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
end Periodic
section Lattice
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_latticePeriodic_smooth_extension_of_local_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (hrep : ∀ x ∈ K, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ C)
    (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ K ∩ U, g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧ ∀ x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hcover : ∀ x ∈ K, ∃ z, x + latticeShiftHom e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := exists_smooth_periodic_extension_of_local_on
    (latticeShiftHom e b) (finite_latticeShiftHom_norm e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z
theorem exists_latticePeriodic_smooth_sublevel_extension_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀ x, r x ≤ 0 → ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, r y ≤ 0 → g y = u y) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = u x := by
  apply exists_latticePeriodic_smooth_extension_of_local_on e b
    (isClosed_le hr continuous_const) (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx) u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
end Lattice
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.RegularityInfinity ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_periodic_representative_of_local_regularities
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : E → ℝ) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_smooth_sublevel_extension_on
    e b hC hr hrp hbounded f hfp
  intro x hx
  by_cases hi : r x < 0
  · refine ⟨{x | r x < 0},isOpen_lt hr continuous_const,hi,f,?_,?_⟩
    · intro y hy
      exact (hint y hy).contDiffWithinAt
    · intro y hy hyr
      rfl
  · exact hbd x (le_antisymm hx (le_of_not_gt hi))
theorem exists_smooth_periodic_representative_with_jets
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hfp : LatticePeriodic e b f)
    (hint : ∀ x, r x < 0 → ContDiffAt ℝ ∞ f x)
    (hbd : ∀ a, r a = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, r x ≤ 0 → g x = f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ f x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x) := by
  obtain ⟨g,hg,hgp,hge⟩ := exists_smooth_periodic_representative_of_local_regularities
    e b hC hr.continuous hrp hbounded f hfp hint hbd
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r hr hreg]
  have hjet := first_second_eqOn_of_eqOn_dense_interior
    (isOpen_lt hr.continuous continuous_const)
    (show {x | r x < 0} ⊆ {x | r x ≤ 0} by
      intro x hx
      change r x < 0 at hx
      change r x ≤ 0
      exact hx.le)
    hclosure (hg.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hf (fun x hx => hge x hx)
  exact ⟨g,hg,hgp,hge,fun x hx => hjet.1 hx,fun x hx => hjet.2 hx⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.Global ===
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_periodic_representative_of_parameter_families
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hci : ParameterDeformation.HasGeometricSolutionFamilies (Z := (CoordinateSpace n 4)) e b r ψ B hΩD α)
    (hct : ∀ k : Fin (n*4), ParameterDeformation.HasGeometricSolutionFamilies
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = load x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  have hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x :=
    fun x hx ↦ hci.contDiffAt_interior hr.continuous hrp hB hx
  apply exists_smooth_periodic_representative_with_jets e b hK (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hrp hbounded hreg ψ hψ hψp hi
  intro a ha
  obtain ⟨O,hO,haO,g,hg,heq⟩ := ParameterDeformation.exists_smooth_boundary_representative_of_parameter_families
    hn hct hi hr hrp hreg hψ hB load hl hpos he ha
  exact ⟨O,hO,haO,g,hg.contDiffOn,heq⟩
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.MooreOperator ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterOpDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterOpEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterOpEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterOpMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterOpMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
public def ParameterJetFields.mooreOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α :=
  transformedBackgroundMooreField hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (J.first p.2) (J.second p.2) - C.source p.1
omit [Fintype ι] in
theorem ParameterJetFields.contDiffOn_mooreOperator
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.mooreOperator J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.source p.1) {p | p.1 ∈ U} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  exact (contDiffOn_transformedBackgroundMooreField hα hB₀ hJ hT hp hB).sub hF
theorem ParameterJetFields.mooreOperator_periodic
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z,v) ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder e b := by
  have hmain := transformedBackgroundMooreField_periodic e b hr hα
    (C.background z) (C.jacobian z) (C.curvature z) (J.first v) (J.second v)
    (C.background_periodic z hz) (C.jacobian_periodic z hz)
    (C.curvature_periodic z hz) (J.first_periodic v) (J.second_periodic v)
  exact (OAI.Analysis.Normed.Function.Holder.latticeHolder e b).sub_mem hmain (C.source_periodic z hz)
public def ParameterJetFields.periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b := by
  classical
  exact if hz : p.1 ∈ U then
    ⟨C.mooreOperator J hα p,C.mooreOperator_periodic J hr hα hz p.2⟩ else 0
theorem ParameterJetFields.coe_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hp : p.1 ∈ U) :
    (C.periodicOperator J hr hα p).val = C.mooreOperator J hα p := by
  simp only [ParameterJetFields.periodicOperator,dif_pos hp]
theorem ParameterJetFields.contDiffOn_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (hU : IsOpen U) : ContDiffOn ℝ ∞ (C.periodicOperator J hr hα) {p | p.1 ∈ U} := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiffOn_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeₗᵢ (hU.preimage continuous_fst)
  exact (C.contDiffOn_mooreOperator J hα).congr
    (fun p hp => C.coe_periodicOperator J hr hα p hp)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.Hessian ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterHessianDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterHessianEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterHessianEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterHessianMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterHessianMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
public def ParameterJetFields.hessianField (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (C.background p.1 + transformedHessianField hα (C.jacobian p.1)
      (C.curvature p.1) (J.first p.2) (J.second p.2))
omit [Fintype ι] in
theorem ParameterJetFields.contDiffOn_hessianField
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.hessianField J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  let L : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
  exact L.contDiff.comp_contDiffOn (hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB))
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_periodic
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)))) := by
  apply holder_periodic_of_value_eq e b hr
  intro x y l hy
  have hBg := holder_value_eq_of_periodic e b (C.background z) (C.background_periodic z hz) x y l hy
  have hJ := holder_value_eq_of_periodic e b (C.jacobian z) (C.jacobian_periodic z hz) x y l hy
  have hT := holder_value_eq_of_periodic e b (C.curvature z) (C.curvature_periodic z hz) x y l hy
  have hp := holder_value_eq_of_periodic e b (J.first v) (J.first_periodic v) x y l hy
  have hB := holder_value_eq_of_periodic e b (J.second v) (J.second_periodic v) x y l hy
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) y +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) y) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) =
    OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j))
  congr 1
  funext i j
  simp only [add_apply,value_transformedHessianField,hBg,hJ,hT,hp,hB]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.Zero ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterZeroEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterZeroEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterZeroMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterZeroMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
theorem transformedHessianField_eq_of_identity
    {Y : Type*} [MetricSpace Y] (hα : 0 ≤ α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hJ : J = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hT : T = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) :
    transformedHessianField hα J T p B = B := by
  rw [hJ,hT,transformedHessianField_identity]
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.hessianField J hα (z₀,v) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) (C.background z₀ + J.second v) := by
  exact congrArg (fun H => OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (C.background z₀ + H))
    (transformedHessianField_eq_of_identity hα _ _ (J.first v) (J.second v) hJ hK)
omit [Fintype ι] in
theorem ParameterJetFields.mooreOperator_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z₀,v) =
      OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
        (C.background z₀ + J.second v)) - C.source z₀ := by
  exact congrArg (fun H => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
    (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) (C.background z₀ + H)) - C.source z₀)
    (transformedHessianField_eq_of_identity hα _ _ (J.first v) (J.second v) hJ hK)
omit [Fintype ι] in
theorem ParameterJetFields.mooreOperator_base_affine
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z₀,v) =
      OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background z₀) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v) -
        C.source z₀ := by
  exact (C.mooreOperator_base J hα z₀ hJ hK v).trans
    (congrArg (fun H => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n H - C.source z₀)
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).map_add _ _))
omit [Fintype ι] in
theorem ParameterJetFields.hasFDerivAt_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    HasFDerivAt (fun w => C.mooreOperator J hα (z₀,w))
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n)
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background z₀) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v)).comp
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second)) v := by
  exact (hasFDerivAt_mooreDetField_affine hα
    ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second)
    ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background z₀))
    (C.source z₀) v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun w => C.mooreOperator_base_affine J hα z₀ hJ hK w))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.ImplicitFamily ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem exists_smooth_implicit_family
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (z₀,v₀)) (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → X, ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v z₀ := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v z₀ = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hp hN,hQ.eventually_apply_implicitFunction (by simp) hder] with z hz he
  exact ⟨hz,he.trans hzero⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.PositiveImplicitFamily ===
section
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance familyPositiveDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance familyPositiveDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance familyPositiveSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance familyPositiveSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public def ParameterJetFields.PositiveAt (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ q ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα p) x) q).re
omit [CompleteSpace Z] in
theorem ParameterJetFields.eventually_positive_hessianField
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∀ᶠ p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U ∧ C.PositiveAt J hα p := by
  have hopen : IsOpen {p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hA : ContinuousAt (C.hessianField J hα) (z₀,v₀) :=
    ((C.contDiffOn_hessianField J hα (z₀,v₀) hz₀).contDiffAt
      (hopen.mem_nhds hz₀)).continuousAt
  have hnear : ∀ᶠ p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U := hopen.mem_nhds hz₀
  have hp := eventually_unit_positive_periodic_holder e b hK hr hrp hbounded
    (C.hessianField J hα) hA
    (hnear.mono (fun p hp => C.hessianField_periodic J hrp hα hp p.2)) hpos
  exact hnear.and hp
theorem ParameterJetFields.exists_implicit_family_near
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    {N : Set (Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ C.periodicOperator J hrp hα (z,v z) = 0 := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  have hopen : IsOpen {p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hQ := (C.contDiffOn_periodicOperator J hrp hα hU (z₀,v₀) hz₀).contDiffAt
    (hopen.mem_nhds hz₀)
  exact exists_smooth_implicit_family (C.periodicOperator J hrp hα) z₀ v₀ hQ hzero hder hN
theorem ParameterJetFields.exists_positive_implicit_family
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∃ v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ C.periodicOperator J hrp hα (z,v z) = 0 ∧
        C.PositiveAt J hα (z,v z) := by
  let N : Set (Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ U ∧ C.PositiveAt J hα p}
  have hN : N ∈ 𝓝 (z₀,v₀) := C.eventually_positive_hessianField J hK hr hrp hbounded hα hU hz₀ v₀ hpos
  obtain ⟨v,hv,hv0,hev⟩ := C.exists_implicit_family_near J hr hrp hα hU hz₀ v₀ hzero hder hN
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hev] with z hz
  exact ⟨hz.1.1,hz.2,hz.1.2⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.ParameterBaseAlgebra ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Matrix.Norms.Elementwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
omit [Fintype ι] in
theorem holder_add_second_eq (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) α)
    (h : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x + OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v.val x =
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x) : B + J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g := by
  have hv : J.second v = v.val.val.2.2 := OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective (J.second_value v)
  change B + J.second v = g.val.2.2
  rw [hv]
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  exact BoundedContinuousFunction.ext h
set_option maxHeartbeats 400000 in
omit [CompleteSpace Z] [Fintype ι] in
theorem parameter_hessianField_base (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z₀ : Z) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hj : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)))
    (hk : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    C.hessianField J hα (z₀,v₀) = OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g := by
  exact (C.hessianField_base J hα z₀ hj hk v₀).trans
    (congrArg (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) hbase)
omit [CompleteSpace Z] [Fintype ι] in
theorem parameter_mooreOperator_eq_hessianField (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z,v) = OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (C.hessianField J hα (z,v)) - C.source z := rfl
omit [CompleteSpace Z] in
theorem parameter_periodicOperator_zero (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (heq : ∀ x : {x | r x ≤ 0}, OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z₀,v₀)) x) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x) :
    C.periodicOperator J hr hα (z₀,v₀) = 0 := by
  apply Subtype.ext
  rw [C.coe_periodicOperator J hr hα (z₀,v₀) hz₀,parameter_mooreOperator_eq_hessianField]
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (C.hessianField J hα (z₀,v₀))) x -
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = 0
  rw [OAI.Analysis.Normed.Function.Holder.value_mooreDetField,heq x,sub_self]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.Fields ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [CompleteSpace Z] in
theorem PeriodicDomainDeformation.exists_parameter_fields
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
    (D : ParameterDeformation.PeriodicDomainDeformation (Z := Z) e b r) {K : Set V} (hK : IsCompact K)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B f : E → ℝ) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hBp : LatticePeriodic e b (fderiv ℝ (fderiv ℝ B))) (hfp : LatticePeriodic e b f) :
    ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α {t : Z | ‖t‖ < D.radius} e b,
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x =
        ParameterDeformation.inverseJacobian D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x =
        ParameterDeformation.inverseHessian D.map (t,x)) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x =
        fderiv ℝ (fderiv ℝ B) (D.map (t,x))) ∧
      (∀ t, ‖t‖ < D.radius → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = f (D.map (t,x))) := by
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have hJ := ParameterDeformation.contDiffOn_inverseJacobian hI D.smooth D.inverse_smooth
  have hT := ParameterDeformation.contDiffOn_inverseHessian hI D.smooth D.inverse_smooth
  have hpJ (t : Z) (ht : ‖t‖ < D.radius) :
      LatticePeriodic e b (fun x ↦ ParameterDeformation.inverseJacobian D.map (t,x)) := by
    intro x l
    rw [lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) _ (D.equivariant t l) x
  have hpT (t : Z) (ht : ‖t‖ < D.radius) :
      LatticePeriodic e b (fun x ↦ ParameterDeformation.inverseHessian D.map (t,x)) := by
    intro x l
    rw [lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact ParameterDeformation.inverseHessian_periodic t (D.bijective t ht) _ (D.equivariant t l) x
  have hBB : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp D.smooth
  exact OAI.Analysis.PDE.Schauder.exists_parameterJetFields e b hK hr hrp hbounded hα hα1 hI
    (ParameterDeformation.inverseJacobian D.map) (ParameterDeformation.inverseHessian D.map)
    (fun p ↦ fderiv ℝ (fderiv ℝ B) (D.map p)) (fun p ↦ f (D.map p))
    hJ hT hBB.contDiffOn (hf.comp D.smooth).contDiffOn hpJ hpT
    (fun t _ ↦ OAI.Analysis.PDE.Schauder.latticePeriodic_comp_equivariant e b hBp _ (D.equivariant t))
    (fun t _ ↦ OAI.Analysis.PDE.Schauder.latticePeriodic_comp_equivariant e b hfp _ (D.equivariant t))
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.ValueCore ===
section
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local instance parameterCoreDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterCoreEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterCoreEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterCoreMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterCoreMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
theorem transformedBackgroundHessianField_eq_composition (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (u₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : X) (y z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hu₀ : ContDiffAt ℝ 2 u₀ z) (hu : ContDiffAt ℝ 2 u y)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hB₀ : OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x = fderiv ℝ (fderiv ℝ u₀) z)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ Ψ z)
    (hT : OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = fderiv ℝ u y)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ u) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
      (B₀ + transformedHessianField hα J T p B)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => u₀ z+u (Ψ z)) z := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x + OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα J T p B) x)
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun z => u₀ z+u (Ψ z))) z =
      fderiv ℝ (fderiv ℝ u₀) z+fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z := by
    simpa only [Function.comp_def] using! second_fderiv_add_at hu₀ (hu'.comp z hΨ)
  rw [hadd]
  simp only [add_apply,value_transformedHessianField,hB₀,hJ,hT,hp,hB]
  congr 1
  simpa only [hinv] using! (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu' hΨ
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.Value ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterValueDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterValueEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterValueEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterValueMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance parameterValueMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
omit [Fintype ι] in
theorem ParameterJetFields.mooreOperator_value
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (B₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : {x | r x ≤ 0}) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.mooreOperator J hα (z,v)) x =
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y + u (Ψ y)) y) -
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v)) x - _ = _
  congr 1
  exact transformedBackgroundMooreField_eq_composition hα _ _ _ _ _ B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_value
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (B₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : {x | r x ≤ 0}) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y + u (Ψ y)) y := by
  exact transformedBackgroundHessianField_eq_composition hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v) B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.Pushback ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseFamily_preserves_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : (CoordinateSpace n 4)) :
    r (ParameterDeformation.inverseFamily Φ t y) < 0 ↔ r y < 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseFamily_preserves_closed_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : (CoordinateSpace n 4)) :
    r (ParameterDeformation.inverseFamily Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm
theorem contDiff_inverseFamily_slice
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (CoordinateSpace n 4) ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    {t : Z} (ht : t ∈ U) : ContDiff ℝ ∞ (ParameterDeformation.inverseFamily Φ t) := by
  apply contDiffOn_univ.mp
  exact hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ ↦ ht)
local instance parameterPushDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterPushDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterPushSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterPushSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
theorem parameter_hessianField_eq_pushback
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) {x : (CoordinateSpace n 4)} (hx : r x < 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (t,v)) ⟨x,hx.le⟩ =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Schauder.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) (Φ (t,x)) := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value J hα t v B₀
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val)) (ParameterDeformation.inverseFamily Φ t) ⟨x,hx.le⟩ (Φ (t,x))
    hB.contDiffAt ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx))
    hi.contDiffAt (Function.leftInverse_invFun hbij.injective x) (hBg _)
    (hJ _) (hT _)
  · rw [J.first_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).2.symm
theorem parameter_pushback_equation
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : LatticePeriodic e b r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (ht : t ∈ U) (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = f (Φ (t,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hzero : C.periodicOperator J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → OAI.LinearAlgebra.Moore.mooreDet n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Schauder.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) y) = f y := by
  intro y hy
  let x := ParameterDeformation.inverseFamily Φ t y
  have hx : r x < 0 := (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := ParameterDeformation.parameter_hessianField_eq_pushback C J hα hr hB hbij hi hJ hT hBg v hx
  have hz : C.mooreOperator J hα (t,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.transformedBackgroundMooreField hα (C.background t)
    (C.jacobian t) (C.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [OAI.Analysis.PDE.Schauder.transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (t,v))
    ⟨x,hx.le⟩) - OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,hF,hxy] at hv
  exact sub_eq_zero.mp hv
omit [Fintype ι] in
theorem parameter_pushback_positive
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : C.PositiveAt J hα (t,v)) :
    ∀ y, r y < 0 → (OAI.LinearAlgebra.Moore.complexify
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Schauder.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) y)).PosDef := by
  intro y hy
  let x := ParameterDeformation.inverseFamily Φ t y
  have hx : r x < 0 := (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := OAI.Analysis.PDE.Schauder.contDiffOn_physicalPushback_of_mapsTo hr hB hi
    (fun y hy ↦ (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy) v
  have hherm := quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots
    (hc.contDiffAt ((isOpen_lt hr continuous_const).mem_nhds hy))
  apply (complexify_posDef_iff_unit_sphere _ hherm).mpr
  intro z hz
  have hh := ParameterDeformation.parameter_hessianField_eq_pushback C J hα hr hB hbij hi hJ hT hBg v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.SolutionCurves ===
section
noncomputable section
open Set Metric Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
theorem exists_smooth_geometric_solution_family
    (hn : 1 ≤ n) (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : LatticePeriodic e b B₀)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0})
    (hψc : ContinuousOn ψ {x | r x ≤ 0}) (hψp : LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψeq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x)
    (hbij : ∀ t ∈ U, Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (CoordinateSpace n 4) ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    (hper : ∀ t ∈ U, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hdom : ∀ t ∈ U, ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hclosed : ∀ t ∈ U, ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)
    (hJ : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = f (Φ (t,x)))
    (hα : 0 ≤ α) (hU : IsOpen U) (h0 : (0 : Z) ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (0,v₀)) :
    ∃ v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (v t).val x = ψ (Φ (t,x))-B₀ (Φ (t,x)) := by
  obtain ⟨v,hv,hv0,he⟩ := C.exists_positive_implicit_family J hK hr.continuous hrp
    hbounded hα hU h0 v₀ hzero hder hpos
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [he] with t ht
  have hit : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t) :=
    (ParameterDeformation.contDiff_inverseFamily_slice hi ht.1).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hipt := ParameterDeformation.inverseFamily_preserves_domain (hbij t ht.1) (hdom t ht.1)
  have hipc := ParameterDeformation.inverseFamily_preserves_closed_domain (hbij t ht.1) (hclosed t ht.1)
  have hiv : Function.LeftInverse (ParameterDeformation.inverseFamily Φ t) (fun x ↦ Φ (t,x)) :=
    Function.leftInverse_invFun (hbij t ht.1).injective
  apply OAI.Analysis.PDE.Schauder.physicalPushback_identified_of_domain hn e b hK hr hrp hbounded hrpos hB hBp
    hψ hψc hψp hψpos hψbd hit hiv
    (fun x hx ↦ (hclosed t ht.1 x).mpr hx)
    (fun x hx ↦ (hipt x).mpr hx) (fun x hx ↦ (hipc x).mpr hx)
    (fun x hx ↦ le_antisymm ((hipc x).mpr hx.le)
      (not_lt.mp (fun h ↦ (ne_of_lt ((hipt x).mp h)) hx)))
    (fun l x ↦ ParameterDeformation.inverseFamily_equivariant t (hbij t ht.1) _ (hper t ht.1 l) x) (v t)
  · exact ParameterDeformation.parameter_pushback_positive C J hα hr.continuous hB (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (v t) ht.2.2
  · intro y hy
    exact (ParameterDeformation.parameter_pushback_equation C J hα hr.continuous hrp hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (hF t ht.1) (v t) ht.2.1 y hy).trans
      (hψeq y hy).symm
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.Base ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterBaseDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterBaseEndGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseEndSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseMapGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseMapSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance parameterBaseC2Group : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterBaseC2Space : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterBaseC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterBaseC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance parameterBaseC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance parameterBaseC2AddZero : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem parameter_jacobian_zero
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian 0) x = ParameterDeformation.inverseJacobian Φ (0,x)) :
    C.jacobian 0 = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (CoordinateSpace n 4)) := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [hJ,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,ParameterDeformation.inverseJacobian_zero hΦ]
omit [Fintype ι] in
theorem parameter_curvature_zero
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature 0) x = ParameterDeformation.inverseHessian Φ (0,x)) :
    C.curvature 0 = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [hT,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,ParameterDeformation.inverseHessian_zero hΦ]
omit [Fintype ι] in
theorem parameter_background_add_second_eq
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hΦ : ∀ x, Φ (0,x) = x) (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background 0) x = fderiv ℝ (fderiv ℝ B₀) (Φ (0,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : C.background 0 + J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (B+v.val) := by
  have hb : C.background 0 = B.val.2.2 := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rw [hBg,hΦ]
    exact (hB x).symm
  have hv : J.second v = v.val.val.2.2 :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective (J.second_value v)
  change C.background 0 + J.second v = B.val.2.2 + v.val.val.2.2
  exact congrArg₂ (· + ·) hb hv
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.ImplicitLinearizationAlgebra ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem linearization_comp_eq_of_eq
    {F₁ F₂ : Z →L[ℝ] W} {M : Y →L[ℝ] Z} {P : X →L[ℝ] Y}
    {L : X →L[ℝ] Z} {G : Y →L[ℝ] W}
    (hF : F₁ = F₂) (hL : M.comp P = L) (hG : G = F₂.comp M) :
    F₁.comp L = G.comp P := by
  rw [hF, ← hL, hG, ContinuousLinearMap.comp_assoc]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.LatticeLinearization ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance latticeLinearC2Group : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance latticeLinearC2Space : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance latticeLinearC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance latticeLinearC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance latticeLinearC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance latticeLinearC2AddZero : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [Fintype ι] in
theorem LatticeJetLifts.quaternion_base_relation
    (J : LatticeJetLifts hΩK α e b)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) B +
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v₀ =
        OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g := by
  have hb := congrArg (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) hbase
  simpa only [map_add] using! hb
omit [Fintype ι] in
theorem LatticeJetLifts.affine_linearization_eq
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n)
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) B +
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v₀)).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) =
      ((fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) := by
  let pin := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hb := congrArg (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n))
    (J.quaternion_base_relation B g v₀ hbase)
  have hm := congrArg (fun T => T.comp pin)
    (mooreDirichlet_fderiv_factorization hα g)
  have hh := congrArg₂ (fun F L => F.comp L) hb J.quaternion_map_eq.symm
  exact hh.trans ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans hm.symm)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.SliceDerivative ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {Z X Y W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem coe_parameter_partial_fderiv_of_slice
    (L : Y →L[ℝ] W) (Q : Z × X → Y) (F : X → W) (M : X →L[ℝ] W)
    (z : Z) (x : X)
    (hQ : DifferentiableAt ℝ Q (z,x)) (hF : HasFDerivAt F M x)
    (he : ∀ y, L (Q (z,y)) = F y) :
    L.comp ((fderiv ℝ Q (z,x)).comp (ContinuousLinearMap.inr ℝ Z X)) = M := by
  have hi : HasFDerivAt (fun y : X => (z,y)) (ContinuousLinearMap.inr ℝ Z X) x := by
    change HasFDerivAt (fun y : X => (z,y))
      ((0 : X →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have hs := hQ.hasFDerivAt.comp x hi
  have hl := L.hasFDerivAt.comp x hs
  have hfun : (fun y : X => L (Q (z,y))) = F := funext he
  change HasFDerivAt (fun y : X => L (Q (z,y))) _ x at hl
  rw [hfun] at hl
  exact hl.unique hF
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.Inverse ===
section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterInverseC2Group : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2Space : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2AddZero : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterInverseC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance parameterInverseC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
omit [Fintype ι] in
theorem ParameterJetFields.hasFDerivAt_base_slice
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    HasFDerivAt (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator J hα (z₀,v))
      ((fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) v₀ := by
  exact (C.hasFDerivAt_base J hα z₀ hJ hK v₀).congr_fderiv
    (J.affine_linearization_eq hα (C.background z₀) g v₀ hbase)
theorem ParameterJetFields.coe_partial_fderiv_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (((fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
        (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))) w).val =
      fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g w.val := by
  have hQ : DifferentiableAt ℝ (C.periodicOperator J hr hα) (z₀,v₀) :=
    ((C.contDiffOn_periodicOperator J hr hα hU (z₀,v₀) hz₀).contDiffAt
      ((hU.preimage continuous_fst).mem_nhds hz₀)).differentiableAt (by simp)
  have he := coe_parameter_partial_fderiv_of_slice
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeL
    (C.periodicOperator J hr hα) (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator J hα (z₀,v))
    _ z₀ v₀ hQ (C.hasFDerivAt_base_slice J hα z₀ hJ hK g v₀ hbase)
    (fun v => C.coe_periodicOperator J hr hα (z₀,v) hz₀)
  exact congrArg (fun L => L w) he
theorem ParameterJetFields.partial_fderiv_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) =
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.coe_partial_fderiv_base J hr hα hU z₀ hz₀ hJ hK g v₀ w hbase
  have hright := OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_coe
    hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) w
  have heq : g + (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) => fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) z w.val) heq).symm.trans
      hright.symm)
theorem ParameterJetFields.partial_fderiv_base_isInvertible
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g)
    (hinv : (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  rw [C.partial_fderiv_base J hr hα hU z₀ hz₀ hJ hK hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.IFT ===
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance parameterIFTDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance parameterIFTC2Group : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterIFTC2Space : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterIFTC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance parameterIFTC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance parameterIFTC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance parameterIFTC2AddZero : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
theorem hasGeometricSolutionFamilies_of_invertible
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hBp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψ₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible) :
    ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B₀ hΩK α := by
  obtain ⟨J⟩ := OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts (by omega) e b hK hr hrp hbounded hreg hΩK hα hα1
  have hgp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (B+u.val))) := by
    change LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B+OAI.Analysis.Normed.Function.Holder.C2Holder.value u.val))
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
    exact hBp.add u.property.2
  have hH (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) ψ x (hψ₂ x)
  intro D
  obtain ⟨C,hCJ,hCT,hCB,hCF⟩ := D.exists_parameter_fields hK hr.continuous hrp hbounded
    hα.le hα1 B₀ f hB₀ hf hB₀p.fderiv.fderiv hfp
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : Z) ∈ {t | ‖t‖ < D.radius} := by simpa using D.radius_pos
  have hj := ParameterDeformation.parameter_jacobian_zero C D.at_zero (hCJ 0 h0)
  have hk := ParameterDeformation.parameter_curvature_zero C D.at_zero (hCT 0 h0)
  have hbase := ParameterDeformation.parameter_background_add_second_eq C J D.at_zero B hB₂ (hCB 0 h0) u
  have hh := OAI.Analysis.Fourier.WavePackets.parameter_hessianField_base C J hα.le 0 u (B+u.val) hj hk hbase
  have hzero : C.periodicOperator J hrp hα.le (0,u) = 0 := by
    apply OAI.Analysis.Fourier.WavePackets.parameter_periodicOperator_zero C J hrp hα.le h0 u
    intro x
    rw [hh,hH x,hCF 0 h0,D.at_zero]
    exact heq x x.property
  have hshift := fderiv_periodicMooreDirichletOperator_shift hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots
    B (B+u.val) hBp hgp u rfl
  have hder := C.partial_fderiv_base_isInvertible J hrp hα.le hI 0 h0 hj hk hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) (B+u.val) hgp u hbase
    (by rw [hshift]; exact hinv)
  have hpositive : C.PositiveAt J hα.le (0,u) := by
    intro x z hz
    rw [hh,hH x]
    exact (complexify_posDef_iff_unit_sphere _
      (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp (hpos x x.property) z hz
  obtain ⟨v,hv,hv0,hvalue⟩ := ParameterDeformation.exists_smooth_geometric_solution_family hn C J hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbounded hrpos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀p
    ψ hψ.contDiffOn hψ.continuous.continuousOn hψp (fun x hx ↦ hpos x hx.le) hψbd
    (fun x hx ↦ heq x hx.le) D.bijective D.inverse_smooth
    (fun t ht l x ↦ D.equivariant t l x) D.open_domain D.closed_domain
    hCJ hCT hCB hCF hα.le hI h0 u hzero hder hpositive
  let inc : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) →L[ℝ] (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun t ↦ inc (v t),?_,hvalue⟩
  exact inc.contDiff.contDiffAt.comp 0 hv
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Moore.SmoothUpgrade ===
section
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
omit [FiniteDimensional ℝ P] in
theorem exists_smooth_periodic_moore_representative [Nontrivial (CoordinateSpace n 4)]
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (B₀ f ψ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (hψp : LatticePeriodic e b ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  classical
  by_cases hne : Nonempty {x | r x ≤ 0}
  · let := hne
    let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} :=
      fun x (hx : r x < 0) ↦ (show r x ≤ 0 from hx.le)
    have hα : (0 : ℝ) < 1/2 := by norm_num
    have hα1 : (1/2 : ℝ) < 1 := by norm_num
    have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
      rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
    obtain ⟨B,u,hBp,hB₂,hψ₂⟩ := exists_smooth_moore_jet_data (hΩK := hΩD)
      hK hr hrp hbounded hα hα1 B₀ ψ (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hψ hB₀p hψp hψbd
    have hinv := smooth_moore_data_invertible hn hK hr hrp hbounded hreg hrpos
      hα hα1 ψ hψ hψp hpos hclosure B u hBp hψ₂
    have hfamily (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] :
        OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B₀ hΩD (1/2) := by
      exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.hasGeometricSolutionFamilies_of_invertible
        hn hK hr hrp hbounded hreg (fun x hx ↦ hrpos x hx.le) hα hα1.le
        B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u ψ (hψ.of_le (by norm_num)) hψp hψbd
        hψ₂ hpos heq (isOpen_lt hr.continuous continuous_const) hclosure hinv
    exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.exists_smooth_periodic_representative_of_parameter_families
      hn hK (hfamily (CoordinateSpace n 4)) (fun k ↦ hfamily (EuclideanSpace.proj k).ker)
      hr hrp hbounded hreg (hψ.of_le (by norm_num)) hψp hB₀ f hf hpos heq
  · refine ⟨fun _ ↦ 0,contDiff_const,(fun _ _ ↦ rfl),?_,?_,?_⟩ <;>
      intro x hx <;> exact False.elim (hne ⟨⟨x,hx⟩⟩)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Existence ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
theorem PeriodicQuaternionicData.nonempty_solution
    {m : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    Nonempty (PeriodicQuaternionicSolution D) := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  let : FiniteDimensional ℝ V := finiteDimensional_transverse_of_split e
  let : Nontrivial (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) := by
    obtain ⟨v,w,hvw⟩ := exists_pair_ne V
    exact ⟨⟨e.symm (0,v),e.symm (0,w),fun h =>
      hvw (congrArg Prod.snd (e.symm.injective h))⟩⟩
  obtain ⟨ψ,hψ,hψp,hψbd,hψpos,hψeq⟩ := D.exists_C4_potential
  obtain ⟨g,hg,hgp,hgv,_hgD,hgDD⟩ :=
    OAI.Analysis.PDE.Dirichlet.exists_smooth_periodic_moore_representative D.dimension e b D.compact
      D.defining_smooth D.defining_periodic D.bounded D.regular D.defining_positive
      D.background D.density ψ D.background_smooth D.density_smooth
      (hψ.of_le (by norm_num)) D.background_periodic D.density_periodic
      hψp hψbd hψpos hψeq
  have hH (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hx : D.defining x ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x = OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x := by
    unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
    rw [hgDD x hx]
  refine ⟨D.solutionOfPotential g hg hgp ?_ ?_ ?_⟩
  · intro x hx
    exact (hgv x hx.le).trans (hψbd x hx)
  · intro x hx
    rw [hH x hx]
    exact hψpos x hx
  · intro x hx
    rw [hH x hx]
    exact hψeq x hx
theorem fourSlotDirichletExistence : FourSlotDirichletExistence := by
  intro m P V ι _ _ _ _ _ _ e b D
  exact D.nonempty_solution
theorem threeSlotDirichletExistence
    {m : ℕ} {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    Nonempty (PeriodicQuaternionicSolution D) :=
  threeSlotDirichlet_of_fourSlot fourSlotDirichletExistence D
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FamilyHessianContinuity ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
theorem contDiffAt_family_quaternionHessian
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {f : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {p : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}
    (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun x => f (q.1,x)) q.2) p := by
  have h := contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv hf)
  exact (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM slots).contDiff.contDiffAt.comp p h
theorem continuousOn_family_quaternionHessian_of_germs
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {S : Set (Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s)}
    {f : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {g : Z → OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    (hf : ∀ p ∈ S, ContDiffAt ℝ ∞ f p)
    (hg : ∀ p ∈ S, g p.1 =ᶠ[𝓝 p.2] (fun x => f (p.1,x))) :
    ContinuousOn (fun p : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (g p.1) p.2) S := by
  have hc : ContinuousOn (fun p : Z × OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun x => f (p.1,x)) p.2) S :=
    fun p hp => (contDiffAt_family_quaternionHessian slots (hf p hp)).continuousAt.continuousWithinAt
  apply hc.congr
  intro p hp
  exact OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots (hg p hp)
theorem contDiffAt_paddedPhysicalDefining_joint (d : ℕ) (a : ℝ)
    (ha : 0 < a) (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4)
    (hp : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime p.1‖)
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0) :
    ContDiffAt ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2) p := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha hp
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hm : ContDiff ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime q.1) (paddedPhysicalSplit d q.2).2) := by
    have hi : ContDiff ℝ ∞ (fun q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4 =>
        (OAI.Analysis.PDE.Green.energyComplexTime q.1,(paddedPhysicalSplit d q.2).2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk
        (contDiff_snd.comp ((paddedPhysicalSplit d).contDiff.comp contDiff_snd))
    exact (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).comp hi
  exact ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1/10) a _ hreg.1).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp p hm.contDiffAt
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Barriers ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem PeriodicQuaternionicData.fourSlot_barriers
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ S : PeriodicQuaternionicSolution D,
      ∀ x, D.defining x ≤ 0 → B*D.defining x ≤ S.u x ∧ S.u x ≤ c*D.defining x := by
  by_cases hne : {x | D.defining x ≤ 0}.Nonempty
  · obtain ⟨c,B,hc,hcB,hbounds⟩ := OAI.Analysis.PDE.Dirichlet.uniform_dirichlet_solution_barriers_lattice D.dimension
      e b D.compact hne (D.background_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (D.defining_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) D.density D.density_smooth.continuous
      D.bounded D.background_periodic D.defining_periodic D.density_periodic
      D.background_nonnegative D.defining_positive D.background_degenerate D.density_positive
    exact ⟨B,c,hc,hcB,fun S => hbounds S.u (S.smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) S.periodic
      S.admissible S.equation S.boundary⟩
  · refine ⟨1,1,by norm_num,le_rfl,fun S x hx => ?_⟩
    exact False.elim (hne ⟨x,hx⟩)
public def PeriodicQuaternionicSolution.padFourth
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b} (S : PeriodicQuaternionicSolution D) :
    PeriodicQuaternionicSolution D.padFourth where
  u x := S.u (dropFourth m x)
  smooth := S.smooth.comp (dropFourth m).contDiff
  periodic := latticePeriodic_dropFourth e b S.periodic
  boundary x hx := S.boundary _ hx
  admissible x hx := by
    change (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (fun y => D.background (dropFourth m y)+S.u (dropFourth m y)) x)).PosDef
    rw [quaternionHessian_dropFourth ((D.background_smooth.add S.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))]
    exact S.admissible _ hx
  equation x hx := by
    change OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (fun y => D.background (dropFourth m y)+S.u (dropFourth m y)) x) =
        D.density (dropFourth m x)
    rw [quaternionHessian_dropFourth ((D.background_smooth.add S.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))]
    exact S.equation _ hx
theorem PeriodicQuaternionicData.threeSlot_barriers
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ S : PeriodicQuaternionicSolution D,
      ∀ x, D.defining x ≤ 0 → B*D.defining x ≤ S.u x ∧ S.u x ≤ c*D.defining x := by
  obtain ⟨B,c,hc,hcB,hbounds⟩ := D.padFourth.fourSlot_barriers
  refine ⟨B,c,hc,hcB,fun S x hx => ?_⟩
  have h := hbounds S.padFourth (insertFourth m x)
    (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth,dropFourth_insertFourth] using hx)
  simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth,OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.padFourth,
    dropFourth_insertFourth] using h
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.FamilyBarriers ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
private theorem solution_barriers_of_determinant_bounds
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) {c B : ℝ}
    (hc : 0 < c) (hcB : c ≤ B)
    (hsmall : ∀ x, D.defining x ≤ 0 →
      OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.background x +
        c • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.defining x) ≤ D.density x)
    (hlarge : ∀ x, D.defining x ≤ 0 → D.density x ≤
      OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.background x +
        B • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots D.defining x))
    (S : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 → B*D.defining x ≤ S.u x ∧ S.u x ≤ c*D.defining x := by
  have hB₀ : ContDiff ℝ 2 D.background := D.background_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hr : ContDiff ℝ 2 D.defining := D.defining_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hu : ContDiff ℝ 2 S.u := S.smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hlower : ∀ x, D.defining x ≤ 0 →
      D.background x+B • D.defining x ≤ D.background x+S.u x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_comparison_lattice D.dimension e b D.compact
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr D.bounded D.defining_periodic
      (D.background_periodic.add (D.defining_periodic.smul B))
      (D.background_periodic.add S.periodic) (fun x hx => D.defining_positive x hx.le)
    · intro x hx
      rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact OAI.Analysis.PDE.Dirichlet.moore_barrier_matrix_posDef _ _ (D.background_nonnegative x hx.le)
        (D.defining_positive x hx.le) (hc.trans_le hcB)
    · intro x hx
      rw [S.equation x hx, OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact hlarge x hx.le
    · intro x hx
      simp [hx,S.boundary x hx]
  have hupper : ∀ x, D.defining x ≤ 0 →
      D.background x+S.u x ≤ D.background x+c • D.defining x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_comparison_lattice D.dimension e b D.compact
      (hB₀.add hu) (hB₀.add (hr.const_smul c)) hr D.bounded D.defining_periodic
      (D.background_periodic.add S.periodic)
      (D.background_periodic.add (D.defining_periodic.smul c))
      (fun x hx => D.defining_positive x hx.le) S.admissible
    · intro x hx
      rw [S.equation x hx, OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact hsmall x hx.le
    · intro x hx
      simp [hx,S.boundary x hx]
  intro x hx
  exact ⟨by simpa only [smul_eq_mul,add_le_add_iff_left] using hlower x hx,
    by simpa only [smul_eq_mul,add_le_add_iff_left] using hupper x hx⟩
theorem uniform_periodic_dirichlet_family_barriers
    {Z : Type*} [TopologicalSpace Z] (D : Z → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    {U : Set Z} {C : Set (Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))} (hC : IsCompact C)
    (hclosed : ∀ p ∈ C, (D p.1).defining p.2 ≤ 0)
    (hcover : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 →
      (z,OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x) ∈ C)
    (hA : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2) C)
    (hR : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2) C)
    (hF : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => (D p.1).density p.2) C) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ U, ∀ S : PeriodicQuaternionicSolution (D z),
      ∀ x, (D z).defining x ≤ 0 →
        B*(D z).defining x ≤ S.u x ∧ S.u x ≤ c*(D z).defining x := by
  by_cases hne : C.Nonempty
  · let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    let : Nonempty C := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let A : C → Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
      fun p => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.val.1).background p.val.2
    let R : C → Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
      fun p => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.val.1).defining p.val.2
    let F : C → ℝ := fun p => (D p.val.1).density p.val.2
    have hAc : Continuous A := continuousOn_iff_continuous_domRestrict.mp hA
    have hRc : Continuous R := continuousOn_iff_continuous_domRestrict.mp hR
    have hFc : Continuous F := continuousOn_iff_continuous_domRestrict.mp hF
    obtain ⟨c,B,hc,hcB,hbounds⟩ := OAI.Analysis.PDE.Dirichlet.exists_uniform_moore_barriers (D hne.choose.1).dimension
      (isCompact_univ : IsCompact (univ : Set C)) Set.univ_nonempty A R F hAc hRc hFc
      (fun p _ => (D p.val.1).background_nonnegative _ (hclosed p.val p.property))
      (fun p _ => (D p.val.1).defining_positive _ (hclosed p.val p.property))
      (fun p _ => (D p.val.1).background_degenerate _ (hclosed p.val p.property))
      (fun p _ => (D p.val.1).density_positive _ (hclosed p.val p.property))
    refine ⟨B,c,hc,hcB,fun z hz S => ?_⟩
    have hdet (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) (hx : (D z).defining x ≤ 0) :
        OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).background x +
          c • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).defining x) < (D z).density x ∧
        (D z).density x < OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).background x +
          B • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D z).defining x) := by
      have h := hbounds ⟨(z,OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x),hcover z hz x hx⟩ (mem_univ _)
      dsimp only [A,R,F] at h
      simpa only [((D z).background_periodic.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
        ((D z).defining_periodic.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
        (D z).density_periodic.representative] using h
    exact solution_barriers_of_determinant_bounds (D z) hc hcB
      (fun x hx => (hdet x hx).1.le) (fun x hx => (hdet x hx).2.le) S
  · refine ⟨1,1,by norm_num,le_rfl,fun z hz S x hx => ?_⟩
    exact False.elim (hne ⟨_,hcover z hz x hx⟩)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.MovingBarriers ===
section
noncomputable section
open Set Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
variable {m : ℕ} {P V ι Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [TopologicalSpace Z]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
theorem compact_closure_family_of_transport
    (D₀ : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (D : Z → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    {U L : Set Z} (hL : IsCompact L) (hLU : L ⊆ U)
    (Φ Ψ : Z → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hΦ : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => Φ p.1 p.2)
      (U ×ˢ {x | D₀.defining x ≤ 0}))
    (hforward : ∀ z ∈ U, ∀ x, D₀.defining x ≤ 0 → (D z).defining (Φ z x) ≤ 0)
    (hbackward : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → D₀.defining (Ψ z x) ≤ 0)
    (hinverse : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → Φ z (Ψ z x) = x)
    (hperiodic : ∀ z ∈ U, ∀ x, (e (Ψ z x)).1 = (e x).1) :
    ∃ C : Set (Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)), IsCompact C ∧
      C ⊆ {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0} ∧
      ∀ z ∈ L, ∀ x, (D z).defining x ≤ 0 → (z,OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x) ∈ C := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b D₀.transverse D₀.defining
  have hS : IsCompact S :=
    OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b D₀.compact D₀.defining_smooth.continuous
  let T : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) := fun p => (p.1,Φ p.1 p.2)
  have hT : ContinuousOn T (L ×ˢ S) :=
    continuous_fst.continuousOn.prodMk (hΦ.mono (fun p hp => ⟨hLU hp.1,hp.2.2⟩))
  refine ⟨T '' (L ×ˢ S),(hL.prod hS).image_of_continuousOn hT,?_,?_⟩
  · rintro _ ⟨⟨z,x⟩,⟨hz,hx⟩,rfl⟩
    exact ⟨hLU hz,hforward z (hLU hz) x hx.2⟩
  · intro z hz x hx
    let y := OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x
    have hy : (D z).defining y ≤ 0 := by
      dsimp only [y]
      rwa [(D z).defining_periodic.representative]
    have hx₀ := hbackward z (hLU hz) y hy
    have hcell : Ψ z y ∈ S := by
      refine ⟨⟨e (Ψ z y),⟨?_,D₀.bounded _ hx₀⟩,e.symm_apply_apply _⟩,hx₀⟩
      rw [hperiodic z (hLU hz) y]
      change (e (e.symm (ZSpan.fract b (e x).1,(e x).2))).1 ∈ parallelepiped b
      rw [e.apply_symm_apply]
      exact ZSpan.fundamentalDomain_subset_parallelepiped b
        (ZSpan.fract_mem_fundamentalDomain b (e x).1)
    refine ⟨(z,Ψ z y),⟨hz,hcell⟩,?_⟩
    exact Prod.ext rfl (hinverse z (hLU hz) y hy)
theorem uniform_barriers_of_closure_transport
    (D₀ : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (D : Z → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    {U L : Set Z} (hL : IsCompact L) (hLU : L ⊆ U)
    (Φ Ψ : Z → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hΦ : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => Φ p.1 p.2)
      (U ×ˢ {x | D₀.defining x ≤ 0}))
    (hforward : ∀ z ∈ U, ∀ x, D₀.defining x ≤ 0 → (D z).defining (Φ z x) ≤ 0)
    (hbackward : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → D₀.defining (Ψ z x) ≤ 0)
    (hinverse : ∀ z ∈ U, ∀ x, (D z).defining x ≤ 0 → Φ z (Ψ z x) = x)
    (hperiodic : ∀ z ∈ U, ∀ x, (e (Ψ z x)).1 = (e x).1)
    (hA : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2)
      {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0})
    (hR : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2)
      {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0})
    (hF : ContinuousOn (fun p : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) => (D p.1).density p.2)
      {p | p.1 ∈ U ∧ (D p.1).defining p.2 ≤ 0}) :
    ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ L, ∀ S : PeriodicQuaternionicSolution (D z),
      ∀ x, (D z).defining x ≤ 0 →
        B*(D z).defining x ≤ S.u x ∧ S.u x ≤ c*(D z).defining x := by
  obtain ⟨C,hC,hCD,hcover⟩ := compact_closure_family_of_transport D₀ D hL hLU
    Φ Ψ hΦ hforward hbackward hinverse hperiodic
  exact uniform_periodic_dirichlet_family_barriers D hC (fun p hp => (hCD hp).2)
    hcover (hA.mono hCD) (hR.mono hCD) (hF.mono hCD)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PaddedFamilyBarriers ===
section
noncomputable section
open Set Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
variable {d : ℕ} {ι : Type*} [Fintype ι]
theorem local_uniform_paddedPhysical_barriers
    {b : Basis ι ℝ ((Fin (d+1) → ℝ) × (Fin (d+1) → ℝ))} (a : ℝ) (ha : 0 < a) (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3))
    (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    (D₀ : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b)
    (D : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b)
    (hbase : ∀ x, D₀.defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (hclosed : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, ∀ x,
      (D z).defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0)
    (hA : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0})
    (hR : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0})
    (hF : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => (D p.1).density p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0}) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ closedBall z₀ ρ,
        ∀ S : PeriodicQuaternionicSolution (D z), ∀ x, (D z).defining x ≤ 0 →
          B*(D z).defining x ≤ S.u x ∧ S.u x ≤ c*(D z).defining x := by
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  have hsub : closedBall z₀ (δ/2) ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
    intro z hz
    apply hδsub
    exact lt_of_le_of_lt (show dist z z₀ ≤ δ/2 from hz) (half_lt_self hδ)
  refine ⟨δ/2,half_pos hδ,hsub,?_⟩
  let Φ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) := fun z x =>
    paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  let Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) := fun z x =>
    paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) x
  have hΦ : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => Φ p.1 p.2)
      (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ {x | D₀.defining x ≤ 0}) := by
    intro p hp
    have hc : ContDiffAt ℝ ∞ (fun q : ℂ × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) =>
        paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q.1 q.2)
        (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2) :=
      contDiffAt_paddedPhysicalTransport_joint d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
        (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha hz₀.1.le ((hbase p.2).mp hp.2)
    have hm : ContDiff ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
    have hh := hc.comp p hm.contDiffAt
    have hcomp : ContinuousAt (fun q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) =>
        paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2) p := by
      simpa only [Function.comp_def] using hh.continuousAt
    exact hcomp.continuousWithinAt
  apply uniform_barriers_of_closure_transport D₀ D
    (isCompact_closedBall z₀ (δ/2)) hsub Φ Ψ hΦ
  · intro z hz x hx
    apply (hclosed z hz _).mpr
    rw [paddedPhysicalTransport_defining d a _ _ ha hz.1.le ((hbase x).mp hx)]
    exact (hbase x).mp hx
  · intro z hz x hx
    apply (hbase _).mpr
    rw [paddedPhysicalTransport_defining d a _ _ ha hz₀.1.le ((hclosed z hz x).mp hx)]
    exact (hclosed z hz x).mp hx
  · intro z hz x hx
    exact paddedPhysicalTransport_inverse d a _ _ ha hz.1.le hz₀.1.le
      ((hclosed z hz x).mp hx)
  · intro z hz x
    change (paddedPhysicalSplit d (paddedPhysicalTransport d a
      (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) x)).1 = (paddedPhysicalSplit d x).1
    rw [paddedPhysicalTransport_split]
  · exact hA
  · exact hR
  · exact hF
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PaddedSmoothFamilyBarriers ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {d : ℕ} {ι : Type*} [Fintype ι]
public structure PaddedPhysicalDataAt {b : Basis ι ℝ ((Fin (d+1) → ℝ) × (Fin (d+1) → ℝ))} (a : ℝ) (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3))
    (B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → ℝ)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b) : Prop where
  closed : ∀ x, D.defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0
  defining_germ : ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
    D.defining =ᶠ[𝓝 x] paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z)
  background : D.background = fun x => B (z,x)
  density : D.density = fun x => F (z,x)
theorem local_uniform_paddedPhysical_barriers_of_smooth_data
    {b : Basis ι ℝ ((Fin (d+1) → ℝ) × (Fin (d+1) → ℝ))} (a : ℝ) (ha : 0 < a) (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3))
    (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    (B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → ℝ) (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (D : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b)
    (hD : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, PaddedPhysicalDataAt a z B F (D z)) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ b₁ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ b₁ ∧ ∀ z ∈ closedBall z₀ ρ,
        ∀ S : PeriodicQuaternionicSolution (D z), ∀ x,
          paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
          b₁*paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ S.u x ∧
          S.u x ≤ b₀*paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x := by
  have hA : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0} := by
    apply continuousOn_family_quaternionHessian_of_germs (Z := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (m := d+1)
      (s := 4) OAI.Analysis.Calculus.Quaternion.fourSlots (f := B) (g := fun z => (D z).background)
      (fun _ _ => hB.contDiffAt)
    intro p hp
    rw [(hD p.1 hp.1).background]
  have hR : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0} := by
    apply continuousOn_family_quaternionHessian_of_germs (Z := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (m := d+1)
      (s := 4) OAI.Analysis.Calculus.Quaternion.fourSlots (g := fun z => (D z).defining)
      (f := fun p => paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
    · intro p hp
      exact contDiffAt_paddedPhysicalDefining_joint d a ha p hp.1.1.le
        (((hD p.1 hp.1).closed p.2).mp hp.2)
    · intro p hp
      exact (hD p.1 hp.1).defining_germ p.2 (((hD p.1 hp.1).closed p.2).mp hp.2)
  have hFc : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => (D p.1).density p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0} := by
    apply hF.continuous.continuousOn.congr
    intro p hp
    change (D p.1).density p.2 = F p
    rw [(hD p.1 hp.1).density]
  obtain ⟨ρ,hρ,hρsub,b₁,b₀,hb₀,hb,hbound⟩ :=
    local_uniform_paddedPhysical_barriers a ha z₀ hz₀ (D z₀) D
      (hD z₀ hz₀).closed (fun z hz => (hD z hz).closed) hA hR hFc
  refine ⟨ρ,hρ,hρsub,b₁,b₀,hb₀,hb,?_⟩
  intro z hz S x hx
  have hr := ((hD z (hρsub hz)).defining_germ x hx).eq_of_nhds
  simpa only [hr] using hbound z hz S x (((hD z (hρsub hz)).closed x).mpr hx)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.BarrierData ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
theorem exists_packet_padded_barrier_data {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hz' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n+1))
        (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
      PaddedPhysicalDataAt a z (packetPaddedBackground n a ha lam)
        (packetPaddedSource R h a ha κ cR cI v lam) D := by
  obtain ⟨D,hn,hl,hg,hB,hF⟩ := exists_packet_fixed_data_exact R h a hh ha κ cR cI v hfreq
    lam hlam z hz hz'
  refine ⟨D.padFourth,⟨?_,?_,?_,?_⟩⟩
  · intro x
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth,paddedPhysicalDefining_eq] using
      hl (dropFourth (n+2) x)
  · intro x hx
    have hx' : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (dropFourth (n+2) x) ≤ 0 := by
      simpa only [paddedPhysicalDefining_eq] using hx
    have he := (hg _ hx').1.comp_tendsto (dropFourth (n+2)).continuous.continuousAt
    filter_upwards [he] with y hy
    change D.defining (dropFourth (n+2) y) = paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y
    rw [paddedPhysicalDefining_eq]
    exact hy
  · funext x
    change D.background (dropFourth (n+2) x) = _
    rw [hB]
    rfl
  · funext x
    change D.density (dropFourth (n+2) x) = _
    rw [hF]
    rfl
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FamilyBarriers ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
theorem exists_packet_family_with_locally_uniform_barriers {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) (zbase : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hzbase : zbase ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ D : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n+1))
        (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
      (∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
        PaddedPhysicalDataAt a z (packetPaddedBackground n a ha lam)
          (packetPaddedSource R h a ha κ cR cI v lam) (D z)) ∧
      ∀ z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
        ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
          ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ closedBall z₀ ρ,
            ∀ S : PeriodicQuaternionicSolution (D z), ∀ x,
              paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
              B*paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ S.u x ∧
              S.u x ≤ c*paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x := by
  classical
  obtain ⟨D₀,hD₀⟩ := exists_packet_padded_barrier_data R h a hh ha κ cR cI v hfreq
    lam hlam zbase hzbase.1.le hzbase.2.le
  have hex : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3,
      ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n+1))
        (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
        z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a → PaddedPhysicalDataAt a z
          (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam) D := by
    intro z
    by_cases hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a
    · obtain ⟨D,hD⟩ := exists_packet_padded_barrier_data R h a hh ha κ cR cI v hfreq
        lam hlam z hz.1.le hz.2.le
      exact ⟨D,fun _ => hD⟩
    · exact ⟨D₀,fun h => (hz h).elim⟩
  choose D hD using hex
  refine ⟨D,hD,?_⟩
  intro z₀ hz₀
  exact local_uniform_paddedPhysical_barriers_of_smooth_data a ha z₀ hz₀
    (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam)
    (contDiff_packetPaddedBackground n a ha lam)
    (contDiff_packetPaddedSource R h a hh ha κ cR cI v lam) D hD
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.Family ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
section Data
variable {d : ℕ} {ι : Type*} [Fintype ι]
theorem PaddedPhysicalDataAt.defining_eq
    {a : ℝ} {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))} {B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0) :
    D.defining x = paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x :=
  (hD.defining_germ x hx).eq_of_nhds
theorem PaddedPhysicalDataAt.interior
    {a : ℝ} {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))} {B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :
    D.defining x < 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 := by
  constructor
  · intro hx
    rwa [hD.defining_eq ((hD.closed x).mp hx.le)] at hx
  · intro hx
    rwa [hD.defining_eq hx.le]
end Data
public structure PaddedSolutionFamily (dim : ℕ) (a : ℝ)
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ ((Fin (dim + 1) → ℝ) × (Fin (dim + 1) → ℝ)))
    (B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (dim + 1) 4 → ℝ) where
  data : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit dim) b
  solution : ∀ z, PeriodicQuaternionicSolution (data z)
  physical : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, PaddedPhysicalDataAt a z B F (data z)
  barriers : ∀ z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ C c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ closedBall z₀ ρ, ∀ x,
        paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
          C * paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ (solution z).u x ∧
          (solution z).u x ≤ c * paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x
namespace PaddedSolutionFamily
variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
  (S : PaddedSolutionFamily d a b B F)
public def physicalValue (p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) : ℝ := (S.solution p.1).u p.2
public def referenceValue (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) : ℝ :=
  (S.solution p.1).u
    (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
theorem physicalValue_periodic (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => S.physicalValue (z,x)) :=
  (S.solution z).periodic
theorem referenceValue_periodic (z₀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => S.referenceValue z₀ (z,x)) := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ := (S.solution z).u
  have hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b f := (S.solution z).periodic
  exact latticePeriodic_comp_paddedPhysicalTransport d a
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) b (f := f) hf
theorem referenceValue_self (ha : 0 < a) {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    S.referenceValue z₀ (z₀,x) = (S.solution z₀).u x := by
  unfold PaddedSolutionFamily.referenceValue
  rw [paddedPhysicalTransport_self d a _ ha hz₀ hx]
theorem referenceValue_slice_smooth (ha : 0 < a) {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    ContDiffAt ℝ ∞ (fun y => S.referenceValue z₀ (z,y)) x := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ := (S.solution z).u
  have hf : ContDiff ℝ ∞ f := (S.solution z).smooth
  have hT : ContDiffAt ℝ ∞
      (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)) x :=
    contDiffAt_paddedPhysicalTransport_slice d a _ _ ha hz₀ hx
  exact hf.contDiffAt.comp x hT
theorem referenceValue_boundary (ha : 0 < a) (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x = 0) :
    S.referenceValue z₀ (z,x) = 0 := by
  have he := (paddedPhysicalTransport_defining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hx.le).trans hx
  exact (S.solution z).boundary _ (((S.physical z hz).defining_eq he.le).trans he)
theorem referenceValue_inverse (ha : 0 < a) {z₀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)} (hy : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    S.referenceValue z₀
      (z,paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y) =
      S.physicalValue (z,y) := by
  unfold PaddedSolutionFamily.referenceValue PaddedSolutionFamily.physicalValue
  rw [paddedPhysicalTransport_inverse d a _ _ ha hz hz₀ hy]
theorem referenceValue_barriers (ha : 0 < a) {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ C c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ closedBall z₀ ρ, ∀ x,
        paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
          C * paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤
            S.referenceValue z₀ (z,x) ∧
          S.referenceValue z₀ (z,x) ≤
            c * paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x := by
  obtain ⟨ρ,hρ,hρsub,C,c,hc,hcC,hbound⟩ := S.barriers z₀ hz₀
  refine ⟨ρ,hρ,hρsub,C,c,hc,hcC,?_⟩
  intro z hz x hx
  have he := paddedPhysicalTransport_defining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) ha (hρsub hz).1.le hx
  simpa only [he,PaddedSolutionFamily.referenceValue] using
    hbound z hz (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
      (OAI.Analysis.PDE.Green.energyComplexTime z) x) (he.trans_le hx)
end PaddedSolutionFamily
theorem nonempty_packetSolutionFamily {n : ℕ} {κIndex : Type*} [Fintype κIndex]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : κIndex → ℝ) (v : κIndex → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) (zbase : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hzbase : zbase ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    Nonempty (PaddedSolutionFamily (n+1) a
      (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam)) := by
  classical
  obtain ⟨D,hD,hbar⟩ := exists_packet_family_with_locally_uniform_barriers
    R h a hh ha κ cR cI v hfreq lam hlam zbase hzbase
  let S : ∀ z, PeriodicQuaternionicSolution (D z) :=
    fun z => Classical.choice (D z).nonempty_solution
  refine ⟨⟨D,S,hD,?_⟩⟩
  intro z₀ hz₀
  obtain ⟨ρ,hρ,hρsub,C,c,hc,hcC,hbound⟩ := hbar z₀ hz₀
  exact ⟨ρ,hρ,hρsub,C,c,hc,hcC,fun z hz => hbound z hz (S z)⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.SolutionComparison ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
theorem PeriodicQuaternionicSolution.eq_on_closed_of_same_data
    {D D' : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
    (S : PeriodicQuaternionicSolution D) (S' : PeriodicQuaternionicSolution D')
    (hi : ∀ x, D'.defining x < 0 ↔ D.defining x < 0)
    (hc : ∀ x, D'.defining x ≤ 0 ↔ D.defining x ≤ 0)
    (hB : D'.background = D.background)
    (hF : ∀ x, D.defining x < 0 → D'.density x = D.density x) :
    ∀ x, D.defining x ≤ 0 → S'.u x = S.u x := by
  have hz (x) (hx : D.defining x = 0) : D'.defining x = 0 := by
    apply le_antisymm ((hc x).mpr hx.le)
    by_contra hn
    have hn' : D'.defining x < 0 := lt_of_not_ge hn
    have := (hi x).mp hn'
    linarith
  have hh := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice D.dimension e b D.compact
    ((D.background_smooth.add S'.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn
    ((D.background_smooth.add S.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn
    (D.defining_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (D.background_smooth.continuous.add S'.smooth.continuous).continuousOn
    (D.background_smooth.continuous.add S.smooth.continuous).continuousOn
    D.bounded D.defining_periodic (D.background_periodic.add S'.periodic)
    (D.background_periodic.add S.periodic)
    (fun x hx ↦ D.defining_positive x hx.le)
    (fun x hx ↦ by simpa only [hB] using S'.admissible x ((hi x).mpr hx))
    S.admissible
    (fun x hx ↦ by
      rw [← hB, S'.equation x ((hi x).mpr hx), hB, S.equation x hx, hF x hx])
    (fun x hx ↦ by rw [S'.boundary x (hz x hx), S.boundary x hx])
  intro x hx
  exact add_left_cancel (hh x hx)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.DescendedSlice ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
theorem PaddedSolutionFamily.exists_descended_slice
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n + 1) a
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiff ℝ ∞ w ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        w y = S.physicalValue (z,insertFourth (n + 2) y)) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → w y = 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 → w y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w q) y)).PosDef) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w q) y) =
          lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨D,hi,hc,hg,hB,hF⟩ := exists_packet_fixed_data_exact
    R h a hh ha κ cR cI v hfreq lam hlam z hz.1.le hz.2.le
  obtain ⟨S4⟩ := D.padFourth.nonempty_solution
  let w := S4.descend D
  have hci (x) : D.padFourth.defining x < 0 ↔ (S.data z).defining x < 0 := by
    change D.defining (dropFourth (n + 2) x) < 0 ↔ _
    rw [hi, (S.physical z hz).interior, paddedPhysicalDefining_eq]
  have hcc (x) : D.padFourth.defining x ≤ 0 ↔ (S.data z).defining x ≤ 0 := by
    change D.defining (dropFourth (n + 2) x) ≤ 0 ↔ _
    rw [hc, (S.physical z hz).closed, paddedPhysicalDefining_eq]
  have hcb : D.padFourth.background = (S.data z).background := by
    rw [(S.physical z hz).background]
    funext x
    change D.background (dropFourth (n + 2) x) = _
    rw [hB]
    rfl
  have hcf (x) (_hx : (S.data z).defining x < 0) :
      D.padFourth.density x = (S.data z).density x := by
    rw [(S.physical z hz).density]
    change D.density (dropFourth (n + 2) x) = _
    rw [hF]
    rfl
  have he := (S.solution z).eq_on_closed_of_same_data S4 hci hcc hcb hcf
  have hH (y) (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun q ↦ D.background q + w.u q) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w.u q) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [(hg y hy).2.1] with q hq
    rw [hq]
  refine ⟨w.u,w.smooth,?_,?_,?_,?_,?_⟩
  · intro y hy
    apply he
    apply (hcc _).mp
    change D.defining (dropFourth (n + 2) (insertFourth (n + 2) y)) ≤ 0
    rw [dropFourth_insertFourth]
    exact (hc y).mpr hy
  · intro y hy
    exact w.boundary y ((hg y hy.le).1.eq_of_nhds.trans hy)
  · intro y hy
    apply S4.nonpositive
    change D.defining (dropFourth (n + 2) (insertFourth (n + 2) y)) ≤ 0
    rw [dropFourth_insertFourth]
    exact (hc y).mpr hy
  · intro y hy
    rw [← hH y hy.le]
    exact w.admissible y ((hi y).mpr hy)
  · intro y hy
    rw [← hH y hy.le, w.equation y ((hi y).mpr hy)]
    exact (hg y hy.le).2.2
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.GluedSlices ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
theorem PaddedSolutionFamily.glued_descended_properties
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n + 1) a
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ)
    (he : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, ∀ x,
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
        g (z,x) = S.physicalValue (z,x))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      g (z,insertFourth (n + 2) y) = 0) ∧
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
      g (z,insertFourth (n + 2) y) ≤ 0) ∧
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q +
          g (z,insertFourth (n + 2) q)) y)).PosDef) ∧
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q +
          g (z,insertFourth (n + 2) q)) y) =
        lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨w,hw,hwe,hwb,hwn,hwp,hwq⟩ :=
    S.exists_descended_slice R h a hh ha κ cR cI v hfreq lam hlam z hz
  have hge (y) (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      g (z,insertFourth (n + 2) y) = w y := by
    rw [he z hz _ (by simpa only [paddedPhysicalDefining_eq, dropFourth_insertFourth] using hy)]
    exact (hwe y hy).symm
  have hH (y) (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q +
          g (z,insertFourth (n + 2) q)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w q) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have ho : IsOpen {q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 |
        (S.data z).defining (insertFourth (n + 2) q) < 0} :=
      isOpen_lt ((S.data z).defining_smooth.continuous.comp
        (insertFourth (n + 2)).continuous) continuous_const
    have hmem : (S.data z).defining (insertFourth (n + 2) y) < 0 := by
      rw [(S.physical z hz).interior, paddedPhysicalDefining_eq, dropFourth_insertFourth]
      exact hy
    filter_upwards [ho.mem_nhds hmem] with q hq
    rw [hge q]
    have hh := ((S.physical z hz).interior (insertFourth (n + 2) q)).mp hq
    simpa only [paddedPhysicalDefining_eq, dropFourth_insertFourth] using hh.le
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    rw [hge y hy.le]
    exact hwb y hy
  · intro y hy
    rw [hge y hy]
    exact hwn y hy
  · intro y hy
    rw [hH y hy]
    exact hwp y hy
  · intro y hy
    rw [hH y hy]
    exact hwq y hy
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.Unpadding ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def unpadPacketFunction (d : ℕ)
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  g ((OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1,
    insertFourth (d + 1) (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).2)
theorem unpadPacketFunction_fiber (d : ℕ)
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    unpadPacketFunction d g (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      g (z,insertFourth (d + 1) y) := by
  rw [unpadPacketFunction, ← OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm, ContinuousLinearEquiv.apply_symm_apply]
theorem unpadPacketFunction_smooth {d : ℕ} {a : ℝ}
    {g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hg : ContDiffOn ℝ ∞ g (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ)) :
    OAI.Analysis.PDE.Concentration.PacketLocalSmooth d a (unpadPacketFunction d g) := by
  let Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
    fun x ↦ ((OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1,
      insertFourth (d + 1) (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).2)
  have hQ : ContDiff ℝ ∞ Q :=
    (contDiff_fst.comp (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3).contDiff).prodMk
      ((insertFourth (d + 1)).contDiff.comp
        (contDiff_snd.comp (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3).contDiff))
  let U := Q ⁻¹' (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ)
  refine ⟨U, ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).prod isOpen_univ).preimage hQ.continuous,
    hg.comp hQ.contDiffOn (fun _ h ↦ h), ?_⟩
  intro x ht _hx
  change (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ True
  refine ⟨?_, trivial⟩
  rw [OAI.Analysis.PDE.Concentration.fullPhysicalSplit_fullProjection, OAI.Analysis.PDE.Concentration.fullPhysicalSplit_snd_fst] at ht
  simpa only [OAI.Analysis.PDE.Concentration.timeSpaceSplit_fst, OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq] using ht
theorem full_latticePeriodic_of_fiber {d : ℕ}
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ (Fin (d + 1) → ℝ))
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hf : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b
      (fun y ↦ f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) b f := by
  intro x l
  let p := OAI.Analysis.PDE.Concentration.fullPhysicalSplit d x
  have heval (v : Fin (d + 1) → ℝ) :
      f ((OAI.Analysis.PDE.Concentration.fullPhysicalSplit d).symm (v,p.2.1,p.2.2)) =
        f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.2.1 ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (v,p.2.2))) := by
    rw [OAI.Analysis.PDE.Concentration.fullPhysicalSplit_symm, OAI.Analysis.PDE.Concentration.physicalSpatialSplit_symm]
  change f ((OAI.Analysis.PDE.Concentration.fullPhysicalSplit d).symm (p.1 + (l : _),p.2)) = _
  calc
    _ = f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.2.1
        ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (p.1 + (l : _),p.2.2))) := heval _
    _ = f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.2.1
        ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (p.1,p.2.2))) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        hf p.2.1 ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (p.1,p.2.2)) l
    _ = f x := by
      rw [← heval]
      exact congrArg f ((OAI.Analysis.PDE.Concentration.fullPhysicalSplit d).symm_apply_apply x)
theorem unpadPacketFunction_periodic {d : ℕ}
    {ι : Type} [Fintype ι] (b : Basis ι ℝ (Fin (d + 1) → ℝ))
    {g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d)
      (paddedLatticeBasis (m := d + 1) b) (fun x ↦ g (z,x))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) b (unpadPacketFunction d g) := by
  apply full_latticePeriodic_of_fiber b
  intro z
  have hpz := hp z
  dsimp only [paddedPhysicalSplit] at hpz
  have hh : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b
      (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ↦ g (z,insertFourth (d + 1) y)) :=
    latticePeriodic_insertFourth (m := d + 1) (P := Fin (d + 1) → ℝ)
      (V := Option (Fin d) → ℂ) (ι := ι) (W := ℝ)
      (e := OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) (b := b)
      (f := fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 ↦ g (z,x)) hpz
  simpa only [unpadPacketFunction_fiber] using hh
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.GluedSolution ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
theorem PaddedSolutionFamily.exists_physicalPacketSolution_of_gluing
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n + 1) a
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ)
    (hg : ContDiffOn ℝ ∞ g (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ))
    (hp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x ↦ g (z,x)))
    (he : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, ∀ x,
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
        g (z,x) = S.physicalValue (z,x)) :
    ∃ P : OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam,
      P.u = unpadPacketFunction (n + 1) g := by
  let u := unpadPacketFunction (n + 1) g
  have hu : OAI.Analysis.PDE.Concentration.PacketLocalSmooth (n + 1) a u := unpadPacketFunction_smooth hg
  have hprops := S.glued_descended_properties R h a hh ha κ cR cI v hfreq lam hlam g he
  have hnon : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0 := by
    intro x hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx.2
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).2.1 y hy.le
  have hboundary : ∀ x,
      (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0 := by
    intro x ht hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at ht hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).1 y hy
  have hpositive : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.physicalBackground (n + 1) q + u q) x).submatrix Fin.succ Fin.succ)).PosDef := by
    intro x hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx.2
    rw [← OAI.Analysis.PDE.Concentration.packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt hx.1 hx.2.le).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (OAI.Analysis.PDE.Concentration.physicalNullHeight_ne_zero_on_domain ha hx)]
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).2.2.1 y hy
  have hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.physicalBackground (n + 1) q + u q) x).submatrix Fin.succ Fin.succ) =
          lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v x 0 0).re := by
    intro x hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx.2
    rw [← OAI.Analysis.PDE.Concentration.packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt hx.1 hx.2.le).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (OAI.Analysis.PDE.Concentration.physicalNullHeight_ne_zero_on_domain ha hx)]
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).2.2.2 y hy
  let P : OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam := {
    u := u
    smooth := hu
    periodic := OAI.Analysis.PDE.Concentration.cell_period_of_latticePeriodic_full (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
      (unpadPacketFunction_periodic (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) hp)
    nonpositive := hnon
    boundary := hboundary
    admissible := hpositive
    equation := hequation }
  exact ⟨P,rfl⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.OpenGluing ===
section
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension
variable {Z E T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup T]
omit [FiniteDimensional ℝ E] in
theorem exists_periodic_smooth_on_parameter_region
    (L : T →+ E) (θ : E → Z) (hθ : ContDiff ℝ ∞ θ)
    (hθper : ∀ x t, θ (x + L t) = θ x)
    {Ω : Set Z} (hΩ : IsOpen Ω) (K : Set E) (u : E → ℝ)
    (hl : ∀ z ∈ Ω, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x t, g (x + L t) = g x) ∧
        ∀ x ∈ K, θ x ∈ Ω ∩ V → g x = u x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (θ ⁻¹' Ω) ∧
      (∀ x t, g (x + L t) = g x) ∧ ∀ x ∈ K, θ x ∈ Ω → g x = u x := by
  classical
  let A : Opens Z := ⟨Ω, hΩ⟩
  let B : Opens E := ⟨θ ⁻¹' Ω, hΩ.preimage hθ.continuous⟩
  let : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace Z A
  choose V hV hzV v hv hvper heq using (fun z : A ↦ hl z z.property)
  let W : A → Set A := fun z ↦ Subtype.val ⁻¹' V z
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,Z)) isClosed_univ W
    (fun z ↦ (hV z).preimage continuous_subtype_val)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, hzV z⟩)
  let π : B → A := fun x ↦ ⟨θ x, x.property⟩
  have hπ : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,Z)) ∞ π := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hθ.contMDiff.comp contMDiff_subtype_val
  let f : B → ℝ := fun x ↦ ∑ᶠ z : A, ρ z (π x) • v z x
  have hf : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ f := by
    apply contMDiff_finsum
    · intro z
      exact ((ρ z).contMDiff.comp hπ).smul ((hv z).contMDiff.comp contMDiff_subtype_val)
    · exact (ρ.locallyFinite.preimage_continuous hπ.continuous).subset
        (fun z x hx ↦ by
          change ρ z (π x) ≠ 0
          exact fun h ↦ hx (by simp [h]))
  let g : E → ℝ := fun x ↦ if hx : θ x ∈ Ω then f ⟨x,hx⟩ else 0
  have hgB (x : B) : g x = f x := by
    have hx : θ (x : E) ∈ Ω := x.property
    simp only [g, dif_pos hx]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,ℝ)) ∞ (fun y : B ↦ g y) ⟨x,hx⟩ := by
      have he : (fun y : B ↦ g y) = f := funext hgB
      rw [he]
      exact hf.contMDiffAt
    exact (contMDiffAt_subtype_iff.mp hx').contDiffAt.contDiffWithinAt
  · intro x t
    by_cases hx : θ x ∈ Ω
    · have hxt : θ (x + L t) ∈ Ω := by rw [hθper]; exact hx
      simp only [g, dif_pos hx, dif_pos hxt, f]
      apply finsum_congr
      intro z
      have hp : π ⟨x + L t,hxt⟩ = π ⟨x,hx⟩ := Subtype.ext (hθper x t)
      rw [hp, hvper]
    · have hxt : θ (x + L t) ∉ Ω := by rw [hθper]; exact hx
      simp only [g, dif_neg hx, dif_neg hxt]
  · intro x hxK hxΩ
    rw [show g x = f ⟨x,hxΩ⟩ from hgB ⟨x,hxΩ⟩]
    change (∑ᶠ z : A, ρ z (π ⟨x,hxΩ⟩) • v z x) = u x
    calc
      _ = ∑ᶠ z : A, ρ z (π ⟨x,hxΩ⟩) • u x := by
        apply finsum_congr
        intro z
        by_cases hz : ρ z (π ⟨x,hxΩ⟩) = 0
        · simp only [hz, zero_smul]
        · rw [heq z x hxK ⟨hxΩ, hρ z (subset_tsupport _ hz)⟩]
      _ = (∑ z ∈ ρ.finsupport (π ⟨x,hxΩ⟩), ρ z (π ⟨x,hxΩ⟩)) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum _ (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport _ (mem_univ _), one_smul]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.CompactBands ===
section
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension
variable {Z E T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup T]
omit [FiniteDimensional ℝ E] in
theorem exists_periodic_smooth_on_of_compact_bands
    (L : T →+ E) (θ : E → Z) (hθ : ContDiff ℝ ∞ θ)
    (hθper : ∀ x t, θ (x + L t) = θ x)
    {Ω : Set Z} (hΩ : IsOpen Ω) (K : Set E) (u : E → ℝ)
    (hc : ∀ C : Set Z, IsCompact C → C ⊆ Ω →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x t, g (x + L t) = g x) ∧
        ∀ x ∈ K, θ x ∈ C → g x = u x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (θ ⁻¹' Ω) ∧
      (∀ x t, g (x + L t) = g x) ∧ ∀ x ∈ K, θ x ∈ Ω → g x = u x := by
  apply exists_periodic_smooth_on_parameter_region L θ hθ hθper hΩ K u
  intro z hz
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz)
  have hsub : Metric.closedBall z (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrs
  obtain ⟨g, hg, hgp, hge⟩ := hc (Metric.closedBall z (r / 2))
    (isCompact_closedBall _ _) hsub
  exact ⟨Metric.ball z (r / 2), Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith), g, hg, hgp,
    fun x hx ht ↦ hge x hx (Metric.ball_subset_closedBall ht.2)⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.SpatialPeriodicBands ===
section
noncomputable section
open Set Filter Function TopologicalSpace Module
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet
variable {Z E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem exists_spatially_periodic_smooth_on_of_compact_bands
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {Ω : Set Z} (hΩ : IsOpen Ω) (K : Set (Z × E)) (u : Z × E → ℝ)
    (hc : ∀ C : Set Z, IsCompact C → C ⊆ Ω →
      ∃ g : Z × E → ℝ, ContDiff ℝ ∞ g ∧
        (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ g (z,x))) ∧
        ∀ p ∈ K, p.1 ∈ C → g p = u p) :
    ∃ g : Z × E → ℝ, ContDiffOn ℝ ∞ g (Ω ×ˢ univ) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ g (z,x))) ∧
      ∀ p ∈ K, p.1 ∈ Ω → g p = u p := by
  let L : Submodule.span ℤ (Set.range b) →+ Z × E :=
    (0 : Submodule.span ℤ (Set.range b) →+ Z).prod (latticeShiftHom e b)
  have hshift (p : Z × E) (l : Submodule.span ℤ (Set.range b)) :
      p + L l = (p.1, e.symm ((e p.2).1 + (l : P), (e p.2).2)) := by
    apply Prod.ext
    · simp [L]
    · change p.2 + e.symm ((l : P), 0) = _
      simpa only [add_comm] using (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e p.2 (l : P)).symm
  obtain ⟨g,hg,hgp,hge⟩ := exists_periodic_smooth_on_of_compact_bands
    L Prod.fst contDiff_fst (fun p l ↦ by simp [L]) hΩ K u (by
      intro C hC hCΩ
      obtain ⟨g,hg,hgp,hge⟩ := hc C hC hCΩ
      refine ⟨g,hg,?_,hge⟩
      intro p l
      rw [hshift]
      exact hgp p.1 p.2 l)
  refine ⟨g,?_,?_,hge⟩
  · have hs : (Prod.fst : Z × E → Z) ⁻¹' Ω = Ω ×ˢ univ := by
      ext p
      simp only [mem_preimage, mem_prod, mem_univ, and_true]
    rwa [hs] at hg
  · intro z x l
    simpa only [hshift] using hgp (z,x) l
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.Transport ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
theorem PaddedSolutionFamily.local_physical_representative
    (S : PaddedSolutionFamily d a b B F) (ha : 0 < a)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx₀ : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ ≤ 0)
    {O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4))} (hO : IsOpen O) (hxO : (z₀,x₀) ∈ O)
    {g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (he : ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) p.2 ≤ 0 →
      g p = S.referenceValue z₀ p) :
    ∃ V : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)), IsOpen V ∧ (z₀,x₀) ∈ V ∧
      ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u V ∧
        ∀ p ∈ V, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          u p = S.physicalValue p := by
  let H : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) := fun p =>
    (p.1,paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) (OAI.Analysis.PDE.Green.energyComplexTime z₀) p.2)
  let R : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :=
    {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime p.1)}
  have hR : IsOpen R :=
    (isOpen_jointPhysicalRegular d).preimage
      (((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).continuous.comp continuous_fst).prodMk
        (continuous_snd.comp ((paddedPhysicalSplit d).continuous.comp continuous_snd)))
  have hH : ∀ p ∈ R, ContDiffAt ℝ ∞ H p := by
    intro p hp
    have hc : ContDiff ℝ ∞ (fun q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) => (OAI.Analysis.PDE.Green.energyComplexTime q.1,q.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
    have hcomp := (contDiffAt_paddedPhysicalTransport_reverse_regular d a
      (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) hp).comp p hc.contDiffAt
    exact contDiffAt_fst.prodMk hcomp
  let V : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) := R ∩ H ⁻¹' O
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact inter_mem (hR.mem_nhds hp.1)
      ((hH p hp.1).continuousAt.preimage_mem_nhds (hO.mem_nhds hp.2))
  have hxR : (z₀,x₀) ∈ R :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le
      (hx₀.trans (by norm_num : (0 : ℝ) ≤ 1))
  have hxH : H (z₀,x₀) = (z₀,x₀) := by
    dsimp only [H]
    rw [paddedPhysicalTransport_self d a _ ha hz₀.1.le hx₀]
  refine ⟨V,hV,⟨hxR,by simpa only [mem_preimage,hxH] using hxO⟩,
    g ∘ H,?_,?_⟩
  · exact hg.comp (fun p hp => (hH p hp.1).contDiffWithinAt) (fun p hp => hp.2)
  · intro p hp hpz hpx
    have href : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (H p).2 ≤ 0 :=
      (paddedPhysicalTransport_defining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1)
        (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le hpx).trans_le hpx
    exact (he (H p) hp.2 hpz href).trans
      (S.referenceValue_inverse ha hz₀.1.le hpz.1.le hpx)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.CompactExtension ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Calculus.SmoothExtension
open scoped Topology ContDiff
variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
theorem PaddedSolutionFamily.smooth_extension_on_compact_parameters
    (S : PaddedSolutionFamily d a b B F) (ha : 0 < a)
    (hl : ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
      ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)), IsOpen O ∧ p ∈ O ∧
        ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u O ∧
          ∀ q ∈ O, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
            paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ≤ 0 →
            u q = S.physicalValue q)
    {A : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hA : IsCompact A) (hAann : A ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiff ℝ ∞ u ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => u (z,x))) ∧
      ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ A →
        paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
        u p = S.physicalValue p := by
  let e := parameterLatticeSplit (Z := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (paddedPhysicalSplit d)
  let C := OAI.Analysis.PDE.Concentration.packetCompactTransverse d a A
  let K : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :=
    {p | p.1 ∈ A ∧ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}
  have hC : IsCompact C :=
    OAI.Analysis.PDE.Concentration.isCompact_packetCompactTransverse d a ha hA (fun z hz => (hAann hz).1.le)
  have hK : IsClosed K := by
    change IsClosed ((fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) => (e p).2) ⁻¹' C)
    exact hC.isClosed.preimage (continuous_snd.comp e.continuous)
  let C' := e.symm '' (parallelepiped b ×ˢ C)
  have hC' : IsCompact C' :=
    (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
  have hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun p => p ∈ K) := by
    intro p l
    change ((e (e.symm ((e p).1 + (l : _),(e p).2))).2 ∈ C) = ((e p).2 ∈ C)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hrep : ∀ p ∈ K, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b p ∈ C' := by
    intro p hp
    refine ⟨(ZSpan.fract b (e p).1,(e p).2),⟨?_,hp⟩,rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e p).1)
  have hper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b S.physicalValue :=
    (parameter_latticePeriodic_iff (paddedPhysicalSplit d) b S.physicalValue).mpr
      S.physicalValue_periodic
  obtain ⟨u,hu,hup,hue⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_smooth_extension_of_local_on
    e b hK hC' hKper hrep S.physicalValue hper (by
      intro p hp
      obtain ⟨O,hO,hpO,g,hg,hge⟩ := hl p (hAann hp.1) hp.2
      exact ⟨O,hO,hpO,g,hg,fun q hq => hge q hq.2 (hAann hq.1.1) hq.1.2⟩)
  exact ⟨u,hu,(parameter_latticePeriodic_iff (paddedPhysicalSplit d) b u).mp hup,
    fun p hp hx => hue p ⟨hp,hx⟩⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.SmoothGluing ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Calculus.SmoothExtension
open scoped Topology ContDiff
variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
theorem PaddedSolutionFamily.smooth_representative_on_annulus
    (S : PaddedSolutionFamily d a b B F) (ha : 0 < a)
    (hl : ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
      ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)), IsOpen O ∧ p ∈ O ∧
        ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u O ∧
          ∀ q ∈ O, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
            paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ≤ 0 →
            u q = S.physicalValue q) :
    ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => u (z,x))) ∧
      ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
        paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
        u p = S.physicalValue p := by
  let K : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :=
    {p | paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}
  obtain ⟨u,hu,hup,hue⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_spatially_periodic_smooth_on_of_compact_bands
    (paddedPhysicalSplit d) b (OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a) K S.physicalValue (by
      intro C hC hCsub
      obtain ⟨g,hg,hgp,hge⟩ := S.smooth_extension_on_compact_parameters ha hl hC hCsub
      exact ⟨g,hg,hgp,fun p hp hpC => hge p hpC hp⟩)
  exact ⟨u,hu,hup,fun p hp hx => hue p hx hp⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.SmoothAssembly ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology
theorem PaddedSolutionFamily.nonempty_physicalPacketSolution_of_local_smooth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n+1) a
      (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hl : ∀ p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4,
      p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
      ∃ O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4), IsOpen O ∧ p ∈ O ∧
        ∃ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4 → ℝ, ContDiffOn ℝ ∞ u O ∧
          ∀ q ∈ O, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
            paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ≤ 0 →
            u q = S.physicalValue q) :
    Nonempty (OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam) := by
  obtain ⟨g,hg,hp,he⟩ := S.smooth_representative_on_annulus ha hl
  obtain ⟨P,_⟩ := S.exists_physicalPacketSolution_of_gluing R h a hh ha κ cR cI v
    hfreq lam hlam g hg hp (fun z hz x hx => he (z,x) hz hx)
  exact ⟨P⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.SmoothCoefficients ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology
public structure PacketSmoothCoefficients {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) where
  jacobian : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
  curvature : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
  background : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ
  source : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ
  jacobian_smooth : ContDiff ℝ ∞ jacobian
  curvature_smooth : ContDiff ℝ ∞ curvature
  background_smooth : ContDiff ℝ ∞ background
  source_smooth : ContDiff ℝ ∞ source
  jacobian_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => jacobian (z,x))
  curvature_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => curvature (z,x))
  background_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => background (z,x))
  source_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => source (z,x))
  exact_germs : ∀ z ∈ T, ∀ x, paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
    jacobian =ᶠ[𝓝 (z,x)] packetTransportJ (n + 1) a z₀ ∧
    curvature =ᶠ[𝓝 (z,x)] packetTransportK (n + 1) a z₀ ∧
    background =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) ∧
    source =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam)
theorem nonempty_packetSmoothCoefficients {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    Nonempty (PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ T) := by
  obtain ⟨J,K,hJ,hK,hJp,hKp,heJK⟩ := exists_packetTransport_extensions (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT hTreg
  obtain ⟨B,F,hB,hF,hBp,hFp,heBF⟩ := exists_packet_data_extensions R h a hh ha κ cR cI v hfreq lam z₀ hz₀ hT
  refine ⟨⟨J,K,B,F,hJ,hK,hB,hF,hJp,hKp,hBp,hFp,?_⟩⟩
  intro z hz x hx
  exact ⟨(heJK z hz x hx).1,(heJK z hz x hx).2,(heBF z hz x hx).1,(heBF z hz x hx).2⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.TransportInverseGerm ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
theorem paddedPhysicalTransport_inverse_germ (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    (fun y => paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ y))
      =ᶠ[𝓝 x] id := by
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hp : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 => (paddedPhysicalSplit d y).2) :=
    continuous_snd.comp (paddedPhysicalSplit d).continuous
  have hc : ContinuousAt (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ (paddedPhysicalSplit d y).2) x := by
    have hc₀ : ContinuousAt (fun q : Option (Fin d) → ℂ => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)
        (paddedPhysicalSplit d x).2 :=
      (contDiffAt_physicalCoordinates_joint a τ₀ _ hr.1).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact ContinuousAt.comp (g := fun q : Option (Fin d) → ℂ => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)
      (f := fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 => (paddedPhysicalSplit d y).2)
      (x := x) hc₀ hp.continuousAt
  have hN : ContinuousAt (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      Real.sqrt 2 • τ + a • OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ (paddedPhysicalSplit d y).2 none) x :=
    continuousAt_const.add (((continuous_apply none).continuousAt.comp hc).const_smul a)
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hx
  filter_upwards [hp.continuousAt.preimage_mem_nhds ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ₀).mem_nhds hr),
    hN.eventually_ne (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu)] with y hy hNy
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split,paddedPhysicalTransport_split]
  refine Prod.ext rfl ?_
  change OAI.Analysis.Calculus.Current.physicalFiberInverse a τ₀
    (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ
      (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ (paddedPhysicalSplit d y).2))) = _
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ _ ha.ne' hNy hy.2]
  exact OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ₀ _ ha.ne' hy.1 hy.2
theorem physicalTransportJ_surjective (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    Function.Surjective (physicalTransportJ d a τ₀ (τ,x)) := by
  have hy : paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) ≤ 0 :=
    (paddedPhysicalTransport_defining d a τ₀ τ ha ht hx).trans_le hx
  have hf := (contDiffAt_paddedPhysicalTransport_slice d a τ₀ τ ha ht₀ hx).differentiableAt (by simp)
  have hg := (contDiffAt_paddedPhysicalTransport_slice d a τ τ₀ ha ht hy).differentiableAt (by simp)
  have hcomp := hg.hasFDerivAt.comp x hf.hasFDerivAt
  have hid : HasFDerivAt
      (fun y => paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ y))
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).congr_of_eventuallyEq
    (paddedPhysicalTransport_inverse_germ d a τ₀ τ ha ht₀ ht hx)
  have he := hcomp.unique hid
  intro w
  refine ⟨(fderiv ℝ (paddedPhysicalTransport d a τ₀ τ) x) w,?_⟩
  exact congrArg (fun L => L w) he
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.Symbol ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder
open scoped Topology ContDiff Matrix.Norms.Elementwise
theorem mooreChartMatrix_eq_local_composition {m : ℕ}
    (B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ) (Ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)
    (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hxy : Ψ y = x)
    (hB : ContDiffAt ℝ 2 B y) (hf : ContDiffAt ℝ 2 f x) (hΨ : ContDiffAt ℝ 2 Ψ y) :
    OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (fderiv ℝ (fderiv ℝ B) y) (fderiv ℝ Ψ y)
      (fderiv ℝ (fderiv ℝ Ψ) y) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun q => B q + f (Ψ q)) y := by
  have hf' : ContDiffAt ℝ 2 f (Ψ y) := by simpa only [hxy] using hf
  unfold OAI.Analysis.PDE.Dirichlet.mooreChartMatrix OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  have hadd : fderiv ℝ (fderiv ℝ (fun q => B q + f (Ψ q))) y =
      fderiv ℝ (fderiv ℝ B) y + fderiv ℝ (fderiv ℝ (fun q => f (Ψ q))) y := by
    simpa only [Function.comp_def] using! OAI.Analysis.PDE.Schauder.second_fderiv_add_at hB (hf'.comp y hΨ)
  rw [hadd]
  simp only [add_apply]
  congr 1
  simpa only [hxy] using (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf' hΨ
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
theorem PacketSmoothCoefficients.jacobian_surjective
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    Function.Surjective (A.jacobian (z,x)) := by
  rw [(A.exact_germs z hzC x hx).1.eq_of_nhds]
  exact physicalTransportJ_surjective (n + 1) a _ _ ha hz₀ hz hx
theorem PacketSmoothCoefficients.referenceValue_matrix
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (A.background (z,x)) (A.jacobian (z,x)) (A.curvature (z,x))
      (fderiv ℝ (fun q => S.referenceValue z₀ (z,q)) x)
      (fderiv ℝ (fderiv ℝ (fun q => S.referenceValue z₀ (z,q))) x) =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun q => (S.data z).background q + (S.solution z).u q)
        (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x) := by
  let y := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  let B := fun q => packetPaddedBackground n a ha lam (z,q)
  let f := fun q => S.referenceValue z₀ (z,q)
  have hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 :=
    (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  have hxy : Ψ y = x := paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz₀ hz.1.le hx
  have hB : ContDiffAt ℝ 2 B y := ((contDiff_packetPaddedBackground n a ha lam).comp
    (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf : ContDiffAt ℝ 2 f x := (S.referenceValue_slice_smooth ha hz₀ z hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hΨ : ContDiffAt ℝ 2 Ψ y :=
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz.1.le hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have he := A.exact_germs z hzC x hx
  rw [he.1.eq_of_nhds,he.2.1.eq_of_nhds,he.2.2.1.eq_of_nhds]
  change OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (fderiv ℝ (fderiv ℝ B) y) (fderiv ℝ Ψ y)
    (fderiv ℝ (fderiv ℝ Ψ) y) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) = _
  rw [mooreChartMatrix_eq_local_composition B f Ψ x y hxy hB hf hΨ]
  have hgerm : (fun q => B q + f (Ψ q)) =ᶠ[𝓝 y]
      (fun q => (S.data z).background q + (S.solution z).u q) := by
    filter_upwards [paddedPhysicalTransport_inverse_germ (n + 1) a
      (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz.1.le hz₀ hy] with q hq
    dsimp only [B,f,Ψ,OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue]
    rw [hq,(S.physical z hz).background]
    rfl
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [(hgerm.fderiv (𝕜 := ℝ)).fderiv_eq]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.Equation ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
theorem PacketSmoothCoefficients.referenceValue_positive
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (A.background (z,x)) (A.jacobian (z,x)) (A.curvature (z,x))
      (fderiv ℝ (fun q => S.referenceValue z₀ (z,q)) x)
      (fderiv ℝ (fderiv ℝ (fun q => S.referenceValue z₀ (z,q))) x))).PosDef := by
  rw [A.referenceValue_matrix S hz₀ hzC hz hx]
  apply (S.solution z).closed_positive
  apply ((S.physical z hz).closed _).mpr
  exact (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
theorem PacketSmoothCoefficients.referenceValue_equation
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2)
      (OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (A.background (z,x)) (A.jacobian (z,x)) (A.curvature (z,x))
        (fderiv ℝ (fun q => S.referenceValue z₀ (z,q)) x)
        (fderiv ℝ (fderiv ℝ (fun q => S.referenceValue z₀ (z,q))) x)) = A.source (z,x) := by
  rw [A.referenceValue_matrix S hz₀ hzC hz hx]
  have hy := (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  rw [(S.solution z).closed_equation _ (((S.physical z hz).closed _).mpr hy)]
  rw [(S.physical z hz).density,(A.exact_germs z hzC x hx).2.2.2.eq_of_nhds]
  rfl
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Inverse ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem PeriodicQuaternionicData.closed_subset_closure (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    {x | D.defining x ≤ 0} ⊆ closure {x | D.defining x < 0} := by
  rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular D.defining
    (D.defining_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) D.regular]
omit [FiniteDimensional ℝ P] in
theorem PeriodicQuaternionicSolution.full_jet_inverse
    [Nonempty {x | D.defining x ≤ 0}]
    (S : PeriodicQuaternionicSolution D) (hα : 0 < α) (hα1 : α < 1)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) :
    (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator
      (isOpen_lt D.defining_smooth.continuous continuous_const) D.closed_subset_closure
      (D.defining_periodic.comp (fun t => t < 0))
      (D.defining_periodic.comp (fun t => t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots g hg) (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  have hH (x : {x | D.defining x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (g + (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val)) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => D.background y + S.u y) x := by
    simp only [ZeroMemClass.coe_zero,add_zero]
    exact OAI.Analysis.PDE.Dirichlet.quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots g _ x (hg₂ x)
  obtain ⟨L,hL⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodicMooreDirichlet_derivative_equiv_unconditional
    D.dimension e b D.compact D.defining_smooth D.defining_periodic D.bounded D.regular
    D.defining_positive D.closed_subset_closure hα hα1 (fun y => D.background y + S.u y)
    ((D.background_smooth.add S.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (D.background_periodic.add S.periodic) S.closed_positive g hg (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) hH
  exact ⟨L,hL.symm⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.ParameterBase ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [CompleteSpace Z] in
theorem PeriodicQuaternionicSolution.parameter_base_of_jets
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (_ : α ≤ 1)
    {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x)
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hv₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v₀.val x =
      fderiv ℝ (fderiv ℝ S.u) x)
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) :
      C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) ∧
      C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 ∧
      C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g ∧
      C.periodicOperator J D.defining_periodic hα (z₀,v₀) = 0 ∧
      C.PositiveAt J hα (z₀,v₀) := by
  have hj : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    exact BoundedContinuousFunction.ext hJ
  have hk : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    exact BoundedContinuousFunction.ext hK
  have hsum (x : {x | D.defining x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x + OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v₀.val x =
        OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x := by
    rw [hB,hv₂,hg₂]
    exact (OAI.Analysis.PDE.Dirichlet.second_fderiv_add (D.background_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (S.smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x).symm
  have hbase := holder_add_second_eq J v₀ g (C.background z₀) hsum
  have hq (x : {x | D.defining x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => D.background y + S.u y) x :=
    OAI.Analysis.PDE.Dirichlet.quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots g _ x (hg₂ x)
  have hh := parameter_hessianField_base C J hα z₀ v₀ g hj hk hbase
  refine ⟨hj,hk,hbase,?_,?_⟩
  · apply parameter_periodicOperator_zero C J D.defining_periodic hα hz₀ v₀
    intro x
    rw [hh,hq,hF,S.closed_equation x x.property]
  · unfold OAI.Analysis.PDE.Schauder.ParameterJetFields.PositiveAt
    rw [hh]
    intro x q hq'
    rw [hq]
    exact (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots ((D.background_smooth.add S.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffAt)).mp
      (S.closed_positive x x.property) q hq'
public structure ClassicalParameterBase
    (S : PeriodicQuaternionicSolution D) (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z₀ : Z) where
  correction : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
  full : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
  value : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value correction.val x = S.u x
  second : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative full x =
    fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x
  periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value full))
  jacobian : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
  curvature : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0
  hessian : C.background z₀ + J.second correction = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM full
  zero : C.periodicOperator J D.defining_periodic hα (z₀,correction) = 0
  positive : C.PositiveAt J hα (z₀,correction)
omit [CompleteSpace Z] in
theorem PeriodicQuaternionicSolution.nonempty_parameter_base
    (S : PeriodicQuaternionicSolution D) (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x) :
    Nonempty (ClassicalParameterBase S C J hα z₀) := by
  obtain ⟨v₀,g,hv₀,hv₁,hv₂,hg₂,hg₀,hgp⟩ := S.exists_full_banach_jet (hΩD := hΩK) hα hα1
  have hb := S.parameter_base_of_jets C J hα hα1 hz₀ hJ hK hB hF v₀ g hv₂ hg₂
  exact ⟨⟨v₀,g,hv₀,hg₂,hgp,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2⟩⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.ImplicitFamilyOpen ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
theorem contDiffAt_of_continuous_implicit_solution
    {Q : Z × X → Y} {v : Z → X} {z : Z}
    (hQ : ContDiffAt ℝ ∞ Q (z,v z)) (hv : ContinuousAt v z)
    (hder : ((fderiv ℝ Q (z,v z)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    (heq : ∀ᶠ t in 𝓝 z, Q (t,v t) = Q (z,v z)) :
    ContDiffAt ℝ ∞ v z := by
  have hp : Tendsto (fun t => (t,v t)) (𝓝 z) (𝓝 (z,v z)) :=
    continuousAt_id.tendsto.prodMk_nhds hv.tendsto
  have hi := hp.eventually (hQ.eventually_apply_eq_iff_implicitFunction (by simp) hder)
  apply (hQ.contDiffAt_implicitFunction (by simp) hder).congr_of_eventuallyEq
  filter_upwards [hi,heq] with t ht he
  exact ((ht).mp he).symm
theorem exists_smooth_implicit_family_open
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X) {S : Set (Z × X)}
    (hS : IsOpen S) (hQ : ContDiffOn ℝ ∞ Q S) (hbase : (z₀,v₀) ∈ S)
    (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ (v : Z → X) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧
      ContDiffOn ℝ ∞ v W ∧ v z₀ = v₀ ∧
      ∀ z ∈ W, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  have hQa := (hQ (z₀,v₀) hbase).contDiffAt (hS.mem_nhds hbase)
  obtain ⟨v,hv,hv0,he⟩ := exists_smooth_implicit_family Q z₀ v₀ hQa hzero hder hN
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  have hd : ContinuousAt (fun p : Z × X =>
      (fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ Z X)) (z₀,v₀) :=
    ((hQa.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  have hdi : ∀ᶠ z in 𝓝 z₀, ((fderiv ℝ Q (z, v z)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible := by
    obtain ⟨e, he⟩ := hder
    let T (p : Z × X) := (fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ Z X)
    have hcont : ContinuousAt (fun p => ‖1 - e.symm.toContinuousLinearMap.comp (T p)‖) (z₀, v₀) :=
      continuous_norm.continuousAt.comp (continuousAt_const.sub (continuousAt_const.clm_comp hd))
    have hval : ‖1 - e.symm.toContinuousLinearMap.comp (T (z₀, v₀))‖ < 1 := by
      have h1 : e.symm.toContinuousLinearMap.comp (T (z₀, v₀)) = 1 := by
        ext x; change e.symm (T (z₀, v₀) x) = x
        rw [show T (z₀, v₀) = e.toContinuousLinearMap from he.symm]; exact e.symm_apply_apply x
      simp [h1]
    have hev : ∀ᶠ p in 𝓝 (z₀, v₀), ‖1 - e.symm.toContinuousLinearMap.comp (T p)‖ < 1 :=
      hcont.eventually (isOpen_Iio.mem_nhds hval)
    filter_upwards [hp.eventually hev] with z hz
    let u : (X →L[ℝ] X)ˣ := Units.oneSub (1 - e.symm.toContinuousLinearMap.comp (T (z, v z))) hz
    let φ : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse u.val u.inv
      (fun x => congrArg (fun f : X →L[ℝ] X => f x) u.inv_val)
      (fun x => congrArg (fun f : X →L[ℝ] X => f x) u.val_inv)
    refine ⟨φ.trans e, ?_⟩
    ext x
    change e (u.val x) = T (z, v z) x
    simp [u, sub_sub_cancel]
  have hvc : ∀ᶠ z in 𝓝 z₀, ContinuousAt v z :=
    ((hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun z hz => hz.continuousAt)
  have hall := ((he.and (hp.eventually (hS.eventually_mem hbase))).and hdi).and hvc
  obtain ⟨W,hWsub,hW,hW0⟩ := mem_nhds_iff.mp hall
  refine ⟨v,W,hW,hW0,?_,hv0,fun z hz => (hWsub hz).1.1.1⟩
  intro z hz
  have hh := hWsub hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_of_continuous_implicit_solution
    ((hQ (z,v z) hh.1.1.2).contDiffAt (hS.mem_nhds hh.1.1.2)) hh.2 hh.1.2
  filter_upwards [hW.eventually_mem hz] with t ht
  exact (hWsub ht).1.1.1.2.trans hh.1.1.1.2.symm
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.PositiveImplicitFamilyOpen ===
section
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance positiveOpenDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance positiveOpenDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance positiveOpenSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance positiveOpenSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem ParameterJetFields.exists_positive_implicit_family_open
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∃ (v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ v W ∧ v z₀ = v₀ ∧
      ∀ z ∈ W, C.periodicOperator J hrp hα (z,v z) = 0 ∧
        C.PositiveAt J hα (z,v z) := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  let N : Set (Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ U ∧ C.PositiveAt J hα p}
  have hN : N ∈ 𝓝 (z₀,v₀) :=
    C.eventually_positive_hessianField J hK hr hrp hbounded hα hU hz₀ v₀ hpos
  obtain ⟨v,W,hW,hW0,hv,hv0,he⟩ := exists_smooth_implicit_family_open
    (C.periodicOperator J hrp hα) z₀ v₀ (hU.preimage continuous_fst)
    (C.contDiffOn_periodicOperator J hrp hα hU) hz₀ hzero hder hN
  refine ⟨v,W,hW,hW0,fun z hz => (he z hz).1.1,hv,hv0,?_⟩
  intro z hz
  exact ⟨(he z hz).2,(he z hz).1.2⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.ParameterFamily ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Metric Module Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise Topology
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
local instance : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
local instance : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul
local instance : AddZeroClass (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
omit [CompleteSpace Z] [FiniteDimensional ℝ P] in
theorem PeriodicQuaternionicSolution.parameter_partial_isInvertible
    [Nonempty {x | D.defining x ≤ 0}]
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 < α) (hα1 : α < 1)
    (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hj : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)))
    (hk : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x)
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    ((fderiv ℝ (C.periodicOperator J D.defining_periodic hα.le) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  apply C.partial_fderiv_base_isInvertible J D.defining_periodic hα.le hU z₀ hz₀ hj hk
    (isOpen_lt D.defining_smooth.continuous continuous_const) D.closed_subset_closure
    (D.defining_periodic.comp (fun t => t < 0))
    (D.defining_periodic.comp (fun t => t ≤ 0)) g hg v₀ hbase
  exact S.full_jet_inverse hα hα1 g hg hg₂
omit [FiniteDimensional ℝ P] in
theorem ClassicalParameterBase.exists_positive_family
    [Nonempty {x | D.defining x ≤ 0}]
    {S : PeriodicQuaternionicSolution D} {C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b}
    {J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b} (hα : 0 < α) (hα1 : α < 1)
    (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    (B : ClassicalParameterBase S C J hα.le z₀) :
    ∃ (v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ v W ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v z₀).val x = S.u x) ∧
      ∀ z ∈ W, C.periodicOperator J D.defining_periodic hα.le (z,v z) = 0 ∧
        C.PositiveAt J hα.le (z,v z) := by
  have hder := S.parameter_partial_isInvertible C J hα hα1 hU hz₀ B.jacobian B.curvature
    B.correction B.full B.periodic B.second B.hessian
  obtain ⟨v,W,hW,hW0,hWU,hv,hv0,hev⟩ := C.exists_positive_implicit_family_open J D.compact
    D.defining_smooth.continuous D.defining_periodic D.bounded hα.le hU hz₀ B.correction B.zero hder B.positive
  refine ⟨v,W,hW,hW0,hWU,hv,?_,hev⟩
  simpa only [hv0] using B.value
omit [FiniteDimensional ℝ P] in
theorem PeriodicQuaternionicSolution.exists_positive_parameter_family
    [Nonempty {x | D.defining x ≤ 0}]
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 < α) (hα1 : α < 1)
    (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x) :
    ∃ (v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ v W ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v z₀).val x = S.u x) ∧
      ∀ z ∈ W, C.periodicOperator J D.defining_periodic hα.le (z,v z) = 0 ∧
        C.PositiveAt J hα.le (z,v z) := by
  obtain ⟨B⟩ := S.nonempty_parameter_base C J hα.le hα1.le hz₀ hJ hK hB hF
  exact B.exists_positive_family hα hα1 hU hz₀
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.CombinedJet ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
public def composeInverseCurvature
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (J : E →L[ℝ] E) (K : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E).flip J).comp (B.comp J) +
    ((ContinuousLinearMap.compL ℝ E E E) A).comp K
@[simp] theorem composeInverseCurvature_apply
    (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (J : E →L[ℝ] E) (K : E →L[ℝ] E →L[ℝ] E) (v w : E) :
    composeInverseCurvature A B J K v w = B (J v) (J w) + A (K v w) := rfl
theorem contDiffOn_composeInverseCurvature {S : Set Y} {q : ℕ∞ω}
    {A J : Y → E →L[ℝ] E} {B K : Y → E →L[ℝ] E →L[ℝ] E}
    (hA : ContDiffOn ℝ q A S) (hB : ContDiffOn ℝ q B S)
    (hJ : ContDiffOn ℝ q J S) (hK : ContDiffOn ℝ q K S) :
    ContDiffOn ℝ q (fun p => composeInverseCurvature (A p) (B p) (J p) (K p)) S := by
  have hleft := (ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hJ
  have hright := hB.clm_comp hJ
  have hpost := (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA
  exact (hleft.clm_comp hright).add (hpost.clm_comp hK)
theorem second_fderiv_comp_eq_composeInverseCurvature
    {f g : E → E} {x : E} (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x =
      composeInverseCurvature (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x))
        (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) := by
  ext v w
  exact OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hg v w
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FlowCoefficients ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff
variable {Z T E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def flowPullback (Φ : T × E → E) (f : Z × E → F) (p : (Z × T) × E) : F :=
  f (p.1.1, Φ (p.1.2,p.2))
public def flowJacobian (Φ : T × E → E) (J : Z × E → E →L[ℝ] E)
    (p : (Z × T) × E) : E →L[ℝ] E :=
  (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2)).comp (flowPullback Φ J p)
public def flowCurvature (Φ : T × E → E) (J : Z × E → E →L[ℝ] E)
    (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (p : (Z × T) × E) : E →L[ℝ] E →L[ℝ] E :=
  composeInverseCurvature (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2))
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian Φ (p.1.2,p.2)) (flowPullback Φ J p) (flowPullback Φ K p)
theorem contDiff_flowPullback {Φ : T × E → E} {f : Z × E → F}
    (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flowPullback Φ f) :=
  hf.comp ((contDiff_fst.fst).prodMk
    (hΦ.comp ((contDiff_fst.snd).prodMk contDiff_snd)))
theorem contDiffOn_flowJacobian {Φ : T × E → E} {I : Set T}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : T × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    {J : Z × E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J) :
    ContDiffOn ℝ ∞ (flowJacobian Φ J) {p : (Z × T) × E | p.1.2 ∈ I} := by
  have hA : ContDiffOn ℝ ∞ (fun p : (Z × T) × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2))
      {p : (Z × T) × E | p.1.2 ∈ I} :=
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseJacobian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  exact hA.clm_comp (contDiff_flowPullback hΦ hJ).contDiffOn
theorem contDiffOn_flowCurvature {Φ : T × E → E} {I : Set T}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : T × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    {J : Z × E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J)
    {K : Z × E → E →L[ℝ] E →L[ℝ] E} (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (flowCurvature Φ J K) {p : (Z × T) × E | p.1.2 ∈ I} := by
  apply contDiffOn_composeInverseCurvature
  · exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseJacobian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  · exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseHessian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  · exact (contDiff_flowPullback hΦ hJ).contDiffOn
  · exact (contDiff_flowPullback hΦ hK).contDiffOn
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem flowPullback_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (f : Z × E → F) (z : Z) (x : E) : flowPullback Φ f ((z,0),x) = f (z,x) := by
  simp only [flowPullback,hΦ]
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] in
theorem flowJacobian_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (J : Z × E → E →L[ℝ] E) (z : Z) (x : E) :
    flowJacobian Φ J ((z,0),x) = J (z,x) := by
  simp only [flowJacobian,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_zero hΦ,flowPullback_zero hΦ,ContinuousLinearMap.id_comp]
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] in
theorem flowCurvature_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (J : Z × E → E →L[ℝ] E) (K : Z × E → E →L[ℝ] E →L[ℝ] E) (z : Z) (x : E) :
    flowCurvature Φ J K ((z,0),x) = K (z,x) := by
  ext v w
  simp only [flowCurvature,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_zero hΦ,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian_zero hΦ,
    flowPullback_zero hΦ,composeInverseCurvature_apply,zero_apply,
    ContinuousLinearMap.id_apply,zero_add]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FlowPeriodicity ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Concentration
variable {Z T E F P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] in
theorem flowPullback_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {f : Z × E → F} (hf : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) (z : Z) (t : T) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowPullback D.map f ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  change f (z,D.map (t,x+e.symm ((l:P),0))) = f (z,D.map (t,x))
  rw [D.equivariant]
  exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (hf z) _ l
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [Fintype ι] in
theorem flowJacobian_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {J : Z × E → E →L[ℝ] E} (hJ : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (z : Z) (t : T) (ht : ‖t‖ < D.radius) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowJacobian D.map J ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hA := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hp := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hJ z t) x l
  change flowPullback D.map J ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map J ((z,t),x) at hp
  change (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian D.map (t,x+e.symm ((l:P),0))).comp
    (flowPullback D.map J ((z,t),x+e.symm ((l:P),0))) = _
  rw [hA,hp]
  rfl
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [Fintype ι] in
theorem flowCurvature_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {J : Z × E → E →L[ℝ] E} (hJ : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    {K : Z × E → E →L[ℝ] E →L[ℝ] E} (hK : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => K (z,x)))
    (z : Z) (t : T) (ht : ‖t‖ < D.radius) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowCurvature D.map J K ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hA := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hB := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hj := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hJ z t) x l
  have hk := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hK z t) x l
  change flowPullback D.map J ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map J ((z,t),x) at hj
  change flowPullback D.map K ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map K ((z,t),x) at hk
  change composeInverseCurvature (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian D.map (t,x+e.symm ((l:P),0)))
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian D.map (t,x+e.symm ((l:P),0)))
    (flowPullback D.map J ((z,t),x+e.symm ((l:P),0)))
    (flowPullback D.map K ((z,t),x+e.symm ((l:P),0))) = _
  rw [hA,hB,hj,hk]
  rfl
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FlowParameterFields ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff
variable {Z T : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}
omit [CompleteSpace T] in
theorem exists_flow_parameterJetFields
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {C : Set V} (hC : IsCompact C) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : IsOpen U)
    (J : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) (K : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (B : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) (F : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K)
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hJp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (hKp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => K (z,x)))
    (hBp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => B (z,x)))
    (hFp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => F (z,x))) :
    ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α (U ×ˢ {t : T | ‖t‖ < D.radius}) e b,
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = flowJacobian D.map J (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = flowCurvature D.map J K (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = flowPullback D.map B (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = flowPullback D.map F (z,x)) := by
  have hI : IsOpen {t : T | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  apply OAI.Analysis.PDE.Schauder.exists_parameterJetFields e b hC hr hrp hbounded hα hα1 (hU.prod hI)
    (flowJacobian D.map J) (flowCurvature D.map J K) (flowPullback D.map B) (flowPullback D.map F)
  · exact (contDiffOn_flowJacobian hI D.smooth D.inverse_smooth hJ).mono (fun p hp => hp.2)
  · exact (contDiffOn_flowCurvature hI D.smooth D.inverse_smooth hJ hK).mono (fun p hp => hp.2)
  · exact (contDiff_flowPullback D.smooth hB).contDiffOn
  · exact (contDiff_flowPullback D.smooth hF).contDiffOn
  · intro p hp
    exact flowJacobian_periodic D hJp p.1 p.2 hp.2
  · intro p hp
    exact flowCurvature_periodic D hJp hKp p.1 p.2 hp.2
  · intro p hp
    exact flowPullback_periodic D hBp p.1 p.2
  · intro p hp
    exact flowPullback_periodic D hFp p.1 p.2
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FlowFields ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Metric Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
public structure PacketFlowFields (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r) (U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (α : ℝ) where
  analytic : OAI.Analysis.PDE.Schauder.ParameterJetFields r α (U ×ˢ {t : T | ‖t‖ < D.radius}) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  jacobian_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.jacobian p) x = flowJacobian D.map A.jacobian (p,x)
  curvature_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.curvature p) x = flowCurvature D.map A.jacobian A.curvature (p,x)
  background_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.background p) x = flowPullback D.map A.background (p,x)
  source_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.source p) x = flowPullback D.map A.source (p,x)
omit [CompleteSpace T] in
theorem nonempty_packetFlowFields
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    {K : Set (Option (Fin (n + 1)) → ℂ)} (hK : IsCompact K)
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hbounded : ∀ x, r x ≤ 0 → ((paddedPhysicalSplit (n + 1)) x).2 ∈ K)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : IsOpen U) : Nonempty (PacketFlowFields A D U α) := by
  obtain ⟨F,hJ,hK,hB,hF⟩ := exists_flow_parameterJetFields D hK hr hrp hbounded hα hα1 hU
    A.jacobian A.curvature A.background A.source A.jacobian_smooth A.curvature_smooth
    A.background_smooth A.source_smooth A.jacobian_periodic A.curvature_periodic
    A.background_periodic A.source_periodic
  exact ⟨⟨F,hJ,hK,hB,hF⟩⟩
omit [CompleteSpace T] in
theorem PacketFlowFields.base_values
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (hzU : z₀ ∈ U) (hzC : z₀ ∈ C) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.jacobian (z₀,0)) x = ContinuousLinearMap.id ℝ _ ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.curvature (z₀,0)) x = 0 ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z₀,0)) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z₀,y))) x ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z₀,0)) x = packetPaddedSource R h a ha κ cR cI v lam (z₀,x) := by
  have hp : (z₀,(0:T)) ∈ U ×ˢ {t : T | ‖t‖ < D.radius} :=
    ⟨hzU,by simpa only [Set.mem_ofPred_eq,norm_zero] using D.radius_pos⟩
  have h := A.exact_germs z₀ hzC x (hrl x x.property)
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.jacobian_value _ hp,flowJacobian_zero D.at_zero,h.1.eq_of_nhds]
    exact packetTransportJ_base (n + 1) a z₀ ha hz₀ (hrl x x.property)
  · rw [F.curvature_value _ hp,flowCurvature_zero D.at_zero,h.2.1.eq_of_nhds]
    exact packetTransportK_base (n + 1) a z₀ ha hz₀ (hrl x x.property)
  · rw [F.background_value _ hp,flowPullback_zero D.at_zero,h.2.2.1.eq_of_nhds]
    rw [pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)]
    rfl
  · rw [F.source_value _ hp,flowPullback_zero D.at_zero,h.2.2.2.eq_of_nhds]
    exact pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.PacketPushbackCore ===
section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance packetPushDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance packetPushDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance packetPushSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance packetPushSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
theorem contDiffAt_physicalPushback_local (hr : Continuous r)
    {B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)}
    (hB : ContDiffAt ℝ 2 B y) (hi : ContDiffAt ℝ 2 Ψ y)
    (hy : r (Ψ y) < 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    ContDiffAt ℝ 2 (physicalPushback B Ψ v) y := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  exact hB.add (((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt
    (hΩ.mem_nhds hy)).comp y hi)
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_eq_local_pushback
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx : r x < 0)
    (hB : ContDiffAt ℝ 2 B y) (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) ⟨x,hx.le⟩ = fderiv ℝ (fderiv ℝ B) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) ⟨x,hx.le⟩ = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) ⟨x,hx.le⟩ = fderiv ℝ (fderiv ℝ Ψ) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value J hα z v B (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val))
    Ψ ⟨x,hx.le⟩ y hB
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx)) hi hinv hBg hJ hK
  · rw [J.first_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).2.symm
theorem ParameterJetFields.local_pushback_equation
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) {z : Z} (hz : z ∈ U) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z,v) = 0)
    (x : {x | r x ≤ 0}) (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hfield : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) :
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x := by
  have hz' : C.mooreOperator J hα (z,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (z,v) hz,hzero]
    rfl
  have hv := congrArg (fun A => OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) hz'
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v)) x -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = 0 at hv
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x) - _ = 0 at hv
  rw [hfield] at hv
  exact sub_eq_zero.mp hv
omit [Fintype ι] in
theorem ParameterJetFields.local_pushback_positive
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : C.PositiveAt J hα (z,v))
    (x : {x | r x ≤ 0}) (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hc : ContDiffAt ℝ 2 (physicalPushback B Ψ v) y)
    (hfield : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y)).PosDef := by
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hc)).mpr
  intro q hq
  rw [← hfield]
  exact hpos x q hq
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.CalculusPacketPushback ===
section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Current
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance packetFieldDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
local instance packetFieldDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
local instance packetFieldSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
local instance packetFieldSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
theorem contDiffAt_packetPushback (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    ContDiffAt ℝ 2 (packetPushback a ha lam z₀ z w) y := by
  apply OAI.Analysis.PDE.Schauder.contDiffAt_physicalPushback_local hr
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy.le).of_le (WithTop.coe_le_coe.mpr le_top)
  · exact paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy
theorem PacketParameterFields.hessianField_eq_packetPushback
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzU : z ∈ U) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    let x := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y
    let hx := paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.analytic.hessianField J hα (z,w)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetPushback a ha lam z₀ z w) y := by
  dsimp only
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hx := paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy
  have hxy := paddedPhysicalTransport_inverse (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz hz₀ hy.le
  apply C.analytic.hessianField_eq_local_pushback J hα hr z w
    (fun y => packetPaddedBackground n a ha lam (z,y)) Ψ (Ψ y) y hx
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy.le).of_le (WithTop.coe_le_coe.mpr le_top)
  · rfl
  · rw [C.background_value z hzU]
    simp only [pullPhysicalCoefficient,Ψ,hxy,packetPaddedBackgroundHessian]
  · rw [C.jacobian_value z hzU]
    simp only [packetTransportJ,physicalTransportJ,Ψ,hxy]
  · rw [C.curvature_value z hzU]
    simp only [packetTransportK,physicalTransportK,Ψ,hxy]
theorem PacketParameterFields.packetPushback_equation
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzU : z ∈ U) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hzero : C.analytic.periodicOperator J hrp hα (z,w) = 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetPushback a ha lam z₀ z w) y) =
      packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  have hfield := C.hessianField_eq_packetPushback J hα hr hrd hz₀ hzU hz w hy
  have he := C.analytic.local_pushback_equation J hα hrp hzU w hzero _ _ _ y hfield
  rw [C.source_value z hzU] at he
  have hxy := paddedPhysicalTransport_inverse (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz hz₀ hy.le
  simpa only [pullPhysicalCoefficient,hxy,packetPushback] using! he
theorem PacketParameterFields.packetPushback_positive
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzU : z ∈ U) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hpos : C.analytic.PositiveAt J hα (z,w))
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetPushback a ha lam z₀ z w) y)).PosDef := by
  exact C.analytic.local_pushback_positive J hα z w hpos _ _ _ y
    (contDiffAt_packetPushback hr hrd hz₀ z hz w hy)
    (C.hessianField_eq_packetPushback J hα hr hrd hz₀ hzU hz w hy)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FlowInverse ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff
variable {Z T E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def flowInverse (Φ : T × E → E) (Ψ : E → E) (t : T) (y : E) : E :=
  OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t (Ψ y)
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T] in
theorem flowJacobian_eq_fderiv
    (Φ : T × E → E) (Ψ : E → E) (J : Z × E → E →L[ℝ] E)
    (z : Z) (t : T) (x y : E) (hpoint : Ψ y = Φ (t,x))
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Φ (t,x)))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hJ : J (z,Φ (t,x)) = fderiv ℝ Ψ y) :
    flowJacobian Φ J ((z,t),x) = fderiv ℝ (flowInverse Φ Ψ t) y := by
  have hi' : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Ψ y) := by
    rw [hpoint]
    exact hi
  unfold flowJacobian flowPullback OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian flowInverse
  rw [hJ]
  symm
  simpa only [hpoint] using fderiv_fun_comp y (hi'.differentiableAt (by norm_num))
    (hΨ.differentiableAt (by norm_num))
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T] in
theorem flowCurvature_eq_second_fderiv
    (Φ : T × E → E) (Ψ : E → E) (J : Z × E → E →L[ℝ] E)
    (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (z : Z) (t : T) (x y : E) (hpoint : Ψ y = Φ (t,x))
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Φ (t,x)))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hJ : J (z,Φ (t,x)) = fderiv ℝ Ψ y)
    (hK : K (z,Φ (t,x)) = fderiv ℝ (fderiv ℝ Ψ) y) :
    flowCurvature Φ J K ((z,t),x) = fderiv ℝ (fderiv ℝ (flowInverse Φ Ψ t)) y := by
  have hi' : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Ψ y) := by
    rw [hpoint]
    exact hi
  unfold flowCurvature flowPullback OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian flowInverse
  rw [hJ,hK]
  symm
  simpa only [hpoint] using second_fderiv_comp_eq_composeInverseCurvature hi' hΨ
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FlowGeometry ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
public def packetFlowInverse (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (t : T) : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :=
  flowInverse D.map (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)) t
public def packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (t : T) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) → ℝ :=
  OAI.Analysis.PDE.Schauder.physicalPushback (fun y => packetPaddedBackground n a ha lam (z,y))
    (packetFlowInverse D a z₀ z t) w
omit [CompleteSpace T] in
theorem packetFlowInverse_map (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) {t : T} (ht : ‖t‖ < D.radius) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)) :
    D.map (t,packetFlowInverse D a z₀ z t y) =
      paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y :=
  Function.invFun_eq ((D.bijective t ht).surjective _)
omit [CompleteSpace T] in
theorem packetFlowInverse_into_domain (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    r (packetFlowInverse D a z₀ z t y) < 0 := by
  apply (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_preserves_domain (D.bijective t ht) (D.open_domain t ht) _).mpr
  exact paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy
omit [CompleteSpace T] in
theorem packetFlowInverse_into_closed (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    r (packetFlowInverse D a z₀ z t y) ≤ 0 := by
  apply (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_preserves_closed_domain (D.bijective t ht) (D.closed_domain t ht) _).mpr
  apply (hrc _).mpr
  rw [paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
  exact hy
omit [CompleteSpace T] in
theorem contDiffAt_packetFlowInverse (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {t : T} (ht : ‖t‖ < D.radius)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    ContDiffAt ℝ ∞ (packetFlowInverse D a z₀ z t) y := by
  exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiff_inverseFamily_slice (U := {s : T | ‖s‖ < D.radius})
    (Φ := D.map) D.inverse_smooth ht).contDiffAt.comp y
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy)
omit [CompleteSpace T] in
theorem contDiffAt_packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hr : Continuous r) (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    ContDiffAt ℝ 2 (packetFlowPushback D a ha lam z₀ z t w) y := by
  apply OAI.Analysis.PDE.Schauder.contDiffAt_physicalPushback_local hr
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (contDiffAt_packetFlowInverse D a ha z₀ z hz ht hy.le).of_le (WithTop.coe_le_coe.mpr le_top)
  · exact packetFlowInverse_into_domain D a ha z₀ z hz₀ ht hrd hy
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FlowBoundary ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [CompleteSpace T] in
theorem packetFlowPushback_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {t : T} (ht : ‖t‖ < D.radius) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (packetFlowPushback D a ha lam z₀ z t w) := by
  apply OAI.Analysis.PDE.Schauder.latticePeriodic_physicalPushback (packetPaddedBackground_periodic R a ha lam z)
  intro l x
  change OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily D.map t
    (paddedPhysicalTransport (n + 1) a _ _ (x + (paddedPhysicalSplit (n + 1)).symm (l,0))) = _
  rw [paddedPhysicalTransport_add]
  exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_equivariant t (D.bijective t ht)
    ((paddedPhysicalSplit (n + 1)).symm (l,0)) (D.equivariant t l) _
omit [CompleteSpace T] in
theorem packetFlowPushback_boundary (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0) :
    packetFlowPushback D a ha lam z₀ z t w y = packetPaddedBackground n a ha lam (z,y) := by
  let x := packetFlowInverse D a z₀ z t y
  have hx : r x ≤ 0 := packetFlowInverse_into_closed D a ha z₀ z hz₀ ht hrc hy.le
  have hn : ¬ r x < 0 := by
    intro hn
    have hm := (D.open_domain t ht x).mpr hn
    rw [packetFlowInverse_map D a z₀ z ht y] at hm
    have hb := paddedPhysicalTransport_into_boundary (n + 1) a
      (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀ hrd hrc hy
    linarith
  unfold packetFlowPushback OAI.Analysis.PDE.Schauder.physicalPushback
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val) (show x ∈ {x | r x ≤ 0} from hx)]
  have hw := w.property.1 (⟨x,hx⟩ : {x | r x ≤ 0}) hn
  rw [hw,add_zero]
omit [CompleteSpace T] in
theorem continuousOn_packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {t : T} (ht : ‖t‖ < D.radius)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : ContinuousOn (packetFlowPushback D a ha lam z₀ z t w)
      {y | paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} := by
  have hB : Continuous (fun y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) => packetPaddedBackground n a ha lam (z,y)) :=
    (contDiff_packetPaddedBackground n a ha lam).continuous.comp
      (continuous_const.prodMk continuous_id)
  apply hB.continuousOn.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _).comp ?_ ?_)
  · intro y hy
    exact (contDiffAt_packetFlowInverse D a ha z₀ z hz ht hy).continuousAt.continuousWithinAt
  · intro y hy
    exact packetFlowInverse_into_closed D a ha z₀ z hz₀ ht hrc hy
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FlowValues ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Matrix.Norms.Elementwise
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
omit [CompleteSpace T] in
theorem PacketFlowFields.inverse_coefficient_values
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius})
    (x : {x | r x ≤ 0}) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4))
    (hmap : D.map (t,x) = paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y)
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.jacobian (z,t)) x = fderiv ℝ (packetFlowInverse D a z₀ z t) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.curvature (z,t)) x = fderiv ℝ (fderiv ℝ (packetFlowInverse D a z₀ z t)) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z,t)) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z,y))) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z,t)) x = packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hbase : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (D.map (t,x)) ≤ 0 := by
    rw [hmap,paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
    exact hy
  have hback : paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)
      (D.map (t,x)) = y := by
    rw [hmap]
    exact paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz hz₀ hy
  have he := A.exact_germs z hzC (D.map (t,x)) hbase
  have hj : A.jacobian (z,D.map (t,x)) = fderiv ℝ Ψ y := by
    rw [he.1.eq_of_nhds]
    simp only [packetTransportJ,physicalTransportJ,hback]
    rfl
  have hk : A.curvature (z,D.map (t,x)) = fderiv ℝ (fderiv ℝ Ψ) y := by
    rw [he.2.1.eq_of_nhds]
    simp only [packetTransportK,physicalTransportK,hback]
    rfl
  have hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily D.map t) (D.map (t,x)) :=
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiff_inverseFamily_slice (U := {s : T | ‖s‖ < D.radius})
      (Φ := D.map) D.inverse_smooth hp.2).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΨ : ContDiffAt ℝ 2 Ψ y :=
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.jacobian_value _ hp]
    exact flowJacobian_eq_fderiv D.map Ψ A.jacobian z t x y hmap.symm hi hΨ hj
  · rw [F.curvature_value _ hp]
    exact flowCurvature_eq_second_fderiv D.map Ψ A.jacobian A.curvature z t x y hmap.symm hi hΨ hj hk
  · rw [F.background_value _ hp]
    change A.background (z,D.map (t,x)) = _
    rw [he.2.2.1.eq_of_nhds]
    simp only [pullPhysicalCoefficient,hback,packetPaddedBackgroundHessian]
  · rw [F.source_value _ hp]
    change A.source (z,D.map (t,x)) = _
    rw [he.2.2.2.eq_of_nhds]
    simp only [pullPhysicalCoefficient,hback]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FlowPushback ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
omit [CompleteSpace T] in
theorem PacketFlowFields.hessianField_eq_packetFlowPushback
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    let x := packetFlowInverse D a z₀ z t y
    let hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.hessianField J hα ((z,t),w)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y := by
  dsimp only
  have hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
  have he := F.inverse_coefficient_values hz₀ hz hzC hp ⟨_,hx.le⟩ y
    (packetFlowInverse_map D a z₀ z hp.2 y) hy.le
  apply F.analytic.hessianField_eq_local_pushback J hα hr (z,t) w
    (fun y => packetPaddedBackground n a ha lam (z,y)) (packetFlowInverse D a z₀ z t)
    _ y hx
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (contDiffAt_packetFlowInverse D a ha z₀ z hz hp.2 hy.le).of_le (WithTop.coe_le_coe.mpr le_top)
  · rfl
  · exact he.2.2.1
  · exact he.1
  · exact he.2.1
omit [CompleteSpace T] in
theorem PacketFlowFields.packetFlowPushback_equation
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hzero : F.analytic.periodicOperator J hrp hα ((z,t),w) = 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y) =
      packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  have hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
  have he := F.inverse_coefficient_values hz₀ hz hzC hp ⟨_,hx.le⟩ y
    (packetFlowInverse_map D a z₀ z hp.2 y) hy.le
  exact (F.analytic.local_pushback_equation J hα hrp hp w hzero _ _ _ y
    (F.hessianField_eq_packetFlowPushback J hα hr hrd hz₀ hz hzC hp w hy)).trans he.2.2.2
omit [CompleteSpace T] in
theorem PacketFlowFields.packetFlowPushback_positive
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y)).PosDef := by
  exact F.analytic.local_pushback_positive J hα (z,t) w hpos _ _ _ y
    (contDiffAt_packetFlowPushback D hr a ha lam z₀ z hz₀ hz hp.2 hrd w hy)
    (F.hessianField_eq_packetFlowPushback J hα hr hrd hz₀ hz hzC hp w hy)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FlowIdentification ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [CompleteSpace T] in
theorem PacketFlowFields.packetFlowPushback_identified
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hzero : F.analytic.periodicOperator J hrp hα ((z,t),w) = 0)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    {D' : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))}
    (S : PeriodicQuaternionicSolution D')
    (hDd : ∀ y, D'.defining y < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0)
    (hDc : ∀ y, D'.defining y ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0)
    (hB : D'.background = fun y => packetPaddedBackground n a ha lam (z,y))
    (hF : D'.density = fun y => packetPaddedSource R h a ha κ cR cI v lam (z,y)) :
    ∀ y, D'.defining y ≤ 0 →
      packetFlowPushback D a ha lam z₀ z t w y = D'.background y + S.u y := by
  have hu : ContDiffOn ℝ 2 (packetFlowPushback D a ha lam z₀ z t w) {y | D'.defining y < 0} := by
    intro y hy
    exact (contDiffAt_packetFlowPushback D hr a ha lam z₀ z hz₀ hz hp.2 hrd w
      ((hDd y).mp hy)).contDiffWithinAt
  have huc : ContinuousOn (packetFlowPushback D a ha lam z₀ z t w) {y | D'.defining y ≤ 0} :=
    (continuousOn_packetFlowPushback D a ha lam z₀ z hz₀ hz hp.2 hrc w).mono
      (fun y hy => (hDc y).mp hy)
  have hpositive : ∀ y, D'.defining y < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y)).PosDef :=
    fun y hy => F.packetFlowPushback_positive J hα hr hrd hz₀ hz hzC hp w hpos ((hDd y).mp hy)
  have he : ∀ y, D'.defining y < 0 →
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y) = D'.density y := by
    intro y hy
    rw [hF]
    exact F.packetFlowPushback_equation J hα hr hrp hrd hz₀ hz hzC hp w hzero ((hDd y).mp hy)
  apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice D'.dimension (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D'.compact
    hu ((D'.background_smooth.add S.smooth).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn
    (D'.defining_smooth.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) huc
    (D'.background_smooth.add S.smooth).continuous.continuousOn D'.bounded
    D'.defining_periodic (packetFlowPushback_periodic D a ha lam z₀ z hp.2 w)
    (D'.background_periodic.add S.periodic)
    (fun y hy => D'.defining_positive y hy.le) hpositive S.admissible
    (fun y hy => (he y hy).trans (S.equation y hy).symm)
  intro y hy
  have hphy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 := by
    refine le_antisymm ((hDc y).mp hy.le) (le_of_not_gt ?_)
    intro hn
    have hdy := (hDd y).mpr hn
    linarith
  rw [packetFlowPushback_boundary D a ha lam z₀ z hz₀ hp.2 hrd hrc w hphy,
    S.boundary y hy,add_zero,hB]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.FlowIdentification ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ}
omit [CompleteSpace T] in
theorem PaddedSolutionFamily.referenceValue_eq_of_packet_flow_branch
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (S.data z₀).defining} (F : PacketFlowFields A D U α)
    {hΩK : {x | (S.data z₀).defining x < 0} ⊆ {x | (S.data z₀).defining x ≤ 0}}
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))
    (hα : 0 ≤ α) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {t : T}
    (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) (hzC : z ∈ C)
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius})
    (w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α)
      (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))
    (hzero : F.analytic.periodicOperator J (S.data z₀).defining_periodic hα ((z,t),w) = 0)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    (x : {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) | (S.data z₀).defining x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val x = S.referenceValue z₀ (z,D.map (t,x)) := by
  have hxD : (S.data z₀).defining (D.map (t,x)) ≤ 0 :=
    (D.closed_domain t hp.2 x).mpr x.property
  have hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (D.map (t,x)) ≤ 0 :=
    ((S.physical z₀ hz₀).closed _).mp hxD
  let y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) (D.map (t,x))
  have hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 :=
    (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  have hv := F.packetFlowPushback_identified J hα (S.data z₀).defining_smooth.continuous
    (S.data z₀).defining_periodic (S.physical z₀ hz₀).interior
    (S.physical z₀ hz₀).closed hz₀.1.le hz.1.le hzC hp w hzero hpos (S.solution z)
    (S.physical z hz).interior (S.physical z hz).closed
    (S.physical z hz).background (S.physical z hz).density
    y (((S.physical z hz).closed y).mpr hy)
  rw [(S.physical z hz).background] at hv
  change packetPaddedBackground n a ha lam (z,y) +
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val) (packetFlowInverse D a z₀ z t y) =
      packetPaddedBackground n a ha lam (z,y) + (S.solution z).u y at hv
  have hinv : packetFlowInverse D a z₀ z t y = x := by
    apply (D.bijective t hp.2).injective
    exact (packetFlowInverse_map D a z₀ z (t := t) hp.2 y).trans
      (paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz₀.1.le hz.1.le hx)
  rw [hinv,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (x := (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4))) _ x.property] at hv
  exact add_left_cancel hv
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointBase ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zeroEvalCLM (K : Set E) (x : E) : (K →ᵇ F) →L[ℝ] F := by
  classical
  exact if hx : x ∈ K then BoundedContinuousFunction.evalCLM ℝ ⟨x,hx⟩ else 0
omit [NormedSpace ℝ E] in
theorem zeroEvalCLM_apply (K : Set E) (x : E) (f : K →ᵇ F) :
    zeroEvalCLM K x f = boundedZeroExtension f x := by
  classical
  by_cases hx : x ∈ K
  · simp only [zeroEvalCLM,dif_pos hx]
    exact (boundedZeroExtension_apply f hx).symm
  · simp [zeroEvalCLM,boundedZeroExtension,OAI.Analysis.PDE.Dirichlet.zeroExtend,hx]
omit [NormedSpace ℝ Z] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousOn_joint_bcf {U : Set Z} {Ω K : Set E} (hΩK : Ω ⊆ K)
    (a : Z → K →ᵇ F) (ha : ContinuousOn a U) :
    ContinuousOn (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (U ×ˢ Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz : Continuous (fun p : U ×ˢ Ω => (⟨p.val.1,p.property.1⟩ : U)) :=
    continuous_subtype_val.fst.subtype_mk _
  have hx : Continuous (fun p : U ×ˢ Ω => (⟨p.val.2,hΩK p.property.2⟩ : K)) :=
    continuous_subtype_val.snd.subtype_mk _
  have harest := continuousOn_iff_continuous_domRestrict.mp ha
  have he := continuous_eval.comp ((harest.comp hz).prodMk hx)
  convert he using 1
  funext p
  exact boundedZeroExtension_apply (a p.val.1) (hΩK p.property.2)
public def jointBCFDerivative {K : Set E} (a : Z → K →ᵇ F)
    (b : Z → K →ᵇ (E →L[ℝ] F)) (p : Z × E) : Z × E →L[ℝ] F :=
  ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)).coprod
    (boundedZeroExtension (b p.1) p.2)
theorem jointBCFDerivative_apply {K : Set E} (a : Z → K →ᵇ F)
    (b : Z → K →ᵇ (E →L[ℝ] F)) (p w : Z × E) :
    jointBCFDerivative a b p w =
      boundedZeroExtension (fderiv ℝ a p.1 w.1) p.2 +
        boundedZeroExtension (b p.1) p.2 w.2 := by
  simp only [jointBCFDerivative,ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.comp_apply,zeroEvalCLM_apply]
theorem joint_bcf_contDiff_one [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E]
    {U : Set Z} {Ω K : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (a : Z → K →ᵇ F) (b : Z → K →ᵇ (E →L[ℝ] F))
    (ha : ContDiffOn ℝ 1 a U) (hb : ContinuousOn b U)
    (hder : ∀ z ∈ U, ∀ x ∈ Ω,
      HasFDerivAt (boundedZeroExtension (a z)) (boundedZeroExtension (b z) x) x) :
    ContDiffOn ℝ 1 (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (U ×ˢ Ω) ∧
      ∀ p ∈ U ×ˢ Ω, HasFDerivAt
        (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (jointBCFDerivative a b p) p := by
  have ha' : ContinuousOn (fderiv ℝ a) U := ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hpart : ContinuousOn (fun p : Z × E => (zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)) (U ×ˢ Ω) := by
    apply continuousOn_clm_apply.mpr
    intro w
    simpa only [ContinuousLinearMap.comp_apply,zeroEvalCLM_apply] using
      continuousOn_joint_bcf hΩK (fun z => fderiv ℝ a z w) (ha'.clm_apply continuousOn_const)
  have hb' := continuousOn_joint_bcf hΩK b hb
  have hd : ∀ p ∈ U ×ˢ Ω, HasFDerivAt
      (fun p : Z × E => boundedZeroExtension (a p.1) p.2) (jointBCFDerivative a b p) p := by
    intro p hp
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod
      (f := fun z x => boundedZeroExtension (a z) x)
      (f₁ := fun z x => (zeroEvalCLM K x).comp (fderiv ℝ a z))
      (f₂ := fun z x => boundedZeroExtension (b z) x)
    · filter_upwards [(hU.prod hΩ).mem_nhds hp] with q hq
      have hda : HasFDerivAt a (fderiv ℝ a q.1) q.1 :=
        (((ha q.1 hq.1).contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by norm_num)).hasFDerivAt
      have h := (zeroEvalCLM K q.2).hasFDerivAt.comp q.1 hda
      simpa only [Function.comp_def,zeroEvalCLM_apply] using! h
    · filter_upwards [(hU.prod hΩ).mem_nhds hp] with q hq
      exact hder q.1 hq.1 q.2 hq.2
    · exact hpart.continuousAt ((hU.prod hΩ).mem_nhds hp)
    · exact hb'.continuousAt ((hU.prod hΩ).mem_nhds hp)
  refine ⟨?_,hd⟩
  change ContDiffOn ℝ (0+1) _ _
  rw [contDiffOn_succ_iff_fderiv_of_isOpen (hU.prod hΩ)]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (jointBCFDerivative a b) (U ×ˢ Ω) := by
    apply continuousOn_clm_apply.mpr
    intro w
    simpa only [jointBCFDerivative_apply,Pi.add_apply] using!
      (continuousOn_joint_bcf hΩK (fun z => fderiv ℝ a z w.1)
        (ha'.clm_apply continuousOn_const)).add (hb'.clm_apply continuousOn_const)
  exact hc.congr (fun p hp => (hd p hp).fderiv)
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointLinear ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {Z E F H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance firstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance firstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance secondJetGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance secondJetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
public def jointJetDerivative {K : Set E} (L₀ : H →L[ℝ] (K →ᵇ F))
    (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F))) (u : Z → H) (p : Z × E) :
    Z × E →L[ℝ] F :=
  ((zeroEvalCLM K p.2).comp (L₀.comp (fderiv ℝ u p.1))).coprod
    (boundedZeroExtension (L₁ (u p.1)) p.2)
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
theorem jointJetDerivative_apply {K : Set E} (L₀ : H →L[ℝ] (K →ᵇ F))
    (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F))) (u : Z → H) (p w : Z × E) :
    jointJetDerivative L₀ L₁ u p w =
      boundedZeroExtension (L₀ (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (L₁ (u p.1)) p.2 w.2 := by
  simp only [jointJetDerivative,ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.comp_apply,zeroEvalCLM_apply]
theorem joint_linear_bcf_contDiff_one {U : Set Z} {Ω K : Set E}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (hjet : ∀ v : H, ∀ x ∈ Ω, HasFDerivAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) x)
    (u : Z → H) (hu : ContDiffOn ℝ 1 u U) :
    ContDiffOn ℝ 1 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ Ω) ∧
      ∀ p ∈ U ×ˢ Ω, HasFDerivAt
        (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (jointJetDerivative L₀ L₁ u p) p := by
  have h := joint_bcf_contDiff_one hU hΩ hΩK
    (fun z => L₀ (u z)) (fun z => L₁ (u z))
    (L₀.contDiff.comp_contDiffOn hu) (L₁.continuous.comp_continuousOn hu.continuousOn)
    (fun z hz x hx => hjet (u z) x hx)
  refine ⟨h.1,?_⟩
  intro p hp
  have hu' := ((hu p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun z => L₀ (u z)) p.1 = L₀.comp (fderiv ℝ u p.1) :=
    (L₀.hasFDerivAt.comp p.1 hu'.hasFDerivAt).fderiv
  have hd := h.2 p hp
  simpa only [jointBCFDerivative,he,jointJetDerivative] using hd
theorem joint_linear_bcf_contDiff_two {U : Set Z} {Ω K : Set E}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (L₂ : H →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)))
    (hjet₀ : ∀ v : H, ∀ x ∈ Ω, HasFDerivAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) x)
    (hjet₁ : ∀ v : H, ∀ x ∈ Ω, HasFDerivAt
      (boundedZeroExtension (L₁ v)) (boundedZeroExtension (L₂ v) x) x)
    (u : Z → H) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ Ω) := by
  have hu₁ : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hd := (joint_linear_bcf_contDiff_one hU hΩ hΩK L₀ L₁ hjet₀ u hu₁).2
  change ContDiffOn ℝ (1+1) _ _
  apply contDiffOn_succ_of_fderiv_apply
  · exact fun p hp => (hd p hp).differentiableAt.differentiableWithinAt
  · norm_num
  · intro w
    have hparam : ContDiffOn ℝ 1 (fun z => fderiv ℝ u z w.1) U :=
      (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
    have hA := (joint_linear_bcf_contDiff_one hU hΩ hΩK L₀ L₁ hjet₀
      (fun z => fderiv ℝ u z w.1) hparam).1
    have hB := (joint_linear_bcf_contDiff_one hU hΩ hΩK L₁ L₂ hjet₁ u hu₁).1
    have hsum : ContDiffOn ℝ 1 (fun p : Z × E =>
        boundedZeroExtension (L₀ (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (L₁ (u p.1)) p.2 w.2) (U ×ˢ Ω) :=
      hA.add (hB.clm_apply contDiffOn_const)
    apply hsum.congr
    intro p hp
    rw [(hd p hp).hasFDerivWithinAt.fderivWithin ((hU.prod hΩ).uniqueDiffOn p hp),
      jointJetDerivative_apply]
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJoint ===
section
noncomputable section
open Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance storedFirstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance storedFirstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance storedSecondJetGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance storedSecondJetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance storedJetGroup : NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance
local instance storedJetSpace : NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance
namespace C2Holder
theorem contDiffOn_joint_value (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2) (U ×ˢ Ω) := by
  exact joint_linear_bcf_contDiff_two hU hΩ hΩK
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v x hx => C2Holder.hasFDerivAt_value_extension v hx)
    (fun v x hx => C2Holder.hasFDerivAt_first_extension v hx) u hu
theorem hasFDerivAt_joint_value (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 1 u U)
    (p : Z × E) (hp : p ∈ U ×ˢ Ω) :
    HasFDerivAt (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2)
      (jointJetDerivative (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
        (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α)) u p) p :=
  (joint_linear_bcf_contDiff_one hU hΩ hΩK
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v _ hx => C2Holder.hasFDerivAt_value_extension v hx) u hu).2 p hp
theorem fderiv_joint_value_apply (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 1 u U)
    (p : Z × E) (hp : p ∈ U ×ˢ Ω) (w : Z × E) :
    fderiv ℝ (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2) p w =
      boundedZeroExtension (C2Holder.value (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (C2Holder.firstDerivative (u p.1)) p.2 w.2 := by
  rw [(C2Holder.hasFDerivAt_joint_value hU hΩ u hu p hp).fderiv,jointJetDerivative_apply]
  rfl
theorem contDiffOn_joint_value_smooth (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2) (U ×ˢ Ω) :=
  C2Holder.contDiffOn_joint_value hU hΩ u (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
theorem contDiffOn_joint_value_parameter_derivative (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (w : Z) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (fderiv ℝ u p.1 w)) p.2)
      (U ×ˢ Ω) := by
  exact C2Holder.contDiffOn_joint_value_smooth hU hΩ (fun z => fderiv ℝ u z w)
    ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointParameter ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder
variable {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def parameterDirections (u : Z → H) : List Z → Z → H
  | [] => u
  | w :: ws => fun z => fderiv ℝ (parameterDirections u ws) z w
theorem contDiffOn_parameterDirections {U : Set Z} (hU : IsOpen U)
    (u : Z → H) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z) :
    ContDiffOn ℝ ∞ (parameterDirections u ws) U := by
  induction ws with
  | nil => exact hu
  | cons w ws ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
variable {E F : Type*} [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace C2Holder
theorem contDiffOn_joint_value_parameterDirections
    {U : Set Z} {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z) :
    ContDiffOn ℝ 2 (fun p : Z × E =>
      boundedZeroExtension (C2Holder.value (parameterDirections u ws p.1)) p.2) (U ×ˢ Ω) :=
  C2Holder.contDiffOn_joint_value_smooth hU hΩ (parameterDirections u ws)
    (contDiffOn_parameterDirections hU u hu ws)
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.ParameterExtraction ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z T H : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def tensorEvaluation (N : ℕ) (v : Fin N → Z) :
    ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i, ‖v i‖) (fun A ↦ by
      change ‖A v‖ ≤ (∏ i, ‖v i‖) * ‖A‖
      simpa only [mul_comm] using A.le_opNorm v)
theorem contDiffOn_mixed_derivative {W : Set Z} (hW : IsOpen W)
    {U : Z → H} (hU : ContDiffOn ℝ ∞ U W) (N : ℕ) (v : Fin N → Z) :
    ContDiffOn ℝ ∞ (fun z ↦ iteratedFDeriv ℝ N U z v) W := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ N U) z :=
    ((hU z hz).contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (m := ∞) (WithTop.coe_le_coe.mpr (le_top : (⊤ + (N : ℕ∞) : ℕ∞) ≤ ⊤))
  exact ((ParameterDeformation.tensorEvaluation N v).contDiff.contDiffAt.comp z hd).contDiffWithinAt
variable {E F : Type*} [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem contDiffOn_joint_mixed_parameter_value
    {S : Set Z} {W : Set (Z × T)} (hS : IsOpen S) (hW : IsOpen W)
    (hSW : ∀ z ∈ S, (z,(0:T)) ∈ W)
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ} (hΩ : IsOpen Ω)
    (U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (hU : ContDiffOn ℝ ∞ U W)
    (N : ℕ) (v : Fin N → Z × T) :
    ContDiffOn ℝ 2 (fun p : Z × E ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension
      (OAI.Analysis.Normed.Function.Holder.C2Holder.value (iteratedFDeriv ℝ N U (p.1,0) v)) p.2) (S ×ˢ Ω) := by
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_joint_value_smooth hS hΩ
    (fun z ↦ iteratedFDeriv ℝ N U (z,0) v)
    ((ParameterDeformation.contDiffOn_mixed_derivative hW hU N v).comp
      (contDiffOn_id.prodMk contDiffOn_const) hSW)
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
theorem value_mixed_parameter_eq_of_germ
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {z : Z}
    (hU : ContDiffAt ℝ ∞ U (z,0)) (x : K)
    (f : Z × T → F)
    (he : (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s)) x) =ᶠ[𝓝 0] f)
    (N : ℕ) (v : Fin N → Z × T) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (iteratedFDeriv ℝ N U (z,0) v) x =
      iteratedFDeriv ℝ N f 0 v := by
  have hlin := ParameterDeformation.iteratedFDeriv_clm_family
    (jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) x) hU N v
  have hshift : iteratedFDeriv ℝ N
      (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s)) x) 0 v =
      iteratedFDeriv ℝ N (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) (z,0) v := by
    have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x) N (z,0) 0
    exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z × T) F ↦ A v)
      (by simpa only [add_zero] using ht)
  exact hlin.symm.trans (hshift.symm.trans
    (congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z × T) F ↦ A v)
      ((he.iteratedFDeriv ℝ N).eq_of_nhds)))
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
theorem contDiffAt_joint_of_translation_family
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × E → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α} {z₀ : Z} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hU : ContDiffAt ℝ ∞ U (z₀,0))
    {f : Z × E → F}
    (he : (fun p : Z × E ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) ⟨x₀,hx₀⟩) =ᶠ[𝓝 (z₀,0)]
      fun p ↦ f (p.1,x₀+p.2)) :
    ContDiffAt ℝ ∞ f (z₀,x₀) := by
  have hs : ContDiffAt ℝ ∞ (fun p : Z × E ↦ f (p.1,x₀+p.2)) (z₀,0) :=
    ((jetValueEvaluation (F := F) (hΩK := hΩK) (α := α) ⟨x₀,hx₀⟩).contDiff.contDiffAt.comp
      (z₀,0) hU).congr_of_eventuallyEq he.symm
  have hm : ContDiffAt ℝ ∞ (fun p : Z × E ↦ (p.1,p.2-x₀)) (z₀,x₀) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hs' : ContDiffAt ℝ ∞ (fun p : Z × E ↦ f (p.1,x₀+p.2))
      ((fun p : Z × E ↦ (p.1,p.2-x₀)) (z₀,x₀)) := by
    simpa only [sub_self] using hs
  simpa only [Function.comp_def,← add_sub_assoc,add_sub_cancel_left,Prod.mk.eta]
    using hs'.comp (z₀,x₀) hm
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem contDiffOn_mixed_chart_parameter
    {S : Set Z} {W : Set (Z × T)} (hS : IsOpen S) (hW : IsOpen W)
    (hSW : ∀ z ∈ S, (z,(0:T)) ∈ W)
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ} (hΩ : IsOpen Ω)
    (U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (hU : ContDiffOn ℝ ∞ U W)
    {Q : Set X} (G : X → E) (hG : ContDiffOn ℝ 2 G Q) (hGQ : MapsTo G Q Ω)
    (f : Z × X → F) (A : T →L[ℝ] X)
    (he : ∀ z ∈ S, ∀ x (hx : x ∈ Q),
      (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s))
        ⟨G x,hΩK (hGQ hx)⟩) =ᶠ[𝓝 0] fun s ↦ f (z+s.1,x+A s.2))
    (N : ℕ) (v : Fin N → Z × T) :
    ContDiffOn ℝ 2 (fun p : Z × X ↦ iteratedFDeriv ℝ N
      (fun s : Z × T ↦ f (p.1+s.1,p.2+A s.2)) 0 v) (S ×ˢ Q) := by
  have hmap : ContDiffOn ℝ 2 (fun p : Z × X ↦ (p.1,G p.2)) (S ×ˢ Q) :=
    contDiffOn_fst.prodMk (hG.comp contDiffOn_snd (fun _ hp ↦ hp.2))
  have hmaps : MapsTo (fun p : Z × X ↦ (p.1,G p.2)) (S ×ˢ Q) (S ×ˢ Ω) :=
    fun _ hp ↦ ⟨hp.1,hGQ hp.2⟩
  apply ((ParameterDeformation.contDiffOn_joint_mixed_parameter_value hS hW hSW hΩ U hU N v).comp hmap hmaps).congr
  intro p hp
  dsimp only [Function.comp_def]
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK (hGQ hp.2))]
  exact (ParameterDeformation.value_mixed_parameter_eq_of_germ
    ((hU (p.1,0) (hSW p.1 hp.1)).contDiffAt (hW.mem_nhds (hSW p.1 hp.1)))
    ⟨G p.2,hΩK (hGQ hp.2)⟩ _ (he p.1 hp.1 p.2 hp.2) N v).symm
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.Interior ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] in
theorem joint_contDiffAt_of_interior_flow
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {U : Z × E → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α} {p₀ : Z} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hU : ContDiffAt ℝ ∞ U (p₀,0))
    {Φ : E × E → E} {f : Z × E → ℝ}
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:E)), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun q : E × E ↦ Φ q) =ᶠ[𝓝 (0,x₀)] fun q ↦ q.2+q.1) :
    ContDiffAt ℝ ∞ f (p₀,x₀) := by
  apply ParameterDeformation.contDiffAt_joint_of_translation_family hx₀ hU
  have ht : Tendsto (fun p : Z × E ↦ (p.2,x₀)) (𝓝 (p₀,0)) (𝓝 (0,x₀)) :=
    (continuous_snd.prodMk continuous_const).tendsto (p₀,0)
  filter_upwards [hvalue,ht.eventually hflow] with p hp hflowp
  rw [hp ⟨x₀,hx₀⟩]
  change f (p.1,Φ (p.2,x₀)) = f (p.1,x₀+p.2)
  rw [hflowp]
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m21 : Prop := OAI.Analysis.Fourier.WavePackets.FourSlotDirichletExistence
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m21
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → OAI.LS_SM.m15 → OAI.LS_SM.m16 → OAI.LS_SM.m17 → OAI.LS_SM.m18 → OAI.LS_SM.m19 → OAI.LS_SM.m20 → OAI.LS_SM.m21 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
