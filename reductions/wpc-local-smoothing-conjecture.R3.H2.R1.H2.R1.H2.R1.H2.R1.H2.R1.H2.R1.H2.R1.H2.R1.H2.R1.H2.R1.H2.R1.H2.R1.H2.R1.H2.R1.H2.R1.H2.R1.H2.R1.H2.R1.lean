import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.FieldData ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance fieldDataFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance fieldDataFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance fieldDataSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fieldDataSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fieldDataThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance fieldDataThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem exists_periodic_field_four_jets
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 4 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R > 0,
      ∃ (V0 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
        (V1 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] F) α)
        (V2 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] F) α)
        (V3 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α),
        ‖V0‖ ≤ R ∧ ‖V1‖ ≤ R ∧ ‖V2‖ ≤ R ∧ ‖V3‖ ≤ R ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V0 x = f x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V1 x = fderiv ℝ f x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V2 x = fderiv ℝ (fderiv ℝ f) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) := by
  have h1 : ContDiff ℝ 3 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) := h2.fderiv_right (by norm_num)
  obtain ⟨V0,hV0⟩ := exists_periodic_holder_field e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨V1,hV1⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _
    (h1.of_le (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨V2,hV2⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _
    (h2.of_le (by norm_num)) hfp.fderiv.fderiv hα hα1
  obtain ⟨V3,hV3⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _ h3
    hfp.fderiv.fderiv.fderiv hα hα1
  refine ⟨1+‖V0‖+‖V1‖+‖V2‖+‖V3‖,by positivity,V0,V1,V2,V3,?_,?_,?_,?_,hV0,hV1,hV2,hV3⟩
  all_goals linarith [norm_nonneg V0,norm_nonneg V1,norm_nonneg V2,norm_nonneg V3]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.CoefficientActual ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap
variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local instance : NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  coefficientJetMatrixValueGroup
local instance : NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  coefficientJetMatrixValueSpace
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := coefficientJetFirstGroup'
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := coefficientJetFirstSpace'
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := coefficientJetSecondGroup'
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := coefficientJetSecondSpace'
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := coefficientJetThirdGroup'
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := coefficientJetThirdSpace'
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  coefficientJetMatrixGroup
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  coefficientJetMatrixSpace
theorem exists_actual_mooreCoefficient_jet_holder_bound {R : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (CoordinateSpace n 4) → ℝ), ContDiff ℝ 3 u → ∀ (ι : X → (CoordinateSpace n 4))
      (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α)
      (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) →
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (ι x))) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ
          (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (ι x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_mooreCoefficient_jet_holder_bound (n := n) (X := X) hα hR
  refine ⟨C,hC,?_⟩
  intro u hu ι U2 U3 hU2 hU3 eU2 eU3
  obtain ⟨A,DA,eA,eDA,nA,nDA⟩ := hbound U2 U3 hU2 hU3
  refine ⟨A,DA,?_,?_,nA,nDA⟩
  · intro x
    rw [eA x,eU2 x,mooreCoefficientJetMap_actual]
  · intro x
    refine (eDA x).trans ?_
    rw [eU2 x, eU3 x, mooreCoefficientDerivativeJetMap_actual u hu]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.SourceJet ===
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
private theorem hasFDerivAt_seven
    {V A B C D F G H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : V → A} {b : V → B} {c : V → C} {d : V → D}
    {f : V → F} {g : V → G} {h : V → H}
    {a' : V →L[ℝ] A} {b' : V →L[ℝ] B} {c' : V →L[ℝ] C} {d' : V →L[ℝ] D}
    {f' : V →L[ℝ] F} {g' : V →L[ℝ] G} {h' : V →L[ℝ] H} {x : V}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x)
    (hd : HasFDerivAt d d' x) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => (((a y, b y), (c y, d y)), ((f y, g y), h y)))
      (((a'.prod b').prod (c'.prod d')).prod ((f'.prod g').prod h')) x :=
  ((ha.prodMk hb).prodMk (hc.prodMk hd)).prodMk ((hf.prodMk hg).prodMk hh)
local instance sourceJetCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance sourceJetCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance sourceJetCLMAdd (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    AddCommGroup (E →L[ℝ] F) := inferInstance
local instance sourceJetCLMModule (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance sourceJetEuclideanAdd : AddCommGroup (EuclideanSpace ℝ I) := inferInstance
local instance sourceJetEuclideanModule : Module ℝ (EuclideanSpace ℝ I) := inferInstance
local instance sourceJetScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetVector1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetVector1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetVector2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetVector2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetVector3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetVector3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetScalarFirstAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalarSecondAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceJetVectorFirstAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetVectorSecondAdd : AddCommMonoid ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetLeftAdd :
    AddCommMonoid ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetRightAdd :
    AddCommMonoid ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
local instance sourceJetLeftGroup :
    NormedAddCommGroup ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetLeftSpace :
    NormedSpace ℝ ((Matrix I I ℝ × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) × (EuclideanSpace ℝ I)) := inferInstance
local instance sourceJetRightGroup :
    NormedAddCommGroup ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
local instance sourceJetRightSpace :
    NormedSpace ℝ ((((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) × ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))) × ((EuclideanSpace ℝ I) →L[ℝ] ℝ)) := inferInstance
public abbrev FirstFieldJet (I : Type*) [Fintype I] :=
  ((Matrix I I ℝ × (EuclideanSpace ℝ I →L[ℝ] ℝ)) ×
    ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) × EuclideanSpace ℝ I)) ×
    (((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)) ×
      (EuclideanSpace ℝ I →L[ℝ] ℝ))
local instance sourceJetFullGroup : NormedAddCommGroup (FirstFieldJet I) := inferInstance
local instance sourceJetFullSpace : NormedSpace ℝ (FirstFieldJet I) := inferInstance
public def firstFieldExpression (z : FirstFieldJet I) : ℝ :=
  z.2.2 z.1.2.2 + ∑ i : I, ∑ j : I, z.1.1.1 i j *
    (z.1.2.1 (EuclideanSpace.single i 1) (z.2.1.1 (EuclideanSpace.single j 1)) +
      z.1.2.1 (EuclideanSpace.single j 1) (z.2.1.1 (EuclideanSpace.single i 1)) +
      z.1.1.2 (z.2.1.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
theorem contDiff_firstFieldExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (firstFieldExpression (I := I)) := by
  unfold firstFieldExpression
  fun_prop
public def firstFieldJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ) (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) :
    FirstFieldJet I :=
  (((A x, fderiv ℝ u x), (fderiv ℝ (fderiv ℝ u) x, T x)),
    ((fderiv ℝ T x, fderiv ℝ (fderiv ℝ T) x), fderiv ℝ f x))
@[simp] theorem firstFieldExpression_jet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ)
    (u f : (EuclideanSpace ℝ I) → ℝ) (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) :
    firstFieldExpression (firstFieldJet A u f T x) =
      OAI.Analysis.PDE.Elliptic.fieldDerivative f T x + indexedFieldCorrection A u T x := rfl
public def firstFieldJetDifferential (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) : (EuclideanSpace ℝ I) →L[ℝ] FirstFieldJet I :=
  (((fderiv ℝ A x).prod (fderiv ℝ (fderiv ℝ u) x)).prod
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x).prod (fderiv ℝ T x))).prod
      (((fderiv ℝ (fderiv ℝ T) x).prod (fderiv ℝ (fderiv ℝ (fderiv ℝ T)) x)).prod
        (fderiv ℝ (fderiv ℝ f) x))
omit [DecidableEq I] in
theorem hasFDerivAt_firstFieldJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    HasFDerivAt (firstFieldJet A u f T) (firstFieldJetDifferential A u f T x) x := by
  have hu1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hu2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu1.fderiv_right (by norm_num)
  have hT1 : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hT2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hT1.fderiv_right (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact hasFDerivAt_seven (hA.differentiable one_ne_zero x).hasFDerivAt
    (hu1.differentiable (by norm_num) x).hasFDerivAt
    (hu2.differentiable one_ne_zero x).hasFDerivAt
    (hT.differentiable (by norm_num) x).hasFDerivAt
    (hT1.differentiable (by norm_num) x).hasFDerivAt
    (hT2.differentiable one_ne_zero x).hasFDerivAt
    (hf1.differentiable one_ne_zero x).hasFDerivAt
theorem first_field_source_derivative (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => OAI.Analysis.PDE.Elliptic.fieldDerivative f T y + indexedFieldCorrection A u T y) S x =
      fderiv ℝ firstFieldExpression (firstFieldJet A u f T x)
        (firstFieldJetDifferential A u f T x (S x)) := by
  have h := ((contDiff_firstFieldExpression (I := I) 1).differentiable one_ne_zero
    (firstFieldJet A u f T x)).hasFDerivAt.comp x
      (hasFDerivAt_firstFieldJet A u f T hA hu hf hT x)
  exact congrArg (fun L : (EuclideanSpace ℝ I) →L[ℝ] ℝ => L (S x)) h.fderiv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.SourceExpression ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
local instance secondSourceCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance secondSourceCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance sourceExprMatrixValueGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance sourceExprMatrixValueSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance sourceExprScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceExprScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceExprVector1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceExprVector1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceExprVector2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceExprVector2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceExprVector3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceExprVector3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceExprMatrixGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance sourceExprMatrixSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance sourceExprFirstGroup : NormedAddCommGroup (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceExprFirstSpace : NormedSpace ℝ (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceExprFirstDualGroup : NormedAddCommGroup (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
local instance sourceExprFirstDualSpace : NormedSpace ℝ (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedSpace
public def fieldFirstExpression (z : FirstFieldJet I) (v : (EuclideanSpace ℝ I)) : ℝ :=
  z.1.1.2 (z.2.1.1 v) + z.1.2.1 v z.1.2.2
public def fieldSecondExpression (z : FirstFieldJet I) (U : (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ)
    (v w : (EuclideanSpace ℝ I)) : ℝ :=
  U v w z.1.2.2 + z.1.2.1 v (z.2.1.1 w) + z.1.2.1 w (z.2.1.1 v) +
    z.1.1.2 (z.2.1.2 v w)
omit [DecidableEq I] in
theorem contDiff_fieldFirstExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {v : V → (EuclideanSpace ℝ I)} (hz : ContDiff ℝ k z) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun x => fieldFirstExpression (z x) (v x)) := by
  unfold fieldFirstExpression
  fun_prop
omit [DecidableEq I] in
theorem contDiff_fieldSecondExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {U : V → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ}
    {v w : V → (EuclideanSpace ℝ I)} (hz : ContDiff ℝ k z) (hU : ContDiff ℝ k U)
    (hv : ContDiff ℝ k v) (hw : ContDiff ℝ k w) :
    ContDiff ℝ k (fun x => fieldSecondExpression (z x) (U x) (v x) (w x)) := by
  unfold fieldSecondExpression
  fun_prop
public abbrev SecondFieldRestJet (I : Type*) [Fintype I] :=
  ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ)) ×
    (EuclideanSpace ℝ I × ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)))
local instance sourceExprRestGroup : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceExprRestSpace : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
public def fieldCommutatorExpression (z : FirstFieldJet I) (q : SecondFieldRestJet I) : ℝ :=
  (∑ i : I, ∑ j : I, z.1.1.1 i j *
    (fieldSecondExpression z q.1.1 (EuclideanSpace.single i 1)
        (q.2.2.1 (EuclideanSpace.single j 1)) +
      fieldSecondExpression z q.1.1 (EuclideanSpace.single j 1)
        (q.2.2.1 (EuclideanSpace.single i 1)) +
      fieldFirstExpression z (q.2.2.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) -
    ∑ i : I, ∑ j : I, (q.1.2 q.2.1) i j *
      fieldSecondExpression z q.1.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem contDiff_fieldCommutatorExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {q : V → SecondFieldRestJet I}
    (hz : ContDiff ℝ k z) (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (fun x => fieldCommutatorExpression (z x) (q x)) := by
  unfold fieldCommutatorExpression
  have h1 := contDiff_fst.comp (contDiff_fst.comp hz)
  have hq1 := contDiff_fst.comp hq
  have hq11 := contDiff_fst.comp hq1
  have hq12 := contDiff_snd.comp hq1
  have hq2 := contDiff_snd.comp hq
  have hq21 := contDiff_fst.comp hq2
  have hq22 := contDiff_snd.comp hq2
  have hq221 := contDiff_fst.comp hq22
  have hq222 := contDiff_snd.comp hq22
  refine (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  · refine (contDiff_pi.mp (contDiff_pi.mp (contDiff_fst.comp h1) i) j).mul ?_
    refine ((contDiff_fieldSecondExpression hz hq11 contDiff_const (hq221.clm_apply contDiff_const)).add
      (contDiff_fieldSecondExpression hz hq11 contDiff_const (hq221.clm_apply contDiff_const))).add
      (contDiff_fieldFirstExpression hz ((hq222.clm_apply contDiff_const).clm_apply contDiff_const))
  · refine (contDiff_pi.mp (contDiff_pi.mp (hq12.clm_apply hq21) i) j).mul ?_
    exact contDiff_fieldSecondExpression hz hq11 contDiff_const contDiff_const
public abbrev SecondFieldSourceJet (I : Type*) [Fintype I] :=
  (FirstFieldJet I × FirstFieldJet I) × SecondFieldRestJet I
local instance sourceExprFullGroup : NormedAddCommGroup (SecondFieldSourceJet I) := inferInstance
local instance sourceExprFullSpace : NormedSpace ℝ (SecondFieldSourceJet I) := inferInstance
public def secondFieldExpression (z : SecondFieldSourceJet I) : ℝ :=
  fderiv ℝ firstFieldExpression z.1.1 z.1.2 + fieldCommutatorExpression z.1.1 z.2
theorem contDiff_secondFieldExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (secondFieldExpression (I := I)) := by
  have hD : ContDiff ℝ k (fderiv ℝ (firstFieldExpression (I := I))) :=
    (contDiff_firstFieldExpression (I := I) (k + 1)).fderiv_right (m := k) le_rfl
  unfold secondFieldExpression
  apply ContDiff.add
  · exact (hD.comp (contDiff_fst.comp contDiff_fst)).clm_apply
      (contDiff_snd.comp contDiff_fst)
  · exact contDiff_fieldCommutatorExpression (contDiff_fst.comp contDiff_fst) contDiff_snd
public def secondFieldRestJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u : (EuclideanSpace ℝ I) → ℝ) (S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I))
    (x : (EuclideanSpace ℝ I)) : SecondFieldRestJet I :=
  ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x, fderiv ℝ A x),
    (S x, (fderiv ℝ S x, fderiv ℝ (fderiv ℝ S) x)))
theorem fieldCommutatorExpression_jet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hT : ContDiff ℝ 2 T) (x : (EuclideanSpace ℝ I)) :
    fieldCommutatorExpression (firstFieldJet A u f T x) (secondFieldRestJet A u S x) =
      indexedFieldCommutator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x := by
  have hAe (i j : I) :
      fderiv ℝ (fun y => A y i j) x (S x) = (fderiv ℝ A x (S x)) i j := by
    rw [fderiv_apply ((contDiff_pi.mp hA i).differentiable one_ne_zero x) j,
      fderiv_apply (hA.differentiable one_ne_zero x) i]
    rfl
  unfold fieldCommutatorExpression indexedFieldCommutator indexedFieldCorrection
    indexedNondivergenceOperator
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT, OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT]
    have h1 := OAI.Analysis.PDE.Elliptic.directionalDerivative_fieldDerivative (hu.of_le (by norm_num))
      (hT.differentiable (by norm_num))
      (fderiv ℝ (fderiv ℝ S) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x
    exact congrArg (fun z => A x i j *
      (fieldSecondExpression (firstFieldJet A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single i 1)
        (fderiv ℝ S x (EuclideanSpace.single j 1)) +
      fieldSecondExpression (firstFieldJet A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single j 1)
        (fderiv ℝ S x (EuclideanSpace.single i 1)) + z)) h1.symm
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT]
    change (fderiv ℝ A x (S x)) i j * _ = fderiv ℝ (fun y => A y i j) x (S x) * _
    rw [hAe]
    rfl
public def secondFieldSourceJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) : SecondFieldSourceJet I :=
  ((firstFieldJet A u f T x, firstFieldJetDifferential A u f T x (S x)),
    secondFieldRestJet A u S x)
theorem secondFieldExpression_jet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    secondFieldExpression (secondFieldSourceJet A u f T S x) =
      OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => OAI.Analysis.PDE.Elliptic.fieldDerivative f T y + indexedFieldCorrection A u T y) S x +
        indexedFieldCommutator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x := by
  change fderiv ℝ firstFieldExpression (firstFieldJet A u f T x)
    (firstFieldJetDifferential A u f T x (S x)) +
    fieldCommutatorExpression (firstFieldJet A u f T x) (secondFieldRestJet A u S x) = _
  rw [← first_field_source_derivative A u f T S hA hu hf hT,
    fieldCommutatorExpression_jet A u f T S hA hu (hT.of_le (by norm_num))]
theorem mooreSecondFieldForcing_eq_expression {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T)
    (x : CoordinateSpace n 4) :
    mooreSecondFieldForcing u f T S x = secondFieldExpression
      (secondFieldSourceJet (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
        u f T S x) := by
  exact (secondFieldExpression_jet _ u f T S
    ((contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hu))
    hu hf hT x).symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.SourceBound ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap
variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
public abbrev sourceBoundMatrixValueGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance : NormedAddCommGroup (Matrix I I ℝ) := sourceBoundMatrixValueGroup
public abbrev sourceBoundMatrixValueSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance : NormedSpace ℝ (Matrix I I ℝ) := sourceBoundMatrixValueSpace
local instance sourceBoundScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundVector1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundVector1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundVector2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundVector2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundVector3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundVector3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundMatrixGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance sourceBoundMatrixSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance sourceBoundFirstGroup : NormedAddCommGroup (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundFirstSpace : NormedSpace ℝ (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundRestGroup : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundRestSpace : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundFullGroup : NormedAddCommGroup (SecondFieldSourceJet I) := inferInstance
local instance sourceBoundFullSpace : NormedSpace ℝ (SecondFieldSourceJet I) := inferInstance
local instance sourceBoundScalar1Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance sourceBoundVector1Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundVector2Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance sourceBoundMatrixProper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
local instance sourceBoundFirstProper : ProperSpace (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundRestProper : ProperSpace (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundFullProper : ProperSpace (SecondFieldSourceJet I) := inferInstance
public def firstFieldJetHolder
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α)
    (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X (FirstFieldJet I) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair A U1) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U2 T0)) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair T1 T2) F1)
omit [DecidableEq I] in
theorem norm_firstFieldJetHolder_le (hα : 0 ≤ α) {R : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α)
    (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R) (hT0 : ‖T0‖ ≤ R)
    (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R) (hF1 : ‖F1‖ ≤ R) :
    ‖firstFieldJetHolder A U1 U2 T0 T1 T2 F1‖ ≤ R :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hA hU1) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hT0))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hT1 hT2) hF1)
public def secondFieldJetHolder (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet I) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (firstFieldJetHolder A U1 U2 T0 T1 T2 F1)
    (firstFieldJetHolder (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U3 S0)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T1 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T3 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα F2 S0)))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U3 DA) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair S0 (OAI.Analysis.Normed.Function.Holder.HolderMap.pair S1 S2)))
omit [DecidableEq I] in
theorem norm_secondFieldJetHolder_le (hα : 0 ≤ α) {R : ℝ} (hR : 1 ≤ R)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hDA : ‖DA‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R)
    (hU3 : ‖U3‖ ≤ R) (hT0 : ‖T0‖ ≤ R) (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R)
    (hT3 : ‖T3‖ ≤ R) (hS0 : ‖S0‖ ≤ R) (hS1 : ‖S1‖ ≤ R) (hS2 : ‖S2‖ ≤ R)
    (hF1 : ‖F1‖ ≤ R) (hF2 : ‖F2‖ ≤ R) :
    ‖secondFieldJetHolder hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2‖ ≤ 2 * R ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hRR : R ≤ 2 * R ^ 2 := by nlinarith
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
    · exact (norm_firstFieldJetHolder_le hα A U1 U2 T0 T1 T2 F1
        hA hU1 hU2 hT0 hT1 hT2 hF1).trans hRR
    · have h1 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 DA S0 hDA hS0
      have h2 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 U2 S0 hU2 hS0
      have h3 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 U3 S0 hU3 hS0
      have h4 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T1 S0 hT1 hS0
      have h5 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T2 S0 hT2 hS0
      have h6 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T3 S0 hT3 hS0
      have h7 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 F2 S0 hF2 hS0
      exact norm_firstFieldJetHolder_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U2 S0)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U3 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T1 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T3 S0)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα F2 S0) h1 h2 h3 h4 h5 h6 h7
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU3 hDA)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hS0 (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hS1 hS2))).trans hRR
theorem exists_secondFieldExpression_holder_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet I) α, ‖J‖ ≤ R →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = secondFieldExpression (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := @OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound X (SecondFieldSourceJet I) ℝ
    _ sourceBoundFullGroup sourceBoundFullSpace sourceBoundFullProper _ _ α
    (secondFieldExpression (I := I)) (contDiff_secondFieldExpression (I := I) 1) hα R hR
  refine ⟨C * (1 + R), by positivity, ?_⟩
  intro J hJ
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  exact ⟨F, hF, hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩
end OAI.Analysis.PDE.Dirichlet

end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.SourceActual ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap
variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
local instance : NormedAddCommGroup (Matrix I I ℝ) := sourceBoundMatrixValueGroup
local instance : NormedSpace ℝ (Matrix I I ℝ) := sourceBoundMatrixValueSpace
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := sourceBoundScalar1Group
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := sourceBoundScalar1Space
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := sourceBoundScalar2Group
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := sourceBoundScalar2Space
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := sourceBoundScalar3Group
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := sourceBoundScalar3Space
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := sourceBoundVector1Group
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := sourceBoundVector1Space
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := sourceBoundVector2Group
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := sourceBoundVector2Space
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := sourceBoundVector3Group
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := sourceBoundVector3Space
local instance : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) := sourceBoundMatrixGroup
local instance : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) := sourceBoundMatrixSpace
local instance : NormedAddCommGroup (FirstFieldJet I) := sourceBoundFirstGroup
local instance : NormedSpace ℝ (FirstFieldJet I) := sourceBoundFirstSpace
local instance : NormedAddCommGroup (SecondFieldRestJet I) := sourceBoundRestGroup
local instance : NormedSpace ℝ (SecondFieldRestJet I) := sourceBoundRestSpace
local instance : NormedAddCommGroup (SecondFieldSourceJet I) := sourceBoundFullGroup
local instance : NormedSpace ℝ (SecondFieldSourceJet I) := sourceBoundFullSpace
omit [DecidableEq I] in
theorem secondFieldJetHolder_actual (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ) (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : X) (y : (EuclideanSpace ℝ I))
    (hA : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a y) (hDA : OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ a y)
    (hU1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U1 x = fderiv ℝ u y) (hU2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ u) y)
    (hU3 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y)
    (hT0 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T0 x = T y) (hT1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T1 x = fderiv ℝ T y)
    (hT2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T2 x = fderiv ℝ (fderiv ℝ T) y)
    (hT3 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) y)
    (hS0 : OAI.Analysis.Normed.Function.Holder.HolderMap.value S0 x = S y) (hS1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value S1 x = fderiv ℝ S y)
    (hS2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value S2 x = fderiv ℝ (fderiv ℝ S) y)
    (hF1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value F1 x = fderiv ℝ f y) (hF2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value F2 x = fderiv ℝ (fderiv ℝ f) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F := SecondFieldSourceJet I)
      (secondFieldJetHolder (I := I) (X := X) hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2) x =
      secondFieldSourceJet a u f T S y := by
  have he : OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) x = (fderiv ℝ a y) (S y) := by
    change (OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value S0 x) = _
    rw [hDA,hS0]
  simp only [secondFieldJetHolder, firstFieldJetHolder, OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair, OAI.Analysis.Normed.Function.Holder.HolderMap.value_action,
    he, hA, hDA, hU1, hU2, hU3, hT0, hT1, hT2, hT3, hS0, hS1, hS2, hF1, hF2,
    secondFieldSourceJet, firstFieldJet, firstFieldJetDifferential, secondFieldRestJet,
    ContinuousLinearMap.prod_apply]
theorem exists_moore_second_source_bound_of_jet {n : ℕ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u f : CoordinateSpace n 4 → ℝ)
        (T S : CoordinateSpace n 4 → CoordinateSpace n 4),
        ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T →
        ∀ (ι : X → CoordinateSpace n 4)
          (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet (Fin n × Fin 4)) α), ‖J‖ ≤ R →
          (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = secondFieldSourceJet
            (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
              u f T S (ι x)) →
          ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
            (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_secondFieldExpression_holder_bound
    (I := Fin n × Fin 4) (X := X) hα hR
  refine ⟨C, hC, ?_⟩
  intro u f T S hu hf hT ι J hJ hval
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  refine ⟨F, ?_, hFn⟩
  intro x
  rw [hF x, hval x, ← mooreSecondFieldForcing_eq_expression u f T S hu hf hT]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.SourceUniform ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap
variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local instance : NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := sourceBoundMatrixValueGroup
local instance : NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := sourceBoundMatrixValueSpace
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := sourceBoundScalar1Group
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := sourceBoundScalar1Space
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := sourceBoundScalar2Group
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := sourceBoundScalar2Space
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := sourceBoundScalar3Group
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := sourceBoundScalar3Space
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := sourceBoundVector1Group
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := sourceBoundVector1Space
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := sourceBoundVector2Group
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := sourceBoundVector2Space
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := sourceBoundVector3Group
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := sourceBoundVector3Space
local instance : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := sourceBoundMatrixGroup
local instance : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := sourceBoundMatrixSpace
local instance : NormedAddCommGroup (FirstFieldJet (Fin n × Fin 4)) := sourceBoundFirstGroup
local instance : NormedSpace ℝ (FirstFieldJet (Fin n × Fin 4)) := sourceBoundFirstSpace
local instance : NormedAddCommGroup (SecondFieldRestJet (Fin n × Fin 4)) := sourceBoundRestGroup
local instance : NormedSpace ℝ (SecondFieldRestJet (Fin n × Fin 4)) := sourceBoundRestSpace
local instance : NormedAddCommGroup (SecondFieldSourceJet (Fin n × Fin 4)) := sourceBoundFullGroup
local instance : NormedSpace ℝ (SecondFieldSourceJet (Fin n × Fin 4)) := sourceBoundFullSpace

public structure SecondSourceData (n : ℕ) (X : Type) [MetricSpace X] (α : ℝ) where
  U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] ℝ) α
  U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
  U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
  T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4) α
  T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4) α
  S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] ℝ) α
  F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
public def SecondSourceData.Bounded (a : SecondSourceData n X α) (R : ℝ) : Prop :=
  ‖a.U1‖ ≤ R ∧ ‖a.U2‖ ≤ R ∧ ‖a.U3‖ ≤ R ∧
  ‖a.T0‖ ≤ R ∧ ‖a.T1‖ ≤ R ∧ ‖a.T2‖ ≤ R ∧ ‖a.T3‖ ≤ R ∧
  ‖a.S0‖ ≤ R ∧ ‖a.S1‖ ≤ R ∧ ‖a.S2‖ ≤ R ∧ ‖a.F1‖ ≤ R ∧ ‖a.F2‖ ≤ R
public def SecondSourceData.Realizes (a : SecondSourceData n X α)
    (u f : (CoordinateSpace n 4) → ℝ) (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (ι : X → (CoordinateSpace n 4)) : Prop :=
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U1 x = fderiv ℝ u (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T0 x = T (ι x)) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T1 x = fderiv ℝ T (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T2 x = fderiv ℝ (fderiv ℝ T) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S0 x = S (ι x)) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S1 x = fderiv ℝ S (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S2 x = fderiv ℝ (fderiv ℝ S) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.F1 x = fderiv ℝ f (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.F2 x = fderiv ℝ (fderiv ℝ f) (ι x))
theorem SecondSourceData.Bounded.mono {a : SecondSourceData n X α} {R Q : ℝ}
    (h : a.Bounded R) (hRQ : R ≤ Q) : a.Bounded Q := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact ⟨h1.trans hRQ,h2.trans hRQ,h3.trans hRQ,h4.trans hRQ,h5.trans hRQ,h6.trans hRQ,
    h7.trans hRQ,h8.trans hRQ,h9.trans hRQ,h10.trans hRQ,h11.trans hRQ,h12.trans hRQ⟩
public def SecondSourceData.jet (a : SecondSourceData n X α) (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet (Fin n × Fin 4)) α :=
  secondFieldJetHolder hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3 a.S0 a.S1 a.S2 a.F1 a.F2
theorem SecondSourceData.norm_jet_le (a : SecondSourceData n X α) (hα : 0 ≤ α)
    {Q : ℝ} (hQ : 1 ≤ Q) (ha : a.Bounded Q)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (hA : ‖A‖ ≤ Q) (hDA : ‖DA‖ ≤ Q) : ‖a.jet hα A DA‖ ≤ 2*Q^2 := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact norm_secondFieldJetHolder_le hα hQ A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 hA hDA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
theorem SecondSourceData.jet_actual (a : SecondSourceData n X α) (hα : 0 ≤ α)
    (u f : (CoordinateSpace n 4) → ℝ) (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (ι : X → (CoordinateSpace n 4)) (ha : a.Realizes u f T S ι)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (eA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (ι x)))
    (eDA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ
      (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (ι x)) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F := SecondFieldSourceJet (Fin n × Fin 4)) (a.jet hα A DA) x = secondFieldSourceJet
      (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u f T S (ι x) := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact secondFieldJetHolder_actual hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 _ u f T S x (ι x)
    (eA x) (eDA x) (h1 x) (h2 x) (h3 x) (h4 x) (h5 x) (h6 x) (h7 x)
    (h8 x) (h9 x) (h10 x) (h11 x) (h12 x)
theorem exists_uniform_moore_second_source_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : (CoordinateSpace n 4) → ℝ) (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)),
      ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T → ∀ (ι : X → (CoordinateSpace n 4))
      (a : SecondSourceData n X α), a.Bounded R → a.Realizes u f T S ι →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨B,hB,hcoef⟩ := exists_actual_mooreCoefficient_jet_holder_bound (n := n) (X := X) hα hR
  let Q := 1 + R + B
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hRQ : R ≤ Q := by dsimp [Q]; linarith
  have hBQ : B ≤ Q := by dsimp [Q]; linarith
  obtain ⟨C,hC,hsource⟩ := exists_moore_second_source_bound_of_jet (n := n) (X := X)
    hα (show 0 ≤ 2 * Q^2 by positivity)
  refine ⟨C,hC,?_⟩
  intro u f T S hu hf hT ι a ha ea
  obtain ⟨A,DA,eA,eDA,hA,hDA⟩ :=
    hcoef u hu ι a.U2 a.U3 ha.2.1 ha.2.2.1 ea.2.1 ea.2.2.1
  exact hsource u f T S hu hf hT ι (a.jet hα A DA)
    (a.norm_jet_le hα hQ (ha.mono hRQ) A DA (hA.trans hBQ) (hDA.trans hBQ))
    (a.jet_actual hα u f T S ι ea A DA eA eDA)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.PathSource ===
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance psG1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance psS1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance psG2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance psS2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance psG3 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance psS3 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance psV1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance psW1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance psV2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance psW2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance psV3 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance psW3 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_field_forcing
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S) :
    ∃ C > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ d.exponent,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing (fun y => B₀ y+s.u y)
          (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨R0,hR0,hjet⟩ := d.uniform_lower_jet_fields hn e lat hK hr hB₀
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) hrp hBp hp₀ hp₁
    hbounded hne hreg hpos₀ hpos₁
  obtain ⟨RT,hRT,T0,T1,T2,T3,nT0,nT1,nT2,nT3,eT0,eT1,eT2,eT3⟩ :=
    exists_periodic_field_four_jets e lat hK hr.continuous hrp hbounded T hT hTp
      d.exponent_pos.le d.exponent_lt_one.le
  obtain ⟨RS,hRS,S0,S1,S2,S3,nS0,nS1,nS2,nS3,eS0,eS1,eS2,eS3⟩ :=
    exists_periodic_field_four_jets e lat hK hr.continuous hrp hbounded S hS hSp
      d.exponent_pos.le d.exponent_lt_one.le
  obtain ⟨RF,hRF,hF2⟩ := exists_densityPath_hessian_holder e lat hK hr.continuous hrp hbounded
    F₀ F₁ hF₀ hF₁ hp₀ hp₁ d.exponent_pos.le d.exponent_lt_one.le
  let R := R0+RT+RS+RF+d.densityBound
  have hdB := d.densityBound_nonneg
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h0R : R0 ≤ R := by dsimp [R]; linarith
  have hTR : RT ≤ R := by dsimp [R]; linarith
  have hSR : RS ≤ R := by dsimp [R]; linarith
  have hFR : RF ≤ R := by dsimp [R]; linarith
  have hBR : d.densityBound ≤ R := by dsimp [R]; linarith
  obtain ⟨C,hC,hsource⟩ := exists_uniform_moore_second_source_bound (n := n)
    (X := {x | r x ≤ 0}) d.exponent_pos.le hR
  refine ⟨C+1,by linarith,?_⟩
  intro s
  obtain ⟨U1,U2,U3,nU1,nU2,nU3,eU1,eU2,eU3⟩ := hjet s
  obtain ⟨H2,eH2,nH2⟩ := hF2 s.t s.parameter
  have hf : ContDiff ℝ 2 (densityPath F₀ F₁ s.t) :=
    contDiff_densityPath (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) s.t
  obtain ⟨H1,eH1,nH1⟩ := exists_holder_field_of_continuous_bounds d.exponent_pos.le hdB
    (fun x : {x | r x ≤ 0} => fderiv ℝ (densityPath F₀ F₁ s.t) x)
    ((hf.continuous_fderiv (by norm_num)).comp continuous_subtype_val)
    (fun x => d.density_norm s.t s.parameter x x.property)
    (fun x y => d.density_holder s.t s.parameter x x.property y y.property)
  obtain ⟨F,eF,nF⟩ := hsource (fun y => B₀ y+s.u y) (densityPath F₀ F₁ s.t) T S
    ((hB₀.add s.smooth).of_le (by norm_num)) hf (hT.of_le (by norm_num)) Subtype.val
    ⟨U1,U2,U3,T0,T1,T2,T3,S0,S1,S2,H1,H2⟩
    ⟨nU1.trans h0R,nU2.trans h0R,nU3.trans h0R,
      nT0.trans hTR,nT1.trans hTR,nT2.trans hTR,nT3.trans hTR,
      nS0.trans hSR,nS1.trans hSR,nS2.trans hSR,nH1.trans hBR,nH2.trans hFR⟩
    ⟨eU1,eU2,eU3,eT0,eT1,eT2,eT3,eS0,eS1,eS2,eH1,eH2⟩
  exact ⟨F,eF,nF.trans (by linarith)⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.PathBackground ===
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pbG1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pbS1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pbG2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pbS2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pbV1 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance pbW1 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance pbV2 : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
local instance pbW2 : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_background_forcing
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S) :
    ∃ C > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hsource⟩ := d.uniform_second_field_forcing hn e lat hK hr
    (hB₀.of_le (by norm_num)) hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ T S hT hS hTp hSp
  let w := OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B₀ T) S
  have hw : ContDiff ℝ 3 w := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB₀ hT (by norm_num)) (hS.of_le (by norm_num)) (by norm_num)
  have hwp : LatticePeriodic e lat w := (hBp.fieldDerivative hTp).fieldDerivative hSp
  obtain ⟨W,eW⟩ := exists_periodic_holder_field e lat hK hr.continuous hrp hbounded
    (fderiv ℝ (fderiv ℝ w)) ((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hwp.fderiv.fderiv d.exponent_pos.le d.exponent_lt_one.le
  let R := d.normBound+‖W‖
  have hdN := d.normBound_pos
  have hR : 0 ≤ R := add_nonneg hdN.le (norm_nonneg W)
  obtain ⟨B,hB,htrace⟩ := exists_moore_trace_holder_bound (n := n)
    (X := {x | r x ≤ 0}) d.exponent_pos.le hR
  refine ⟨C+B,add_pos_of_pos_of_nonneg hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  let U2 := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets s)
  have nU2 : ‖U2‖ ≤ R := ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (d.jets s)).trans
    (d.jet_norm s)).trans (le_add_of_nonneg_right (norm_nonneg W))
  have nW : ‖W‖ ≤ R := le_add_of_nonneg_left hdN.le
  obtain ⟨G,eG,nG⟩ := htrace U2 W nU2 nW
  have eH : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (F-G) x =
      mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x := by
    intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value F x - OAI.Analysis.Normed.Function.Holder.HolderMap.value G x = _
    rw [eF,eG]
    have hU2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x =
        fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x := d.jet_second s x
    rw [hU2,eW,mooreTraceJetExpression_actual]
    rfl
  have hperiodic := periodic_mooreSecondBackgroundForcing (hBp.add s.periodic) hBp
    (densityPath_periodic e lat hp₀ hp₁ s.t) hTp hSp
  have hp : F-G ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := d.exponent) e lat :=
    latticePeriodic_restriction_zeroExtension e lat (hrp.comp (fun t => t ≤ 0))
      _ hperiodic (OAI.Analysis.Normed.Function.Holder.HolderMap.value (F-G)) eH
  refine ⟨⟨F-G,hp⟩,eH,?_⟩
  exact (norm_sub_le F G).trans (add_le_add nF nG)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.PathExponent ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_background_forcing_half
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S) :
    ∃ C > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hF⟩ := d.uniform_second_background_forcing hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ T S hT hS hTp hSp
  refine ⟨2*C,by positivity,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hF s
  exact ⟨F.lowerHalf d.exponent_pos.le,eF,
    (F.norm_lowerHalf_le_twice d.exponent_pos.le).trans (by linarith only [nF])⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.OperatorLower ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem bounded_below_of_equiv_norm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] G) (L : E ≃L[ℝ] F) (h : ∀ x, ‖L x‖ = ‖A x‖) :
    ∃ C > 0, ∀ x, ‖x‖ ≤ C * ‖A x‖ := by
  refine ⟨1+‖L.symm.toContinuousLinearMap‖,by positivity,?_⟩
  intro x
  have hx := L.symm.toContinuousLinearMap.le_opNorm (L x)
  change ‖L.symm (L x)‖ ≤ _ at hx
  rw [L.symm_apply_apply,h] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseOperator ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance inverseOperatorFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseOperatorC2Group {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseOperatorC2Space {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseOperatorC2Module {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseOperatorC2Bounded {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance inverseOperatorC2Continuous {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
public def restrictedMooreDerivative
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap D ℝ α :=
  (fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩD) (α := α) e lat).subtypeL
omit [Fintype ι] in
theorem continuous_restrictedMooreDerivative
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) :
    Continuous (restrictedMooreDerivative hΩD hα e lat) := by
  have hd := (contDiff_mooreDirichletOperator (hΩK := hΩD) hα OAI.Analysis.Calculus.Quaternion.fourSlots 2).continuous_fderiv
    (by norm_num : (2 : ℕ∞ω) ≠ 0)
  exact hd.clm_comp continuous_const
public def HasRestrictedMooreLowerBound
    {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) : Prop :=
  ∃ C > 0, ∀ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
    ‖u‖ ≤ C*‖restrictedMooreDerivative hΩD hα e lat g u‖
omit [Fintype ι] in
theorem restrictedMooreDerivative_eq_periodic
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hgp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots g hgp) 0 = L)
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) :
    (L u).val = restrictedMooreDerivative hΩD hα e lat g u := by
  have h := fderiv_periodicMooreDirichletOperator_coe hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots g hgp 0 u
  have hLu := congrArg (fun T : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat => (T u).val) hL
  have hzero : g + (0 : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat).val = g := add_zero g
  exact hLu.symm.trans (h.trans (congrArg
    (fun v => fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) v u.val) hzero))
omit [Fintype ι] in
theorem restrictedMooreDerivative_lower_of_equiv
    {Ω D : Set (CoordinateSpace n 4)} {hΩD : Ω ⊆ D} {α : ℝ} (hα : 0 ≤ α)
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (hΩ : IsOpen Ω) (hclosure : D ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hDp : LatticePeriodic e lat (fun x => x ∈ D))
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hgp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp hDp hα OAI.Analysis.Calculus.Quaternion.fourSlots g hgp) 0 =
      L.toContinuousLinearMap) : HasRestrictedMooreLowerBound hΩD hα e lat g := by
  apply bounded_below_of_equiv_norm
    (F := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    (restrictedMooreDerivative hΩD hα e lat g) L
  intro u
  change ‖(L u).val‖ = _
  exact congrArg norm (restrictedMooreDerivative_eq_periodic hα e lat hΩ hclosure
    hΩp hDp g hgp L.toContinuousLinearMap hL u)
theorem restrictedMooreDerivative_bounded_below
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hgp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hfield : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    HasRestrictedMooreLowerBound hΩD hα.le e lat g := by
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let hΩp := hrp.comp (fun t => t < 0)
  let hDp := hrp.comp (fun t => t ≤ 0)
  have hzero : g + (0 : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat).val = g :=
    add_zero g
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional (hΩD := hΩD)
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 ψ hψ hψp hψpos g hgp 0
    (fun x => (congrArg (fun v => OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots v) x) hzero).trans (hfield x))
  exact restrictedMooreDerivative_lower_of_equiv hα.le e lat hΩ hclosure hΩp hDp g hgp L hL
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ClassicalLinearIdentification ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_classical_eq_banach_value
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU : U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (w : CoordinateSpace n 4 → ℝ)
    (hw : ContDiffOn ℝ 2 w {x | r x < 0})
    (hwc : ContinuousOn w {x | r x ≤ 0}) (hwp : LatticePeriodic e lat w)
    (hwzero : ∀ x, r x = 0 → w x = 0)
    (heq : ∀ x (hx : r x < 0), mooreLinearization A w x =
      OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) ⟨x, hΩD hx⟩)) :
    ∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x := by
  let v := OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hv : ContDiffOn ℝ 2 v {x | r x < 0} := OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ U
  have hL (x) (hx : r x < 0) : mooreLinearization A w x =
      mooreLinearization A v x := by
    dsimp [v]
    simp only [mooreLinearization]
    rw [← quaternionHessianField_eq hΩ hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U hx]
    exact heq x hx
  have hzero := moore_linearized_zero_continuous_lattice e lat hC hr
    (hw.add (hv.const_smul (-1 : ℝ)))
    (hwc.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)).const_smul (-1 : ℝ)))
    hrp (hwp.add (hU.2.smul (-1))) hbounded hA
    (by
      intro x hx
      rw [mooreLinearization_add_smul_at A (hw.contDiffAt (hΩ.mem_nhds hx))
        (hv.contDiffAt (hΩ.mem_nhds hx)), hL x hx]
      ring)
    hrL (by
      intro x hx
      have hb : v x = 0 := by
        dsimp [v]
        rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) hx.le]
        exact hU.1 ⟨x, hx.le⟩ (by simp only [Set.mem_ofPred_eq, hx, lt_self_iff_false,
          not_false_eq_true])
      simp only [hwzero x hx, hb, smul_zero, add_zero])
  intro x
  have hz := hzero x x.property
  change w x + (-1 : ℝ) * v x = 0 at hz
  dsimp [v] at hz
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at hz
  linarith
theorem moore_classical_eq_banach_jets
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hU : U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (w : CoordinateSpace n 4 → ℝ) (hw : ContDiff ℝ 2 w)
    (hwp : LatticePeriodic e lat w) (hwzero : ∀ x, r x = 0 → w x = 0)
    (heq : ∀ x (hx : r x < 0), mooreLinearization A w x =
      OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) ⟨x, hΩD hx⟩)) :
    (∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
    (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
    (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  have hvalue := moore_classical_eq_banach_value e lat hC hr hrp hbounded A hA hrL
    U hU w hw.contDiffOn hw.continuous.continuousOn hwp hwzero heq
  exact ⟨hvalue, OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure U w hw hvalue⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseEstimate ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance inverseEstimateFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance inverseEstimateC2Group {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseEstimateC2Space {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
public def HasMooreSolutionBound {Ω D : Set (CoordinateSpace n 4)} (hΩD : Ω ⊆ D) {α : ℝ}
    (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (ψ : (CoordinateSpace n 4) → ℝ)
    (C : ℝ) (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) : Prop :=
  ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖U‖ ≤ C*‖f‖ ∧
    U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
    ∀ x : D, OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x) =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x
omit [FiniteDimensional ℝ P] in
theorem moore_solution_estimate_of_restricted_bound
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) (C : ℝ)
    (hbound : ∀ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
      ‖u‖ ≤ C*‖restrictedMooreDerivative hΩD hα.le e lat g u‖)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hfield : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat) :
    HasMooreSolutionBound hΩD e lat ψ C f := by
  obtain ⟨_,_,hsolve⟩ := exists_C3_moore_dirichlet_solution_unconditional
    (hΩD := hΩD) hn e lat hK hr hrp hbounded hreg hrpos hα hα1 ψ hψ hψp hψpos
  obtain ⟨U,_,hU,hUL⟩ := hsolve f
  have heq : restrictedMooreDerivative hΩD hα.le e lat g ⟨U,hU⟩ = f.val := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα.le OAI.Analysis.Calculus.Quaternion.fourSlots) g U) x = _
    exact (fderiv_mooreDirichletOperator_closed_value hα.le OAI.Analysis.Calculus.Quaternion.fourSlots g U x).trans
      ((congrArg (fun A => OAI.LinearAlgebra.Moore.mooreDifferential n A
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) (hfield x)).trans (hUL x))
  have hnorm : ‖U‖ ≤ C*‖f‖ := calc
    ‖U‖ ≤ C*‖restrictedMooreDerivative hΩD hα.le e lat g ⟨U,hU⟩‖ := hbound ⟨U,hU⟩
    _ = C*‖f‖ := congrArg (fun y => C*‖y‖) heq
  exact ⟨U,hnorm,hU,hUL⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseClosedRegularity ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance inverseClosedFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseClosedFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseClosedSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseClosedSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseClosedThirdGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseClosedThirdSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem BanachPathLimit.contDiffOn_three_fixed_data
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁} {t β : ℝ}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t) :
    ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  exact L.contDiffOn_three_closed_of_boundary (by omega) e lat hK d
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hF₀ hF₁ hrper hBper hbounded hreg
    (d.boundary_third_estimate e lat hK (by omega) hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseFamilyCompactness ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance inverseFamilyFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseFamilySecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseFamilySecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyThirdGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyThirdSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseFamilyC2Group {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance inverseFamilyC2Space {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
public def HasC3CompactLimit
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) : Prop :=
    ∃ (φ : ℕ → ℕ) (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2)) (ψ : (CoordinateSpace (n+1) 4) → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (φ k)))) atTop (𝓝 g) ∧
      ContDiff ℝ 3 ψ ∧ LatticePeriodic e lat ψ ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) ∧
      (∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK (d.exponent/2) OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
theorem InteriorThirdPathData.exists_C3_compact_limit
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) : HasC3CompactLimit e lat d s := by
  obtain ⟨t,ht,σ,hσ,hσlim⟩ := isCompact_Icc.tendsto_subseq (fun k => (s k).parameter)
  obtain ⟨L,hLlim⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.exists_banach_limit_with_norm_convergence
    (n := n) (hΩK := hΩK) e lat hK d
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hF₀ hF₁ hrper hBper hbounded hreg hpos₀ hpos₁
    (fun k => s (σ k)) (t := t) ht hσlim
  have hthird := L.contDiffOn_three_fixed_data e lat hK d hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  obtain ⟨ψ,hψ,hψp,hfield,hpos⟩ := L.exists_C3_positive_representative
    (by omega) e lat hK hr hrper hbounded hreg hthird
  exact ⟨σ ∘ L.subsequence,L.value,ψ,hσ.comp L.strict,hLlim,hψ,hψp,L.periodic,hfield,hpos⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.InverseCompactness ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem uniform_lower_bound_of_subsequence_lower_bound
    (A : I → E →L[ℝ] F)
    (hcompact : ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : E →L[ℝ] F) (C : ℝ),
      StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C * ‖L x‖) ∧
        Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, ‖x‖ ≤ C * ‖A i x‖ := by
  by_contra! h
  have hw (k : ℕ) : ∃ i x, ((k : ℝ) + 1) * ‖A i x‖ < ‖x‖ :=
    h ((k : ℝ) + 1) (by positivity)
  choose i x hx using hw
  obtain ⟨φ,L,C,hφ,hC,hlowerC,hlim⟩ := hcompact i
  let B : ℝ := C + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hLB : C ≤ B := by dsimp [B]; linarith
  have he : Tendsto (fun k => ‖L - A (i (φ k))‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => L)
      atTop (𝓝 L)).sub hlim).norm
  have hevent : ∀ᶠ k in atTop,
      ‖L - A (i (φ k))‖ < (2 * B)⁻¹ :=
    (tendsto_order.1 he).2 _ (by positivity)
  have hn : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hnevent : ∀ᶠ k in atTop, 2 * B ≤ (φ k : ℝ) + 1 :=
    (hn.eventually (eventually_ge_atTop (2 * B))).mono (fun k hk => by linarith)
  obtain ⟨k,hk,hkn⟩ := (hevent.and hnevent).exists
  let y := x (φ k)
  have hy : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) (hx (φ k))
  have hAy : ‖A (i (φ k)) y‖ < (2 * B)⁻¹ * ‖y‖ := by
    have hh := hx (φ k)
    have hm := mul_le_mul_of_nonneg_right hkn (norm_nonneg (A (i (φ k)) y))
    have hsmall := mul_lt_mul_of_pos_left (hm.trans_lt hh)
      (show 0 < (2 * B)⁻¹ by positivity)
    simpa only [← mul_assoc, inv_mul_cancel₀ (show 2 * B ≠ 0 by positivity), one_mul] using hsmall
  have hLy : ‖L y‖ < B⁻¹ * ‖y‖ := by
    calc
      ‖L y‖ ≤ ‖(L - A (i (φ k))) y‖ + ‖A (i (φ k)) y‖ := by
        simpa using norm_add_le ((L - A (i (φ k))) y)
          (A (i (φ k)) y)
      _ ≤ ‖L - A (i (φ k))‖ * ‖y‖ + ‖A (i (φ k)) y‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ y) le_rfl
      _ < (2 * B)⁻¹ * ‖y‖ + (2 * B)⁻¹ * ‖y‖ :=
        add_lt_add (mul_lt_mul_of_pos_right hk hy) hAy
      _ = B⁻¹ * ‖y‖ := by field_simp; ring
  have hlower : ‖y‖ ≤ B * ‖L y‖ := by
    exact (hlowerC y).trans (mul_le_mul_of_nonneg_right hLB (norm_nonneg _))
  have hsmall := mul_lt_mul_of_pos_left hLy hB
  have hi : B * (B⁻¹ * ‖y‖) = ‖y‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  rw [hi] at hsmall
  exact (not_lt_of_ge hlower) hsmall
theorem uniform_lower_bound_of_subsequence_equiv
    (A : I → E →L[ℝ] F)
    (hcompact : ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : E ≃L[ℝ] F),
      StrictMono φ ∧ Tendsto (fun k => A (i (φ k))) atTop (𝓝 L.toContinuousLinearMap)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, ‖x‖ ≤ C * ‖A i x‖ := by
  apply uniform_lower_bound_of_subsequence_lower_bound A
  intro i
  obtain ⟨φ,L,hφ,hlim⟩ := hcompact i
  refine ⟨φ,L.toContinuousLinearMap,‖L.symm.toContinuousLinearMap‖,hφ,norm_nonneg _,?_,hlim⟩
  intro x
  change ‖x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖
  have h := L.symm.toContinuousLinearMap.le_opNorm (L x)
  change ‖L.symm (L x)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ at h
  simpa only [L.symm_apply_apply] using h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.UniformInverse ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder
public def IsCompactLowerFamily {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : I → X →L[ℝ] Y) : Prop :=
  ∀ i : ℕ → I, ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] Y) (C : ℝ),
    StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C*‖L x‖) ∧
      Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)
public def HasLowerOperatorLimit {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : I → X →L[ℝ] Y) (i : ℕ → I) : Prop :=
  ∃ (φ : ℕ → ℕ) (L : X →L[ℝ] Y) (C : ℝ),
    StrictMono φ ∧ 0 ≤ C ∧ (∀ x, ‖x‖ ≤ C*‖L x‖) ∧
      Tendsto (fun k => A (i (φ k))) atTop (𝓝 L)
theorem HasLowerOperatorLimit.of_continuous
    {X Y I Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
    (A : Z → X →L[ℝ] Y) (f : I → Z) (i : ℕ → I)
    (φ : ℕ → ℕ) (z : Z) (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => f (i (φ k))) atTop (𝓝 z))
    (hA : Continuous A) (hb : ∃ C > 0, ∀ x, ‖x‖ ≤ C * ‖A z x‖) :
    HasLowerOperatorLimit (fun j => A (f j)) i := by
  obtain ⟨C,hC,hb⟩ := hb
  exact ⟨φ,A z,C,hφ,hC.le,hb,(hA.tendsto z).comp hlim⟩
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance uniformInverseFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformInverseFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformInverseSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformInverseSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformInverseC2Group {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance uniformInverseC2Space {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance uniformInverseC2Module {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance uniformInverseC2Bounded {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance uniformInverseC2Continuous {Ω D : Set (CoordinateSpace (n+1) 4)} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
public def pathMooreLinearization
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := d.exponent/2) e lat →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ (d.exponent/2) :=
  restrictedMooreDerivative hΩK (div_nonneg d.exponent_pos.le (by norm_num)) e lat
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s))
public def UniformRestrictedInverseBound
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
      (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := d.exponent/2) e lat),
      ‖u‖ ≤ C * ‖restrictedMooreDerivative hΩK (div_nonneg d.exponent_pos.le (by norm_num)) e lat
        (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) u‖
theorem HasC3CompactLimit.lower_operator_limit
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (seq : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    (hcompact : HasC3CompactLimit e lat d seq) :
    HasLowerOperatorLimit (pathMooreLinearization e lat d) seq := by
  have hβ : 0 < d.exponent/2 := div_pos d.exponent_pos (by norm_num)
  have hβ1 : d.exponent/2 < 1 := by linarith [d.exponent_lt_one]
  obtain ⟨φ,g,ψ,hφ,hlim,hψ,hψp,hgp,hfield,hpos⟩ := hcompact
  have hb := restrictedMooreDerivative_bounded_below (n := n+1) (hΩD := hΩK)
    (by omega) e lat hK hr hrper hbounded hreg hrpos hβ hβ1 g hgp ψ hψ hψp hpos hfield
  exact OAI.Analysis.PDE.Dirichlet.HasLowerOperatorLimit.of_continuous
    (restrictedMooreDerivative hΩK hβ.le e lat)
    (fun s => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) seq φ g hφ hlim
    (continuous_restrictedMooreDerivative hΩK hβ.le e lat) hb
theorem InteriorThirdPathData.compact_lower_path_linearization
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    IsCompactLowerFamily (pathMooreLinearization e lat d) := by
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  intro seq
  exact OAI.Analysis.PDE.Dirichlet.HasC3CompactLimit.lower_operator_limit e lat hK d hr hrper hbounded hreg hrpos seq
    (OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.exists_C3_compact_limit e lat hK d hr hB₀ hF₀ hF₁
      hrper hBper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ seq)
theorem InteriorThirdPathData.uniform_restricted_inverse_bound
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, UniformRestrictedInverseBound e lat d C := by
  exact uniform_lower_bound_of_subsequence_lower_bound (pathMooreLinearization e lat d)
    (OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.compact_lower_path_linearization e lat hK d hr hB₀ hF₀ hF₁
      hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.UniformDirichlet ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance uniformDirichletFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformDirichletFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformDirichletSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformDirichletSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
public def UniformPathMooreSolvability
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat),
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x : {x | r x ≤ 0},
        OAI.LinearAlgebra.Moore.mooreDifferential (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK (d.exponent/2) OAI.Analysis.Calculus.Quaternion.fourSlots U) x) =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x
theorem InteriorThirdPathData.uniform_moore_dirichlet_solvability
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, UniformPathMooreSolvability e lat d C := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_restricted_inverse_bound
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  refine ⟨C,hC,?_⟩
  intro s f
  have hψ : ContDiff ℝ 3 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hψpos := quaternionHessian_posDef_on_regular_sublevel
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg (hψ.of_le (by norm_num))
    (contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter)
    s.positive s.equation
  apply moore_solution_estimate_of_restricted_bound (hΩD := hΩK)
    (by omega) e lat hK hr hrper hbounded hreg hrpos
    (div_pos d.exponent_pos (by norm_num)) (by linarith [d.exponent_lt_one])
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) C (hbound s)
    (fun y => B₀ y+s.u y) hψ (hBper.add s.periodic) hψpos _ f
  intro x
  exact quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)) _ x (d.jet_second s x)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.UniformClassical ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance uniformClassicalFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformClassicalFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformClassicalSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance uniformClassicalSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
public def UniformPathClassicalEstimate
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (C : ℝ) : Prop :=
  ∀ (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (w : (CoordinateSpace (n+1) 4) → ℝ), ContDiff ℝ 2 w → LatticePeriodic e lat w →
    (∀ x, r x = 0 → w x = 0) →
    (∀ x (hx : r x < 0),
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y)) w x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val ⟨x,hΩK hx⟩) →
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2), ‖U‖ ≤ C*‖f‖ ∧
      U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x : {x | r x ≤ 0}, w x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ w x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
      (∀ x : {x | r x ≤ 0}, fderiv ℝ (fderiv ℝ w) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x)
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem InteriorThirdPathData.classical_estimate_of_uniform_solvability
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {C : ℝ} (hsolve : UniformPathMooreSolvability e lat d C) :
    UniformPathClassicalEstimate e lat d C := by
  intro s f w hw hwp hwzero hwL
  have hψ : ContDiff ℝ 2 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hψpos := quaternionHessian_posDef_on_regular_sublevel
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg hψ (contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter)
    s.positive s.equation
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  obtain ⟨c,hc,hclower⟩ := periodic_moore_defining_positive_lower (by omega) e lat hK
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrper hbounded hψ (hBper.add s.periodic) hrpos hψpos
  obtain ⟨U,hUnorm,hU,hUL⟩ := hsolve s f
  refine ⟨U,hUnorm,hU,?_⟩
  apply moore_classical_eq_banach_jets e lat hK (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrper hbounded
    hclosure (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
    (fun x hx => hψpos x hx.le) (fun x hx => hc.trans_le (hclower x hx.le))
    U hU w hw hwp hwzero
  intro x hx
  exact (hwL x hx).trans (hUL ⟨x,hΩK hx⟩).symm
theorem InteriorThirdPathData.uniform_classical_estimate
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, UniformPathClassicalEstimate e lat d C := by
  obtain ⟨C,hC,hsolve⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_moore_dirichlet_solvability
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  exact ⟨C,hC,OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.classical_estimate_of_uniform_solvability
    e lat hK d hr hB₀ hF₀ hF₁ hrper hBper hbounded hreg hrpos hpos₀ hpos₁ hsolve⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.PathEquation ===
section
noncomputable section
open Set Module Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem SmoothPathSolution.second_tangent_classical_equation
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) ∧
      LatticePeriodic e lat (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) ∧
      (∀ x, r x=0 → OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x=0) ∧
      (∀ x, r x<0 →
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
          (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x =
        mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
          (densityPath F₀ F₁ s.t) T S x) := by
  refine ⟨OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative s.smooth hT (by norm_num))
      hS (by norm_num), (s.periodic.fieldDerivative hTp).fieldDerivative hSp, ?_, ?_⟩
  · intro x hx
    exact twice_fieldDerivative_zero_on_level hr (s.smooth.of_le (by norm_num))
      (hT.of_le (by norm_num)) hreg s.zero hTtan hStan hx
  · intro x hx
    have he := moore_second_background_equation (fun y => B₀ y+s.u y) B₀
      (densityPath F₀ F₁ s.t) T S (hB₀.add s.smooth) hB₀ hT hS
      ((contDiff_densityPath hF₀ hF₁ s.t).of_le (by norm_num)) x
      (show ∀ᶠ y in 𝓝 x,
        OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y) =
          densityPath F₀ F₁ s.t y from by
        filter_upwards [(isOpen_lt hr.continuous continuous_const).mem_nhds hx] with y hy
        exact s.equation y hy)
    have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
    simpa only [hsub] using he
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.TangentSolver ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic
theorem exists_norm_bound_mono {X : Type*} [Norm X] {P : X → Prop}
    {a b : ℝ} (h : ∃ x : X, ‖x‖ ≤ a ∧ P x) (hab : a ≤ b) :
    ∃ x : X, ‖x‖ ≤ b ∧ P x := by
  obtain ⟨x,hx,hP⟩ := h
  exact ⟨x,hx.trans hab,hP⟩
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem UniformPathClassicalEstimate.second_tangent
    {e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} {C : ℝ}
    (hsolve : UniformPathClassicalEstimate e lat d C)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat)
    (hF : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
      (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
      ‖U‖ ≤ C*‖F‖ ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
      (∀ x : {x | r x ≤ 0},
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
          OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  obtain ⟨hw,hwp,hwzero,heq⟩ := s.second_tangent_classical_equation
    hr hreg hB₀ hF₀ hF₁ T S hT hS hTp hSp hTtan hStan
  exact hsolve s F (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)
    hw hwp hwzero (fun x hx => (heq x hx).trans (hF ⟨x,hΩK hx⟩).symm)
theorem UniformPathClassicalEstimate.uniform_second_tangent
    {e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} {C B : ℝ}
    (hsolve : UniformPathClassicalEstimate e lat d C) (hC : 0 < C) (hB : 0 < B)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hsource : ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := d.exponent/2) e lat,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing
          (fun y => B₀ y+s.u y) B₀ (densityPath F₀ F₁ s.t) T S x) ∧ ‖F‖ ≤ B) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro s
  obtain ⟨F,eF,nF⟩ := hsource s
  exact exists_norm_bound_mono
    (OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate.second_tangent
      (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
      (hΩK := hΩK) (d := d) (C := C) hsolve s hr hreg hB₀ hF₀ hF₁
      T S hT hS hTp hSp hTtan hStan F eF)
    (mul_le_mul_of_nonneg_left nF hC.le)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.PathTangent ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

local instance : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder_of_classical_estimate
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (_ : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0)
    (hclassical : ∃ C > 0, UniformPathClassicalEstimate e lat d C) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  obtain ⟨B,hB,hsource⟩ := d.uniform_second_background_forcing_half (by omega) e lat hK hr
    hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded
    (by obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0}); exact ⟨x,x.property⟩)
    hreg hpos₀ hpos₁ T S hT hS hTp hSp
  obtain ⟨C,hC,hsolve⟩ := hclassical
  exact OAI.Analysis.PDE.Dirichlet.UniformPathClassicalEstimate.uniform_second_tangent
    (n := n) (e := e) (lat := lat) (r := r) (B₀ := B₀) (F₀ := F₀) (F₁ := F₁)
    (hΩK := hΩK) (d := d) (C := C) (B := B) hsolve hC hB
    (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg (hB₀.of_le (by norm_num))
    (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T S
    (hT.of_le (by norm_num)) (hS.of_le (by norm_num)) hTp hSp hTtan hStan hsource
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_second_tangent_C2Holder
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T S : (CoordinateSpace (n+1) 4) → (CoordinateSpace (n+1) 4)) (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 4 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ∃ M > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧ U ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
        (∀ x : {x | r x ≤ 0}, OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x = OAI.Analysis.Normed.Function.Holder.C2Holder.value U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x) ∧
        (∀ x : {x | r x ≤ 0},
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S)) x =
            OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x) := by
  apply d.uniform_second_tangent_C2Holder_of_classical_estimate (n := n) e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T S hT hS hTp hSp hTtan hStan
  exact OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.uniform_classical_estimate (n := n) e lat hK d hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathFourthFrame ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [Fintype I]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance fourthFrame1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance fourthFrame1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance fourthFrame2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance fourthFrame2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem InteriorThirdPathData.uniform_fourth_frame_data
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (T : I → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (hT : ∀ i, ContDiff ℝ 4 (T i))
    (hTp : ∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) (k : I)
    (htan : ∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0) :
    ∃ M > 0, ∃ Q > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (d.exponent/2),
        ‖U‖ ≤ M ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T j) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T j)) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T j))) x)) ∧
      ∃ R : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ (d.exponent/2),
        (∀ i, ‖R i‖ ≤ Q) ∧
        (∀ i (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x =
          OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator
            (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y))
            (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u (T i)) (T k)) x) := by
  classical
  let J := {ij : I × I // ij.1 ≠ k ∧ ij.2 ≠ k}
  have hex (ij : J) := d.uniform_second_tangent_C2Holder e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ (T ij.val.1) (T ij.val.2)
    (hT _) (hT _) (hTp _) (hTp _) (htan _ ij.property.1) (htan _ ij.property.2)
  choose M hM hjets using hex
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  have hrex (i : I) := d.uniform_second_background_forcing_half (by omega) e lat hK
    hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
    (T i) (T k) (hT i) (hT k) (hTp i) (hTp k)
  choose Q hQ hsource using hrex
  let M₀ := (∑ ij, M ij)+1
  let Q₀ := (∑ i, Q i)+1
  have hM₀ : 0 < M₀ := by
    have hs : 0 ≤ ∑ ij, M ij := Finset.sum_nonneg (fun ij _ => (hM ij).le)
    dsimp [M₀]; linarith
  have hQ₀ : 0 < Q₀ := by
    have hs : 0 ≤ ∑ i, Q i := Finset.sum_nonneg (fun i _ => (hQ i).le)
    dsimp [Q₀]; linarith
  have hMM (ij : J) : M ij ≤ M₀ := by
    have hs : M ij ≤ ∑ j, M j :=
      Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ ij)
    dsimp [M₀]; linarith
  have hQQ (i : I) : Q i ≤ Q₀ := by
    have hs : Q i ≤ ∑ j, Q j :=
      Finset.single_le_sum (fun j _ => (hQ j).le) (Finset.mem_univ i)
    dsimp [Q₀]; linarith
  refine ⟨M₀,hM₀,Q₀,hQ₀,?_⟩
  intro s
  constructor
  · intro i hi j hj
    let ij : J := ⟨(i,j),hi,hj⟩
    obtain ⟨U,hUn,_,hU,hU₁,hU₂⟩ := hjets ij s
    exact ⟨U,hUn.trans (hMM ij),fun x => (hU x).symm,
      fun x => (hU₁ x).symm,fun x => (hU₂ x).symm⟩
  · choose F hF hFn using (fun i => hsource i s)
    refine ⟨fun i => (F i).val,fun i => (hFn i).trans (hQQ i),?_⟩
    intro i x
    exact (hF i x).trans (s.second_field_equation_on_closed_sublevel
      (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg hB₀ hF₀ hF₁ (T i) (T k)
      (hT i) ((hT k).of_le (by norm_num)) x x.property).symm
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PathLowerAssembly ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I A : Type*} [Fintype I] [DecidableEq I]
local instance pathLowerAssembly1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance pathLowerAssembly3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
theorem uniform_subtracted_chart_jets_of_fields
    {Ω K S : Set (EuclideanSpace ℝ I)} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    {G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hG : ContDiff ℝ 4 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (B : (EuclideanSpace ℝ I) → ℝ) (hB : ContDiff ℝ 4 B)
    {α R₂ R₃ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (u : A → (EuclideanSpace ℝ I) → ℝ) (hu : ∀ a, ContDiff ℝ 3 (u a))
    (U : A → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hUn : ∀ a, ‖U a‖ ≤ R₂)
    (hU₀ : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.C2Holder.value (U a) x = u a x)
    (hU₁ : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U a) x = fderiv ℝ (u a) x)
    (hU₂ : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U a) x = fderiv ℝ (fderiv ℝ (u a)) x)
    (T : A → OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hTn : ∀ a, ‖T a‖ ≤ R₃)
    (hT : ∀ a (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (T a) x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u a))) x) :
    ∃ N > 0, ∀ a,
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u a (G z)-B (G z)) (closure S) α N ∧
      ∃ D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => u a (G z)-B (G z)))) x) ∧ ‖D‖ ≤ N := by
  obtain ⟨V,hV,hlower⟩ := exists_chart_remainder_jet_bound G
    (hG.of_le (by norm_num)) B (hB.of_le (by norm_num)) hcompact hSc.closure hGK
    (hΩK := hΩK) hα hα1 hR₂
  obtain ⟨C,hC,hchart⟩ := exists_uniform_subtracted_chart_third_holder hΩK hS hSc
    hcompact hdiam hG hGK hGΩ B hB hα hα1
  let N := V+C*(1+R₂+R₃)+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hVN : V ≤ N := by
    have ht : 0 ≤ C*(1+R₂+R₃) := by positivity
    dsimp [N]; linarith
  have hCN : C*(1+R₂+R₃) ≤ N := by dsimp [N]; linarith
  refine ⟨N,hN,?_⟩
  intro a
  have hlo := hlower (u a) ((hu a).of_le (by norm_num)) (U a) (hUn a)
    (hU₀ a) (hU₁ a) (hU₂ a)
  refine ⟨c2JetHolderBoundsOn_mono hlo hVN,?_⟩
  obtain ⟨D,hD,hDn⟩ := hchart (U a) (u a) (hu a) (hU₁ a) (hU₂ a) (T a) (hT a)
  refine ⟨D,hD,hDn.trans (le_trans ?_ hCN)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hUn a)) (hTn a)) hC.le
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathFourthLower ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathFourthLowerFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthLowerFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthLowerSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthLowerSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthLowerThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthLowerThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

theorem InteriorThirdPathData.uniform_subtracted_chart_jets
    (hn : 1 ≤ n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hS : IsOpen S) (hSc : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0}) :
    ∃ N > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (s.u ∘ G) (closure S) (d.exponent/2) N ∧
      ∃ D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) (d.exponent/2),
        (∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (s.u ∘ G))) x) ∧ ‖D‖ ≤ N := by
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  have hd : 0 < d.normBound := d.normBound_pos
  obtain ⟨R,hR,hthird⟩ := d.uniform_third_holder_fields_half hn e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  choose T hT hTn using hthird
  let U := fun s => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)
  have hUn (s) : ‖U s‖ ≤ 2*d.normBound :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_lowerHalf_le_twice d.exponent_pos.le (d.jets s)).trans
      (mul_le_mul_of_nonneg_left (d.jet_norm s) (by norm_num))
  have hU₀ s : ∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (U s) x = B₀ x+s.u x := by
    simpa only [U,OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf] using d.jet_value s
  have hU₁ s : ∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (U s) x = fderiv ℝ (fun y => B₀ y+s.u y) x := by
    simpa only [U,OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf] using d.jet_first s
  have hU₂ s : ∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (U s) x =
      fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x := by
    simpa only [U,OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using d.jet_second s
  obtain ⟨N,hN,hout⟩ := OAI.Analysis.PDE.Elliptic.uniform_subtracted_chart_jets_of_fields hΩK hS hSc hcompact hdiam
    hG hGK hGΩ B₀ hB₀ hα hα1 (by positivity : 0 ≤ 2*d.normBound) hR.le
    (fun s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ => fun y => B₀ y+s.u y)
    (fun s => (hB₀.add s.smooth).of_le (by norm_num)) U hUn hU₀ hU₁ hU₂ T hTn hT
  refine ⟨N,hN,?_⟩
  intro s
  have hsub : (fun z => (B₀ (G z)+s.u (G z))-B₀ (G z)) = s.u ∘ G := by
    funext z; dsimp only [Function.comp_apply]; ring
  simpa only [hsub] using hout s
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathFourthChart ===
section
noncomputable section
open Set Filter Module
open scoped ContDiff Topology ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension
variable {n m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance pathFourthChart1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthChart1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthChart2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthChart2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthChart3Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthChart3Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthChartEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) := inferInstance
local instance pathFourthChartEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) := inferInstance
theorem InteriorThirdPathData.uniform_fourth_chart_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (k : Fin m)
    (G Q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (hG : ContDiff ℝ 4 G) (hQ : ContDiff ℝ 3 Q)
    {S D : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hD : IsCompact D) (hDc : Convex ℝ D) (hDS : D ⊆ closure S)
    (hinv : ∀ z ∈ D, (fun y => Q (G y)) =ᶠ[𝓝 z] id)
    (T : Fin m → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) (hT : ∀ i, ContDiff ℝ 4 (T i))
    (hTp : ∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i))
    (htan : ∀ i, i ≠ k → ∀ x, r x=0 → fderiv ℝ r x (T i x)=0)
    (hTg : ∀ i z, z ∈ D →
      T i =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G Q (e₀ (EuclideanSpace.single i 1))) :
    ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound D (d.exponent/2) (s.u ∘ G) C := by
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  have hne : {x | r x ≤ 0}.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x | r x ≤ 0})
    exact ⟨x,x.property⟩
  obtain ⟨L,hL,hlower⟩ := d.uniform_subtracted_chart_jets (by omega) e lat hK hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ G hG hS hSc hcompact hdiam hGK hGΩ
  obtain ⟨M,hM,R,hR,hframe⟩ := d.uniform_fourth_frame_data e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T hT hTp k htan
  obtain ⟨N,hN,hcoeff⟩ := d.uniform_det_coefficient_half
  obtain ⟨C,hC,hchart⟩ := OAI.Analysis.PDE.Elliptic.exists_fourth_chart_bound_of_physical_data e₀ hG hQ hD hDc
    (fun x hx => hGK (hDS hx)) (hΩK := hΩK)
    (fun x hx y hy => hdiam x (hDS hx) y (hDS hy)) hinv hα hα1
    d.lower_pos d.upper_nonneg hN.le
  refine ⟨C*(M+R+L),mul_pos hC (by positivity),?_⟩
  intro s
  obtain ⟨_,Ds,hDs,hDsn⟩ := hlower s
  let g : D → closure S := fun x => ⟨x,hDS x.property⟩
  have hg : Isometry g := fun x y => rfl
  let D' := holderIsometricPullback hα g hg Ds
  have hD'n : ‖D'‖ ≤ L := (norm_holderIsometricPullback_le hα g hg Ds).trans hDsn
  have hD' (x : D) : OAI.Analysis.Normed.Function.Holder.HolderMap.value D' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (s.u ∘ G))) x := hDs (g x)
  obtain ⟨A,hA,hAn⟩ := hcoeff s
  obtain ⟨hjets,Fs,hFsn,hFs⟩ := hframe s
  exact hchart s.u s.smooth T (fun i => (hT i).of_le (by norm_num)) k hTg
    (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y))
    A hA hAn (fun _ _ => OAI.Analysis.PDE.Dirichlet.detRealOperator_isSymmetric _)
    (fun x hx v => (d.closed_coefficient_bounds (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg
      (hB₀.of_le (by norm_num)) s x hx v).1)
    (fun x hx v => (d.closed_coefficient_bounds (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg
      (hB₀.of_le (by norm_num)) s x hx v).2)
    D' hD' M R L hM.le hR.le hL.le hD'n hjets Fs hFsn hFs
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathFourthBoundary ===
section
noncomputable section
open Set Filter Metric Module
open scoped ContDiff Topology ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
local instance pathFourthBoundary1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthBoundary1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthBoundary2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthBoundary2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthBoundary3Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthBoundary3Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem InteriorThirdPathData.boundary_fourth_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)} (hra : r a = 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  classical
  let e₀ : (EuclideanSpace ℝ (Fin ((n+1)*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots (n+1)).symm
  let k : Fin ((n+1)*4) := ⟨0,by omega⟩
  obtain ⟨c,G,Q,δ,T,hc,hG,hQ,hG0,hchart,hδ,hT,hTp,htan,hTg⟩ :=
    OAI.Analysis.Calculus.SmoothExtension.exists_periodic_fourth_boundary_chart e lat e₀ k hr hrp a (hreg a hra)
  have h0 : (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) ∈ closedBall 0 2 := mem_closedBall_self (by norm_num)
  let S := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k
  let D := closure S ∩ closedBall 0 δ
  have hSC : IsCompact (closure S) := OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e₀ k
  have hSc : Convex ℝ S := OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e₀ k
  obtain ⟨hball,hGK,hGΩ⟩ := OAI.Analysis.Calculus.SmoothExtension.fourth_positive_chart_properties e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨M,hM,hfourth⟩ := d.uniform_fourth_chart_estimate e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ e₀ k G Q
    (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hQ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k)
    hSc hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) hGK hGΩ
    (hSC.inter_right isClosed_closedBall) (hSc.closure.inter (convex_closedBall 0 δ))
    (fun _ hx => hx.1) (fun z hz => (hchart z (hball hz.1)).1)
    T (fun i => (hT i).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hTp htan (fun i z hz => hTg i z hz.2)
  have hne : {x | r x ≤ 0}.Nonempty := ⟨a,hra.le⟩
  obtain ⟨L,hL,hlower⟩ := d.uniform_subtracted_chart_jets (by omega) e lat hK hr
    (hB₀.of_le (by norm_num)) (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num))
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁ G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k) hSc hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) hGK hGΩ
  let ε := min δ (1/2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  let A := ball (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)) ε ∩ {z | 0 ≤ (e₀.symm z) k}
  have hAS : A ⊆ closure S := by
    intro z hz
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch]
    refine ⟨?_,hz.2⟩
    have hzε : ‖z‖ < ε := by simpa only [mem_ball,dist_zero_right] using hz.1
    simpa only [mem_closedBall,dist_zero_right,e₀.symm.norm_map] using
      hzε.le.trans (min_le_right δ (1/2))
  have hAD : A ⊆ D := by
    intro z hz
    exact ⟨hAS hz,closedBall_subset_closedBall (min_le_left δ (1/2))
      (ball_subset_closedBall hz.1)⟩
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := OAI.Analysis.PDE.Elliptic.exists_physical_fourth_return hc hr.continuous
    (hQ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hG0 (hchart 0 h0).1
    (fun z hz => (hchart z hz).2) hra B₀ hB₀ hα hα1 hε
  refine ⟨ρ,hρ,C*(1+L+M),mul_pos hC (by positivity),?_⟩
  intro s
  obtain ⟨hlo,Ds,hDs,hDsn⟩ := hlower s
  have heq : (fun z => (B₀ (G z)+s.u (G z))-B₀ (G z)) = s.u ∘ G := by
    funext z; dsimp only [Function.comp_apply]; ring
  apply hreturn _ ((hB₀.of_le (by norm_num)).add s.smooth) L M hL.le hM.le
  · rw [heq]
    exact ⟨fun x hx => hlo.value x (hAS hx),fun x hx => hlo.first x (hAS hx),
      fun x hx => hlo.second x (hAS hx),fun x hx y hy => hlo.value_sub x (hAS hx) y (hAS hy),
      fun x hx y hy => hlo.first_sub x (hAS hx) y (hAS hy),
      fun x hx y hy => hlo.second_sub x (hAS hx) y (hAS hy)⟩
  · rw [heq]
    intro z hz
    rw [← hDs ⟨z,hAS hz⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le Ds _).trans hDsn
  · rw [heq]
    intro z hz w hw
    rw [← hDs ⟨z,hAS hz⟩,← hDs ⟨w,hAS hw⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le Ds _ _).trans (by
      simpa only [Subtype.dist_eq,dist_eq_norm] using
        mul_le_mul_of_nonneg_right hDsn (Real.rpow_nonneg (dist_nonneg (x := (⟨z,hAS hz⟩ : closure S))
          (y := ⟨w,hAS hw⟩)) (d.exponent/2)))
  · rw [heq]
    exact (hfourth s).restrict hAD hα
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.DirichletInteriorPeriodicFields ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet
variable {E I P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_interior_periodic_constant_fields
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {r : E → ℝ}
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) {a : E} (ha : r a < 0)
    (v : I → E) :
    ∃ ρ > 0, ∃ T : I → E → E,
      closedBall a ρ ⊆ {x | r x < 0} ∧
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i x, x ∈ closedBall a ρ → T i =ᶠ[𝓝 x] fun _ => v i) := by
  classical
  have hU : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  have hex (i : I) := exists_latticePeriodic_tangent_extension e lat r hrp hU ha
    (fun _ => v i) contDiff_const (by
      intro x hx hz
      have hneg : r x < 0 := hx
      exact (ne_of_lt hneg hz).elim)
  choose T hT hTp hTtan O hO haO hOU hTO using hex
  let W := {x | r x < 0} ∩ ⋂ i, O i
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite hO)
  have haW : a ∈ W := ⟨ha,mem_iInter.mpr haO⟩
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW a haW
  have hball : closedBall a (δ/2) ⊆ W := by
    intro x hx
    exact hδW (lt_of_le_of_lt hx (half_lt_self hδ))
  refine ⟨δ/2,half_pos hδ,T,fun x hx => (hball hx).1,hT,hTp,hTtan,?_⟩
  intro i x hx
  have hxi : x ∈ O i := mem_iInter.mp (hball hx).2 i
  filter_upwards [(hO i).mem_nhds hxi] with y hy
  exact hTO i hy
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.DoubleHolder ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
local instance doubleHolder1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleHolder4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def HasDoubleFieldHolderBound (K : Set E) (α : ℝ) (u : E → ℝ)
    (T W : E → E) (M : ℝ) : Prop :=
  ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
      fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) ∧ ‖H‖ ≤ M
omit [FiniteDimensional ℝ E] in
theorem hasDoubleFieldHolderBound_of_C2Holder
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ} {u : E → ℝ} {T W : E → E}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hUn : ‖U‖ ≤ M)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
      fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) :
    HasDoubleFieldHolderBound K α u T W M := by
  refine ⟨U.val.2.2,hU,?_⟩
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans hUn
omit [FiniteDimensional ℝ E] in
theorem double_field_constant_germ {u : E → ℝ} {T W : E → E} {v w x : E}
    (hT : T =ᶠ[𝓝 x] fun _ => v) (hW : W =ᶠ[𝓝 x] fun _ => w) :
    fieldDerivative (fieldDerivative u T) W =ᶠ[𝓝 x]
      OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w := by
  have he : fieldDerivative u T =ᶠ[𝓝 x] OAI.Analysis.PDE.Dirichlet.directionalDerivative u v := by
    filter_upwards [hT] with y hy
    change fderiv ℝ u y (T y) = fderiv ℝ u y v
    rw [hy]
  filter_upwards [he.eventuallyEq_nhds,hW] with y hy hw
  change fderiv ℝ (fieldDerivative u T) y (W y) =
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) y w
  rw [hy.fderiv_eq,hw]
omit [FiniteDimensional ℝ E] in
theorem exists_fourth_holder_of_double_derivatives
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (B : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ i j (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)) (b j))) x)
    (hBn : ∀ p, ‖B p‖ ≤ M) :
    HasFourthHolderBound S α u ((Fintype.card I : ℝ)^4*M) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  apply exists_quadrilinear_holder_of_coordinates b hα hM _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderEvaluate (holderEvaluate (B (i,j)) (b k)) (b l))
  · intro i j k l
    exact (holderEvaluate_norm_le _ (b.norm_eq_one l).le).trans
      ((holderEvaluate_norm_le _ (b.norm_eq_one k).le).trans (hBn (i,j)))
  · intro i j k l x
    rw [value_holderEvaluate,value_holderEvaluate,hB,Function.comp_apply,
      fourth_derivative_directional_third u hu,
      OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _)]
omit [FiniteDimensional ℝ E] in
theorem fourth_holder_of_constant_field_germs
    (b : OrthonormalBasis I ℝ E) {K S : Set E} (hSK : S ⊆ K) {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → E → E)
    (hT : ∀ i (x : S), T i =ᶠ[𝓝 (x : E)] fun _ => b i)
    (hB : ∀ i j, HasDoubleFieldHolderBound K α u (T i) (T j) M) :
    HasFourthHolderBound S α u ((Fintype.card I : ℝ)^4*M) := by
  classical
  have hh (p : I × I) := hB p.1 p.2
  choose B hBv hBn using hh
  let ι : S → K := fun x => ⟨x,hSK x.property⟩
  have hι : Isometry ι := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rfl
  let B' (p : I × I) := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα ι hι (B p)
  apply exists_fourth_holder_of_double_derivatives b hα hM u hu B'
  · intro i j x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) (ι x) = _
    rw [hBv]
    exact (double_field_constant_germ (hT i x) (hT j x)).fderiv.fderiv_eq
  · intro p
    exact (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα ι hι (B p)).trans (hBn p)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.DoubleFields ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.Calculus.SmoothExtension
variable {E P V ι Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def UniformPeriodicDoubleFieldBounds (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (α : ℝ) (u : Z → E → ℝ) : Prop :=
  ∀ T W : E → E, ContDiff ℝ ∞ T → ContDiff ℝ ∞ W →
    LatticePeriodic e lat T → LatticePeriodic e lat W →
    (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    ∃ M > 0, ∀ z, OAI.Analysis.PDE.Elliptic.HasDoubleFieldHolderBound {x | r x ≤ 0} α (u z) T W M
theorem UniformPeriodicDoubleFieldBounds.interior_fourth_bound
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r : E → ℝ} {α : ℝ}
    {u : Z → E → ℝ} (h : UniformPeriodicDoubleFieldBounds e lat r α u)
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hα : 0 ≤ α) (hu : ∀ z, ContDiff ℝ 4 (u z)) {a : E} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ z,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z) C := by
  classical
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ρ,hρ,T,hball,hT,hTp,hTtan,hTg⟩ :=
    OAI.Analysis.Calculus.SmoothExtension.exists_interior_periodic_constant_fields e lat hr hrp ha (fun i => b i)
  have hb (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :=
    h (T p.1) (T p.2) (hT p.1) (hT p.2) (hTp p.1) (hTp p.2) (hTtan p.1) (hTtan p.2)
  choose M hM hMb using hb
  let N := (∑ p, M p)+1
  have hsum : 0 ≤ ∑ p, M p := Finset.sum_nonneg (fun p _ => (hM p).le)
  have hN : 0 ≤ N := by dsimp [N]; linarith
  have hMN (p) : M p ≤ N := by
    have hle : M p ≤ ∑ q, M q :=
      Finset.single_le_sum (fun q _ => (hM q).le) (Finset.mem_univ p)
    dsimp [N]
    linarith
  let C := (Module.finrank ℝ E : ℝ)^4*N+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro z
  have hlocal : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
      ((Module.finrank ℝ E : ℝ)^4*N) := by
    suffices H : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ)^4*N) by
      simpa only [Fintype.card_fin] using H
    apply OAI.Analysis.PDE.Elliptic.fourth_holder_of_constant_field_germs b
      (K := {x | r x ≤ 0}) (S := closedBall a ρ ∩ {x | r x ≤ 0})
      (fun x hx => hx.2) hα hN (u z) (hu z) T
    · intro i x
      exact hTg i x x.property.1
    · intro i j
      obtain ⟨B,hB,hBn⟩ := hMb (i,j) z
      exact ⟨B,hB,hBn.trans (hMN (i,j))⟩
  exact hlocal.mono (by dsimp [C]; linarith)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathInteriorFourth ===
section
noncomputable section
open Set Module Metric
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
theorem InteriorThirdPathData.uniform_remainder_double_field_bounds
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    OAI.Analysis.PDE.Dirichlet.UniformPeriodicDoubleFieldBounds e lat r (d.exponent/2)
      (fun s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ => s.u) := by
  intro T W hT hW hTp hWp hTtan hWtan
  obtain ⟨M,hM,hjets⟩ := d.uniform_second_tangent_C2Holder e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁ T W
    (hT.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hW.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hTp hWp hTtan hWtan
  refine ⟨M,hM,?_⟩
  intro s
  obtain ⟨U,hUn,_,_,_,hU₂⟩ := hjets s
  exact OAI.Analysis.PDE.Elliptic.hasDoubleFieldHolderBound_of_C2Holder U hUn (fun x => (hU₂ x).symm)
theorem InteriorThirdPathData.interior_fourth_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4)} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
        (fun y => B₀ y+s.u y) C := by
  have hfields := d.uniform_remainder_double_field_bounds e lat hK hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hreg hrpos hpos₀ hpos₁
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hα1 : d.exponent/2 ≤ 1 := by linarith [d.exponent_lt_one]
  obtain ⟨ρ,hρ,C,hC,hbound⟩ := hfields.interior_fourth_bound hr.continuous hrp hα
    (fun s => s.smooth) ha
  have hc : IsCompact (closedBall a ρ ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a ρ).inter_right (isClosed_le hr.continuous continuous_const)
  obtain ⟨B,hB⟩ := OAI.Analysis.PDE.Elliptic.exists_fixed_fourth_holder hc B₀ hB₀ hα hα1
  refine ⟨ρ,hρ,C+‖B‖,add_pos_of_pos_of_nonneg hC (norm_nonneg B),?_⟩
  intro s
  have heq : (fun y => (B₀ y+s.u y)-B₀ y) = s.u := by funext y; ring
  have hsub : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) (d.exponent/2)
      (fun y => (B₀ y+s.u y)-B₀ y) C := by
    rw [heq]
    exact hbound s
  exact OAI.Analysis.PDE.Elliptic.restored_fourth_holder ((hB₀.of_le (by norm_num)).add s.smooth)
    (hB₀.of_le (by norm_num)) hsub B hB
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.UniformFourthRegularity ===
section
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
theorem InteriorThirdPathData.uniform_fourth_holder
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 5 B₀)
    (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ C > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} (d.exponent/2) (fun y => B₀ y+s.u y) C := by
  apply OAI.Analysis.PDE.Dirichlet.uniform_fourth_holder_of_local e lat hK hr.continuous hrp hbounded
    (fun s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ => fun y => B₀ y+s.u y)
    (fun s => (hB₀.of_le (by norm_num)).add s.smooth)
    (fun s => hBp.add s.periodic) (half_pos d.exponent_pos)
  intro x hx
  rcases eq_or_lt_of_le hx with hboundary | hinterior
  · exact d.boundary_fourth_estimate e lat hK hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁
      hbounded hreg hrpos hpos₀ hpos₁ hboundary
  · exact d.interior_fourth_estimate e lat hK hr hB₀ hF₀ hF₁ hrp hBp hp₀ hp₁
      hbounded hreg hrpos hpos₀ hpos₁ hinterior
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.ExistenceCore ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
theorem moore_densityPath_solvable_of_open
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
    (hpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hopen : ∀ s : SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F,
      ∀ᶠ t in 𝓝 s.t, t ∈ Icc (0 : ℝ) 1 →
        SmoothPathSolvable e lat r B₀ (initialDensity B₀ r) F t) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothPathSolvable e lat r B₀ (initialDensity B₀ r) F t := by
  let : Nonempty {x | r x ≤ 0} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hbase x hx) (hrpos x hx)
  obtain ⟨d⟩ := nonempty_initialPathData (hΩK := hΩD) e lat hK hr hB₀ hF
    hrp hBp hFp hbounded hne hreg hrpos hbase hdet hpos
  have hfourth := d.uniform_fourth_holder e lat hK hr (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (hF₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hBp hp₀ hFp hbounded hreg hrpos hpos₀ hpos
  have hlimits : HasC4PathLimits e lat d := hasC4PathLimits_of_uniform_fourth e lat hK d hr
    (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    hrp hBp hp₀ hFp hbounded hne hreg hpos₀ hpos hfourth
  apply OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable.all_parameters e lat
  · exact ⟨OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.initial e lat r B₀ F
      (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hbase hrpos,rfl⟩
  · exact OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.sequentially_closed_of_C4_limits e lat hK d hr
      (hB₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hF.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hrp hBp hbounded hreg hpos₀ hpos hlimits
  · exact hopen
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Density ===
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
private theorem continuityDensityAdd (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance
private theorem continuityDensitySMul (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ContinuousSMul ℝ X := inferInstance
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance densityLatticeAdd {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousAdd (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :=
  continuityDensityAdd (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
local instance densityLatticeSMul {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :=
  continuityDensitySMul (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
theorem exists_lattice_holder_field
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e lat f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T.val x = f x := by
  obtain ⟨T,hT⟩ := exists_periodic_holder_field e lat hK hr hrp hbounded f hf hfp hα hα1
  refine ⟨⟨T,?_⟩,hT⟩
  intro x l
  let y := e.symm ((e x).1+(l : P),(e x).2)
  have hy : r y = r x := hrp x l
  by_cases hx : r x ≤ 0
  · have hy' : r y ≤ 0 := hy ▸ hx
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show y ∈ {x | r x ≤ 0} from hy'),OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show x ∈ {x | r x ≤ 0} from hx),hT,hT]
    exact hfp x l
  · have hy' : ¬ r y ≤ 0 := hy ▸ hx
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ x
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension,zeroExtend,Set.mem_ofPred_eq,dif_neg hx,dif_neg hy']
public def densityPathLattice {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) (t : ℝ) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat :=
  (1-t) • F₀+t • F₁
omit [ProperSpace E] [Fintype ι] in
theorem continuous_densityPathLattice {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :
    Continuous (densityPathLattice F₀ F₁) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
omit [ProperSpace E] [Fintype ι] in
theorem densityPathLattice_value {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    {f₀ f₁ : E → ℝ} (h₀ : ∀ x : D, OAI.Analysis.Normed.Function.Holder.HolderMap.value F₀.val x = f₀ x)
    (h₁ : ∀ x : D, OAI.Analysis.Normed.Function.Holder.HolderMap.value F₁.val x = f₁ x) (t : ℝ) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (densityPathLattice F₀ F₁ t).val x = densityPath f₀ f₁ t x := by
  change (1-t)*OAI.Analysis.Normed.Function.Holder.HolderMap.value F₀.val x+t*OAI.Analysis.Normed.Function.Holder.HolderMap.value F₁.val x = _
  rw [h₀,h₁]
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m19 : Prop := ∀ (P : ℝ → Prop) (a b : ℝ), (∃ x : ℝ, ‖x‖ ≤ a ∧ P x) → a ≤ b → ∃ x : ℝ, ‖x‖ ≤ b ∧ P x
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m19
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → OAI.LS_SM.m15 → OAI.LS_SM.m16 → OAI.LS_SM.m17 → OAI.LS_SM.m18 → OAI.LS_SM.m19 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
