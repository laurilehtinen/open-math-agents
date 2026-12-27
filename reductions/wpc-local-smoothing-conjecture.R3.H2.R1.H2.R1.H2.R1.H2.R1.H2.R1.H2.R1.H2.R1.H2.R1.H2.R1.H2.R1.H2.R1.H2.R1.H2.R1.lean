import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Nonlinear.MatrixPositive ===
section
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic
theorem operatorCoordinateMatrix_eq_toMatrix {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : A.toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n × Fin s) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n × Fin s) ℝ).toBasis := by
  apply Matrix.ext
  intro i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  change inner ℝ (A (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) =
    inner ℝ (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (A (OAI.Analysis.PDE.Dirichlet.coordinateVector j))
  exact hA _ _
theorem operatorCoordinateMatrix_posSemidef {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ inner ℝ (A x) x) : (OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix A).PosSemidef := by
  rw [operatorCoordinateMatrix_eq_toMatrix A hA]
  exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hpos⟩
theorem operatorCoordinateMatrix_posDef {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) : (OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps := operatorCoordinateMatrix_posSemidef A hA hn
  apply hps.posDef_iff_isUnit.mpr
  rw [operatorCoordinateMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.EuclideanCoefficient ===
section
open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance euclideanCoefficientMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance euclideanCoefficientMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public def euclideanCoefficientMatrix : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A i j := inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  map_add' A B := by
    ext i j
    exact inner_add_left _ _ _
  map_smul' c A := by
    ext i j
    exact real_inner_smul_left _ _ _
theorem euclideanCoefficientMatrix_eq_toMatrix (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    euclideanCoefficientMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  exact hA _ _
theorem euclideanCoefficientMatrix_posDef (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) :
    (euclideanCoefficientMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps : (euclideanCoefficientMatrix A).PosSemidef := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hn⟩
  apply hps.posDef_iff_isUnit.mpr
  rw [euclideanCoefficientMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp
theorem ellipticTrace_eq_nondivergenceOperator
    (A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace A u x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (A y)) u x := by
  rw [OAI.Analysis.PDE.Elliptic.ellipticTrace, OAI.Analysis.PDE.Nonlinear.trace_comp_eq_coordinate_contraction
    (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold nondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hu]
  rfl
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.EuclideanCoefficientHolder ===
section
open InnerProductSpace Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
local instance euclideanHolderMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance euclideanHolderMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance euclideanHolderMatrixMapGroup :
    NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem norm_euclideanCoefficientMatrix_le (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) :
    ‖euclideanCoefficientMatrix A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  change ‖inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)‖ ≤ ‖A‖
  calc
    _ ≤ ‖A (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j 1 : (EuclideanSpace ℝ (Fin m)))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa using A.le_opNorm (EuclideanSpace.single i 1)
public def euclideanCoefficientMatrixCLM : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  euclideanCoefficientMatrix.mkContinuous 1 (fun A => by simpa using norm_euclideanCoefficientMatrix_le A)
theorem norm_euclideanCoefficientMatrixCLM_le : ‖(euclideanCoefficientMatrixCLM (m := m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖euclideanCoefficientMatrix A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_euclideanCoefficientMatrix_le A
theorem norm_euclideanCoefficientHolder_le {α : ℝ} (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) α) :
    ‖OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM euclideanCoefficientMatrixCLM B‖ ≤ ‖B‖ := by
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le euclideanCoefficientMatrixCLM B).trans
    ((mul_le_mul_of_nonneg_right norm_euclideanCoefficientMatrixCLM_le (norm_nonneg B)).trans_eq (one_mul _))
theorem exists_chart_matrix_holder_fields
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set (EuclideanSpace ℝ (Fin m))} (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)), Continuous A → ∀ N : ℝ, 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α),
        ‖B‖ ≤ C*N ∧ ‖b‖ ≤ C*N ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = euclideanCoefficientMatrix
          (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)))) ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) := by
  obtain ⟨C, hC, hfields⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_holder_fields G P hG hP hne hS hSc hdiam hα hα1
  refine ⟨C, hC, ?_⟩
  intro A hA N hN hAn hAh
  obtain ⟨B, b, hBn, hbn, hB, hb⟩ := hfields A hA N hN hAn hAh
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM euclideanCoefficientMatrixCLM B, b,
    (norm_euclideanCoefficientHolder_le B).trans hBn, hbn, ?_, hb⟩
  intro x hx
  change euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) = _
  rw [hB x hx]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.EuclideanChartEquation ===
section
open InnerProductSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
theorem toEuclideanCLM_euclideanCoefficientMatrix (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanCoefficientMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hrepr := A.toLinearMap.toMatrix_mulVec_repr b b x
  have hmul : (euclideanCoefficientMatrix A).mulVec (x : Fin m → ℝ) = (A x : Fin m → ℝ) := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact hrepr
  ext i
  exact (congrFun (Matrix.ofLp_toEuclideanCLM (euclideanCoefficientMatrix A) x) i).trans
    (congrFun hmul i)
theorem pullback_coefficient_isSymmetric (J A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) :
    (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _
theorem chart_nondivergence_equation {α : ℝ}
    (A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 1 P) (hu : ContDiff ℝ 2 u)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α)
    (x : (EuclideanSpace ℝ (Fin m))) (hA : (A (G x)).toLinearMap.IsSymmetric)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = euclideanCoefficientMatrix
      (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))))
    (hb : OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) (fun y => u (G y)) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (G x) +
        fderiv ℝ (fun y => u (G y)) x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x) := by
  let C := fun y => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))
  have hs : (C x).toLinearMap.IsSymmetric := pullback_coefficient_isSymmetric _ _ hA
  have he := ellipticTrace_eq_nondivergenceOperator C (fun y => u (G y)) (hu.comp hG) x hs
  have hc : nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) (fun y => u (G y)) x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (C y)) (fun y => u (G y)) x := by
    simp only [nondivergenceOperator, hB, C]
  rw [hc, ← he, hb]
  exact OAI.Analysis.PDE.Elliptic.ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable one_ne_zero (G x)) hG.contDiffAt hu.contDiffAt hinv
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InteriorPointwiseFields ===
section
open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_closedBall_holder_field (x₀ : E) {ρ α N : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : 0 ≤ N) (f : E → F)
    (hn : ∀ x ∈ closedBall x₀ ρ, ‖f x‖ ≤ N)
    (hh : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖f x - f y‖ ≤ N * ‖x-y‖^α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x ∈ closedBall x₀ ρ, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ N := by
  let S := closedBall x₀ ρ
  have hholder (x y : S) : ‖f x - f y‖ ≤ N * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  obtain ⟨g, hg, hgn⟩ := OAI.Analysis.PDE.Elliptic.exists_convex_holder_extension_of_bounds
    (show S.Nonempty from ⟨x₀, mem_closedBall_self hρ⟩)
    (isClosed_closedBall.isComplete) (convex_closedBall x₀ ρ) hα.le hN
    (fun x : S => f x) (OAI.Analysis.PDE.Nonlinear.continuous_of_holder_bound hα hholder)
    (fun x => hn x x.property) hholder
  exact ⟨g, fun x hx => hg ⟨x, hx⟩, hgn⟩
theorem exists_closedBall_matrix_field {m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) {ρ α N : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 < α) (hN : 0 ≤ N)
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hn : ∀ x ∈ closedBall x₀ ρ, ‖A x‖ ≤ N)
    (hh : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖A x - A y‖ ≤ N * ‖x-y‖^α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      (∀ x ∈ closedBall x₀ ρ, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A x)) ∧ ‖g‖ ≤ N := by
  obtain ⟨B, hB, hBn⟩ := exists_closedBall_holder_field x₀ hρ hα hN A hn hh
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM B, ?_,
    (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientHolder_le B).trans hBn⟩
  intro x hx
  change OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) = _
  rw [hB x hx]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Curvature ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance schauderCurvatureSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureHessianGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance schauderCurvatureHessianSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem chartCurvature_lipschitz_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith
theorem chartCurvature_norm_linear
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖chartCurvature u G z‖ ≤ L*N := by
  exact (hessian_linear_comp_norm _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_hessian_holder_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y => u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun y => u (G y))) x -
        fderiv ℝ (gradient (fun y => u (G y))) y‖ ≤
          (L^2*L^α + 3*L^2+L)*N*‖x-y‖^α) := by
  let J := fun x => (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := by
    intro x hx
    simpa only [J, ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz => (second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) hG1 hS hy hx
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL hN hα hα1
    hdiam hu2 huα hJn hJh hGh
  let B := fun x => pullbackEllipticOperator (J x) (A (G x))
  have he (x : E) : fderiv ℝ (gradient (fun y => u (G y))) x = B x + chartCurvature u G x := by
    simpa only [B, J, A, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
      chartCurvature] using hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x, he y]
    have hid : (B x + chartCurvature u G x) - (B y + chartCurvature u G y) =
        (B x-B y) + (chartCurvature u G x-chartCurvature u G y) := by abel
    rw [hid]
    have hc := chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α := Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hc' := hc.trans (mul_le_mul_of_nonneg_left hd (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hh x hx y hy) hc').trans_eq (by ring))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.LocalHolder ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
theorem holder_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
  have hgap : 0 < (R - r) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C + 2 * M / (R - r) ^ α := by positivity
  have hout (x y : E) (hx : x ∉ closedBall x₀ R) :
      ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
    have hxr : x ∉ closedBall x₀ r := fun h => hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R - r ≤ ‖x - y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx', ht, hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2 * M ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
        calc
          _ = (2 * M / (R - r) ^ α) * (R - r) ^ α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub, norm_neg]
      calc
        ‖f y‖ ≤ M := hb y
        _ ≤ 2 * M := by linarith only [hM]
        _ ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hy, sub_zero, norm_zero]
      positivity
  intro x y
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hy
  · exact hout x y hx
theorem exists_holder_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (hfc : HasCompactSupport f) (x₀ : E)
    {r R α C : ℝ} (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x := by
  obtain ⟨M, hb⟩ := hfc.exists_bound_of_continuous hf
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hb 0)
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  have hh' : ∀ x y, ‖b x - b y‖ ≤ (C + 2 * M / (R - r) ^ α) * dist x y ^ α := by
    intro x y
    change ‖f x - f y‖ ≤ _
    simpa only [dist_eq_norm] using holder_of_support_separated f x₀ hrR hα hC hM hs hb hh x y
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh', fun _ => rfl⟩
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.CutoffJet ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
local instance cutoffFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance cutoffFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def cutoffCommutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  u x • fderiv ℝ (fderiv ℝ χ) x +
    (fderiv ℝ χ x).smulRight (fderiv ℝ u x) +
    (fderiv ℝ u x).smulRight (fderiv ℝ χ x)
theorem cutoff_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x =
      χ x • fderiv ℝ (fderiv ℝ u) x + cutoffCommutator χ u x := by
  ext v w
  simp only [cutoffCommutator, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  ring
theorem contDiff_cutoffCommutator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (cutoffCommutator χ u) := by
  have hDχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hDDχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hDχ.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((hu.of_le (by norm_num)).smul hDDχ).add
    ((hDχ.of_le (by norm_num)).smulRight hDu)).add
    (hDu.smulRight (hDχ.of_le (by norm_num)))
theorem hasCompactSupport_cutoffCommutator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχc : HasCompactSupport χ) :
    HasCompactSupport (cutoffCommutator χ u) := by
  apply hχc.mono'
  intro x hx
  by_contra hnot
  apply hx
  ext v w
  have hD : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hDD : fderiv ℝ (fderiv ℝ χ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hnot (tsupport_fderiv_subset ℝ h))
  simp [cutoffCommutator, hD, hDD]
theorem exists_cutoff_hessian_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (x₀ : E) {r R α C : ℝ}
    (hrR : r < R) (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hs : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x := by
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hDD.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR))
  obtain ⟨K, hK, _, hKh⟩ := OAI.Analysis.PDE.Schauder.compact_C1_holder χ (hχ.of_le (by norm_num)) hχc hα hα1
  have hprod : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y‖ ≤
        (C + K * M) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have he : χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y =
        χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) +
        (χ x - χ y) • fderiv ℝ (fderiv ℝ u) x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)‖ +
          ‖(χ x - χ y) • fderiv ℝ (fderiv ℝ u) x‖ := norm_add_le _ _
      _ = |χ y| * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ +
          |χ x - χ y| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · apply mul_le_mul _ (hh x hx y hy) (norm_nonneg _) (by norm_num)
          rw [abs_of_nonneg (hχ01 y).1]
          exact (hχ01 y).2
        · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hKh x y) (hM x hx)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨H, hH⟩ := exists_holder_of_support_separated
    (fun x => χ x • fderiv ℝ (fderiv ℝ u) x) (hχ.continuous.smul hDD)
    hχc.smul_right x₀ hrR hα (by positivity) (by intro x hx; rw [hs x hx, zero_smul]) hprod
  let B := OAI.Analysis.PDE.Schauder.compactC1Holder (cutoffCommutator χ u) (contDiff_cutoffCommutator χ u hχ hu)
    (hasCompactSupport_cutoffCommutator χ u hχc) hα hα1
  refine ⟨H + B, ?_⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value H x + cutoffCommutator χ u x = _
  rw [hH x, cutoff_hessian χ u (hχ.of_le (by norm_num)) hu]
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationAlgebra ===
section
open Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance localizationFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance localizationFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure C2JetHolderBoundsOn (u : E → ℝ) (S : Set E) (α N : ℝ) : Prop where
  value : ∀ x ∈ S, ‖u x‖ ≤ N
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N
  value_sub : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ N*‖x-y‖^α
  first_sub : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ N*‖x-y‖^α
  second_sub : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ N*‖x-y‖^α
theorem localization_norm_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (v w : F) :
    ‖a • v-b • w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a • v-b • w = a • (v-w)+(a-b) • w := by module
  rw [he]
  simpa only [norm_smul] using norm_add_le (a • (v-w)) ((a-b) • w)
theorem localization_norm_smulRight_sub (a b v w : E →L[ℝ] ℝ) :
    ‖a.smulRight v-b.smulRight w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a.smulRight v-b.smulRight w = a.smulRight (v-w)+(a-b).smulRight w := by
    ext x y
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (a.smulRight (v-w)) ((a-b).smulRight w)
theorem cutoff_hessian_bounds_on
    (η u : E → ℝ) (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    {S : Set E} {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hηb : C2JetHolderBoundsOn η S α A) (hub : C2JetHolderBoundsOn u S α B) :
    (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x‖ ≤ 4*A*B) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x-
        fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) y‖ ≤ 8*A*B*‖x-y‖^α) := by
  let F₁ x := η x • fderiv ℝ (fderiv ℝ u) x
  let F₂ x := u x • fderiv ℝ (fderiv ℝ η) x
  let F₃ x := (fderiv ℝ η x).smulRight (fderiv ℝ u x)
  let F₄ x := (fderiv ℝ u x).smulRight (fderiv ℝ η x)
  have he x : fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x =
      F₁ x + (F₂ x+F₃ x+F₄ x) :=
    OAI.Analysis.PDE.Nonlinear.cutoff_hessian η u hη hu x
  have hnorm x (hx : x ∈ S) :
      ‖F₁ x‖ ≤ A*B ∧ ‖F₂ x‖ ≤ A*B ∧ ‖F₃ x‖ ≤ A*B ∧ ‖F₄ x‖ ≤ A*B := by
    dsimp [F₁,F₂,F₃,F₄]
    simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    refine ⟨mul_le_mul (hηb.value x hx) (hub.second x hx) (norm_nonneg _) hA,
      ?_,mul_le_mul (hηb.first x hx) (hub.first x hx) (norm_nonneg _) hA,?_⟩
    · exact (mul_le_mul (hub.value x hx) (hηb.second x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
    · exact (mul_le_mul (hub.first x hx) (hηb.first x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
  have hdiff x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖F₁ x-F₁ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₂ x-F₂ y‖ ≤ 2*A*B*‖x-y‖^α ∧
      ‖F₃ x-F₃ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₄ x-F₄ y‖ ≤ 2*A*B*‖x-y‖^α := by
    have hd : 0 ≤ ‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [F₁]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.value x hx) (hub.second_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.value_sub x hx y hy) (hub.second y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · dsimp only [F₂]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.value x hx) (hηb.second_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.value_sub x hx y hy) (hηb.second y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.first x hx) (hub.first_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.first_sub x hx y hy) (hub.first y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.first x hx) (hηb.first_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.first_sub x hx y hy) (hηb.first y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
  constructor
  · intro x hx
    rw [he]
    have hn := hnorm x hx
    have ht := norm_add_le (F₁ x) (F₂ x+F₃ x+F₄ x)
    have ht' := norm_add_le (F₂ x+F₃ x) (F₄ x)
    have ht'' := norm_add_le (F₂ x) (F₃ x)
    linarith
  · intro x hx y hy
    rw [he,he]
    have hid : F₁ x+(F₂ x+F₃ x+F₄ x)-(F₁ y+(F₂ y+F₃ y+F₄ y)) =
        (F₁ x-F₁ y)+((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y)) := by abel
    rw [hid]
    have hn := hdiff x hx y hy
    have ht := norm_add_le (F₁ x-F₁ y) ((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y))
    have ht' := norm_add_le ((F₂ x-F₂ y)+(F₃ x-F₃ y)) (F₄ x-F₄ y)
    have ht'' := norm_add_le (F₂ x-F₂ y) (F₃ x-F₃ y)
    linarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationCurvature ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_hessian_holder_bounded
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature u G y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature u G x-OAI.Analysis.PDE.Elliptic.chartCurvature u G y) := by abel
    rw [hid]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationJets ===
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance chartJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_smooth_jet_holder_bounds
    (η : E → ℝ) (hη : ContDiff ℝ 3 η) {S : Set E} (hS : IsCompact S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ C2JetHolderBoundsOn η S α A := by
  obtain ⟨A₀,hA₀,ha₀,hh₀⟩ := smooth_jet_compact_holder_bound η (hη.of_le (by norm_num)) hS hα hα1
  have hD : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨A₁,hA₁,ha₁,hh₁⟩ := smooth_jet_compact_holder_bound (fderiv ℝ η)
    (hD.of_le (by norm_num)) hS hα hα1
  obtain ⟨A₂,hA₂,ha₂,hh₂⟩ := smooth_jet_compact_holder_bound (fderiv ℝ (fderiv ℝ η))
    (hD.fderiv_right (by norm_num)) hS hα hα1
  refine ⟨A₀+A₁+A₂,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ (ha₀ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₁ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₂ x hx).trans (by linarith)
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₀
    exact (hh₀ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₁
    exact (hh₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₂
    exact (hh₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
theorem le_bounded_rpow {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith
omit [FiniteDimensional ℝ E] in
theorem chart_first_derivative_bound {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))
public def chartJetConstant (L D α : ℝ) : ℝ :=
  1+L+(L^2+L)+(L^2*L^α+(3*L^2+L)*D)+L*D+(L^2+L)*D
theorem chartJetConstant_pos {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < chartJetConstant L D α := by unfold chartJetConstant; positivity
theorem chart_jet_holder_bounds_explicit
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (chartJetConstant L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B]; positivity
  have hb₀ : 1 ≤ B := by dsimp [B]; nlinarith
  have hb₁ : L ≤ B := by dsimp [B]; nlinarith
  have hb₂ : T ≤ B := by dsimp [B]; nlinarith
  have hbH : H ≤ B := by dsimp [B]; nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B]; nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B]; nlinarith
  obtain ⟨hvn,hvh⟩ := chart_hessian_holder_bounded hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    chart_first_derivative_bound hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))
theorem exists_chart_jet_holder_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L]; linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L]; linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨chartJetConstant L D α,chartJetConstant_pos hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply chart_jet_holder_bounds_explicit hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  · intro x hx
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hu,← hU₂ ⟨G x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationSupport ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem holder_on_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (T : Set E) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x ∈ T, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x ∈ T, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ T ∩ closedBall x₀ R, ∀ y ∈ T ∩ closedBall x₀ R,
      ‖f x-f y‖ ≤ C*‖x-y‖^α) :
    ∀ x ∈ T, ∀ y ∈ T,
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
  have hgap : 0 < (R-r)^α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C+2*M/(R-r)^α := by positivity
  have hout (x y : E) (hxT : x ∈ T) (hyT : y ∈ T) (hx : x ∉ closedBall x₀ R) :
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
    have hxr : x ∉ closedBall x₀ r := fun h ↦ hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxT hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R-r ≤ ‖x-y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx',ht,hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2*M ≤ (2*M/(R-r)^α)*‖x-y‖^α := by
        calc
          _ = (2*M/(R-r)^α)*(R-r)^α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub,norm_neg]
      calc
        ‖f y‖ ≤ M := hb y hyT
        _ ≤ 2*M := by linarith only [hM]
        _ ≤ (2*M/(R-r)^α)*‖x-y‖^α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hyT hy,sub_zero,norm_zero]
      positivity
  intro x hxT y hyT
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x ⟨hxT,hx⟩ y ⟨hyT,hy⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hyT hxT hy
  · exact hout x y hxT hyT hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Reflection ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalReflection (e : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection
public def normalProjection (e x : E) : E := x - inner ℝ e x • e
omit [FiniteDimensional ℝ E] in
theorem normalReflection_apply (e x : E) (he : ‖e‖ = 1) :
    normalReflection e x = x - (2 * inner ℝ e x) • e := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he]
  norm_num [← mul_smul, neg_sub]
  simp [two_smul, two_mul, add_smul]
omit [FiniteDimensional ℝ E] in
theorem inner_normalReflection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalReflection e x) = -inner ℝ e x := by
  rw [normalReflection_apply e x he, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring
omit [FiniteDimensional ℝ E] in
theorem normalReflection_eq_self (e x : E) (he : ‖e‖ = 1)
    (hx : inner ℝ e x = 0) : normalReflection e x = x := by
  simp [normalReflection_apply e x he, hx]
omit [FiniteDimensional ℝ E] in
theorem inner_normalProjection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalProjection e x) = 0 := by
  simp [normalProjection, inner_sub_right, inner_smul_right, he]
omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalProjection (e x : E) (he : ‖e‖ = 1) :
    ‖x - normalProjection e x‖ = |inner ℝ e x| := by
  simp [normalProjection, norm_smul, he, Real.norm_eq_abs]
public def oddNormalExtension (e : E) (f : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ inner ℝ e x then f x else -f (normalReflection e x)
omit [FiniteDimensional ℝ E] in
theorem halfspace_value_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (_ : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : E) (hx : 0 ≤ inner ℝ e x) : |f x| ≤ H * |inner ℝ e x| ^ α := by
  have hz := inner_normalProjection e x he
  simpa only [hzero _ hz, sub_zero, norm_sub_normalProjection e x he] using
    hHolder x hx (normalProjection e x) hz.ge
omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_abs_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    |oddNormalExtension e f x| ≤ H * |inner ℝ e x| ^ α := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simpa only [oddNormalExtension, if_pos hx] using halfspace_value_le_height e he f hH hzero hHolder x hx
  · have hr : 0 ≤ inner ℝ e (normalReflection e x) := by
      rw [inner_normalReflection e x he]
      linarith
    simpa only [oddNormalExtension, if_neg hx, abs_neg, inner_normalReflection e x he] using
      halfspace_value_le_height e he f hH hzero hHolder (normalReflection e x) hr
omit [FiniteDimensional ℝ E] in
theorem opposite_heights_le_dist (e : E) (he : ‖e‖ = 1) (x y : E)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    |inner ℝ e x| ≤ ‖x - y‖ ∧ |inner ℝ e y| ≤ ‖x - y‖ := by
  have h := abs_real_inner_le_norm e (x - y)
  rw [he, one_mul, inner_sub_right, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))] at h
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  constructor <;> linarith
omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |oddNormalExtension e f x - oddNormalExtension e f y| ≤ 2 * H * ‖x - y‖ ^ α := by
  have hcross (a b : E) (ha : 0 ≤ inner ℝ e a) (hb : inner ℝ e b ≤ 0) :
      |oddNormalExtension e f a - oddNormalExtension e f b| ≤ 2 * H * ‖a - b‖ ^ α := by
    obtain ⟨hax, hbx⟩ := opposite_heights_le_dist e he a b ha hb
    have ha' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hax hα) hH)
    have hb' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hbx hα) hH)
    have ht := abs_sub (oddNormalExtension e f a) (oddNormalExtension e f b)
    linarith
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp only [oddNormalExtension, if_pos hx, if_pos hy]
    exact (hHolder x hx y hy).trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
  · exact hcross x y hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [abs_sub_comm, norm_sub_rev] using hcross y x hy (le_of_lt (lt_of_not_ge hx))
  · have hrx : 0 ≤ inner ℝ e (normalReflection e x) := by rw [inner_normalReflection e x he]; linarith
    have hry : 0 ≤ inner ℝ e (normalReflection e y) := by rw [inner_normalReflection e y he]; linarith
    have hh := hHolder (normalReflection e x) hrx (normalReflection e y) hry
    rw [← map_sub, (normalReflection e).norm_map] at hh
    simp only [oddNormalExtension, if_neg hx, if_neg hy, neg_sub_neg, abs_sub_comm]
    exact hh.trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Compact ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_oddNormalExtension (e : E) (u : E → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (oddNormalExtension e u) := by
  have hr : HasCompactSupport (u ∘ normalReflection e) := hu.comp_homeomorph (normalReflection e).toHomeomorph
  apply HasCompactSupport.intro' (hu.union hr) ((isClosed_tsupport u).union (isClosed_tsupport (u ∘ normalReflection e)))
  intro x hx
  have hx₁ : x ∉ tsupport u := fun h => hx (Or.inl h)
  have hx₂ : x ∉ tsupport (u ∘ normalReflection e) := fun h => hx (Or.inr h)
  have hu₁ := image_eq_zero_of_notMem_tsupport hx₁
  have hu₂ := image_eq_zero_of_notMem_tsupport hx₂
  simp only [Function.comp_apply] at hu₂
  simp [oddNormalExtension, hu₁, hu₂]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Interpolation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
theorem fderiv_norm_le_of_holder_remainder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {t A K b : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hf : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x t, ‖f y‖ ≤ A)
    (hder : ∀ y ∈ closedBall x t,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y - x‖ ^ b) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / t + K * t ^ b := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := x + t • v
  have hzx : z - x = t • v := by dsimp [z]; abel
  have hn : ‖z - x‖ = t := by rw [hzx, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ∈ closedBall x t := by
    simpa only [mem_closedBall, dist_eq_norm, hn] using (le_rfl : t ≤ t)
  have hr := Convex.norm_image_sub_le_of_norm_fderiv_le' hf
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (by simpa only [mem_closedBall, dist_eq_norm] using hy) hb) hK))
    (convex_closedBall x t) hx hz
  rw [hn] at hr
  have hvv : ‖f z - f x‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans (by linarith [hval z hz, hval x hx])
  have hd : ‖fderiv ℝ f x (z - x)‖ ≤ 2 * A + K * t ^ b * t := by
    have he : fderiv ℝ f x (z - x) = (f z - f x) - (f z - f x - fderiv ℝ f x (z - x)) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hvv hr)
  rw [hzx, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd
  calc
    ‖fderiv ℝ f x v‖ ≤ (2 * A + K * t ^ b * t) / t :=
      (le_div_iff₀ ht).2 (by nlinarith)
    _ = 2 * A / t + K * t ^ b := by field_simp
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ScaledInterpolation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
theorem fderiv_boundary_decay_of_scaled_holder
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A + B) * h ^ (a * b / (1 + b)) := by
  let k := a / (1 + b)
  let γ := a * b / (1 + b)
  have hden : 0 < 1 + b := by linarith
  have hk : 0 < k := div_pos ha hden
  have hkγ : k + γ = a := by dsimp [k, γ]; field_simp
  have hbγ : (1 + k) * b = b + γ := by dsimp [k, γ]; field_simp
  let t := h ^ (1 + k) / 2
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hh _) (by norm_num)
  have hth : t ≤ h / 2 := by
    have hp : h ^ (1 + k) ≤ h ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    simpa only [Real.rpow_one] using div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)
  have hsub : closedBall x t ⊆ closedBall x (h / 2) := closedBall_subset_closedBall hth
  have hp := fderiv_norm_le_of_holder_remainder ht
    (show 0 ≤ A * h ^ (1 + a) by positivity)
    (show 0 ≤ B / h ^ b by positivity) hb.le
    (fun y hy => hf y (hsub hy)) (fun y hy => hval y (hsub hy))
    (fun y hy => by
      have hd := hder y (hsub hy)
      rw [Real.div_rpow (norm_nonneg _) hh.le] at hd
      exact hd.trans_eq (by ring))
  have hpower : h ^ (1 + a) = h ^ (1 + k) * h ^ γ := by
    rw [← Real.rpow_add hh]
    congr 1
    linarith [hkγ]
  have hfirst : 2 * (A * h ^ (1 + a)) / t = 4 * A * h ^ γ := by
    rw [hpower]
    dsimp [t]
    field_simp
    ring
  have hsecond : (B / h ^ b) * t ^ b ≤ B * h ^ γ := by
    have htbase : t ≤ h ^ (1 + k) := by
      dsimp [t]
      linarith [Real.rpow_pos_of_pos hh (1 + k)]
    have hpow := Real.rpow_le_rpow ht.le htbase hb.le
    have he : (h ^ (1 + k)) ^ b = h ^ b * h ^ γ := by
      rw [← Real.rpow_mul hh.le, hbγ, Real.rpow_add hh]
    rw [he] at hpow
    calc
      (B / h ^ b) * t ^ b ≤ (B / h ^ b) * (h ^ b * h ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B * h ^ γ := by field_simp
  rw [hfirst] at hp
  dsimp only [γ] at *
  nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.RestrictedInterpolation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
theorem fderiv_boundary_decay_on_smaller_ball
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} {x : E} {h κ A B a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y ∈ closedBall x (κ * h / 2), DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x (κ * h / 2), ‖f y‖ ≤ A * h ^ (1 + a))
    (hder : ∀ y ∈ closedBall x (κ * h / 2),
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * (‖y - x‖ / h) ^ b) :
    ‖fderiv ℝ f x‖ ≤ (4 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  have hscale : 0 < κ * h := mul_pos hκ hh
  have hscaleh : κ * h ≤ h := mul_le_of_le_one_left hh.le hκ1
  have hscale1 : κ * h ≤ 1 := hscaleh.trans hh1
  have hkpow : 0 < κ ^ (1 + a) := Real.rpow_pos_of_pos hκ _
  have hp := fderiv_boundary_decay_of_scaled_holder hscale hscale1
    (show 0 ≤ A / κ ^ (1 + a) by positivity) hB ha hb hf
    (fun y hy => by
      have he : (A / κ ^ (1 + a)) * (κ * h) ^ (1 + a) = A * h ^ (1 + a) := by
        rw [Real.mul_rpow hκ.le hh.le]
        field_simp
      rw [he]
      exact hval y hy)
    (fun y hy => (hder y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (norm_nonneg _) hscale hscaleh) hb.le) hB))
  have hγ : 0 ≤ a * b / (1 + b) := by positivity
  have hpow := Real.rpow_le_rpow hscale.le hscaleh hγ
  have hcoef : 0 ≤ 4 * (A / κ ^ (1 + a)) + B := by positivity
  apply hp.trans
  convert mul_le_mul_of_nonneg_left hpow hcoef using 1 ; ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.GradientRestricted ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace
theorem fderiv_approaches_boundary_slope_on_smaller_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {v z : E} {h κ A B a b s : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ y ∈ closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - s * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - s • innerSL ℝ v‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  let x := z + h • v
  let L : E →L[ℝ] ℝ := s • innerSL ℝ v
  let f := fun y => u y - L y
  have hx : x ∈ closedBall x (κ * h / 2) := mem_closedBall_self (by positivity)
  have hfx (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      HasFDerivAt f (fderiv ℝ u y - L) y :=
    (hu y hy).hasFDerivAt.sub L.hasFDerivAt
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hheight : inner ℝ v x = h := by
    dsimp [x]
    rw [inner_add_right, hz, real_inner_smul_right, hvv]
    ring
  have hval (y) (hy : y ∈ closedBall x (κ * h / 2)) :
      ‖f y‖ ≤ (2 * A) * h ^ (1 + a) := by
    have hdist : ‖y - x‖ ≤ h / 2 := by
      have hd : ‖y - x‖ ≤ κ * h / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
      exact hd.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hh.le hκ1) (by norm_num))
    have hheightdiff : |inner ℝ v y - h| ≤ h / 2 := by
      calc
        |inner ℝ v y - h| = |inner ℝ v (y - x)| := by rw [inner_sub_right, hheight]
        _ ≤ h / 2 := (abs_real_inner_le_norm v (y - x)).trans
          (by simpa only [hv, one_mul] using hdist)
    have hypos : 0 ≤ inner ℝ v y := by linarith [(abs_le.mp hheightdiff).1]
    have hyupper : inner ℝ v y ≤ 2 * h := by linarith [(abs_le.mp hheightdiff).2]
    have hxz : ‖x - z‖ = h := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hynorm : ‖y - z‖ ≤ 2 * h := by
      have hn := norm_add_le (y - x) (x - z)
      rw [sub_add_sub_cancel, hxz] at hn
      linarith
    have he := hexp y hynorm hypos
    change |u y - s * inner ℝ v y| ≤ _
    calc
      _ ≤ A * h ^ a * inner ℝ v y := he
      _ ≤ A * h ^ a * (2 * h) := mul_le_mul_of_nonneg_left hyupper (by positivity)
      _ = (2 * A) * h ^ (1 + a) := by rw [Real.rpow_add hh, Real.rpow_one]; ring
  have hp := fderiv_boundary_decay_on_smaller_ball hh hh1 hκ hκ1 (show 0 ≤ 2 * A by positivity)
    hB ha hb (fun y hy => (hfx y hy).differentiableAt) hval (fun y hy => by
      rw [(hfx y hy).fderiv, (hfx x hx).fderiv]
      simpa only [sub_sub_sub_cancel_right] using hder y hy)
  rw [(hfx x hx).fderiv] at hp
  convert hp using 1 ; ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NormalJet ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem flat_boundary_fderiv_eq_normal {u : E → ℝ} {z v : E}
    (hu : DifferentiableAt ℝ u z) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z = (fderiv ℝ u z v) • innerSL ℝ v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  ext w
  let e := w - (inner ℝ v w) • v
  have he : inner ℝ v e = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
  have hde := flat_boundary_first_jet_of_local_zero hu hv hz he hzero
  change fderiv ℝ u z (w - (inner ℝ v w) • v) = 0 at hde
  rw [map_sub, map_smul] at hde
  change fderiv ℝ u z w = fderiv ℝ u z v * inner ℝ v w
  change fderiv ℝ u z w - inner ℝ v w * fderiv ℝ u z v = 0 at hde
  nlinarith
theorem fderiv_approaches_zero_trace
    {u : E → ℝ} {v z : E} {h κ A B a b : ℝ}
    (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hh : 0 < h) (hh1 : h ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b)
    (huz : DifferentiableAt ℝ u z)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0)
    (hu : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2), DifferentiableAt ℝ u y)
    (hexp : ∀ y, ‖y - z‖ ≤ 2 * h → 0 ≤ inner ℝ v y →
      |u y - (fderiv ℝ u z v) * inner ℝ v y| ≤ A * h ^ a * inner ℝ v y)
    (hder : ∀ y ∈ Metric.closedBall (z + h • v) (κ * h / 2),
      ‖fderiv ℝ u y - fderiv ℝ u (z + h • v)‖ ≤ B * (‖y - (z + h • v)‖ / h) ^ b) :
    ‖fderiv ℝ u (z + h • v) - fderiv ℝ u z‖ ≤
      (8 * A / κ ^ (1 + a) + B) * h ^ (a * b / (1 + b)) := by
  rw [flat_boundary_fderiv_eq_normal huz hv hz hzero]
  exact fderiv_approaches_boundary_slope_on_smaller_ball hv hz hh hh1 hκ hκ1
    hA hB ha hb hu hexp hder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Jets ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem flat_boundary_hessian_zero (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (e x v w : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) x v w = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ e
  have hell : ell ≠ 0 := by
    intro hh
    have hee := congrArg (fun L : E →L[ℝ] ℝ => L e) hh
    have hn : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hee))
  have hl : ∀ᶠ y in 𝓝 x, ell y = ell x → u y = 0 := by
    filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := x))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) x) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := OAI.Analysis.PDE.Dirichlet.level_set_tangent_hessian (x := x) (v := v) (z := w) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact hv) (by rw [hder]; exact hw)
  simpa [hder] using hh
omit [FiniteDimensional ℝ E] in
theorem boundary_bilinear_reflection (e : E) (he : ‖e‖ = 1)
    (H : E →L[ℝ] E →L[ℝ] ℝ)
    (ht : ∀ v w, inner ℝ e v = 0 → inner ℝ e w = 0 → H v w = 0)
    (hn : H e e = 0) (v w : E) :
    H (normalReflection e v) (normalReflection e w) = -H v w := by
  have hp := ht (normalProjection e v) (normalProjection e w)
    (inner_normalProjection e v he) (inner_normalProjection e w he)
  simp only [normalProjection, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero] at hp
  rw [normalReflection_apply e v he, normalReflection_apply e w he]
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero]
  nlinarith only [hp]
theorem boundary_first_reflection (u : E → ℝ) (hu : Differentiable ℝ u)
    (e x : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) (v : E) :
    fderiv ℝ u x (normalReflection e v) = -fderiv ℝ u x v := by
  have hf := OAI.Analysis.PDE.Elliptic.flat_boundary_fderiv_eq_normal (hu x) he hx (Filter.Eventually.of_forall hzero)
  rw [hf]
  change (fderiv ℝ u x e) * inner ℝ e (normalReflection e v) =
    -((fderiv ℝ u x e) * inner ℝ e v)
  rw [inner_normalReflection e v he]
  ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.C2Reflection ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_neg_pullback (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (L : E →L[ℝ] E) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => -u (L y))) x v w =
      -fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hfun : fderiv ℝ (fun y => -u (L y)) = fun y => -fderiv ℝ (u ∘ L) y := by
    funext y
    exact fderiv_neg
  rw [hfun]
  change fderiv ℝ (-(fderiv ℝ (u ∘ L))) x v w = _
  rw [fderiv_neg]
  change -(fderiv ℝ (fderiv ℝ (u ∘ L)) x v w) = _
  rw [OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L x v w]
theorem oddNormalExtension_jet_matching (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    (∀ x, inner ℝ e x = 0 → u x = -u (normalReflection e x)) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ u x = fderiv ℝ (fun y => -u (normalReflection e y)) x) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x =
      fderiv ℝ (fderiv ℝ (fun y => -u (normalReflection e y))) x) := by
  let R := normalReflection e
  let g := fun x => -u (R x)
  have hg : ContDiff ℝ 2 g := (hu.comp R.contDiff).neg
  have hd (x) : fderiv ℝ g x = -(fderiv ℝ u (R x)).comp R.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact (((hu.differentiable (by norm_num) (R x)).hasFDerivAt.comp x
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).neg).fderiv
  have hv (x) (hx : inner ℝ e x = 0) : u x = g x := by
    dsimp only [g, R]
    rw [normalReflection_eq_self e x he hx, hzero x hx]
    simp
  have hfirst (x) (hx : inner ℝ e x = 0) : fderiv ℝ u x = fderiv ℝ g x := by
    rw [hd]
    ext v
    change fderiv ℝ u x v = -fderiv ℝ u (R x) (R v)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_first_reflection u (hu.differentiable (by norm_num)) e x he hx hzero v, neg_neg]
  have hsecond (x) (hx : inner ℝ e x = 0) :
      fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ g) x := by
    ext v w
    have ht := second_fderiv_neg_pullback u hu R.toContinuousLinearEquiv.toContinuousLinearMap x v w
    change fderiv ℝ (fderiv ℝ g) x v w = _ at ht
    rw [ht]
    change fderiv ℝ (fderiv ℝ u) x v w = -fderiv ℝ (fderiv ℝ u) (R x) (R v) (R w)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_bilinear_reflection e he _
      (fun a b ha hb => flat_boundary_hessian_zero u hu e x a b he hx ha hb hzero)
      (hnormal x hx) v w, neg_neg]
  exact ⟨hv, hfirst, hsecond⟩
theorem contDiff_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    ContDiff ℝ 2 (oddNormalExtension e u) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  exact contDiff_two_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond
theorem second_fderiv_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0)
    (x v w : E) :
    fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x v w =
      if 0 ≤ inner ℝ e x then fderiv ℝ (fderiv ℝ u) x v w
      else -fderiv ℝ (fderiv ℝ u) (normalReflection e x) (normalReflection e v) (normalReflection e w) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  have hh := second_fderiv_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond x
  change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x = _ at hh
  rw [hh]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [levelGlue, hx]
  · simp only [levelGlue, if_neg hx]
    exact second_fderiv_neg_pullback u hu (normalReflection e).toContinuousLinearEquiv.toContinuousLinearMap x v w
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Laplacian ===
section
noncomputable section
open Set InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem normalReflection_coordinate {m : ℕ} (k j : Fin m) :
    normalReflection (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if j = k then -EuclideanSpace.single j 1 else EuclideanSpace.single j 1 := by
  rw [normalReflection_apply _ _ (by simp)]
  by_cases hj : j = k
  · subst j
    simp only []
    simp [two_smul]
  · simp [hj, Ne.symm hj, EuclideanSpace.inner_single_left]
theorem laplacian_eq_normal_boundary {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0) (x : EuclideanSpace ℝ (Fin m)) (hx : x k = 0) :
    laplacian u x = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  rw [laplacian_coordinate]
  apply Finset.sum_eq_single k
  · intro j _ hj
    apply flat_boundary_hessian_zero u hu (EuclideanSpace.single k 1) x _ _ (by simp)
    · simpa [EuclideanSpace.inner_single_left] using hx
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · intro y hy
      exact hzero y (by simpa [EuclideanSpace.inner_single_left] using hy)
  · simp
theorem contDiff_odd_of_boundary_laplacian_zero {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) :
    ContDiff ℝ 2 (oddNormalExtension (EuclideanSpace.single k 1) u) := by
  apply contDiff_oddNormalExtension _ (by simp) u hu
  · intro x hx
    exact hzero x (by simpa [EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    have hx' : x k = 0 := by simpa [EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'
theorem laplacian_oddNormalExtension {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) x =
      oddNormalExtension (EuclideanSpace.single k 1) (laplacian u) x := by
  let e := EuclideanSpace.single k (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hz (x) (hx : inner ℝ e x = 0) : u x = 0 :=
    hzero x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  have hn (x) (hx : inner ℝ e x = 0) : fderiv ℝ (fderiv ℝ u) x e e = 0 := by
    have hx' : x k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'
  rw [laplacian_coordinate]
  change (∑ j : Fin m, fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) = oddNormalExtension e (laplacian u) x
  simp_rw [second_fderiv_oddNormalExtension e he u hu hz hn]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp only [if_pos hx, oddNormalExtension]
    rw [laplacian_coordinate]
  · simp only [if_neg hx, oddNormalExtension]
    rw [laplacian_coordinate, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [e]
    rw [normalReflection_coordinate]
    by_cases hj : j = k <;> simp [hj]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SchauderZero ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem halfspace_schauder_zero_trace_forcing {m : ℕ} (hm : 3 ≤ m)
    (k : Fin m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      (∀ x, x k = 0 → laplacian u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨2 * C, by positivity, ?_⟩
  intro u hu huc hz hl H hH hh x hx y hy
  let e := EuclideanSpace.single k (1 : ℝ)
  let U := oddNormalExtension e u
  have hU : ContDiff ℝ 2 U := contDiff_odd_of_boundary_laplacian_zero k u hu hz hl
  have hUc : HasCompactSupport U := hasCompactSupport_oddNormalExtension e u huc
  have hLap (a b : EuclideanSpace ℝ (Fin m)) :
      |laplacian U a - laplacian U b| ≤ (2 * H) * ‖a - b‖ ^ α := by
    change |laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) a -
      laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) b| ≤ _
    rw [laplacian_oddNormalExtension k u hu hz hl, laplacian_oddNormalExtension k u hu hz hl]
    apply oddNormalExtension_holder _ (by simp) _ hα.le hH
    · intro z hz'
      exact hl z (by simpa [EuclideanSpace.inner_single_left] using hz')
    · intro a ha b hb
      exact hh a (by simpa [EuclideanSpace.inner_single_left] using ha)
        b (by simpa [EuclideanSpace.inner_single_left] using hb)
  have hnormal (z) (hz' : inner ℝ e z = 0) : fderiv ℝ (fderiv ℝ u) z e e = 0 := by
    have heq : z k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hz'
    rw [← laplacian_eq_normal_boundary k u hu hz z heq]
    exact hl z heq
  have hzero (z) (hz' : inner ℝ e z = 0) : u z = 0 :=
    hz z (by simpa [e, EuclideanSpace.inner_single_left] using hz')
  have hsame (z) (hz' : 0 ≤ z k) : fderiv ℝ (fderiv ℝ U) z = fderiv ℝ (fderiv ℝ u) z := by
    ext v w
    change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) z v w = _
    rw [second_fderiv_oddNormalExtension e (by simp [e]) u hu hzero hnormal]
    simp [e, EuclideanSpace.inner_single_left, hz']
  have h := hb U hU hUc (2 * H) (by positivity) hLap y x
  rw [hsame x hx, hsame y hy] at h
  calc
    _ ≤ C * (2 * H) * ‖x - y‖ ^ α := h
    _ = (2 * C) * H * ‖x - y‖ ^ α := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SupportBounds ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem hessian_zero_outside_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x : E) (hx : x ∉ tsupport u) : fderiv ℝ (fderiv ℝ u) x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  exact hx ((tsupport_fderiv_subset ℝ) ((tsupport_fderiv_subset ℝ) hh))
local instance supportFirstGroup (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportFirstSpace (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportSecondGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportSecondSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem halfspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H * (2 * R + 1) ^ α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R + 1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R + 1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
    have hzk : 0 ≤ z k := by simp [z]; linarith
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x - z‖ ≤ 2 * R + 1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x hx z hzk
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx)]
    rw [norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (by linarith : 0 ≤ 2 * R + 1) α)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.Localization ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance chartLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartLocalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartLocalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartLocalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_cutoff_chart_hessian_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) (η : E → ℝ) (hη : ContDiff ℝ 3 η)
    (T : Set E) (hTc : IsClosed T) (hTv : Convex ℝ T)
    (x₀ : E) {r R : ℝ} (hrR : r < R) (hs : tsupport η ⊆ closedBall x₀ r)
    {Ω K : Set E} (himage : MapsTo G (T ∩ closedBall x₀ R) K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x‖ ≤ C*‖U‖) ∧
      (∀ x ∈ T, ∀ y ∈ T,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  let S := T ∩ closedBall x₀ R
  have hSc : IsCompact S := (isCompact_closedBall x₀ R).inter_left hTc
  have hSv : Convex ℝ S := hTv.inter (convex_closedBall x₀ R)
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη hSc hα hα1
  obtain ⟨B,hB,hGB⟩ := exists_chart_jet_holder_bound G hG hSc hSv himage
    (hΩK := hΩK) hα hα1
  let C := 8*A*B+8*A*B/(R-r)^α
  have hgap : 0 < (R-r)^α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hC : 0 < C := by dsimp [C]; positivity
  have hC4 : 4*A*B ≤ C := by
    have hab : 0 ≤ A*B := mul_nonneg hA.le hB.le
    have hq : 0 ≤ 8*A*B/(R-r)^α := by positivity
    dsimp [C]
    nlinarith
  refine ⟨C,hC,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  let v := fun z ↦ u (G z)
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hvB := hGB u hu U hU₀ hU₁ hU₂
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv
    hA.le (mul_nonneg hB.le (norm_nonneg U)) hηA hvB
  have hFzero x (hx : x ∉ closedBall x₀ r) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x (hxT : x ∈ T) : ‖F x‖ ≤ (4*A*B)*‖U‖ := by
    by_cases hx : x ∈ closedBall x₀ R
    · exact (hFn x ⟨hxT,hx⟩).trans_eq (by ring)
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall hrR.le h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F T x₀ hrR hα
    (C := (8*A*B)*‖U‖) (M := (4*A*B)*‖U‖) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) hFnT (by
      intro x hx y hy
      exact (hFh x hx y hy).trans_eq (by ring))
  constructor
  · intro x hx
    exact (hFnT x hx).trans (mul_le_mul_of_nonneg_right hC4 (norm_nonneg U))
  · intro x hx y hy
    exact (hFhT x hx y hy).trans_eq (by dsimp [C]; ring)
theorem exists_halfspace_cutoff_chart_hessian_bound {m : ℕ} (k : Fin m)
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (hG : ContDiff ℝ 3 G)
    (η : EuclideanSpace ℝ (Fin m) → ℝ) (hη : ContDiff ℝ 3 η)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r R : ℝ} (hrR : r < R)
    (hs : tsupport η ⊆ closedBall x₀ r)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))}
    (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall x₀ R) K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ η z*u (G z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  have hTc : IsClosed ({x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k}) :=
    isClosed_le continuous_const (by fun_prop)
  have hTv : Convex ℝ ({x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k}) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x+b • y) k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact exists_cutoff_chart_hessian_bound G hG η hη _ hTc hTv x₀ hrR hs himage hα hα1
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformLinear ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance uniformLinearFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem localization_affine_first (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x : (EuclideanSpace ℝ (Fin m))) :
    fderiv ℝ (fun z ↦ v (b+A z)) x = (fderiv ℝ v (b+A x)).comp A := by
  have ha : HasFDerivAt (fun z ↦ b+A z) A x := by
    simpa only [zero_add] using A.hasFDerivAt.const_add b
  exact ((hv.differentiable (by norm_num) _).hasFDerivAt.comp x ha).fderiv
theorem localization_affine_second_norm (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x : (EuclideanSpace ℝ (Fin m))) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  exact OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A b x
theorem localization_affine_second_sub_norm (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x y : (EuclideanSpace ℝ (Fin m))) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x-
      fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  intro a c
  simp only [sub_apply, OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A]
public def affineJetConstant (P α : ℝ) : ℝ :=
  1+P+P^2+P^α+P^α*P+P^α*P^2
theorem affineJetConstant_bounds {P α : ℝ} (hP : 0 ≤ P) :
    0 < affineJetConstant P α ∧ 1 ≤ affineJetConstant P α ∧
    P ≤ affineJetConstant P α ∧ P^2 ≤ affineJetConstant P α ∧
    P^α ≤ affineJetConstant P α ∧ P^α*P ≤ affineJetConstant P α ∧
    P^α*P^2 ≤ affineJetConstant P α := by
  have hpow := Real.rpow_nonneg hP α
  have hsq := sq_nonneg P
  have h1 := mul_nonneg hpow hP
  have h2 := mul_nonneg hpow hsq
  unfold affineJetConstant
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem localization_affine_rpow (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b x y : (EuclideanSpace ℝ (Fin m)))
    {P α : ℝ} (hP : 0 ≤ P) (hA : ‖A‖ ≤ P) (hα : 0 ≤ α) :
    ‖(b+A x)-(b+A y)‖^α ≤ P^α*‖x-y‖^α := by
  have he : (b+A x)-(b+A y) = A (x-y) := by rw [map_sub]; abel
  rw [he, ← Real.mul_rpow hP (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hα
theorem C2JetHolderBoundsOn.affine_uniform
    {v : (EuclideanSpace ℝ (Fin m)) → ℝ} (hv : ContDiff ℝ 2 v) {S T : Set (EuclideanSpace ℝ (Fin m))} {α N P : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hα : 0 ≤ α)
    (hb : C2JetHolderBoundsOn v S α N) (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m)))
    (hA : ‖A‖ ≤ P) (himage : MapsTo (fun z ↦ b+A z) T S) :
    C2JetHolderBoundsOn (fun z ↦ v (b+A z)) T α (affineJetConstant P α*N) := by
  obtain ⟨_,hq0,hq1,hq2,hqa,hqa1,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hd x y := localization_affine_rpow A b x y hP hA hα
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (hb.value _ (himage hx)).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hq0 hN)
  · intro x hx
    rw [localization_affine_first v hv A]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*P := mul_le_mul (hb.first _ (himage hx)) hA (norm_nonneg _) hN
      _ = P*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := localization_affine_second_norm v hv A b x
      _ ≤ N*P^2 := mul_le_mul (hb.second _ (himage hx)) hA2 (sq_nonneg _) hN
      _ = P^2*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ N*‖(b+A x)-(b+A y)‖^α := hb.value_sub _ (himage hx) _ (himage hy)
      _ ≤ N*(P^α*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hd x y) hN
      _ = (P^α*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [localization_affine_first v hv A,localization_affine_first v hv A]
    have he : (fderiv ℝ v (b+A x)).comp A-(fderiv ℝ v (b+A y)).comp A =
        (fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)).comp A := by ext z; rfl
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P := mul_le_mul
        (hb.first_sub _ (himage hx) _ (himage hy)) hA (norm_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) hP
      _ = (P^α*P*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa1 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm v hv A b x y
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul
        (hb.second_sub _ (himage hx) _ (himage hy)) hA2 (sq_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) (sq_nonneg _)
      _ = (P^α*P^2*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformInteriorJets ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
local instance interiorJetFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorJetFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorJetSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorJetSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem jet_bounds_on_ball_of_hessian_holder
    (v : (EuclideanSpace ℝ (Fin m)) → ℝ) (hv : ContDiff ℝ 2 v) {α N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N)
    (h0 : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ‖v x‖ ≤ N)
    (h1 : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ‖fderiv ℝ v x‖ ≤ N)
    (h2 : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ N)
    (hH : ∀ x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2, ∀ y ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2,
      ‖fderiv ℝ (fderiv ℝ v) x-fderiv ℝ (fderiv ℝ v) y‖ ≤ N*‖x-y‖^α) :
    C2JetHolderBoundsOn v (closedBall 0 2) α (6*N) := by
  have hscale x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) y (hy : y ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) :
      ‖x-y‖ ≤ 5*‖x-y‖^α := by
    have hx' : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hd4 : ‖x-y‖ ≤ 4 := (norm_sub_le x y).trans (by linarith)
    simpa only [show (1:ℝ)+4=5 by norm_num] using
      le_bounded_rpow (norm_nonneg _) (by norm_num : (0:ℝ)≤4) hd4 hα hα1
  have hN6 : N ≤ 6*N := by linarith
  refine ⟨fun x hx ↦ (h0 x hx).trans hN6,fun x hx ↦ (h1 x hx).trans hN6,
    fun x hx ↦ (h2 x hx).trans hN6,?_,?_,?_⟩
  · intro x hx y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) h1 (convex_closedBall 0 2) hy hx
    have hs := mul_le_mul_of_nonneg_left (hscale x hx y hy) hN
    have hp := Real.rpow_nonneg (norm_nonneg (x-y)) α
    nlinarith
  · intro x hx y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      h2 (convex_closedBall 0 2) hy hx
    have hs := mul_le_mul_of_nonneg_left (hscale x hx y hy) hN
    have hp := Real.rpow_nonneg (norm_nonneg (x-y)) α
    nlinarith
  · intro x hx y hy
    exact (hH x hx y hy).trans (mul_le_mul_of_nonneg_right hN6
      (Real.rpow_nonneg (norm_nonneg _) _))
theorem stored_jet_affine_uniform
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P)
    (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hU0 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hU1 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (hU2 : ∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m))) (hA : ‖A‖ ≤ P)
    (himage : MapsTo (fun z ↦ b+A z) (closedBall 0 2) Kset) :
    C2JetHolderBoundsOn (fun z ↦ u (b+A z)) (closedBall 0 2) α
      (6*(affineJetConstant P α*‖U‖)) := by
  obtain ⟨hQ,hq0,hq1,hq2,_,_,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hN := norm_nonneg U
  have h0 x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) : ‖u (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU0 ⟨b+A x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have h1 x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) : ‖fderiv ℝ u (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU1 ⟨b+A x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have h2 x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) : ‖fderiv ℝ (fderiv ℝ u) (b+A x)‖ ≤ ‖U‖ := by
    rw [← hU2 ⟨b+A x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  have hH x (hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) y (hy : y ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2) :
      ‖fderiv ℝ (fderiv ℝ u) (b+A x)-fderiv ℝ (fderiv ℝ u) (b+A y)‖ ≤
        ‖U‖*‖(b+A x)-(b+A y)‖^α := by
    rw [← hU2 ⟨b+A x,himage hx⟩,← hU2 ⟨b+A y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨b+A x,himage hx⟩ ⟨b+A y,himage hy⟩
  apply jet_bounds_on_ball_of_hessian_holder (fun z ↦ u (b+A z))
    (hu.comp (contDiff_const.add A.contDiff))
    hα hα1 (mul_nonneg hQ.le hN)
  · intro x hx
    apply (h0 x hx).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq0 hN
  · intro x hx
    rw [localization_affine_first u hu A]
    calc
      _ ≤ ‖fderiv ℝ u (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖*P := mul_le_mul (h1 x hx) hA (norm_nonneg _) hN
      _ = P*‖U‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) (b+A x)‖*‖A‖^2 := localization_affine_second_norm u hu A b x
      _ ≤ ‖U‖*P^2 := mul_le_mul (h2 x hx) hA2 (sq_nonneg _) hN
      _ = P^2*‖U‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) (b+A x)-fderiv ℝ (fderiv ℝ u) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm u hu A b x y
      _ ≤ (‖U‖*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul (hH x hx y hy) hA2
        (sq_nonneg _) (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (‖U‖*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (localization_affine_rpow A b x y hP hA hα) hN) (sq_nonneg _)
      _ = (P^α*P^2*‖U‖)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CutoffForcing ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def matrixEntryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
@[simp] theorem matrixEntryCLM_apply {m : ℕ} (i j : Fin m) (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixEntryCLM i j A = A i j := rfl
public def cutoffForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℝ)
      (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1) F +
    ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℝ)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j) A)
      (compactC1Holder
        (cutoffCommutatorEntry χ u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (contDiff_cutoffCommutatorEntry χ u hχ hu _ _)
        (hasCompactSupport_cutoffCommutatorEntry χ u hχc _ _) hα hα1)
theorem cutoffForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffForcing hα hα1 A F χ u hχ hχc hu) x =
      χ x * OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        cutoffCommutatorEntry χ u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x := by
  simp [cutoffForcing]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rfl
theorem cutoffForcing_equation {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u)
    (heq : ∀ x ∈ Function.support χ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x)
    (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (fun y => χ y * u y) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffForcing hα hα1 A F χ u hχ hχc hu) x := by
  rw [cutoffForcing_value, nondivergence_cutoff _ χ u (hχ.of_le (by norm_num)) hu]
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [heq x hx]
theorem cutoffCommutatorEntry_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (v w x : E) (hx : x ∉ tsupport χ) :
    cutoffCommutatorEntry χ u v w x = 0 := by
  have hD : fderiv ℝ χ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  have hDD : fderiv ℝ (fderiv ℝ χ) x = 0 := by
    by_contra h
    exact hx (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ h))
  simp [cutoffCommutatorEntry, hD, hDD]
theorem cutoffForcing_zero {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin m)) (hx : x ∉ tsupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffForcing hα hα1 A F χ u hχ hχc hu) x = 0 := by
  rw [cutoffForcing_value]
  have hc : χ x = 0 := by
    by_contra h
    exact hx (subset_closure h)
  simp [hc, cutoffCommutatorEntry_zero χ u _ _ x hx]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.LocalBootstrap ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem cutoff_small_coefficient_holder {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (hPD : ∀ x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R) (hu : ContDiff ℝ 2 u)
    (heq : ∀ x ∈ Function.support χ,
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    ∃ U : GlobalC2Holder m α, globalC2Value U = fun x => χ x * u x := by
  let A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1 - B
  have hA (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x := rfl
  let f : SupportedHolder m α R :=
    ⟨cutoffForcing hα.le hα1.le A F χ u hχ hχc hu, by
      intro x hx
      exact cutoffForcing_zero hα.le hα1.le A F χ u hχ hχc hu x (fun h => hx (hχR h))⟩
  obtain ⟨U, hU, hbound⟩ := compact_C2_small_coefficient_holder hm hα hα1 B hB hsmall hPD
    (fun x => χ x * u x) ((hχ.of_le (by norm_num)).mul hu) hχc.mul_right f (by
      intro x
      change nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun y => χ y * u y) x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffForcing hα.le hα1.le A F χ u hχ hχc hu) x
      exact cutoffForcing_equation hα.le hα1.le A F χ u hχ hχc hu heq x)
  exact ⟨U, hU⟩
theorem local_small_coefficient_holder {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (hPD : ∀ x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R) (hu : ContDiff ℝ 2 u)
    (heq : ∀ x ∈ Function.support χ,
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ : IsOpen Ω) (hχone : ∀ x ∈ Ω, χ x = 1) :
    ∃ C > 0, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨U, hU⟩ := cutoff_small_coefficient_holder hm hα hα1 B hB hsmall hPD
    F χ u hχ hχc hχR hu heq
  have hD (x) (hx : x ∈ Ω) : fderiv ℝ (fderiv ℝ (globalC2Value U)) x =
      fderiv ℝ (fderiv ℝ u) x := by
    have hg : globalC2Value U =ᶠ[𝓝 x] u := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      rw [hU]
      change χ z * u z = u z
      rw [hχone z hz, one_mul]
    exact (hg.fderiv (𝕜 := ℝ)).fderiv_eq
  let H := globalHessianHolder hα.le U
  refine ⟨‖H‖ + 1, by positivity, ?_⟩
  intro x hx y hy
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα.le U) x -
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα.le U) y‖ ≤ ‖H‖ * (dist x y) ^ α at hh
  rw [globalHessianHolder_apply, globalHessianHolder_apply, hD x hx, hD y hy, dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Freeze ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem exists_small_positive_rpow_mul {α K ε ρ : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ K * r ^ α < ε := by
  obtain ⟨t, ht, hKt⟩ := exists_pos_mul_lt hε K
  let r := min ρ (t ^ α⁻¹) / 2
  have hroot : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith [min_le_left ρ (t ^ α⁻¹)]
  have hrt : r < t ^ α⁻¹ := by dsimp [r]; linarith [min_le_right ρ (t ^ α⁻¹)]
  have hrpow : r ^ α < t := by
    have hh := Real.rpow_lt_rpow hr.le hrt hα
    rw [Real.rpow_inv_rpow ht.le hα.ne'] at hh
    exact hh
  exact ⟨r, hr, hrρ, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrpow.le hK) (by nlinarith)⟩
theorem exists_small_localized_difference
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α ε ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hρ : 0 < ρ)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) :
    ∃ r > 0, r < ρ ∧ ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
        dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
      ‖B‖ < ε ∧ (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨C, hC, hb⟩ := exists_localized_difference_holder (E := E) (F := F) hα.le hα1.le
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_small_positive_rpow_mul hα
    (mul_nonneg hC.le (norm_nonneg f)) hε hρ
  obtain ⟨B, hval, hnorm, hs⟩ := hb f x₀ r hr.le
  exact ⟨r, hr, hrρ, B, hval, hnorm.trans_lt (by nlinarith [hsmall]), hs⟩
theorem posDef_identity_cutoff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hA : t ≠ 0 → A.PosDef) :
    (1 - t • (1 - A)).PosDef := by
  have hI : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
  by_cases ht0 : t = 0
  · simpa [ht0] using hI
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hsum := Matrix.PosDef.posSemidef_add
    (hI.posSemidef.smul (show 0 ≤ 1 - t by linarith)) ((hA ht0).smul htpos)
  have he : (1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • A = 1 - t • (1 - A) := by
    simp only [sub_smul, smul_sub, one_smul]
    abel
  rwa [he] at hsum
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Unscale ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem hessian_holder_of_dilate {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r s α C : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + r • z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + r • z))) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ D > 0, ∀ x ∈ ball x₀ (r * s), ∀ y ∈ ball x₀ (r * s),
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ D * ‖x - y‖ ^ α := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    r⁻¹ • ContinuousLinearMap.id ℝ _
  let v := fun z => u (x₀ + r • z)
  let inv := fun z => r⁻¹ • (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + r • inv z = z := by
    dsimp [inv]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (r * s)) : inv z ∈ ball 0 s := by
    change ‖r⁻¹ • (z - x₀) - 0‖ < s
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hz' : ‖z - x₀‖ < r * s := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ < r⁻¹ * (r * s) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hr)
      _ = s := by field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L a) (L b) = fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ (inv z) (L a) (L b)
    simp only [smul_apply, ContinuousLinearMap.id_apply] at h
    change fderiv ℝ (fderiv ℝ v) (inv z) (L a) (L b) = _ at h
    rw [hpoint] at h
    dsimp [L] at h
    simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h
  let D := C * ‖L‖ ^ 2 * |r⁻¹| ^ α + 1
  have hDpos : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hDpos, ?_⟩
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L (by
      intro a b
      simp only [sub_apply, hD])
  have hdist : ‖inv x - inv y‖ = |r⁻¹| * ‖x - y‖ := by
    have he : inv x - inv y = r⁻¹ • (x - y) := by dsimp [inv]; rw [← smul_sub]; congr 1; abel
    rw [he, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ * ‖L‖ ^ 2 := hnorm
    _ ≤ (C * ‖inv x - inv y‖ ^ α) * ‖L‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hh _ (hinv x hx) _ (hinv y hy)) (sq_nonneg _)
    _ = (C * ‖L‖ ^ 2 * |r⁻¹| ^ α) * ‖x - y‖ ^ α := by
      rw [hdist, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      ring
    _ ≤ D * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith)
      (Real.rpow_nonneg (norm_nonneg _) _)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Pointwise ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem normalized_pointwise_schauder {m : ℕ} (hm : 3 ≤ m) {α ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hA₀ : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀ = 1)
    (hPD : ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (heq : ∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    ∃ s > 0, ∃ C > 0, ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  let K := 2 * ((m : ℝ) * m) * ‖poissonHolderOperator hm hα hα1 2‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨ε, hε, hεK⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num) K
  obtain ⟨r, hr, hrρ, B, hBval, hBnorm, hBsupport⟩ :=
    exists_small_localized_difference hα hα1 hε (show 0 < ρ / 4 by positivity) A x₀
  have hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 2‖ < 1 := by
    calc
      _ = K * ‖B‖ := by dsimp only [K]; ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_left hBnorm.le hK
      _ < 1 := hεK
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + r • y
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ ≤ 2) : φ y ∈ ball x₀ ρ := by
    change ‖x₀ + r • y - x₀‖ < ρ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left hy hr.le
      _ < ρ := by linarith
  have hBPD (y : EuclideanSpace ℝ (Fin m)) : (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y).PosDef := by
    rw [hBval]
    simp only [dilatedDifference, hA₀]
    apply posDef_identity_cutoff _ (radialCutoff_nonneg 1 y) (radialCutoff_le_one 1 y)
    intro hy
    apply hPD _ (hnear y ?_)
    by_contra hh
    exact hy (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
  let χ : EuclideanSpace ℝ (Fin m) → ℝ := radialCutoff (1 / 4)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχnorm (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ Function.support χ) : ‖y‖ ≤ 1 / 2 := by
    change χ y ≠ 0 at hy
    by_contra hh
    exact hy (radialCutoff_zero (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith [lt_of_not_ge hh]))
  have hχR : tsupport χ ⊆ closedBall 0 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    simp only [mem_closedBall, dist_zero_right]
    linarith [hχnorm y hy]
  let v := fun y => u (φ y)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add (contDiff_id.const_smul r))
  let G : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := r ^ 2 • holderAffinePullback hα.le F x₀ r
  have hveq (y) (hy : y ∈ Function.support χ) :
      nondivergenceOperator (fun z => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B z) v y = OAI.Analysis.Normed.Function.Holder.HolderMap.value G y := by
    have hBid : 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (φ y) := by
      rw [hBval, radialCutoff_one zero_lt_one (by linarith [hχnorm y hy]), one_smul]
      simp only [dilatedDifference, hA₀, sub_sub_cancel]
      rfl
    calc
      _ = nondivergenceOperator (fun z => OAI.Analysis.Normed.Function.Holder.HolderMap.value A (φ z)) v y := by
        exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => ∑ i, ∑ j,
          M i j * fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hBid
      _ = r ^ 2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (φ y) := nondivergence_dilate _ u hu x₀ y r
      _ = r ^ 2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (φ y) := by rw [heq _ (hnear y (by linarith [hχnorm y hy]))]
      _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value G y := rfl
  obtain ⟨C, hC, hh⟩ := local_small_coefficient_holder hm hα hα1 B hBsupport hsmall hBPD
    G χ v hχ hχc hχR hv hveq (ball 0 (1 / 4)) isOpen_ball (by
      intro y hy
      exact radialCutoff_one (by norm_num)
        (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)))
  obtain ⟨D, hD, hhD⟩ := hessian_holder_of_dilate u hu x₀ hr (show (0 : ℝ) < 1 / 4 by norm_num) hC hh
  exact ⟨r * (1 / 4), by positivity, D, hD, hhD⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Congruence ===
section
noncomputable section
open Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
theorem sum_four_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
theorem bilinear_matrix_congruence {m : ℕ}
    (H : EuclideanHessian m) (A P : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ k, ∑ l, (P * A * P.transpose) k l *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  have he : (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * (P k i * P l j *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [euclidean_bilinear_expansion H]
    simp only [toEuclideanCLM_single, Finset.mul_sum]
  rw [he, sum_four_exchange]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
public def matrixCongruenceCLM {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => P * A * P.transpose
    map_add' := by intro A B; simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro c A; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
@[simp] theorem matrixCongruenceCLM_apply {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) :
    matrixCongruenceCLM P A = P * A * P.transpose := rfl
theorem nondivergence_comp_affine_matrix {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P : Matrix (Fin m) (Fin m) ℝ) (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      ∑ k, ∑ l, (P * A x * P.transpose) k l *
        fderiv ℝ (fderiv ℝ u) (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x)
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  unfold nondivergenceOperator
  simp_rw [second_fderiv_comp_affine u hu]
  exact bilinear_matrix_congruence _ _ _
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.AffineHolder ===
section
noncomputable section
open Set Metric Matrix
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def holderLinearAffinePullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + L x, continuous_const.add L.continuous⟩
  let b : E →ᵇ F := (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous φ
  refine OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b (C := ‖f‖ * ‖L‖ ^ α) ?_
  intro x y
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
  have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
  rw [dist_eq_norm, he] at h
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f‖ * ‖L (x - y)‖ ^ α := h
    _ ≤ ‖f‖ * (‖L‖ * ‖x - y‖) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hα) (norm_nonneg _)
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
@[simp] theorem holderLinearAffinePullback_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderLinearAffinePullback hα f x₀ L) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) := rfl
theorem matrix_congruence_cancel {m : ℕ} (P Q A : Matrix (Fin m) (Fin m) ℝ)
    (hPQ : P * Q = 1) : P * (Q * A * Q.transpose) * P.transpose = A := by
  calc
    _ = (P * Q) * A * (P * Q).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hPQ, Matrix.transpose_one, one_mul, mul_one]
theorem nondivergence_conjugated_affine {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1)
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator
      (fun y => Q * A (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) * Q.transpose)
      (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      nondivergenceOperator A u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x) := by
  rw [nondivergence_comp_affine_matrix _ u hu P]
  simp only [matrix_congruence_cancel P Q _ hPQ, nondivergenceOperator]
theorem exists_normalization_matrices {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 := by
  obtain ⟨L, hL, _⟩ := exists_elliptic_normalization A hA
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨L, P, Q, hP, hQ, hPQ, hQP, ?_⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MatrixBounds ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
local instance boundaryMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance boundaryMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance boundaryMatrixOperatorGroup (m : ℕ) : NormedAddCommGroup
    (Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem elementwise_norm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ‖A * B‖ ≤ (m : ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin m, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
theorem elementwise_norm_transpose_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A.transpose‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A
theorem norm_matrixCongruenceCLM_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixCongruenceCLM P‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖P * A * P.transpose‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 * ‖A‖
  calc
    _ ≤ (m : ℝ) * ‖P * A‖ * ‖P.transpose‖ := elementwise_norm_mul_le _ _
    _ ≤ (m : ℝ) * ((m : ℝ) * ‖P‖ * ‖A‖) * ‖P‖ := by
      gcongr
      · exact elementwise_norm_mul_le P A
      · exact elementwise_norm_transpose_le P
    _ = _ := by ring
theorem norm_matrix_of_euclideanCLM_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L‖ ≤ ‖L‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  apply (Matrix.norm_le_iff (norm_nonneg L)).mpr
  intro i j
  have he : P i j = L (EuclideanSpace.single j 1) i := by
    rw [← hP]
    exact (toEuclideanCLM_single P i j).symm
  change ‖P i j‖ ≤ ‖L‖
  rw [he]
  have hi := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) (L (EuclideanSpace.single j 1))
  have hj := L.le_opNorm (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, one_mul, PiLp.norm_single, norm_one,
    map_one, one_mul, mul_one] at hi hj
  have hcoord : ‖L (EuclideanSpace.single j 1) i‖ ≤ ‖L (EuclideanSpace.single j 1)‖ := by
    simpa only [Real.norm_eq_abs] using hi
  exact hcoord.trans hj
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Normalization ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
theorem normalization_matrices_of_equiv {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (hL : linearEllipticMatrix L.toContinuousLinearMap = A) :
    ∃ P Q : Matrix (Fin m) (Fin m) ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖P‖ ≤ ‖L.toContinuousLinearMap‖ ∧ ‖Q‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨P, Q, hP, hQ, hPQ, hQP, ?_, norm_matrix_of_euclideanCLM_le _, norm_matrix_of_euclideanCLM_le _⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]
theorem exists_boundary_normalization_matrices {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      ‖Q‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, c, hc, hL, hnormal, hnorm, hinv⟩ :=
    exists_boundary_elliptic_normalization_bounded A hA k hell hΛ hlower hupper
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hQA, _, hQnorm⟩ := normalization_matrices_of_equiv L A hL
  exact ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hnorm, hinv, hQnorm.trans hinv⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Unnormalize ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem hessian_holder_of_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {s α C : ℝ}
    (hs : 0 < s) (hα : 0 ≤ α) (hC : 0 < C)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ r > 0, ∃ D > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ D * ‖x - y‖ ^ α := by
  let N := ‖L.symm.toContinuousLinearMap‖
  have hN : 0 ≤ N := norm_nonneg _
  let r := s / (N + 1)
  have hr : 0 < r := div_pos hs (by positivity)
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ r) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ N * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * r := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by dsimp only [r]; field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  let D := C * N ^ 2 * N ^ α + 1
  have hDpos : 0 < D := by dsimp only [D]; positivity
  refine ⟨r, hr, D, hDpos, ?_⟩
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact L.symm.toContinuousLinearMap.le_opNorm _
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ * N ^ 2 := hnorm
    _ ≤ (C * ‖inv x - inv y‖ ^ α) * N ^ 2 :=
      mul_le_mul_of_nonneg_right (hh _ (hinv x hx) _ (hinv y hy)) (sq_nonneg _)
    _ ≤ (C * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = (C * N ^ 2 * N ^ α) * ‖x - y‖ ^ α := by
      rw [Real.mul_rpow hN (norm_nonneg _)]
      ring
    _ ≤ D * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith)
      (Real.rpow_nonneg (norm_nonneg _) _)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Unnormalize ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem halfspace_hessian_holder_of_affine {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0)
    {s α H N c : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hc : 0 < c) (hnormal : ∀ x, L x k = c * x k)
    (hh : ∀ x ∈ ball 0 s, 0 ≤ x k → ∀ y ∈ ball 0 s, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)), 0 ≤ x k →
      ∀ y ∈ ball x₀ (s / (N + 1)), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hinvHalf (z) (hz : 0 ≤ z k) : 0 ≤ (inv z) k := by
    have heq := hnormal (inv z)
    change (L (L.symm (z - x₀))) k = c * (inv z) k at heq
    rw [L.apply_symm_apply] at heq
    have hck : 0 ≤ c * (inv z) k := by simpa [← heq, hx₀] using hz
    exact nonneg_of_mul_nonneg_right hck hc
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx hxk y hy hyk
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) (hinvHalf x hxk) _ (hinv y hy) (hinvHalf y hyk))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.ScaledEquiv ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem tsupport_radialCutoff_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : tsupport (radialCutoff (E := E) r) ⊆ closedBall 0 (2 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hn)))
public def scaledLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (r • L.toContinuousLinearMap) (r⁻¹ • L.symm.toContinuousLinearMap)
    (fun y => by simp [map_smul, smul_smul, hr])
    (fun y => by simp [map_smul, smul_smul, hr])
@[simp] theorem scaledLinearEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) (x) : scaledLinearEquiv L hr x = L (r • x) := by
  change r • L x = L (r • x)
  rw [map_smul]
theorem norm_scaledLinearEquiv_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.symm.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').symm.toContinuousLinearMap‖ ≤ r⁻¹ * N := by
  change ‖r⁻¹ • L.symm.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hr.le)
theorem norm_scaledLinearEquiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').toContinuousLinearMap‖ ≤ r * N := by
  change ‖r • L.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hN hr.le
theorem scaled_boundary_affine_mem_ball {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {r N ρ : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hLn : ‖L.toContinuousLinearMap‖ ≤ N)
    (hrρ : r < ρ / (N + 1)) (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ ≤ 1) :
    x₀ + L (r • x) ∈ ball x₀ ρ := by
  change ‖x₀ + L (r • x) - x₀‖ < ρ
  rw [add_sub_cancel_left]
  have hbound : r * (N + 1) < ρ := (lt_div_iff₀ (by positivity)).mp hrρ
  calc
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖r • x‖ := L.toContinuousLinearMap.le_opNorm _
    _ ≤ N * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc
        _ ≤ N * (r * 1) := by gcongr
        _ = _ := by ring
    _ < ρ := by nlinarith
theorem scaled_boundary_affine_coordinate {m : ℕ} (k : Fin m)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0) {r c : ℝ}
    (hnormal : ∀ x, L x k = c * x k) (x : EuclideanSpace ℝ (Fin m)) :
    (x₀ + L (r • x)) k = (r * c) * x k := by
  simp only [PiLp.add_apply, hnormal, hx₀, zero_add, PiLp.smul_apply, smul_eq_mul]
  ring
theorem hessian_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fderiv ℝ (fun y => radialCutoff r y * u y)) x = fderiv ℝ (fderiv ℝ u) x := by
  have he : (fun y => radialCutoff r y * u y) =ᶠ[𝓝 x] u := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [hb] with y hy
    rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
  exact ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformInterior ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
local instance interiorCutoffFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem normalized_affine_mapsTo_ball (L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (x₀ : (EuclideanSpace ℝ (Fin m)))
    {r P ρ : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) (hL : ‖L‖ ≤ P)
    (hscale : 2*r*P < ρ) :
    MapsTo (fun z ↦ x₀+L (r • z)) (closedBall 0 2) (ball x₀ ρ) := by
  intro z hz
  have hz' : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  calc
    _ ≤ ‖L‖*‖r • z‖ := L.le_opNorm _
    _ = ‖L‖*(r*‖z‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    _ ≤ P*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hz' hr)
      (mul_nonneg hr (norm_nonneg _)) hP
    _ = 2*r*P := by ring
    _ < ρ := hscale
theorem exists_radial_cutoff_jet_bound
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v (closedBall 0 2) α N →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x y,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let η : (EuclideanSpace ℝ (Fin m)) → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1/2)
  have hη : ContDiff ℝ 3 η := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hs : tsupport η ⊆ closedBall (0:(EuclideanSpace ℝ (Fin m))) 1 := by
    have hh : tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (1/2) : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      OAI.Analysis.PDE.Schauder.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη (isCompact_closedBall 0 2) hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0:(EuclideanSpace ℝ (Fin m))) 1) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0:(EuclideanSpace ℝ (Fin m))) 2
    · exact hFn x hx
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F univ 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) (fun x _ ↦ hFnT x)
    (fun x hx y hy ↦ hFh x hx.2 y hy.2)
  constructor
  · intro x
    exact (hFnT x).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x y
    have hh := hFhT x (mem_univ _) y (mem_univ _)
    norm_num only [show (2:ℝ)-1=1 by norm_num,Real.one_rpow,div_one] at hh
    exact hh.trans_eq (by ring)
theorem exists_uniform_affine_cutoff_hessian_bound
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (b : (EuclideanSpace ℝ (Fin m))), ‖A‖ ≤ P →
      MapsTo (fun z ↦ b+A z) (closedBall 0 2) Kset →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) x‖ ≤ C*‖U‖) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (b+A z))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨D,hD,hcut⟩ := exists_radial_cutoff_jet_bound (m := m) hα hα1
  have hQ : 0 < affineJetConstant P α := (affineJetConstant_bounds hP).1
  refine ⟨D*(6*affineJetConstant P α),by positivity,?_⟩
  intro A b hA himage u hu U hU0 hU1 hU2
  have hjet := stored_jet_affine_uniform hα hα1 hP u hu U hU0 hU1 hU2 A b hA himage
  have hh := hcut (fun z ↦ u (b+A z)) (hu.comp (contDiff_const.add A.contDiff))
    (6*(affineJetConstant P α*‖U‖)) (by positivity) hjet
  simpa only [mul_assoc] using hh
theorem exists_uniform_interior_normalized_cutoff_hessian_bound
    {Ω Kset : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ Kset} {α P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (x₀ : (EuclideanSpace ℝ (Fin m))) (r : ℝ),
      ‖L‖ ≤ P → 0 < r → r ≤ 1 →
      MapsTo (fun z ↦ x₀+L (r • z)) (closedBall 0 2) Kset →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) x‖ ≤ C*‖U‖) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (x₀+L (r • z)))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_affine_cutoff_hessian_bound
    (hΩK := hΩK) hα hα1 hP
  refine ⟨C,hC,?_⟩
  intro L x₀ r hL hr hr1 himage
  have hn : ‖r • L‖ ≤ P := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hL hr.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hP)
  have hm : MapsTo (fun z ↦ x₀+(r • L) z) (closedBall 0 2) Kset := by
    simpa only [smul_apply,map_smul] using himage
  simpa only [smul_apply,map_smul] using hbound (r • L) x₀ hn hm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Dilation ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
theorem norm_holderAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ) :
    ‖OAI.Analysis.PDE.Schauder.holderAffinePullback hα f x₀ r‖ ≤ (1 + |r| ^ α) * ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (x₀ + r • x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (abs_nonneg r) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by rw [smul_sub]; abel
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg r) (norm_nonneg _)] at hh
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]
theorem fderiv_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (r : ℝ) :
    fderiv ℝ (fun y => u (x₀ + r • y)) x = r • fderiv ℝ u (x₀ + r • x) := by
  have hd : HasFDerivAt (fun y : E => x₀ + r • y) (r • ContinuousLinearMap.id ℝ E) x := by
    simpa only [zero_add, Pi.smul_apply, id_eq] using ((hasFDerivAt_id x).const_smul r).const_add x₀
  have hh := ((hu _).hasFDerivAt.comp x hd).fderiv
  simp only [Function.comp_def] at hh
  rw [hh]
  apply ContinuousLinearMap.ext
  intro y
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
theorem norm_holderLinearAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα f x₀ L‖ ≤ (1 + ‖L‖ ^ α) * ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (x₀ + L x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (norm_nonneg L) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
    rw [dist_eq_norm, he] at hh
    have hb := Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm (x - y)) hα
    rw [Real.mul_rpow (norm_nonneg L) (norm_nonneg (x - y))] at hb
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg f)).trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]
theorem fderiv_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (L : E →L[ℝ] E) :
    fderiv ℝ (fun y => u (x₀ + L y)) x = (fderiv ℝ u (x₀ + L x)).comp L := by
  have hd : HasFDerivAt (fun y : E => x₀ + L y) L x := by
    simpa only [zero_add] using (L.hasFDerivAt (x := x)).const_add x₀
  simpa only [Function.comp_def] using ((hu _).hasFDerivAt.comp x hd).fderiv
theorem contDiffAt_of_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E → ℝ) (x₀ : E) (L : E ≃L[ℝ] E)
    (hc : ContDiffAt ℝ 2 (fun y => w (x₀ + L y)) 0) : ContDiffAt ℝ 2 w x₀ := by
  let ψ := fun x : E => L.symm (x - x₀)
  have hψ : ContDiff ℝ 2 ψ := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hψzero : ψ x₀ = 0 := by simp only [ψ, sub_self, map_zero]
  have hc' : ContDiffAt ℝ 2 (fun y => w (x₀ + L y)) (ψ x₀) := by
    rw [hψzero]
    exact hc
  have hh := hc'.comp x₀ hψ.contDiffAt
  have he : (fun x => w (x₀ + L (ψ x))) = w := by
    funext x
    simp only [ψ, L.apply_symm_apply, add_sub_cancel]
  simpa only [Function.comp_def, he] using hh
theorem contDiffAt_of_dilated_cutoff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E → ℝ) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hc : ContDiff ℝ 2 (fun y => OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4) y * w (x₀ + r • y))) :
    ContDiffAt ℝ 2 w x₀ := by
  let ψ := fun x : E => r⁻¹ • (x - x₀)
  have hψ : ContDiff ℝ 2 ψ := (contDiff_id.sub contDiff_const).const_smul _
  have hψzero : ψ x₀ = 0 := by simp only [ψ, sub_self, smul_zero]
  have he : (fun y => OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4) (ψ y) * w (x₀ + r • ψ y)) =ᶠ[𝓝 x₀] w := by
    have hn : ∀ᶠ y in 𝓝 x₀, ψ y ∈ ball 0 (1 / 4) :=
      (hψ.continuous.tendsto x₀).eventually (by rw [hψzero]; exact ball_mem_nhds 0 (by norm_num))
    filter_upwards [hn] with y hy
    have hnorm : ‖ψ y‖ ≤ 1 / 4 := by
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)
    rw [OAI.Analysis.PDE.Schauder.radialCutoff_one (by norm_num) hnorm, one_mul]
    have hid : x₀ + r • ψ y = y := by
      simp only [ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    rw [hid]
  exact ((hc.comp hψ).contDiffAt).congr_of_eventuallyEq he.symm
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Coefficient ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def normalizedHolderCoefficient {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixCongruenceCLM Q) (holderLinearAffinePullback hα A x₀ L)
@[simp] theorem normalizedHolderCoefficient_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L Q) x =
      Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀+L x) * Q.transpose := rfl
theorem norm_normalizedHolderCoefficient_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    ‖normalizedHolderCoefficient hα A x₀ L Q‖ ≤
      ((m : ℝ)^2*‖Q‖^2*(1+‖L‖^α))*‖A‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le (matrixCongruenceCLM Q) _).trans
  have hm := norm_matrixCongruenceCLM_le Q
  have ha := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα A x₀ L
  exact (mul_le_mul hm ha (norm_nonneg _) (by positivity)).trans_eq (by ring)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.NormalizedFamily ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem exists_boundary_normalized_holder_field {m : ℕ} {α ell Λ N : ℝ}
    (hα : 0 ≤ α) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (_ : 0 ≤ N)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hAn : ‖A‖ ≤ N) (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hA : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q) 0 = 1 ∧
      ‖normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q‖ ≤
        ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N ∧
      (∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → ∀ x,
        nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q))
          (fun y => u (x₀ + L y)) x = nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L x)) := by
  obtain ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hLn, hLin, hQn⟩ :=
    exists_boundary_normalization_matrices (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) hA k hell hΛ hlower hupper
  refine ⟨L, Q, c, hc, hnormal, hLn, hLin, ?_, ?_, ?_⟩
  · simpa only [normalizedHolderCoefficient_value, map_zero, add_zero] using hQA
  · apply (norm_normalizedHolderCoefficient_le hα A x₀ L.toContinuousLinearMap Q).trans
    gcongr
  · intro u hu x
    have heq := nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u hu P Q hPQ x₀ x
    have hLfun : (fun y => x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) = (fun y => x₀ + L y) := by
      rw [hP]
      rfl
    change nondivergenceOperator (fun y => Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L y) * Q.transpose)
      (fun y => u (x₀ + L y)) x = _
    simpa only [hLfun, hP, ContinuousLinearEquiv.coe_coe, normalizedHolderCoefficient_value] using heq
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Freeze ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem exists_uniform_small_localized_difference
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α N ε ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α), ‖f‖ ≤ N → ∀ x₀ : E,
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ < ε ∧ (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨C, hC, hb⟩ := exists_localized_difference_holder (E := E) (F := F) hα.le hα1.le
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_small_positive_rpow_mul hα
    (mul_nonneg hC.le hN) hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro f hf x₀
  obtain ⟨B, hval, hn, hs⟩ := hb f x₀ r hr.le
  refine ⟨B, hval, hn.trans_lt ?_, hs⟩
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le)
    (Real.rpow_nonneg hr.le α)
  exact hbound.trans_lt (by simpa only [mul_assoc] using hsmall)
theorem exists_uniform_halfspace_freezing {m : ℕ} {α N ε ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0 = 1 →
        ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ < ε ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨r, hr, hrρ, hB⟩ := exists_uniform_small_localized_difference
    (E := EuclideanSpace ℝ (Fin m)) (F := Matrix (Fin m) (Fin m) ℝ) hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hval, hn, hs⟩ := hB A hA 0
  refine ⟨B, hn, ?_, hs⟩
  intro x hx
  rw [hval, radialCutoff_one zero_lt_one hx, one_smul]
  simp only [dilatedDifference, hA0, zero_add, sub_sub_cancel]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.UniformFreeze ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem exists_uniform_absorbable_halfspace_freezing {m : ℕ} {α N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0 = 1 →
        ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ ≤ 1 ∧ P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  let D := P * (m : ℝ) * m * (1 + (3 : ℝ)^α)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let ε := 1 / (2 * (D + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεone : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hDε : D * ε ≤ 1 / 2 := by
    change D * (1 / (2 * (D + 1))) ≤ 1 / 2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨r, hr, hrρ, hb⟩ := exists_uniform_halfspace_freezing hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hBn, hBval, hBs⟩ := hb A hA hA0
  refine ⟨B, hBn.le.trans hεone, ?_, hBval, hBs⟩
  calc
    _ = D * ‖B‖ := by dsimp only [D]; ring
    _ ≤ D * ε := mul_le_mul_of_nonneg_left hBn.le hD
    _ ≤ 1 / 2 := hDε
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.FrozenOperator ===
section
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem nondivergenceOperator_congr_at {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (h : A x = B x) :
    nondivergenceOperator A u x = nondivergenceOperator B u x := by
  simp only [nondivergenceOperator, h]
public structure BoundaryFrozenData {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r P ell Λ : ℝ) where
  L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  c : ℝ
  c_pos : 0 < c
  normal : ∀ x, L x k = c * x k
  norm_L : ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ
  norm_inv : ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹
  norm_B : ‖B‖ ≤ 1
  small_B : P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2
  support_B : ∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0
  equation : ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
    ∀ x, ‖x‖ ≤ 1 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun y => u (x₀ + L (r • y))) x =
      r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L (r • x))
theorem exists_uniform_boundary_frozen_data {m : ℕ} {α ell Λ N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α),
      ‖A‖ ≤ N → ∀ (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      Nonempty (BoundaryFrozenData A x₀ k r P ell Λ) := by
  let N' := ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N
  have hN' : 0 ≤ N' := by dsimp only [N']; positivity
  obtain ⟨r, hr, hrρ, hfreeze⟩ := exists_uniform_absorbable_halfspace_freezing
    (m := m) hα hα1 hN' hP hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hAn x₀ k hA hlower hupper
  obtain ⟨L, Q, c, hc, hnormal, hLn, hLin, hzero, hnorm, heq⟩ :=
    exists_boundary_normalized_holder_field hα.le hell hΛ hN A hAn x₀ k hA hlower hupper
  let A' := normalizedHolderCoefficient hα.le A x₀ L.toContinuousLinearMap Q
  obtain ⟨B, hBn, hBsmall, hBval, hBs⟩ := hfreeze A' hnorm hzero
  refine ⟨⟨L, B, c, hc, hnormal, hLn, hLin, hBn, hBsmall, hBs, ?_⟩⟩
  intro u hu x hx
  let w := fun y => u (x₀ + L y)
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_const.add L.contDiff)
  have hd := nondivergence_dilate (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w hw 0 x r
  simp only [zero_add] at hd
  calc
    _ = nondivergenceOperator (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value A' (r • y)) (fun y => w (r • y)) x :=
      nondivergenceOperator_congr_at _ _ _ x (hBval x hx)
    _ = r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w (r • x) := hd
    _ = _ := by rw [heq u hu]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.JetTransform ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def gradientPullbackCLM (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip L
@[simp] theorem gradientPullbackCLM_apply (L : E →L[ℝ] E) (v : E →L[ℝ] ℝ) :
    gradientPullbackCLM L v = v.comp L := rfl
theorem norm_gradientPullbackCLM_le (L : E →L[ℝ] E) : ‖gradientPullbackCLM L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖v.comp L‖ ≤ ‖L‖ * ‖v‖
  exact v.opNorm_comp_le L |>.trans_eq (mul_comm _ _)
public def affineGradientHolder {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)
@[simp] theorem affineGradientHolder_value {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) (x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineGradientHolder hα V x₀ L) x =
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value V (x₀ + L x)).comp L := rfl
theorem norm_affineGradientHolder_le {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖affineGradientHolder hα V x₀ L‖ ≤ ‖L‖ * (1 + ‖L‖^α) * ‖V‖ := by
  have hb := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.map (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)‖ ≤ _
  exact hb.trans ((mul_le_mul (norm_gradientPullbackCLM_le L)
    (OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα V x₀ L) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
theorem affineGradientHolder_eq_fderiv {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (L : E →L[ℝ] E) (x) (hV : OAI.Analysis.Normed.Function.Holder.HolderMap.value V (x₀ + L x) = fderiv ℝ u (x₀ + L x)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineGradientHolder hα V x₀ L) x = fderiv ℝ (fun y => u (x₀ + L y)) x := by
  rw [affineGradientHolder_value, hV, OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u hu]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceInterpolation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
public def inwardMollifierPoint {m : ℕ} (k : Fin m) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x + R • EuclideanSpace.single k 1
@[simp] theorem inwardMollifierPoint_coordinate {m : ℕ} (k : Fin m) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : inwardMollifierPoint k R x k = x k + R := by
  simp [inwardMollifierPoint]
theorem norm_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin m)) : ‖inwardMollifierPoint k R x - x‖ = R := by
  simp [inwardMollifierPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
theorem halfspace_of_near_inwardMollifierPoint {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k)
    (hy : ‖y - inwardMollifierPoint k R x‖ ≤ R) : 0 ≤ y k := by
  have hc := (PiLp.norm_apply_le (y - inwardMollifierPoint k R x) k).trans hy
  change ‖y k - inwardMollifierPoint k R x k‖ ≤ R at hc
  rw [inwardMollifierPoint_coordinate, Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).1
  linarith
theorem halfspace_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k) (hy : ‖y‖ ≤ R) :
    0 ≤ (inwardMollifierPoint k R x - y) k := by
  have hc := (PiLp.norm_apply_le y k).trans hy
  rw [Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).2
  change 0 ≤ inwardMollifierPoint k R x k - y k
  rw [inwardMollifierPoint_coordinate]
  linarith
theorem smoothData_error_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |smoothData φ f (inwardMollifierPoint k φ.rOut x) - f x| ≤ 2 * H * φ.rOut ^ α := by
  let z := inwardMollifierPoint k φ.rOut x
  have hz : 0 ≤ z k := by dsimp [z]; rw [inwardMollifierPoint_coordinate]; linarith [φ.rOut_pos]
  have herr : |smoothData φ f z - f z| ≤ H * φ.rOut ^ α := by
    have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
      (x₀ := z) (ε := H * φ.rOut ^ α) (fun y hy ↦ ?_)
    · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
    · have hy' : ‖y-z‖ ≤ φ.rOut := by simpa only [mem_ball, dist_eq_norm] using hy.le
      have hyk : 0 ≤ y k := halfspace_of_near_inwardMollifierPoint k hx hy'
      rw [dist_eq_norm, Real.norm_eq_abs]
      exact (hh y hyk z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hy' hα) hH)
  have hzx := hh z hz x hx
  rw [norm_inwardMollifierPoint_sub k φ.rOut_pos.le] at hzx
  have ht := abs_add_le (smoothData φ f z - f z) (f z - f x)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (by linarith)
theorem mollifier_hessian_bound_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M)
    (x v w : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v *
      u (inwardMollifierPoint k φ.rOut x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) φ.rOut
    · have hyn : ‖y‖ ≤ φ.rOut := by simpa only [mem_closedBall, dist_zero_right] using hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hbound _ (halfspace_inwardMollifierPoint_sub k hx hyn)) (abs_nonneg _)
    · have hy' : y ∉ tsupport (fderiv ℝ (φ.normed volume)) := by
        intro h
        apply hy
        rw [← φ.tsupport_normed_eq (μ := volume)]
        exact tsupport_fderiv_subset ℝ h
      rw [fderiv_of_notMem_tsupport ℝ hy']
      simp
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y ↦ M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h
theorem halfspace_hessian_interpolation_mollifier {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m))) {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
        2 * (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ 2 * H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' : ∀ a, 0 ≤ a k → ∀ b, 0 ≤ b k →
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a-b‖ ^ α := by
      intro a ha b hb
      exact (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans
        (hh a ha b hb)
    have he := smoothData_error_halfspace k φ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x hx
    rw [← second_fderiv_smoothData φ u hu huc _ v w] at he
    have hb := mollifier_hessian_bound_halfspace k φ u hu huc hM hbound x v w hx
    have ht := abs_add_le
      (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
    rw [sub_add_cancel, abs_sub_comm] at ht
    exact ht.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (2 * H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B]
      ring
theorem halfspace_hessian_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun j ↦ 2 * (m : ℝ) * m * (standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul (2 * (m : ℝ) * m)
  obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := halfspace_hessian_interpolation_mollifier k (standardMollifier m j) hα.le
  refine ⟨B+1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  exact (hb u hu huc H M hH hM hbound hh x hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right hj.le hH)
      (mul_le_mul_of_nonneg_right (by linarith) hM))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceLowerJets ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
theorem convex_coordinate_halfspace {m : ℕ} (k : Fin m) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x k + b * y k
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
theorem halfspace_fderiv_lipschitz {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D : ℝ}
    (hD : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ D * ‖x-y‖ := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  intro x hx y hy
  exact (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hDu.differentiable one_ne_zero z) hD hy hx
theorem euclidean_linear_norm_le_of_entries {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ i : Fin m, |A (EuclideanSpace.single i 1)| ≤ D) : ‖A‖ ≤ (m : ℝ) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have he : A v = ∑ i : Fin m, v i * A (EuclideanSpace.single i 1) := by
    calc
      A v = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) := congrArg A hv.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, |v i * A (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ‖v‖ * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (hA i) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * D * ‖v‖ := by simp; ring
theorem halfspace_gradient_bound {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M) :
    ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2 * M) := by
  intro x hx
  apply euclidean_linear_norm_le_of_entries _ (by positivity)
  intro i
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvk : 0 ≤ v k := by simp [v, PiLp.single_apply]; split_ifs <;> norm_num
  have hline (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (x + t • v) k := by
    change 0 ≤ x k + t * v k
    exact add_nonneg hx (mul_nonneg ht hvk)
  let f : ℝ → ℝ := fun t ↦ u (x + t • v)
  have hf (t : ℝ) : HasDerivAt f (fderiv ℝ u (x + t • v) v) t := by
    have h := (hu.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa only [one_smul, Function.comp_def, id_eq, f] using h
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t ↦ (hf t).continuousAt)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ fderiv ℝ u (x + t • v) v) (by norm_num : (0 : ℝ) < 1)
    hfc.continuousOn (fun t _ ↦ hf t)
  simp only [f, one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  have hLip := halfspace_fderiv_lipschitz k hu hH x hx (x+t•v) (hline t ht.1.le)
  have hdist : ‖x - (x+t•v)‖ = t := by
    rw [norm_sub_rev]
    simp only [add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht.1, mul_one]
  rw [hdist] at hLip
  have hentry : |fderiv ℝ u x v - fderiv ℝ u (x+t•v) v| ≤ D := by
    have hh := (fderiv ℝ u x - fderiv ℝ u (x+t•v)).le_opNorm v
    simp only [sub_apply, Real.norm_eq_abs, hv, mul_one] at hh
    exact hh.trans (hLip.trans (by nlinarith [ht.2]))
  have hslope : |fderiv ℝ u (x+t•v) v| ≤ 2 * M := by
    rw [he]
    exact (abs_sub _ _).trans (by
      have ha := hbound (x+v) (by simpa only [one_smul] using hline 1 zero_le_one)
      have hb := hbound x hx
      linarith)
  have hh := abs_add_le (fderiv ℝ u x v - fderiv ℝ u (x+t•v) v)
    (fderiv ℝ u (x+t•v) v)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hentry hslope)
theorem halfspace_holder_of_bounded_lipschitz {m : ℕ} (k : Fin m)
    {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin m) → F)
    {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hu : ∀ x, 0 ≤ x k → ‖f x‖ ≤ U)
    (hl : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ L * ‖x-y‖) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ (L + 2*U) * ‖x-y‖ ^ α := by
  intro x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hu x hx, hu y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceLowerInterpolation ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
theorem halfspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |u x-u y| ≤ (ε * H + B * M) * ‖x-y‖ ^ α) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε * H + B * M) * ‖x-y‖ ^ α) := by
  let c : ℝ := 1 + 2 * m
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_hessian_interpolation k hα (div_pos hε hc)
  let B : ℝ := c * B₀ + 4 * m + 3
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε / c) * H + B₀ * M
  let G : ℝ := m * (D + 2 * M)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hHess : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D :=
    hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ G :=
    halfspace_gradient_bound k hu hD hM hHess hbound
  have hcore : c * D = ε * H + c * B₀ * M := by
    dsimp [D]
    field_simp
  have hDle : D ≤ ε * H + B * M := by
    have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hc1 hD
    dsimp [B]
    nlinarith
  have hGG : G ≤ ε * H + B * M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hFU : G + 2*M ≤ ε * H + B*M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hDG : D + 2*G ≤ ε * H + B*M := by
    have heq : D + 2*G = c*D + 4*m*M := by dsimp [G, c]; ring
    rw [heq, hcore]
    dsimp [B]
    nlinarith
  have hLipU : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |u x-u y| ≤ G * ‖x-y‖ := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using
      (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hu.differentiable (by norm_num) z) hGrad hy hx
  have hHolderU := halfspace_holder_of_bounded_lipschitz k u hα.le hα1 hM hG
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hLipU x hx y hy)
  have hHolderD := halfspace_holder_of_bounded_lipschitz k (fderiv ℝ u) hα.le hα1 hG hD
    hGrad (halfspace_fderiv_lipschitz k hu hHess)
  refine ⟨fun x hx ↦ (hHess x hx).trans hDle, fun x hx ↦ (hGrad x hx).trans hGG, ?_, ?_⟩
  · intro x hx y hy
    have h := hHolderU x hx y hy
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (hHolderD x hx y hy).trans
      (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.LocalBounds ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem norm_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ u x‖ ≤
      ‖fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖ := by
  have he : (fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))).comp L.symm.toContinuousLinearMap =
      fderiv ℝ u x := by
    have hd := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num))
      x₀ (L.symm (x-x₀)) L.toContinuousLinearMap
    change fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀)) = _ at hd
    rw [hd]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.apply_symm_apply, add_sub_cancel]
  rw [← he]
  exact ContinuousLinearMap.opNorm_comp_le _ _
theorem norm_second_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖^2 := by
  apply bilinear_norm_le_pullback
  intro v w
  have hd := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀
    (L.symm (x-x₀)) (L.symm v) (L.symm w)
  simpa only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, add_sub_cancel] using hd.symm
theorem fderiv_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fun y => radialCutoff r y * u y) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
  filter_upwards [hb] with y hy
  rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
theorem affine_halfspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J → ∀ c : ℝ, 0 < c →
      (∀ z, L z k = c * z k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)), x₀ k = 0 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)), 0 ≤ x k →
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨B, hB, hb⟩ := halfspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn c hc hnormal x₀ hx₀ u hu H M hH hM hbound hh x hx hxk
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hzk : 0 ≤ z k := by
    have he := hnormal z
    have he' : c * z k = x k := by
      rw [← he]
      simp only [z, L.apply_symm_apply, PiLp.sub_apply, hx₀, sub_zero]
    exact nonneg_of_mul_nonneg_right (by rw [he']; exact hxk) hc
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z hzk
  have h2 := hess z hzk
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCJ : J ≤ C := by dsimp only [C]; nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C]; linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z hzk
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Interpolation ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
theorem fullspace_gradient_bound {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, |u x| ≤ M) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2*M) := by
  intro x
  let v := fun z => u (x+z)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add contDiff_id)
  have hsecond (z) : fderiv ℝ (fderiv ℝ v) z = fderiv ℝ (fderiv ℝ u) (x+z) := by
    ext a b
    exact second_fderiv_comp_affine u hu (ContinuousLinearMap.id ℝ _) x z a b
  have hfirst : fderiv ℝ v 0 = fderiv ℝ u x := by
    have ht := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num)) x 0
      (ContinuousLinearMap.id ℝ _)
    simpa only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.comp_id] using ht
  have hb := halfspace_gradient_bound k hv hD hM
    (fun z _ => by rw [hsecond]; exact hH (x+z)) (fun z _ => hbound (x+z)) 0 (by simp)
  rwa [hfirst] at hb
theorem fullspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+B*M) ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ ε*H+B*M) ∧
      (∀ x y, |u x-u y| ≤ (ε*H+B*M)*‖x-y‖^α) ∧
      (∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε*H+B*M)*‖x-y‖^α) := by
  let c : ℝ := 1+2*m
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := hessian_interpolation (m := m) hα (div_pos hε hc)
  let B : ℝ := c*B₀+4*m+3
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε/c)*H+B₀*M
  let G : ℝ := m*(D+2*M)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hHess : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D := hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, ‖fderiv ℝ u x‖ ≤ G := fullspace_gradient_bound k u hu hD hM hHess hbound
  have hcore : c*D = ε*H+c*B₀*M := by dsimp only [D]; field_simp
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmc : (m : ℝ) ≤ c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hDle : D ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hc1 hD
    dsimp only [B]
    nlinarith
  have hGle : G ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hmc hD
    dsimp only [G, B]
    nlinarith
  have hFU : G+2*M ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hmc hD
    dsimp only [G, B]
    nlinarith
  have hDG : D+2*G ≤ ε*H+B*M := by
    have he : D+2*G = c*D+4*m*M := by dsimp only [G, c]; ring
    rw [he, hcore]
    dsimp only [B]
    nlinarith
  have hLipU (x y) : ‖u x-u y‖ ≤ G*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable (by norm_num) z) (fun z _ => hGrad z) (mem_univ y) (mem_univ x)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hLipD (x y) : ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ D*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hDu.differentiable one_ne_zero z) (fun z _ => hHess z) (mem_univ y) (mem_univ x)
  have hHolderU := holder_of_bounded_lipschitz u hα.le hα1 hM hG
    (fun z => by simpa only [Real.norm_eq_abs] using hbound z) hLipU
  have hHolderD := holder_of_bounded_lipschitz (fderiv ℝ u) hα.le hα1 hG hD hGrad hLipD
  refine ⟨fun x => (hHess x).trans hDle, fun x => (hGrad x).trans hGle, ?_, ?_⟩
  · intro x y
    simpa only [Real.norm_eq_abs] using (hHolderU x y).trans
      (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x y
    exact (hHolderD x y).trans (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.LocalBounds ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem affine_fullspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)),
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)),
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨B, hB, hb⟩ := fullspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn x₀ u hu H M hH hM hbound hh x hx
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z
  have h2 := hess z
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCJ : J ≤ C := by dsimp only [C]; nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C]; linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CutoffOperators ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def cutoffFirstHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ χ x v)
    (((hχ.fderiv_right (m := 2) (by norm_num)).of_le (by norm_num)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ v) hα hα1
@[simp] theorem cutoffFirstHolder_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffFirstHolder hα hα1 χ hχ hχc v) x = fderiv ℝ χ x v := rfl
public def cutoffSecondHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ (fderiv ℝ χ) x v w)
    ((((hχ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const)
    (by
      simpa only [Function.comp_def] using
        (((hχc.fderiv ℝ).fderiv_apply ℝ v).comp_left
          (g := fun l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => l w) rfl)) hα hα1
@[simp] theorem cutoffSecondHolder_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffSecondHolder hα hα1 χ hχ hχc v w) x = fderiv ℝ (fderiv ℝ χ) x v w := rfl
public def holderMultiply {E : Type*} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ) a
@[simp] theorem holderMultiply_value {E : Type*} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderMultiply hα a b) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value a x * OAI.Analysis.Normed.Function.Holder.HolderMap.value b x := rfl
public def matrixEntryHolder {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j) A
@[simp] theorem matrixEntryHolder_value {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (i j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixEntryHolder A i j) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j := rfl
public def holderGradientEvaluation {m : ℕ} {α : ℝ} (v : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.apply ℝ ℝ v)
@[simp] theorem holderGradientEvaluation_value {m : ℕ} {α : ℝ}
    (v x : EuclideanSpace ℝ (Fin m))
    (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderGradientEvaluation v U) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value U x v := rfl
public def cutoffValueOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
public def cutoffGradientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single j 1)) +
    (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single i 1)))
theorem cutoffValueOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffValueOperator hα hα1 A χ hχ hχc U) x =
      ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value U x) := by
  simp [cutoffValueOperator]
theorem cutoffGradientOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffGradientOperator hα hα1 A χ hχ hχc V) x =
      ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (fderiv ℝ χ x (EuclideanSpace.single i 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single j 1) +
         fderiv ℝ χ x (EuclideanSpace.single j 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single i 1)) := by
  simp [cutoffGradientOperator, mul_add]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.JetForcing ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def cutoffJetForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1) F +
    cutoffValueOperator hα hα1 A χ hχ hχc U + cutoffGradientOperator hα hα1 A χ hχ hχc V
theorem cutoffJetForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x =
      χ x * OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value U x * fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ χ x (EuclideanSpace.single i 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single j 1) +
          OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single i 1) * fderiv ℝ χ x (EuclideanSpace.single j 1)) := by
  simp only [cutoffJetForcing, OAI.Analysis.Normed.Function.Holder.HolderMap.value_add, BoundedContinuousFunction.add_apply,
    holderMultiply_value, compactC1Holder_value, cutoffValueOperator_value, cutoffGradientOperator_value]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem cutoffJetForcing_bound {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C > 0, ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      ‖cutoffJetForcing hα hα1 A χ hχ hχc F U V‖ ≤ C * (‖F‖ + ‖U‖ + ‖V‖) := by
  let T := holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1)
  let S := cutoffValueOperator hα hα1 A χ hχ hχc
  let P := cutoffGradientOperator hα hα1 A χ hχ hχc
  let C := ‖T‖ + ‖S‖ + ‖P‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro F U V
  change ‖T F + S U + P V‖ ≤ _
  calc
    _ ≤ ‖T F‖ + ‖S U‖ + ‖P V‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖T‖ * ‖F‖ + ‖S‖ * ‖U‖ + ‖P‖ * ‖V‖ :=
      add_le_add (add_le_add (T.le_opNorm _) (S.le_opNorm _)) (P.le_opNorm _)
    _ ≤ C * ‖F‖ + C * ‖U‖ + C * ‖V‖ := by
      apply add_le_add
      · apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
          dsimp only [C]; linarith [norm_nonneg S, norm_nonneg P]
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg U)
          dsimp only [C]; linarith [norm_nonneg T, norm_nonneg P]
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg V)
        dsimp only [C]; linarith [norm_nonneg T, norm_nonneg S]
    _ = _ := by ring
theorem cutoffJetForcing_equation {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : ∀ x ∈ Function.support χ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x)
    (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (fun y => χ y * u y) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x := by
  rw [cutoffForcing_equation hα hα1 A F χ u hχ hχc hu heq x,
    cutoffForcing_value, cutoffJetForcing_value]
  simp only [hU, hV, cutoffCommutatorEntry]
theorem cutoffJetForcing_zero {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : x ∉ tsupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x = 0 := by
  have hc : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hD : fderiv ℝ χ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  have hDD : fderiv ℝ (fderiv ℝ χ) x = 0 := by
    by_contra h
    exact hx (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ h))
  simp [cutoffJetForcing_value, hc, hD, hDD]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformCutoff ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
private abbrev ScalarHolder (m : ℕ) (α : ℝ) := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
private abbrev GradientHolder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α
private abbrev MatrixHolder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
local instance uniformMatrixNG (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance uniformMatrixNS (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance uniformGradientNG (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance uniformGradientNS (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance uniformScalarHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (ScalarHolder m α) := inferInstance
local instance uniformScalarHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (ScalarHolder m α) := inferInstance
local instance uniformGradientHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (GradientHolder m α) := inferInstance
local instance uniformGradientHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (GradientHolder m α) := inferInstance
local instance uniformMatrixHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (MatrixHolder m α) := inferInstance
local instance uniformMatrixHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (MatrixHolder m α) := inferInstance
local instance uniformScalarOperatorNG (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (ScalarHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformScalarOperatorNS (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (ScalarHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformGradientOperatorNG (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GradientHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformGradientOperatorNS (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GradientHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
public def cutoffValueCoefficientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α →L[ℝ]
      (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) := by
  let H := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  exact ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ H H H).flip
      (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ)).comp
        (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j)))
theorem cutoffValueCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffValueCoefficientOperator hα hα1 χ hχ hχc A = cutoffValueOperator hα hα1 A χ hχ hχc := by
  simp [cutoffValueCoefficientOperator, cutoffValueOperator, holderMultiply, matrixEntryHolder]
public def cutoffGradientCoefficientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α →L[ℝ]
      (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
        OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) := by
  let H := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  let G := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α
  exact ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ G H H).flip
      ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
        (holderGradientEvaluation (EuclideanSpace.single j 1)) +
       (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
        (holderGradientEvaluation (EuclideanSpace.single i 1)))).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ)).comp
        (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j)))
theorem cutoffGradientCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffGradientCoefficientOperator hα hα1 χ hχ hχc A = cutoffGradientOperator hα hα1 A χ hχ hχc := by
  simp [cutoffGradientCoefficientOperator, cutoffGradientOperator, holderMultiply, matrixEntryHolder]
theorem cutoffJetForcing_uniform_bound {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C > 0, ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
      (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      ‖cutoffJetForcing hα hα1 A χ hχ hχc F U V‖ ≤
        C * (‖F‖ + ‖A‖ * (‖U‖ + ‖V‖)) := by
  let T := holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1)
  let S := cutoffValueCoefficientOperator hα hα1 χ hχ hχc
  let P := cutoffGradientCoefficientOperator hα hα1 χ hχ hχc
  let C := ‖T‖ + ‖S‖ + ‖P‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have ht : ‖T‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg S, norm_nonneg P]
  have hs : ‖S‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg T, norm_nonneg P]
  have hp : ‖P‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg T, norm_nonneg S]
  refine ⟨C, hC, ?_⟩
  intro A F U V
  have hv : ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ ≤ C * ‖A‖ * ‖U‖ := by
    rw [← cutoffValueCoefficientOperator_apply]
    exact ((S A).le_opNorm U).trans (mul_le_mul_of_nonneg_right
      ((S.le_opNorm A).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg A))) (norm_nonneg U))
  have hg : ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ ≤ C * ‖A‖ * ‖V‖ := by
    rw [← cutoffGradientCoefficientOperator_apply]
    exact ((P A).le_opNorm V).trans (mul_le_mul_of_nonneg_right
      ((P.le_opNorm A).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg A))) (norm_nonneg V))
  have hf : ‖T F‖ ≤ C * ‖F‖ := (T.le_opNorm F).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg F))
  calc
    _ ≤ ‖T F‖ + ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ +
        ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖F‖ + C * ‖A‖ * ‖U‖ + C * ‖A‖ * ‖V‖ := add_le_add (add_le_add hf hv) hg
    _ = _ := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.CutoffEquation ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem cutoffJetForcing_equation_at {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m))
    (hU : OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) (hV : OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : χ x ≠ 0 → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (fun y => χ y * u y) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x := by
  rw [nondivergence_cutoff (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) χ u (hχ.of_le (by norm_num)) hu,
    cutoffJetForcing_value]
  simp only [hU, hV, cutoffCommutatorEntry]
  congr 1
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [heq hx]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Absorption ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem geometric_holder_absorption {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (s : Set E) (α M H₀ : ℝ) (hM : 0 ≤ M) (hH₀ : 0 ≤ H₀)
    (h₀ : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H₀ * ‖x - y‖ ^ α)
    (hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (M + H / 2) * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (2 * M) * ‖x - y‖ ^ α := by
  have hn (n : ℕ) : ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - f y‖ ≤ (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α := by
    induction n with
    | zero =>
      intro x hx y hy
      apply (h₀ x hx y hy).trans
      exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    | succ n ih =>
      have hh := hstep (2 * M + (1 / 2 : ℝ) ^ n * H₀) (by positivity) ih
      have he : M + (2 * M + (1 / 2 : ℝ) ^ n * H₀) / 2 =
          2 * M + (1 / 2 : ℝ) ^ (n + 1) * H₀ := by rw [pow_succ]; ring
      simpa only [he] using hh
  intro x hx y hy
  have ht : Tendsto (fun n : ℕ => (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α)
      atTop (𝓝 ((2 * M) * ‖x - y‖ ^ α)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa using (tendsto_const_nhds.add (hp.mul_const H₀)).mul_const (‖x - y‖ ^ α)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hn n x hx y hy)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Perturbation ===
section
noncomputable section
open Set Laplacian
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
theorem matrix_hessian_contraction_sub_le {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (H K : EuclideanHessian m) :
    |matrixHessianFunctional A H - matrixHessianFunctional B K| ≤
      (m : ℝ) * m * (‖A‖ * ‖H - K‖ + ‖A - B‖ * ‖K‖) := by
  have he : matrixHessianFunctional A H - matrixHessianFunctional B K =
      matrixHessianFunctional A (H - K) + matrixHessianFunctional (A - B) K := by
    change (matrixHessianFunctionalCLM m A) H - (matrixHessianFunctionalCLM m B) K =
      (matrixHessianFunctionalCLM m A) (H - K) + (matrixHessianFunctionalCLM m (A - B)) K
    simp only [map_sub, sub_apply]
    ring
  have h₁ : |matrixHessianFunctional A (H - K)| ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ := by
    exact ((matrixHessianFunctional A).le_opNorm (H - K)).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le A) (norm_nonneg _))
  have h₂ : |matrixHessianFunctional (A - B) K| ≤ (m : ℝ) * m * ‖A - B‖ * ‖K‖ := by
    exact ((matrixHessianFunctional (A - B)).le_opNorm K).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le _) (norm_nonneg _))
  rw [he]
  calc
    _ ≤ |matrixHessianFunctional A (H - K)| + |matrixHessianFunctional (A - B) K| := abs_add_le _ _
    _ ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ + (m : ℝ) * m * ‖A - B‖ * ‖K‖ := add_le_add h₁ h₂
    _ = _ := by ring
theorem laplacian_perturbation_holder_on {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (s : Set (EuclideanSpace ℝ (Fin m)))
    {α θ M H K F : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (_ : 0 ≤ H) (_ : 0 ≤ K)
    (hclose : ∀ x ∈ s, ‖B x‖ ≤ θ)
    (hB : ∀ x ∈ s, ∀ y ∈ s, ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hDu : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hHu : ∀ x ∈ s, ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (hLu : ∀ x ∈ s, ∀ y ∈ s,
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, |laplacian u x - laplacian u y| ≤
      (F + (m : ℝ) * m * (θ * H + M * K)) * ‖x - y‖ ^ α := by
  have he (x) : laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x =
      matrixHessianFunctional (B x) (fderiv ℝ (fderiv ℝ u) x) := by
    rw [laplacian_sub_nondivergenceOperator, matrixHessianFunctional_apply]
    congr 1
    ext i
    congr 1
    ext j
    simp only [Matrix.sub_apply, Matrix.one_apply]
    ring
  intro x hx y hy
  have hb := matrix_hessian_contraction_sub_le (B x) (B y)
    (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
  have hprod₁ := mul_le_mul (hclose x hx) (hHu x hx y hy) (norm_nonneg _) hθ
  have hprod₂ := mul_le_mul (hB x hx y hy) (hDu y hy) (norm_nonneg _)
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
  have herr : |(laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
      (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)| ≤
      (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := by
    rw [he, he]
    apply hb.trans
    calc
      _ ≤ (m : ℝ) * m * (θ * (H * ‖x - y‖ ^ α) + (M * ‖x - y‖ ^ α) * K) :=
        mul_le_mul_of_nonneg_left (add_le_add hprod₁ hprod₂) (by positivity)
      _ = _ := by ring
  have hid : laplacian u x - laplacian u y =
      (nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y) +
      ((laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
        (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add (hLu x hx y hy) herr).trans_eq (by ring))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SmallCoefficients ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
local instance smallBoundaryFirstGroup (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance smallBoundaryFirstSpace (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance smallBoundarySecondGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) := inferInstance
local instance smallBoundarySecondSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) := inferInstance
theorem halfspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, 0 ≤ x k → ‖B x‖ ≤ θ)
    (hB : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hLu : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian u x - laplacian u y| ≤ K * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * K * ‖x - y‖ ^ α)
    (hsmall : C * (m : ℝ) * m * (θ + M * (2 * R + 1) ^ α) ≤ 1 / 2) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * C * F * ‖x - y‖ ^ α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) {x | 0 ≤ x k}
    α (C * F) H₀ (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ (C * F + H / 2) * ‖x - y‖ ^ α := by
    intro H hH hh
    have hsup := halfspace_hessian_bound_of_support k u hR hα hH hs hh
    have hforce := laplacian_perturbation_holder_on B u {x | 0 ≤ x k}
      hθ hM hH (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      hclose hB hsup hh hLu
    have hest := hPoisson (F + (m : ℝ) * m * (θ * H + M * (H * (2 * R + 1) ^ α)))
      (by positivity) hforce
    intro x hx y hy
    apply (hest x hx y hy).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x hx y hy
  simpa only [mul_assoc] using hfinal hstep x hx y hy
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Perturbation ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
theorem fullspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H*(2*R+1)^α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R+1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R+1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R+1)]
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x-z‖ ≤ 2*R+1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x z
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx), norm_zero]
    positivity
theorem fullspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, ‖B x‖ ≤ θ)
    (hB : ∀ x y, ‖B x-B y‖ ≤ M*‖x-y‖^α)
    (hLu : ∀ x y,
      |nondivergenceOperator (fun z => 1-B z) u x - nondivergenceOperator (fun z => 1-B z) u y| ≤ F*‖x-y‖^α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x y, |laplacian u x-laplacian u y| ≤ K*‖x-y‖^α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ C*K*‖x-y‖^α)
    (hsmall : C*(m:ℝ)*m*(θ+M*(2*R+1)^α) ≤ 1/2) :
    ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ 2*C*F*‖x-y‖^α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) univ α (C*F) H₀
    (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))), ∀ y ∈ univ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α) →
      ∀ x ∈ univ, ∀ y ∈ univ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ (C*F+H/2)*‖x-y‖^α := by
    intro H hH hh
    have hsup := fullspace_hessian_bound_of_support k u hR hα hH hs (fun x y => hh x trivial y trivial)
    have hforce := laplacian_perturbation_holder_on B u univ hθ hM hH
      (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      (fun x _ => hclose x) (fun x _ y _ => hB x y) (fun x _ => hsup x) hh (fun x _ y _ => hLu x y)
    have hest := hPoisson (F+(m:ℝ)*m*(θ*H+M*(H*(2*R+1)^α))) (by positivity)
      (fun x y => hforce x trivial y trivial)
    intro x _ y _
    apply (hest x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x y
  simpa only [mul_assoc] using hfinal hstep x trivial y trivial
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Cutoff ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem fullspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P*(m:ℝ)*m*‖B‖*(1+(2*R+1)^α) ≤ 1/2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, χ x ≠ 0 → nondivergenceOperator (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ)-B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z*u z)) x - fderiv ℝ (fderiv ℝ (fun z => χ z*u z)) y‖ ≤
          2*P*‖G‖*‖x-y‖^α := by
  obtain ⟨P, hP, hPoisson⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu F U V hU hV heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ)-B
  let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by funext y; rfl
  have hactual (x) : nondivergenceOperator (fun y => 1-OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z*u z) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα.le hα1.le A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x) (hV x) (fun hn => by rw [hAval]; exact heq x hn)
  have hs : tsupport (fun z => χ z*u z) ⊆ closedBall 0 R := tsupport_mul_subset_left.trans hχR
  apply fullspace_small_coefficients k (fun z => χ z*u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα.le hα1.le hP.le (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B
  · intro x y
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x y
    rw [hactual, hactual]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · intro K hK hLap x y
    exact hPoisson _ ((hχ.mul hu).of_le (by norm_num)) hχc.mul_right K hK hLap y x
  · nlinarith only [hsmall]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.JetHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem fullspace_lower_jet_holder {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε*H+B*M ∧ ‖V‖ ≤ ε*H+B*M := by
  obtain ⟨B, hB, hb⟩ := fullspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B+1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hg, hhu, hhv⟩ := hb u hu huc H M hH hM hbound hh
  let U := compactC1Holder u (hu.of_le (by norm_num)) huc hα.le hα1
  let V := compactC1Holder (fderiv ℝ u) (hu.fderiv_right (by norm_num)) (huc.fderiv ℝ) hα.le hα1
  refine ⟨U, V, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
    · intro x
      change ‖u x‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (hbound x).trans (by nlinarith)
    · intro x y
      change ‖u x-u y‖ ≤ _
      rw [Real.norm_eq_abs, dist_eq_norm]
      exact (hhu x y).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
    · intro x
      change ‖fderiv ℝ u x‖ ≤ _
      exact (hg x).trans (by nlinarith)
    · intro x y
      change ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ _
      rw [dist_eq_norm]
      exact (hhv x y).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.CutoffInterpolation ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance interiorCutoffInterpFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffInterpFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffInterpMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance interiorCutoffInterpMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem fullspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, hB, hext⟩ := fullspace_lower_jet_holder k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Localized ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance interiorLocalCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance interiorLocalCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem fullspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := fullspace_cutoff_schauder hm k hα hα1 hR.le
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := fullspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu F U V hU hV heq
  intro x y
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp
  rw [hscale] at hmul
  exact (hloc x y).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.CutoffEstimate ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem halfspace_cutoff_estimate_of_poisson {m : ℕ} (k : Fin m) {α R P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (hPoisson : ∀ v : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ closedBall 0 R → (∀ x, x k = 0 → v x = 0) →
      ∀ H, 0 ≤ H →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian v x - laplacian v y| ≤ H * ‖x - y‖ ^ α) →
        ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ P * H * ‖x - y‖ ^ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x, x k = 0 → u x = 0)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x)
    (hV : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
    let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
        fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by
    funext y
    rfl
  have hactual (x) (hx : 0 ≤ x k) :
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z * u z) x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα hα1 A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x hx) (hV x hx) (fun hne => by rw [hAval]; exact heq x hx hne)
  have hs : tsupport (fun z => χ z * u z) ⊆ closedBall 0 R :=
    tsupport_mul_subset_left.trans hχR
  apply halfspace_small_coefficients k (fun z => χ z * u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα hα1 hP (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · intro x _
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B x
  · intro x _ y _
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x hx y hy
    rw [hactual x hx, hactual y hy]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · exact hPoisson _ (hχ.mul hu) hs (fun x hx => by simp only [hz x hx, mul_zero])
  · nlinarith only [hsmall]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCalculus ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def liftFirstJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] ℝ :=
  (ℓ x * s x) • ℓ + ((ℓ x) ^ 2 / 2) • D x
public def liftSecondJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (s x) • ℓ.smulRight ℓ + (ℓ x) • ((D x).smulRight ℓ + ℓ.smulRight (D x)) +
    ((ℓ x) ^ 2 / 2) • DD x
theorem hasFDerivAt_halfSquare (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2) ((ℓ x) • ℓ) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (ℓ x) (ℓ x) := by
    convert! (hasDerivAt_pow 2 (ℓ x)).div_const 2 using 1 ; norm_num
  exact h.comp_hasFDerivAt x ℓ.hasFDerivAt
theorem hasFDerivAt_quadraticLift (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E)
    (hs : HasFDerivAt s (D x) x) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (liftFirstJet ℓ s D x) x := by
  convert! (hasFDerivAt_halfSquare ℓ x).mul hs using 1
  ext v
  simp only [liftFirstJet, add_apply, smul_apply, smul_eq_mul]
  ring
theorem hasFDerivAt_liftFirstJet (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x) :
    HasFDerivAt (liftFirstJet ℓ s D) (liftSecondJet ℓ s D DD x) x := by
  have h1 := (ℓ.hasFDerivAt.mul hs).smul_const ℓ
  have h2 := (hasFDerivAt_halfSquare ℓ x).smul hD
  convert! h1.add h2 using 1
  ext v w
  simp only [liftSecondJet, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring
@[simp] theorem liftFirstJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    liftFirstJet ℓ s D x = 0 := by simp [liftFirstJet, hx]
@[simp] theorem liftSecondJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 0) :
    liftSecondJet ℓ s D DD x = (s x) • ℓ.smulRight ℓ := by
  ext v w
  simp [liftSecondJet, hx]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftHolder ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem abs_linear_height_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (x y : E) :
    |ℓ x - ℓ y| ≤ ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm (x - y)).trans (by nlinarith [norm_nonneg (x - y)])
theorem holder_of_boundary_jet_and_derivative
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (f b : E → F)
    {α A B C : ℝ} (hα : 0 < α) (hαone : α < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (herr : ∀ x, ‖f x - b x‖ ≤ A * |ℓ x| ^ α)
    (htrace : ∀ x y, ‖b x - b y‖ ≤ B * ‖x - y‖ ^ α)
    (hdiff : ∀ x, ℓ x ≠ 0 → DifferentiableAt ℝ f x)
    (hder : ∀ x, ℓ x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C * |ℓ x| ^ (α - 1))
    (x y : E) :
    ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let d := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
  have hscale : 0 ≤ A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B :=
    add_nonneg (mul_nonneg hA (add_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))) hB
  by_cases hnear : 2 * d < |ℓ x|
  · have hheight (z : E) (hz : z ∈ closedBall x d) : d < |ℓ z| := by
      have hz' : ‖x - z‖ ≤ d := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      have hl := abs_linear_height_sub_le ℓ hℓ x z
      have ht : |ℓ x| ≤ |ℓ x - ℓ z| + |ℓ z| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ x - ℓ z) (ℓ z)
      linarith
    have hne (z : E) (hz : z ∈ closedBall x d) : ℓ z ≠ 0 :=
      abs_pos.mp (hd.trans (hheight z hz))
    have hbnd (z : E) (hz : z ∈ closedBall x d) :
        ‖fderiv ℝ f z‖ ≤ C * d ^ (α - 1) := by
      apply (hder z (hne z hz)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos hd (hheight z hz).le (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff z (hne z hz)) hbnd (convex_closedBall x d)
      (mem_closedBall_self hd.le) (show y ∈ closedBall x d by simp [d, dist_eq_norm, norm_sub_rev])
    have hpow : d ^ (α - 1) * d = d ^ α := by
      rw [Real.rpow_sub_one hd.ne', div_mul_cancel₀ _ hd.ne']
    have hsmall : ‖f x - f y‖ ≤ C * d ^ α := by
      rw [norm_sub_rev (f y), norm_sub_rev y] at hmv
      change ‖f x - f y‖ ≤ C * d ^ (α - 1) * d at hmv
      simpa only [mul_assoc, hpow] using hmv
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) hdα)
  · have hheightx : |ℓ x| ≤ 2 * d := le_of_not_gt hnear
    have hheighty : |ℓ y| ≤ 3 * d := by
      have hl := abs_linear_height_sub_le ℓ hℓ y x
      rw [norm_sub_rev y] at hl
      have ht : |ℓ y| ≤ |ℓ y - ℓ x| + |ℓ x| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ y - ℓ x) (ℓ x)
      linarith
    have hxpow := Real.rpow_le_rpow (abs_nonneg (ℓ x)) hheightx hα.le
    have hypow := Real.rpow_le_rpow (abs_nonneg (ℓ y)) hheighty hα.le
    rw [Real.mul_rpow (by norm_num) hd.le] at hxpow hypow
    have ht : ‖f x - f y‖ ≤ ‖f x - b x‖ + ‖b x - b y‖ + ‖f y - b y‖ := by
      calc
        _ ≤ ‖f x - b x‖ + ‖b x - f y‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f x) (b x) (f y)
        _ ≤ _ := by
          have h := dist_triangle (b x) (b y) (f y)
          simp only [dist_eq_norm] at h
          rw [norm_sub_rev (b y)] at h
          linarith
    have hx := herr x
    have hy := herr y
    have hb := htrace x y
    have ha := mul_le_mul_of_nonneg_left hxpow hA
    have ha' := mul_le_mul_of_nonneg_left hypow hA
    change ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * d ^ α
    change ‖b x - b y‖ ≤ B * d ^ α at hb
    nlinarith [mul_nonneg hC hdα]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftTaylor ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_of_holder_remainder
    (f : E → F) (L : E →L[ℝ] F) (x : E) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ᶠ y in 𝓝 x,
      ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + α)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto]
  have hmajor : ∀ᶠ y in 𝓝 x,
      ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ α := by
    filter_upwards [hbound] with y hy
    by_cases he : y = x
    · subst y
      simp [Real.zero_rpow hα.ne']
    · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      calc
        _ ≤ ‖y - x‖⁻¹ * (C * ‖y - x‖ ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
        _ = C * ‖y - x‖ ^ α := by
          rw [Real.rpow_add hn, Real.rpow_one]
          field_simp
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr hα.le))
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero' (Filter.Eventually.of_forall (fun y ↦ mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) hmajor ht
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftSecond ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_boundary_firstJet
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (g b : E → F)
    {α C H : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (_ : 0 ≤ H)
    (hb : ∀ x y, ‖b x - b y‖ ≤ H * ‖x - y‖ ^ α)
    (herr : ∀ y, ‖g y - ℓ y • b y‖ ≤ C * |ℓ y| ^ (1 + α))
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt g (ℓ.smulRight (b x)) x := by
  have hgx : g x = 0 := by
    have ht := herr x
    rw [hx, zero_smul, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + α ≠ 0), mul_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  apply hasFDerivAt_of_holder_remainder _ _ _ hα (C := C + H)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hpow : |ℓ y| ^ (1 + α) ≤ ‖y - x‖ ^ (1 + α) :=
    Real.rpow_le_rpow (abs_nonneg _) hl (by linarith)
  have hp : ‖y - x‖ * ‖y - x‖ ^ α = ‖y - x‖ ^ (1 + α) := by
    by_cases hy : y = x
    · subst y
      simp [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : 1 + α ≠ 0)]
    · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), Real.rpow_one]
  have he : g y - g x - (ℓ.smulRight (b x)) (y - x) =
      (g y - ℓ y • b y) + ℓ y • (b y - b x) := by
    simp only [hgx, sub_zero, ContinuousLinearMap.smulRight_apply, map_sub, hx, smul_sub, zero_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖g y - ℓ y • b y‖ + ‖ℓ y • (b y - b x)‖ := norm_add_le _ _
    _ ≤ C * ‖y - x‖ ^ (1 + α) + ‖y - x‖ * (H * ‖y - x‖ ^ α) := by
      apply add_le_add ((herr y).trans (mul_le_mul_of_nonneg_left hpow hC))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hl (hb y x) (norm_nonneg _) (norm_nonneg _)
    _ = (C + H) * ‖y - x‖ ^ (1 + α) := by
      rw [mul_left_comm ‖y - x‖ H, hp]
      ring
theorem contDiff_two_of_derivative_fields
    (f : E → F) (g : E → E →L[ℝ] F) (h : E → E →L[ℝ] E →L[ℝ] F)
    (hf : ∀ x, HasFDerivAt f (g x) x)
    (hg : ∀ x, HasFDerivAt g (h x) x) (hh : Continuous h) :
    ContDiff ℝ 2 f := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_, ?_⟩
  · intro hn
    norm_num at hn
  · have he : fderiv ℝ f = g := funext (fun x ↦ (hf x).fderiv)
    rw [he]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨h, hh, hg⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBoundary ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem eq_boundary_of_scale_error (ℓ : E →L[ℝ] ℝ) (s b : E → ℝ)
    {α C : ℝ} (hα : 0 < α) (herr : ∀ y, |s y - b y| ≤ C * |ℓ y| ^ α)
    {x : E} (hx : ℓ x = 0) : s x = b x := by
  have he := herr x
  rw [hx, abs_zero, Real.zero_rpow hα.ne', mul_zero] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
omit [NormedSpace ℝ E] in
theorem holder_smul_fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E → ℝ) {α H : ℝ}
    (hb : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α)
    (T : F) (hT : ‖T‖ ≤ 1) (x y : E) :
    ‖b x • T - b y • T‖ ≤ H * ‖x - y‖ ^ α := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |b x - b y| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using hb x y
theorem hasFDerivAt_quadraticLift_boundary
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (s : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ y, |s y| ≤ M)
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (0 : E →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := M / 2) (by norm_num)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hsquare : (ℓ y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hl hl (abs_nonneg (ℓ y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (ℓ y)]
  have hq : 0 ≤ (ℓ y) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero,
    zero_apply, Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
    abs_mul, abs_of_nonneg hq]
  have hmul := mul_le_mul_of_nonneg_left (hs y) hq
  have hmul' := mul_le_mul_of_nonneg_right hsquare hM
  nlinarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftContinuous ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_of_real_holder_bound (f : E → F) {α C : ℝ} (hα : 0 < α)
    (hb : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto f (𝓝 x) (𝓝 (f x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hb y x) ht
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftNorms ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance liftDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance liftDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def crossJetMap (ℓ : E →L[ℝ] ℝ) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip ℓ +
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) ℓ
@[simp] theorem crossJetMap_apply (ℓ D : E →L[ℝ] ℝ) :
    crossJetMap ℓ D = D.smulRight ℓ + ℓ.smulRight D := rfl
theorem norm_crossJetMap_apply_le (ℓ D : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ D‖ ≤ 2 * ‖D‖ := by
  rw [crossJetMap_apply]
  have ht := norm_add_le (D.smulRight ℓ) (ℓ.smulRight D)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply] at ht
  nlinarith [mul_le_mul_of_nonneg_left hℓ (norm_nonneg D)]
theorem norm_crossJetMap_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact fun D ↦ norm_crossJetMap_apply_le ℓ D hℓ
theorem norm_normalTensor_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖ℓ.smulRight ℓ‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  nlinarith [norm_nonneg ℓ]
theorem norm_liftFirstJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      |ℓ x| * |s x - b| + (ℓ x) ^ 2 / 2 * ‖D x‖ := by
  have he : liftFirstJet ℓ s D x - ℓ x • (b • ℓ) =
      (ℓ x * (s x - b)) • ℓ + ((ℓ x) ^ 2 / 2) • D x := by
    ext v
    simp only [liftFirstJet, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hq : 0 ≤ (ℓ x) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hq]
  have ht := mul_le_mul_of_nonneg_left hℓ
    (mul_nonneg (abs_nonneg (ℓ x)) (abs_nonneg (s x - b)))
  exact add_le_add (by simpa only [mul_one] using ht) le_rfl
theorem norm_liftSecondJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      |s x - b| + 2 * |ℓ x| * ‖D x‖ + (ℓ x) ^ 2 / 2 * ‖DD x‖ := by
  have he : liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ =
      (s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x) +
        ((ℓ x) ^ 2 / 2) • DD x := by
    ext v w
    simp only [liftSecondJet, crossJetMap_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  rw [he]
  have ht := norm_add_le ((s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x))
    (((ℓ x) ^ 2 / 2) • DD x)
  have ht' := norm_add_le ((s x - b) • ℓ.smulRight ℓ) ((ℓ x) • crossJetMap ℓ (D x))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at ht'
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))] at ht
  have h1 := mul_le_mul_of_nonneg_left (norm_normalTensor_le ℓ hℓ) (abs_nonneg (s x - b))
  have h2 := mul_le_mul_of_nonneg_left (norm_crossJetMap_apply_le ℓ (D x) hℓ) (abs_nonneg (ℓ x))
  nlinarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftThird ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance thirdDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem differentiableAt_liftSecondJet
    (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    DifferentiableAt ℝ (liftSecondJet ℓ s D DD) x := by
  have h1 := hs.smul_const (ℓ.smulRight ℓ)
  have h2 := ℓ.hasFDerivAt.smul ((crossJetMap ℓ).hasFDerivAt.comp x hD)
  have h3 := (hasFDerivAt_halfSquare ℓ x).smul hDD
  convert! ((h1.add h2).add h3).differentiableAt using 1
theorem norm_fderiv_liftSecondJet_le
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      3 * ‖D x‖ + 3 * |ℓ x| * ‖DD x‖ + (ℓ x) ^ 2 / 2 * ‖DDD x‖ := by
  let P := ℓ.smulRight ℓ
  let Q := crossJetMap ℓ
  let T1 := (D x).smulRight P
  let T2 := ℓ x • Q.comp (DD x) + ℓ.smulRight (Q (D x))
  let T3 := ((ℓ x) ^ 2 / 2) • DDD x + (ℓ x • ℓ).smulRight (DD x)
  have h1 : HasFDerivAt (fun y ↦ s y • P) T1 x := hs.smul_const P
  have h2 : HasFDerivAt (fun y ↦ ℓ y • Q (D y)) T2 x := by
    exact ℓ.hasFDerivAt.smul (Q.hasFDerivAt.comp x hD)
  have h3 : HasFDerivAt (fun y ↦ ((ℓ y) ^ 2 / 2) • DD y) T3 x := by
    exact (hasFDerivAt_halfSquare ℓ x).smul hDD
  have hall : HasFDerivAt (liftSecondJet ℓ s D DD) (T1 + T2 + T3) x := by
    convert! (h1.add h2).add h3 using 1
  rw [hall.fderiv]
  have hT1 : ‖T1‖ ≤ ‖D x‖ := by
    dsimp only [T1]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (norm_normalTensor_le ℓ hℓ) (norm_nonneg (D x))
  have hQDD : ‖Q.comp (DD x)‖ ≤ 2 * ‖DD x‖ :=
    (ContinuousLinearMap.opNorm_comp_le Q (DD x)).trans
      (mul_le_mul_of_nonneg_right (norm_crossJetMap_le ℓ hℓ) (norm_nonneg (DD x)))
  have hT2 : ‖T2‖ ≤ 2 * |ℓ x| * ‖DD x‖ + 2 * ‖D x‖ := by
    have ht := norm_add_le (ℓ x • Q.comp (DD x)) (ℓ.smulRight (Q (D x)))
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply] at ht
    have ha := mul_le_mul_of_nonneg_left hQDD (abs_nonneg (ℓ x))
    have hb : ‖ℓ‖ * ‖Q (D x)‖ ≤ 2 * ‖D x‖ := by
      calc
        _ ≤ 1 * ‖Q (D x)‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
        _ ≤ 2 * ‖D x‖ := by simpa only [one_mul] using norm_crossJetMap_apply_le ℓ (D x) hℓ
    dsimp only [T2]
    nlinarith
  have hT3 : ‖T3‖ ≤ (ℓ x) ^ 2 / 2 * ‖DDD x‖ + |ℓ x| * ‖DD x‖ := by
    have ht := norm_add_le (((ℓ x) ^ 2 / 2) • DDD x) ((ℓ x • ℓ).smulRight (DD x))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)),
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs] at ht
    have hh := mul_le_mul_of_nonneg_left hℓ (abs_nonneg (ℓ x))
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg (DD x))
    dsimp only [T3]
    nlinarith
  have ht := norm_add_le (T1 + T2) T3
  have ht' := norm_add_le T1 T2
  linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftScale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance scaleDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance scaleDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem height_rpow_cancel_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t * t ^ (a - 1) = t ^ a := by
  rw [Real.rpow_sub_one ht.ne']
  field_simp
theorem height_rpow_cancel_two {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t ^ 2 * t ^ (a - 2) = t ^ a := by
  calc
    _ = t ^ (2 : ℝ) * t ^ (a - 2) := by rw [Real.rpow_two]
    _ = t ^ ((2 : ℝ) + (a - 2)) := (Real.rpow_add ht _ _).symm
    _ = t ^ a := by congr 1; ring
theorem liftFirstJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      (C0 + C1 / 2) * |ℓ x| ^ (1 + α) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h0 (abs_nonneg (ℓ x))
  have hb := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp0 : |ℓ x| * |ℓ x| ^ α = |ℓ x| ^ (1 + α) := by
    rw [Real.rpow_add htpos, Real.rpow_one]
  have hp1 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 1) = |ℓ x| ^ (1 + α) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (1 + α) using 1 ; congr 1 ; ring_nf
  have hraw := norm_liftFirstJet_sub_le ℓ hℓ s D x b
  calc
    _ ≤ |ℓ x| * (C0 * |ℓ x| ^ α) + (ℓ x) ^ 2 / 2 * (C1 * |ℓ x| ^ (α - 1)) :=
      hraw.trans (add_le_add ha hb)
    _ = _ := by
      calc
        _ = C0 * (|ℓ x| * |ℓ x| ^ α) + C1 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 1)) := by ring
        _ = _ := by rw [hp0, hp1]; ring
theorem liftSecondJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 C2 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      (C0 + 2 * C1 + C2 / 2) * |ℓ x| ^ α := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ℓ x)))
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 := height_rpow_cancel_one htpos α
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 2) = |ℓ x| ^ α := by
    rw [← sq_abs (ℓ x)]
    exact height_rpow_cancel_two htpos α
  calc
    _ ≤ C0 * |ℓ x| ^ α + 2 * |ℓ x| * (C1 * |ℓ x| ^ (α - 1)) +
        (ℓ x) ^ 2 / 2 * (C2 * |ℓ x| ^ (α - 2)) :=
      (norm_liftSecondJet_sub_le ℓ hℓ s D DD x b).trans (add_le_add (add_le_add h0 h1') h2')
    _ = _ := by
      calc
        _ = C0 * |ℓ x| ^ α + 2 * C1 * (|ℓ x| * |ℓ x| ^ (α - 1)) +
            C2 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 2)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
theorem liftSecondJet_derivative_scale_bound (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) {α C1 C2 C3 : ℝ} (ht : ℓ x ≠ 0)
    (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x)
    (hDD : HasFDerivAt DD (DDD x) x)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2))
    (h3 : ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      (3 * C1 + 3 * C2 + C3 / 2) * |ℓ x| ^ (α - 1) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
  have hb := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (ℓ x)))
  have hc := mul_le_mul_of_nonneg_left h3
    (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 : |ℓ x| * |ℓ x| ^ (α - 2) = |ℓ x| ^ (α - 1) := by
    convert height_rpow_cancel_one htpos (α - 1) using 1 ; congr 1 ; ring_nf
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 3) = |ℓ x| ^ (α - 1) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (α - 1) using 1 ; congr 1 ; ring_nf
  calc
    _ ≤ 3 * (C1 * |ℓ x| ^ (α - 1)) +
        3 * |ℓ x| * (C2 * |ℓ x| ^ (α - 2)) +
        (ℓ x) ^ 2 / 2 * (C3 * |ℓ x| ^ (α - 3)) :=
      (norm_fderiv_liftSecondJet_le ℓ hℓ s D DD DDD x hs hD hDD).trans
        (add_le_add (add_le_add ha hb) hc)
    _ = _ := by
      calc
        _ = 3 * C1 * |ℓ x| ^ (α - 1) +
            3 * C2 * (|ℓ x| * |ℓ x| ^ (α - 2)) +
            C3 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 3)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftAssembly ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance assemblyDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance assemblyDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure BoundaryLiftRegularization (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)
namespace BoundaryLiftRegularization
variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}
public def value (a : BoundaryLiftRegularization ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
public def first (a : BoundaryLiftRegularization ℓ α) := liftFirstJet ℓ a.s a.D
public def second (a : BoundaryLiftRegularization ℓ α) := liftSecondJet ℓ a.s a.D a.DD
public def holderConstant (a : BoundaryLiftRegularization ℓ α) : ℝ :=
  (3 * a.C1 + 3 * a.C2 + a.C3 / 2) +
    (a.C0 + 2 * a.C1 + a.C2 / 2) * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + a.H
theorem hasFDerivAt_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (x : E) : HasFDerivAt a.value (a.first x) x := by
  by_cases hx : ℓ x = 0
  · have h := hasFDerivAt_quadraticLift_boundary ℓ hℓ a.s a.nonneg_M a.bounded hx
    change HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * a.s y) (liftFirstJet ℓ a.s a.D x) x
    rw [liftFirstJet_boundary ℓ a.s a.D hx]
    exact h
  · exact hasFDerivAt_quadraticLift ℓ a.s a.D x (a.deriv_s x hx)
theorem first_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.first x - ℓ x • (a.b x • ℓ)‖ ≤ (a.C0 + a.C1 / 2) * |ℓ x| ^ (1 + α) := by
  by_cases hx : ℓ x = 0
  · simp [BoundaryLiftRegularization.first, hx,
      Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  · exact liftFirstJet_scale_error ℓ hℓ a.s a.D x (a.b x) hx
      (a.error x) (a.bound_D x hx)
theorem hasFDerivAt_first (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) : HasFDerivAt a.first (a.second x) x := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    have hd := hasFDerivAt_boundary_firstJet ℓ hℓ a.first (fun y ↦ a.b y • ℓ)
      hα (add_nonneg a.nonneg_C0 (div_nonneg a.nonneg_C1 (by norm_num)))
      a.nonneg_H (holder_smul_fixed a.b a.holder ℓ hℓ) (a.first_error hℓ hα) hx
    convert! hd using 1
    ext v w
    simp [BoundaryLiftRegularization.second, liftSecondJet_boundary ℓ a.s a.D a.DD hx, hb,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · exact hasFDerivAt_liftFirstJet ℓ a.s a.D a.DD x (a.deriv_s x hx) (a.deriv_D x hx)
theorem second_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.second x - a.b x • ℓ.smulRight ℓ‖ ≤
      (a.C0 + 2 * a.C1 + a.C2 / 2) * |ℓ x| ^ α := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    simp [BoundaryLiftRegularization.second, hb, hx,
      Real.zero_rpow hα.ne']
  · exact liftSecondJet_scale_error ℓ hℓ a.s a.D a.DD x (a.b x) hx
      (a.error x) (a.bound_D x hx) (a.bound_DD x hx)
theorem second_holder (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) (x y : E) :
    ‖a.second x - a.second y‖ ≤ a.holderConstant * ‖x - y‖ ^ α := by
  apply holder_of_boundary_jet_and_derivative ℓ hℓ a.second
    (fun z ↦ a.b z • ℓ.smulRight ℓ) hα hαone
    (add_nonneg (add_nonneg a.nonneg_C0 (mul_nonneg (by norm_num) a.nonneg_C1))
      (div_nonneg a.nonneg_C2 (by norm_num))) a.nonneg_H
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a.nonneg_C1)
      (mul_nonneg (by norm_num) a.nonneg_C2)) (div_nonneg a.nonneg_C3 (by norm_num)))
    (a.second_error hℓ hα)
    (holder_smul_fixed a.b a.holder (ℓ.smulRight ℓ) (norm_normalTensor_le ℓ hℓ))
  · intro z hz
    exact differentiableAt_liftSecondJet ℓ a.s a.D a.DD a.DDD z
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
  · intro z hz
    exact liftSecondJet_derivative_scale_bound ℓ hℓ a.s a.D a.DD a.DDD z hz
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
      (a.bound_D z hz) (a.bound_DD z hz) (a.bound_DDD z hz)
theorem contDiff_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) : ContDiff ℝ 2 a.value := by
  exact contDiff_two_of_derivative_fields a.value a.first a.second
    (a.hasFDerivAt_value hℓ) (a.hasFDerivAt_first hℓ hα)
    (continuous_of_real_holder_bound a.second hα (a.second_holder hℓ hα hαone))
theorem fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1) :
    fderiv ℝ a.value = a.first := funext (fun x ↦ (a.hasFDerivAt_value hℓ x).fderiv)
theorem fderiv_fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) : fderiv ℝ (fderiv ℝ a.value) = a.second := by
  rw [a.fderiv_value hℓ]
  exact funext (fun x ↦ (a.hasFDerivAt_first hℓ hα x).fderiv)
end BoundaryLiftRegularization
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftGeometry ===
section
noncomputable section
open InnerProductSpace
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalProjectionMap (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e
omit [FiniteDimensional ℝ E] in
@[simp] theorem normalProjectionMap_apply (e x : E) :
    normalProjectionMap e x = normalProjection e x := rfl
omit [FiniteDimensional ℝ E] in
theorem normalProjection_eq_half (e : E) (he : ‖e‖ = 1) (x : E) :
    normalProjection e x = (1 / 2 : ℝ) • (x + normalReflection e x) := by
  rw [normalReflection_apply e x he]
  dsimp only [normalProjection]
  module
omit [FiniteDimensional ℝ E] in
theorem norm_normalProjection_le (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖normalProjection e x‖ ≤ ‖x‖ := by
  rw [normalProjection_eq_half e he, norm_smul, Real.norm_eq_abs]
  have hn : ‖normalReflection e x‖ = ‖x‖ := (normalReflection e).norm_map x
  have ht := norm_add_le x (normalReflection e x)
  rw [hn] at ht
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith
omit [FiniteDimensional ℝ E] in
theorem norm_normalProjectionMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalProjectionMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [one_mul, normalProjectionMap_apply] using norm_normalProjection_le e he x
public def normalRegularizationMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (normalProjectionMap e)
omit [FiniteDimensional ℝ E] in
@[simp] theorem normalRegularizationMap_apply (e x : E) :
    normalRegularizationMap e x = (inner ℝ e x, normalProjection e x) := rfl
omit [FiniteDimensional ℝ E] in
theorem norm_normalRegularizationMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalRegularizationMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [normalRegularizationMap_apply, Prod.norm_def, max_le_iff, one_mul]
  constructor
  · simpa only [Real.norm_eq_abs, he, one_mul] using abs_real_inner_le_norm e x
  · exact norm_normalProjection_le e he x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftPullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance pullFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance pullFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance pullEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance pullEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance pullFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEFGGroup : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEFGSpace : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
public def precomposeJet (L : E →L[ℝ] F) : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E F G).flip L
@[simp] theorem precomposeJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] G) :
    precomposeJet L T = T.comp L := rfl
theorem norm_precomposeJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] G) : ‖precomposeJet L T‖ ≤ ‖T‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le T L).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem norm_precomposeJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeJet_apply L hL T
public def precomposeSecondJet (L : E →L[ℝ] F) :
    (F →L[ℝ] F →L[ℝ] G) →L[ℝ] (E →L[ℝ] E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (E →L[ℝ] G) (precomposeJet L)).comp
    (precomposeJet L)
@[simp] theorem precomposeSecondJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] G) :
    precomposeSecondJet L T = (precomposeJet L).comp (T.comp L) := rfl
theorem norm_precomposeSecondJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] G) : ‖precomposeSecondJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeJet L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem norm_precomposeSecondJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeSecondJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeSecondJet_apply L hL T
public def precomposeThirdJet (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] G := (precomposeSecondJet L).comp (T.comp L)
theorem norm_precomposeThirdJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) : ‖precomposeThirdJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeSecondJet (G := G) L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeSecondJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem hasFDerivAt_precomposeFirstJet (L : E →L[ℝ] F)
    (D : F → F →L[ℝ] G) (DD : F → F →L[ℝ] F →L[ℝ] G)
    (x : E) (hD : HasFDerivAt D (DD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeJet L (D (L y))) (precomposeSecondJet L (DD (L x))) x := by
  exact (precomposeJet L).hasFDerivAt.comp x (hD.comp x L.hasFDerivAt)
theorem hasFDerivAt_precomposeSecondJet (L : E →L[ℝ] F)
    (DD : F → F →L[ℝ] F →L[ℝ] G) (DDD : F → F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (x : E) (hDD : HasFDerivAt DD (DDD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeSecondJet L (DD (L y)))
      (precomposeThirdJet L (DDD (L x))) x := by
  exact (precomposeSecondJet L).hasFDerivAt.comp x (hDD.comp x L.hasFDerivAt)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelIntegral ===
section
noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
omit [CompleteSpace F] in
theorem hasFDerivAt_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, w t • K (y, s t) ∂μ)
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × T => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : MapsTo (fun p : E × T => (p.1, s p.2)) (U ×ˢ univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × T => w p.2 • K (p.1, s p.2)) (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn.smul (hK.continuousOn.comp hmap.continuousOn hmaps)
  have hd (y : E) (hy : y ∈ U) (t : T) :
      HasFDerivAt (fun z => w t • K (z, s t)) (w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (y, s t)) y :=
    (OAI.Analysis.PDE.Green.hasFDerivAt_first_section hΩ hK y (s t) (hdom y hy t)).const_smul (w t)
  have hdcont : ContinuousOn (fun p : E × T =>
      fderiv ℝ (fun z => w p.2 • K (z, s p.2)) p.1) (U ×ˢ univ) := by
    apply ((hw.comp continuous_snd).continuousOn.smul
      ((OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK).continuousOn.comp hmap.continuousOn hmaps)).congr
    intro p hp
    exact (hd p.1 hp.1 p.2).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => w t • K (y, s t)) hx hcont hdcont
    (fun y hy t => (hd y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => w t • K (y, s t)) x) =
      (fun t => w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t)) := funext fun t => (hd x hx t).fderiv
  rw [he] at h
  exact h
theorem contDiffOn_weighted_kernel_integral_nat (n : ℕ) {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (OAI.Analysis.PDE.Green.partialFirstDerivative K) (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).fderiv
theorem contDiffOn_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_weighted_kernel_integral_nat n hU hΩ K hK s hs w hw hdom
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.AffineDerivatives ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f (t • y + z)) x =
      t ^ n • iteratedFDeriv ℝ n f (t • x + z) := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (t • ContinuousLinearMap.id ℝ E) (t⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => by simp [smul_smul, ht]) (fun y => by simp [smul_smul, ht])
  have hi := L.iteratedFDerivWithin_comp_right (fun y => f (y + z))
    uniqueDiffOn_univ (mem_univ (L x)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  change iteratedFDeriv ℝ n ((fun y => f (y + z)) ∘ L) x = _
  rw [hi, iteratedFDeriv_comp_add_right]
  ext v
  change iteratedFDeriv ℝ n f (t • x + z) (fun i => t • v i) =
    (t ^ n) • iteratedFDeriv ℝ n f (t • x + z) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (t • x + z)).map_smul_univ (fun _ => t) v
theorem norm_iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (t • y + z)) x‖ =
      |t| ^ n * ‖iteratedFDeriv ℝ n f (t • x + z)‖ := by
  rw [iteratedFDeriv_affine_scalar f ht z x n, norm_smul, Real.norm_eq_abs, abs_pow]
theorem norm_iteratedFDeriv_sub_const (f : E → F) (c : F) (x : E) {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun y => f y - c) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  congr 2
  funext y
  exact fderiv_sub_const c
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRegularization ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def boundaryMollifier (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩
public def regularizedTrace {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)
theorem integrable_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ h (x - t • y)) :=
    hh.comp (continuous_const.sub (continuous_id.const_smul t))
  have hρ : Continuous ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).continuous_normed
  have hs : HasCompactSupport (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
    exact ((boundaryMollifier m).hasCompactSupport_normed (μ := volume)).mul_right
  exact (hρ.mul hc).integrable_of_hasCompactSupport hs
@[simp] theorem regularizedTrace_zero {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h 0 x = h x := by
  simp only [regularizedTrace, zero_smul, sub_zero, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]
theorem norm_regularizedTrace_le {m : ℕ} {α : ℝ}
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x| ≤ ‖h‖ := by
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y)‖ ≤ (boundaryMollifier m).normed volume y * ‖h‖ := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le h _)
      ((boundaryMollifier m).nonneg_normed y)
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const ‖h‖
  simpa only [regularizedTrace, Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb
theorem regularizedTrace_sub {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t x - h x =
      ∫ y, (boundaryMollifier m).normed volume y * (h (x - t • y) - h x) := by
  have hc : h x = ∫ y, (boundaryMollifier m).normed volume y * h x := by
    rw [integral_mul_const, (boundaryMollifier m).integral_normed, one_mul]
  change (∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)) - h x = _
  conv_lhs => rw [hc]
  rw [← integral_sub (integrable_regularizedTrace h hh t x)
    (((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (h x))]
  apply integral_congr_ae
  filter_upwards with y
  ring
theorem norm_regularizedTrace_sub_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x| ≤ ‖h‖ * |t| ^ α := by
  rw [regularizedTrace_sub _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous]
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x)‖ ≤
      (boundaryMollifier m).normed volume y * (‖h‖ * |t| ^ α) := by
    filter_upwards with y
    by_cases hy : (boundaryMollifier m).normed volume y = 0
    · simp [hy]
    have hymem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
      rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
      exact hy
    have hynorm : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hymem).le
    have hd : ‖x - t • y - x‖ ≤ |t| := by
      have he : x - t • y - x = -(t • y) := by abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hynorm (abs_nonneg t)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ ((boundaryMollifier m).nonneg_normed y)
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (x - t • y) x
    rw [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd hα) (norm_nonneg h))
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (‖h‖ * |t| ^ α)
  simpa only [Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierKernel ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
public def boundarySmoothingKernel (m : ℕ)
    (q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (|q.1.1| ^ m)⁻¹ * (boundaryMollifier m).normed volume (q.1.1⁻¹ • (q.1.2 - q.2))
theorem regularizedTrace_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t z = ∫ y, boundarySmoothingKernel m ((t, z), y) * h y := by
  let f := fun y : EuclideanSpace ℝ (Fin m) =>
    (boundaryMollifier m).normed volume (t⁻¹ • y) * h (z - y)
  have hi := Measure.integral_comp_smul volume f t
  have he : (fun y => f (t • y)) =
      (fun y => (boundaryMollifier m).normed volume y * h (z - t • y)) := by
    funext y
    simp only [f, inv_smul_smul₀ ht]
  rw [he] at hi
  change regularizedTrace h t z = _ at hi
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow, smul_eq_mul] at hi
  rw [hi]
  have hs := integral_sub_left_eq_self f volume z
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [boundarySmoothingKernel, f, sub_sub_cancel]
  ring
theorem contDiffOn_boundarySmoothingKernel (m : ℕ) :
    ContDiffOn ℝ ∞ (boundarySmoothingKernel m) {q | q.1.1 ≠ 0} := by
  intro q hq
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.1) q :=
    contDiffAt_fst.fst
  have hz : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.2 - p.2) q :=
    contDiffAt_fst.snd.sub contDiffAt_snd
  have harg := (ht.inv hq).smul hz
  have hρ : ContDiff ℝ ∞ ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).contDiff_normed (μ := volume)
  exact (((ht.abs hq).pow m).inv (pow_ne_zero _ (abs_ne_zero.mpr hq))).mul
    (hρ.contDiffAt.comp q harg) |>.contDiffWithinAt
theorem boundarySmoothingKernel_eq_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0)
    (z y : EuclideanSpace ℝ (Fin m)) (hy : |t| + ‖z‖ < ‖y‖) :
    boundarySmoothingKernel m ((t, z), y) = 0 := by
  suffices hzero : (boundaryMollifier m).normed volume (t⁻¹ • (z - y)) = 0 by
    simp only [boundarySmoothingKernel, hzero, mul_zero]
  by_contra hn
  have hm : t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
    rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
    exact hn
  have hb : ‖z - y‖ < |t| := by
    have hh := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hm) (abs_pos.mpr ht)
    rw [← Real.norm_eq_abs t, ← norm_smul, smul_inv_smul₀ ht, mul_one] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hn := norm_sub_le z (z - y)
  rw [sub_sub_cancel] at hn
  linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierSmooth ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
public def smoothingParameterSet (m : ℕ) (R : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ≠ 0 ∧ |p.1| + ‖p.2‖ < R}
theorem isOpen_smoothingParameterSet (m : ℕ) (R : ℝ) : IsOpen (smoothingParameterSet m R) :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.abs.add continuous_snd.norm) continuous_const)
theorem regularizedTrace_eq_ball_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {R : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ smoothingParameterSet m R) :
    regularizedTrace h p.1 p.2 =
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, boundarySmoothingKernel m (p, y) * h y := by
  rw [regularizedTrace_kernel h hp.1]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : R < ‖y‖ := lt_of_not_ge (fun hn => hy (mem_closedBall_zero_iff.mpr hn))
  rw [boundarySmoothingKernel_eq_zero hp.1 p.2 y (hp.2.trans hn), zero_mul]
theorem contDiffOn_regularizedTrace_parameterSet {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
      (smoothingParameterSet m R) := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.fst)
  have hs := contDiffOn_weighted_kernel_integral (μ := ν)
    (isOpen_smoothingParameterSet m R) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun t : K => h t) (hh.comp continuous_subtype_val)
    (fun p hp _ => hp.1)
  apply hs.congr
  intro p hp
  rw [regularizedTrace_eq_ball_kernel h hp]
  have he := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
    (fun y => boundarySmoothingKernel m (p, y) * h y)
  simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
    smul_eq_mul, mul_comm] using he.symm
theorem contDiffAt_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h q.1 q.2) p := by
  let R := |p.1| + ‖p.2‖ + 1
  have hmem : p ∈ smoothingParameterSet m R := ⟨hp, by dsimp [R]; linarith⟩
  exact (contDiffOn_regularizedTrace_parameterSet h hh R p hmem).contDiffAt
    ((isOpen_smoothingParameterSet m R).mem_nhds hmem)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierScaling ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
theorem regularizedTrace_sub_const {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (c t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h y - c) t z = regularizedTrace h t z - c := by
  unfold regularizedTrace
  simp_rw [mul_sub]
  rw [integral_sub (integrable_regularizedTrace h hh t z)
    ((boundaryMollifier m).integrable_normed.mul_const c), integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]
theorem regularizedTrace_affine_data {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t s : ℝ) (z x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h (z + t • y)) s x =
      regularizedTrace h (t * s) (z + t • x) := by
  unfold regularizedTrace
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  simp only [smul_sub, smul_smul]
  abel
theorem regularizedTrace_affine_cancel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) =
    (fun p => regularizedTrace h (t • p + (0, z)).1 (t • p + (0, z)).2 - h z) := by
  funext p
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) => h (z + t • y)) :=
    hh.comp (continuous_const.add (continuous_id.const_smul t))
  rw [regularizedTrace_sub_const (fun y => h (z + t • y)) hc, regularizedTrace_affine_data]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero,
    add_comm z]
theorem regularizedTrace_derivative_scaling {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) (1, 0)‖ =
    |t| ^ n * ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace h p.1 p.2) (t, z)‖ := by
  rw [regularizedTrace_affine_cancel h hh t z, norm_iteratedFDeriv_sub_const _ _ _ hn]
  have hs := norm_iteratedFDeriv_affine_scalar
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) ht (0, z) (1, 0) n
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero, zero_add] using hs
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelJets ===
section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
universe u v
variable {E A F : Type u} {T : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
local instance kernelJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance kernelJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance kernelJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetFirstComplete : CompleteSpace (E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetSecondComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetThirdComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
omit [CompleteSpace F] in
theorem weighted_kernel_integral_three_derivatives {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    let I := fun y => ∫ t, w t • K (y, s t) ∂μ
    fderiv ℝ I x = (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ I) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K) (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K)) (x, s t) ∂μ) := by
  dsimp only
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have h₁ (y : E) (hy : y ∈ U) :=
    (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hy (μ := μ)).fderiv
  have h₂ (y : E) (hy : y ∈ U) :
      fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) y =
        ∫ t, w t • K₂ (y, s t) ∂μ := by
    have he : (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) =ᶠ[𝓝 y]
        (fun z => ∫ t, w t • K₁ (z, s t) ∂μ) := by
      filter_upwards [hU.mem_nhds hy] with z hz using h₁ z hz
    rw [he.fderiv_eq]
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₁ hK₁ s hs w hw hdom hy (μ := μ)).fderiv
  refine ⟨h₁ x hx, h₂ x hx, ?_⟩
  have he : (fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ))) =ᶠ[𝓝 x]
      (fun z => ∫ t, w t • K₂ (z, s t) ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz using h₂ z hz
  rw [he.fderiv_eq]
  exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₂ hK₂ s hs w hw hdom hx (μ := μ)).fderiv
omit [CompleteSpace F] [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T] [BorelSpace T] in
theorem norm_weighted_integral_le (f : T → F) (w : T → ℝ) {M W : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : ∀ t, |w t| ≤ W) (hM : 0 ≤ M) :
    ‖∫ t, w t • f t ∂μ‖ ≤ μ.real univ * (W * M) := by
  have hb : ∀ᵐ t ∂μ, ‖w t • f t‖ ≤ W * M := by
    filter_upwards with t
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw t) hM)
  have hi := norm_integral_le_of_norm_le (integrable_const (W * M) (μ := μ)) hb
  simpa only [integral_const, smul_eq_mul] using hi
omit [CompleteSpace F] in
theorem exists_weighted_kernel_three_bound {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    ∃ C > 0, ∀ (w : T → ℝ), Continuous w → ∀ W, 0 ≤ W → (∀ t, |w t| ≤ W) →
      let I := fun y => ∫ t, w t • K (y, s t) ∂μ
      ‖fderiv ℝ I x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ I) x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x‖ ≤ C * W := by
  have hsect {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : E × A → G) (hg : ContinuousOn g Ω) : Continuous (fun t => g (x, s t)) := by
    rw [← continuousOn_univ]
    exact hg.comp (continuous_const.prodMk hs).continuousOn (fun t _ => hdom x hx t)
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  let K₃ := OAI.Analysis.PDE.Green.partialFirstDerivative K₂
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have hK₃ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₂
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₁ hK₁.continuousOn).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₂ hK₂.continuousOn).continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₃ hK₃.continuousOn).continuousOn
  let M := |M₁| + |M₂| + |M₃| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hm₁ : ∀ t, ‖K₁ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₁ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃]
  have hm₂ : ∀ t, ‖K₂ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₂ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃]
  have hm₃ : ∀ t, ‖K₃ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₃ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₃, abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨(μ.real univ + 1) * M, mul_pos (by positivity) hM, ?_⟩
  intro w hw W hW hsup
  dsimp only
  obtain ⟨h₁, h₂, h₃⟩ := weighted_kernel_integral_three_derivatives hU hΩ K hK s hs w hw hdom hx (μ := μ)
  rw [h₁, h₂, h₃]
  have hbound : μ.real univ * (W * M) ≤ (μ.real univ + 1) * M * W := by
    nlinarith [mul_nonneg hW hM.le]
  exact ⟨(norm_weighted_integral_le _ w hm₁ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₂ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₃ hsup hM.le).trans hbound⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierUnit ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
local instance unitJetFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_unit_three_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) →
      let S := fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2
      ‖fderiv ℝ S (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ S) (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (1, 0)‖ ≤ C * W := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst.fst
  have hx : (1, (0 : EuclideanSpace ℝ (Fin m))) ∈ smoothingParameterSet m 3 := by
    constructor <;> norm_num
  obtain ⟨C, hC, hb⟩ := exists_weighted_kernel_three_bound (μ := ν)
    (isOpen_smoothingParameterSet m 3) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun p hp _ => hp.1) hx
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup
  have hbounds := hb (fun t : K => h t) (hh.comp continuous_subtype_val) W hW
    (fun t => hsup t (mem_closedBall_zero_iff.mp t.property))
  have he : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) =ᶠ[𝓝 (1, 0)]
      (fun p => ∫ t : K, h t • boundarySmoothingKernel m (p, t) ∂ν) := by
    filter_upwards [(isOpen_smoothingParameterSet m 3).mem_nhds hx] with p hp
    rw [regularizedTrace_eq_ball_kernel h hp]
    have hi := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
      (fun y => boundarySmoothingKernel m (p, y) * h y)
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
      smul_eq_mul, mul_comm] using hi.symm
  dsimp only
  rw [he.fderiv_eq, he.fderiv.fderiv_eq, he.fderiv.fderiv.fderiv_eq]
  exact hbounds
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierEstimates ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem exists_regularizedTrace_unit_iterated_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
        (1, 0)‖ ≤ C * W := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_three_bound m
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup n hn hn3
  obtain ⟨h₁, h₂, h₃⟩ := hb h hh W hW hsup
  interval_cases n
  · simpa only [norm_iteratedFDeriv_one] using h₁
  · rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₂
  · rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
      show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₃
theorem exists_regularizedTrace_holder_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
        regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2) p‖ ≤
        C * ‖h‖ * |p.1| ^ (α - (n : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_iterated_bound m
  refine ⟨C * (3 : ℝ) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro h p hp n hn hn3
  let g := fun y : EuclideanSpace ℝ (Fin m) => OAI.Analysis.Normed.Function.Holder.HolderMap.value h (p.2 + p.1 • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h p.2
  have hg : Continuous g := ((OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous.comp
    (continuous_const.add (continuous_id.const_smul p.1))).sub continuous_const
  have hsup : ∀ y, ‖y‖ ≤ 3 → |g y| ≤ ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by
    intro y hy
    have ht := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (p.2 + p.1 • y) p.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at ht
    have hh := Real.rpow_le_rpow (mul_nonneg (abs_nonneg p.1) (norm_nonneg y))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg p.1)) hα
    calc
      |g y| ≤ ‖h‖ * (|p.1| * ‖y‖) ^ α := by simpa only [g, Real.norm_eq_abs] using ht
      _ ≤ ‖h‖ * (|p.1| * 3) ^ α := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by rw [Real.mul_rpow (abs_nonneg _) (by norm_num)]; ring
  have hunit := hb g hg (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) (by positivity) hsup n hn hn3
  rw [show g = (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value h (p.2 + p.1 • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h p.2) by rfl,
    regularizedTrace_derivative_scaling _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous hp p.2 (by omega)] at hunit
  have htp : 0 < |p.1| := abs_pos.mpr hp
  have hpow : |p.1| ^ (α - (n : ℝ)) * |p.1| ^ n = |p.1| ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add htp]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos htp n)).mp
  calc
    _ ≤ C * (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) := hunit
    _ = |p.1| ^ n * (C * (3 : ℝ) ^ α * ‖h‖ * |p.1| ^ (α - (n : ℝ))) := by
      rw [← hpow]
      ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierThree ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance smoothingFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_three_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 →
      let S := fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
      ‖fderiv ℝ S p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 1) ∧
      ‖fderiv ℝ (fderiv ℝ S) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 3) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_holder_derivative_bound m hα
  refine ⟨C, hC, ?_⟩
  intro h p hp
  dsimp only
  have h₁ := hb h p hp 1 (by omega) (by omega)
  have h₂ := hb h p hp 2 (by omega) (by omega)
  have h₃ := hb h p hp 3 (by omega) (by omega)
  simp only [norm_iteratedFDeriv_one, Nat.cast_one] at h₁
  rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₂
  rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
    show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₃
  exact ⟨h₁, by norm_num only [Nat.cast_add, Nat.cast_one] at h₂; exact h₂,
    by norm_num only [Nat.cast_add, Nat.cast_one] at h₃; exact h₃⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftData ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance dataFirstGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataFirstSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataSecondGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataSecondSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataThirdGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataThirdSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
theorem regularizedTrace_three_derivatives (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (p : (ℝ × (EuclideanSpace ℝ (Fin m)))) (hp : p.1 ≠ 0) :
    let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
    HasFDerivAt S (fderiv ℝ S p) p ∧
      HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) p) p ∧
      HasFDerivAt (fderiv ℝ (fderiv ℝ S)) (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p) p := by
  dsimp only
  have hs := contDiffAt_regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous p hp
  have hs1 := hs.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)
  have hs2 := hs1.fderiv_right (m := 1) (by norm_num)
  exact ⟨(hs.differentiableAt (by simp)).hasFDerivAt,
    (hs1.differentiableAt (by norm_num)).hasFDerivAt,
    (hs2.differentiableAt (by norm_num)).hasFDerivAt⟩
theorem exists_boundaryLiftRegularization (hα : 0 ≤ α) (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ a : BoundaryLiftRegularization (innerSL ℝ e) α,
      a.s = (fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) ∧
      a.b = (fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_three_derivative_bound m hα
  let L := normalRegularizationMap e
  let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
  let D := fun x ↦ precomposeJet L (fderiv ℝ S (L x))
  let DD := fun x ↦ precomposeSecondJet L (fderiv ℝ (fderiv ℝ S) (L x))
  let DDD := fun x ↦ precomposeThirdJet L (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (L x))
  have hL : ‖L‖ ≤ 1 := norm_normalRegularizationMap_le e he
  have hder (x : (EuclideanSpace ℝ (Fin m))) (hx : (innerSL ℝ e) x ≠ 0) :=
    regularizedTrace_three_derivatives h (L x) hx
  refine ⟨{
    s := fun x ↦ S (L x)
    b := fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)
    D := D
    DD := DD
    DDD := DDD
    M := ‖h‖
    H := ‖h‖
    C0 := ‖h‖
    C1 := C * ‖h‖
    C2 := C * ‖h‖
    C3 := C * ‖h‖
    nonneg_M := norm_nonneg h
    nonneg_H := norm_nonneg h
    nonneg_C0 := norm_nonneg h
    nonneg_C1 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C2 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C3 := mul_nonneg hC.le (norm_nonneg h)
    bounded := fun x ↦ norm_regularizedTrace_le h _ _
    holder := ?_
    error := fun x ↦ norm_regularizedTrace_sub_le hα h _ _
    deriv_s := ?_
    deriv_D := ?_
    deriv_DD := ?_
    bound_D := ?_
    bound_DD := ?_
    bound_DDD := ?_
  }, rfl, rfl⟩
  · intro x y
    have hp : ‖normalProjection e x - normalProjection e y‖ ≤ ‖x - y‖ := by
      change ‖normalProjectionMap e x - normalProjectionMap e y‖ ≤ _
      rw [← map_sub]
      exact norm_normalProjection_le e he (x - y)
    have hhb := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (normalProjection e x) (normalProjection e y)
    simp only [Real.norm_eq_abs, dist_eq_norm] at hhb
    exact hhb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hp hα) (norm_nonneg h))
  · intro x hx
    exact (hder x hx).1.comp x L.hasFDerivAt
  · intro x hx
    exact hasFDerivAt_precomposeFirstJet L (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S)) x
      (hder x hx).2.1
  · intro x hx
    exact hasFDerivAt_precomposeSecondJet L (fderiv ℝ (fderiv ℝ S))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ S))) x (hder x hx).2.2
  · intro x hx
    exact (norm_precomposeJet_apply L hL _).trans (hb h (L x) hx).1
  · intro x hx
    exact (norm_precomposeSecondJet_apply L hL _).trans (hb h (L x) hx).2.1
  · intro x hx
    exact (norm_precomposeThirdJet L hL _).trans (hb h (L x) hx).2.2
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftFirst ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def regularizedBoundaryLift {m : ℕ} (e : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (inner ℝ e x) ^ 2 / 2 * regularizedTrace h (inner ℝ e x) (normalProjection e x)
@[simp] theorem regularizedBoundaryLift_zero {m : ℕ}
    (e : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    regularizedBoundaryLift e h x = 0 := by
  simp [regularizedBoundaryLift, hx]
theorem regularizedBoundaryLift_quadratic {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0)
    (y : EuclideanSpace ℝ (Fin m)) :
    |regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y| ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
  have hi : |inner ℝ e y| ≤ ‖y - x‖ := by
    simpa only [inner_sub_right, hx, sub_zero, he, one_mul] using
      abs_real_inner_le_norm e (y - x)
  have hi2 : (inner ℝ e y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hi hi (abs_nonneg (inner ℝ e y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (inner ℝ e y)]
  change |(inner ℝ e y) ^ 2 / 2 * regularizedTrace _ _ _| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ ((inner ℝ e y) ^ 2 / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_left (norm_regularizedTrace_le h _ _)
        (div_nonneg (sq_nonneg _) (by norm_num))
    _ ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi2 (norm_nonneg h)]
theorem hasFDerivAt_regularizedBoundaryLift_boundary {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    HasFDerivAt (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := ‖h‖ / 2) (by norm_num)
  filter_upwards with y
  simpa only [regularizedBoundaryLift_zero e _ hx, sub_zero, zero_apply,
    Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    regularizedBoundaryLift_quadratic e he h hx y
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRaw ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance rawFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem boundaryLiftRegularization_value_eq (e : (EuclideanSpace ℝ (Fin m))) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (a : BoundaryLiftRegularization (innerSL ℝ e) α)
    (ha : a.s = fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) :
    a.value = regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) := by
  ext x
  simp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.value, regularizedBoundaryLift, ha]
  rfl
theorem contDiff_regularizedBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha]
  exact a.contDiff_value hℓ hα hαone
theorem exists_regularizedBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ C ≥ 0, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x -
        fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) y‖ ≤
        C * ‖x - y‖ ^ α := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  have hn : 0 ≤ a.holderConstant := by
    dsimp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.holderConstant]
    have h0 := a.nonneg_C0
    have h1 := a.nonneg_C1
    have h2 := a.nonneg_C2
    have h3 := a.nonneg_C3
    have hH := a.nonneg_H
    positivity
  refine ⟨a.holderConstant, hn, ?_⟩
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  exact a.second_holder hℓ hα hαone
theorem fderiv_fderiv_regularizedBoundaryLift_boundary (hα : 0 < α)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m)))
    (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  obtain ⟨a, ha, hb⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  change liftSecondJet (innerSL ℝ e) a.s a.D a.DD x = _
  rw [liftSecondJet_boundary _ _ _ _ hx]
  have hs := eq_boundary_of_scale_error (innerSL ℝ e) a.s a.b hα a.error hx
  rw [hs, hb]
  simp only [normalProjection, hx, zero_smul, sub_zero]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCompact ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance compactLiftFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
public def compactBoundaryLift (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) : ℝ :=
  radialCutoff R x * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) x
theorem contDiff_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (compactBoundaryLift e R h) :=
  ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top)).mul
    (contDiff_regularizedBoundaryLift hα hαone e he h)
theorem hasCompactSupport_compactBoundaryLift (e : (EuclideanSpace ℝ (Fin m))) {R : ℝ} (hR : 0 < R)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : HasCompactSupport (compactBoundaryLift e R h) :=
  (hasCompactSupport_radialCutoff hR).mul_right
theorem exists_compactBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x := by
  obtain ⟨C, hC, hh⟩ := exists_regularizedBoundaryLift_hessian_holder hα hαone e he h
  exact OAI.Analysis.PDE.Nonlinear.exists_cutoff_hessian_holder (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top)) (hasCompactSupport_radialCutoff hR)
    (contDiff_regularizedBoundaryLift hα hαone e he h) 0
    (r := 2 * R) (R := 2 * R + 1) (by linarith) (by linarith) hα.le hαone.le hC
    (fun x ↦ ⟨radialCutoff_nonneg R x, radialCutoff_le_one R x⟩)
    (by
      intro x hx
      apply radialCutoff_zero hR
      have := not_le.mp (show ¬ ‖x‖ ≤ 2 * R by simpa only [mem_closedBall, dist_zero_right] using hx)
      linarith)
    (fun x _ y _ ↦ hh x y)
theorem exists_globalC2Holder_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ W : GlobalC2Holder m α,
      ∀ x : (EuclideanSpace ℝ (Fin m)), OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨x, mem_univ x⟩ = compactBoundaryLift e R h x := by
  let f := compactBoundaryLift e R h
  have hf : ContDiff ℝ 2 f := contDiff_compactBoundaryLift hα hαone e he R h
  have hfc : HasCompactSupport f := hasCompactSupport_compactBoundaryLift e hR h
  obtain ⟨H, hH⟩ := exists_compactBoundaryLift_hessian_holder hα hαone e he hR h
  obtain ⟨M0, h0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨M1, h1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  have h2 (x : (EuclideanSpace ℝ (Fin m))) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖H‖ := by
    rw [← hH x]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le H x
  have hh (x y : (EuclideanSpace ℝ (Fin m))) : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖H‖ * dist x y ^ α := by
    rw [← hH x, ← hH y]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y
  exact ⟨OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ (Subset.rfl : (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ) hα.le f hf
    (fun x _ ↦ h0 x) (fun x _ ↦ h1 x) (fun x _ ↦ h2 x) (fun x _ y _ ↦ hh x y),
    fun _ ↦ rfl⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftEvaluation ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
theorem regularizedTrace_holder_add (h g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (h + g)) t z =
      regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z + regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y) + OAI.Analysis.Normed.Function.Holder.HolderMap.value g (z - t • y))) = _
  simp only [mul_add]
  exact integral_add (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous t z)
    (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous t z)
theorem regularizedTrace_holder_smul (c : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (c • h)) t z =
      c * regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (c * OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y))) = _
  simp only [mul_left_comm _ c]
  exact integral_const_mul c _
public def regularizedTraceEvaluation (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun h ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z
    map_add' := fun h g ↦ regularizedTrace_holder_add h g t z
    map_smul' := fun c h ↦ regularizedTrace_holder_smul c h t z
  } 1 (fun h ↦ by
    change ‖regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z‖ ≤ 1 * ‖h‖
    simpa only [one_mul, Real.norm_eq_abs] using norm_regularizedTrace_le h t z)
@[simp] theorem regularizedTraceEvaluation_apply (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    regularizedTraceEvaluation t z h = regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := rfl
public def compactBoundaryLiftEvaluation (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m))) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  (radialCutoff R x * (inner ℝ e x) ^ 2 / 2) •
    regularizedTraceEvaluation (inner ℝ e x) (normalProjection e x)
@[simp] theorem compactBoundaryLiftEvaluation_apply (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m)))
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    compactBoundaryLiftEvaluation e R x h = compactBoundaryLift e R h x := by
  simp only [compactBoundaryLiftEvaluation, smul_apply, smul_eq_mul,
    regularizedTraceEvaluation_apply, compactBoundaryLift, regularizedBoundaryLift]
  ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBounded ===
section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local instance boundedLiftOpen : Fact (IsOpen (univ : Set (EuclideanSpace ℝ (Fin m)))) := ⟨isOpen_univ⟩
public def globalC2Evaluation (x : (EuclideanSpace ℝ (Fin m))) : GlobalC2Holder m α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun W ↦ OAI.Analysis.Normed.Function.Holder.fullValue W x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  } 1 (fun W ↦ by
    change ‖OAI.Analysis.Normed.Function.Holder.fullValue W x‖ ≤ 1 * ‖W‖
    simpa only [one_mul] using OAI.Analysis.Normed.Function.Holder.fullValue_norm_le W x)
@[simp] theorem globalC2Evaluation_apply (x : (EuclideanSpace ℝ (Fin m))) (W : GlobalC2Holder m α) :
    globalC2Evaluation x W = OAI.Analysis.Normed.Function.Holder.fullValue W x := rfl
theorem globalC2_ext {W V : GlobalC2Holder m α}
    (h : ∀ x, OAI.Analysis.Normed.Function.Holder.fullValue W x = OAI.Analysis.Normed.Function.Holder.fullValue V x) : W = V := by
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective (by simp)
  apply BoundedContinuousFunction.ext
  intro x
  exact h x
public def boundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : GlobalC2Holder m α :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose
theorem boundaryLift_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose_spec x
public def boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →ₗ[ℝ] GlobalC2Holder m α where
  toFun := boundaryLift hα hαone e he hR
  map_add' := by
    intro h g
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (h + g)) x =
      OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x + OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR g) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_add]
  map_smul' := by
    intro c h
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (c • h)) x =
      c • OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_smul]
theorem continuous_boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) :
    Continuous (boundaryLiftLinear hα hαone e he hR) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u h W hu hW
  apply globalC2_ext
  intro x
  have ha := ((globalC2Evaluation (α := α) x).continuous.tendsto W).comp hW
  have hb := ((compactBoundaryLiftEvaluation (α := α) e R x).continuous.tendsto h).comp hu
  have heq : (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n))) =
      (fun n ↦ compactBoundaryLiftEvaluation e R x (u n)) := by
    funext n
    simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply]
    exact boundaryLift_value hα hαone e he hR (u n) x
  change Tendsto (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n)))
    atTop (𝓝 (globalC2Evaluation x W)) at ha
  rw [heq] at ha
  have hv := tendsto_nhds_unique ha hb
  simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply] at hv
  exact hv.trans (boundaryLift_value hα hαone e he hR h x).symm
public def boundaryLiftCLM (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] GlobalC2Holder m α :=
  ⟨boundaryLiftLinear hα hαone e he hR, continuous_boundaryLiftLinear hα hαone e he hR⟩
theorem boundaryLiftCLM_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLiftCLM hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  boundaryLift_value hα hαone e he hR h x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftJets ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance jetsFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem compactBoundaryLift_zero (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) : compactBoundaryLift e R h x = 0 := by
  simp only [compactBoundaryLift, regularizedBoundaryLift_zero e _ hx, mul_zero]
theorem fderiv_compactBoundaryLift_zero (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (compactBoundaryLift e R h) x = 0 := by
  have hf := hasFDerivAt_regularizedBoundaryLift_boundary e he h hx
  have hp := ((contDiff_radialCutoff R).differentiable (by simp) x).hasFDerivAt.mul hf
  change fderiv ℝ (radialCutoff R * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) x = 0
  simpa only [regularizedBoundaryLift_zero e _ hx, zero_smul, smul_zero, add_zero] using hp.fderiv
theorem hessian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      (radialCutoff R x * OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  have hf := (hasFDerivAt_regularizedBoundaryLift_boundary e he h hx).fderiv
  have hh := OAI.Analysis.PDE.Nonlinear.cutoff_hessian (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top))
    (contDiff_regularizedBoundaryLift hα hαone e he h) x
  change fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff R y *
    regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y)) x = _
  rw [hh, fderiv_fderiv_regularizedBoundaryLift_boundary hα e he h x hx]
  ext v w
  simp [OAI.Analysis.PDE.Nonlinear.cutoffCommutator, regularizedBoundaryLift_zero e _ hx, hf,
    smul_eq_mul, mul_assoc]
theorem hessian_compactBoundaryLift_supported_boundary (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  rw [hessian_compactBoundaryLift_boundary hα hαone e he R h x hx]
  by_cases hxr : ‖x‖ ≤ R
  · rw [radialCutoff_one hR hxr, one_mul]
  · rw [hs x (lt_of_not_ge hxr), mul_zero]
theorem laplacian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (k : Fin m) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : (EuclideanSpace ℝ (Fin m))) (hx : x k = 0) :
    laplacian (compactBoundaryLift (EuclideanSpace.single k 1) R h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x := by
  have hinner : inner ℝ (EuclideanSpace.single k 1) x = 0 := by
    simpa [EuclideanSpace.inner_single_left] using hx
  rw [laplacian_eq_normal_boundary k _
    (contDiff_compactBoundaryLift hα hαone _ (by simp) R h)
    (fun y hy ↦ compactBoundaryLift_zero _ R h y (by simpa [EuclideanSpace.inner_single_left] using hy)) x hx]
  rw [hessian_compactBoundaryLift_supported_boundary hα hαone _ (by simp) hR h hs x hinner]
  simp [ContinuousLinearMap.smulRight_apply]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.Lift ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local instance liftFinalFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_boundary_jet_lift (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : GlobalC2Holder m α,
        ‖W‖ ≤ C * ‖h‖ ∧ HasCompactSupport (OAI.Analysis.Normed.Function.Holder.fullValue W) ∧
        (∀ x, 2 * R ≤ ‖x‖ → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W) x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W)) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x, x k = 0 → laplacian (OAI.Analysis.Normed.Function.Holder.fullValue W) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) := by
  let e : (EuclideanSpace ℝ (Fin m)) := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := boundaryLiftCLM hα hαone e he hR
  refine ⟨‖T‖ + 1, by positivity, ?_⟩
  intro h hs
  have hvalue : OAI.Analysis.Normed.Function.Holder.fullValue (T h) = compactBoundaryLift e R h := by
    funext x
    exact boundaryLiftCLM_value hα hαone e he hR h x
  refine ⟨T h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · rw [hvalue]
    exact hasCompactSupport_compactBoundaryLift e hR h
  · intro x hx
    rw [hvalue]
    simp only [compactBoundaryLift, radialCutoff_zero hR hx, zero_mul]
  · intro x hx
    rw [hvalue]
    exact compactBoundaryLift_zero e R h x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue]
    exact fderiv_compactBoundaryLift_zero e he R h x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue, hessian_compactBoundaryLift_supported_boundary hα hαone e he hR h hs x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)]
    simp [e, ContinuousLinearMap.smulRight_apply]
  · intro x hx
    rw [hvalue]
    exact laplacian_compactBoundaryLift_boundary hα hαone k hR h hs x hx
theorem exists_boundary_jet_lift_function (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : (EuclideanSpace ℝ (Fin m)) → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  obtain ⟨C, hC, hlift⟩ := exists_boundary_jet_lift k hα hαone hR
  refine ⟨C, hC, ?_⟩
  intro h hs
  obtain ⟨W, hnorm, hc, _, hzero, hfirst, _, hlap⟩ := hlift h hs
  refine ⟨OAI.Analysis.Normed.Function.Holder.fullValue W, OAI.Analysis.Normed.Function.Holder.contDiff_fullValue W, hc, hzero, hfirst, hlap, ?_⟩
  intro x y
  exact (OAI.Analysis.Normed.Function.Holder.fullValue_second_holder W x y).trans (by
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (norm_nonneg _) _))
theorem exists_boundary_jet_lift_uniform (m : ℕ) {α R : ℝ}
    (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (k : Fin m) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α),
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : EuclideanSpace ℝ (Fin m) → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  choose c hc hlift using (fun k : Fin m ↦ exists_boundary_jet_lift_function k hα hαone hR)
  have hsum : 0 ≤ ∑ k, c k := Finset.sum_nonneg (fun k _ ↦ (hc k).le)
  refine ⟨(∑ k, c k) + 1, by linarith, ?_⟩
  intro k h hs
  obtain ⟨W, hw, hwc, hz, hf, hl, hholder⟩ := hlift k h hs
  refine ⟨W, hw, hwc, hz, hf, hl, ?_⟩
  have hck : c k ≤ (∑ j, c j) + 1 := by
    have hle := Finset.single_le_sum (f := c) (fun j _ ↦ (hc j).le) (Finset.mem_univ k)
    linarith
  intro x y
  exact (hholder x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hck (norm_nonneg h)) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenExtension ===
section
noncomputable section
open Set InnerProductSpace
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalFold (e x : E) : E := if 0 ≤ inner ℝ e x then x else normalReflection e x
omit [FiniteDimensional ℝ E] in
theorem normalFold_nonneg (e x : E) (he : ‖e‖ = 1) : 0 ≤ inner ℝ e (normalFold e x) := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [normalFold, hx]
  · simp only [normalFold, if_neg hx, inner_normalReflection e x he]
    linarith
omit [FiniteDimensional ℝ E] in
theorem norm_normalFold (e x : E) : ‖normalFold e x‖ = ‖x‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> simp [normalFold, hx]
omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalReflection_le (e x y : E) (he : ‖e‖ = 1)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    ‖x - normalReflection e y‖ ≤ ‖x - y‖ := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have heq : ‖x - normalReflection e y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * inner ℝ e x * inner ℝ e y := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, normalReflection_apply e y he]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm x e, real_inner_comm y e]
    ring
  have hp := mul_nonpos_of_nonneg_of_nonpos hx hy
  nlinarith [norm_nonneg (x - normalReflection e y), norm_nonneg (x - y)]
omit [FiniteDimensional ℝ E] in
theorem normalFold_norm_sub_le (e x y : E) (he : ‖e‖ = 1) :
    ‖normalFold e x - normalFold e y‖ ≤ ‖x - y‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp [normalFold, hx, hy]
  · simpa only [normalFold, if_pos hx, if_neg hy] using
      norm_sub_normalReflection_le e x y he hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [normalFold, if_neg hx, if_pos hy, norm_sub_rev] using
      norm_sub_normalReflection_le e y x he hy (le_of_lt (lt_of_not_ge hx))
  · simp only [normalFold, if_neg hx, if_neg hy, ← map_sub, (normalReflection e).norm_map, le_refl]
omit [FiniteDimensional ℝ E] in
theorem normalFold_lipschitz (e : E) (he : ‖e‖ = 1) : LipschitzWith 1 (normalFold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using normalFold_norm_sub_le e x y he
omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |f (normalFold e x) - f (normalFold e y)| ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenHolder ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_norm_le (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    ‖f (normalFold e x)‖ ≤ H * (2 * R + 1) ^ α := by
  by_cases hx : R < ‖x‖
  · rw [hs _ (by simpa only [norm_normalFold] using hx), norm_zero]
    positivity
  have hxR : ‖normalFold e x‖ ≤ R := by simpa only [norm_normalFold] using le_of_not_gt hx
  let z := (R + 1) • e
  have hnz : ‖z‖ = R + 1 := by
    simp only [z, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  have hz : 0 ≤ inner ℝ e z := by
    simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  have hzero : f z = 0 := hs z (by rw [hnz]; linarith)
  have hd : ‖normalFold e x - z‖ ≤ 2 * R + 1 :=
    (norm_sub_le _ _).trans (by rw [hnz]; linarith)
  have h := hh _ (normalFold_nonneg e x he) z hz
  rw [hzero, sub_zero, ← Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hα) hH)
omit [FiniteDimensional ℝ E] in
theorem exists_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    (hf : Continuous f) {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = f x) ∧
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = 0) ∧
      ‖F‖ ≤ (1 + (2 * R + 1) ^ α) * H := by
  let U := H * (2 * R + 1) ^ α
  have hU : 0 ≤ U := mul_nonneg hH (Real.rpow_nonneg (by linarith) _)
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ U :=
    evenNormalExtension_norm_le e he f hR hα hH hs hh
  let V : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) U hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs,
      dist_eq_norm] using evenNormalExtension_holder e he f hα hH hh x y
  let F := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, if_pos hx]
  · intro x hx
    change f (normalFold e x) = 0
    exact hs _ (by simpa only [norm_normalFold] using hx)
  · have hnV : ‖V‖ ≤ U :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hU hsup
    calc
      ‖F‖ ≤ max ‖V‖ H := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV
      _ ≤ max U H := max_le_max hnV le_rfl
      _ ≤ U + H := max_le (le_add_of_nonneg_right hH) (le_add_of_nonneg_left hU)
      _ = (1 + (2 * R + 1) ^ α) * H := by dsimp [U]; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SchauderLift ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem laplacian_holder_of_hessian_holder {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α H : ℝ}
    (x y : EuclideanSpace ℝ (Fin m))
    (hh : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) :
    |laplacian u x - laplacian u y| ≤ (m : ℝ) * H * ‖x - y‖ ^ α := by
  simp only [laplacian_coordinate, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, H * ‖x - y‖ ^ α := by
      apply Finset.sum_le_sum
      intro i _
      exact (euclidean_bilinear_entry_le_norm
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i i).trans hh
    _ = _ := by simp; ring
theorem halfspace_schauder_from_lift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u W : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 W → HasCompactSupport u → HasCompactSupport W →
      (∀ x, x k = 0 → u x = 0) → (∀ x, x k = 0 → W x = 0) →
      (∀ x, x k = 0 → laplacian W x = laplacian u x) →
      ∀ H L, 0 ≤ H → 0 ≤ L →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ L * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (C * (H + m * L) + L) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := halfspace_schauder_zero_trace_forcing hm k hα hα1
  refine ⟨C, hC, ?_⟩
  intro u W hu hW huc hWc hzero hWzero hmatch H L hH hL hHolder hWHolder x hx y hy
  let v := fun z => u z - W z
  have hv : ContDiff ℝ 2 v := hu.sub hW
  have hvc : HasCompactSupport v := huc.sub hWc
  have hlap (z) : laplacian v z = laplacian u z - laplacian W z :=
    hu.contDiffAt.laplacian_sub hW.contDiffAt
  have hz (z) (hz' : z k = 0) : v z = 0 := by simp [v, hzero z hz', hWzero z hz']
  have hlz (z) (hz' : z k = 0) : laplacian v z = 0 := by rw [hlap, hmatch z hz', sub_self]
  have hforce (a) (ha : 0 ≤ a k) (b) (hb' : 0 ≤ b k) :
      |laplacian v a - laplacian v b| ≤ (H + m * L) * ‖a - b‖ ^ α := by
    rw [hlap, hlap]
    calc
      _ = |(laplacian u a - laplacian u b) - (laplacian W a - laplacian W b)| := by congr 1; ring
      _ ≤ |laplacian u a - laplacian u b| + |laplacian W a - laplacian W b| := abs_sub _ _
      _ ≤ H * ‖a - b‖ ^ α + (m : ℝ) * L * ‖a - b‖ ^ α :=
        add_le_add (hHolder a ha b hb') (laplacian_holder_of_hessian_holder W a b (hWHolder a ha b hb'))
      _ = _ := by ring
  have hvHolder := hb v hv hvc hz hlz (H + m * L) (by positivity) hforce x hx y hy
  have heq : fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y =
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) +
      (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) := by
    rw [second_fderiv_sub u W hu hW, second_fderiv_sub u W hu hW]
    abel
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ := by
      simpa only using! norm_add_le
        (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
        (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y)
    _ ≤ C * (H + m * L) * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α :=
      add_le_add hvHolder (hWHolder x hx y hy)
    _ = _ := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Poisson ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
theorem laplacian_zero_outside_support {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (hx : x ∉ tsupport u) :
    laplacian u x = 0 := by
  simp only [laplacian_coordinate, hessian_zero_outside_support u x hx,
    zero_apply, Finset.sum_const_zero]
theorem halfspace_poisson_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → tsupport u ⊆ closedBall 0 R →
      (∀ x, x k = 0 → u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * H * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hbase⟩ := halfspace_schauder_from_lift hm k hα hα1
  obtain ⟨C₁, hC₁, hlift⟩ := exists_boundary_jet_lift_function k hα hα1 hR
  let B := C₁ * (1 + (2 * R + 1) ^ α)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C₀ * (1 + m * B) + B, by positivity, ?_⟩
  intro u hu hs hz H hH hh
  have huc : HasCompactSupport u :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset (isClosed_tsupport u) hs
  have hsLap (x) (hx : R < ‖x‖) : laplacian u x = 0 := by
    apply laplacian_zero_outside_support u x
    intro hxs
    have : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs hxs
    linarith
  obtain ⟨F, hF, hFs, hFn⟩ := exists_halfspace_holder_extension
    (EuclideanSpace.single k 1) (by simp) (laplacian u)
    (continuous_laplacian_of_two u hu) hR.le hα.le hH hsLap (by
      intro x hx y hy
      exact hh x (by simpa [EuclideanSpace.inner_single_left] using hx)
        y (by simpa [EuclideanSpace.inner_single_left] using hy))
  obtain ⟨W, hW, hWc, hWz, _, hWlap, hWh⟩ := hlift F hFs
  have hbound : C₁ * ‖F‖ ≤ B * H := by
    exact (mul_le_mul_of_nonneg_left hFn hC₁.le).trans_eq (by dsimp [B]; ring)
  have hWmatch (x) (hx : x k = 0) : laplacian W x = laplacian u x := by
    rw [hWlap x hx]
    exact hF x (by simp [EuclideanSpace.inner_single_left, hx])
  have hWH (x) (_hx : 0 ≤ x k) (y) (_hy : 0 ≤ y k) :
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ (B * H) * ‖x-y‖ ^ α :=
    (hWh x y).trans (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg _) _))
  intro x hx y hy
  have hb := hbase u W hu hW huc hWc hz hWz hWmatch H (B * H) hH (by positivity)
    hh hWH x hx y hy
  exact hb.trans_eq (by ring)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.CutoffSchauder ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem halfspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  obtain ⟨P, hP, hPoisson⟩ := halfspace_poisson_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  exact halfspace_cutoff_estimate_of_poisson k hα.le hα1.le hR.le hP.le χ hχ hχc hχR
    (fun v hv hs hz => hPoisson v (hv.of_le (by norm_num)) hs hz)
    B hsmall u hu hz F U V hU hV heq
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.HolderExtension ===
section
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
theorem normalFold_holder (e : E) (he : ‖e‖ = 1) (f : E → F)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) (x y : E) :
    ‖f (normalFold e x) - f (normalFold e y)‖ ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)
omit [FiniteDimensional ℝ E] in
theorem exists_bounded_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → F)
    (hf : Continuous f) {α H M : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ inner ℝ e x → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧
      ‖A‖ ≤ max M H := by
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ M := fun x => hbound _ (normalFold_nonneg e x he)
  let V : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) M hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, dist_eq_norm]
      using normalFold_holder e he f hα hH hh x y
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, if_pos hx]
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV).trans
      (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM hsup) le_rfl)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceJetExtension ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance jetExtensionFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetExtensionFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_coordinate_halfspace_holder_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin m) (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : Continuous f) {H M : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ x k → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖f x - f y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) F α,
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧ ‖A‖ ≤ max M H := by
  have hn : ‖(EuclideanSpace.single k 1 : (EuclideanSpace ℝ (Fin m)))‖ = 1 := by simp
  obtain ⟨A, hA, hnorm⟩ := exists_bounded_halfspace_holder_extension
    (EuclideanSpace.single k 1) hn f hf hα hH hM
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hbound)
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hh)
  refine ⟨A, ?_, hnorm⟩
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hA
theorem halfspace_lower_jet_holder_extensions (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε * H + B * M ∧ ‖V‖ ≤ ε * H + B * M := by
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B₀ + 1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hgrad, hvalue, hfirst⟩ := hinterp u hu huc H M hH hM hbound hh
  let D := ε * H + B₀ * M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨U, hU, hUn⟩ := exists_coordinate_halfspace_holder_extension k u hu.continuous
    hα.le hD hM (by simpa only [Real.norm_eq_abs] using hbound)
    (by simpa only [Real.norm_eq_abs] using hvalue)
  obtain ⟨V, hV, hVn⟩ := exists_coordinate_halfspace_holder_extension k (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)) hα.le hD hD hgrad hfirst
  have hDle : D ≤ ε * H + (B₀ + 1) * M := by dsimp [D]; nlinarith
  have hMle : M ≤ ε * H + (B₀ + 1) * M := by
    nlinarith [mul_nonneg hε.le hH, mul_nonneg hB₀.le hM]
  exact ⟨U, V, hU, hV, hUn.trans (max_le hMle hDle),
    hVn.trans (by simpa only [max_self] using hDle)⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.CutoffInterpolation ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance cutoffInterpFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance cutoffInterpFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance cutoffInterpMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance cutoffInterpMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, hB, hext⟩ := halfspace_lower_jet_holder_extensions k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.LocalCutoffSchauder ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance localCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance localCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := halfspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc hz F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  intro x hx y hy
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp
  rw [hscale] at hmul
  exact (hloc x hx y hy).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))
theorem nested_cutoff_germ {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    {x : (EuclideanSpace ℝ (Fin m))} (hx : χ x ≠ 0) : (fun y => η y * u y) =ᶠ[𝓝 x] u := by
  have hx' : x ∈ tsupport χ := subset_closure hx
  filter_upwards [hη x hx'] with y hy
  simp only [hy, one_mul]
theorem nested_cutoff_product {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) :
    (fun x => χ x * (η x * u x)) = (fun x => χ x * u x) := by
  funext x
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [(nested_cutoff_germ hη hx).eq_of_nhds]
theorem nested_cutoff_operator {χ η u : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    (A : (EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ) {x : (EuclideanSpace ℝ (Fin m))} (hx : χ x ≠ 0) :
    nondivergenceOperator A (fun y => η y * u y) x = nondivergenceOperator A u x := by
  have h := ((nested_cutoff_germ (u := u) hη hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [nondivergenceOperator, h]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Nested ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance interiorNestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance interiorNestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem fullspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := fullspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu F H M hH hM hbound hh heq
  have hwbound : ∀ x, |η x * u x| ≤ M := by
    intro x
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x) (hbound x (subset_closure hn))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Unnormalize ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem fullspace_hessian_holder_of_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m))
    {s α H N : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)),
      ∀ y ∈ ball x₀ (s / (N + 1)),
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) _ (hinv y hy))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.AffineDrift ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
public def affineDriftHolder (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap E E α :=
  c • OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)
@[simp] theorem affineDriftHolder_value (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x =
      c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := rfl
theorem norm_affineDriftHolder_le (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) :
    ‖affineDriftHolder hα b x₀ T c‖ ≤
      |c| * ‖T.symm.toContinuousLinearMap‖ *
        (1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖ := by
  change ‖c • OAI.Analysis.Normed.Function.Holder.HolderMap.map T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ‖holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ _) (abs_nonneg _)
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ((1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖)) := by
      gcongr
      exact OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα b x₀ T.toContinuousLinearMap
    _ = _ := by ring
theorem affineDriftHolder_derivative (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    fderiv ℝ (fun y => u (x₀ + T y)) x
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x) =
      c * fderiv ℝ u (x₀ + T x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := by
  rw [affineDriftHolder_value]
  have hd : fderiv ℝ (fun y => u (x₀ + T y)) x =
      (fderiv ℝ u (x₀ + T x)).comp T.toContinuousLinearMap :=
    OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u hu x₀ x T.toContinuousLinearMap
  rw [hd]
  change fderiv ℝ u (x₀ + T x) (T (c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)))) = _
  simp only [map_smul, T.apply_symm_apply, smul_eq_mul]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.AffineBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_scaled_affine_forcing_le {α r N : ℝ} (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrone : r ≤ 1) (_ : 0 ≤ N)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x₀ : E) (T : E →L[ℝ] E) (hT : ‖T‖ ≤ N) :
    ‖(r^2) • holderLinearAffinePullback hα F x₀ T‖ ≤ (1 + N^α) * ‖F‖ := by
  have hpull := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα F x₀ T
  have hr2 : |r^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((1 + N^α) * ‖F‖) := by
      apply mul_le_mul hr2 _ (norm_nonneg _) (by positivity)
      exact hpull.trans (by gcongr)
    _ = _ := one_mul _
theorem norm_scaled_affine_drift_le {α r N J Nb : ℝ} (hα : 0 ≤ α)
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (_ : 0 ≤ Nb)
    (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α) (hb : ‖b‖ ≤ Nb) (x₀ : E) (T : E ≃L[ℝ] E)
    (hT : ‖T.toContinuousLinearMap‖ ≤ N) (hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J) :
    ‖affineDriftHolder hα b x₀ T (r^2)‖ ≤ r^2 * J * (1 + N^α) * Nb := by
  apply (norm_affineDriftHolder_le hα b x₀ T (r^2)).trans
  rw [abs_of_nonneg (sq_nonneg r)]
  gcongr
theorem schauder_pullback_constant_bound {K Q D ε H M F F' : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hF : 0 ≤ F) (hF' : F' ≤ Q*F) :
    K * ((ε/(K+1))*H + D*(F'+M)) ≤ ε*H + ((K+1)*D*(Q+1))*(F+M) := by
  have hKe : K * (ε/(K+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hforcing : K*D*(F'+M) ≤ ((K+1)*D*(Q+1))*(F+M) := by
    calc
      _ ≤ K*D*(Q*F+M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (K+1)*D*(Q*F+M) := by gcongr; linarith
      _ ≤ (K+1)*D*((Q+1)*(F+M)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hKe hH]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.LocalJet ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem uniform_interior_local_jet_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧
      r < ρ / (2 * Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
        (∀ x, ∀ y,
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ,
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ,
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds (by
      simpa only [mem_ball, dist_zero_right] using (show ‖x‖ < (1/2 : ℝ) by linarith))
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  obtain ⟨P, hP, hlocal⟩ := fullspace_nested_cutoff_schauder hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  let ρ' := min 1 (ρ / (2 * Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear₂ : r < ρ / (2 * Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrnear₂.trans_le
    (div_le_div_of_nonneg_left hρ.le (by positivity) (by nlinarith [Real.sqrt_nonneg Λ]))
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨r, hr, hrone, hrnear, hrnear₂, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR (‖I‖ + 1) ε' (by positivity) hε'
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_fullspace_local_lower_jets k hα hα1.le hJ hε
  let D := (K + 1) * D₀ * (Q + 1) + D₁
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, d.norm_L, d.norm_inv, ?_⟩
  intro u hu F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  have hb := hestimate d.B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using d.small_B)
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) η hη hηc hηone
    (fun x => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    v hv
    F' H M hH hM (by
      intro x hx
      have hxR : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hηR hx
      exact hbound _ (hnear x hxR)) hh (by
      intro x hn
      have hxR : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval,
        heq _ (hnear x hxR)])
  have hsmall : ∀ x ∈ ball 0 (1/8), ∀ y ∈ ball 0 (1/8),
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    intro x hx y hy
    have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
    have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
    have hbxy := hb x y
    rw [hessian_radialCutoff_mul_eq v (by norm_num) x hxnorm,
      hessian_radialCutoff_mul_eq v (by norm_num) y hynorm] at hbxy
    simpa only [v, hT] using hbxy
  have hback := fullspace_hessian_holder_of_affine u (hu.of_le (by norm_num)) T x₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv hsmall
  have houterbound : ∀ z, |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z
    by_cases hz : z ∈ tsupport η
    · have hzR : ‖z‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hηR hz
      have hvb := hbound _ (hnear z hzR)
      rw [hT, abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 := by
        exact image_eq_zero_of_notMem_tsupport hz
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTinv x₀ u (hu.of_le (by norm_num)) H M hH hM houterbound
    (by simpa only [hT] using hh)
  constructor
  · intro x hx
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) := by
      apply (ball_subset_ball ?_) hx
      dsimp only [δ]
      gcongr
      norm_num
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx'
    have hmore : D₁ * M ≤ D * (‖F‖ + M) := by
      have hDlower : D₁ ≤ D := by
        have hbase : 0 ≤ (K + 1) * D₀ * (Q + 1) := by positivity
        dsimp only [D]
        linarith
      exact (mul_le_mul_of_nonneg_right hDlower hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  intro x hx y hy
  apply (hback x hx y hy).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  apply (schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn).trans
  dsimp only [D]
  nlinarith [norm_nonneg F]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InteriorPointwise ===
section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance interiorPointwiseFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem interior_pointwise_schauder (hm : 3 ≤ m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} {hΩK : Ω ⊆ K} {α ell Λ N ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell)
    (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hρ : 0 < ρ)
    (x₀ : (EuclideanSpace ℝ (Fin m))) (hball : closedBall x₀ ρ ⊆ K) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)),
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ‖A x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K, ‖A x-A y‖ ≤ N*‖x-y‖^α) →
      (∀ z, ell*‖z‖^2 ≤ inner ℝ z (A x₀ z)) →
      (∀ z, inner ℝ z (A x₀ z) ≤ Λ*‖z‖^2) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → ∀ F : (EuclideanSpace ℝ (Fin m)) → ℝ,
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ B M, 0 ≤ B → 0 ≤ M →
      (∀ x ∈ K, ‖u x‖ ≤ M) →
      (∀ x ∈ K, ‖F x‖ ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, ‖F x-F y‖ ≤ B*‖x-y‖^α) →
      (∀ x ∈ K, OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = F x) →
      (∀ x ∈ closedBall x₀ δ,
        ‖u x‖ ≤ ε*‖U‖+D*(B+M) ∧
        ‖fderiv ℝ u x‖ ≤ ε*‖U‖+D*(B+M) ∧
        ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*‖U‖+D*(B+M)) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε*‖U‖+D*(B+M))*‖x-y‖^α) := by
  let k : Fin m := ⟨0, by omega⟩
  obtain ⟨C, hC, hcut⟩ := exists_uniform_interior_normalized_cutoff_hessian_bound
    (hΩK := hΩK) hα.le hα1.le (Real.sqrt_nonneg Λ)
  obtain ⟨r, hr, hrone, hrnear, hrnear₂, δ, hδ, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_interior_local_jet_schauder hm k hα hα1 hell hΛ hN hρ
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro ε hε
  let ε' := ε/(C+1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε' hε'
  let D := D₀+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAs hAn hAh hlower hupper u hu F U hU₀ hU₁ hU₂ B M hB hM hub hFn hFh heq
  have h₀K : x₀ ∈ K := hball (mem_closedBall_self hρ.le)
  obtain ⟨A', hA', hA'n⟩ := exists_closedBall_matrix_field x₀ hρ.le hα hN A
    (fun x hx => hAn x (hball hx))
    (fun x hx y hy => hAh x (hball hx) y (hball hy))
  have hpd : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' x₀).PosDef := by
    rw [hA' x₀ (mem_closedBall_self hρ.le)]
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ (hAs _ h₀K)
    intro z hz
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hell (sq_pos_of_pos (norm_pos_iff.mpr hz))) (hlower z)
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' x₀) = A x₀ := by
    rw [hA' x₀ (mem_closedBall_self hρ.le)]
    exact OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ (hAs _ h₀K)
  obtain ⟨L, hL, hLi, hLestimate⟩ := hestimate A' hA'n x₀ hpd
    (by simpa only [hclm] using hlower) (by simpa only [hclm] using hupper)
  obtain ⟨F', hF', hF'n⟩ := exists_closedBall_holder_field x₀ hρ.le hα hB F
    (fun x hx => hFn x (hball hx))
    (fun x hx y hy => hFh x (hball hx) y (hball hy))
  have hscale : 2*r*Real.sqrt Λ < ρ := by
    have hh := (lt_div_iff₀ (by positivity)).mp hrnear₂
    nlinarith
  have himage : MapsTo (fun z => x₀+L (r • z)) (closedBall 0 2) K :=
    (normalized_affine_mapsTo_ball L.toContinuousLinearMap x₀ hr.le
      (Real.sqrt_nonneg Λ) hL hscale).mono_right (ball_subset_closedBall.trans hball)
  have houter := (hcut L.toContinuousLinearMap x₀ r hL hr hrone himage
    u (hu.of_le (by norm_num)) U hU₀ hU₁ hU₂).2
  have hactual (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball x₀ ρ) :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    have hxclosed := ball_subset_closedBall hx
    have hxK := hball hxclosed
    rw [hF' x hxclosed]
    have hm : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') u x =
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun y => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A y)) u x := by
      apply OAI.Analysis.PDE.Schauder.nondivergenceOperator_congr_at
      exact hA' x hxclosed
    rw [hm, ← OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator A u (hu.of_le (by norm_num)) x (hAs _ hxK)]
    exact heq x hxK
  obtain ⟨hjets, hholder⟩ := hLestimate u hu F' (C*‖U‖) M (by positivity) hM
    (fun x hx => by simpa only [Real.norm_eq_abs] using hub x (hball (ball_subset_closedBall hx)))
    hactual houter
  have hbudget : ε'*(C*‖U‖)+D₀*(‖F'‖+M) ≤ ε*‖U‖+D*(B+M) := by
    have hs : ε'*C ≤ ε := by
      dsimp only [ε']
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have herr := mul_le_mul_of_nonneg_right hs (norm_nonneg U)
    have hforce : D₀*(‖F'‖+M) ≤ D*(B+M) := by
      have hD₀D : D₀ ≤ D := by dsimp only [D]; linarith
      exact mul_le_mul hD₀D (by linarith) (by positivity) hD.le
    nlinarith
  have hvalue : M ≤ ε*‖U‖+D*(B+M) := by
    have hD1 : 1 ≤ D := by dsimp only [D]; linarith
    have hb := mul_le_mul_of_nonneg_right hD1 (add_nonneg hB hM)
    nlinarith [mul_nonneg hε.le (norm_nonneg U)]
  have hsmall (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ closedBall x₀ (δ/2)) : x ∈ ball x₀ δ :=
    lt_of_le_of_lt hx (half_lt_self hδ)
  constructor
  · intro x hx
    obtain ⟨h₀,h₁,h₂⟩ := hjets x (hsmall x hx)
    exact ⟨(by simpa only [Real.norm_eq_abs] using h₀.trans hvalue), h₁.trans hbudget, h₂.trans hbudget⟩
  · intro x hx y hy
    exact (hholder x (hsmall x hx) y (hsmall y hy)).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.Divergence ===
section
open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Elliptic
public def mooreRealMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n A)
theorem mooreRealMatrix_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (mooreRealMatrix A).IsSymm :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm OAI.Analysis.Calculus.Quaternion.fourSlots _ (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n A)
theorem mooreRealMatrix_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) =
      inner ℝ v (detRealOperator A v) := by
  rw [detRealOperator_symbol]
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n A) p q * (v p * v q)) = _
  rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic, ← OAI.LinearAlgebra.Moore.realTrace_mul_outer,
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n A _ (OAI.Analysis.Calculus.Quaternion.outer_isHermitian _)]
theorem mooreRealMatrix_elliptic_bounds {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef)
    {a B lam L : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hdet : a ≤ OAI.LinearAlgebra.Moore.mooreDet n A ∧ OAI.LinearAlgebra.Moore.mooreDet n A ≤ B)
    (hell : ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ L * ‖v‖ ^ 2)
    (v : CoordinateSpace n 4) :
    (a * lam) * ‖v‖ ^ 2 ≤ (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) ∧
      (∑ p, ∑ q, mooreRealMatrix A p q * (v p * v q)) ≤ (B * L) * ‖v‖ ^ 2 := by
  rw [mooreRealMatrix_quadratic]
  exact detRealOperator_elliptic_bounds A hA ha hlam hL hdet hell v
theorem mooreRealMatrix_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {w : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hw : ContDiffAt ℝ 2 w x) :
    indexedNondivergenceOperator (fun y ↦ mooreRealMatrix (A y)) w x =
      mooreLinearization A w x := by
  change (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n (A x)) p q *
    realHessian w x p q) = _
  rw [← OAI.Analysis.PDE.Green.realTrace_hessianMap _ OAI.Analysis.Calculus.Quaternion.fourSlots _ (realHessian_isSymm hw)]
  exact OAI.LinearAlgebra.Moore.mooreCofactor_pairing n (A x) _ (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hw)
theorem mooreRealMatrix_divergence {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (x : CoordinateSpace n 4) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  have hA : ContDiff ℝ 1 (fun y ↦ OAI.LinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hψ)
  change (∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots
    (OAI.LinearAlgebra.Moore.mooreCofactor n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) p q) x (coordinateVector p)) = 0
  simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient OAI.Analysis.Calculus.Quaternion.fourSlots _ _ (hA.differentiable one_ne_zero x)]
  exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero OAI.Analysis.Calculus.Quaternion.fourSlots _
    (fun b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt b) q
theorem detRealOperator_green {n : ℕ} {ψ u v : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport u) :
    (∫ x, u x * OAI.Analysis.PDE.Elliptic.ellipticTrace
      (fun y ↦ detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) v x) =
      -(∫ x, ∑ p, ∑ q, mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) p q *
        realGradient u x p * realGradient v x q) := by
  simp_rw [detRealOperator_linearization _ hv]
  exact OAI.Analysis.PDE.Green.moore_cofactor_green OAI.Analysis.Calculus.Quaternion.fourSlots hψ hu hv hs
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.Matrix ===
section
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.Normed.Function.Holder
theorem contDiff_mooreRealMatrix (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreRealMatrix (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (OAI.Analysis.PDE.Green.realCoefficientCLM OAI.Analysis.Calculus.Quaternion.fourSlots p q).contDiff.comp (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n k)
theorem mooreRealMatrix_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    star (v : Fin n × Fin 4 → ℝ) ⬝ᵥ (mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ)) =
      inner ℝ v (detRealOperator A v) := by
  rw [← mooreRealMatrix_quadratic]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring
theorem mooreRealMatrix_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) : (mooreRealMatrix A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.ext
    intro p q
    change mooreRealMatrix A q p = mooreRealMatrix A p q
    exact congrFun (congrFun (mooreRealMatrix_isSymm A) p) q
  · intro x hx
    let v : CoordinateSpace n 4 := WithLp.toLp 2 x
    have hv : v ≠ 0 := by
      intro hv0
      apply hx
      funext p
      exact congrArg (fun w : CoordinateSpace n 4 ↦ w p) hv0
    change 0 < star (v : Fin n × Fin 4 → ℝ) ⬝ᵥ
      (mooreRealMatrix A *ᵥ (v : Fin n × Fin 4 → ℝ))
    rw [mooreRealMatrix_dotProduct, detRealOperator_symbol_eq_log A hA]
    exact mul_pos (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA)
      (logPrincipalSymbol_pos A hA v hv)
theorem mooreRealMatrix_divergence_at {n : ℕ} {ψ : CoordinateSpace n 4 → ℝ}
    {x : CoordinateSpace n 4} (hψ : ContDiffAt ℝ 3 ψ x) (q : Fin n × Fin 4) :
    (∑ p, fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q)
      x (coordinateVector p)) = 0 := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_near_point hψ
  have hh : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g =ᶠ[𝓝 x] quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    exact quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy
  have hder (p : Fin n × Fin 4) :
      fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) p q) x =
      fderiv ℝ (fun y ↦ mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hh] with y hy
    rw [hy]
  simp_rw [← hder]
  exact mooreRealMatrix_divergence hg x q
theorem exists_mooreRealMatrix_holder_bound {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖f‖ ≤ R →
      ∃ a : OAI.Analysis.Normed.Function.Holder.HolderMap K (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x =
          mooreRealMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)) ∧
        ‖a‖ ≤ C := by
  let J := quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots
  obtain ⟨C, hC, hcompose⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := K) (contDiff_mooreRealMatrix n 1) hα (mul_nonneg (norm_nonneg J) hR)
  refine ⟨C * (1 + ‖J‖ * R), mul_nonneg hC (by positivity), ?_⟩
  intro f hf
  have hJ : ‖J f‖ ≤ ‖J‖ * R := (J.le_opNorm f).trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg J))
  obtain ⟨a, ha, hnorm⟩ := hcompose (J f) hJ
  refine ⟨a, ha, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hC
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.MatrixTransport ===
section
open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local instance matrixTransportINormedGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance matrixTransportINormedSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance matrixTransportJNormedGroup : NormedAddCommGroup (Matrix J J ℝ) :=
  inferInstanceAs (NormedAddCommGroup (J → J → ℝ))
local instance matrixTransportJNormedSpace : NormedSpace ℝ (Matrix J J ℝ) :=
  inferInstanceAs (NormedSpace ℝ (J → J → ℝ))
local instance matrixTransportMapNormedGroup :
    NormedAddCommGroup (Matrix J J ℝ →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((J → J → ℝ) →L[ℝ] (I → I → ℝ)))
public def matrixReindexLinear (e : I ≃ J) : Matrix J J ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun A i j := A (e i) (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [DecidableEq I] [DecidableEq J] in
theorem norm_matrixReindex_le (e : I ≃ J) (A : Matrix J J ℝ) :
    ‖matrixReindexLinear e A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A
public def matrixReindexCLM (e : I ≃ J) : Matrix J J ℝ →L[ℝ] Matrix I I ℝ :=
  (matrixReindexLinear e).mkContinuous 1 (fun A ↦ by simpa using norm_matrixReindex_le e A)
omit [DecidableEq I] [DecidableEq J] in
theorem norm_matrixReindexCLM_le (e : I ≃ J) : ‖matrixReindexCLM e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖matrixReindexLinear e A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_matrixReindex_le e A
omit [DecidableEq I] [DecidableEq J] in
theorem matrixReindex_posDef (e : I ≃ J) {A : Matrix J J ℝ} (hA : A.PosDef) :
    (matrixReindexCLM e A).PosDef := hA.submatrix e.injective
public def coefficientReindex {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ I) (Matrix I I ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixReindexCLM e)
    (OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (coordinateReindex e) (coordinateReindex e).isometry A)
omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem coefficientReindex_apply {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α)
    (x : EuclideanSpace ℝ I) (i j : I) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficientReindex hα e A) x i j =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value A (coordinateReindex e x) (e i) (e j) := rfl
omit [DecidableEq I] [DecidableEq J] in
theorem norm_coefficientReindex_le {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α) :
    ‖coefficientReindex hα e A‖ ≤ ‖A‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ _).trans
  calc
    _ ≤ 1 * ‖OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (coordinateReindex e) (coordinateReindex e).isometry A‖ :=
      mul_le_mul_of_nonneg_right (norm_matrixReindexCLM_le e) (norm_nonneg _)
    _ ≤ ‖A‖ := by
      rw [one_mul]
      exact OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα _ _ A
omit [DecidableEq I] [DecidableEq J] in
theorem coefficientReindex_supported {α R : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α)
    (hA : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = 0) :
    ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficientReindex hα e A) x = 0 := by
  intro x hx
  have he : coordinateReindex e x ∉ closedBall 0 R := by
    simpa only [mem_closedBall, dist_zero_right, (coordinateReindex e).norm_map] using hx
  apply Matrix.ext
  intro i j
  rw [coefficientReindex_apply, hA _ he]
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.JetExtension ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
local instance extensionFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance extensionFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance extensionSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance extensionSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_C2_holder_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ProperSpace E] [HasContDiffBump E]
    (u : E → ℝ) (x₀ : E) (hu : ContDiffAt ℝ 2 u x₀) {R α C : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hh : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x₀] u ∧
      ∃ (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ g x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ g) x) := by
  obtain ⟨g₀, hg₀, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  have hevent : ∀ᶠ x in 𝓝 x₀, g₀ x = u x ∧ x ∈ ball x₀ R :=
    heq.and (ball_mem_nhds x₀ hR)
  obtain ⟨ε, hε, hεprop⟩ := Metric.eventually_nhds_iff.mp hevent
  let χ : ContDiffBump x₀ := ⟨ε / 8, ε / 4, by positivity, by linarith only [hε]⟩
  let g : E → ℝ := fun x => χ x * g₀ x
  have hg : ContDiff ℝ 2 g := χ.contDiff.mul hg₀
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hgu : g =ᶠ[𝓝 x₀] u := by
    filter_upwards [χ.eventuallyEq_one, heq] with x hx hx'
    change χ x * g₀ x = u x
    simpa only [Pi.one_apply, hx, one_mul] using hx'
  have hsmall (x) (hx : x ∈ closedBall x₀ (ε / 2)) : x ∈ ball x₀ ε := by
    change dist x x₀ < ε
    exact lt_of_le_of_lt (show dist x x₀ ≤ ε / 2 from hx) (by linarith only [hε])
  have hD (x) (hx : x ∈ ball x₀ ε) :
      fderiv ℝ (fderiv ℝ g₀) x = fderiv ℝ (fderiv ℝ u) x := by
    have hgerm : g₀ =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (hεprop hy).1
    exact (hgerm.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  obtain ⟨H, hH⟩ := exists_cutoff_hessian_holder (χ : E → ℝ) g₀ χ.contDiff χ.hasCompactSupport hg₀
    x₀ (r := ε / 4) (R := ε / 2) (by linarith only [hε]) (by positivity)
    hα hα1 hC (fun x => ⟨χ.nonneg, χ.le_one⟩)
    (by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      simpa only [χ.tsupport_eq] using hx)
    (by
      intro x hx y hy
      rw [hD x (hsmall x hx), hD y (hsmall y hy)]
      exact hh x (hεprop (hsmall x hx)).2 y (hεprop (hsmall y hy)).2)
  let V := OAI.Analysis.PDE.Schauder.compactC1Holder (fderiv ℝ g) (hg.fderiv_right (m := 1) (by norm_num))
    (hgc.fderiv (𝕜 := ℝ)) hα hα1
  exact ⟨g, hg, hgc, hgu, V, H, fun _ => rfl, hH⟩
theorem exists_C2_compact_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E]
    (f : E → ℝ) (x₀ : E) (hf : ContDiffAt ℝ 2 f x₀) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 x₀] f ∧
      ∃ D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ g x := by
  obtain ⟨g₀, hg₀, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  let χ : ContDiffBump x₀ := ⟨1, 2, by norm_num, by norm_num⟩
  let g : E → ℝ := fun x => χ x * g₀ x
  have hg : ContDiff ℝ 2 g := χ.contDiff.mul hg₀
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hgf : g =ᶠ[𝓝 x₀] f := by
    filter_upwards [χ.eventuallyEq_one, heq] with x hx hx'
    change χ x * g₀ x = f x
    simpa only [Pi.one_apply, hx, one_mul] using hx'
  let D := OAI.Analysis.PDE.Schauder.compactC1Holder (fderiv ℝ g) (hg.fderiv_right (m := 1) (by norm_num))
    (hgc.fderiv (𝕜 := ℝ)) hα hα1
  exact ⟨g, hg, hgf, D, fun _ => rfl⟩
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.EllipticLocal ===
section
noncomputable section
open Set Metric Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem posDef_congruence_of_inverse {m : ℕ}
    (P Q A : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : A.PosDef) : (Q * A * Q.transpose).PosDef := by
  have hQ : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
  have hs : star Q = Q.transpose := by ext i j; rfl
  simpa only [hs] using (hQ.posDef_star_right_conjugate_iff (x := A)).mpr hA
theorem elliptic_pointwise_schauder {m : ℕ} (hm : 3 ≤ m) {α ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (hPD : ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (heq : ∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    ∃ s > 0, ∃ C > 0, ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  have hA₀ : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef := hPD x₀ (by simpa using hρ)
  obtain ⟨L, P, Q, hP, hQ, hPQ, hQP, hQA⟩ := exists_normalization_matrices _ hA₀
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + L y
  let ρ' := ρ / (‖L.toContinuousLinearMap‖ + 1)
  have hρ' : 0 < ρ' := div_pos hρ (by positivity)
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ ball 0 ρ') : φ y ∈ ball x₀ ρ := by
    have hy' : ‖y‖ < ρ' := by simpa only [mem_ball, dist_zero_right] using hy
    change ‖x₀ + L y - x₀‖ < ρ
    rw [add_sub_cancel_left]
    calc
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖y‖ := L.toContinuousLinearMap.le_opNorm y
      _ ≤ (‖L.toContinuousLinearMap‖ + 1) * ‖y‖ := by nlinarith [norm_nonneg y]
      _ < (‖L.toContinuousLinearMap‖ + 1) * ρ' :=
        mul_lt_mul_of_pos_left hy' (by positivity)
      _ = ρ := by dsimp only [ρ']; field_simp
  let A' := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixCongruenceCLM Q)
    (holderLinearAffinePullback hα.le A x₀ L.toContinuousLinearMap)
  let F' := holderLinearAffinePullback hα.le F x₀ L.toContinuousLinearMap
  let v := fun y => u (φ y)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hAval (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value A' y = Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (φ y) * Q.transpose := rfl
  have hFval (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' y = OAI.Analysis.Normed.Function.Holder.HolderMap.value F (φ y) := rfl
  have hAzero : OAI.Analysis.Normed.Function.Holder.HolderMap.value A' 0 = 1 := by
    rw [hAval]
    change Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L 0) * Q.transpose = 1
    simpa only [map_zero, add_zero] using hQA
  have hAPD (y) (hy : y ∈ ball 0 ρ') : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' y).PosDef := by
    rw [hAval]
    exact posDef_congruence_of_inverse P Q _ hPQ hQP (hPD _ (hnear y hy))
  have hveq (y) (hy : y ∈ ball 0 ρ') :
      nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') v y = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' y := by
    have h := nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u hu P Q hPQ x₀ y
    have htransport : nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') v y =
        nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (φ y) := by
      change nondivergenceOperator (fun z => Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L z) * Q.transpose)
        (fun z => u (x₀ + L z)) y = nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L y)
      simpa only [hP] using! h
    rw [htransport, hFval, heq _ (hnear y hy)]
  obtain ⟨s, hs, C, hC, hh⟩ := normalized_pointwise_schauder hm hα hα1 hρ'
    A' F' v hv 0 hAzero hAPD hveq
  exact hessian_holder_of_affine u hu L x₀ hs hα.le hC hh
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interior ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem elliptic_interior_schauder {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ : IsOpen Ω)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (hPD : ∀ x ∈ Ω, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (heq : ∀ x ∈ Ω, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ ∈ Ω) :
    ∃ s > 0, ∃ C > 0, ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨g, hg, hgu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point
    ((hu x₀ hx₀).contDiffAt (hΩ.mem_nhds hx₀))
  have hD : fderiv ℝ (fderiv ℝ g) =ᶠ[𝓝 x₀] fderiv ℝ (fderiv ℝ u) :=
    (hgu.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hΩev : ∀ᶠ x in 𝓝 x₀, x ∈ Ω := hΩ.mem_nhds hx₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩev.and hD)
  have hPDg (x) (hx : x ∈ ball x₀ r) : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef := hPD x (hball hx).1
  have heqg (x) (hx : x ∈ ball x₀ r) :
      nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    unfold nondivergenceOperator
    rw [(hball hx).2]
    exact heq x (hball hx).1
  obtain ⟨s, hs, C, hC, hh⟩ := elliptic_pointwise_schauder hm hα hα1 hr A F g hg x₀ hPDg heqg
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hxr : x ∈ ball x₀ r := ball_subset_ball (min_le_left r s) hx
  have hyr : y ∈ ball x₀ r := ball_subset_ball (min_le_left r s) hy
  have hxs : x ∈ ball x₀ s := ball_subset_ball (min_le_right r s) hx
  have hys : y ∈ ball x₀ s := ball_subset_ball (min_le_right r s) hy
  have h := hh x hxs y hys
  rwa [(hball hxr).2, (hball hyr).2] at h
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.SmoothHolder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
theorem exists_C1_holder_germ
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E) (hf : ContDiffAt ℝ 1 f x₀) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, OAI.Analysis.Normed.Function.Holder.HolderMap.value H =ᶠ[𝓝 x₀] f := by
  obtain ⟨g₀, hg₀, heq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x₀}) (k := 1) isCompact_singleton (fun x hx => by
      have hx' : x = x₀ := mem_singleton_iff.mp hx
      subst x
      convert! hf using 1)
  let χ : ContDiffBump x₀ := ⟨1, 2, by norm_num, by norm_num⟩
  let g : E → F := fun x => χ x • g₀ x
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hg₀
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  refine ⟨OAI.Analysis.PDE.Schauder.compactC1Holder g hg hgc hα hα1, ?_⟩
  filter_upwards [χ.eventuallyEq_one, heq x₀ (mem_singleton x₀)] with x hx hx'
  change χ x • g₀ x = f x
  simpa only [Pi.one_apply, hx, one_smul] using hx'
theorem local_C1_coefficient_schauder {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (hA : ContDiffAt ℝ 1 A x₀) (hu : ContDiffAt ℝ 2 u x₀) (hf : ContDiffAt ℝ 1 f x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨B, hB⟩ := exists_C1_holder_germ A x₀ hA hα.le hα1.le
  obtain ⟨F, hF⟩ := exists_C1_holder_germ f x₀ hf hα.le hα1.le
  have hevent : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = A x ∧ OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = f x ∧
      (A x).PosDef ∧ OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x ∧ ContDiffAt ℝ 2 u x := by
    filter_upwards [hB, hF, hPD, hPDE, hu.eventually (by simp)] with x hb hf hp hq hu
    exact ⟨hb, hf, hp, hq, hu⟩
  obtain ⟨R, hR, he⟩ := Metric.eventually_nhds_iff.mp hevent
  apply OAI.Analysis.PDE.Schauder.elliptic_interior_schauder hm hα hα1 B F (ball x₀ R) isOpen_ball u
    (fun x hx => (he hx).2.2.2.2.contDiffWithinAt) _ _ x₀ (mem_ball_self hR)
  · intro x hx
    rw [(he hx).1]
    exact (he hx).2.2.1
  · intro x hx
    change (∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = _
    rw [(he hx).1, (he hx).2.1]
    exact (he hx).2.2.2.1
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.IndexedSchauder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
theorem indexed_C1_coefficient_schauder {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : I ≃ Fin m) (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u f : EuclideanSpace ℝ I → ℝ)
    (x₀ : EuclideanSpace ℝ I) (hA : ContDiffAt ℝ 1 A x₀) (hu : ContDiff ℝ 2 u)
    (hf : ContDiffAt ℝ 1 f x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A u x = f x) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  let L := OAI.Analysis.PDE.Dirichlet.coordinateReindex e.symm
  let P := OAI.Analysis.PDE.Dirichlet.coordinateReindex e
  let y₀ := P x₀
  have hLx : L y₀ = x₀ := OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x₀
  let B := fun y => OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm (A (L y))
  let v := u ∘ L
  let g := f ∘ L
  have hB : ContDiffAt ℝ 1 B y₀ := by
    apply (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm).contDiff.contDiffAt.comp
    exact (hLx ▸ hA).comp y₀ L.contDiff.contDiffAt
  have hv : ContDiff ℝ 2 v := hu.comp L.contDiff
  have hg : ContDiffAt ℝ 1 g y₀ := (hLx ▸ hf).comp y₀ L.contDiff.contDiffAt
  have ht : Tendsto L (𝓝 y₀) (𝓝 x₀) := by simpa only [hLx] using L.continuous.tendsto y₀
  have hBP : ∀ᶠ y in 𝓝 y₀, (B y).PosDef := by
    filter_upwards [ht.eventually hPD] with y hy
    exact OAI.Analysis.PDE.Dirichlet.matrixReindex_posDef e.symm hy
  have hBeq : ∀ᶠ y in 𝓝 y₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator B v y = g y := by
    filter_upwards [ht.eventually hPDE] with y hy
    exact (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator_reindex e.symm A u hu y).trans hy
  obtain ⟨r, hr, C, hC, hh⟩ := local_C1_coefficient_schauder hm hα hα1 B v g y₀ hB hv.contDiffAt hg hBP hBeq
  have hvP : v ∘ P = u := by
    funext x
    exact congrArg u (OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x)
  refine ⟨r, hr, C, hC, ?_⟩
  intro x hx y hy
  have hx' : P x ∈ ball y₀ r := by simpa only [mem_ball, y₀, P.dist_map] using hx
  have hy' : P y ∈ ball y₀ r := by simpa only [mem_ball, y₀, P.dist_map] using hy
  have hb := OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback P
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (P x) - fderiv ℝ (fderiv ℝ v) (P y)) (by
      intro a b
      simp only [sub_apply]
      apply congrArg₂ (· - ·)
      · have ht := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between v hv P.toContinuousLinearEquiv.toContinuousLinearMap x a b
        change fderiv ℝ (fderiv ℝ (v ∘ P)) x a b = _ at ht
        rwa [hvP] at ht
      · have ht := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between v hv P.toContinuousLinearEquiv.toContinuousLinearMap y a b
        change fderiv ℝ (fderiv ℝ (v ∘ P)) y a b = _ at ht
        rwa [hvP] at ht)
  apply hb.trans
  simpa only [← dist_eq_norm, P.dist_map] using hh (P x) hx' (P y) hy'
end OAI.Analysis.PDE.Nonlinear
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m14 : Prop := ∀ e x : ℝ, ‖OAI.Analysis.PDE.Schauder.normalFold e x‖ = ‖x‖
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m14
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
