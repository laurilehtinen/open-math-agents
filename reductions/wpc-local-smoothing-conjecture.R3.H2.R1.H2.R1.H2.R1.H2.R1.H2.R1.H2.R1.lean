import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean 4.33.1 skeleton block R_C R: 11..12)
-/

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA] [_cb : RestrCutB]
namespace OAI.Analysis.PDE.Variational
private theorem contDiff_discretePeriodization : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : AddCommGroup T] (L : AddMonoidHom T E), (∀ (R : Real), Set.Finite (Set.ofPred fun (z : T) => LE.le (Norm.norm (DFunLike.coe L z)) R)) → ∀ {φ : E → Real}, ContDiff Real (WithTop.some Top.top) φ → HasCompactSupport φ → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Variational.discretePeriodization L φ) := _ca.t266
end OAI.Analysis.PDE.Variational
namespace OAI.Analysis.PDE.Variational
private theorem discretePeriodization_add : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : AddCommGroup T] (L : AddMonoidHom T E) (φ : E → Real) (k : T) (x : E), Eq (OAI.Analysis.PDE.Variational.discretePeriodization L φ (HAdd.hAdd x (DFunLike.coe L k))) (OAI.Analysis.PDE.Variational.discretePeriodization L φ x) := _ca.t267
end OAI.Analysis.PDE.Variational
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
private theorem hasFDerivAt_first_extension : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) {x : E}, Membership.mem Ω x → HasFDerivAt (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := E →L[ℝ] F) (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative f)) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := E →L[ℝ] E →L[ℝ] F) (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) x) x := _cb.t46
end OAI.Analysis.Normed.Function.Holder.C2Holder
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
private theorem norm_hessianCLM_apply_le : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), LE.le (Norm.norm (DFunLike.coe OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM f)) (Norm.norm f) := _cb.t51
end OAI.Analysis.Normed.Function.Holder.C2Holder
namespace OAI.Analysis.PDE.Schauder
private theorem contDiff_newtonianPotential : ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real) {k : ENat}, ContDiff Real (WithTop.some k) f → HasCompactSupport f → ContDiff Real (WithTop.some k) (OAI.Analysis.PDE.Schauder.newtonianPotential f) := _cb.t167
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem contDiff_smoothData : ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.smoothData φ f) := _cb.t170
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem euclidean_bilinear_entry_le_norm : ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)) (i j : Fin m), LE.le (abs (DFunLike.coe (DFunLike.coe A (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real)))) (Norm.norm A) := _cb.t173
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem euclidean_bilinear_norm_le_sum : ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)), LE.le (Norm.norm A) (Finset.sum Finset.univ fun (i : Fin m) => Finset.sum Finset.univ fun (j : Fin m) => abs (DFunLike.coe (DFunLike.coe A (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real)))) := _cb.t175
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem hasCompactSupport_smoothData : ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), HasCompactSupport f → HasCompactSupport (OAI.Analysis.PDE.Schauder.smoothData φ f) := _cb.t179
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem integrableOn_riesz_majorant : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ], LE.le (1 : Nat) (Module.finrank Real E) → ∀ {α : Real}, LT.lt (0 : Real) α → ∀ (R : Real), MeasureTheory.IntegrableOn (fun (y : E) => HPow.hPow (Norm.norm y) (HSub.hSub α (Nat.cast (Module.finrank Real E)))) (Metric.ball (0 : E) R) μ := _cb.t183
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem integral_riesz_majorant_ball : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ] (α : Real) {R : Real}, LT.lt (0 : Real) R → Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict μ (Metric.ball (0 : E) R)) fun (y : E) => HPow.hPow (Norm.norm y) (HSub.hSub α (Nat.cast (Module.finrank Real E)))) (HMul.hMul (HPow.hPow R α) (OAI.Analysis.PDE.Schauder.rieszBallMass μ α)) := _cb.t185
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem nearSingularPart_bound : ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real) (x v w : EuclideanSpace Real (Fin m)) {r H α : Real}, LT.lt (0 : Real) r → LE.le (0 : Real) H → LT.lt (0 : Real) α → (∀ (y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f (HSub.hSub x y)) (f x))) (HMul.hMul H (HPow.hPow (Norm.norm y) α))) → LE.le (abs (OAI.Analysis.PDE.Schauder.nearSingularPart f v w r x)) (HMul.hMul (HMul.hMul (HMul.hMul (HMul.hMul (HMul.hMul H (OAI.Analysis.PDE.Schauder.newtonianSizeConstant m)) (OAI.Analysis.PDE.Schauder.rieszBallMass (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))) α)) (HPow.hPow (HMul.hMul (3 : Real) r) α)) (Norm.norm v)) (Norm.norm w)) := _cb.t190
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem newtonianEntry_bound : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (m : Nat) {y : E}, Ne y (0 : E) → ∀ (v w : E), LE.le (abs (DFunLike.coe (DFunLike.coe (OAI.Analysis.PDE.Schauder.newtonianSecond m y) v) w)) (HMul.hMul (HMul.hMul (HMul.hMul (OAI.Analysis.PDE.Schauder.newtonianSizeConstant m) (HPow.hPow (Norm.norm y) (Neg.neg ((m : Real))))) (Norm.norm v)) (Norm.norm w)) := _cb.t191
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem newtonianKernel_eq_norm_rpow : ∀ {E : Type 0} [inst : NormedAddCommGroup E] (m : Nat) (x : E), Eq (OAI.Analysis.PDE.Schauder.newtonianKernel m x) (HPow.hPow (Norm.norm x) (HSub.hSub (2 : Real) (Nat.cast m))) := _cb.t192
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem newtonianPotential_hessian_holder : ∀ {m : Nat}, LE.le (2 : Nat) m → ∀ {α : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (H : Real), LE.le (0 : Real) H → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x z : EuclideanSpace Real (Fin m)), LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) z) (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) x))) (HMul.hMul (HMul.hMul C H) (HPow.hPow (Norm.norm (HSub.hSub z x)) α))) := _cb.t193
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem newtonianPotential_hessian_near_far : ∀ {m : Nat}, LE.le (2 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (x : EuclideanSpace Real (Fin m)) (i j : Fin m) {r : Real}, LT.lt (0 : Real) r → Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) x) (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))) (HAdd.hAdd (HAdd.hAdd (OAI.Analysis.PDE.Schauder.nearSingularPart f (EuclideanSpace.single i (1 : Real)) (EuclideanSpace.single j (1 : Real)) r x) (OAI.Analysis.PDE.Schauder.scalarConvolution (OAI.Analysis.PDE.Schauder.truncatedNewtonianEntry m (EuclideanSpace.single i (1 : Real)) (EuclideanSpace.single j (1 : Real)) r) f x)) (HMul.hMul (f x) (ite (Eq i j) (HMul.hMul (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (Metric.ball (0 : EuclideanSpace Real (Fin m)) (1 : Real))) (HSub.hSub (2 : Real) (Nat.cast m))) (0 : Real)))) := _cb.t194
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem newtonianPotential_integrable : ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real), Continuous f → HasCompactSupport f → ∀ (x : EuclideanSpace Real (Fin m)), MeasureTheory.Integrable (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.newtonianKernel m y) (f (HSub.hSub x y))) MeasureTheory.MeasureSpace.volume := _cb.t195
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem newtonianSizeConstant_nonneg : ∀ (m : Nat), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.newtonianSizeConstant m) := _cb.t196
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem radialCutoff_le_one : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real) (y : E), LE.le (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (1 : Real) := _cb.t201
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem radialCutoff_nonneg : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real) (y : E), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) := _cb.t202
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem rieszBallMass_nonneg : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : MeasurableSpace E] (μ : MeasureTheory.Measure E) (α : Real), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.rieszBallMass μ α) := _cb.t205
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem smoothData_error : ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ∀ {H α : Real}, LE.le (0 : Real) H → LE.le (0 : Real) α → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (OAI.Analysis.PDE.Schauder.smoothData φ f x) (f x))) (HMul.hMul H (HPow.hPow (ContDiffBump.rOut φ) α)) := _cb.t210
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem smoothData_holder : ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ∀ {H α : Real}, (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x z : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (OAI.Analysis.PDE.Schauder.smoothData φ f x) (OAI.Analysis.PDE.Schauder.smoothData φ f z))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x z)) α)) := _cb.t211
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem standardMollifier_radius_tendsto : ∀ (m : Nat), Filter.Tendsto (fun (k : Nat) => ContDiffBump.rOut (OAI.Analysis.PDE.Schauder.standardMollifier m k)) Filter.atTop (nhds (0 : Real)) := _cb.t213
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem truncatedNewtonianEntry_zero : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (m : Nat) (v w : E) {r : Real}, LT.lt (0 : Real) r → ∀ {y : E}, LE.le (Norm.norm y) r → Eq (OAI.Analysis.PDE.Schauder.truncatedNewtonianEntry m v w r y) (0 : Real) := _cb.t214
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
private theorem norm_firstDerivative_le : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), LE.le (Norm.norm (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative f)) (Norm.norm f) := _cb.t50
end OAI.Analysis.Normed.Function.Holder.C2Holder

-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Dirichlet.DataBarriers ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedBarriers ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Centered ===
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Taylor ===
section
open Filter Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidBoundary ===
section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Dirichlet
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Data ===
section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Dirichlet
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AdaptedField ===
section
open scoped Matrix RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PureNormal ===
section
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def realNormalRemainder {n s : ℕ} (ψ : CoordinateSpace n s → ℝ)
    (x ν : CoordinateSpace n s) : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun i j ↦ realHessian ψ x i j - fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Coercivity ===
section
open Filter
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Tangential ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AdaptedContinuous ===
section
open scoped Topology InnerProductSpace Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
public def covectorNormal {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g
public def adaptedTangent {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • realTangentProjection (covectorNormal g)
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e))
public def adaptedRotation {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  rigidMotionMatrix (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
    (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e))
section Continuity
variable {X : Type 0} [TopologicalSpace X] {x : X} {n : ℕ}
end Continuity
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AffineFamily ===
section
open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Family
variable {X E : Type 0} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
end Family
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.FamilyForcing ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Fields ===
section
open Set Filter Metric
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def boundaryRotation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  adaptedRotation (fderiv ℝ r x) (fderiv ℝ (fderiv ℝ r) x) e
public def boundaryFieldLinear {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  realMatrixAction (realRepresentation (boundaryRotation r x e))
public def boundaryFieldTranslation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  e - boundaryFieldLinear r x e x
public def boundaryFieldFactor {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (covectorNormal (fderiv ℝ r x)) e / ‖fderiv ℝ r x‖
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.Taylor ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Quadratic ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.Mixed ===
section
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AllMixed ===
section
open Set Metric
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.FullNormal ===
section
open scoped InnerProductSpace Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.C2 ===
section
open Set Filter
open scoped Topology InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Linearized ===
section
open Filter Set Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Interior ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Gradient ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedGradient ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedForcing ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedMixed ===
section
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedPeriodicMixed ===
section
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Barriers ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Mixed ===
section
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedBoundaryC2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LogData ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.LogData ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedC2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DensityPath ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def densityPath (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.C2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InitialDensity ===
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def initialDensity {n : ℕ} (B₀ r : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + r y) x)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.Solution ===
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public structure SmoothPathSolution {n : ℕ} {P V ι : Type 0}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : CoordinateSpace n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : LatticePeriodic e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InitialSolution ===
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def SmoothPathSolution.initial {n : ℕ} {P V ι : Type 0}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F : CoordinateSpace n 4 → ℝ)
    (hr : ContDiff ℝ 4 r) (hB : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F where
  t := 0
  parameter := by constructor <;> norm_num
  u := r
  smooth := hr
  periodic := hrper
  zero := fun _ hx ↦ hx
  positive := by
    intro x hx
    have hadd := quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots
      (hB.of_le (by norm_num)) (hr.of_le (by norm_num)) (1 : ℝ) x
    simp only [one_smul] at hadd
    rw [hadd, OAI.LinearAlgebra.Moore.complexify_add]
    exact Matrix.PosDef.posSemidef_add (hbase x hx.le) (hpos x hx.le)
  equation := by
    intro x _
    simp [densityPath, initialDensity]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Method ===
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def SmoothPathSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) (t : ℝ) : Prop :=
  ∃ s : SmoothPathSolution e lat r B₀ F₀ F₁, s.t = t
open scoped ComplexOrder Matrix.Norms.Elementwise
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse ===
section
noncomputable section
open _root_.MeasureTheory Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
public def poissonNormalization (m : ℕ) : ℝ :=
  (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)
public def poissonPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  (poissonNormalization m)⁻¹ • newtonianPotential f
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonSharp ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Representation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Compact ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Glue ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def levelGlue (ℓ : E → ℝ) (f g : E → F) (x : E) : F :=
  if 0 ≤ ℓ x then f x else g x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Glue ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Coefficients ===
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
public def reflectionNode {N : ℕ} (j : Fin N) : ℝ := -((j.val : ℝ)+1)
public def reflectionCoefficient (N : ℕ) (j : Fin N) : ℝ :=
  (Lagrange.basis Finset.univ reflectionNode j).eval 1
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Moments ===
section
noncomputable section
open Set
open scoped BigOperators
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.Normed.Function.Sobolev
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Map ===
section
noncomputable section
open Set
namespace OAI.Analysis.Calculus.FiniteExtension
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def reflectionLinear (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Taylor ===
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.Normed.Function.Sobolev OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def reflectedValue (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j • f (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x)
public def reflectedTaylor (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
    (p (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x) m).compContinuousLinearMap
      (fun _ => reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Local ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Chart ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Local ===
section
open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Flattening ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def flatteningMap (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Bounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PullbackEllipticity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def pullbackEllipticOperator (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ChainRule ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Filter
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Pullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PullbackBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InversePullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Filter
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Normal ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NormalizedChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Constants ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
section General
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end General
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SmoothInverse ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.SmoothNormalizedChart ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Linear ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
public def linearEllipticMatrix {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := fun i j =>
      ∑ k : Fin m, (L (EuclideanSpace.single k (1 : ℝ))) i * (L (EuclideanSpace.single k (1 : ℝ))) j
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interpolation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Perturbation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
public def nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Constant ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Normalization ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.SchauderNormalization ===
section
noncomputable section
open InnerProductSpace Matrix
open scoped RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.SmoothCoordinateChart ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Coverage ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.PeriodicChartCoverage ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Sublevel ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.PDE.Elliptic
variable {m N : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Average ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Variational
variable {E T : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Compact ===
section
open Set Filter Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Lattice ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def latticeShiftHom (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Sublevel ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CoordinateTransport ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
public def coordinateReindex {I J : Type 0} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
public def indexedNondivergenceOperator {I : Type 0} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
public def flattenFourSlots (n : ℕ) :
    CoordinateSpace n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  coordinateReindex finProdFinEquiv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.GlobalSchauderGeometry ===
section
open Set Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Regular ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.SmoothPeriodicExtensionJets ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance extensionJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extensionJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extensionJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Interpolation ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
theorem half_holder_bound {X F : Type 0} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith
namespace HolderMap
variable {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem value_half_holder (f : HolderMap X F α) :
    ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤
      Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply half_holder_bound (HolderMap.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (HolderMap.value f).norm_coe_le_norm x
    have hy := (HolderMap.value f).norm_coe_le_norm y
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  · exact HolderMap.norm_sub_le f
public def lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) : HolderMap X F (α / 2) :=
  HolderMap.ofBounded (by positivity) (HolderMap.value f) (HolderMap.value_half_holder f)
theorem norm_lowerHalf_le (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ max ‖HolderMap.value f‖ (Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖)) :=
  HolderMap.norm_ofBounded_le (by positivity) _ (Real.sqrt_nonneg _) (HolderMap.value_half_holder f)
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ 2 * ‖f‖ := by
  apply (HolderMap.norm_lowerHalf_le hα f).trans
  apply max_le
  · linarith [HolderMap.value_norm_le f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [HolderMap.value_norm_le f, norm_nonneg f]
public def lowerHalfLinear (hα : 0 ≤ α) : HolderMap X F α →ₗ[ℝ] HolderMap X F (α / 2) where
  toFun := HolderMap.lowerHalf hα
  map_add' _ _ := HolderMap.value_injective rfl
  map_smul' _ _ := HolderMap.value_injective rfl
public def lowerHalfCLM (hα : 0 ≤ α) : HolderMap X F α →L[ℝ] HolderMap X F (α / 2) :=
  (HolderMap.lowerHalfLinear hα).mkContinuous 2 (HolderMap.norm_lowerHalf_le_twice hα)
end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Cauchy ===
section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderCompactLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
public def lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2), u.property⟩
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    ‖C2Holder.lowerHalf hα u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact (C2Holder.norm_value_le u).trans (by linarith [norm_nonneg u])
  · exact (C2Holder.norm_firstDerivative_le u).trans (by linarith [norm_nonneg u])
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα u.val.2.2).trans
      (mul_le_mul_of_nonneg_left (C2Holder.norm_hessianCLM_apply_le u) (by norm_num))
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderEquationLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
end OAI.Analysis.Normed.Function.Holder.C2Holder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.LimitProperties ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.LimitData ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
public structure BanachPathLimit {n : ℕ} {P V ι : Type 0}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (β : ℝ)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ) where
  value : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β
  periodic : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value value))
  boundary : ∀ x : {x | r x ≤ 0}, r x = 0 → OAI.Analysis.Normed.Function.Holder.C2Holder.value value x = B₀ x
  admissible : ∀ x : {x | r x ≤ 0},
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x) =
      densityPath F₀ F₁ t x ∧
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x)).PosDef
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  converges : ∀ x : {x | r x ≤ 0},
    Tendsto (fun k ↦ B₀ x + (s (subsequence k)).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value value x))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Variational.Poincare ===
section
open Set _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Green
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CellL2 ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public abbrev CellCoordinates (m : ℕ) := Fin (m + 1) → ℝ
public abbrev CellVectors (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
public def cellGradient (u : CellCoordinates m → ℝ) (x : CellCoordinates m) : CellVectors m :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ u x (Pi.single i 1))
@[simp] theorem cellGradient_apply (u : CellCoordinates m → ℝ) (x : CellCoordinates m)
    (i : Fin (m + 1)) : cellGradient u x i = fderiv ℝ u x (Pi.single i 1) := rfl
theorem continuous_cellGradient {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (cellGradient u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single i 1))
theorem cellGradient_add {u v : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    cellGradient (u + v) = cellGradient u + cellGradient v := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_add (hu x) (hv x), add_apply]
  rfl
theorem cellGradient_smul (c : ℝ) {u : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) : cellGradient (c • u) = c • cellGradient u := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_const_smul (hu x), smul_apply]
  rfl
theorem memLp_continuous_cell {H : Type 0} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f : CellCoordinates m → H} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_Icc
public def cellToL2 {H : Type 0} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    Lp H 2 (volume.restrict (Icc a b)) := (memLp_continuous_cell a b hf).toLp f
theorem cellToL2_congr {H : Type 0} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f g : CellCoordinates m → H}
    (hf : Continuous f) (hg : Continuous g) (h : f = g) :
    cellToL2 a b f hf = cellToL2 a b g hg := by subst g; rfl
theorem cellGradientToL2_add (a b : CellCoordinates m) {u v : CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    cellToL2 a b (cellGradient (u+v)) (continuous_cellGradient (hu.add hv)) =
      cellToL2 a b (cellGradient u) (continuous_cellGradient hu) +
      cellToL2 a b (cellGradient v) (continuous_cellGradient hv) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.add hv))
    ((continuous_cellGradient hu).add (continuous_cellGradient hv))
    (cellGradient_add (hu.differentiable (by norm_num))
      (hv.differentiable (by norm_num)))).trans rfl
theorem cellGradientToL2_smul (a b : CellCoordinates m) (c : ℝ)
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    cellToL2 a b (cellGradient (c • u)) (continuous_cellGradient (hu.const_smul c)) =
      c • cellToL2 a b (cellGradient u) (continuous_cellGradient hu) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.const_smul c))
    ((continuous_cellGradient hu).const_smul c)
    (cellGradient_smul c (hu.differentiable (by norm_num)))).trans rfl
theorem norm_sq_toLp_eq_integral {X H : Type 0} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
theorem norm_sq_cellToL2 {H : Type 0} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    ‖cellToL2 a b f hf‖ ^ 2 = ∫ x in Icc a b, ‖f x‖ ^ 2 :=
  norm_sq_toLp_eq_integral (memLp_continuous_cell a b hf)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.Completion ===
section
open Set
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {T H Y : Type 0} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
public abbrev GradientCompletion (g : T →ₗ[ℝ] H) := ↥g.range.topologicalClosure
public def testGradient (g : T →ₗ[ℝ] H) : T →ₗ[ℝ] GradientCompletion g :=
  g.codRestrict g.range.topologicalClosure
    (fun t ↦ g.range.le_topologicalClosure (LinearMap.mem_range_self g t))
theorem denseRange_testGradient (g : T →ₗ[ℝ] H) : DenseRange (testGradient g) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hx : (x : H) ∈ closure (Set.range g) := x.property
  obtain ⟨y, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨t, ht⟩
public def completedValue (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y) :
    GradientCompletion g →L[ℝ] Y := v.extendOfNorm (testGradient g)
theorem completedValue_testGradient (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (t : T) :
    completedValue g v (testGradient g t) = v t :=
  LinearMap.extendOfNorm_eq (denseRange_testGradient g) ⟨C, hC⟩ t
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.Tests ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def periodicTestSubmodule (Ω P : Set (CellCoordinates m)) :
    Submodule ℝ (CellCoordinates m → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ (∀ x ∉ Ω, u x = 0) ∧
    ∀ p ∈ P, ∀ x, u (x + p) = u x}
  zero_mem' := ⟨contDiff_const, by simp, by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.add hv.1, by intro x hx; simp [hu.2.1 x hx, hv.2.1 x hx],
      by intro p hp x; simp only [Pi.add_apply, hu.2.2 p hp, hv.2.2 p hp]⟩
  smul_mem' := by
    intro c u hu
    exact ⟨hu.1.const_smul c, by intro x hx; simp [hu.2.1 x hx],
      by intro p hp x; simp only [Pi.smul_apply, hu.2.2 p hp]⟩
public abbrev PeriodicTests (Ω P : Set (CellCoordinates m)) := periodicTestSubmodule Ω P
theorem periodicTest_contDiff {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ ∞ (u : CellCoordinates m → ℝ) := u.property.1
theorem periodicTest_contDiff_one {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ 1 (u : CellCoordinates m → ℝ) := u.property.1.of_le (by norm_num)
public def testValueMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b u (periodicTest_contDiff u).continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def testGradientMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp (CellVectors m) 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b (cellGradient u)
    (continuous_cellGradient (periodicTest_contDiff_one u))
  map_add' u v := by
    exact cellGradientToL2_add a b (periodicTest_contDiff_one u) (periodicTest_contDiff_one v)
  map_smul' c u := by
    exact cellGradientToL2_smul a b c (periodicTest_contDiff_one u)
public abbrev PeriodicH10 (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :=
  GradientCompletion (testGradientMap a b Ω P)
public def periodicTestEmbedding (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] PeriodicH10 a b Ω P := testGradient (testGradientMap a b Ω P)
public def periodicValue (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) :=
  completedValue (testGradientMap a b Ω P) (testValueMap a b Ω P)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.WeakGradient ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) : CellVectors m := φ x • EuclideanSpace.single j 1
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ZeroExtension ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def cellInterior (a b : CellCoordinates m) : Set (CellCoordinates m) :=
  {x | ∀ i, a i < x i ∧ x i < b i}
public def cellZeroExtension {H : Type 0} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    CellCoordinates m → H := (Icc a b).indicator f
theorem memLp_cellZeroExtension {H : Type 0} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (cellZeroExtension a b f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp f)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CoordinateLattice ===
section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def coordinatePeriodShift (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    (J → ℤ) →+ CellCoordinates m where
  toFun z i := if hi : i ∈ J then (z ⟨i,hi⟩ : ℝ) * L i else 0
  map_zero' := by ext i; simp
  map_add' z w := by
    ext i
    by_cases hi : i∈J <;> simp [hi, add_mul]
@[simp] theorem coordinatePeriodShift_apply (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (z : J → ℤ) (i : J) :
    coordinatePeriodShift J L z i = (z i : ℝ) * L i := by
  simp [coordinatePeriodShift, i.property]
theorem finite_coordinatePeriodShift_norm (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (hL : ∀ i∈J, 0<L i) (R : ℝ) :
    {z : J → ℤ | ‖coordinatePeriodShift J L z‖ ≤ R}.Finite := by
  let N : J → ℤ := fun i ↦ ⌈R / L i⌉
  have hf : (Set.Icc (fun i : J ↦ -(N i)) N).Finite := Set.finite_Icc _ _
  apply hf.subset
  intro z hz
  have hboth (i : J) : -(N i) ≤ z i ∧ z i ≤ N i := by
    have hn := (norm_le_pi_norm (coordinatePeriodShift J L z) i.val).trans hz
    rw [coordinatePeriodShift_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hL i i.property)] at hn
    have hdiv : |(z i : ℝ)| ≤ R / L i := (le_div_iff₀ (hL i i.property)).mpr hn
    have hceil : R / L i ≤ (N i : ℝ) := Int.le_ceil _
    have hu : (z i : ℝ) ≤ (N i : ℝ) := (le_abs_self _).trans (hdiv.trans hceil)
    have hl : (-(N i) : ℝ) ≤ (z i : ℝ) := by
      have := neg_le_abs (z i : ℝ)
      linarith
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  exact ⟨fun i ↦ (hboth i).1, fun i ↦ (hboth i).2⟩
public def coordinatePeriodSet (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    Set (CellCoordinates m) := Set.range (coordinatePeriodShift J L)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodizedTests ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem isOpen_cellInterior (a b : CellCoordinates m) : IsOpen (cellInterior a b) := by
  change IsOpen {x : CellCoordinates m | ∀ i, a i < x i ∧ x i < b i}
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)
theorem ae_cellInterior (a b : CellCoordinates m) :
    ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ cellInterior a b := by
  have h : cellInterior a b =ᵐ[volume] Icc a b := by
    simpa only [cellInterior, Set.pi, Set.mem_univ, forall_const, volume_pi, Set.mem_Ioo] using
      (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (m+1) ↦ (volume : Measure ℝ))
        (f := a) (g := b))
  rw [Measure.restrict_congr_set h.symm]
  exact ae_restrict_mem (isOpen_cellInterior a b).measurableSet
public def periodizedTest (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : PeriodicTests Ω (coordinatePeriodSet J (b-a)) := by
  refine ⟨discretePeriodization (coordinatePeriodShift J (b-a)) φ, ?_, ?_, ?_⟩
  · exact contDiff_discretePeriodization _
      (finite_coordinatePeriodShift_norm J (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))) hφ hc
  · intro x hx
    have hzero (z : J → ℤ) : φ (x + coordinatePeriodShift J (b-a) z) = 0 := by
      by_contra hne
      exact hx (hΩ z x (hs (subset_tsupport _ hne)))
    change (∑' z, φ (x + coordinatePeriodShift J (b-a) z)) = 0
    simp only [hzero, tsum_zero]
  · rintro p ⟨z, rfl⟩ x
    exact discretePeriodization_add _ _ z x
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.L2Coefficient ===
section
open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {X E : Type 0} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
theorem coefficient_memLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    MemLp (fun x ↦ A x (f x)) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · have hc : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [hAM] with x hx
    exact ((A x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
public def coefficientLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) : Lp E 2 μ :=
  (coefficient_memLp A hA hAM f).toLp (fun x ↦ A x (f x))
theorem coefficientLp_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLp A hA hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  (coefficient_memLp A hA hAM f).coeFn_toLp
theorem norm_coefficientLp_le (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (_ : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    ‖coefficientLp A hA hAM f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientLp_ae A hA hAM f, hAM] with x hx hAx
  rw [hx]
  exact ((A x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))
public def coefficientLpLinear (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun := coefficientLp A hA hAM
  map_add' f g := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (f + g), coefficientLp_ae A hA hAM f,
      coefficientLp_ae A hA hAM g, Lp.coeFn_add f g,
      Lp.coeFn_add (coefficientLp A hA hAM f) (coefficientLp A hA hAM g)] with x hsum hf hg hadd hout
    simp only [hsum, hout, hf, hg, hadd, Pi.add_apply, map_add]
  map_smul' c f := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (c • f), coefficientLp_ae A hA hAM f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (coefficientLp A hA hAM f)] with x hsmul hf hin hout
    simp only [hsmul, hout, hf, hin, Pi.smul_apply, map_smul, RingHom.id_apply]
public def coefficientLpCLM (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (coefficientLpLinear A hA hAM).mkContinuous M (norm_coefficientLp_le A hA hM hAM)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.VariationalEnergy ===
section
open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {X E : Type 0} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
public def coefficientEnergy (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  (((innerSL ℝ (E := Lp E 2 μ)).flip).comp (coefficientLpCLM A hA hM hAM)).flip
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LaxMilgram ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
section Hilbert
variable {V : Type 0} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
public def laxMilgramSolution (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) : V :=
  hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm l)
end Hilbert
variable {m : ℕ}
public def periodicEnergy (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (B : Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ) :
    PeriodicH10 a b Ω P →L[ℝ] PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  B.bilinearComp (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
    (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
public def periodicLoad (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (periodicValue a b Ω P)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.WeakSolution ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderPullback ===
section
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {X Y F : Type 0} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
public def holderIsometricPullbackValue (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous ⟨g, hg.continuous⟩)
    (fun x y => by
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ ‖f‖ * (dist x y) ^ α
      rw [← hg.dist_eq x y]
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))
public def holderIsometricPullback (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g) :
    OAI.Analysis.Normed.Function.Holder.HolderMap Y F α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  LinearMap.mkContinuous {
    toFun := holderIsometricPullbackValue hα g hg
    map_add' := by
      intro f f'
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl
    map_smul' := by
      intro c f
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl } 1 (by
    intro f
    simp only [one_mul]
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
    · intro x
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
    · intro x y
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
      simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))
theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderApprox ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem holder_lower_exponent_of_uniform_bound {E : Type 0} [NormedAddCommGroup E]
    (g : E → ℝ) {α β ρ H U : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hU : 0 ≤ U) (hu : ∀ x, |g x| ≤ U)
    (hh : ∀ x y, |g x - g y| ≤ H * ‖x - y‖ ^ α) :
    ∀ x y, |g x - g y| ≤ (H * ρ ^ (α - β) + 2 * U / ρ ^ β) * ‖x - y‖ ^ β := by
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hβ.ne']
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpow : ‖x - y‖ ^ α = ‖x - y‖ ^ (α - β) * ‖x - y‖ ^ β := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  by_cases hsmall : ‖x - y‖ ≤ ρ
  · calc
      _ ≤ H * ‖x - y‖ ^ α := hh x y
      _ = H * (‖x - y‖ ^ (α - β) * ‖x - y‖ ^ β) := by rw [hpow]
      _ ≤ H * (ρ ^ (α - β) * ‖x - y‖ ^ β) := by
        gcongr
      _ ≤ _ := by
        have hb : 0 ≤ 2 * U / ρ ^ β := by positivity
        nlinarith [mul_nonneg hb (Real.rpow_nonneg hd.le β)]
  · have hlarge : ρ ^ β ≤ ‖x - y‖ ^ β :=
      Real.rpow_le_rpow hρ.le (le_of_not_ge hsmall) hβ.le
    have hb : |g x - g y| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hu x, hu y])
    have hrpow : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
    have hquot : 2 * U ≤ (2 * U / ρ ^ β) * ‖x - y‖ ^ β := by
      calc
        2 * U = (2 * U / ρ ^ β) * ρ ^ β := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
    exact hb.trans (hquot.trans (by
      have : 0 ≤ (H * ρ ^ (α - β)) * ‖x - y‖ ^ β := by positivity
      nlinarith))
theorem smoothData_lower_holder_error {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {α β H : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∀ x y, |(smoothData φ f x - f x) - (smoothData φ f y - f y)| ≤
      (4 * H * φ.rOut ^ (α - β)) * ‖x - y‖ ^ β := by
  have ha : 0 ≤ α := hβ.le.trans hβα
  have hρ : 0 < φ.rOut := φ.rIn_pos.trans φ.rIn_lt_rOut
  have herror := holder_lower_exponent_of_uniform_bound (fun x => smoothData φ f x - f x)
    hβ hβα hρ (by positivity : 0 ≤ 2 * H) (by positivity : 0 ≤ H * φ.rOut ^ α)
    (smoothData_error φ f hf hH ha hh) (fun x y => ?_)
  · intro x y
    have hp : φ.rOut ^ α = φ.rOut ^ (α - β) * φ.rOut ^ β := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    have he : 2 * H * φ.rOut ^ (α - β) + 2 * (H * φ.rOut ^ α) / φ.rOut ^ β =
        4 * H * φ.rOut ^ (α - β) := by
      rw [hp]
      field_simp
      ; ring
    simpa only [he] using herror x y
  · have hg := smoothData_holder φ f hf hh x y
    have hid : (smoothData φ f x - f x) - (smoothData φ f y - f y) =
        (smoothData φ f x - smoothData φ f y) - (f x - f y) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [hh x y])
theorem smoothData_lower_holder_rate_tendsto (m : ℕ) {α β H : ℝ} (hβα : β < α) :
    Tendsto (fun k => 4 * H * (standardMollifier m k).rOut ^ (α - β)) atTop (𝓝 0) := by
  simpa using (standardMollifier_radius_tendsto m).rpow_const_nhds_zero (sub_pos.mpr hβα) |>.const_mul (4 * H)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationSupport ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution Pointwise
namespace OAI.Analysis.PDE.Schauder
theorem support_smoothData_subset_ball {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {R : ℝ}
    (hf : Function.support f ⊆ ball 0 R) :
    Function.support (smoothData φ f) ⊆ ball 0 (φ.rOut + R) := by
  intro x hx
  have hs := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx
  change x ∈ Function.support (φ.normed volume) + Function.support f at hs
  obtain ⟨y, hy, z, hz, rfl⟩ := hs
  rw [φ.support_normed_eq] at hy
  have hy' : ‖y‖ < φ.rOut := by simpa using hy
  have hz' : ‖z‖ < R := by simpa using hf hz
  simpa using (norm_add_le y z).trans_lt (add_lt_add hy' hz')
theorem standardMollifier_support_uniform {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    ∃ R > 0, Function.support f ⊆ ball 0 R ∧
      ∀ k, Function.support (smoothData (standardMollifier m k) f) ⊆ ball 0 R := by
  obtain ⟨R, hR, hs⟩ := hfc.isCompact.isBounded.subset_ball_lt 0 0
  have hf : Function.support f ⊆ ball 0 R := subset_closure.trans hs
  refine ⟨1 + R, by linarith, hf.trans (ball_subset_ball (by linarith)), ?_⟩
  intro k
  have hk : (standardMollifier m k).rOut ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (support_smoothData_subset_ball _ f hf).trans (ball_subset_ball (by linarith))
theorem integral_abs_le_of_support_ball {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ) {R U : ℝ}
    (hs : Function.support g ⊆ ball 0 R) (hb : ∀ x, |g x| ≤ U) :
    (∫ x, |g x|) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) R) * U := by
  have he : (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, |g x|) = ∫ x, |g x| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hg : g x = 0 := by
      by_contra hg
      exact hx (hs hg)
    simp [hg]
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => |g x|) (C := U)
    (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin m)) R) < ⊤)
    (fun x (_ : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R) => by simpa using hb x)
  rw [he] at h
  have hi0 : 0 ≤ ∫ x, |g x| := integral_nonneg (fun x => abs_nonneg (g x))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hi0, mul_comm] using h
theorem standardMollifier_integral_error {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ V ≥ 0, ∀ k, (∫ x, |smoothData (standardMollifier m k) f x - f x|) ≤
      V * (H * (standardMollifier m k).rOut ^ α) := by
  obtain ⟨R, hR, hs, hsk⟩ := standardMollifier_support_uniform f hfc
  refine ⟨volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) R), ENNReal.toReal_nonneg, ?_⟩
  intro k
  apply integral_abs_le_of_support_ball _ _ (smoothData_error _ f hf hH hα hh)
  intro x hx
  by_contra h
  have h1 : smoothData (standardMollifier m k) f x = 0 := by
    by_contra h1
    exact h (hsk k h1)
  have h2 : f x = 0 := by
    by_contra h2
    exact h (hs h2)
  exact hx (by simp [h1, h2])
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DataCauchy ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem smoothData_pairwise_bounds {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α β : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hβα : β < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k l,
      (∀ x y, |(smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x) -
        (smoothData (standardMollifier m k) f y - smoothData (standardMollifier m l) f y)| ≤
        (r k + r l) * ‖x - y‖ ^ β) ∧
      (∀ x, |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x| ≤ r k + r l) ∧
      ((∫ x, |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x|) ≤ r k + r l) := by
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨V, hV, hL1⟩ := standardMollifier_integral_error f hf hfc hH hα.le hh
  let e (k : ℕ) := H * (standardMollifier m k).rOut ^ α
  let a (k : ℕ) := 4 * H * (standardMollifier m k).rOut ^ (α - β)
  let r (k : ℕ) := a k + (1 + V) * e k
  have he0 (k) : 0 ≤ e k := mul_nonneg hH (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le α)
  have ha0 (k) : 0 ≤ a k := mul_nonneg (by positivity) (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le (α - β))
  have he (k) : e k ≤ r k := by dsimp [r]; nlinarith [he0 k, ha0 k, mul_nonneg hV (he0 k)]
  have ha (k) : a k ≤ r k := le_add_of_nonneg_right (mul_nonneg (by linarith) (he0 k))
  have hv (k) : V * e k ≤ r k := by dsimp [r]; nlinarith [he0 k, ha0 k]
  have heT : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  have haT : Tendsto a atTop (𝓝 0) := smoothData_lower_holder_rate_tendsto m hβα
  have hrT : Tendsto r atTop (𝓝 0) := by
    simpa [r] using haT.add (heT.const_mul (1 + V))
  refine ⟨r, fun k => (he0 k).trans (he k), hrT, ?_⟩
  intro k l
  let d (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) := smoothData (standardMollifier m k) f x - f x
  have hd (k x) : |d k x| ≤ e k := smoothData_error _ f hf hH hα.le hh x
  have hdh (k x y) : |d k x - d k y| ≤ a k * ‖x - y‖ ^ β :=
    smoothData_lower_holder_error _ f hf hβ hβα.le hH hh x y
  have hdiff (x) : smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x = d k x - d l x := by
    dsimp [d]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [hdiff x, hdiff y]
    have hid : (d k x - d l x) - (d k y - d l y) = (d k x - d k y) - (d l x - d l y) := by ring
    rw [hid]
    calc
      _ ≤ |d k x - d k y| + |d l x - d l y| := abs_sub _ _
      _ ≤ a k * ‖x - y‖ ^ β + a l * ‖x - y‖ ^ β := add_le_add (hdh k x y) (hdh l x y)
      _ ≤ (r k + r l) * ‖x - y‖ ^ β := by
        have hn := Real.rpow_nonneg (norm_nonneg (x - y)) β
        nlinarith [mul_le_mul_of_nonneg_right (ha k) hn, mul_le_mul_of_nonneg_right (ha l) hn]
  · intro x
    rw [hdiff x]
    exact (abs_sub _ _).trans ((add_le_add (hd k x) (hd l x)).trans (add_le_add (he k) (he l)))
  · have hdi (k) : Integrable (fun x => |d k x|) :=
      (((contDiff_smoothData _ f hf).continuous.sub hf).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothData _ f hfc).sub hfc)).norm
    have hdiffi : Integrable (fun x => |d k x - d l x|) :=
      (((contDiff_smoothData (standardMollifier m k) f hf).continuous.sub
        (contDiff_smoothData (standardMollifier m l) f hf).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothData _ f hfc).sub (hasCompactSupport_smoothData _ f hfc))).norm.congr
          (Filter.Eventually.of_forall (fun x => by
            change |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x| = |d k x - d l x|
            rw [hdiff x]))
    simp_rw [hdiff]
    calc
      _ ≤ ∫ x, |d k x| + |d l x| := integral_mono hdiffi ((hdi k).add (hdi l)) (fun x => abs_sub _ _)
      _ = (∫ x, |d k x|) + ∫ x, |d l x| := integral_add (hdi k) (hdi l)
      _ ≤ V * e k + V * e l := add_le_add (hL1 k) (hL1 l)
      _ ≤ r k + r l := add_le_add (hv k) (hv l)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HessianBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Schauder
theorem truncatedNewtonianEntry_unit_bound {m : ℕ}
    (v w y : EuclideanSpace ℝ (Fin m)) :
    |truncatedNewtonianEntry m v w 1 y| ≤ newtonianSizeConstant m * ‖v‖ * ‖w‖ := by
  have hD := newtonianSizeConstant_nonneg m
  by_cases hy : ‖y‖ ≤ 1
  · rw [truncatedNewtonianEntry_zero m v w (by norm_num) hy, abs_zero]
    positivity
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hb := newtonianEntry_bound m hy0 v w
  have hp : ‖y‖ ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hc : |1 - radialCutoff 1 y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one 1 y))]
    linarith [radialCutoff_nonneg 1 y]
  change |(1 - radialCutoff 1 y) * newtonianSecond m y v w| ≤ _
  rw [abs_mul]
  calc
    _ ≤ 1 * |newtonianSecond m y v w| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by simpa using hb
    _ ≤ _ := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left hp hD
theorem scalarConvolution_bound_of_bounded_kernel {m : ℕ}
    (K f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f)
    {B : ℝ} (hb : ∀ y, |K y| ≤ B) (x : EuclideanSpace ℝ (Fin m)) :
    |scalarConvolution K f x| ≤ B * ∫ y, |f y| := by
  change ‖∫ y, K y * f (x - y)‖ ≤ _
  have hi : Integrable (fun y => B * |f (x - y)|) := (hf.comp_sub_left x).norm.const_mul B
  have hmajor : ∀ᵐ y, ‖K y * f (x - y)‖ ≤ B * |f (x - y)| := by
    filter_upwards with y
    simpa only [norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hb y) (abs_nonneg (f (x - y)))
  have h := norm_integral_le_of_norm_le hi hmajor
  have he : (∫ y, |f (x - y)|) = ∫ y, |f y| := integral_sub_left_eq_self (fun y => |f y|) volume x
  rw [integral_const_mul, he] at h
  exact h
theorem newtonianPotential_hessian_entry_bound {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {H U I : ℝ}
    (hH : 0 ≤ H) (hU : 0 ≤ U) (_ : 0 ≤ I)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (hu : ∀ x, |f x| ≤ U) (hi : (∫ y, |f y|) ≤ I)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      H * newtonianSizeConstant m * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * 3 ^ α +
        newtonianSizeConstant m * I +
        U * |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)| := by
  rw [newtonianPotential_hessian_near_far hm f hf hfc x i j (by norm_num : (0 : ℝ) < 1)]
  have hn := nearSingularPart_bound (show 1 ≤ m by omega) f x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    (by norm_num : (0 : ℝ) < 1) hH hα (fun y => by simpa only [sub_sub_cancel_left, norm_neg] using hh (x - y) x)
  simp only [mul_one, PiLp.norm_single, norm_one] at hn
  have hfar := scalarConvolution_bound_of_bounded_kernel
    (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 1)
    f (hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun y => by simpa using (truncatedNewtonianEntry_unit_bound
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y)) x
  have hfar' : |scalarConvolution
      (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 1) f x| ≤
      newtonianSizeConstant m * I := hfar.trans (mul_le_mul_of_nonneg_left hi (newtonianSizeConstant_nonneg m))
  have hdelta : |f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)| ≤
      U * |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)| := by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hu x) (abs_nonneg _)
    · simp only [mul_zero, abs_zero]
      positivity
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hn hfar')) hdelta)
theorem newtonianPotential_hessian_bound {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x| ≤ U) → (∫ y, |f y|) ≤ I →
      ∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * (H + U + I) := by
  let a := newtonianSizeConstant m * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * 3 ^ α
  let b := newtonianSizeConstant m
  let c := |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)|
  have ha : 0 ≤ a := by dsimp [a]; exact mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg volume α)) (Real.rpow_nonneg (by norm_num) _)
  have hb : 0 ≤ b := newtonianSizeConstant_nonneg m
  have hc : 0 ≤ c := abs_nonneg _
  refine ⟨(m : ℝ) * m * (a + b + c) + 1, by positivity, ?_⟩
  intro f hf hfc H U I hH hU hI hh hu hi x
  have he (i j : Fin m) : |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      (a + b + c) * (H + U + I) := by
    have h := newtonianPotential_hessian_entry_bound hm hα f hf hfc hH hU hI hh hu hi x i j
    have haU := mul_nonneg ha hU
    have haI := mul_nonneg ha hI
    have hbH := mul_nonneg hb hH
    have hbU := mul_nonneg hb hU
    have hcH := mul_nonneg hc hH
    have hcI := mul_nonneg hc hI
    change _ ≤ H * newtonianSizeConstant m * rieszBallMass volume α * 3 ^ α + b * I + U * c at h
    dsimp only [a] at *
    nlinarith
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (a + b + c) * (H + U + I) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = (m : ℝ) * m * (a + b + c) * (H + U + I) := by simp; ring
    _ ≤ _ := by nlinarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.GradientBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem gradient_bound_of_function_hessian_bound
    {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) {U K : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hub : ∀ x, |u x| ≤ U) (hKb : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ 2 * U + K := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ u) := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hLip (x y : E) : ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ K * ‖y - x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD x) (fun x _ => hKb x) (mem_univ x) (mem_univ y)
  intro x
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let g : E → ℝ := fun y => u y - fderiv ℝ u x y
  have hg : Differentiable ℝ g := hu1.sub (fderiv ℝ u x).differentiable
  have hgd (y : E) : fderiv ℝ g y = fderiv ℝ u y - fderiv ℝ u x := by
    exact ((hu1 y).hasFDerivAt.sub (fderiv ℝ u x).hasFDerivAt).fderiv
  have hgb (y : E) (hy : y ∈ closedBall x 1) : ‖fderiv ℝ g y‖ ≤ K := by
    rw [hgd]
    have hn : ‖y - x‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    exact (hLip x y).trans (by nlinarith)
  have hx : x ∈ closedBall x 1 := mem_closedBall_self (by norm_num)
  have hxv : x + v ∈ closedBall x 1 := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv, le_refl]
  have hm := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) hgb hx hxv
  have he : g (x + v) - g x = (u (x + v) - u x) - fderiv ℝ u x v := by
    dsimp [g]
    rw [map_add]
    ring
  rw [he, add_sub_cancel_left, hv, mul_one, Real.norm_eq_abs] at hm
  have hd : |u (x + v) - u x| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hub (x + v), hub x])
  rw [Real.norm_eq_abs]
  have := abs_sub (u (x + v) - u x) ((u (x + v) - u x) - fderiv ℝ u x v)
  rw [sub_sub_cancel] at this
  linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_bound {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f) {U I : ℝ}
    (_ : 0 ≤ U) (hub : ∀ y, |f y| ≤ U) (hI : (∫ y, |f y|) ≤ I)
    (x : EuclideanSpace ℝ (Fin m)) :
    |newtonianPotential f x| ≤ U * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 + I := by
  let N : EuclideanSpace ℝ (Fin m) → ℝ :=
    (ball 0 1).indicator (fun y => ‖y‖ ^ (2 - (m : ℝ)))
  have hNi : Integrable N := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    simpa only [finrank_euclideanSpace_fin] using
      (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (by simpa using (show 1 ≤ m by omega)) (by norm_num : (0 : ℝ) < 2) 1)
  have hmajor : Integrable (fun y => U * N y + |f (x - y)|) :=
    (hNi.const_mul U).add (hf.comp_sub_left x).norm
  have hb : ∀ᵐ y, ‖newtonianKernel m y * f (x - y)‖ ≤ U * N y + |f (x - y)| := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, newtonianKernel_eq_norm_rpow,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1
    · have hN : N y = ‖y‖ ^ (2 - (m : ℝ)) := Set.indicator_of_mem hy _
      rw [hN]
      have he := mul_le_mul_of_nonneg_left (hub (x - y)) (Real.rpow_nonneg (norm_nonneg y) (2 - (m : ℝ)))
      nlinarith [abs_nonneg (f (x - y))]
    · have hN : N y = 0 := Set.indicator_of_notMem hy _
      rw [hN, mul_zero, zero_add]
      have hn : 1 ≤ ‖y‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hy
      have he : ‖y‖ ^ (2 - (m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn (by exact_mod_cast (show (2 : ℤ) - m ≤ 0 by omega))
      simpa using mul_le_mul_of_nonneg_right he (abs_nonneg (f (x - y)))
  have hb' := norm_integral_le_of_norm_le hmajor hb
  have hNint : (∫ y, N y) = rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 := by
    rw [show N = (ball (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun y => ‖y‖ ^ (2 - (m : ℝ))) from rfl,
      integral_indicator measurableSet_ball]
    simpa only [finrank_euclideanSpace_fin, Real.one_rpow, one_mul] using
      (integral_riesz_majorant_ball (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 (by norm_num : (0 : ℝ) < 1))
  have hfint : (∫ y, |f (x - y)|) = ∫ y, |f y| := integral_sub_left_eq_self (fun y => |f y|) volume x
  have hfi : Integrable (fun y => |f (x - y)|) := (hf.comp_sub_left x).norm
  rw [integral_add (hNi.const_mul U) hfi, integral_const_mul, hNint, hfint] at hb'
  change ‖∫ y, newtonianKernel m y * f (x - y)‖ ≤ _
  exact hb'.trans (add_le_add le_rfl hI)
theorem newtonianPotential_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    newtonianPotential (fun x => f x - g x) = fun x => newtonianPotential f x - newtonianPotential g x := by
  funext x
  unfold newtonianPotential
  simp_rw [mul_sub]
  exact integral_sub (newtonianPotential_integrable hm f hf hfc x)
    (newtonianPotential_integrable hm g hg hgc x)
theorem newtonianPotential_gradient_bound {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x| ≤ U) → (∫ y, |f y|) ≤ I →
      ∀ x, ‖fderiv ℝ (newtonianPotential f) x‖ ≤ C * (H + U + I) := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_hessian_bound hm hα
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have hB : 0 ≤ B := rieszBallMass_nonneg volume 2
  refine ⟨2 * (B + 1) + C, by positivity, ?_⟩
  intro f hf hfc H U I hH hU hI hh hu hi x
  have hpot := newtonianPotential_bound hm f (hf.continuous.integrable_of_hasCompactSupport hfc) hU hu hi
  have hHess := hc f hf hfc H U I hH hU hI hh hu hi
  have hgrad := gradient_bound_of_function_hessian_bound (newtonianPotential f)
    (contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc)
    (by positivity : 0 ≤ U * B + I) (by positivity : 0 ≤ C * (H + U + I)) hpot hHess x
  exact hgrad.trans (by nlinarith [mul_nonneg hB hH, mul_nonneg hB hI])
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Stability ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem second_fderiv_sub {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
theorem newtonianPotential_derivative_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (newtonianPotential (fun y => f y - g y)) x =
      fderiv ℝ (newtonianPotential f) x - fderiv ℝ (newtonianPotential g) x := by
  rw [newtonianPotential_sub hm f g hf.continuous hg.continuous hfc hgc]
  exact (((contDiff_newtonianPotential hm f hf hfc).differentiable (by norm_num) x).hasFDerivAt.sub
    ((contDiff_newtonianPotential hm g hg hgc).differentiable (by norm_num) x).hasFDerivAt).fderiv
theorem newtonianPotential_second_derivative_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (newtonianPotential (fun y => f y - g y))) x =
      fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential g)) x := by
  rw [newtonianPotential_sub hm f g hf.continuous hg.continuous hfc hgc]
  exact second_fderiv_sub _ _ (contDiff_newtonianPotential hm f hf hfc) (contDiff_newtonianPotential hm g hg hgc) x
theorem newtonian_solution_stability {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f g : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → ContDiff ℝ 2 g → HasCompactSupport f → HasCompactSupport g →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |(f x - g x) - (f y - g y)| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x - g x| ≤ U) → (∫ y, |f y - g y|) ≤ I →
      (∀ x, |newtonianPotential f x - newtonianPotential g x| ≤ C * (H + U + I)) ∧
      (∀ x, ‖fderiv ℝ (newtonianPotential f) x - fderiv ℝ (newtonianPotential g) x‖ ≤ C * (H + U + I)) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) x‖ ≤ C * (H + U + I)) ∧
      (∀ x y, ‖(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) x) -
        (fderiv ℝ (fderiv ℝ (newtonianPotential f)) y -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) y)‖ ≤ C * H * ‖x - y‖ ^ α) := by
  obtain ⟨C₁, hC₁, hc₁⟩ := newtonianPotential_gradient_bound hm hα
  obtain ⟨C₂, hC₂, hc₂⟩ := newtonianPotential_hessian_bound hm hα
  obtain ⟨C₃, hC₃, hc₃⟩ := newtonianPotential_hessian_holder hm hα hα1
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have hB : 0 ≤ B := rieszBallMass_nonneg volume 2
  let C := B + 1 + C₁ + C₂ + C₃
  have hC : 0 < C := by dsimp [C]; positivity
  have h1 : C₁ ≤ C := by dsimp [C]; linarith
  have h2 : C₂ ≤ C := by dsimp [C]; linarith
  have h3 : C₃ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfc hgc H U I hH hU hI hh hu hi
  let q := fun y => f y - g y
  have hq : ContDiff ℝ 2 q := hf.sub hg
  have hqc : HasCompactSupport q := hfc.sub hgc
  have hm1 : 1 ≤ m := by omega
  have hpot := newtonianPotential_sub hm1 f g hf.continuous hg.continuous hfc hgc
  have hgrad := newtonianPotential_derivative_sub hm1 f g hf hg hfc hgc
  have hhess := newtonianPotential_second_derivative_sub hm1 f g hf hg hfc hgc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h := newtonianPotential_bound hm q (hq.continuous.integrable_of_hasCompactSupport hqc) hU hu hi x
    dsimp only [q] at h
    rw [hpot] at h
    apply h.trans
    have hU' := mul_nonneg (show 0 ≤ C - B by dsimp [C]; linarith) hU
    have hI' := mul_nonneg (show 0 ≤ C - 1 by dsimp [C]; linarith) hI
    nlinarith [mul_nonneg hC.le hH]
  · intro x
    have h := hc₁ q hq hqc H U I hH hU hI hh hu hi x
    dsimp only [q] at h
    rw [hgrad] at h
    exact h.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  · intro x
    have h := hc₂ q hq hqc H U I hH hU hI hh hu hi x
    dsimp only [q] at h
    rw [hhess] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · intro x y
    have h := hc₃ q hq hqc H hH hh y x
    dsimp only [q] at h
    rw [hhess, hhess] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hH) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.SolutionCauchy ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
public def mollifiedNewtonianPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℕ) :=
  newtonianPotential (smoothData (standardMollifier m k) f)
theorem contDiff_mollifiedNewtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedNewtonianPotential f k) :=
  contDiff_newtonianPotential hm _ (contDiff_smoothData _ f hf) (hasCompactSupport_smoothData _ f hfc)
theorem mollifiedNewtonianPotential_cauchy {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α β : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ k l,
      (∀ x, |mollifiedNewtonianPotential f k x - mollifiedNewtonianPotential f l x| ≤ r k + r l) ∧
      (∀ x, ‖fderiv ℝ (mollifiedNewtonianPotential f k) x - fderiv ℝ (mollifiedNewtonianPotential f l) x‖ ≤ r k + r l) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) x‖ ≤ r k + r l) ∧
      (∀ x y, ‖(fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) x) -
        (fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) y -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) y)‖ ≤
        (r k + r l) * ‖x - y‖ ^ β) := by
  obtain ⟨s, hs, hsT, hdata⟩ := smoothData_pairwise_bounds f hf hfc hH hβ hβα hh
  obtain ⟨C, hC, hc⟩ := newtonian_solution_stability hm hβ (hβα.trans hα1)
  refine ⟨fun k => 3 * C * s k, fun k => mul_nonneg (by positivity) (hs k), ?_, ?_⟩
  · simpa using hsT.const_mul (3 * C)
  · intro k l
    obtain ⟨hholder, hsup, hL1⟩ := hdata k l
    obtain ⟨hv, hg, hhess, hhessH⟩ := hc
      (smoothData (standardMollifier m k) f) (smoothData (standardMollifier m l) f)
      ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hasCompactSupport_smoothData _ f hfc) (hasCompactSupport_smoothData _ f hfc)
      (s k + s l) (s k + s l) (s k + s l) (add_nonneg (hs k) (hs l)) (add_nonneg (hs k) (hs l)) (add_nonneg (hs k) (hs l))
      hholder hsup hL1
    have he : C * (s k + s l + (s k + s l) + (s k + s l)) = 3 * C * s k + 3 * C * s l := by ring
    have he' : C * (s k + s l) ≤ 3 * C * s k + 3 * C * s l := by
      nlinarith [mul_nonneg hC.le (hs k), mul_nonneg hC.le (hs l)]
    refine ⟨fun x => (hv x).trans_eq he, fun x => (hg x).trans_eq he,
      fun x => (hhess x).trans_eq he, ?_⟩
    intro x y
    exact (hhessH x y).trans (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg (norm_nonneg _) _))
theorem mollifiedNewtonianPotential_tendsto {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => mollifiedNewtonianPotential f k x) atTop (𝓝 (newtonianPotential f x)) := by
  obtain ⟨V, hV, hL1⟩ := standardMollifier_integral_error f hf hfc hH hα.le hh
  let e (k : ℕ) := H * (standardMollifier m k).rOut ^ α
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have ht : Tendsto (fun k => (B + V) * e k) atTop (𝓝 0) := by
    simpa [e] using (((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H).const_mul (B + V)
  have hb (k : ℕ) : |mollifiedNewtonianPotential f k x - newtonianPotential f x| ≤ (B + V) * e k := by
    let q := fun y => smoothData (standardMollifier m k) f y - f y
    have hq : Continuous q := (contDiff_smoothData _ f hf).continuous.sub hf
    have hqc : HasCompactSupport q := (hasCompactSupport_smoothData _ f hfc).sub hfc
    have hu := smoothData_error (standardMollifier m k) f hf hH hα.le hh
    have he0 : 0 ≤ e k := mul_nonneg hH (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le α)
    have h := newtonianPotential_bound hm q (hq.integrable_of_hasCompactSupport hqc) he0 hu (hL1 k) x
    dsimp only [q] at h
    rw [newtonianPotential_sub (show 1 ≤ m by omega) _ f (contDiff_smoothData _ f hf).continuous hf
      (hasCompactSupport_smoothData _ f hfc) hfc] at h
    exact h.trans_eq (by dsimp [B, e]; ring)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk
  rw [dist_eq_norm, Real.norm_eq_abs]
  exact (hb k).trans_lt hk
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformLimit ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem clm_apply_tendsto {E F : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F}
    (hf : Tendsto f atTop (𝓝 g)) (v : E) :
    Tendsto (fun k => f k v) atTop (𝓝 (g v)) :=
  ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto g).comp hf
theorem exists_uniform_limit_of_pairwise_bound {X F : Type 0}
    [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → X → F) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ k l x, ‖f k x - f l x‖ ≤ r k + r l) :
    ∃ g : X → F, (∀ k x, ‖f k x - g x‖ ≤ r k) ∧ TendstoUniformly f g atTop := by
  have hc (x : X) : CauchySeq (fun k => f k x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    exact (hb k l x).trans_lt (by linarith [hN k hk, hN l hl])
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hbg (k : ℕ) (x : X) : ‖f k x - g x‖ ≤ r k := by
    have ht := (((hg x).const_sub (f k x)).norm).sub (hr.const_add (r k))
    have ht' : Tendsto (fun l => ‖f k x - f l x‖ - (r k + r l)) atTop (𝓝 (‖f k x - g x‖ - r k)) := by
      simpa using ht
    have h := le_of_tendsto ht' (Filter.Eventually.of_forall (fun l => sub_nonpos.mpr (hb k l x)))
    linarith
  refine ⟨g, hbg, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hr.eventually (Iio_mem_nhds hε)] with k hk
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (hbg k x).trans_lt hk
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderSolution ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_C2_limit {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ContDiff ℝ 2 (newtonianPotential f) ∧
      TendstoUniformly (fun k => fderiv ℝ (mollifiedNewtonianPotential f k))
        (fderiv ℝ (newtonianPotential f)) atTop ∧
      TendstoUniformly (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)))
        (fderiv ℝ (fderiv ℝ (newtonianPotential f))) atTop := by
  obtain ⟨r, hr, hrT, hc⟩ := mollifiedNewtonianPotential_cauchy hm f hf hfc hH
    (half_pos hα) (half_lt_self hα) hα1 hh
  obtain ⟨G, hGb, hG⟩ := exists_uniform_limit_of_pairwise_bound
    (fun k => fderiv ℝ (mollifiedNewtonianPotential f k)) r hrT (fun k l x => (hc k l).2.1 x)
  obtain ⟨J, hJb, hJ⟩ := exists_uniform_limit_of_pairwise_bound
    (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k))) r hrT (fun k l x => (hc k l).2.2.1 x)
  have hs (k : ℕ) : ContDiff ℝ 2 (mollifiedNewtonianPotential f k) :=
    (contDiff_mollifiedNewtonianPotential (show 1 ≤ m by omega) f hf hfc k).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hDf (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt (newtonianPotential f) (G x) x :=
    hasFDerivAt_of_tendstoUniformly hG
      (fun k x => ((hs k).differentiable (by norm_num) x).hasFDerivAt)
      (mollifiedNewtonianPotential_tendsto hm f hf hfc hH hα hh) x
  have hDG (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt G (J x) x :=
    hasFDerivAt_of_tendstoUniformly hJ
      (fun k x => (((hs k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
      (fun x => hG.tendsto_at x) x
  have hGid : fderiv ℝ (newtonianPotential f) = G := funext (fun x => (hDf x).fderiv)
  have hJid : fderiv ℝ (fderiv ℝ (newtonianPotential f)) = J := by
    rw [hGid]
    exact funext (fun x => (hDG x).fderiv)
  have hJcont : Continuous J := hJ.continuous (Frequently.of_forall (fun k =>
    (((hs k).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous))
  have hGc : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun x => (hDG x).differentiableAt, by simpa only [funext (fun x => (hDG x).fderiv)] using hJcont⟩
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ (1 + 1) (newtonianPotential f)
    rw [contDiff_succ_iff_fderiv]
    exact ⟨fun x => (hDf x).differentiableAt, by simp, by simpa only [hGid] using hGc⟩
  · simpa only [hGid] using hG
  · simpa only [hJid] using hJ
theorem newtonianPotential_holder_hessian {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Continuous f → HasCompactSupport f →
      ∀ H, 0 ≤ H → (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_hessian_holder hm hα hα1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(m : ℝ) * m * C, by positivity, ?_⟩
  intro f hf hfc H hH hh x y
  have hJ := (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).2.2
  have he (i j : Fin m) :
      |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential f)) y)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖x - y‖ ^ α := by
    have ht (z : EuclideanSpace ℝ (Fin m)) :
        Tendsto (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) :=
      clm_apply_tendsto (clm_apply_tendsto (hJ.tendsto_at z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
    change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ (newtonianPotential f)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
    apply le_of_tendsto ((ht x).sub (ht y)).abs
    filter_upwards with k
    have hentry := euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) y) i j
    exact hentry.trans (hc (smoothData (standardMollifier m k) f)
      ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hasCompactSupport_smoothData _ f hfc)
      H hH (smoothData_holder _ f hf hh) y x)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential f)) y)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C * H * ‖x - y‖ ^ α :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = _ := by simp; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonHolder ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.LowerHolder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
theorem holder_of_bounded_lipschitz
    {E F : Type 0} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hu : ∀ x, ‖f x‖ ≤ U)
    (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ∀ x y, ‖f x - f y‖ ≤ (L + 2 * U) * ‖x - y‖ ^ α := by
  intro x y
  by_cases hd : ‖x - y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x - y)) hd hα1
    calc
      _ ≤ L * ‖x - y‖ := hl x y
      _ ≤ L * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hp hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x - f y‖ ≤ 2 * U := (norm_sub_le _ _).trans (by linarith [hu x, hu y])
    calc
      _ ≤ 2 * U := hb
      _ ≤ 2 * U * ‖x - y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
theorem compact_C1_holder
    {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, (∀ x, ‖f x‖ ≤ C) ∧ (∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by
  obtain ⟨U, hu⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hl⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hf.fderiv_right (m := 0) (by norm_num)).continuous)
  have hU : 0 ≤ U := (norm_nonneg (f 0)).trans (hu 0)
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ f 0)).trans (hl 0)
  have hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hl z)
      (mem_univ y) (mem_univ x)
  refine ⟨L + 2 * U + 1, by positivity, ?_, ?_⟩
  · intro x
    exact (hu x).trans (by linarith)
  · intro x y
    exact (holder_of_bounded_lipschitz f hα hα1 hU hL hu hLip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderExt ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance extFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance extSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
theorem value_injective (hKΩ : K ⊆ closure Ω) :
    Function.Injective (C2Holder.value (F := F) (hΩK := hΩK) (α := α)) := by
  intro f g hfg
  have hG : EqOn (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (C2Holder.firstDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_value_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_value_extension g hx).fderiv, hfg]
  have hGK := hG.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative f))
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative g)) hΩK hKΩ
  have hGval : C2Holder.firstDerivative f = C2Holder.firstDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hGK x.property
  have hH : EqOn (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_first_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_first_extension g hx).fderiv, hGval]
  have hHK := hH.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) hΩK hKΩ
  have hHval : C2Holder.secondDerivative f = C2Holder.secondDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hHK x.property
  apply Subtype.ext
  apply Prod.ext hfg
  apply Prod.ext hGval
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective hHval
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_holder_bounds {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Continuous f → HasCompactSupport f →
      Function.support f ⊆ ball 0 R → ∀ N, 0 ≤ N →
      (∀ x, |f x| ≤ N) → (∀ x y, |f x - f y| ≤ N * ‖x - y‖ ^ α) →
      (∀ x, |newtonianPotential f x| ≤ C * N) ∧
      (∀ x, ‖fderiv ℝ (newtonianPotential f) x‖ ≤ C * N) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * N) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) y‖ ≤ C * N * ‖x - y‖ ^ α) := by
  obtain ⟨B, hB, hb⟩ := newtonianPotential_hessian_bound hm hα
  obtain ⟨S, hS, hs⟩ := newtonianPotential_holder_hessian hm hα hα1
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (1 + R))
  let B₀ := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 + V
  let B₂ := (m : ℝ) * m * B * (3 + 2 * V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ B₀ := add_nonneg (rieszBallMass_nonneg volume 2) hV
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  refine ⟨3 * B₀ + 2 * B₂ + S + 1, by positivity, ?_⟩
  intro f hf hfc hsupport N hN hu hh
  have hsupport' : Function.support f ⊆ ball 0 (1 + R) :=
    hsupport.trans (ball_subset_ball (by linarith))
  have hI : (∫ x, |f x|) ≤ V * N := integral_abs_le_of_support_ball f hsupport' hu
  have hzero (x) : |newtonianPotential f x| ≤ B₀ * N := by
    have h := newtonianPotential_bound hm f (hf.integrable_of_hasCompactSupport hfc) hN hu hI x
    dsimp only [B₀]
    nlinarith
  have hreg := newtonianPotential_C2_limit hm f hf hfc hN hα hα1 hh
  have htwo (x) : ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ B₂ * N := by
    have hentry (i j : Fin m) :
        |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
          B * (3 + 2 * V) * N := by
      have ht := clm_apply_tendsto (clm_apply_tendsto (hreg.2.2.tendsto_at x)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
      apply le_of_tendsto ht.abs
      filter_upwards with k
      have hrad : (standardMollifier m k).rOut ^ α ≤ 1 :=
        Real.rpow_le_one (le_of_lt (standardMollifier m k).rOut_pos)
          (pow_le_one₀ (by norm_num) (by norm_num)) hα.le
      have hus (z) : |smoothData (standardMollifier m k) f z| ≤ 2 * N := by
        have he := smoothData_error (standardMollifier m k) f hf hN hα.le hh z
        have hle := mul_le_mul_of_nonneg_left hrad hN
        have ht := abs_add_le (smoothData (standardMollifier m k) f z - f z) (f z)
        rw [sub_add_cancel] at ht
        linarith [hu z]
      have hss : Function.support (smoothData (standardMollifier m k) f) ⊆ ball 0 (1 + R) := by
        apply (support_smoothData_subset_ball _ f hsupport).trans
        apply ball_subset_ball
        have hk : (standardMollifier m k).rOut ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have his : (∫ z, |smoothData (standardMollifier m k) f z|) ≤ V * (2 * N) :=
        integral_abs_le_of_support_ball _ hss hus
      have hess := hb (smoothData (standardMollifier m k) f)
        ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hasCompactSupport_smoothData _ f hfc)
        N (2 * N) (V * (2 * N)) hN (by positivity) (by positivity)
        (smoothData_holder _ f hf hh) hus his x
      exact (euclidean_bilinear_entry_le_norm _ i j).trans (hess.trans (by ring_nf; rfl))
    calc
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
        euclidean_bilinear_norm_le_sum _
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, B * (3 + 2 * V) * N :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
      _ = B₂ * N := by simp [B₂]; ring
  have hone := gradient_bound_of_function_hessian_bound _ hreg.1
    (mul_nonneg hB₀ hN) (mul_nonneg hB₂ hN) hzero htwo
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hzero x).trans (mul_le_mul_of_nonneg_right (by linarith) hN)
  · intro x
    exact (hone x).trans (by nlinarith)
  · intro x
    exact (htwo x).trans (mul_le_mul_of_nonneg_right (by linarith) hN)
  · intro x y
    exact (hs f hf hfc N hN hh x y).trans (by gcongr; linarith)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachData ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    Submodule ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]
public abbrev SupportedHolder (m : ℕ) (α R : ℝ) := ↥(supportedHolderSubmodule m α R)
public instance instSupportedHolderNormedGroup (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (SupportedHolder m α R) := inferInstance
public instance instSupportedHolderNormedSpace (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (SupportedHolder m α R) := inferInstance
theorem isClosed_supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    IsClosed (supportedHolderSubmodule m α R : Set (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)) := by
  change IsClosed {f : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α |
    ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_eq ((OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).continuous.comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous) continuous_const
public instance (m : ℕ) (α R : ℝ) : CompleteSpace (SupportedHolder m α R) :=
  (isClosed_supportedHolderSubmodule m α R).isComplete.completeSpace_coe
namespace SupportedHolder
variable {m : ℕ} {α R : ℝ}
public def value (f : SupportedHolder m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val
theorem continuous (f : SupportedHolder m α R) : Continuous (SupportedHolder.value f) :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val).continuous
theorem support_subset (f : SupportedHolder m α R) :
    Function.support (SupportedHolder.value f) ⊆ closedBall 0 R := by
  intro x hx
  by_contra hc
  exact hx (f.property x hc)
theorem hasCompactSupport (f : SupportedHolder m α R) : HasCompactSupport (SupportedHolder.value f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) (SupportedHolder.support_subset f)
theorem support_subset_ball (f : SupportedHolder m α R) :
    Function.support (SupportedHolder.value f) ⊆ ball 0 (R + 1) :=
  (SupportedHolder.support_subset f).trans (closedBall_subset_ball (by linarith))
theorem norm_value_le (f : SupportedHolder m α R) (x) : |SupportedHolder.value f x| ≤ ‖f‖ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f.val x
theorem holder (f : SupportedHolder m α R) (x y) :
    |SupportedHolder.value f x - SupportedHolder.value f y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
  change |OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x - OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val y| ≤ ‖f.val‖ * ‖x - y‖ ^ α
  simpa only [SupportedHolder.value, Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val x y
@[simp] theorem value_add (f g : SupportedHolder m α R) : SupportedHolder.value (f + g) = SupportedHolder.value f + SupportedHolder.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : SupportedHolder m α R) : SupportedHolder.value (c • f) = c • SupportedHolder.value f := rfl
end SupportedHolder
public abbrev GlobalC2Holder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α
public instance instGlobalC2HolderNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance
public instance instGlobalC2HolderNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachInverse ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Laplacian
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance inverseFirstNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseFirstNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseSecondNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseSecondNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseGlobalNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance
local instance inverseGlobalNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance
theorem newtonianPotential_add {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    newtonianPotential (f + g) = newtonianPotential f + newtonianPotential g := by
  funext x
  simp only [newtonianPotential, Pi.add_apply, mul_add]
  exact integral_add (newtonianPotential_integrable hm f hf hfc x)
    (newtonianPotential_integrable hm g hg hgc x)
theorem newtonianPotential_smul {m : ℕ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    newtonianPotential (c • f) = c • newtonianPotential f := by
  funext x
  simp only [newtonianPotential, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _
theorem exists_newtonianHolder_operator {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ T : SupportedHolder m α R →L[ℝ] GlobalC2Holder m α,
      ∀ f x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (T f) ⟨x, mem_univ x⟩ = newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_holder_bounds hm hα hα1 (R + 1)
  have hlift (f : SupportedHolder m α R) :
      ∃ u : GlobalC2Holder m α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩ = newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x) ∧
        ‖u‖ ≤ C * ‖f‖ := by
    have hb := hc (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) f.continuous f.hasCompactSupport
      f.support_subset_ball ‖f‖ (norm_nonneg f) f.norm_value_le f.holder
    have hreg := (newtonianPotential_C2_limit hm (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) f.continuous
      f.hasCompactSupport (norm_nonneg f) hα hα1 f.holder).1
    let u : GlobalC2Holder m α := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ Subset.rfl hα.le
      (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f)) hreg
      (fun x _ => hb.1 x) (fun x _ => hb.2.1 x) (fun x _ => hb.2.2.1 x)
      (fun x _ y _ => by simpa only [dist_eq_norm] using hb.2.2.2 x y)
    refine ⟨u, fun x => rfl, ?_⟩
    apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα.le (mul_nonneg hC.le (norm_nonneg f))
    · intro x
      exact hb.1 x
    · intro x
      exact hb.2.1 x
    · intro x
      exact hb.2.2.1 x
    · intro x y
      change ‖fderiv ℝ (fderiv ℝ (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f))) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f))) y‖ ≤
          C * ‖f‖ * (dist x y) ^ α
      simpa only [Subtype.dist_eq, dist_eq_norm] using! hb.2.2.2 x y
  choose u hu hn using hlift
  have hinj : Function.Injective (OAI.Analysis.Normed.Function.Holder.C2Holder.value (F := ℝ)
      (hΩK := (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl)) (α := α)) :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective (by simp)
  let T : SupportedHolder m α R →ₗ[ℝ] GlobalC2Holder m α := {
    toFun := u
    map_add' := by
      intro f g
      apply hinj
      apply BoundedContinuousFunction.ext
      intro x
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value (u (f + g)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.value (u f) x + OAI.Analysis.Normed.Function.Holder.C2Holder.value (u g) x
      rw [hu, hu, hu, OAI.Analysis.PDE.Schauder.SupportedHolder.value_add,
        newtonianPotential_add (show 1 ≤ m by omega) _ _ f.continuous g.continuous f.hasCompactSupport g.hasCompactSupport]
      rfl
    map_smul' := by
      intro c f
      apply hinj
      apply BoundedContinuousFunction.ext
      intro x
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value (u (c • f)) x = c * OAI.Analysis.Normed.Function.Holder.C2Holder.value (u f) x
      rw [hu, hu, OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul, newtonianPotential_smul]
      rfl }
  refine ⟨T.mkContinuous C (fun f => hn f), ?_⟩
  intro f x
  exact hu f x
public def newtonianHolderOperator {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (exists_newtonianHolder_operator hm hα hα1 R).choose
public def poissonHolderOperator {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (newtonianHolderOperator (m := m) (by omega) hα hα1 R).comp
    ((poissonNormalization m)⁻¹ • ContinuousLinearMap.id ℝ (SupportedHolder m α R))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Coefficient ===
section
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public abbrev EuclideanHessian (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
public instance instEuclideanHessianNormedGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
public instance instEuclideanHessianNormedSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
public instance instEuclideanHessianFunctionalNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
public instance instEuclideanHessianFunctionalNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
public def globalC2Value {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩
public def globalHessianHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    GlobalC2Holder m α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α :=
  (holderIsometricPullback hα (fun x => (⟨x, mem_univ x⟩ : (univ : Set (EuclideanSpace ℝ (Fin m)))))
    (fun _ _ => rfl)).comp OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM
theorem norm_globalHessianHolder_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (u : GlobalC2Holder m α) :
    ‖globalHessianHolder hα u‖ ≤ ‖u‖ :=
  (norm_holderIsometricPullback_le hα
    (fun x => (⟨x, mem_univ x⟩ : (univ : Set (EuclideanSpace ℝ (Fin m)))))
    (fun _ _ => rfl) (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM u)).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le u)
public def supportedCoefficientAction {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    GlobalC2Holder m α →L[ℝ] SupportedHolder m α R := by
  let A := (OAI.Analysis.Normed.Function.Holder.HolderMap.actionCLM hα a).comp (globalHessianHolder hα)
  refine A.codRestrict (supportedHolderSubmodule m α R) ?_
  intro u x hx
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x) = 0
  rw [ha x hx]
  rfl
theorem norm_supportedCoefficientAction_le {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (u : GlobalC2Holder m α) :
    ‖supportedCoefficientAction hα a ha u‖ ≤ 2 * ‖a‖ * ‖u‖ := by
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα a (globalHessianHolder hα u)‖ ≤ 2 * ‖a‖ * ‖u‖
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα a (globalHessianHolder hα u)).trans
    (mul_le_mul_of_nonneg_left (norm_globalHessianHolder_le hα u) (by positivity))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixFunctional ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance functionalMatrixNormedGroup (m : ℕ) :
    NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance functionalMatrixNormedSpace (m : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public def matrixHessianFunctional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanHessian m →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun B := ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := by
      intro B C
      simp only [add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c B
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring }
    (∑ i : Fin m, ∑ j : Fin m, |A i j|) (by
      intro B
      change |∑ i : Fin m, ∑ j : Fin m,
        A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
      calc
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * ‖B‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (euclidean_bilinear_entry_le_norm B i j) (abs_nonneg _)
        _ = _ := by simp only [Finset.sum_mul])
theorem matrixHessianFunctional_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : EuclideanHessian m) :
    matrixHessianFunctional A B = ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
theorem norm_matrixHessianFunctional_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixHessianFunctional A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  have hb : ‖matrixHessianFunctional A‖ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  apply hb.trans
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Matrix.norm_entry_le_entrywise_sup_norm A
    _ = _ := by simp; ring
public def matrixHessianFunctionalCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (EuclideanHessian m →L[ℝ] ℝ) :=
  LinearMap.mkContinuous {
    toFun := matrixHessianFunctional
    map_add' := by
      intro A B
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.add_apply, add_mul,
        add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_apply, Finset.mul_sum, mul_assoc] }
    ((m : ℝ) * m) norm_matrixHessianFunctional_le
public def matrixCoefficientField {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixHessianFunctionalCLM m) A
theorem norm_matrixCoefficientField_le {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    ‖matrixCoefficientField A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  change max ‖(matrixHessianFunctionalCLM m).compLeftContinuousBounded _ A.val.1‖
    ‖(matrixHessianFunctionalCLM m).compLeftContinuousBounded _ A.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖matrixHessianFunctional (A.val.1 x)‖ ≤ _
    exact (norm_matrixHessianFunctional_le _).trans
      (mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A x) (by positivity))
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro q
    change ‖matrixHessianFunctional (A.val.2 q)‖ ≤ _
    exact (norm_matrixHessianFunctional_le _).trans
      (mul_le_mul_of_nonneg_left
        ((A.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (by positivity))
theorem matrixCoefficientField_zero {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixCoefficientField A) x = 0 := by
  change matrixHessianFunctionalCLM m (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) = 0
  rw [hx, map_zero]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decay ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MaximumInfinity ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixMaximum ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Neumann ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def oneSubInverse (K : E →L[ℝ] E) (hK : ‖K‖ < 1) : E →L[ℝ] E :=
  ↑((Units.oneSub K hK)⁻¹)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PerturbationInverse ===
section
noncomputable section
open Set Metric Laplacian
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def coefficientFeedback {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    SupportedHolder m α R →L[ℝ] SupportedHolder m α R :=
  (supportedCoefficientAction hα.le a ha).comp (poissonHolderOperator hm hα hα1 R)
theorem norm_coefficientFeedback_le {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    ‖coefficientFeedback hm hα hα1 a ha‖ ≤ 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖supportedCoefficientAction hα.le a ha (poissonHolderOperator hm hα hα1 R f)‖ ≤ _
  calc
    _ ≤ 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R f‖ :=
      norm_supportedCoefficientAction_le hα.le a ha _
    _ ≤ 2 * ‖a‖ * (‖poissonHolderOperator hm hα hα1 R‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left ((poissonHolderOperator hm hα hα1 R).le_opNorm f) (by positivity)
    _ = _ := by ring
public def smallCoefficientSolutionOperator {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (poissonHolderOperator hm hα hα1 R).comp
    (oneSubInverse (coefficientFeedback hm hα hα1 a ha)
      ((norm_coefficientFeedback_le hm hα hα1 a ha).trans_lt hsmall))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixInverse ===
section
noncomputable section
open Set Metric Filter Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem matrixCoefficient_small {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1) :
    2 * ‖matrixCoefficientField B‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1 := by
  apply lt_of_le_of_lt _ hsmall
  gcongr
  exact norm_matrixCoefficientField_le B
public def smallMatrixSolutionOperator {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  smallCoefficientSolutionOperator hm hα hα1 (matrixCoefficientField B)
    (fun x hx => matrixCoefficientField_zero B x (hB x hx))
    (matrixCoefficient_small hm hα hα1 B hsmall)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CutoffEquation ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def compactC1Holder {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let C := (compact_C1_holder f hf hfc hα hα1).choose
  have hsup := (compact_C1_holder f hf hfc hα hα1).choose_spec.2.1
  have hholder := (compact_C1_holder f hf hfc hα hα1).choose_spec.2.2
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C hsup)
    (by
      intro x y
      change ‖f x - f y‖ ≤ _
      simpa only [dist_eq_norm] using hholder x y)
public def cutoffCommutatorEntry {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (v w x : E) : ℝ :=
  u x * fderiv ℝ (fderiv ℝ χ) x v w +
  fderiv ℝ χ x v * fderiv ℝ u x w + fderiv ℝ u x v * fderiv ℝ χ x w
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CutoffHolder ===
section
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def dilatedDifference {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : E → F) (x₀ : E) (r : ℝ) (x : E) : F :=
  f x₀ - f (x₀ + r • x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Affine ===
section
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def holderAffinePullback {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + r • x, continuous_const.add (continuous_const.smul continuous_id)⟩
  let b : E →ᵇ F := (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous φ
  refine OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b (C := ‖f‖ * |r| ^ α) ?_
  intro x y
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)‖ ≤ _
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by rw [smul_sub]; abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h
  rw [dist_eq_norm]
  exact h.trans_eq (by ring)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Weak.CalculusWeakDifference ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak
public def differenceQuotient {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (h : ℝ) (u : E → F) (x : E) : F :=
  h⁻¹ • (u (x + h • v) - u x)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Difference ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddRightInvariant]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Pairing ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X V : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.TestSupport ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
variable {X : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem hasCompactSupport_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (OAI.Analysis.PDE.Variational.cellGradient u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun L ↦ WithLp.toLp 2 (fun i ↦ L (Pi.single i 1))
  have ht : T 0 = 0 := by ext i; simp [T]
  exact hd.comp_left ht
public def WeakDivergenceEquation (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) : Prop :=
  ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      (∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) = ∫ x, f x * φ x
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LocalEquation ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) : CellCoordinates m → CellVectors m :=
  cellZeroExtension a b (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ExtensionMap ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ} {H : Type 0} [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [NormedSpace ℝ H] in
theorem cellZeroExtension_add (a b : CellCoordinates m)
    (f g : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtension a b (f+g) =ᵐ[volume] cellZeroExtension a b f + cellZeroExtension a b g := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add f g)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa [cellZeroExtension, hxc] using hx hxc
  · simp [cellZeroExtension, hxc]
theorem cellZeroExtension_smul (a b : CellCoordinates m) (c : ℝ)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtension a b (c • f) =ᵐ[volume] c • cellZeroExtension a b f := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c f)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa [cellZeroExtension, hxc] using hx hxc
  · simp [cellZeroExtension, hxc]
public def cellZeroExtensionLinear (a b : CellCoordinates m) :
    Lp H 2 (volume.restrict (Icc a b)) →ₗ[ℝ] Lp H 2 (volume : Measure (CellCoordinates m)) where
  toFun f := (memLp_cellZeroExtension a b f).toLp (cellZeroExtension a b f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (cellZeroExtension_add a b f g)
  map_smul' c f := by
    change _ = c • (memLp_cellZeroExtension a b f).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (cellZeroExtension_smul a b c f)
theorem norm_cellZeroExtensionLinear (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : ‖cellZeroExtensionLinear a b f‖ = ‖f‖ := by
  change ‖(memLp_cellZeroExtension a b f).toLp (cellZeroExtension a b f)‖ = ‖f‖
  rw [Lp.norm_toLp, cellZeroExtension, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc,
    Lp.norm_def]
public def cellZeroExtensionL2 (a b : CellCoordinates m) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume : Measure (CellCoordinates m)) :=
  (cellZeroExtensionLinear a b).mkContinuous 1 (fun f ↦ by
    rw [norm_cellZeroExtensionLinear, one_mul])
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.DifferenceBound ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.L2 ===
section
noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
variable {X V : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) [μ.IsAddRightInvariant]
public def translateL2 (a : X) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ x + a)
    (measurePreserving_add_right μ a)).toContinuousLinearMap
public def differenceQuotientL2 (v : X) (h : ℝ) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  h⁻¹ • (translateL2 μ (h • v) - ContinuousLinearMap.id ℝ (Lp V 2 μ))
variable [CompleteSpace V] [SFinite μ]
  [SecondCountableTopology X]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.H1 ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) ×
    Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
public def smoothH1Pair (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : H1Pair m :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hs).toLp u,
    ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)).toLp (OAI.Analysis.PDE.Variational.cellGradient u)⟩
public def smoothH1Graph (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Set (H1Pair m) :=
  {p | ∃ (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ smoothH1Pair u hu hs = p}
public def H1Zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Set (H1Pair m) := closure (smoothH1Graph Ω)
theorem smoothH1Pair_value_ae (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : (smoothH1Pair u hu hs).1 =ᵐ[volume] u :=
  (hu.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
theorem smoothH1Pair_gradient_ae (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : (smoothH1Pair u hu hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
  ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)).coeFn_toLp
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Multiplier ===
section
noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type 0} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
theorem fieldMultiplier_memLp (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    MemLp (fun x ↦ A x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le_mul
  · have hc : Continuous (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable u))
  · filter_upwards [hM] with x hx
    exact ((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
public def fieldMultiplier (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) : Lp F 2 μ :=
  (fieldMultiplier_memLp A hA hM u).toLp (fun x ↦ A x (u x))
theorem fieldMultiplier_ae (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    fieldMultiplier A hA hM u =ᵐ[μ] fun x ↦ A x (u x) :=
  (fieldMultiplier_memLp A hA hM u).coeFn_toLp
theorem norm_fieldMultiplier_le (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    ‖fieldMultiplier A hA hM u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fieldMultiplier_ae A hA hM u, hM] with x hx hAx
  rw [hx]
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))
public def fieldMultiplierLinear (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun := fieldMultiplier A hA hM
  map_add' u w := by
    apply Lp.ext
    filter_upwards [fieldMultiplier_ae A hA hM (u + w), fieldMultiplier_ae A hA hM u,
      fieldMultiplier_ae A hA hM w, Lp.coeFn_add u w,
      Lp.coeFn_add (fieldMultiplier A hA hM u) (fieldMultiplier A hA hM w)]
      with x hsum hu hw hadd hout
    simp only [hsum, hout, hu, hw, hadd, Pi.add_apply, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [fieldMultiplier_ae A hA hM (c • u), fieldMultiplier_ae A hA hM u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (fieldMultiplier A hA hM u)]
      with x hsmul hu hin hout
    simp only [hsmul, hout, hu, hin, Pi.smul_apply, map_smul, RingHom.id_apply]
public def fieldMultiplierCLM (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (fieldMultiplierLinear A hA hM).mkContinuous M (norm_fieldMultiplier_le A hA hM)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Cutoff ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {X V : Type 0} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure X}
public def scalarField (η : X → ℝ) (x : X) : V →L[ℝ] V :=
  η x • ContinuousLinearMap.id ℝ V
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem continuous_scalarField {η : X → ℝ} (hη : Continuous η) :
    Continuous (scalarField (V := V) η) := hη.smul continuous_const
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_scalarField_le (η : X → ℝ) (x : X) :
    ‖scalarField (V := V) η x‖ ≤ |η x| := by
  rw [scalarField, norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
    (abs_nonneg (η x))
public def cutoffL2 (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  fieldMultiplierCLM (scalarField η) (continuous_scalarField hη).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_scalarField_le η x).trans (hM x))
public def vectorField (g : X → V) (x : X) : ℝ →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (g x)
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem continuous_vectorField {g : X → V} (hg : Continuous g) :
    Continuous (vectorField g) := by
  unfold vectorField
  fun_prop
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_vectorField_le (g : X → V) (x : X) :
    ‖vectorField g x‖ ≤ ‖g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro c
  simp [vectorField, norm_smul, mul_comm]
public def vectorProductL2 (g : X → V) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp V 2 μ :=
  fieldMultiplierCLM (vectorField g) (continuous_vectorField hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_vectorField_le g x).trans (hM x))
variable {m : ℕ}
public def cutoffH1Pair (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) :
    H1Pair m →L[ℝ] H1Pair m :=
  ((cutoffL2 η hη.continuous hM).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((cutoffL2 η hη.continuous hM).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK).comp
        (ContinuousLinearMap.fst ℝ _ _))
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LocalH1 ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
public def periodicH1Pair (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] OAI.Analysis.PDE.Weak.H1Pair m :=
  ((cellZeroExtensionL2 a b).comp (periodicValue a b Ω P)).prod
    ((cellZeroExtensionL2 a b).comp (testGradientMap a b Ω P).range.topologicalClosure.subtypeL)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LocalizedEquation ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.TestDecomposition ===
section
open Set _root_.MeasureTheory
open scoped ContDiff Manifold
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.EquationLocality ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CompletionIsometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {T H K : Type 0} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
public def completionMap (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K) :
    GradientCompletion g →L[ℝ] GradientCompletion h :=
  completedValue g (testGradient h)
omit [CompleteSpace H] in
theorem completionMap_test (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖≤‖g t‖) (t : T) :
    completionMap g h (testGradient g t) = testGradient h t := by
  apply completedValue_testGradient (C := 1)
  intro t
  change ‖h t‖≤1*‖g t‖
  simpa only [one_mul] using hnorm t
omit [CompleteSpace H] in
theorem completionMap_norm (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (u : GradientCompletion g) :
    ‖completionMap g h u‖=‖u‖ := by
  have heq := (denseRange_testGradient g).equalizer
    ((completionMap g h).continuous.norm) continuous_norm
    (funext fun t ↦ by
      rw [Function.comp_apply, completionMap_test g h (fun t ↦ (hnorm t).le)]
      exact hnorm t)
  exact congrFun heq u
theorem completionMap_inverse (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (u : GradientCompletion g) :
    completionMap h g (completionMap g h u)=u := by
  have heq := (denseRange_testGradient g).equalizer
    ((completionMap h g).continuous.comp (completionMap g h).continuous) continuous_id
    (funext fun t ↦ by
      simp only [Function.comp_apply, completionMap_test g h (fun t ↦ (hnorm t).le),
        completionMap_test h g (fun t ↦ (hnorm t).ge), id_eq])
  exact congrFun heq u
public def completionIsometry (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) : GradientCompletion g ≃ₗᵢ[ℝ] GradientCompletion h where
  toLinearEquiv :=
    { (completionMap g h).toLinearMap with
      invFun := completionMap h g
      left_inv := completionMap_inverse g h hnorm
      right_inv := completionMap_inverse h g (fun t ↦ (hnorm t).symm) }
  norm_map' := completionMap_norm g h hnorm
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.FundamentalDomain ===
section
open Set _root_.MeasureTheory
open scoped Pointwise
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public abbrev CoordinatePeriodGroup (J : Finset (Fin (m+1))) (L : CellCoordinates m) :=
  ↥(coordinatePeriodShift J L).range
public def periodicStrip (J : Finset (Fin (m+1))) (a L : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i∈J, a i ≤ x i ∧ x i < a i + L i}
theorem measurableSet_periodicStrip (J : Finset (Fin (m+1)))
    (a L : CellCoordinates m) : MeasurableSet (periodicStrip J a L) := by
  simp only [periodicStrip, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)
theorem unique_integer_shift (a x L : ℝ) (hL : 0<L) :
    ∃! k : ℤ, a ≤ (k:ℝ)*L+x ∧ (k:ℝ)*L+x < a+L := by
  refine ⟨-⌊(x-a)/L⌋, ?_, ?_⟩
  · have h₀ := Int.floor_le ((x-a)/L)
    have h₁ := Int.lt_floor_add_one ((x-a)/L)
    have heq : (x-a)/L*L = x-a := div_mul_cancel₀ _ hL.ne'
    have h₂ := mul_le_mul_of_nonneg_right h₀ hL.le
    have h₃ := mul_lt_mul_of_pos_right h₁ hL
    simp only [Int.cast_neg]
    constructor <;> nlinarith
  · intro k hk
    have heq : (x-a)/L*L = x-a := div_mul_cancel₀ _ hL.ne'
    have hf : ⌊(x-a)/L⌋ = -k := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_neg]
      constructor
      · apply (mul_le_mul_iff_left₀ hL).mp
        nlinarith [hk.1]
      · apply (mul_lt_mul_iff_left₀ hL).mp
        nlinarith [hk.2]
    omega
theorem isAddFundamentalDomain_periodicStrip (J : Finset (Fin (m+1)))
    (a L : CellCoordinates m) (hL : ∀ i∈J, 0<L i) :
    IsAddFundamentalDomain (CoordinatePeriodGroup J L) (periodicStrip J a L) volume := by
  apply IsAddFundamentalDomain.mk' (measurableSet_periodicStrip J a L).nullMeasurableSet
  intro x
  let z : J → ℤ := fun i ↦ (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose
  have hz (i : J) : a i ≤ (z i:ℝ)*L i+x i ∧ (z i:ℝ)*L i+x i<a i+L i :=
    (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose_spec.1
  refine ⟨⟨coordinatePeriodShift J L z, z, rfl⟩, ?_, ?_⟩
  · intro i hi
    change a i ≤ (coordinatePeriodShift J L z + x) i ∧
      (coordinatePeriodShift J L z + x) i < a i+L i
    simp only [Pi.add_apply]
    rw [show coordinatePeriodShift J L z i = (z ⟨i,hi⟩:ℝ)*L i from
      coordinatePeriodShift_apply J L z ⟨i,hi⟩]
    exact hz ⟨i,hi⟩
  · rintro ⟨g, w, rfl⟩ hg
    have hw : w = z := by
      funext i
      apply (unique_integer_shift (a i) (x i) (L i) (hL i i.property)).choose_spec.2
      specialize hg i i.property
      change a i ≤ (coordinatePeriodShift J L w + x) i ∧
        (coordinatePeriodShift J L w + x) i < a i+L i at hg
      simpa only [Pi.add_apply, coordinatePeriodShift_apply] using hg
    apply Subtype.ext
    exact congrArg (coordinatePeriodShift J L) hw
theorem periodicStrip_integral_eq {H : Type 0} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a c L : CellCoordinates m) (hL : ∀ i∈J, 0<L i)
    (f : CellCoordinates m → H)
    (hf : ∀ z x, f (x+coordinatePeriodShift J L z)=f x) :
    (∫ x in periodicStrip J a L, f x) = ∫ x in periodicStrip J c L, f x := by
  have hcount : (Set.range (coordinatePeriodShift J L)).Countable := Set.countable_range _
  let : Countable (CoordinatePeriodGroup J L) := hcount.to_subtype
  let : VAddInvariantMeasure (CoordinatePeriodGroup J L) (CellCoordinates m) volume :=
    ⟨fun g s _ ↦ measure_preimage_add _ _ _⟩
  apply (isAddFundamentalDomain_periodicStrip J a L hL).setIntegral_eq
    (isAddFundamentalDomain_periodicStrip J c L hL)
  rintro ⟨g, z, rfl⟩ x
  change f (coordinatePeriodShift J L z+x)=f x
  simpa only [add_comm] using hf z x
public def transverseBox (J : Finset (Fin (m+1))) (a b : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i, i∉J → a i≤x i ∧ x i≤b i}
theorem measurableSet_transverseBox (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) : MeasurableSet (transverseBox J a b) := by
  simp only [transverseBox, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
theorem transverseBox_add_shift (J : Finset (Fin (m+1)))
    (a b L : CellCoordinates m) (z : J→ℤ) (x : CellCoordinates m) :
    x+coordinatePeriodShift J L z ∈ transverseBox J a b ↔ x∈transverseBox J a b := by
  have hz (i : Fin (m+1)) (hi : i∉J) : coordinatePeriodShift J L z i=0 := by
    change (if hi : i∈J then (z ⟨i,hi⟩:ℝ)*L i else 0)=0
    simp only [dif_neg hi]
  simp only [transverseBox, Set.mem_ofPred_eq, Pi.add_apply]
  constructor <;> intro h i hi <;> simpa only [hz i hi, add_zero] using h i hi
theorem transverseBox_inter_periodicStrip_ae (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) :
    (transverseBox J a b ∩ periodicStrip J a (b-a) : Set (CellCoordinates m)) =ᵐ[volume] Icc a b := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (ae_cellInterior a b)
  filter_upwards [h] with x hx
  apply propext
  constructor
  · intro hmem
    constructor <;> intro i <;> by_cases hi : i∈J
    · exact (hmem.2 i hi).1
    · exact (hmem.1 i hi).1
    · have := (hmem.2 i hi).2; simp only [Pi.sub_apply] at this; linarith
    · exact (hmem.1 i hi).2
  · intro hmem
    refine ⟨fun i _ ↦ ⟨hmem.1 i,hmem.2 i⟩, ?_⟩
    intro i _
    exact ⟨hmem.1 i, by simpa only [Pi.sub_apply, add_sub_cancel] using (hx hmem i).2⟩
theorem integral_transverseBox_indicator_strip {H : Type 0}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (f : CellCoordinates m→H) :
    (∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x) =
      ∫ x in Icc a b, f x := by
  rw [integral_indicator (measurableSet_transverseBox J a b),
    Measure.restrict_restrict (measurableSet_transverseBox J a b),
    Measure.restrict_congr_set (transverseBox_inter_periodicStrip_ae J a b)]
theorem periodic_cell_integral_eq {H : Type 0} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→H)
    (hf : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    (∫ x in Icc a b, f x) = ∫ x in Icc c d, f x := by
  have ht : transverseBox J c d=transverseBox J a b := by
    ext x
    constructor <;> intro hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
  have hp (z : J→ℤ) (x : CellCoordinates m) :
      (transverseBox J a b).indicator f (x+coordinatePeriodShift J (b-a) z)=
        (transverseBox J a b).indicator f x := by
    have hm := transverseBox_add_shift J a b (b-a) z x
    by_cases hx : x∈transverseBox J a b
    · simp only [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), hf]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  calc
    _ = ∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x :=
      (integral_transverseBox_indicator_strip J a b f).symm
    _ = ∫ x in periodicStrip J c (b-a), (transverseBox J a b).indicator f x :=
      periodicStrip_integral_eq J a c (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)) _ hp
    _ = _ := by
      rw [← hlen, ← ht]
      exact integral_transverseBox_indicator_strip J c d f
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CellIsometry ===
section
open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem cellGradient_periodic {u : CellCoordinates m→ℝ} {p : CellCoordinates m}
    (h : ∀ x, u (x+p)=u x) (x : CellCoordinates m) :
    cellGradient u (x+p)=cellGradient u x := by
  have heq : (fun x ↦ u (x+p))=u := funext h
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := x) p
  rw [heq] at hd
  ext i
  simp only [cellGradient_apply, hd]
theorem norm_testGradientMap_cell_eq
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (u : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    ‖testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u‖ =
      ‖testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u‖ := by
  have hs : ‖testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u‖^2 =
      ‖testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u‖^2 := by
    change ‖cellToL2 c d (cellGradient u) (continuous_cellGradient (periodicTest_contDiff_one u))‖^2 =
      ‖cellToL2 a b (cellGradient u) (continuous_cellGradient (periodicTest_contDiff_one u))‖^2
    rw [norm_sq_cellToL2, norm_sq_cellToL2]
    apply (periodic_cell_integral_eq J a b c d hL hlen ha hb _ _).symm
    intro z x
    rw [cellGradient_periodic (u.property.2.2 _ ⟨z,rfl⟩)]
  nlinarith [norm_nonneg (testGradientMap c d Ω (coordinatePeriodSet J (b-a)) u),
    norm_nonneg (testGradientMap a b Ω (coordinatePeriodSet J (b-a)) u)]
public def periodicCellIsometry
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)) ≃ₗᵢ[ℝ]
      PeriodicH10 c d Ω (coordinatePeriodSet J (b-a)) :=
  completionIsometry _ _ (norm_testGradientMap_cell_eq J a b c d hL hlen ha hb Ω)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CellEquation ===
section
open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def testCoefficientPairing (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ : PeriodicTests Ω P) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM (testGradientMap a b Ω P φ)).comp
    (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CellLIntegral ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem periodicStrip_lintegral_eq
    (J : Finset (Fin (m+1))) (a c L : CellCoordinates m) (hL : ∀ i∈J, 0<L i)
    (f : CellCoordinates m → ℝ≥0∞)
    (hf : ∀ z x, f (x+coordinatePeriodShift J L z)=f x) :
    (∫⁻ x in periodicStrip J a L, f x) = ∫⁻ x in periodicStrip J c L, f x := by
  have hcount : (Set.range (coordinatePeriodShift J L)).Countable := Set.countable_range _
  let : Countable (CoordinatePeriodGroup J L) := hcount.to_subtype
  let : VAddInvariantMeasure (CoordinatePeriodGroup J L) (CellCoordinates m) volume :=
    ⟨fun g s _ ↦ measure_preimage_add _ _ _⟩
  apply (isAddFundamentalDomain_periodicStrip J a L hL).setLIntegral_eq
    (isAddFundamentalDomain_periodicStrip J c L hL) f
  rintro ⟨g, z, rfl⟩ x
  change f (coordinatePeriodShift J L z+x)=f x
  simpa only [add_comm] using hf z x
theorem lintegral_transverseBox_indicator_strip
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (f : CellCoordinates m→ℝ≥0∞) :
    (∫⁻ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x) =
      ∫⁻ x in Icc a b, f x := by
  rw [lintegral_indicator (measurableSet_transverseBox J a b),
    Measure.restrict_restrict (measurableSet_transverseBox J a b),
    Measure.restrict_congr_set (transverseBox_inter_periodicStrip_ae J a b)]
theorem periodic_cell_lintegral_eq
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→ℝ≥0∞)
    (hf : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    (∫⁻ x in Icc a b, f x) = ∫⁻ x in Icc c d, f x := by
  have ht : transverseBox J c d=transverseBox J a b := by
    ext x
    constructor <;> intro hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
    · simpa only [ha i hi, hb i hi] using hx i hi
  have hp (z : J→ℤ) (x : CellCoordinates m) :
      (transverseBox J a b).indicator f (x+coordinatePeriodShift J (b-a) z)=
        (transverseBox J a b).indicator f x := by
    have hm := transverseBox_add_shift J a b (b-a) z x
    by_cases hx : x∈transverseBox J a b
    · simp only [indicator_of_mem hx, indicator_of_mem (hm.mpr hx), hf]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt hm.mp hx)]
  calc
    _ = ∫⁻ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x :=
      (lintegral_transverseBox_indicator_strip J a b f).symm
    _ = ∫⁻ x in periodicStrip J c (b-a), (transverseBox J a b).indicator f x :=
      periodicStrip_lintegral_eq J a c (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)) _ hp
    _ = _ := by
      rw [← hlen, ← ht]
      exact lintegral_transverseBox_indicator_strip J c d f
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CoordinateWrap ===
section
open Set Filter _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def coordinateWrap (J : Finset (Fin (m+1))) (a L : CellCoordinates m)
    (x : CellCoordinates m) : CellCoordinates m :=
  fun i ↦ if i∈J then x i-(⌊(x i-a i)/L i⌋:ℝ)*L i else x i
theorem measurable_coordinateWrap (J : Finset (Fin (m+1))) (a L : CellCoordinates m) :
    Measurable (coordinateWrap J a L) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i∈J
  · simp only [coordinateWrap,if_pos hi]
    fun_prop
  · simpa only [coordinateWrap,if_neg hi] using measurable_pi_apply i
theorem coordinateWrap_periodic (J : Finset (Fin (m+1))) (a L : CellCoordinates m)
    (hL : ∀ i∈J, 0<L i) (z : J→ℤ) (x : CellCoordinates m) :
    coordinateWrap J a L (x+coordinatePeriodShift J L z)=coordinateWrap J a L x := by
  ext i
  by_cases hi : i∈J
  · have hLi := (hL i hi).ne'
    have hs : coordinatePeriodShift J L z i=(z ⟨i,hi⟩:ℝ)*L i :=
      coordinatePeriodShift_apply J L z ⟨i,hi⟩
    simp only [coordinateWrap,if_pos hi,Pi.add_apply,hs]
    have heq : (x i+(z ⟨i,hi⟩:ℝ)*L i-a i)/L i = (x i-a i)/L i+(z ⟨i,hi⟩:ℝ) := by
      field_simp
      ring
    rw [heq,Int.floor_add_intCast,Int.cast_add]
    ring
  · have hs : coordinatePeriodShift J L z i=0 := by
      change (if hi : i∈J then _ else _)=0
      simp [hi]
    simp only [coordinateWrap,if_neg hi,Pi.add_apply,hs,add_zero]
theorem coordinateWrap_eq_self (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) {x : CellCoordinates m} (hx : x∈cellInterior a b) :
    coordinateWrap J a (b-a) x=x := by
  ext i
  by_cases hi : i∈J
  · have hLi : 0<b i-a i := sub_pos.mpr (hL i hi)
    have hf : ⌊(x i-a i)/(b i-a i)⌋=0 := by
      apply Int.floor_eq_zero_iff.mpr
      refine ⟨div_nonneg (sub_nonneg.mpr (hx i).1.le) hLi.le, ?_⟩
      apply (div_lt_one hLi).mpr
      linarith [(hx i).2]
    simp only [coordinateWrap,if_pos hi,Pi.sub_apply,hf,Int.cast_zero,zero_mul,sub_zero]
  · simp only [coordinateWrap,if_neg hi]
theorem coordinateWrap_ae_eq_self (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) :
    coordinateWrap J a (b-a) =ᵐ[volume.restrict (Icc a b)] id := by
  filter_upwards [ae_cellInterior a b] with x hx
  exact coordinateWrap_eq_self J a b hL hx
theorem measurePreserving_coordinateWrap
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    MeasurePreserving (coordinateWrap J a (b-a))
      (volume.restrict (Icc c d)) (volume.restrict (Icc a b)) := by
  refine ⟨measurable_coordinateWrap J a (b-a), ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_coordinateWrap J a (b-a)) hs]
  have hperiod (z : J→ℤ) (x : CellCoordinates m) :
      s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) (x+coordinatePeriodShift J (b-a) z)) =
        s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) x) := by
    rw [coordinateWrap_periodic J a (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))]
  have heq := periodic_cell_lintegral_eq J a b c d hL hlen ha hb
    (fun x ↦ s.indicator (fun _ ↦ (1:ℝ≥0∞)) (coordinateWrap J a (b-a) x)) hperiod
  have href : (∫⁻ x in Icc a b, s.indicator (fun _ ↦ (1:ℝ≥0∞))
      (coordinateWrap J a (b-a) x)) = (volume.restrict (Icc a b)) s := by
    calc
      _ = ∫⁻ x in Icc a b, s.indicator (fun _ ↦ (1:ℝ≥0∞)) x := by
        apply lintegral_congr_ae
        filter_upwards [coordinateWrap_ae_eq_self J a b hL] with x hx
        rw [hx]; rfl
      _ = _ := by rw [lintegral_indicator hs]; simp
  rw [href] at heq
  rw [heq]
  change (volume.restrict (Icc c d)) ((coordinateWrap J a (b-a)) ⁻¹' s) = _
  rw [← lintegral_indicator_one ((measurable_coordinateWrap J a (b-a)) hs)]
  congr 1
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodicRepresentative ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def periodicRepresentative {H : Type 0} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : CellCoordinates m→H :=
  f ∘ coordinateWrap J a (b-a)
public def periodicCellPullback {H : Type 0} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume.restrict (Icc c d)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (coordinateWrap J a (b-a))
    (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)).toContinuousLinearMap
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ShiftedGeometry ===
section
open Set
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodicEquation ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodicLocalL2 ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def transverseInterior (J : Finset (Fin (m+1))) (a b : CellCoordinates m) :
    Set (CellCoordinates m) := {x | ∀ i, i∉J → a i<x i ∧ x i<b i}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.GlobalWeakSolution ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.CutoffExistence ===
section
noncomputable section
open Set Metric TopologicalSpace Function _root_.MeasureTheory Module
  ContinuousLinearMap Filter MeasureTheory.Measure Bornology
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodicH1 ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodicH1Equation ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.L2Dominated ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LevelDerivative ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ValueCutoff ===
section
open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
public def zeroValueBump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
public def valueCutoff (c t : ℝ) : ℝ := (1-zeroValueBump (c*t))*t
public def valueCutoffSlope (s : ℝ) : ℝ := 1-zeroValueBump s-s*deriv zeroValueBump s
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ZeroTraceApproximation ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
public def truncateValue (u : CellCoordinates m→ℝ) (c : ℝ) : CellCoordinates m→ℝ :=
  fun x ↦ valueCutoff c (u x)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.BoundaryH1 ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Weak
variable {m : ℕ}
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.ChartTest ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Pullback ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def WeakFluxEquation (μ : Measure E) (Ω : Set E) (H : E → E) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, fderiv ℝ φ x (H x) ∂μ) = ∫ x, f x * φ x ∂μ
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Measure ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.AE ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Coordinates ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.GradientPullback ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def chartGradientMap (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1)))))
theorem continuous_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ 1 G) : Continuous (chartGradientMap G) := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hp : Continuous (fun x => ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m + 1) => ℝ)).continuous.comp
      (by fun_prop)
  unfold chartGradientMap
  fun_prop
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Linear ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def coordinateTangentMap (T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.toContinuousLinearMap.comp
    (T.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).toContinuousLinearMap)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Coefficient ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def chartCoefficient (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  w y • (chartGradientMap P (G y)).adjoint.comp
    ((A (G y)).comp (chartGradientMap P (G y)))
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.L2Pullback ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.PDE.Weak
variable {X Y F : Type 0} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
public def boundedComposeL2 (μ : Measure X) (ν : Measure Y) (G : X → Y)
    (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G μ ≤ c • ν) :
    Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ G ⟨hG, rfl⟩).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hc hbound)
public def zeroExtendL2Fun (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : Lp F 2 μ :=
  ((memLp_indicator_iff_restrict hU).mpr (Lp.memLp u)).toLp (U.indicator u)
omit [NormedSpace ℝ F] in
theorem zeroExtendL2Fun_ae (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : zeroExtendL2Fun μ U hU u =ᵐ[μ] U.indicator u :=
  MemLp.coeFn_toLp _
omit [NormedSpace ℝ F] in
theorem zeroExtendL2Fun_add (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u v : Lp F 2 (μ.restrict U)) :
    zeroExtendL2Fun μ U hU (u + v) = zeroExtendL2Fun μ U hU u + zeroExtendL2Fun μ U hU v := by
  apply Lp.ext
  have huv := (ae_restrict_iff' hU).mp (Lp.coeFn_add u v)
  filter_upwards [zeroExtendL2Fun_ae μ U hU (u + v),
    Lp.coeFn_add (zeroExtendL2Fun μ U hU u) (zeroExtendL2Fun μ U hU v),
    zeroExtendL2Fun_ae μ U hU u, zeroExtendL2Fun_ae μ U hU v, huv] with x hx ha hu hv hs
  rw [hx, ha]
  simp only [Pi.add_apply, hu, hv]
  by_cases hh : x ∈ U
  · simpa only [indicator_of_mem hh, Pi.add_apply] using hs hh
  · simp only [indicator_of_notMem hh, add_zero]
theorem zeroExtendL2Fun_smul (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (a : ℝ) (u : Lp F 2 (μ.restrict U)) :
    zeroExtendL2Fun μ U hU (a • u) = a • zeroExtendL2Fun μ U hU u := by
  apply Lp.ext
  have hau := (ae_restrict_iff' hU).mp (Lp.coeFn_smul a u)
  filter_upwards [zeroExtendL2Fun_ae μ U hU (a • u),
    Lp.coeFn_smul a (zeroExtendL2Fun μ U hU u), zeroExtendL2Fun_ae μ U hU u, hau]
    with x hx ha hu hs
  rw [hx, ha]
  simp only [Pi.smul_apply, hu]
  by_cases hh : x ∈ U
  · simpa only [indicator_of_mem hh, Pi.smul_apply] using hs hh
  · simp only [indicator_of_notMem hh, smul_zero]
public def zeroExtendL2Linear (μ : Measure X) (U : Set X) (hU : MeasurableSet U) :
    Lp F 2 (μ.restrict U) →ₗ[ℝ] Lp F 2 μ where
  toFun := zeroExtendL2Fun μ U hU
  map_add' := zeroExtendL2Fun_add μ U hU
  map_smul' := zeroExtendL2Fun_smul μ U hU
theorem norm_zeroExtendL2Linear (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : ‖zeroExtendL2Linear μ U hU u‖ = ‖u‖ := by
  change ‖((memLp_indicator_iff_restrict hU).mpr (Lp.memLp u)).toLp (U.indicator u)‖ = _
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hU]
public def zeroExtendL2 (μ : Measure X) (U : Set X) (hU : MeasurableSet U) :
    Lp F 2 (μ.restrict U) →L[ℝ] Lp F 2 μ :=
  (zeroExtendL2Linear μ U hU).mkContinuous 1 (fun u => by
    rw [norm_zeroExtendL2Linear, one_mul])
public def chartComposeL2 (μ : Measure X) (ν : Measure Y) (U : Set X) (hU : MeasurableSet U)
    (G : X → Y) (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G (μ.restrict U) ≤ c • ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (zeroExtendL2 μ U hU).comp (boundedComposeL2 (μ.restrict U) ν G hG hc hbound)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.H1Pullback ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def chartGradientL2 (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) →L[ℝ]
      Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
  (zeroExtendL2 volume U hU).comp
    ((fieldMultiplierCLM (μ := volume.restrict U) (chartGradientMap G)
      (continuous_chartGradientMap hG).aestronglyMeasurable
      ((ae_restrict_iff' hU).mpr (Eventually.of_forall hM))).comp
      (boundedComposeL2 (volume.restrict U) volume G hG.continuous.measurable hc hmap))
public def chartH1Pair (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    H1Pair m →L[ℝ] H1Pair m :=
  (chartComposeL2 volume volume U hU G hG.continuous.measurable hc hmap).prodMap
    (chartGradientL2 U hU G hG hc hmap hM)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.H1Chart ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.H1BoundedChart ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Energy ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Coefficient ===
section
noncomputable section
open _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}
variable [μ.IsAddRightInvariant]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.H1Translation ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def translateH1Pair (a : OAI.Analysis.PDE.Variational.CellCoordinates m) : H1Pair m →L[ℝ] H1Pair m :=
  (translateL2 (V := ℝ) volume a).prodMap (translateL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) volume a)
public def differenceH1Pair (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) : H1Pair m →L[ℝ] H1Pair m :=
  (differenceQuotientL2 (V := ℝ) volume v h).prodMap
    (differenceQuotientL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) volume v h)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Test ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Adjoint ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X V : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.TestEnergy ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.CutoffTest ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorEstimate ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorGeometry ===
section
noncomputable section
open Set _root_.MeasureTheory Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {X : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.TestLimit ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {X V : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.WeakCompactness ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Derivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {X V : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
public def HasWeakDirectionalDerivative (v : X) (u g : X → V) : Prop :=
  ∀ φ : X → V, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Localization ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]
variable [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorH2 ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.CoefficientExtension ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def ellipticExtension (A : X → E →L[ℝ] E) (θ : X → ℝ) (lam : ℝ) (x : X) : E →L[ℝ] E :=
  θ x • A x + (1 - θ x) • (lam • ContinuousLinearMap.id ℝ E)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothGradient ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothBounded ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def coordinateDerivative (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) (i : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellCoordinates m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)
public def iteratedCoordinateDerivative : List (Fin (m + 1)) →
    (OAI.Analysis.PDE.Variational.CellCoordinates m → E) → OAI.Analysis.PDE.Variational.CellCoordinates m → E
  | [], f => f
  | i :: α, f => coordinateDerivative (iteratedCoordinateDerivative α f) i
public def SmoothBounded (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖iteratedCoordinateDerivative α f x‖ ≤ C
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothExtension ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Equation ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Ellipticity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.LocalEllipticity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.FourierRegularity ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.FourierDecay ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevWeakCompactTest ===
section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak
variable {X V : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevWeakComplexTest ===
section
open Set _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak
variable {X : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.WeakFourier ===
section
open OAI.Analysis.Fourier.Wave
open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
public def fourierKernel {d : ℕ} (ξ x : Space d) : ℂ :=
  Real.fourierChar (-(inner ℝ x ξ))
public def realFourier {d : ℕ} (f : Space d → ℝ) : Space d → ℂ :=
  𝓕 (fun x ↦ (f x : ℂ))
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.WeakIterated ===
section
open OAI.Analysis.Fourier.Wave
open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.CoordinateDecay ===
section
open OAI.Analysis.Fourier.Wave
open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.CompactEmbedding ===
section
open OAI.Analysis.Fourier.Wave
open Set _root_.MeasureTheory FourierTransform Filter InnerProductSpace
open scoped Topology BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevWeakTransport ===
section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak
variable {X Y V : Type 0}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.PiEmbedding ===
section
open OAI.Analysis.Fourier.Wave
open Set _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.HalfspaceCutoff ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Green
public def halfspaceGapCutoff (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*t-1)
public def halfspaceGapSlope (n : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)+1)*deriv Real.smoothTransition (((n:ℝ)+1)*t-1)
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.LocalDerivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)
public def HasWeakDirectionalDerivativeOn (Ω : Set X) (v : X) (u g : X → E) : Prop :=
  ∀ φ : X → E, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)
variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.HalfspaceTestGeometry ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d : ℕ}
public def halfspaceTest (n : ℕ) (k : Fin d) (φ : (Fin d→ℝ)→ℝ) (x : Fin d→ℝ) : ℝ :=
  halfspaceGapCutoff n (x k)*φ x
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.HalfspaceTest ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
variable {d : ℕ}
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Map ===
section
open Set _root_.MeasureTheory Matrix
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d : ℕ}
public def normalScale (k : Fin d) (a : ℝ) : (Fin d→ℝ)→L[ℝ] (Fin d→ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ (if i=k then a else 1) • ContinuousLinearMap.proj i)
@[simp] theorem normalScale_apply (k : Fin d) (a : ℝ) (x : Fin d→ℝ) (i : Fin d) :
    normalScale k a x i=(if i=k then a else 1)*x i := rfl
@[simp] theorem normalScale_apply_same (k : Fin d) (a : ℝ) (x : Fin d→ℝ) :
    normalScale k a x k=a*x k := by simp
theorem normalScale_apply_ne (k : Fin d) (a : ℝ) (x : Fin d→ℝ) {i : Fin d} (hi : i≠k) :
    normalScale k a x i=x i := by simp [hi]
@[simp] theorem normalScale_one (k : Fin d) (x : Fin d→ℝ) : normalScale k 1 x=x := by
  ext i
  simp
theorem normalScale_comp (k : Fin d) (a b : ℝ) (x : Fin d→ℝ) :
    normalScale k a (normalScale k b x)=normalScale k (a*b) x := by
  ext i
  by_cases hi : i=k <;> simp [hi,mul_assoc]
public def normalScaleEquiv (k : Fin d) (a : ℝ) (ha : a≠0) : (Fin d→ℝ)≃L[ℝ] (Fin d→ℝ) where
  toLinearEquiv :=
    { toFun := normalScale k a
      invFun := normalScale k a⁻¹
      map_add' := (normalScale k a).map_add
      map_smul' := (normalScale k a).map_smul
      left_inv := fun x ↦ by rw [normalScale_comp,inv_mul_cancel₀ ha,normalScale_one]
      right_inv := fun x ↦ by rw [normalScale_comp,mul_inv_cancel₀ ha,normalScale_one] }
  continuous_toFun := (normalScale k a).continuous
  continuous_invFun := (normalScale k a⁻¹).continuous
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Measure ===
section
open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d : ℕ}
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Extension ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d N : ℕ}
public def reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  {y | 0 < y k}.indicator u x +
    ∑ j, {y | y k < 0}.indicator (fun y ↦ c j * u (normalScale k (a j) y)) x
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Test ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d N : ℕ}
public def reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  φ x + ∑j, c j * φ (normalScale k (a j)⁻¹ x)
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Derivative ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
variable {d N : ℕ}
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Support ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d N : ℕ}
public def reflectedSupport (k : Fin d) (a : Fin N → ℝ) (K : Set (Fin d → ℝ)) :
    Set (Fin d → ℝ) := K ∪ ⋃j, normalScale k (a j)⁻¹ '' K
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Family ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
variable {d : ℕ}
public def reflectionFamilyWeight (N : ℕ) (k : Fin d) (α : List (Fin d)) (j : Fin N) : ℝ :=
  reflectionCoefficient N j * reflectionNode j ^ α.count k
public def reflectedDerivativeFamily (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d)) : (Fin d → ℝ) → ℝ :=
  reflectionExtension k reflectionNode (reflectionFamilyWeight N k α) (U α)
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.HalfspaceEmbedding ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.SmoothBounded ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.CoefficientBounds ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.H1WeakGradient ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Mixed ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalFlux ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Division ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TestSmoothing ===
section
noncomputable section
open Set Filter _root_.MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace OAI.Analysis.PDE.Weak
variable {X F : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def testBump (n : ℕ) : ContDiffBump (0 : X) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := half_pos (by positivity)
  rIn_lt_rOut := half_lt_self (by positivity)
public def smoothTestApprox (μ : Measure X) (φ : X → F) (n : ℕ) : X → F :=
  ((testBump n).normed μ ⋆[lsmul ℝ ℝ, μ] φ)
variable (μ : Measure X) [μ.IsAddHaarMeasure]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TestDensity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
variable {X : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [μ.IsAddHaarMeasure]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Product ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.NormalComponents ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
variable {X : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Scalar ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
variable {X : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalRecovery ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalDiagonal ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Vector ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalVector ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.OperatorEntries ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def realOperatorEntry (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (i j : Fin (m + 1)) : ℝ := A (EuclideanSpace.single j 1) i
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TangentialLocalEnergy ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TangentialLocalH2 ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.LocalH2 ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.H1Subspace ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem smoothH1Pair_zero :
    smoothH1Pair (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ)) contDiff_const (by simp [HasCompactSupport]) = 0 := by
  apply Prod.ext
  · change (smoothH1Pair _ _ _).1 = (0 : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    apply Lp.ext
    filter_upwards [smoothH1Pair_value_ae (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ))
      contDiff_const (by simp [HasCompactSupport]), Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))]
      with x hx hz
    exact hx.trans hz.symm
  · change (smoothH1Pair _ _ _).2 = (0 : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    apply Lp.ext
    filter_upwards [smoothH1Pair_gradient_ae (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ))
      contDiff_const (by simp [HasCompactSupport]), Lp.coeFn_zero (E := OAI.Analysis.PDE.Variational.CellVectors m) (p := 2)
        (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))] with x hx hz
    rw [hx, hz]
    ext i
    simp [OAI.Analysis.PDE.Variational.cellGradient]
theorem smoothH1Pair_add (u w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hus : HasCompactSupport u) (hws : HasCompactSupport w) :
    smoothH1Pair (u + w) (hu.add hw) (hus.add hws) =
      smoothH1Pair u hu hus + smoothH1Pair w hw hws := by
  apply Prod.ext
  · change (smoothH1Pair _ _ _).1 = (smoothH1Pair u hu hus).1 + (smoothH1Pair w hw hws).1
    apply Lp.ext
    filter_upwards [smoothH1Pair_value_ae (u + w) (hu.add hw) (hus.add hws),
      smoothH1Pair_value_ae u hu hus, smoothH1Pair_value_ae w hw hws,
      Lp.coeFn_add (smoothH1Pair u hu hus).1 (smoothH1Pair w hw hws).1]
      with x hx hy hz ha
    rw [hx, ha]
    simp [hy, hz]
  · change (smoothH1Pair _ _ _).2 = (smoothH1Pair u hu hus).2 + (smoothH1Pair w hw hws).2
    apply Lp.ext
    filter_upwards [smoothH1Pair_gradient_ae (u + w) (hu.add hw) (hus.add hws),
      smoothH1Pair_gradient_ae u hu hus, smoothH1Pair_gradient_ae w hw hws,
      Lp.coeFn_add (smoothH1Pair u hu hus).2 (smoothH1Pair w hw hws).2]
      with x hx hy hz ha
    rw [hx, ha]
    simp only [Pi.add_apply, hy, hz]
    exact congrFun (OAI.Analysis.PDE.Variational.cellGradient_add (hu.differentiable (by simp)) (hw.differentiable (by simp))) x
theorem smoothH1Pair_smul (c : ℝ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) :
    smoothH1Pair (c • u) (hu.const_smul c) hus.smul_left = c • smoothH1Pair u hu hus := by
  apply Prod.ext
  · change (smoothH1Pair _ _ _).1 = c • (smoothH1Pair u hu hus).1
    apply Lp.ext
    filter_upwards [smoothH1Pair_value_ae (c • u) (hu.const_smul c) hus.smul_left,
      smoothH1Pair_value_ae u hu hus, Lp.coeFn_smul c (smoothH1Pair u hu hus).1]
      with x hx hy hz
    rw [hx, hz]
    simp [hy]
  · change (smoothH1Pair _ _ _).2 = c • (smoothH1Pair u hu hus).2
    apply Lp.ext
    filter_upwards [smoothH1Pair_gradient_ae (c • u) (hu.const_smul c) hus.smul_left,
      smoothH1Pair_gradient_ae u hu hus, Lp.coeFn_smul c (smoothH1Pair u hu hus).2]
      with x hx hy hz
    rw [hx, hz]
    simp only [Pi.smul_apply, hy]
    exact congrFun (OAI.Analysis.PDE.Variational.cellGradient_smul c (hu.differentiable (by simp))) x
public def smoothH1Submodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Pair m) where
  carrier := smoothH1Graph Ω
  zero_mem' := by
    refine ⟨0, contDiff_const, by simp [HasCompactSupport], by simp, ?_⟩
    exact smoothH1Pair_zero
  add_mem' := by
    rintro p q ⟨u, hu, hus, huΩ, rfl⟩ ⟨w, hw, hws, hwΩ, rfl⟩
    exact ⟨u + w, hu.add hw, hus.add hws,
      (tsupport_add u w).trans (union_subset huΩ hwΩ), smoothH1Pair_add u w hu hw hus hws⟩
  smul_mem' := by
    rintro c p ⟨u, hu, hus, huΩ, rfl⟩
    exact ⟨c • u, hu.const_smul c, hus.smul_left,
      (tsupport_smul_subset_right (fun _ ↦ c) u).trans huΩ, smoothH1Pair_smul c u hu hus⟩
public def h1ZeroSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Pair m) :=
  (smoothH1Submodule Ω).topologicalClosure
public abbrev H1Hilbert (m : ℕ) := WithLp 2 (H1Pair m)
public def h1HilbertEquiv : H1Hilbert m ≃L[ℝ] H1Pair m :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _
public def h1ZeroHilbertSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Hilbert m) :=
  (h1ZeroSubmodule Ω).comap h1HilbertEquiv.toLinearMap
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SubspaceCompactness ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.H1Derivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.VectorDifference ===
section
noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]
variable [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TangentialH1Cutoff ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TangentialLocalH1 ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.LocalNeighborhood ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalFormula ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.DiagonalFormula ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.LocalH2 ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.H2Neighborhood ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.H1CutoffDerivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorH1Derivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.H1Neighborhood ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end


end

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA] [_cb : RestrCutB]
noncomputable local instance (priority := high) _restr_uac_ms_c : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance _restr_t1_g_c {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t1_s_c {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t2_g_c {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t2_s_c {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t3_g_c {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t3_s_c {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance (priority := high) _restr_cs_fin_c {n s : ℕ} : Module.Finite ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := by dsimp [OAI.Analysis.PDE.Dirichlet.CoordinateSpace]; infer_instance
public abbrev _RestrCutC_t0 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {N : Nat} {s U : Set E}, IsOpen U → ∀ (f : E → F), ContDiffOn Real (Nat.cast N) f (Inter.inter s U) → ∀ (η : E → Real), ContDiff Real (Nat.cast N) η → LE.le (tsupport η) U → ContDiffOn Real (Nat.cast N) (fun (x : E) => HSMul.hSMul (η x) (f x)) s
public abbrev _RestrCutC_t1 : Prop := ∀ {m N : Nat} {F : Type 0} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace Real F] (ℓ : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real) (ν : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe ℓ ν) (1 : Real) → ∀ {R : Real}, LT.lt (0 : Real) R → ∀ (f : EuclideanSpace Real (Fin m) → F), ContDiffOn Real (Nat.cast N) f (Inter.inter (Set.ofPred fun (x : EuclideanSpace Real (Fin m)) => LE.le (0 : Real) (DFunLike.coe ℓ x)) (Metric.ball (0 : EuclideanSpace Real (Fin m)) R)) → Exists fun (g : EuclideanSpace Real (Fin m) → F) => And (ContDiff Real (Nat.cast N) g) (Set.EqOn g f (Inter.inter (Set.ofPred fun (x : EuclideanSpace Real (Fin m)) => LE.le (0 : Real) (DFunLike.coe ℓ x)) (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) (HDiv.hDiv R (2 : Real)))))
public abbrev _RestrCutC_t2 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {N : Nat} (ℓ : ContinuousLinearMap (RingHom.id Real) E Real) (ν : E), Eq (DFunLike.coe ℓ ν) (1 : Real) → ∀ (f : E → F), ContDiffOn Real (Nat.cast N) f (Set.ofPred fun (x : E) => LE.le (0 : Real) (DFunLike.coe ℓ x)) → Exists fun (g : E → F) => And (ContDiff Real (Nat.cast N) g) (Set.EqOn g f (Set.ofPred fun (x : E) => LE.le (0 : Real) (DFunLike.coe ℓ x)))
public abbrev _RestrCutC_t3 : Prop := ∀ {m N : Nat} {F : Type 0} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace Real F], LT.lt (0 : Nat) m → ∀ (r : EuclideanSpace Real (Fin m) → Real), ContDiff Real (WithTop.some Top.top) r → (∀ (x : EuclideanSpace Real (Fin m)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)) → ∀ (f : EuclideanSpace Real (Fin m) → F), ContDiffOn Real (Nat.cast N) f (Set.ofPred fun (x : EuclideanSpace Real (Fin m)) => LE.le (r x) (0 : Real)) → Exists fun (g : EuclideanSpace Real (Fin m) → F) => And (ContDiff Real (Nat.cast N) g) (∀ (x : EuclideanSpace Real (Fin m)), LE.le (r x) (0 : Real) → Eq (g x) (f x))
public abbrev _RestrCutC_t4 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (ℓ : E → Real), Continuous ℓ → ∀ {N : Nat} (f g : E → F) (p q : E → FormalMultilinearSeries Real E F), HasFTaylorSeriesUpToOn (Nat.cast N) f p (Set.ofPred fun (x : E) => LE.le (0 : Real) (ℓ x)) → HasFTaylorSeriesUpToOn (Nat.cast N) g q (Set.ofPred fun (x : E) => LE.le (ℓ x) (0 : Real)) → (∀ (m : Nat), LE.le m N → ∀ (x : E), Eq (ℓ x) (0 : Real) → Eq (p x m) (q x m)) → HasFTaylorSeriesUpTo (Nat.cast N) (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g) fun (x : E) (m : Nat) => OAI.Analysis.PDE.Schauder.levelGlue ℓ (fun (y : E) => p y m) (fun (y : E) => q y m) x
public abbrev _RestrCutC_t5 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {q : Nat} (A : MultilinearMap Real (fun (x : Fin q) => E) F) (t v : Fin q → E) (s : Finset (Fin q)) (a : Real), Eq (DFunLike.coe A (Finset.piecewise s (fun (i : Fin q) => HSMul.hSMul a (v i)) t)) (HSMul.hSMul (HPow.hPow a (Finset.card s)) (DFunLike.coe A (Finset.piecewise s v t)))
public abbrev _RestrCutC_t6 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (ℓ : ContinuousLinearMap (RingHom.id Real) E Real) (ν : E) (a : Real) {x : E}, Eq (DFunLike.coe ℓ x) (0 : Real) → Eq (DFunLike.coe (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν a) x) x
public abbrev _RestrCutC_t7 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (ℓ : ContinuousLinearMap (RingHom.id Real) E Real) (ν : E), Eq (DFunLike.coe ℓ ν) (1 : Real) → ∀ (a : Real) (x : E), Eq (DFunLike.coe ℓ (DFunLike.coe (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν a) x)) (HMul.hMul a (DFunLike.coe ℓ x))
public abbrev _RestrCutC_t8 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (ℓ : ContinuousLinearMap (RingHom.id Real) E Real) (ν : E), Eq (DFunLike.coe ℓ ν) (1 : Real) → UniqueDiffOn Real (Set.ofPred fun (x : E) => LE.le (0 : Real) (DFunLike.coe ℓ x))
public abbrev _RestrCutC_t9 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → ∀ (q : Nat) (u : E → Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u → (∀ (x : E), LE.le (r x) (0 : Real) → Exists fun (U : Set E) => And (IsOpen U) (And (Membership.mem U x) (Exists fun (g : E → Real) => And (ContDiffOn Real (Nat.cast q) g U) (∀ (y : E), Membership.mem U y → LE.le (r y) (0 : Real) → Eq (g y) (u y))))) → Exists fun (g : E → Real) => And (ContDiff Real (Nat.cast q) g) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g) (∀ (x : E), LE.le (r x) (0 : Real) → Eq (g x) (u x)))
public abbrev _RestrCutC_t10 : Prop := ∀ {m N : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {E : Type 0} [inst_5 : NormedAddCommGroup E] [inst_6 : NormedSpace Real E], LT.lt (0 : Nat) m → ∀ (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ (r : E → Real), ContDiff Real (WithTop.some Top.top) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ (f : E → Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ContDiffOn Real (Nat.cast N) f (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → Exists fun (g : E → Real) => And (ContDiff Real (Nat.cast N) g) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g) (∀ (x : E), LE.le (r x) (0 : Real) → Eq (g x) (f x)))
public abbrev _RestrCutC_t11 : Prop := ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : AddCommGroup T] (L : AddMonoidHom T E), (∀ (R : Real), Set.Finite (Set.ofPred fun (z : T) => LE.le (Norm.norm (DFunLike.coe L z)) R)) → ∀ {K C : Set E}, IsClosed K → IsCompact C → (∀ (x : E), Membership.mem K x → ∀ (z : T), Membership.mem K (HAdd.hAdd x (DFunLike.coe L z))) → (∀ (x : E), Membership.mem K x → Exists fun (z : T) => Membership.mem C (HAdd.hAdd x (DFunLike.coe L z))) → ∀ (q : Nat) (u : E → Real), (∀ (x : E), Membership.mem K x → ∀ (z : T), Eq (u (HAdd.hAdd x (DFunLike.coe L z))) (u x)) → (∀ (x : E), Membership.mem K x → Exists fun (U : Set E) => And (IsOpen U) (And (Membership.mem U x) (Exists fun (g : E → Real) => And (ContDiffOn Real (Nat.cast q) g U) (∀ (y : E), Membership.mem (Inter.inter K U) y → Eq (g y) (u y))))) → Exists fun (g : E → Real) => And (ContDiff Real (Nat.cast q) g) (And (∀ (x : E) (z : T), Eq (g (HAdd.hAdd x (DFunLike.coe L z))) (g x)) (∀ (x : E), Membership.mem K x → Eq (g x) (u x)))
public abbrev _RestrCutC_t12 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] {C : Set E}, IsCompact C → Exists fun (ρ : E → Real) => And (ContDiff Real (WithTop.some Top.top) ρ) (And (HasCompactSupport ρ) (And (∀ (x : E), LE.le (0 : Real) (ρ x)) (∀ (x : E), Membership.mem C x → Eq (ρ x) (1 : Real))))
public abbrev _RestrCutC_t13 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) (R : Real), Set.Finite (Set.ofPred fun (z : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x) => LE.le (Norm.norm (DFunLike.coe (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) z)) R)
public abbrev _RestrCutC_t14 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), Eq (OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b) { toFun := fun (l : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x) => DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V)), map_zero' := OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom._proof_1 e, map_add' := OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom._proof_2 e b }
public abbrev _RestrCutC_t15 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real}, IsOpen Ω → LE.le K (closure Ω) → ∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (g : E → F), ContDiff Real (2 : WithTop ENat) g → (∀ (x : Set.Elem K), Eq (g (Subtype.val x)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) x)) → And (∀ (x : Set.Elem K), Eq (fderiv Real g (Subtype.val x)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x)) (∀ (x : Set.Elem K), Eq (fderiv Real (fderiv Real g) (Subtype.val x)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x))
public abbrev _RestrCutC_t16 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} [CompleteSpace F], IsOpen Ω → ∀ (hα : LE.le (0 : Real) α) (f : Nat → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) {M : Real}, LE.le (0 : Real) M → (∀ (n : Nat), LE.le (Norm.norm (f n)) M) → (CauchySeq fun (n : Nat) => OAI.Analysis.Normed.Function.Holder.C2Holder.value (f n)) → (CauchySeq fun (n : Nat) => OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (f n)) → (CauchySeq fun (n : Nat) => OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (f n)) → Exists fun (g : OAI.Analysis.Normed.Function.Holder.C2Holder hΩK (HDiv.hDiv α (2 : Real))) => Filter.Tendsto (fun (n : Nat) => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (f n)) Filter.atTop (nhds g)
public abbrev _RestrCutC_t17 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (hα : LE.le (0 : Real) α) (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), LE.le (Norm.norm (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u)) (HMul.hMul (2 : Real) (Norm.norm u))
public abbrev _RestrCutC_t18 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (hα : LE.le (0 : Real) α) (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), Eq (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u)) (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u)
public abbrev _RestrCutC_t19 : Prop := ∀ {d N q : Nat} (k : Fin d), LT.lt (HAdd.hAdd d q) N → ∀ (U : List (Fin d) → Subtype fun (x : MeasureTheory.AEEqFun (Fin d → Real) Real MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x) {K : Set (Fin d → Real)}, IsCompact K → (∀ (α : List (Fin d)), LE.le (List.length α) N → Filter.Eventually (fun (x : Fin d → Real) => Not (Membership.mem K x) → Eq (MeasureTheory.AEEqFun.cast (Subtype.val (U α)) x) (0 : Real)) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume)) → (∀ (α : List (Fin d)), LT.lt (List.length α) N → ∀ (i : Fin d), OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume (Set.ofPred fun (x : Fin d → Real) => LT.lt (0 : Real) (x k)) (Pi.single i (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (U α))) (MeasureTheory.AEEqFun.cast (Subtype.val (U (List.cons i α))))) → Exists fun (g : (Fin d → Real) → Real) => And (ContDiff Real (Nat.cast q) g) (Filter.Eventually (fun (x : Fin d → Real) => LT.lt (0 : Real) (x k) → Eq (MeasureTheory.AEEqFun.cast (Subtype.val (U List.nil)) x) (g x)) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume))
public abbrev _RestrCutC_t20 : Prop := ∀ {d k q : Nat}, LT.lt (0 : Nat) d → LT.lt (HAdd.hAdd d q) k → ∀ (U : List (Fin d) → Subtype fun (x : MeasureTheory.AEEqFun (Fin d → Real) Real MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x) {K : Set (Fin d → Real)}, IsCompact K → (∀ (α : List (Fin d)), LE.le (List.length α) k → Filter.Eventually (fun (x : Fin d → Real) => Not (Membership.mem K x) → Eq (MeasureTheory.AEEqFun.cast (Subtype.val (U α)) x) (0 : Real)) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume)) → (∀ (α : List (Fin d)), LT.lt (List.length α) k → ∀ (i : Fin d), OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative MeasureTheory.MeasureSpace.volume (Pi.single i (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (U α))) (MeasureTheory.AEEqFun.cast (Subtype.val (U (List.cons i α))))) → Exists fun (g : (Fin d → Real) → Real) => And (ContDiff Real (Nat.cast q) g) (Filter.EventuallyEq (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) (MeasureTheory.AEEqFun.cast (Subtype.val (U List.nil))) g)
public abbrev _RestrCutC_t21 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} {t : Real} (self : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t) (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), And (Eq (OAI.LinearAlgebra.Moore.mooreDet n (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots) (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value self))) x)) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t (Subtype.val x))) (Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots) (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value self))) x)))
public abbrev _RestrCutC_t22 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} {t : Real} (self : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t) (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (r (Subtype.val x)) (0 : Real) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value self)) x) (B₀ (Subtype.val x))
public abbrev _RestrCutC_t23 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} {t : Real} (self : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t) (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Filter.Tendsto (fun (k : Nat) => HAdd.hAdd (B₀ (Subtype.val x)) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.subsequence self k)) (Subtype.val x))) Filter.atTop (nhds (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value self)) x))
public abbrev _RestrCutC_t24 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} {t : Real} (self : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value self)))
public abbrev _RestrCutC_t25 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} {t : Real} (self : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t), StrictMono (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.subsequence self)
public abbrev _RestrCutC_t26 : Prop := ∀ {E : Type 0} {F : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {W : Type 0} {e : ContinuousLinearEquiv (RingHom.id Real) F (Prod P V)} {b : Module.Basis ι Real P} {f : F → W}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (L : ContinuousLinearEquiv (RingHom.id Real) E F), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (ContinuousLinearEquiv.trans L e) b (Function.comp f (DFunLike.coe L))
public abbrev _RestrCutC_t27 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} (self : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u self y)) x)) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t self) x)
public abbrev _RestrCutC_t28 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} (self : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁), Membership.mem (Set.Icc (0 : Real) (1 : Real)) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t self)
public abbrev _RestrCutC_t29 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} (self : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u self)
public abbrev _RestrCutC_t30 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} (self : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u self y)) x))
public abbrev _RestrCutC_t31 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} (self : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁), ContDiff Real (4 : WithTop ENat) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u self)
public abbrev _RestrCutC_t32 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} (self : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u self x) (0 : Real)
public abbrev _RestrCutC_t33 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable e lat r B₀ F₀ F₁ (0 : Real) → (∀ (s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → Filter.Tendsto (fun (k : Nat) => OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t (s k)) Filter.atTop (nhds t) → OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable e lat r B₀ F₀ F₁ t) → (∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁), Filter.Eventually (fun (y : Real) => Membership.mem (Set.Icc (0 : Real) (1 : Real)) y → OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable e lat r B₀ F₀ F₁ y) (nhds (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t s))) → ∀ (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable e lat r B₀ F₀ F₁ t
public abbrev _RestrCutC_t34 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {t : Real}, Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ContDiff Real (4 : WithTop ENat) B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → ∀ (ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (4 : WithTop ENat) ψ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat ψ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (ψ x) (B₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t x)) → OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable e lat r B₀ F₀ F₁ t
public abbrev _RestrCutC_t35 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (H : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) (v w : E), LE.le (abs (DFunLike.coe (DFunLike.coe H v) w)) (HMul.hMul (HMul.hMul (Norm.norm H) (Norm.norm v)) (Norm.norm w))
public abbrev _RestrCutC_t36 : Prop := ∀ {n : Nat} {r B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) B₀ → IsCompact (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) Real)) → ∀ {b B r₀ M F : Real}, LT.lt (0 : Real) b → LE.le b B → LT.lt (0 : Real) r₀ → LE.le (0 : Real) M → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) OAI.Analysis.PDE.Dirichlet.Q))))) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real), ContDiff Real (2 : WithTop ENat) u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (DFunLike.coe (fderiv Real r x) v) (0 : Real) → LE.le (abs (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) (OAI.Analysis.PDE.Dirichlet.covectorNormal (fderiv Real r x))) v)) (HMul.hMul M (Norm.norm v))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → LE.le (abs (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) F) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) C)
public abbrev _RestrCutC_t37 : Prop := ∀ {n : Nat} {r B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) B₀ → ∀ {K₀ Kᵣ : Real}, LT.lt (0 : Real) K₀ → LT.lt (0 : Real) Kᵣ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real B₀) x)) K₀) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real r) x)) Kᵣ) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) Real)) → ∀ {b B r₀ M F : Real}, LT.lt (0 : Real) b → LE.le b B → LT.lt (0 : Real) r₀ → LE.le (0 : Real) M → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) OAI.Analysis.PDE.Dirichlet.Q))))) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real), ContDiff Real (2 : WithTop ENat) u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (DFunLike.coe (fderiv Real r x) v) (0 : Real) → LE.le (abs (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) (OAI.Analysis.PDE.Dirichlet.covectorNormal (fderiv Real r x))) v)) (HMul.hMul M (Norm.norm v))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → LE.le (abs (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) F) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) C)
public abbrev _RestrCutC_t38 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {F₀ F₁ : E → Real}, ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → ∀ (t : Real), ContDiff Real (2 : WithTop ENat) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t)
public abbrev _RestrCutC_t39 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {F₀ F₁ : E → Real}, ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → ContDiff Real (2 : WithTop ENat) fun (p : Prod Real E) => OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ (Prod.fst p) (Prod.snd p)
public abbrev _RestrCutC_t40 : Prop := ∀ {n s : Nat} (e : Fin s → Quaternion Real) {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (4 : WithTop ENat) ψ → ContDiff Real (2 : WithTop ENat) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ)
public abbrev _RestrCutC_t41 : Prop := ∀ {I : Type 0} {J : Type 0} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (e : Equiv I J) (i : I) (c : Real), Eq (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.coordinateReindex e) (EuclideanSpace.single i c)) (EuclideanSpace.single (DFunLike.coe e i) c)
public abbrev _RestrCutC_t42 : Prop := ∀ {I : Type 0} {J : Type 0} [inst : Fintype I] [inst_1 : Fintype J] (e : Equiv I J) (x : EuclideanSpace Real I), Eq (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.coordinateReindex (Equiv.symm e)) (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.coordinateReindex e) x)) x
public abbrev _RestrCutC_t43 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → ∀ {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} (s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) {t : Real}, Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → Filter.Tendsto (fun (k : Nat) => OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t (s k)) Filter.atTop (nhds t) → ∀ (ψ : Nat → OAI.Analysis.Normed.Function.Holder.C2Holder hΩK β) (g : OAI.Analysis.Normed.Function.Holder.C2Holder hΩK β), Filter.Tendsto ψ Filter.atTop (nhds g) → (∀ (k : Nat) (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (ψ k)) x) (HAdd.hAdd (B₀ (Subtype.val x)) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s k) (Subtype.val x)))) → (∀ (k : Nat) (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (ψ k)) x) (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s k) y)) (Subtype.val x))) → (∀ (k : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (ψ k)))) → And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (r (Subtype.val x)) (0 : Real) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value g) x) (B₀ (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), And (Eq (OAI.LinearAlgebra.Moore.mooreDet n (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots) g)) x)) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t (Subtype.val x))) (Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots) g)) x)))) (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Filter.Tendsto (fun (k : Nat) => HAdd.hAdd (B₀ (Subtype.val x)) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s k) (Subtype.val x))) Filter.atTop (nhds (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value g) x)))))
public abbrev _RestrCutC_t44 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {F₀ F₁ : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → ∀ (t : Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t)
public abbrev _RestrCutC_t45 : Prop := ∀ {E : Type 0} {F₀ F₁ : E → Real} {x : E} {t : Real}, LT.lt (0 : Real) (F₀ x) → LT.lt (0 : Real) (F₁ x) → Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → LT.lt (0 : Real) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t x)
public abbrev _RestrCutC_t46 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ∀ {F₀ F₁ : E → Real}, ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → (∀ (x : E), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : E), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → Exists fun (m : Real) => Exists fun (U : Real) => Exists fun (L : Real) => And (LT.lt (0 : Real) m) (And (LT.lt (0 : Real) U) (And (LT.lt (0 : Real) L) (∀ (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ∀ (x : E), LE.le (r x) (0 : Real) → And (LE.le m (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t x)) (And (LE.le (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t x) U) (LE.le (Norm.norm (fderiv Real (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x)) L)))))
public abbrev _RestrCutC_t47 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ {F₀ F₁ : E → Real}, ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → (∀ (x : E), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : E), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → Exists fun (L : Real) => And (LT.lt (0 : Real) L) (∀ (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ∀ (x : E), LE.le (r x) (0 : Real) → ∀ (v : E), LE.le (HMul.hMul (Neg.neg L) (HPow.hPow (Norm.norm v) (2 : Nat))) (deriv (deriv fun (s : Real) => Real.log (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t (HAdd.hAdd x (HSMul.hSMul s v)))) (0 : Real)))
public abbrev _RestrCutC_t48 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {F : E → Real}, ContDiff Real (2 : WithTop ENat) F → ∀ {K : Set E}, IsCompact K → (∀ (x : E), Membership.mem K x → LT.lt (0 : Real) (F x)) → Exists fun (L : Real) => And (LT.lt (0 : Real) L) (∀ (x : E), Membership.mem K x → ∀ (v : E), LE.le (HMul.hMul (Neg.neg L) (HPow.hPow (Norm.norm v) (2 : Nat))) (deriv (deriv fun (t : Real) => Real.log (F (HAdd.hAdd x (HSMul.hSMul t v)))) (0 : Real)))
public abbrev _RestrCutC_t49 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → ∀ {F : E → Real}, ContDiff Real (2 : WithTop ENat) F → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F → (∀ (x : E), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F x)) → Exists fun (L : Real) => And (LT.lt (0 : Real) L) (∀ (x : E), LE.le (r x) (0 : Real) → ∀ (v : E), LE.le (HMul.hMul (Neg.neg L) (HPow.hPow (Norm.norm v) (2 : Nat))) (deriv (deriv fun (t : Real) => Real.log (F (HAdd.hAdd x (HSMul.hSMul t v)))) (0 : Real)))
public abbrev _RestrCutC_t50 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] {n : Nat} (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {K : Set V} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → And (ContDiff Real (3 : WithTop ENat) (Function.comp r (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n))))) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic (ContinuousLinearEquiv.trans (LinearIsometryEquiv.toContinuousLinearEquiv (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n))) e) b (Function.comp r (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n))))) (And (∀ (x : EuclideanSpace Real (Fin (HMul.hMul n (4 : Nat)))), LE.le (Function.comp r (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n))) x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe (ContinuousLinearEquiv.trans (LinearIsometryEquiv.toContinuousLinearEquiv (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n))) e) x))) (∀ (x : EuclideanSpace Real (Fin (HMul.hMul n (4 : Nat)))), Eq (Function.comp r (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n))) x) (0 : Real) → Ne (fderiv Real (Function.comp r (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n)))) x) (0 : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin (HMul.hMul n (4 : Nat)))) Real))))
public abbrev _RestrCutC_t51 : Prop := ∀ {I : Type 0} {J : Type 0} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (e : Equiv I J) (A : EuclideanSpace Real J → Matrix J J Real) (u : EuclideanSpace Real J → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x : EuclideanSpace Real I), Eq (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (fun (y : EuclideanSpace Real I) (i j : I) => A (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.coordinateReindex e) y) (DFunLike.coe e i) (DFunLike.coe e j)) (Function.comp u (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.coordinateReindex e))) x) (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A u (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.coordinateReindex e) x))
public abbrev _RestrCutC_t52 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat} (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {B₀ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (OAI.Analysis.PDE.Dirichlet.initialDensity B₀ r)
public abbrev _RestrCutC_t53 : Prop := ∀ {n : Nat} {B₀ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) r → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) → LT.lt (0 : Real) (OAI.Analysis.PDE.Dirichlet.initialDensity B₀ r x)
public abbrev _RestrCutC_t54 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat} (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Matrix (Fin n) (Fin n) (Quaternion Real)} {r f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {B c : Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat f → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (A x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → LE.le (abs (OAI.Analysis.PDE.Dirichlet.mooreLinearization A f x)) (HMul.hMul c (OAI.Analysis.PDE.Dirichlet.mooreLinearization A r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → LT.lt (0 : Real) (OAI.Analysis.PDE.Dirichlet.mooreLinearization A r x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → LE.le (abs (f x)) B) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (abs (f x)) (HSub.hSub B (HMul.hMul c (r x)))
public abbrev _RestrCutC_t55 : Prop := ∀ {n : Nat} (A B : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) (z : Fin n → OAI.Analysis.PDE.Dirichlet.Q), Eq (OAI.Analysis.PDE.Dirichlet.quaternionForm (HSub.hSub A B) z) (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionForm A z) (OAI.Analysis.PDE.Dirichlet.quaternionForm B z))
public abbrev _RestrCutC_t56 : Prop := ∀ {n s : Nat} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : LE.le Ω K} {α : Real} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real) (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g) x) (fderiv Real (fderiv Real f) (Subtype.val x)) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots) g)) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f (Subtype.val x))
public abbrev _RestrCutC_t57 : Prop := ∀ {n s : Nat} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : LE.le Ω K} {α : Real} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q) {f : Nat → OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α} {g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α}, Filter.Tendsto f Filter.atTop (nhds g) → ∀ (x : Set.Elem K), Filter.Tendsto (fun (k : Nat) => DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots) (f k))) x) Filter.atTop (nhds (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots) g)) x))
public abbrev _RestrCutC_t58 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {ψ r F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (4 : WithTop ENat) ψ → ContDiff Real (2 : WithTop ENat) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat ψ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) (F x)) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) {m M r₀ L B : Real}, LT.lt (0 : Real) m → LE.le (0 : Real) M → LT.lt (0 : Real) r₀ → LE.le (0 : Real) L → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → And (LE.le m (F x)) (LE.le (F x) M)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → LE.le (Neg.neg L) (deriv (deriv fun (t : Real) => Real.log (F (HAdd.hAdd x (HSMul.hSMul t v)))) (0 : Real))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → LE.le (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative ψ v) v x) B) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative ψ v) v x) (HSub.hSub B (HMul.hMul (HDiv.hDiv (HMul.hMul L M) (HMul.hMul r₀ (HDiv.hDiv m (HMul.hMul (2 : Real) (HAdd.hAdd (HPow.hPow M (2 : Nat)) (1 : Real)))))) (r x)))
public abbrev _RestrCutC_t59 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (L : ContinuousLinearEquiv (RingHom.id Real) E F) {r : F → Real}, Differentiable Real r → (∀ (x : F), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) F Real)) → ∀ (x : E), Eq (Function.comp r (DFunLike.coe L) x) (0 : Real) → Ne (fderiv Real (Function.comp r (DFunLike.coe L)) x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)
public abbrev _RestrCutC_t60 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f g : E → Real}, ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → ∀ (x : E), Eq (fderiv Real (fderiv Real fun (y : E) => HAdd.hAdd (f y) (g y)) x) (HAdd.hAdd (fderiv Real (fderiv Real f) x) (fderiv Real (fderiv Real g) x))
public abbrev _RestrCutC_t61 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (u : F → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (L : ContinuousLinearMap (RingHom.id Real) E F) (x v w : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe L))) x) v) w) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) (DFunLike.coe L x)) (DFunLike.coe L v)) (DFunLike.coe L w))
public abbrev _RestrCutC_t62 : Prop := ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))}, IsCompact K → Set.Nonempty K → ∀ {B₀ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) r → ∀ (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), Continuous F → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → LT.lt (0 : Real) (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Not (Membership.mem (interior K) x) → Eq (r x) (0 : Real)) → Exists fun (b : Real) => Exists fun (B : Real) => And (LT.lt (0 : Real) b) (And (LE.le b B) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (2 : WithTop ENat) u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Not (Membership.mem (interior K) x) → Eq (u x) (0 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))))
public abbrev _RestrCutC_t63 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {B₀ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → ContDiff Real (2 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) r → ∀ (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), Continuous F → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F x)) → Exists fun (b : Real) => Exists fun (B : Real) => And (LT.lt (0 : Real) b) (And (LE.le b B) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (2 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))))
public abbrev _RestrCutC_t64 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r B₀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (3 : WithTop ENat) B₀ → ContDiff Real (1 : WithTop ENat) F → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F x)) → ∀ {b B r₀ : Real}, LE.le (0 : Real) b → LE.le b B → LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q))))) → Exists fun (G : Real) => And (LT.lt (0 : Real) G) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real u x)) G)
public abbrev _RestrCutC_t65 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (3 : WithTop ENat) B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ∀ {b B r₀ : Real}, LE.le (0 : Real) b → LE.le b B → LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q))))) → ∀ {m U L : Real}, LT.lt (0 : Real) m → LE.le (0 : Real) U → LE.le (0 : Real) L → Exists fun (G : Real) => And (LT.lt (0 : Real) G) (∀ (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (1 : WithTop ENat) F → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le m (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (F x) U) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real F x)) L) → ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real u x)) G)
public abbrev _RestrCutC_t66 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat} (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) Real)) → ∀ {r₀ : Real}, LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) OAI.Analysis.PDE.Dirichlet.Q))))) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real), ContDiff Real (4 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) C)
public abbrev _RestrCutC_t67 : Prop := ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {r B₀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) r → ContDiff Real (3 : WithTop ENat) B₀ → ContDiff Real (1 : WithTop ENat) F → IsCompact (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ∀ {b B G κ r₀ : Real}, LE.le (0 : Real) b → LE.le b B → LE.le (0 : Real) G → LT.lt (0 : Real) κ → LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q))))) → Exists fun (M : Real) => And (LT.lt (0 : Real) M) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real u x)) G) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → LE.le κ (OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (DFunLike.coe (fderiv Real r x) v) (0 : Real) → LE.le (abs (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) (OAI.Analysis.PDE.Dirichlet.covectorNormal (fderiv Real r x))) v)) (HMul.hMul M (Norm.norm v)))
public abbrev _RestrCutC_t68 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (split : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r B₀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) r → ContDiff Real (3 : WithTop ENat) B₀ → ContDiff Real (1 : WithTop ENat) F → OAI.Analysis.PDE.Dirichlet.LatticePeriodic split lat r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe split x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ∀ {b B G κ r₀ : Real}, LE.le (0 : Real) b → LE.le b B → LE.le (0 : Real) G → LT.lt (0 : Real) κ → LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q))))) → Exists fun (M : Real) => And (LT.lt (0 : Real) M) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic split lat u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real u x)) G) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → LE.le κ (OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (DFunLike.coe (fderiv Real r x) v) (0 : Real) → LE.le (abs (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) (OAI.Analysis.PDE.Dirichlet.covectorNormal (fderiv Real r x))) v)) (HMul.hMul M (Norm.norm v)))
public abbrev _RestrCutC_t69 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {B₀ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → ContDiff Real (2 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)) (0 : Real)) → ∀ {m U : Real}, LT.lt (0 : Real) m → Exists fun (b : Real) => Exists fun (B : Real) => And (LT.lt (0 : Real) b) (And (LE.le b B) (∀ (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le m (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (F x) U) → ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (2 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))))
public abbrev _RestrCutC_t70 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (T : ContinuousLinearMap (RingHom.id Real) E E), LE.le (abs (DFunLike.coe (LinearMap.trace Real E) (ContinuousLinearMap.toLinearMap T))) (HMul.hMul (Nat.cast (Module.finrank Real E)) (Norm.norm T))
public abbrev _RestrCutC_t71 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {P G : E → E} {z : E}, DifferentiableAt Real P (G z) → DifferentiableAt Real G z → Filter.EventuallyEq (nhds z) (fun (y : E) => P (G y)) id → And (Eq (ContinuousLinearMap.comp (fderiv Real P (G z)) (fderiv Real G z)) (ContinuousLinearMap.id Real E)) (Eq (ContinuousLinearMap.comp (fderiv Real G z) (fderiv Real P (G z))) (ContinuousLinearMap.id Real E))
public abbrev _RestrCutC_t72 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {P G : E → E} {z : E}, DifferentiableAt Real P (G z) → ContDiff Real (3 : WithTop ENat) G → Filter.EventuallyEq (nhds z) (fun (y : E) => P (G y)) id → Filter.EventuallyEq (nhds (G z)) (fun (y : E) => G (P y)) id
public abbrev _RestrCutC_t73 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (D J : ContinuousLinearMap (RingHom.id Real) E E), Eq (ContinuousLinearMap.comp J D) (ContinuousLinearMap.id Real E) → Eq (ContinuousLinearMap.comp D J) (ContinuousLinearMap.id Real E)
public abbrev _RestrCutC_t74 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {f : E → F}, ContDiff Real (3 : WithTop ENat) f → ∀ {K : Set E}, IsCompact K → Exists fun (C : Real) => And (LE.le (1 : Real) C) (∀ (x : E), Membership.mem K x → And (LE.le (Norm.norm (fderiv Real f x)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) f x)) C) (LE.le (Norm.norm (iteratedFDeriv Real (3 : Nat) f x)) C)))
public abbrev _RestrCutC_t75 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {n : WithTop ENat}, ContDiff Real n r → ∀ (x : E) (g : ContinuousLinearMap (RingHom.id Real) E Real) (w : E), ContDiff Real n (OAI.Analysis.PDE.Elliptic.flatteningMap r x g w)
public abbrev _RestrCutC_t76 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) {P F : E → E} {u : E → Real} {y : E}, DifferentiableAt Real P (F y) → ContDiffAt Real (2 : WithTop ENat) F y → ContDiffAt Real (2 : WithTop ENat) u (F y) → Filter.EventuallyEq (nhds y) (fun (z : E) => P (F z)) id → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (z : E) => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (F z)) (A (F z))) (fun (z : E) => u (F z)) y) (HAdd.hAdd (OAI.Analysis.PDE.Elliptic.ellipticTrace A u (F y)) (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (z : E) => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (F z)) (A (F z))) (fun (z : E) => DFunLike.coe (fderiv Real u (F y)) (F z)) y))
public abbrev _RestrCutC_t77 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) {P F : E → E} {u : E → Real} {y : E}, DifferentiableAt Real P (F y) → ContDiffAt Real (2 : WithTop ENat) F y → ContDiffAt Real (2 : WithTop ENat) u (F y) → Filter.EventuallyEq (nhds y) (fun (z : E) => P (F z)) id → LE.le (abs (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (z : E) => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (F z)) (A (F z))) (fun (z : E) => u (F z)) y)) (HAdd.hAdd (abs (OAI.Analysis.PDE.Elliptic.ellipticTrace A u (F y))) (HMul.hMul (HMul.hMul (HMul.hMul (Nat.cast (Module.finrank Real E)) (Norm.norm (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (F y)) (A (F y))))) (Norm.norm (fderiv Real u (F y)))) (Norm.norm (iteratedFDeriv Real (2 : Nat) F y))))
public abbrev _RestrCutC_t78 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {r : E → Real}, ContDiff Real (3 : WithTop ENat) r → ∀ (x : E), Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real) → ∀ {U : Set E}, IsOpen U → Membership.mem U x → Exists fun (v : E) => Exists fun (c : Real) => Exists fun (C : Real) => Exists fun (G : E → E) => Exists fun (P : E → E) => And (Eq (Norm.norm v) (1 : Real)) (And (LT.lt (0 : Real) c) (And (LE.le (1 : Real) C) (And (ContDiff Real (3 : WithTop ENat) G) (And (ContDiff Real (3 : WithTop ENat) P) (And (Eq (G (0 : E)) x) (∀ (z : E), Membership.mem (Metric.closedBall (0 : E) (2 : Real)) z → And (Membership.mem U (G z)) (And (Filter.EventuallyEq (nhds z) (fun (y : E) => P (G y)) id) (And (Eq (HSub.hSub (r (G z)) (r x)) (HMul.hMul (Neg.neg c) (Inner.inner Real v z))) (And (LE.le (Norm.norm (fderiv Real G z)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) G z)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (3 : Nat) G z)) C) (LE.le (Norm.norm (fderiv Real P (G z))) C))))))))))))
public abbrev _RestrCutC_t79 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {P G : E → E} {x : E}, ContDiff Real (3 : WithTop ENat) P → ContDiff Real (3 : WithTop ENat) G → Eq (G (0 : E)) x → Filter.EventuallyEq (nhds (0 : E)) (fun (y : E) => P (G y)) id → Exists fun (ρ : Real) => Exists fun (C : Real) => And (LT.lt (0 : Real) ρ) (And (LT.lt (0 : Real) C) (And (∀ (y : E), Membership.mem (Metric.closedBall x ρ) y → And (Eq (G (P y)) y) (LE.le (Norm.norm (P y)) (1 / 8 : Real))) (∀ (y : E), Membership.mem (Metric.closedBall x ρ) y → ∀ (y' : E), Membership.mem (Metric.closedBall x ρ) y' → LE.le (Norm.norm (HSub.hSub (P y) (P y'))) (HMul.hMul C (Norm.norm (HSub.hSub y y'))))))
public abbrev _RestrCutC_t80 : Prop := ∀ {m : Nat} (k : Fin m) {P G : EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin m)} {a : EuclideanSpace Real (Fin m)} {r : EuclideanSpace Real (Fin m) → Real} {c : Real}, LT.lt (0 : Real) c → ContDiff Real (3 : WithTop ENat) P → ContDiff Real (3 : WithTop ENat) G → Eq (G (0 : EuclideanSpace Real (Fin m))) a → Filter.EventuallyEq (nhds (0 : EuclideanSpace Real (Fin m))) (fun (z : EuclideanSpace Real (Fin m)) => P (G z)) id → (∀ (z : EuclideanSpace Real (Fin m)), Membership.mem (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) (2 : Real)) z → Eq (HSub.hSub (r (G z)) (r a)) (HMul.hMul (Neg.neg c) (WithLp.ofLp z k))) → Eq (r a) (0 : Real) → ∀ {δ : Real}, LT.lt (0 : Real) δ → And (Eq (P a) (0 : EuclideanSpace Real (Fin m))) (Exists fun (R : Real) => And (LT.lt (0 : Real) R) (Exists fun (V : Set (EuclideanSpace Real (Fin m))) => And (IsOpen V) (And (Membership.mem V a) (And (LE.le (Metric.closedBall a R) V) (And (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem V x → Eq (G (P x)) x) (And (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem V x → Eq (r x) (HMul.hMul (Neg.neg c) (WithLp.ofLp (P x) k))) (Set.MapsTo P (Inter.inter (Metric.closedBall a R) (Set.ofPred fun (x : EuclideanSpace Real (Fin m)) => LE.le (r x) (0 : Real))) (Inter.inter (Metric.ball (0 : EuclideanSpace Real (Fin m)) δ) (Set.ofPred fun (z : EuclideanSpace Real (Fin m)) => LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp z k))))))))))
public abbrev _RestrCutC_t81 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {P G : E → E} {a : E}, ContDiff Real (3 : WithTop ENat) P → ContDiff Real (3 : WithTop ENat) G → Eq (G (0 : E)) a → Filter.EventuallyEq (nhds (0 : E)) (fun (z : E) => P (G z)) id → ∀ {δ : Real}, LT.lt (0 : Real) δ → And (Eq (P a) (0 : E)) (Exists fun (R : Real) => And (LT.lt (0 : Real) R) (Exists fun (V : Set E) => And (IsOpen V) (And (Membership.mem V a) (And (LE.le (Metric.closedBall a R) V) (And (∀ (x : E), Membership.mem V x → Eq (G (P x)) x) (Set.MapsTo P V (Metric.ball (0 : E) δ)))))))
public abbrev _RestrCutC_t82 : Prop := ∀ {m : Nat} (k : Fin m) {r : EuclideanSpace Real (Fin m) → Real}, ContDiff Real (WithTop.some Top.top) r → ∀ (x : EuclideanSpace Real (Fin m)), Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real) → ∀ {U : Set (EuclideanSpace Real (Fin m))}, IsOpen U → Membership.mem U x → Exists fun (c : Real) => Exists fun (C : Real) => Exists fun (G : EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin m)) => Exists fun (P : EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin m)) => And (LT.lt (0 : Real) c) (And (LE.le (1 : Real) C) (And (ContDiff Real (WithTop.some Top.top) G) (And (ContDiff Real (WithTop.some Top.top) P) (And (Eq (G (0 : EuclideanSpace Real (Fin m))) x) (∀ (z : EuclideanSpace Real (Fin m)), Membership.mem (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) (2 : Real)) z → And (Membership.mem U (G z)) (And (Filter.EventuallyEq (nhds z) (fun (y : EuclideanSpace Real (Fin m)) => P (G y)) id) (And (Eq (HSub.hSub (r (G z)) (r x)) (HMul.hMul (Neg.neg c) (WithLp.ofLp z k))) (And (LE.le (Norm.norm (fderiv Real G z)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) G z)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (3 : Nat) G z)) C) (And (LE.le (Norm.norm (fderiv Real P (G z))) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (4 : Nat) G z)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) P (G z))) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (3 : Nat) P (G z))) C) (LE.le (Norm.norm (iteratedFDeriv Real (4 : Nat) P (G z))) C)))))))))))))))
public abbrev _RestrCutC_t83 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [CompleteSpace E] (P : E → E), ContDiff Real (WithTop.some Top.top) P → ∀ (x : E), Eq (P x) (0 : E) → HasFDerivAt P (ContinuousLinearMap.id Real E) x → Exists fun (G : E → E) => Exists fun (R : Real) => Exists fun (V : Set E) => And (ContDiff Real (WithTop.some Top.top) G) (And (LT.lt (0 : Real) R) (And (IsOpen V) (And (Bornology.IsBounded V) (And (Membership.mem V x) (And (Eq (G (0 : E)) x) (And (Set.MapsTo G (Metric.ball (0 : E) R) V) (And (Set.MapsTo P V (Metric.ball (0 : E) R)) (And (∀ (y : E), Membership.mem (Metric.ball (0 : E) R) y → Eq (P (G y)) y) (∀ (z : E), Membership.mem V z → Eq (G (P z)) z)))))))))
public abbrev _RestrCutC_t84 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (r : E → Real) (x : E) (g : ContinuousLinearMap (RingHom.id Real) E Real) (w : E), Eq (OAI.Analysis.PDE.Elliptic.flatteningMap r x g w x) (0 : E)
public abbrev _RestrCutC_t85 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (r : E → Real) (x : E) (g : ContinuousLinearMap (RingHom.id Real) E Real) (w : E), Eq (DFunLike.coe g w) (1 : Real) → ∀ (y : E), Eq (DFunLike.coe g (OAI.Analysis.PDE.Elliptic.flatteningMap r x g w y)) (HSub.hSub (r y) (r x))
public abbrev _RestrCutC_t86 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {x : E} {g : ContinuousLinearMap (RingHom.id Real) E Real}, HasFDerivAt r g x → ∀ (w : E), HasFDerivAt (OAI.Analysis.PDE.Elliptic.flatteningMap r x g w) (ContinuousLinearMap.id Real E) x
public abbrev _RestrCutC_t87 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {u : E → Real} {g : E → E} {x : E}, ContDiffAt Real (2 : WithTop ENat) u (g x) → ContDiffAt Real (2 : WithTop ENat) g x → Eq (fderiv Real (gradient fun (y : E) => u (g y)) x) (HAdd.hAdd (ContinuousLinearMap.comp (DFunLike.coe ContinuousLinearMap.adjoint (fderiv Real g x)) (ContinuousLinearMap.comp (fderiv Real (gradient u) (g x)) (fderiv Real g x))) (fderiv Real (gradient fun (y : E) => DFunLike.coe (fderiv Real u (g x)) (g y)) x))
public abbrev _RestrCutC_t88 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (L : ContinuousLinearMap (RingHom.id Real) E Real) {g : E → E} {x : E}, ContDiffAt Real (2 : WithTop ENat) g x → LE.le (Norm.norm (fderiv Real (gradient fun (y : E) => DFunLike.coe L (g y)) x)) (HMul.hMul (Norm.norm L) (Norm.norm (iteratedFDeriv Real (2 : Nat) g x)))
public abbrev _RestrCutC_t89 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real} {x : E}, ContDiffAt Real (2 : WithTop ENat) f x → ∀ (v w : E), Eq (Inner.inner Real (DFunLike.coe (fderiv Real (gradient f) x) v) w) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) x) v) w)
public abbrev _RestrCutC_t90 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {P F : E → E} {y : E}, DifferentiableAt Real P (F y) → DifferentiableAt Real F y → Filter.EventuallyEq (nhds y) (fun (z : E) => P (F z)) id → Eq (ContinuousLinearMap.comp (fderiv Real F y) (fderiv Real P (F y))) (ContinuousLinearMap.id Real E)
public abbrev _RestrCutC_t91 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (T D : ContinuousLinearMap (RingHom.id Real) E E) {C : Real}, Eq (ContinuousLinearMap.comp D T) (ContinuousLinearMap.id Real E) → LE.le (Norm.norm D) C → ∀ (v : E), LE.le (Norm.norm v) (HMul.hMul C (Norm.norm (DFunLike.coe T v)))
public abbrev _RestrCutC_t92 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (T D A : ContinuousLinearMap (RingHom.id Real) E E) {C lam L : Real}, LT.lt (0 : Real) C → LE.le (0 : Real) lam → LE.le (0 : Real) L → Eq (ContinuousLinearMap.comp T D) (ContinuousLinearMap.id Real E) → LE.le (Norm.norm T) C → LE.le (Norm.norm D) C → (∀ (v : E), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe A v))) → (∀ (v : E), LE.le (Inner.inner Real v (DFunLike.coe A v)) (HMul.hMul L (HPow.hPow (Norm.norm v) (2 : Nat)))) → ∀ (v : E), And (LE.le (HMul.hMul (HDiv.hDiv lam (HPow.hPow C (2 : Nat))) (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator T A) v))) (LE.le (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator T A) v)) (HMul.hMul (HMul.hMul L (HPow.hPow C (2 : Nat))) (HPow.hPow (Norm.norm v) (2 : Nat))))
public abbrev _RestrCutC_t93 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : CompleteSpace E] (T A : ContinuousLinearMap (RingHom.id Real) E E) (v : E), Eq (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator T A) v)) (Inner.inner Real (DFunLike.coe (DFunLike.coe ContinuousLinearMap.adjoint T) v) (DFunLike.coe A (DFunLike.coe (DFunLike.coe ContinuousLinearMap.adjoint T) v)))
public abbrev _RestrCutC_t94 : Prop := ∀ {E : Type 0} {F : Type 0} {G : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace Real G] {g : E → F} {f : F → G} {x : E}, ContDiffAt Real (2 : WithTop ENat) f (g x) → ContDiffAt Real (2 : WithTop ENat) g x → ∀ (v w : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (y : E) => f (g y)) x) v) w) (HAdd.hAdd (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (g x)) (DFunLike.coe (fderiv Real g x) v)) (DFunLike.coe (fderiv Real g x) w)) (DFunLike.coe (fderiv Real f (g x)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real g) x) v) w)))
public abbrev _RestrCutC_t95 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (L : ContinuousLinearMap (RingHom.id Real) E Real) {g : E → E} {x : E}, ContDiffAt Real (2 : WithTop ENat) g x → ∀ (v w : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (y : E) => DFunLike.coe L (g y)) x) v) w) (DFunLike.coe L (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real g) x) v) w))
public abbrev _RestrCutC_t96 : Prop := ∀ {m : Nat} (A B : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)) (L : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), (∀ (v w : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (DFunLike.coe A v) w) (DFunLike.coe (DFunLike.coe B (DFunLike.coe L v)) (DFunLike.coe L w))) → LE.le (Norm.norm A) (HMul.hMul (Norm.norm B) (HPow.hPow (Norm.norm L) (2 : Nat)))
public abbrev _RestrCutC_t97 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (f : E → F) (hf : ContDiff Real (1 : WithTop ENat) f) (hfc : HasCompactSupport f) {α : Real} (hα : LE.le (0 : Real) α) (hα1 : LE.le α (1 : Real)) (x : E), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.compactC1Holder f hf hfc hα hα1)) x) (f x)
public abbrev _RestrCutC_t98 : Prop := ∀ {m : Nat} (hm : LE.le (3 : Nat) m) {α R : Real} (hα : LT.lt (0 : Real) α) (hα1 : LT.lt α (1 : Real)) (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α) (hB : ∀ (x : EuclideanSpace Real (Fin m)), Not (Membership.mem (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) R) x) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x) (0 : Matrix (Fin m) (Fin m) Real)) (hsmall : LT.lt (HMul.hMul (HMul.hMul (2 : Real) (HMul.hMul (HMul.hMul (Nat.cast m) (Nat.cast m)) (Norm.norm B))) (Norm.norm (OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 R))) (1 : Real)), (∀ (x : EuclideanSpace Real (Fin m)), Matrix.PosDef (HSub.hSub (1 : Matrix (Fin m) (Fin m) Real) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x))) → ∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → HasCompactSupport u → ∀ (f : OAI.Analysis.PDE.Schauder.SupportedHolder m α R), (∀ (x : EuclideanSpace Real (Fin m)), Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun (y : EuclideanSpace Real (Fin m)) => HSub.hSub (1 : Matrix (Fin m) (Fin m) Real) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) y)) u x) (OAI.Analysis.PDE.Schauder.SupportedHolder.value f x)) → Exists fun (U : OAI.Analysis.PDE.Schauder.GlobalC2Holder m α) => And (Eq (OAI.Analysis.PDE.Schauder.globalC2Value U) u) (LE.le (Norm.norm U) (HMul.hMul (Norm.norm (OAI.Analysis.PDE.Schauder.smallMatrixSolutionOperator hm hα hα1 B hB hsmall)) (Norm.norm f)))
public abbrev _RestrCutC_t99 : Prop := ∀ {m : Nat}, LE.le (3 : Nat) m → ∀ {α : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → HasCompactSupport u → ∀ (H : Real), LE.le (0 : Real) H → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (Laplacian.laplacian u x) (Laplacian.laplacian u y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x z : EuclideanSpace Real (Fin m)), LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) z) (fderiv Real (fderiv Real u) x))) (HMul.hMul (HMul.hMul C H) (HPow.hPow (Norm.norm (HSub.hSub z x)) α)))
public abbrev _RestrCutC_t100 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (χ u : E → Real), ContDiff Real (3 : WithTop ENat) χ → ContDiff Real (2 : WithTop ENat) u → ∀ (v w : E), ContDiff Real (1 : WithTop ENat) (OAI.Analysis.PDE.Schauder.cutoffCommutatorEntry χ u v w)
public abbrev _RestrCutC_t101 : Prop := ∀ {m : Nat} {α : Real} (u : OAI.Analysis.PDE.Schauder.GlobalC2Holder m α), ContDiff Real (2 : WithTop ENat) (OAI.Analysis.PDE.Schauder.globalC2Value u)
public abbrev _RestrCutC_t102 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (ℓ : E → Real), Continuous ℓ → ∀ (f g : E → F), ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → (∀ (y : E), Eq (ℓ y) (0 : Real) → Eq (f y) (g y)) → (∀ (y : E), Eq (ℓ y) (0 : Real) → Eq (fderiv Real f y) (fderiv Real g y)) → (∀ (y : E), Eq (ℓ y) (0 : Real) → Eq (fderiv Real (fderiv Real f) y) (fderiv Real (fderiv Real g) y)) → ContDiff Real (2 : WithTop ENat) (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g)
public abbrev _RestrCutC_t103 : Prop := ∀ {m : Nat} (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → Continuous (Laplacian.laplacian u)
public abbrev _RestrCutC_t104 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real), Matrix.PosDef A → ∀ (k : Fin m) {ell Λ : Real}, LT.lt (0 : Real) ell → LE.le (0 : Real) Λ → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (HMul.hMul ell (HPow.hPow (Norm.norm x) (2 : Nat))) (Inner.inner Real x (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x))) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (Inner.inner Real x (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x)) (HMul.hMul Λ (HPow.hPow (Norm.norm x) (2 : Nat)))) → Exists fun (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) => Exists fun (c : Real) => And (LT.lt (0 : Real) c) (And (Eq (OAI.Analysis.PDE.Schauder.linearEllipticMatrix (ContinuousLinearEquiv.toContinuousLinearMap L)) A) (And (∀ (x : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (DFunLike.coe L x) k) (HMul.hMul c (WithLp.ofLp x k))) (And (LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap L)) (Real.sqrt Λ)) (LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm L))) (Inv.inv (Real.sqrt ell))))))
public abbrev _RestrCutC_t105 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real), Matrix.PosDef A → Exists fun (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) => And (Eq (OAI.Analysis.PDE.Schauder.linearEllipticMatrix (ContinuousLinearEquiv.toContinuousLinearMap L)) A) (∀ (x : EuclideanSpace Real (Fin m)), Eq (HPow.hPow (Norm.norm (DFunLike.coe L x)) (2 : Nat)) (Inner.inner Real x (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x)))
public abbrev _RestrCutC_t106 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : Real), LE.le (0 : Real) r → Exists fun (B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) => And (∀ (x : E), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x) (HSMul.hSMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 : Real) x) (OAI.Analysis.PDE.Schauder.dilatedDifference (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) x₀ r x))) (And (LE.le (Norm.norm B) (HMul.hMul (HMul.hMul C (Norm.norm f)) (HPow.hPow r α))) (∀ (x : E), Not (Membership.mem (Metric.closedBall (0 : E) (2 : Real)) x) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x) (0 : F))))
public abbrev _RestrCutC_t107 : Prop := ∀ {m : Nat} {α : Real} (u : OAI.Analysis.PDE.Schauder.GlobalC2Holder m α), Eq (OAI.Analysis.PDE.Schauder.globalC2Value u) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u))
public abbrev _RestrCutC_t108 : Prop := ∀ {m : Nat} {α : Real} (hα : LE.le (0 : Real) α) (u : OAI.Analysis.PDE.Schauder.GlobalC2Holder m α) (x : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Schauder.globalHessianHolder hα) u)) x) (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.globalC2Value u)) x)
public abbrev _RestrCutC_t109 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (χ u : E → Real), HasCompactSupport χ → ∀ (v w : E), HasCompactSupport (OAI.Analysis.PDE.Schauder.cutoffCommutatorEntry χ u v w)
public abbrev _RestrCutC_t110 : Prop := ∀ {m : Nat} {α ε : Real}, LT.lt (0 : Real) α → LT.lt (0 : Real) ε → Exists fun (B : Real) => And (GT.gt B (0 : Real)) (∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → HasCompactSupport u → ∀ (H M : Real), LE.le (0 : Real) H → LE.le (0 : Real) M → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (abs (u x)) M) → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (Norm.norm (fderiv Real (fderiv Real u) x)) (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul B M)))
public abbrev _RestrCutC_t111 : Prop := ∀ {m : Nat} (A : EuclideanSpace Real (Fin m) → Matrix (Fin m) (Fin m) Real) (u : EuclideanSpace Real (Fin m) → Real) (x : EuclideanSpace Real (Fin m)), Eq (HSub.hSub (Laplacian.laplacian u x) (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x)) (Finset.sum Finset.univ fun (i : Fin m) => Finset.sum Finset.univ fun (j : Fin m) => HMul.hMul (HSub.hSub (ite (Eq i j) (1 : Real) (0 : Real)) (A x i j)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))))
public abbrev _RestrCutC_t112 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real), Eq (OAI.Analysis.PDE.Schauder.linearEllipticMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (HMul.hMul A (Matrix.transpose A))
public abbrev _RestrCutC_t113 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real) (B : OAI.Analysis.PDE.Schauder.EuclideanHessian m), Eq (DFunLike.coe (OAI.Analysis.PDE.Schauder.matrixHessianFunctional A) B) (Finset.sum Finset.univ fun (i : Fin m) => Finset.sum Finset.univ fun (j : Fin m) => HMul.hMul (A i j) (DFunLike.coe (DFunLike.coe B (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))))
public abbrev _RestrCutC_t114 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (v w : EuclideanSpace Real (Fin m)), MeasureTheory.Integrable (fun (y : EuclideanSpace Real (Fin m)) => DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (ContDiffBump.normed φ MeasureTheory.MeasureSpace.volume)) y) v) w) MeasureTheory.MeasureSpace.volume
public abbrev _RestrCutC_t115 : Prop := ∀ {m : Nat} (A : EuclideanSpace Real (Fin m) → Matrix (Fin m) (Fin m) Real) (χ u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) χ → ContDiff Real (2 : WithTop ENat) u → ∀ (x : EuclideanSpace Real (Fin m)), Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator A (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (χ y) (u y)) x) (HAdd.hAdd (HMul.hMul (χ x) (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x)) (Finset.sum Finset.univ fun (i : Fin m) => Finset.sum Finset.univ fun (j : Fin m) => HMul.hMul (A x i j) (OAI.Analysis.PDE.Schauder.cutoffCommutatorEntry χ u (EuclideanSpace.single i (1 : Real)) (EuclideanSpace.single j (1 : Real)) x)))
public abbrev _RestrCutC_t116 : Prop := ∀ {m : Nat} (A : EuclideanSpace Real (Fin m) → Matrix (Fin m) (Fin m) Real) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x₀ x : EuclideanSpace Real (Fin m)) (r : Real), Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun (y : EuclideanSpace Real (Fin m)) => A (HAdd.hAdd x₀ (HSMul.hSMul r y))) (fun (y : EuclideanSpace Real (Fin m)) => u (HAdd.hAdd x₀ (HSMul.hSMul r y))) x) (HMul.hMul (HPow.hPow r (2 : Nat)) (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u (HAdd.hAdd x₀ (HSMul.hSMul r x))))
public abbrev _RestrCutC_t117 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (u : E → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (L : ContinuousLinearMap (RingHom.id Real) E E) (x₀ x v w : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (y : E) => u (HAdd.hAdd x₀ (DFunLike.coe L y))) x) v) w) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) (HAdd.hAdd x₀ (DFunLike.coe L x))) (DFunLike.coe L v)) (DFunLike.coe L w))
public abbrev _RestrCutC_t118 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (ℓ : E → Real), Continuous ℓ → ∀ (f g : E → F), ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → (∀ (y : E), Eq (ℓ y) (0 : Real) → Eq (f y) (g y)) → (∀ (y : E), Eq (ℓ y) (0 : Real) → Eq (fderiv Real f y) (fderiv Real g y)) → (∀ (y : E), Eq (ℓ y) (0 : Real) → Eq (fderiv Real (fderiv Real f) y) (fderiv Real (fderiv Real g) y)) → ∀ (x : E), Eq (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g)) x) (OAI.Analysis.PDE.Schauder.levelGlue ℓ (fderiv Real (fderiv Real f)) (fderiv Real (fderiv Real g)) x)
public abbrev _RestrCutC_t119 : Prop := ∀ {m : Nat} (hm : LE.le (3 : Nat) m) {α R : Real} (hα : LT.lt (0 : Real) α) (hα1 : LT.lt α (1 : Real)) (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Schauder.EuclideanHessian m) Real) α) (ha : ∀ (x : EuclideanSpace Real (Fin m)), Not (Membership.mem (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) R) x) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value a) x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Schauder.EuclideanHessian m) Real)) (hsmall : LT.lt (HMul.hMul (HMul.hMul (2 : Real) (Norm.norm a)) (Norm.norm (OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 R))) (1 : Real)) (f : OAI.Analysis.PDE.Schauder.SupportedHolder m α R), LE.le (Norm.norm (DFunLike.coe (OAI.Analysis.PDE.Schauder.smallCoefficientSolutionOperator hm hα hα1 a ha hsmall) f)) (HMul.hMul (Norm.norm (OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 R)) (HDiv.hDiv (Norm.norm f) (HSub.hSub (1 : Real) (Norm.norm (OAI.Analysis.PDE.Schauder.coefficientFeedback hm hα hα1 a ha)))))
public abbrev _RestrCutC_t120 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → HasCompactSupport u → ∀ (x v w : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.smoothData φ u)) x) v) w) (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (ContDiffBump.normed φ MeasureTheory.MeasureSpace.volume)) y) w) v) (u (HSub.hSub x y)))
public abbrev _RestrCutC_t121 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real) (i j : Fin m), Eq (WithLp.ofLp (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (EuclideanSpace.single j (1 : Real))) i) (A i j)
public abbrev _RestrCutC_t122 : Prop := ∀ {m : Nat} (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a L x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (OAI.Analysis.PDE.Variational.coordinateWrap J a L x) (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J L) fun (i : Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) => Neg.neg (Int.floor (HDiv.hDiv (HSub.hSub (x (Subtype.val i)) (a (Subtype.val i))) (L (Subtype.val i))))))
public abbrev _RestrCutC_t123 : Prop := ∀ {m : Nat} (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)), IsOpen Ω → ∀ (η : OAI.Analysis.PDE.Variational.CellCoordinates m → Real) (hη : ContDiff Real (1 : WithTop ENat) η) {M K : Real} (hM : ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (abs (η x)) M) (hK : ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (OAI.Analysis.PDE.Variational.cellGradient η x)) K), (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem Ω x → Eq (η x) (1 : Real)) → ∀ (p : OAI.Analysis.PDE.Weak.H1Pair m), Filter.Eventually (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => Membership.mem Ω x → And (Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK) p))) x) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst p)) x)) (Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK) p))) x) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x))) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume)
public abbrev _RestrCutC_t124 : Prop := ∀ {m : Nat} (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le a b → (∀ (i : Fin (HAdd.hAdd m (1 : Nat))), Membership.mem J i → LT.lt (a i) (b i)) → ∀ (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)), IsOpen Ω → LE.le Ω (OAI.Analysis.PDE.Variational.transverseInterior J a b) → (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem Ω (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z)) → Membership.mem Ω x) → ∀ (k : Fin (HAdd.hAdd m (1 : Nat))), (∀ (y : Fin m → Real), Membership.mem (Set.Icc (Function.comp a (Fin.succAbove k)) (Function.comp b (Fin.succAbove k))) y → Not (Membership.mem Ω (Fin.insertNth k (b k) y))) → ∀ (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)), MeasureTheory.AEStronglyMeasurable A MeasureTheory.MeasureSpace.volume → ∀ {M lam : Real}, LE.le (0 : Real) M → Filter.Eventually (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LE.le (Norm.norm (A x)) M) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) → LT.lt (0 : Real) lam → Filter.Eventually (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => ∀ (v : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (A x) v))) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) → (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (A (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))) (A x)) → ∀ (f : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) x), Exists fun (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (HSub.hSub b a))) => And (OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A x) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (Subtype.val u) x)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f)) (LE.le (HMul.hMul lam (Norm.norm u)) (HMul.hMul (HMul.hMul (2 : Real) (HSub.hSub (b k) (a k))) (Norm.norm f)))
public abbrev _RestrCutC_t125 : Prop := ∀ {m : Nat} (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m), (∀ (i : Fin (HAdd.hAdd m (1 : Nat))), Membership.mem J i → LT.lt (a i) (b i)) → ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem (OAI.Analysis.PDE.Variational.transverseBox J a b) x → Exists fun (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) => Membership.mem (Set.Icc a b) (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))
public abbrev _RestrCutC_t126 : Prop := ∀ {m : Nat} (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le a b → (∀ (i : Fin (HAdd.hAdd m (1 : Nat))), Membership.mem J i → LT.lt (a i) (b i)) → ∀ (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)), (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem Ω (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z)) → Membership.mem Ω x) → ∀ (k : Fin (HAdd.hAdd m (1 : Nat))), Not (Membership.mem J k) → (∀ (y : Fin m → Real), Membership.mem (Set.Icc (Function.comp a (Fin.succAbove k)) (Function.comp b (Fin.succAbove k))) y → Not (Membership.mem Ω (Fin.insertNth k (b k) y))) → ∀ (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (HSub.hSub b a))) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) (f : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) x), OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (Subtype.val u) y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f) → ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem (OAI.Analysis.PDE.Variational.transverseInterior J a b) x → Exists fun (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) => Exists fun (q : OAI.Analysis.PDE.Weak.H1Pair m) => Exists fun (F : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x) => And (IsOpen U) (And (Membership.mem U x) (And (Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω) q) (And (OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Inter.inter Ω U) (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A y) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) y)) (MeasureTheory.AEEqFun.cast (Subtype.val F))) (Filter.Eventually (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => Membership.mem U y → And (Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst q)) y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (DFunLike.coe (OAI.Analysis.PDE.Variational.periodicValue a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (HSub.hSub b a))) u) y)) (And (Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (Subtype.val u) y)) (Eq (MeasureTheory.AEEqFun.cast (Subtype.val F) y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y)))) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume)))))
public abbrev _RestrCutC_t127 : Prop := ∀ {m : Nat} (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le a b → (∀ (i : Fin (HAdd.hAdd m (1 : Nat))), Membership.mem J i → LT.lt (a i) (b i)) → ∀ (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)), IsOpen Ω → LE.le Ω (OAI.Analysis.PDE.Variational.transverseInterior J a b) → (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem Ω (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z)) → Membership.mem Ω x) → ∀ (k : Fin (HAdd.hAdd m (1 : Nat))), Not (Membership.mem J k) → (∀ (y : Fin m → Real), Membership.mem (Set.Icc (Function.comp a (Fin.succAbove k)) (Function.comp b (Fin.succAbove k))) y → Not (Membership.mem Ω (Fin.insertNth k (b k) y))) → ∀ (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (HSub.hSub b a))) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) (f : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) x), OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (Subtype.val u) y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f) → ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem Ω x → Exists fun (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) => Exists fun (q : OAI.Analysis.PDE.Weak.H1Pair m) => Exists fun (F : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x) => And (IsOpen U) (And (Membership.mem U x) (And (LE.le U Ω) (And (Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Set.univ) q) (And (OAI.Analysis.PDE.Weak.WeakDivergenceEquation U (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A y) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) y)) (MeasureTheory.AEEqFun.cast (Subtype.val F))) (Filter.Eventually (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => Membership.mem U y → And (Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst q)) y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (DFunLike.coe (OAI.Analysis.PDE.Variational.periodicValue a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (HSub.hSub b a))) u) y)) (And (Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (Subtype.val u) y)) (Eq (MeasureTheory.AEEqFun.cast (Subtype.val F) y) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y)))) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume))))))
public abbrev _RestrCutC_t128 : Prop := ∀ {m : Nat} {H : Type 0} [inst : NormedAddCommGroup H] (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m), (∀ (i : Fin (HAdd.hAdd m (1 : Nat))), Membership.mem J i → LT.lt (a i) (b i)) → ∀ (f : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) H (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) => Membership.mem (MeasureTheory.Lp H (2 : ENNReal) (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b))) x) (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f x)
public abbrev _RestrCutC_t129 : Prop := ∀ {m : Nat} {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H H' : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f f' : OAI.Analysis.PDE.Variational.CellCoordinates m → Real}, OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f → LE.le Ω' Ω → Filter.Eventually (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => Membership.mem Ω' x → Eq (H' x) (H x)) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) → Filter.Eventually (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => Membership.mem Ω' x → Eq (f' x) (f x)) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) → OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω' H' f'
public abbrev _RestrCutC_t130 : Prop := ∀ {m : Nat} {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : OAI.Analysis.PDE.Weak.H1Pair m}, Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω) p → ∀ (η : OAI.Analysis.PDE.Variational.CellCoordinates m → Real) (hη : ContDiff Real (WithTop.some Top.top) η) {M K : Real} (hM : ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (abs (η x)) M) (hK : ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (OAI.Analysis.PDE.Variational.cellGradient η x)) K), LE.le (Inter.inter (tsupport η) Ω) Ω' → Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω') (DFunLike.coe (OAI.Analysis.PDE.Weak.cutoffH1Pair η (ContDiff.of_le hη (Iff.mpr WithTop.coe_le_coe le_top)) hM hK) p)
public abbrev _RestrCutC_t131 : Prop := ∀ {m : Nat} {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen Ω → ∀ {p : OAI.Analysis.PDE.Weak.H1Pair m}, Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω₀) p → ∀ (i k : Fin (HAdd.hAdd m (1 : Nat))) (g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m), MeasureTheory.MemLp g (2 : ENNReal) MeasureTheory.MeasureSpace.volume → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω (Pi.single i (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p))) g → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω (Pi.single k (1 : Real)) (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x) i) fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (g x) k
public abbrev _RestrCutC_t132 : Prop :=    ∀ {m : Nat} {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)},
     IsOpen Ω →
       ∀ {p : OAI.Analysis.PDE.Weak.H1Pair m},
         Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω₀) p →
           ∀ (k : Fin (HAdd.hAdd m (1 : Nat)))
             (a :
               Fin (HAdd.hAdd m (1 : Nat)) →
                 Fin (HAdd.hAdd m (1 : Nat)) → OAI.Analysis.PDE.Variational.CellCoordinates m → Real),
             (∀ (i j : Fin (HAdd.hAdd m (1 : Nat))), ContDiff Real (WithTop.some Top.top) (a i j)) →
               ∀ {M D lam : Real},
                 LT.lt (0 : Real) lam →
                   (∀ (i j : Fin (HAdd.hAdd m (1 : Nat))) (x : OAI.Analysis.PDE.Variational.CellCoordinates m),
                       LE.le (Norm.norm (a i j x)) M) →
                     (∀ (i j l : Fin (HAdd.hAdd m (1 : Nat))) (x : OAI.Analysis.PDE.Variational.CellCoordinates m),
                         LE.le (Norm.norm (DFunLike.coe (fderiv Real (a i j) x) (Pi.single l (1 : Real)))) D) →
                       (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le lam (a k k x)) →
                         ∀
                           (H :
                             OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m),
                           MeasureTheory.MemLp H (2 : ENNReal) MeasureTheory.MeasureSpace.volume →
                             (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (i : Fin (HAdd.hAdd m (1 : Nat))),
                                 Eq (WithLp.ofLp (H x) i)
                                   (Finset.sum Finset.univ fun (j : Fin (HAdd.hAdd m (1 : Nat))) =>
                                     HMul.hMul (a i j x)
                                       (WithLp.ofLp (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x) j))) →
                               ∀ (f : OAI.Analysis.PDE.Variational.CellCoordinates m → Real),
                                 MeasureTheory.MemLp f (2 : ENNReal) MeasureTheory.MeasureSpace.volume →
                                   OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f →
                                     ∀
                                       (g :
                                         Fin (HAdd.hAdd m (1 : Nat)) →
                                           OAI.Analysis.PDE.Variational.CellCoordinates m →
                                             OAI.Analysis.PDE.Variational.CellVectors m),
                                       (∀ (i : Fin (HAdd.hAdd m (1 : Nat))),
                                           MeasureTheory.MemLp (g i) (2 : ENNReal) MeasureTheory.MeasureSpace.volume) →
                                         (∀ (i : Fin (HAdd.hAdd m (1 : Nat))),
                                             Ne i k →
                                               OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn
                                                 MeasureTheory.MeasureSpace.volume Ω (Pi.single i (1 : Real))
                                                 (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p))) (g i)) →
                                           have G := fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) =>
                                             HDiv.hDiv
                                               (HSub.hSub
                                                 (HSub.hSub
                                                   (HSub.hSub (Neg.neg (f x))
                                                     (Finset.sum (Finset.erase Finset.univ k)
                                                       fun (i : Fin (HAdd.hAdd m (1 : Nat))) =>
                                                       Finset.sum Finset.univ fun (j : Fin (HAdd.hAdd m (1 : Nat))) =>
                                                         HAdd.hAdd (HMul.hMul (a i j x) (WithLp.ofLp (g i x) j))
                                                           (HMul.hMul
                                                             (DFunLike.coe (fderiv Real (a i j) x)
                                                               (Pi.single i (1 : Real)))
                                                             (WithLp.ofLp
                                                               (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x)
                                                               j))))
                                                   (Finset.sum (Finset.erase Finset.univ k)
                                                     fun (j : Fin (HAdd.hAdd m (1 : Nat))) =>
                                                     HAdd.hAdd (HMul.hMul (a k j x) (WithLp.ofLp (g j x) k))
                                                       (HMul.hMul
                                                         (DFunLike.coe (fderiv Real (a k j) x) (Pi.single k (1 : Real)))
                                                         (WithLp.ofLp
                                                           (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x) j))))
                                                 (HMul.hMul (DFunLike.coe (fderiv Real (a k k) x) (Pi.single k (1 : Real)))
                                                   (WithLp.ofLp (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x)
                                                     k)))
                                               (a k k x);
                                           And (MeasureTheory.MemLp G (2 : ENNReal) MeasureTheory.MeasureSpace.volume)
                                             (OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn
                                               MeasureTheory.MeasureSpace.volume Ω (Pi.single k (1 : Real))
                                               (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) =>
                                                 WithLp.ofLp (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x) k)
                                               G)
public abbrev _RestrCutC_t133 : Prop := ∀ {m : Nat} {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {q : OAI.Analysis.PDE.Weak.H1Pair m}, Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω) q → ∀ (j : Fin (HAdd.hAdd m (1 : Nat))) (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → Real), ContDiff Real (1 : WithTop ENat) φ → HasCompactSupport φ → Eq (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => HMul.hMul (WithLp.ofLp (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) x) j) (φ x)) (Neg.neg (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => HMul.hMul (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst q)) x) (DFunLike.coe (fderiv Real φ x) (Pi.single j (1 : Real)))))
public abbrev _RestrCutC_t134 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace Real X] [inst_2 : MeasurableSpace X] [inst_3 : NormedAddCommGroup E] [inst_4 : InnerProductSpace Real E] (μ : MeasureTheory.Measure X) {Ω : Set X} {v : X} {u g : X → E}, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative μ v u g → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω v u g
public abbrev _RestrCutC_t135 : Prop := ∀ {m : Nat} {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m} {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω v u g → ∀ (j : Fin (HAdd.hAdd m (1 : Nat))) (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → Real), ContDiff Real (1 : WithTop ENat) φ → HasCompactSupport φ → LE.le (tsupport φ) Ω → Eq (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => HMul.hMul (WithLp.ofLp (g x) j) (φ x)) (Neg.neg (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => HMul.hMul (WithLp.ofLp (u x) j) (DFunLike.coe (fderiv Real φ x) v)))
public abbrev _RestrCutC_t136 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace Real X] [inst_2 : MeasurableSpace X] [inst_3 : NormedAddCommGroup E] [inst_4 : InnerProductSpace Real E] (μ : MeasureTheory.Measure X) {Ω : Set X} {v : X} {u g u' g' : X → E}, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω v u g → Filter.Eventually (fun (x : X) => Membership.mem Ω x → Eq (u x) (u' x)) (MeasureTheory.ae μ) → Filter.Eventually (fun (x : X) => Membership.mem Ω x → Eq (g x) (g' x)) (MeasureTheory.ae μ) → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω v u' g'
public abbrev _RestrCutC_t137 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace Real X] [inst_2 : MeasurableSpace X] [inst_3 : NormedAddCommGroup E] [inst_4 : InnerProductSpace Real E] (μ : MeasureTheory.Measure X) {Ω Ω' : Set X} {v : X} {u g : X → E}, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω v u g → LE.le Ω' Ω → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω' v u g
public abbrev _RestrCutC_t138 : Prop := ∀ {m : Nat} {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {w : OAI.Analysis.PDE.Variational.CellCoordinates m} {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}, MeasureTheory.MemLp u (2 : ENNReal) MeasureTheory.MeasureSpace.volume → MeasureTheory.MemLp g (2 : ENNReal) MeasureTheory.MeasureSpace.volume → (∀ (j : Fin (HAdd.hAdd m (1 : Nat))), OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω w (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (u x) j) fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (g x) j) → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω w u g
public abbrev _RestrCutC_t139 : Prop := ∀ {X : Type 0} {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace Real X] [inst_2 : MeasurableSpace X] [BorelSpace X] [inst_4 : NormedAddCommGroup E] [inst_5 : InnerProductSpace Real E] [CompleteSpace E] [inst_7 : NormedAddCommGroup F] [inst_8 : InnerProductSpace Real F] [CompleteSpace F] (μ : MeasureTheory.Measure X) [MeasureTheory.IsLocallyFiniteMeasure μ] {Ω : Set X} {v : X} (A : X → ContinuousLinearMap (RingHom.id Real) E F), ContDiff Real (1 : WithTop ENat) A → ∀ (u g : Subtype fun (x : MeasureTheory.AEEqFun X E μ) => Membership.mem (MeasureTheory.Lp E (2 : ENNReal) μ) x), OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω v (MeasureTheory.AEEqFun.cast (Subtype.val u)) (MeasureTheory.AEEqFun.cast (Subtype.val g)) → OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω v (fun (x : X) => DFunLike.coe (A x) (MeasureTheory.AEEqFun.cast (Subtype.val u) x)) fun (x : X) => HAdd.hAdd (DFunLike.coe (A x) (MeasureTheory.AEEqFun.cast (Subtype.val g) x)) (DFunLike.coe (DFunLike.coe (fderiv Real A x) v) (MeasureTheory.AEEqFun.cast (Subtype.val u) x))
public abbrev _RestrCutC_t140 : Prop := ∀ {m : Nat} {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m} {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω v u g → ∀ (j : Fin (HAdd.hAdd m (1 : Nat))), OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume Ω v (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (u x) j) fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (g x) j
public abbrev _RestrCutC_t141 : Prop := ∀ {X : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace Real X] [inst_2 : MeasurableSpace X] (μ : MeasureTheory.Measure X) {Ω : Set X} {w : X} {u g : X → Real}, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn μ Ω w u g → ∀ (φ : X → Real), ContDiff Real (1 : WithTop ENat) φ → HasCompactSupport φ → LE.le (tsupport φ) Ω → Eq (MeasureTheory.integral μ fun (x : X) => HMul.hMul (g x) (φ x)) (Neg.neg (MeasureTheory.integral μ fun (x : X) => HMul.hMul (u x) (DFunLike.coe (fderiv Real φ x) w)))
public abbrev _RestrCutC_t142 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, OAI.Analysis.PDE.Weak.SmoothBounded f → Exists fun (C : Real) => ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (f x)) C
public abbrev _RestrCutC_t143 : Prop := ∀ {m : Nat} {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (L : ContinuousLinearMap (RingHom.id Real) E F) {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, OAI.Analysis.PDE.Weak.SmoothBounded f → OAI.Analysis.PDE.Weak.SmoothBounded fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe L (f x)
public abbrev _RestrCutC_t144 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, OAI.Analysis.PDE.Weak.SmoothBounded f → ∀ (i : Fin (HAdd.hAdd m (1 : Nat))), OAI.Analysis.PDE.Weak.SmoothBounded (OAI.Analysis.PDE.Weak.coordinateDerivative f i)
public abbrev _RestrCutC_t145 : Prop := ∀ {m : Nat} {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H H' : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f f' : OAI.Analysis.PDE.Variational.CellCoordinates m → Real}, OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f → Filter.EventuallyEq (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) H H' → Filter.EventuallyEq (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) f f' → OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H' f'
public abbrev _RestrCutC_t146 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ] {U V : Set E}, IsOpen U → IsOpen V → Bornology.IsBounded V → ∀ {G P : E → E}, Continuous G → ContDiff Real (1 : WithTop ENat) P → Set.MapsTo G U V → Set.MapsTo P V U → (∀ (y : E), Membership.mem U y → Eq (P (G y)) y) → (∀ (z : E), Membership.mem V z → Eq (G (P z)) z) → MeasureTheory.Measure.QuasiMeasurePreserving G (MeasureTheory.Measure.restrict μ U) μ
public abbrev _RestrCutC_t147 : Prop := ∀ {m : Nat} {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen U → IsOpen V → IsOpen Ω → Bornology.IsBounded V → ∀ {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}, ContDiff Real (WithTop.some Top.top) G → ContDiff Real (WithTop.some Top.top) P → Set.MapsTo G U V → Set.MapsTo P V U → (∀ (y : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem U y → Eq (P (G y)) y) → (∀ (z : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem V z → Eq (G (P z)) z) → ∀ (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) (p q : OAI.Analysis.PDE.Weak.H1Pair m) (f w : OAI.Analysis.PDE.Variational.CellCoordinates m → Real), (∀ (y : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem U y → Eq (w y) (abs (ContinuousLinearMap.det (fderiv Real G y)))) → Filter.Eventually (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => Membership.mem U y → Eq (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) y) (DFunLike.coe (OAI.Analysis.PDE.Weak.chartGradientMap G y) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) (G y)))) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) → OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Inter.inter V Ω) (fun (z : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A z) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) z)) f → OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Inter.inter U (Set.preimage G Ω)) (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (OAI.Analysis.PDE.Weak.chartCoefficient A G P w y) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)) y)) fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => HMul.hMul (w y) (f (G y))
public abbrev _RestrCutC_t148 : Prop := ∀ {m : Nat} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → Real}, ContDiff Real (WithTop.some Top.top) η → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Variational.cellGradient η)
public abbrev _RestrCutC_t149 : Prop := ∀ {m : Nat} {A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)} {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} {w : OAI.Analysis.PDE.Variational.CellCoordinates m → Real}, ContDiff Real (WithTop.some Top.top) A → ContDiff Real (WithTop.some Top.top) G → ContDiff Real (WithTop.some Top.top) P → ContDiff Real (WithTop.some Top.top) w → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Weak.chartCoefficient A G P w)
public abbrev _RestrCutC_t150 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, ContDiff Real (WithTop.some Top.top) f → ∀ (i : Fin (HAdd.hAdd m (1 : Nat))), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Weak.coordinateDerivative f i)
public abbrev _RestrCutC_t151 : Prop := ∀ {m : Nat} (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) {n : WithTop ENat}, ContDiff Real n A → ∀ (i j : Fin (HAdd.hAdd m (1 : Nat))), ContDiff Real n fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => OAI.Analysis.PDE.Weak.realOperatorEntry (A x) i j
public abbrev _RestrCutC_t152 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] [CompleteSpace F] (u : E → F), ContDiff Real (1 : WithTop ENat) u → ∀ (v x : E) {h : Real}, Ne h (0 : Real) → Eq (OAI.Analysis.PDE.Weak.differenceQuotient v h u x) (intervalIntegral (fun (t : Real) => DFunLike.coe (fderiv Real u (HAdd.hAdd x (HSMul.hSMul t (HSMul.hSMul h v)))) v) (0 : Real) (1 : Real) MeasureTheory.MeasureSpace.volume)
public abbrev _RestrCutC_t153 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (A : X → ContinuousLinearMap (RingHom.id Real) E E) (θ : X → Real) (lam : Real) (x : X), Eq (OAI.Analysis.PDE.Weak.ellipticExtension A θ lam x) (HAdd.hAdd (HSMul.hSMul (θ x) (A x)) (HSMul.hSMul (HSub.hSub (1 : Real) (θ x)) (HSMul.hSMul lam (ContinuousLinearMap.id Real E))))
public abbrev _RestrCutC_t154 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedAddCommGroup E] [inst_2 : InnerProductSpace Real E] {A : X → ContinuousLinearMap (RingHom.id Real) E E} {θ : X → Real} {Ω : Set X} {lam : Real}, (∀ (x : X), Membership.mem (Set.Icc (0 : Real) (1 : Real)) (θ x)) → LE.le (tsupport θ) Ω → (∀ (x : X), Membership.mem Ω x → ∀ (z : E), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real (DFunLike.coe (A x) z) z)) → ∀ (x : X) (z : E), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real (DFunLike.coe (OAI.Analysis.PDE.Weak.ellipticExtension A θ lam x) z) z)
public abbrev _RestrCutC_t155 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {A : X → ContinuousLinearMap (RingHom.id Real) E E} {θ : X → Real} (lam : Real) {x : X}, Eq (θ x) (1 : Real) → Eq (OAI.Analysis.PDE.Weak.ellipticExtension A θ lam x) (A x)
public abbrev _RestrCutC_t156 : Prop := ∀ {m : Nat} {A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)} {θ : OAI.Analysis.PDE.Variational.CellCoordinates m → Real}, ContDiff Real (WithTop.some Top.top) A → ContDiff Real (WithTop.some Top.top) θ → HasCompactSupport θ → ∀ (lam : Real), OAI.Analysis.PDE.Weak.SmoothBounded (OAI.Analysis.PDE.Weak.ellipticExtension A θ lam)
public abbrev _RestrCutC_t157 : Prop := ∀ {m : Nat} {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen U → IsOpen V → Bornology.IsBounded U → Bornology.IsBounded V → ∀ {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}, ContDiff Real (WithTop.some Top.top) G → ContDiff Real (WithTop.some Top.top) P → Set.MapsTo G U V → Set.MapsTo P V U → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem U x → Eq (P (G x)) x) → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem V x → Eq (G (P x)) x) → Exists fun (T : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Weak.H1Pair m) (OAI.Analysis.PDE.Weak.H1Pair m)) => And (∀ (p : OAI.Analysis.PDE.Weak.H1Pair m), Filter.EventuallyEq (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst (DFunLike.coe T p)))) (Set.indicator U fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst p)) (G y))) (And (∀ (p : OAI.Analysis.PDE.Weak.H1Pair m), Filter.EventuallyEq (MeasureTheory.ae MeasureTheory.MeasureSpace.volume) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd (DFunLike.coe T p)))) (Set.indicator U fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (OAI.Analysis.PDE.Weak.chartGradientMap G y) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) (G y)))) (∀ (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)), LE.le Ω V → ∀ (p : OAI.Analysis.PDE.Weak.H1Pair m), Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Ω) p → Membership.mem (OAI.Analysis.PDE.Weak.H1Zero (Inter.inter U (Set.preimage G Ω))) (DFunLike.coe T p)))
public abbrev _RestrCutC_t158 : Prop := ∀ {m : Nat} {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen U → ∀ {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}, ContDiff Real (WithTop.some Top.top) G → ContDiff Real (WithTop.some Top.top) P → Set.MapsTo G U V → (∀ (y : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem U y → Eq (P (G y)) y) → ∀ (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) {lam : Real}, LT.lt (0 : Real) lam → (∀ (z : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem V z → ∀ (v : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real (DFunLike.coe (A z) v) v)) → ∀ {x : OAI.Analysis.PDE.Variational.CellCoordinates m}, Membership.mem U x → Exists fun (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) => Exists fun (w : OAI.Analysis.PDE.Variational.CellCoordinates m → Real) => Exists fun (lam' : Real) => And (IsOpen W) (And (Membership.mem W x) (And (LE.le W U) (And (ContDiff Real (WithTop.some Top.top) w) (And (LT.lt (0 : Real) lam') (And (∀ (y : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem W y → Eq (w y) (abs (ContinuousLinearMap.det (fderiv Real G y)))) (∀ (y : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem W y → ∀ (v : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam' (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real (DFunLike.coe (OAI.Analysis.PDE.Weak.chartCoefficient A G P w y) v) v)))))))
public abbrev _RestrCutC_t159 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] {Ω : Set E}, IsOpen Ω → ∀ {x : E}, Membership.mem Ω x → Exists fun (η : E → Real) => Exists fun (U : Set E) => And (IsOpen U) (And (Membership.mem U x) (And (LE.le U Ω) (And (ContDiff Real (WithTop.some Top.top) η) (And (HasCompactSupport η) (And (LE.le (tsupport η) Ω) (And (∀ (y : E), Membership.mem (Set.Icc (0 : Real) (1 : Real)) (η y)) (∀ (y : E), Membership.mem U y → Eq (η y) (1 : Real))))))))
public abbrev _RestrCutC_t160 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, ContDiff Real (WithTop.some Top.top) f → ∀ {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsCompact K → ∀ (c : E), (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Not (Membership.mem K x) → Eq (f x) c) → Exists fun (D : Real) => And (LE.le (0 : Real) D) (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (fderiv Real f x)) D)
public abbrev _RestrCutC_t161 : Prop := ∀ {X : Type 0} {E : Type 0} {F : Type 0} [inst : MeasurableSpace X] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {μ : MeasureTheory.Measure X} (A : X → ContinuousLinearMap (RingHom.id Real) E F) (hA : MeasureTheory.AEStronglyMeasurable A μ) {M : Real} (hM : Filter.Eventually (fun (x : X) => LE.le (Norm.norm (A x)) M) (MeasureTheory.ae μ)) (u : Subtype fun (x : MeasureTheory.AEEqFun X E μ) => Membership.mem (MeasureTheory.Lp E (2 : ENNReal) μ) x), Filter.EventuallyEq (MeasureTheory.ae μ) (MeasureTheory.AEEqFun.cast (Subtype.val (DFunLike.coe (OAI.Analysis.PDE.Weak.fieldMultiplierCLM A hA hM) u))) fun (x : X) => DFunLike.coe (A x) (MeasureTheory.AEEqFun.cast (Subtype.val u) x)
public abbrev _RestrCutC_t162 : Prop := ∀ {X : Type 0} {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup X] [inst_1 : NormedAddCommGroup E] [inst_2 : InnerProductSpace Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : InnerProductSpace Real F] (A : X → ContinuousLinearMap (RingHom.id Real) E F) {φ : X → E}, HasCompactSupport φ → HasCompactSupport fun (x : X) => DFunLike.coe (A x) (φ x)
public abbrev _RestrCutC_t163 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : NormedAddCommGroup X] [inst_1 : MeasurableSpace X] [BorelSpace X] [inst_3 : NormedAddCommGroup E] [inst_4 : InnerProductSpace Real E] (μ : MeasureTheory.Measure X) [MeasureTheory.IsLocallyFiniteMeasure μ] (u : Subtype fun (x : MeasureTheory.AEEqFun X E μ) => Membership.mem (MeasureTheory.Lp E (2 : ENNReal) μ) x) {φ : X → E}, Continuous φ → HasCompactSupport φ → MeasureTheory.Integrable (fun (x : X) => Inner.inner Real (MeasureTheory.AEEqFun.cast (Subtype.val u) x) (φ x)) μ
public abbrev _RestrCutC_t164 : Prop := ∀ {m : Nat} (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)), ContDiff Real (1 : WithTop ENat) A → ∀ {lam : Real}, LT.lt (0 : Real) lam → ∀ {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen Ω → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem Ω x → ∀ (z : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real (DFunLike.coe (A x) z) z)) → ∀ (p : OAI.Analysis.PDE.Weak.H1Pair m), Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Set.univ) p → ∀ (f : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x), OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A x) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p)) x)) (MeasureTheory.AEEqFun.cast (Subtype.val f)) → ∀ {x : OAI.Analysis.PDE.Variational.CellCoordinates m}, Membership.mem Ω x → Exists fun (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) => And (IsOpen V) (And (Membership.mem V x) (And (LE.le V Ω) (∀ (j : Fin (HAdd.hAdd m (1 : Nat))), Exists fun (q : OAI.Analysis.PDE.Weak.H1Pair m) => And (Membership.mem (OAI.Analysis.PDE.Weak.H1Zero Set.univ) q) (And (OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume V (Pi.single j (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst p))) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst q)))) (OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume V (Pi.single j (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p))) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q))))))))
public abbrev _RestrCutC_t165 : Prop := ∀ {m : Nat} (k : Fin (HAdd.hAdd m (1 : Nat))) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) (hA : ContDiff Real (WithTop.some Top.top) A) {lam Λ D : Real}, LT.lt (0 : Real) lam → LE.le (0 : Real) Λ → LE.le (0 : Real) D → ∀ (hAM : ∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (A x)) Λ), (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (fderiv Real A x)) D) → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (z : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real (DFunLike.coe (A x) z) z)) → ∀ (p : OAI.Analysis.PDE.Weak.H1Pair m), Membership.mem (OAI.Analysis.PDE.Weak.H1Zero (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LT.lt (0 : Real) (x k))) p → ∀ (f : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) Real MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp Real (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen U → OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Inter.inter (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LT.lt (0 : Real) (x k)) U) (MeasureTheory.AEEqFun.cast (Subtype.val (DFunLike.coe (OAI.Analysis.PDE.Weak.fieldMultiplierCLM A (Continuous.aestronglyMeasurable (ContDiff.continuous hA)) (Filter.Eventually.of_forall hAM)) (Prod.snd p)))) (MeasureTheory.AEEqFun.cast (Subtype.val f)) → ∀ (x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem U x₀ → Exists fun (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) => And (IsOpen V) (And (Membership.mem V x₀) (And (LE.le V U) (And (∀ (j : Fin (HAdd.hAdd m (1 : Nat))), Exists fun (g : Subtype fun (x : MeasureTheory.AEEqFun (OAI.Analysis.PDE.Variational.CellCoordinates m) (OAI.Analysis.PDE.Variational.CellVectors m) MeasureTheory.MeasureSpace.volume) => Membership.mem (MeasureTheory.Lp (OAI.Analysis.PDE.Variational.CellVectors m) (2 : ENNReal) MeasureTheory.MeasureSpace.volume) x) => OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume (Inter.inter (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LT.lt (0 : Real) (x k)) V) (Pi.single j (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p))) (MeasureTheory.AEEqFun.cast (Subtype.val g))) (∀ (j : Fin (HAdd.hAdd m (1 : Nat))), Ne j k → Exists fun (q : OAI.Analysis.PDE.Weak.H1Pair m) => And (Membership.mem (OAI.Analysis.PDE.Weak.H1Zero (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LT.lt (0 : Real) (x k))) q) (And (OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume (Inter.inter (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LT.lt (0 : Real) (x k)) V) (Pi.single j (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst p))) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.fst q)))) (OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn MeasureTheory.MeasureSpace.volume (Inter.inter (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LT.lt (0 : Real) (x k)) V) (Pi.single j (1 : Real)) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd p))) (MeasureTheory.AEEqFun.cast (Subtype.val (Prod.snd q)))))))))
public abbrev _RestrCutC_t166 : Prop := ∀ {m : Nat} {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}, MeasureTheory.MemLp H (2 : ENNReal) MeasureTheory.MeasureSpace.volume → ∀ (i : Fin (HAdd.hAdd m (1 : Nat))), MeasureTheory.MemLp (fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => WithLp.ofLp (H x) i) (2 : ENNReal) MeasureTheory.MeasureSpace.volume
public abbrev _RestrCutC_t167 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (HAdd.hAdd m (1 : Nat))), Eq (WithLp.ofLp (DFunLike.coe A v) i) (Finset.sum Finset.univ fun (j : Fin (HAdd.hAdd m (1 : Nat))) => HMul.hMul (OAI.Analysis.PDE.Weak.realOperatorEntry A i j) (WithLp.ofLp v j))
public abbrev _RestrCutC_t168 : Prop := ∀ {m : Nat} (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)), ContDiff Real (1 : WithTop ENat) A → ∀ (i j l : Fin (HAdd.hAdd m (1 : Nat))) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le (Norm.norm (DFunLike.coe (fderiv Real (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => OAI.Analysis.PDE.Weak.realOperatorEntry (A y) i j) x) (Pi.single l (1 : Real)))) (Norm.norm (fderiv Real A x))
public abbrev _RestrCutC_t169 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) {lam : Real}, (∀ (z : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real (DFunLike.coe A z) z)) → ∀ (k : Fin (HAdd.hAdd m (1 : Nat))), LE.le lam (OAI.Analysis.PDE.Weak.realOperatorEntry A k k)
public abbrev _RestrCutC_t170 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)) (i j : Fin (HAdd.hAdd m (1 : Nat))), LE.le (Norm.norm (OAI.Analysis.PDE.Weak.realOperatorEntry A i j)) (Norm.norm A)
public abbrev _RestrCutC_t171 : Prop := ∀ {m : Nat} {a : OAI.Analysis.PDE.Variational.CellCoordinates m → Real}, ContDiff Real (WithTop.some Top.top) a → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Ne (a x) (0 : Real)) → ∀ {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsCompact K → ∀ (c : Real), (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Not (Membership.mem K x) → Eq (a x) c) → OAI.Analysis.PDE.Weak.SmoothBounded fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => Inv.inv (a x)
public abbrev _RestrCutC_t172 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, ContDiff Real (WithTop.some Top.top) f → ∀ {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsCompact K → ∀ (c : E), (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Not (Membership.mem K x) → Eq (f x) c) → OAI.Analysis.PDE.Weak.SmoothBounded f
public abbrev _RestrCutC_t173 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}, ContDiff Real (WithTop.some Top.top) f → HasCompactSupport f → OAI.Analysis.PDE.Weak.SmoothBounded f
public class RestrCutC : Prop where
  t0 : _RestrCutC_t0
  t1 : _RestrCutC_t1
  t2 : _RestrCutC_t2
  t3 : _RestrCutC_t3
  t4 : _RestrCutC_t4
  t5 : _RestrCutC_t5
  t6 : _RestrCutC_t6
  t7 : _RestrCutC_t7
  t8 : _RestrCutC_t8
  t9 : _RestrCutC_t9
  t10 : _RestrCutC_t10
  t11 : _RestrCutC_t11
  t12 : _RestrCutC_t12
  t13 : _RestrCutC_t13
  t14 : _RestrCutC_t14
  t15 : _RestrCutC_t15
  t16 : _RestrCutC_t16
  t17 : _RestrCutC_t17
  t18 : _RestrCutC_t18
  t19 : _RestrCutC_t19
  t20 : _RestrCutC_t20
  t21 : _RestrCutC_t21
  t22 : _RestrCutC_t22
  t23 : _RestrCutC_t23
  t24 : _RestrCutC_t24
  t25 : _RestrCutC_t25
  t26 : _RestrCutC_t26
  t27 : _RestrCutC_t27
  t28 : _RestrCutC_t28
  t29 : _RestrCutC_t29
  t30 : _RestrCutC_t30
  t31 : _RestrCutC_t31
  t32 : _RestrCutC_t32
  t33 : _RestrCutC_t33
  t34 : _RestrCutC_t34
  t35 : _RestrCutC_t35
  t36 : _RestrCutC_t36
  t37 : _RestrCutC_t37
  t38 : _RestrCutC_t38
  t39 : _RestrCutC_t39
  t40 : _RestrCutC_t40
  t41 : _RestrCutC_t41
  t42 : _RestrCutC_t42
  t43 : _RestrCutC_t43
  t44 : _RestrCutC_t44
  t45 : _RestrCutC_t45
  t46 : _RestrCutC_t46
  t47 : _RestrCutC_t47
  t48 : _RestrCutC_t48
  t49 : _RestrCutC_t49
  t50 : _RestrCutC_t50
  t51 : _RestrCutC_t51
  t52 : _RestrCutC_t52
  t53 : _RestrCutC_t53
  t54 : _RestrCutC_t54
  t55 : _RestrCutC_t55
  t56 : _RestrCutC_t56
  t57 : _RestrCutC_t57
  t58 : _RestrCutC_t58
  t59 : _RestrCutC_t59
  t60 : _RestrCutC_t60
  t61 : _RestrCutC_t61
  t62 : _RestrCutC_t62
  t63 : _RestrCutC_t63
  t64 : _RestrCutC_t64
  t65 : _RestrCutC_t65
  t66 : _RestrCutC_t66
  t67 : _RestrCutC_t67
  t68 : _RestrCutC_t68
  t69 : _RestrCutC_t69
  t70 : _RestrCutC_t70
  t71 : _RestrCutC_t71
  t72 : _RestrCutC_t72
  t73 : _RestrCutC_t73
  t74 : _RestrCutC_t74
  t75 : _RestrCutC_t75
  t76 : _RestrCutC_t76
  t77 : _RestrCutC_t77
  t78 : _RestrCutC_t78
  t79 : _RestrCutC_t79
  t80 : _RestrCutC_t80
  t81 : _RestrCutC_t81
  t82 : _RestrCutC_t82
  t83 : _RestrCutC_t83
  t84 : _RestrCutC_t84
  t85 : _RestrCutC_t85
  t86 : _RestrCutC_t86
  t87 : _RestrCutC_t87
  t88 : _RestrCutC_t88
  t89 : _RestrCutC_t89
  t90 : _RestrCutC_t90
  t91 : _RestrCutC_t91
  t92 : _RestrCutC_t92
  t93 : _RestrCutC_t93
  t94 : _RestrCutC_t94
  t95 : _RestrCutC_t95
  t96 : _RestrCutC_t96
  t97 : _RestrCutC_t97
  t98 : _RestrCutC_t98
  t99 : _RestrCutC_t99
  t100 : _RestrCutC_t100
  t101 : _RestrCutC_t101
  t102 : _RestrCutC_t102
  t103 : _RestrCutC_t103
  t104 : _RestrCutC_t104
  t105 : _RestrCutC_t105
  t106 : _RestrCutC_t106
  t107 : _RestrCutC_t107
  t108 : _RestrCutC_t108
  t109 : _RestrCutC_t109
  t110 : _RestrCutC_t110
  t111 : _RestrCutC_t111
  t112 : _RestrCutC_t112
  t113 : _RestrCutC_t113
  t114 : _RestrCutC_t114
  t115 : _RestrCutC_t115
  t116 : _RestrCutC_t116
  t117 : _RestrCutC_t117
  t118 : _RestrCutC_t118
  t119 : _RestrCutC_t119
  t120 : _RestrCutC_t120
  t121 : _RestrCutC_t121
  t122 : _RestrCutC_t122
  t123 : _RestrCutC_t123
  t124 : _RestrCutC_t124
  t125 : _RestrCutC_t125
  t126 : _RestrCutC_t126
  t127 : _RestrCutC_t127
  t128 : _RestrCutC_t128
  t129 : _RestrCutC_t129
  t130 : _RestrCutC_t130
  t131 : _RestrCutC_t131
  t132 : _RestrCutC_t132
  t133 : _RestrCutC_t133
  t134 : _RestrCutC_t134
  t135 : _RestrCutC_t135
  t136 : _RestrCutC_t136
  t137 : _RestrCutC_t137
  t138 : _RestrCutC_t138
  t139 : _RestrCutC_t139
  t140 : _RestrCutC_t140
  t141 : _RestrCutC_t141
  t142 : _RestrCutC_t142
  t143 : _RestrCutC_t143
  t144 : _RestrCutC_t144
  t145 : _RestrCutC_t145
  t146 : _RestrCutC_t146
  t147 : _RestrCutC_t147
  t148 : _RestrCutC_t148
  t149 : _RestrCutC_t149
  t150 : _RestrCutC_t150
  t151 : _RestrCutC_t151
  t152 : _RestrCutC_t152
  t153 : _RestrCutC_t153
  t154 : _RestrCutC_t154
  t155 : _RestrCutC_t155
  t156 : _RestrCutC_t156
  t157 : _RestrCutC_t157
  t158 : _RestrCutC_t158
  t159 : _RestrCutC_t159
  t160 : _RestrCutC_t160
  t161 : _RestrCutC_t161
  t162 : _RestrCutC_t162
  t163 : _RestrCutC_t163
  t164 : _RestrCutC_t164
  t165 : _RestrCutC_t165
  t166 : _RestrCutC_t166
  t167 : _RestrCutC_t167
  t168 : _RestrCutC_t168
  t169 : _RestrCutC_t169
  t170 : _RestrCutC_t170
  t171 : _RestrCutC_t171
  t172 : _RestrCutC_t172
  t173 : _RestrCutC_t173
end

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_ca : RestrCutA] [_cb : RestrCutB], RestrCutC
def H2 : Prop := ∀ [_ca : RestrCutA] [_cb : RestrCutB], RestrCutC → OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hcA hcB => @h2 hcA hcB (@h1 hcA hcB)
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
