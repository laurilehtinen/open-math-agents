import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.LocalPencil ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem quaternion_current_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) u v p x = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) : ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_second_green_lattice_localized c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hreg hzero hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem moore_cofactor_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q) u v p x = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_lattice_localized e c L a b hab hA
    (fun _ => OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hreg hzero hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h
theorem pencil_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_lattice_localized e c L a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hreg _ hface
  intro x hx
  rcases hboundary x hx with ⟨hz, hc⟩ | hz
  · apply OAI.Analysis.PDE.Green.secondGreenFlux_tangent_local OAI.Analysis.PDE.Dirichlet.coordinateVector _ hr (hu.of_le (by norm_num)) x hx hz
    rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic]
    exact OAI.Analysis.PDE.Green.boundary_pencil_normal_cofactor_zero_local e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t x hx hz hc
  · have hf := (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v x hz).self_of_nhds
    simp only [hf, mul_zero, Finset.sum_const_zero]
theorem determinant_pencil_variation_lattice_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      ∫ t in (0 : ℝ)..1, u x * OAI.LinearAlgebra.Moore.mooreDifferential n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hgreen (t : ℝ) := pencil_second_green_lattice_localized e c L a b hab hr hu hB
    (hv.of_le (by norm_num)) t hreg hboundary (hface t)
  simp_rw [OAI.Analysis.PDE.Green.quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := OAI.Analysis.PDE.Green.integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.LocalLaplacian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem determinant_energy_weak_time_laplacian_lattice_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hspatial : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u x) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) :=
    hη.comp (OAI.Analysis.PDE.Green.timeProjection n s).contDiff
  have hv := determinant_pencil_variation_lattice_localized e c L a b hab hr hu hB htest
    hreg hboundary hface
  rw [← hv]
  apply setIntegral_congr_fun ((measurableSet_euclideanLatticeCell c L a b).inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  dsimp only
  unfold OAI.Analysis.PDE.Green.spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  by_cases hΔ : Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
  · rw [OAI.Analysis.PDE.Green.quaternionHessian_time_only e he (hη.of_le (by norm_num)), hΔ, zero_smul,
      OAI.Analysis.PDE.Green.mooreDifferential_zero_direction]
    ring
  · rw [OAI.Analysis.PDE.Green.mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx hΔ t ht')]
    ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.SmallGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology
theorem real_operator_second_green_lattice_localized_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖OAI.Analysis.PDE.Green.normalRealFlux (fun i => EuclideanSpace.single i 1) K r u y‖ ≤ ε) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -OAI.Analysis.PDE.Green.normalRealFlux d K r u x) :=
    (OAI.Analysis.PDE.Green.contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * OAI.Analysis.PDE.Green.normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (OAI.Analysis.PDE.Green.contDiff_normalRealFlux d K hK hr hv)
  have hloc : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → ‖-OAI.Analysis.PDE.Green.normalRealFlux d K r u y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → u y * OAI.Analysis.PDE.Green.normalRealFlux d K r v y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ((fun y => u y * OAI.Analysis.PDE.Green.normalRealFlux d K r v y) =ᶠ[𝓝 x] (fun _ => 0)) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_, ?_⟩
      · filter_upwards [hlocal] with y hy hyr
        simpa only [norm_neg] using (hy hyr).2
      · filter_upwards [hlocal] with y hy hyr
        simp only [(hy hyr).1, zero_mul]
    · refine Or.inr ⟨hz, ?_⟩
      filter_upwards [hz, OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero d K u v x hz] with y hyv hyF
      have hh := OAI.Analysis.PDE.Green.secondGreenFlux_normal_decomposition d K r u v y
      simp only [hyF, mul_zero, Finset.sum_const_zero, hyv, zero_mul, zero_add] at hh
      exact hh.symm
  have hcompact : IsCompact (euclideanLatticeCell c L a b) :=
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.image L.continuous)
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.PDE.Green.localized_product_boundary_bound hcompact
    (hr.of_le (by norm_num)) hq₀ hq₁ hv.continuous hε hloc
  have he := weighted_euclidean_lattice_divergence_bound c L a b hab
    (OAI.Analysis.PDE.Green.secondGreenFlux d K u v) (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv)
    (hr.of_le (by norm_num)) hv.continuous hε hW
    (fun x hx => by
      rw [OAI.Analysis.PDE.Green.secondGreenFlux_normal_decomposition]
      exact hbound x hx) hface
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)‖ ≤ |L.toLinearEquiv.toLinearMap.det| * (ε * W) at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have hS : MeasurableSet ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    (measurableSet_euclideanLatticeCell c L a b).inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hvEq : (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i)) =
      ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
        u x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => u x * t) (OAI.Analysis.PDE.Green.realFlux_divergence_at d K hK hv x hd)
    · have hfirst : fderiv ℝ v x = 0 := by simpa using hz.fderiv_eq (𝕜 := ℝ)
      have hsecond : fderiv ℝ (fderiv ℝ v) x = 0 := by
        simpa using (hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
      simp [OAI.Analysis.PDE.Green.fderiv_realFlux d K hK hv, hfirst, hsecond]
  have huEq : (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i)) =
      ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
        v x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => v x * t) (OAI.Analysis.PDE.Green.realFlux_divergence_at d K hK hu x hd)
    · simp only [hz.eq_of_nhds, zero_mul]
  rw [hvEq, huEq] at he
  exact he
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.SmallCurrent ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology
theorem quaternion_current_second_green_lattice_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ |L.toLinearEquiv.toLinearMap.det| * ((n : ℝ) * ε * G * W) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ q, (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx
    rcases hdiv x hx with h | h
    · apply Or.inl
      intro q
      simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
      exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ h q
    · exact Or.inr h
  have hlocal : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖OAI.Analysis.PDE.Green.normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u y‖ ≤
          (n : ℝ) * ε * G) ∨ v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_⟩
      filter_upwards [hlocal] with y hy hyr
      exact ⟨(hy hyr).1, OAI.Analysis.PDE.Green.normalRealFlux_bound e A r u y (hy hyr).2.1 (hy hyr).2.2⟩
    · exact Or.inr hz
  have h := real_operator_second_green_lattice_localized_bound c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hlocal hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem current_time_test_lattice_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection n s ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x)))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
  have h := quaternion_current_second_green_lattice_localized_bound e c L a b hab hA hAh hdiv hu
    (hη.comp (OAI.Analysis.PDE.Green.timeProjection n s).contDiff) hr hε hG hW hboundary hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) x) =
        Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [OAI.Analysis.PDE.Green.realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem combined_fiber_energy_lattice_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηpos : ∀ z, 0 ≤ η z)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hcommon : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 →
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 →
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hspatial : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection n s ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x)))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hfaceA : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) A B u z) ≤
        |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
  let S := (euclideanLatticeCell c L a b) ∩ {x | r x < 0}
  let P := OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u
  let D := fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)
  let J := fun x => OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)
  let U := fun x => u x * (A x 0 0).re
  have hbox : MeasurableSet (euclideanLatticeCell c L a b) :=
    measurableSet_euclideanLatticeCell c L a b
  have hS : MeasurableSet S := hbox.inter (isOpen_lt hr.continuous continuous_const).measurableSet
  have hb : Bornology.IsBounded S := (isBounded_euclideanLatticeCell c L a b).subset inter_subset_left
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hP : Continuous P := OAI.Analysis.PDE.Green.continuous_spatialPencilEnergyDensity e hB hu
  have hD : Continuous D := by
    simpa only [D] using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hJ : Continuous J := OAI.Analysis.PDE.Green.continuous_current_pairing e hA.continuous hu
  have hU : Continuous U := hu.continuous.mul (OAI.Analysis.PDE.Green.continuous_current_mass hA.continuous)
  have hΔ : Continuous (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x)) :=
    (OAI.Analysis.PDE.Green.continuous_time_laplacian e he hη).comp (OAI.Analysis.PDE.Green.timeProjection n s).continuous
  have hηc : Continuous (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)) :=
    hη.continuous.comp (OAI.Analysis.PDE.Green.timeProjection n s).continuous
  have hIP : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hP)
  have hIU : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hU)
  have hID : IntegrableOn (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hD)
  have hIJ : IntegrableOn (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hJ)
  have hgreen := current_time_test_lattice_localized_bound e he c L a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hε hG hW hboundary hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) -
    ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x‖ ≤ |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) =
      ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_lattice_localized e he c L a b hab
      hr hu hB hη hreg hcommon hspatial hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    by_cases hz : η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
    · simp only [hz, zero_mul]
    · dsimp only [D]
      rw [hBdet x hx hz, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) ≤
      ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    by_cases hz : η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
    · simp only [hz, zero_mul, mul_zero, le_refl]
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx hz) x
      (hDpos x hx hz) hlam (hequation x hx hz) (hann x hx hz)
    change lam⁻¹ * (η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) ≤ η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x
    calc
      _ = η (OAI.Analysis.PDE.Green.timeProjection n s x) * (lam⁻¹ * D x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (hηpos _)
  have hsplit : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) =
      -(∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) +
        lam⁻¹ * (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) := by
    calc
      _ = ∫ x in S, -(Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) +
          lam⁻¹ * (Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, U, P]
        ring
      _ = _ := by
        have hiu : IntegrableOn (fun x => -(Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x)) S :=
          hIU.neg
        have hip : IntegrableOn (fun x => lam⁻¹ * (Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x)) S :=
          hIP.const_mul lam⁻¹
        rw [integral_add hiu hip, integral_neg, integral_const_mul]
  have hfull : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) ≤ |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
    rw [hsplit, henergy]
    have hnorm := OAI.Analysis.PDE.Green.reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (OAI.Analysis.PDE.Green.continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S,
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) ≤ _
  rw [← OAI.Analysis.PDE.Green.integral_set_time_weight hS _ hIF]
  exact hfull
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticePropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem physical_lattice_combined_energy_weak_bound {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (e : Fin 3 → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (a : ℝ) (ha : 0 < a)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hAp : ∀ (j : Fin (d + 1)) x, A (x + physicalCellPeriod c R₀ j) = A x)
    (hdiv : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, ∀ j,
      OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBp : ∀ (j : Fin (d + 1)) x, B (x + physicalCellPeriod c R₀ j) = B x)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R₀ j) = u x)
    (hcommon : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (A x 0 0).re)
    (hann : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a) A B u z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  let T := OAI.Analysis.PDE.Green.energyComplexTime '' tsupport η
  have hT : IsCompact T := hηs.image (by unfold OAI.Analysis.PDE.Green.energyComplexTime; fun_prop)
  have hTann : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4 := by
    rintro τ ⟨z, hz, rfl⟩
    exact hηann z hz
  obtain ⟨R, hR, hReq, hRneg, hRnonpos, hRreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_joint_regular_extension (d := d) a ha hT (fun τ hτ => (hTann τ hτ).1.le)
  obtain ⟨L, hL, hLs⟩ := OAI.Analysis.PDE.Green.exists_time_test_box hηs
  let lo := OAI.Analysis.PDE.Green.physicalTimeBoxLower c L
  let hi := OAI.Analysis.PDE.Green.physicalTimeBoxUpper c L
  let r := fun x => R (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)
  let S := euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).contDiff
  have hbox : MeasurableSet (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) :=
    (isClosed_Icc.preimage (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet
  have hTmem (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T := by
    rw [OAI.Analysis.PDE.Green.fullPhysicalProjection_fst]
    exact mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hx
  have hactive (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    exact ⟨hTann _ (hTmem x hz), (hRneg _ (hTmem x hz) _).mp hx.2⟩
  have hbound (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x ≤ 0) :
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28 := by
    have ht := hTann _ (hTmem x hz)
    have hraw := (hRnonpos _ (hTmem x hz) _).mp hx
    have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ha ht.1.le (hraw.trans (by norm_num))
    linarith
  have hboundary' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hxT : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G :=
    OAI.Analysis.PDE.Green.physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G hboundary hxT hx
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    OAI.Analysis.PDE.Green.fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hxT : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T
    · refine Or.inl ⟨(hboundary' x hxT hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply OAI.Analysis.PDE.Green.physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((OAI.Analysis.PDE.Green.physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_eventually_zero_of_notMem (Subset.refl T) hxT)
  have hdiv' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S) :
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · exact Or.inl (hdiv x (hactive x hx hz))
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
  have hWbase : ∀ j : ℕ, (∫ x in OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r x) j * ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x)‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ :=
    (Classical.choose_spec (OAI.Analysis.PDE.Green.exists_uniform_physical_weighted_cutoff_bound b)).2
      a ha T (fun τ hτ => ⟨(hTann τ hτ).1.le, (hTann τ hτ).2.le⟩)
      R hR.continuous hReq hRneg _ hbox (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c lo hi)
      (OAI.Analysis.PDE.Green.physicalTimeBox_fiber_subset c b L) η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηs) (Subset.refl T)
  have hW : ∀ j : ℕ, (∫ x in Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x))) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x)))‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ := by
    intro j
    simp_rw [r, physicalCellLatticeMap_cutoff_weight]
    have heq := (OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
      (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.measurableEmbedding
      (fun y => OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y))‖) (Icc lo hi)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [← heq]
    exact hWbase j
  have hfaceA : CompatibleLatticeFaces c (physicalCellLatticeMap c R₀) lo hi r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
    apply physical_lattice_secondGreen_faces c R₀ L R η hLs hbound _ u _ hup
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_lattice_cofactor_faces c R₀ L R η hLs hbound e B u hBp hup
  have hweak := combined_fiber_energy_lattice_weak_bound e he c (physicalCellLatticeMap c R₀) lo hi
    (OAI.Analysis.PDE.Green.physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => OAI.Analysis.PDE.Green.spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x
      (hBpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)))
      (hDpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz))).posSemidef ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hxT : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T
      · exact Or.inl ⟨OAI.Analysis.PDE.Green.fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hxT hx⟩
      · exact Or.inr (OAI.Analysis.PDE.Green.time_test_eventually_zero_of_notMem (Subset.refl T) hxT))
    hfaceA hfaceC
  have heq := physicalLatticeTimeBox_weak_energy_eq c b R₀ L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hz) q) e lam A B u
  change (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
    (euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}) A B u z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * (OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖)) at hweak
  rw [heq] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem packet_combined_energy_weak_bound {d m k : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hu : ContDiff ℝ 3 u)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam
      (physicalLatticeEnergyCell R a) (physicalLatticeCurrent R h a κ cR cI v)
        (fun y => lam * physicalBackground d y) u z) ≤
      |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  let A := extendedPhysicalLatticeCurrent R h a ha κ cR cI v
  let B := fun y => lam * extendedPhysicalBackground d a ha y
  have hBgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      B =ᶠ[𝓝 x] (fun y => lam * physicalBackground d y) := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).2
    filter_upwards [hg] with y hy
    exact congrArg (fun q : ℝ => lam * q) hy
  have hD (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * physicalBackground d y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hBgerm x hx.1.1.le hx.2.le] with y hy
    exact congrArg (fun q : ℝ => q + u y) hy
  have hB (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x =
        lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x :=
    extendedPhysicalBackground_scaled_hessian a ha lam x ht hr
  have hAeq (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      A x = physicalLatticeCurrent R h a κ cR cI v x :=
    (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).1.eq_of_nhds
  have hdiv (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) (j) :
      OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0 := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x hx.1.1.le hx.2.le).1
    change A =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v at hg
    rw [hg.fderiv_eq]
    exact physicalLatticeCurrent_strongDivergence_zero R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx) j
  have hcommon (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
      ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
    have hy : physicalNullHeight d x ≠ 0 := norm_pos_iff.mp
      (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le))
    obtain ⟨w, hw, hrw, hBw, hgw⟩ := physicalFullDefining_common_kernel d a ha.ne' x hy
    refine ⟨w, hw, hrw, ?_, hgw⟩
    rw [hB x ht.1.le hr.le, Matrix.smul_mulVec, hBw, smul_zero]
  have hApos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef := by
    rw [hAeq x hx.1.1.le hx.2.le]
    exact physicalLatticeCurrent_posSemidef R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx)
  have hBpos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x).submatrix Fin.succ Fin.succ)).PosSemidef := by
    have hp : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x)).PosSemidef := by
      rw [hB x hx.1.1.le hx.2.le, OAI.LinearAlgebra.Moore.complexify_real_smul]
      exact (physicalBackground_hessian_posSemidef x
        (physicalNullHeight_ne_zero_on_domain ha hx)).smul hlam.le
    exact hp.submatrix (fun i : Fin (d + 1) × Fin 2 => (i.1.succ, i.2))
  have hann (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [OAI.LinearAlgebra.Moore.realTrace_mul_comm, hAeq x hx.1.1.le hx.2.le, hB x hx.1.1.le hx.2.le,
      Matrix.smul_mul, physicalBackground_mul_latticeCurrent_zero R h a hh ha.ne' κ cR cI v x
        (physicalNullHeight_ne_zero_on_domain ha hx), smul_zero]
    simp [OAI.LinearAlgebra.Moore.realTrace]
  have hBdet (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [hB x hx.1.1.le hx.2.le, OAI.LinearAlgebra.Moore.mooreDet_smul,
      physicalBackground_mooreDet_zero d x (physicalNullHeight_ne_zero_on_domain ha hx), mul_zero]
  have hw := physical_lattice_combined_energy_weak_bound c b R OAI.Analysis.Calculus.Quaternion.threeSlots
    OAI.Analysis.Calculus.Quaternion.threeSlots_orthonormal a ha
    ((contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).of_le (by norm_cast))
    (extendedPhysicalLatticeCurrent_isHermitian R h a hh ha κ cR cI v)
    (fun j x => extendedPhysicalLatticeCurrent_cellPeriod c R h a ha κ cR cI v j
      (fun i => hfreq i j) x) hdiv
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by norm_cast)) hu
    (fun j x => congrArg (fun q : ℝ => lam * q) (extendedPhysicalBackground_cellPeriod c R a ha j x))
    hup hcommon hlam hApos hBpos
    (fun x hx => by rw [hD x hx]; exact hDpos x hx)
    (fun x hx => by
      have hAx := hAeq x hx.1.1.le hx.2.le
      dsimp only [A] at hAx
      rw [hD x hx, hAx]
      exact hequation x hx)
    hann hBdet hε hG
    (fun x ht hr => by
      have hAx := hAeq x ht.1.le hr.le
      dsimp only [A] at hAx
      rw [hAx]
      exact hboundary x ht hr)
    hη hηs hηpos hηann
  convert hw using 1
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : Laplacian.laplacian η z = 0
  · simp only [hz, zero_mul]
  · rw [extendedPhysical_energy_eq R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam u z
      (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.EnergyCylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
public def packetEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (lam : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :=
  OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
    (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u
theorem packet_energy_nonneg_of_equation {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hu : ContDiff ℝ 3 u)
    (hup : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (hu0 : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0)
    (huz : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ packetEnergy R h a κ cR cI v lam u z := by
  have hd (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a := by
    refine ⟨?_, ?_⟩
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · apply physicalLatticeEnergyCell_fiber_defining_neg R a z
      rwa [physicalLatticeEnergyCell_fiber]
  apply (actual_packet_energy_comparison R h a hh ha κ cR cI v lam hlam z hz.1.le hz.2.le hu
    (physicalCellPeriod_to_fiberPeriod c R hup z) ?_
    (fun y hy => hu0 _ (hd y hy)) ?_ ?_).1
  · intro y hy
    apply huz
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy
  · intro y hy
    rw [packetPotential_spatial_hessian lam (hu.of_le (by norm_num)) z y
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact (hDpos _ (hd y hy)).posSemidef
  · intro y hy
    rw [packetPotential_spatial_hessian lam (hu.of_le (by norm_num)) z y
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact hequation _ (hd y hy)
public def packetPropagationError {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ε G : ℝ) : ℝ :=
  |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
    ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b)
theorem packetPropagationError_nonneg {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G) :
    0 ≤ packetPropagationError c b R ε G := by
  unfold packetPropagationError
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) hG)
    (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg b))
theorem exists_actual_packet_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (n m k : ℕ) (ι : Type) [Fintype ι]
      (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
      (b : (Fin (n + 2) × Fin 3) ≃ Fin (k + 1))
      (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h a : ℝ),
    0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
    (∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100) →
    ∀ (lam : ℝ), 0 < lam → ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ, ContDiff ℝ ∞ u →
    (∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re) →
    ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
    (∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) +
          4 * packetPropagationError c b R ε G) := by
  obtain ⟨C, hC, hc⟩ := exists_packetEnergy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro n m k ι inst c b R h a hh ha ha4 κ cR cI v hfreq lam hlam u hu hup hu0 hD hPDE
    ε G hε hG hboundary θ
  apply hc (n + 1) ι R h a hh ha ha4 κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam u hu
    (packetPropagationError c b R ε G) (packetPropagationError_nonneg c b R hε hG) ?_ ?_ θ
  · intro η hη hηs hs hp
    have hw := packet_combined_energy_weak_bound c b R h a hh ha κ cR cI v hfreq hlam
      (hu.of_le (by norm_cast)) hup hD hPDE hε hG hboundary (hη.of_le (by norm_cast)) hηs hp hs
    simpa only [packetPropagationError, mul_assoc] using hw
  · intro z hz
    exact packet_energy_nonneg_of_equation c R h a hh ha κ cR cI v hlam
      (hu.of_le (by norm_cast)) hup hu0 (fun x ht hr => (hboundary x ht hr).1) hD hPDE z hz
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem actual_packet_energy_comparison_local {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ} (hu : PacketLocalSmooth (n + 1) a u)
    (huperiod : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (huz : ∀ y, spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)), u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
            lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground (n + 1) x) u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  obtain ⟨g, hg, hgp, hgu⟩ := exists_packet_local_extension c R ha hu huperiod
    (isCompact_singleton (x := z)) (fun w hw => by
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact ⟨ht, ht'⟩)
  have hraw (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) :
      OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) =
        spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y := by
    simp only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply]
  have hsame (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      g =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)] u :=
    hgu _ (by simp only [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding, Set.mem_singleton_iff]) (by rwa [hraw])
  have hinside (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) :
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 := by
    rw [← hraw]
    apply (physicalLatticeEnergyCell_fiber_defining_neg R a z _).le
    rwa [physicalLatticeEnergyCell_fiber]
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          g (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have hc : Continuous (fun w => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) :=
      (OAI.Analysis.PDE.Green.continuous_fiberEmbedding _ _).comp (continuous_const.prodMk continuous_id)
    filter_upwards [(hsame y hy).comp_tendsto hc.continuousAt] with w hw
    exact congrArg (fun t : ℝ => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + t) hw
  have hb := actual_packet_energy_comparison R h a hh ha κ cR cI v lam hlam z ht.le ht'.le
    (hg.of_le (by norm_cast))
    (physicalCellPeriod_to_fiberPeriod c R (cell_period_of_latticePeriodic_full c R hgp) z)
    (fun y hy => (hsame y hy.le).eq_of_nhds.trans (huz y hy))
    (fun y hy => by rw [(hsame y (hinside y hy)).eq_of_nhds]; exact hu0 y hy)
    (fun y hy => by rw [hH y (hinside y hy)]; exact hpos y hy)
    (fun y hy => by rw [hH y (hinside y hy)]; exact heq y hy)
  dsimp only at hb ⊢
  have hF := packetCombinedEnergy_congr_germs R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam z ht.le
    (fun y hy => hsame y (by rwa [← hraw]))
  rw [hF] at hb
  have hX :
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-g (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
          (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) =
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
          (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
    apply setIntegral_congr_fun (by
      rw [physicalPacketSplit_latticeCell]
      exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
        (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht.le).measurableSet).preimage
          (physicalPacketSplit (n + 1)).measurable)
    intro y hy
    exact congrArg (fun t : ℝ => -t *
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re)
      (hsame y (hinside y hy)).eq_of_nhds
  rw [hX] at hb
  exact hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeLocalPropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem physical_lattice_combined_energy_local_weak_bound {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (e : Fin 3 → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (a : ℝ) (ha : 0 < a)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hAp : ∀ (j : Fin (d + 1)) x, A (x + physicalCellPeriod c R₀ j) = A x)
    (hdiv : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, ∀ j,
      OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : PacketLocalSmooth d a u)
    (hBp : ∀ (j : Fin (d + 1)) x, B (x + physicalCellPeriod c R₀ j) = B x)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R₀ j) = u x)
    (hcommon : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (A x 0 0).re)
    (hann : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a) A B u z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  obtain ⟨u', huSmooth, huPeriod, hugu⟩ := exists_packet_local_extension c R₀ ha hu hup hηs hηann
  have hu' : ContDiff ℝ 3 u' := huSmooth.of_le (by norm_cast)
  have hup' := cell_period_of_latticePeriodic_full c R₀ huPeriod
  have hH (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u' y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hugu x hz hx.2.le] with y hy
    rw [hy]
  let T := OAI.Analysis.PDE.Green.energyComplexTime '' tsupport η
  have hT : IsCompact T := hηs.image (by unfold OAI.Analysis.PDE.Green.energyComplexTime; fun_prop)
  have hTann : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4 := by
    rintro τ ⟨z, hz, rfl⟩
    exact hηann z hz
  obtain ⟨R, hR, hReq, hRneg, hRnonpos, hRreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_joint_regular_extension (d := d) a ha hT (fun τ hτ => (hTann τ hτ).1.le)
  obtain ⟨L, hL, hLs⟩ := OAI.Analysis.PDE.Green.exists_time_test_box hηs
  let lo := OAI.Analysis.PDE.Green.physicalTimeBoxLower c L
  let hi := OAI.Analysis.PDE.Green.physicalTimeBoxUpper c L
  let r := fun x => R (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)
  let S := euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).contDiff
  have hbox : MeasurableSet (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) :=
    (isClosed_Icc.preimage (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet
  have hTmem (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T := by
    rw [OAI.Analysis.PDE.Green.fullPhysicalProjection_fst]
    exact mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hx
  have hactive (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    exact ⟨hTann _ (hTmem x hz), (hRneg _ (hTmem x hz) _).mp hx.2⟩
  have hbound (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x ≤ 0) :
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28 := by
    have ht := hTann _ (hTmem x hz)
    have hraw := (hRnonpos _ (hTmem x hz) _).mp hx
    have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ha ht.1.le (hraw.trans (by norm_num))
    linarith
  have hboundary' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u' y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u' y‖ ≤ G := by
    have hxT := hTmem x hz
    have hb := OAI.Analysis.PDE.Green.physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G
      hboundary hxT hx
    have hraw : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 := (hRnonpos _ hxT _).mp hx.le
    have hg := eventually_eventually_nhds.mpr (hugu x hz hraw)
    filter_upwards [hb, hg] with y hy hgy hyr
    change u' =ᶠ[𝓝 y] u at hgy
    rw [hgy.eq_of_nhds, OAI.Analysis.PDE.Green.quaternionGradient_congr_nhds e hgy]
    exact hy hyr
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    OAI.Analysis.PDE.Green.fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u' y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · have hxT := hTmem x hz
      refine Or.inl ⟨(hboundary' x hz hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply OAI.Analysis.PDE.Green.physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((OAI.Analysis.PDE.Green.physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
  have hdiv' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S) :
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · exact Or.inl (hdiv x (hactive x hx hz))
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
  have hWbase : ∀ j : ℕ, (∫ x in OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r x) j * ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x)‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ :=
    (Classical.choose_spec (OAI.Analysis.PDE.Green.exists_uniform_physical_weighted_cutoff_bound b)).2
      a ha T (fun τ hτ => ⟨(hTann τ hτ).1.le, (hTann τ hτ).2.le⟩)
      R hR.continuous hReq hRneg _ hbox (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c lo hi)
      (OAI.Analysis.PDE.Green.physicalTimeBox_fiber_subset c b L) η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηs) (Subset.refl T)
  have hW : ∀ j : ℕ, (∫ x in Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x))) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x)))‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ := by
    intro j
    simp_rw [r, physicalCellLatticeMap_cutoff_weight]
    have heq := (OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
      (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.measurableEmbedding
      (fun y => OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y))‖) (Icc lo hi)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [← heq]
    exact hWbase j
  have hfaceA : CompatibleLatticeFaces c (physicalCellLatticeMap c R₀) lo hi r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u' (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
    apply physical_lattice_secondGreen_faces c R₀ L R η hLs hbound _ u' _ hup'
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_lattice_cofactor_faces c R₀ L R η hLs hbound e B u' hBp hup'
  have hweak := combined_fiber_energy_lattice_weak_bound e he c (physicalCellLatticeMap c R₀) lo hi
    (OAI.Analysis.PDE.Green.physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu' hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => by
      rw [hH x (hactive x hx (subset_tsupport η hz)) (subset_tsupport η hz)]
      exact hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => by
      rw [hH x (hactive x hx (subset_tsupport η hz)) (subset_tsupport η hz)]
      exact hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => OAI.Analysis.PDE.Green.spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu'.of_le (by norm_num)) x
      (hBpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)))
      (by
        rw [hH x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)) (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)]
        exact (hDpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz))).posSemidef) ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
      · have hxT := hTmem x hz
        exact Or.inl ⟨OAI.Analysis.PDE.Green.fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hz hx⟩
      · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz))
    hfaceA hfaceC
  have heq := physicalLatticeTimeBox_weak_energy_eq c b R₀ L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hz) q) e lam A B u'
  change (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
    (euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}) A B u' z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * (OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖)) at hweak
  rw [heq] at hweak
  have henergy :
      (fun z => Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
        (physicalLatticeEnergyCell R₀ a) A B u' z) =
      (fun z => Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
        (physicalLatticeEnergyCell R₀ a) A B u z) := by
    funext z
    by_cases hz : Laplacian.laplacian η z = 0
    · simp only [hz, zero_mul]
    · congr 1
      apply physicalLatticeEnergy_congr_germs R₀ a ha e lam A B z
        (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le
      intro y hy
      exact hugu _ (by simpa only [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding] using OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz) hy
  rw [henergy] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalPropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem packet_combined_energy_local_weak_bound {d m k : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hu : PacketLocalSmooth d a u)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam
      (physicalLatticeEnergyCell R a) (physicalLatticeCurrent R h a κ cR cI v)
        (fun y => lam * physicalBackground d y) u z) ≤
      |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  let A := extendedPhysicalLatticeCurrent R h a ha κ cR cI v
  let B := fun y => lam * extendedPhysicalBackground d a ha y
  have hBgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      B =ᶠ[𝓝 x] (fun y => lam * physicalBackground d y) := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).2
    filter_upwards [hg] with y hy
    exact congrArg (fun q : ℝ => lam * q) hy
  have hD (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * physicalBackground d y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hBgerm x hx.1.1.le hx.2.le] with y hy
    exact congrArg (fun q : ℝ => q + u y) hy
  have hB (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x =
        lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x :=
    extendedPhysicalBackground_scaled_hessian a ha lam x ht hr
  have hAeq (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      A x = physicalLatticeCurrent R h a κ cR cI v x :=
    (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).1.eq_of_nhds
  have hdiv (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) (j) :
      OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0 := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x hx.1.1.le hx.2.le).1
    change A =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v at hg
    rw [hg.fderiv_eq]
    exact physicalLatticeCurrent_strongDivergence_zero R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx) j
  have hcommon (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
      ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
    have hy : physicalNullHeight d x ≠ 0 := norm_pos_iff.mp
      (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le))
    obtain ⟨w, hw, hrw, hBw, hgw⟩ := physicalFullDefining_common_kernel d a ha.ne' x hy
    refine ⟨w, hw, hrw, ?_, hgw⟩
    rw [hB x ht.1.le hr.le, Matrix.smul_mulVec, hBw, smul_zero]
  have hApos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef := by
    rw [hAeq x hx.1.1.le hx.2.le]
    exact physicalLatticeCurrent_posSemidef R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx)
  have hBpos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x).submatrix Fin.succ Fin.succ)).PosSemidef := by
    have hp : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x)).PosSemidef := by
      rw [hB x hx.1.1.le hx.2.le, OAI.LinearAlgebra.Moore.complexify_real_smul]
      exact (physicalBackground_hessian_posSemidef x
        (physicalNullHeight_ne_zero_on_domain ha hx)).smul hlam.le
    exact hp.submatrix (fun i : Fin (d + 1) × Fin 2 => (i.1.succ, i.2))
  have hann (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [OAI.LinearAlgebra.Moore.realTrace_mul_comm, hAeq x hx.1.1.le hx.2.le, hB x hx.1.1.le hx.2.le,
      Matrix.smul_mul, physicalBackground_mul_latticeCurrent_zero R h a hh ha.ne' κ cR cI v x
        (physicalNullHeight_ne_zero_on_domain ha hx), smul_zero]
    simp [OAI.LinearAlgebra.Moore.realTrace]
  have hBdet (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [hB x hx.1.1.le hx.2.le, OAI.LinearAlgebra.Moore.mooreDet_smul,
      physicalBackground_mooreDet_zero d x (physicalNullHeight_ne_zero_on_domain ha hx), mul_zero]
  have hw := physical_lattice_combined_energy_local_weak_bound c b R OAI.Analysis.Calculus.Quaternion.threeSlots
    OAI.Analysis.Calculus.Quaternion.threeSlots_orthonormal a ha
    ((contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).of_le (by norm_cast))
    (extendedPhysicalLatticeCurrent_isHermitian R h a hh ha κ cR cI v)
    (fun j x => extendedPhysicalLatticeCurrent_cellPeriod c R h a ha κ cR cI v j
      (fun i => hfreq i j) x) hdiv
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by norm_cast)) hu
    (fun j x => congrArg (fun q : ℝ => lam * q) (extendedPhysicalBackground_cellPeriod c R a ha j x))
    hup hcommon hlam hApos hBpos
    (fun x hx => by rw [hD x hx]; exact hDpos x hx)
    (fun x hx => by
      have hAx := hAeq x hx.1.1.le hx.2.le
      dsimp only [A] at hAx
      rw [hD x hx, hAx]
      exact hequation x hx)
    hann hBdet hε hG
    (fun x ht hr => by
      have hAx := hAeq x ht.1.le hr.le
      dsimp only [A] at hAx
      rw [hAx]
      exact hboundary x ht hr)
    hη hηs hηpos hηann
  convert hw using 1
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : Laplacian.laplacian η z = 0
  · simp only [hz, zero_mul]
  · rw [extendedPhysical_energy_eq R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam u z
      (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalCylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem packet_energy_nonneg_of_equation_local {n m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hu : PacketLocalSmooth (n + 1) a u)
    (hup : ∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x)
    (hu0 : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0)
    (huz : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ packetEnergy R h a κ cR cI v lam u z := by
  have hd (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a := by
    refine ⟨?_, ?_⟩
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · apply physicalLatticeEnergyCell_fiber_defining_neg R a z
      rwa [physicalLatticeEnergyCell_fiber]
  apply (actual_packet_energy_comparison_local c R h a hh ha κ cR cI v lam hlam z hz.1 hz.2 hu hup ?_
    (fun y hy => hu0 _ (hd y hy)) ?_ ?_).1
  · intro y hy
    apply huz
    · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
    · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy
  · intro y hy
    rw [packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt (hd y hy).1 (hd y hy).2.le).of_le (by norm_cast))
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact (hDpos _ (hd y hy)).posSemidef
  · intro y hy
    rw [packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt (hd y hy).1 (hd y hy).2.le).of_le (by norm_cast))
      (physicalNullHeight_ne_zero_on_domain ha (hd y hy))]
    exact hequation _ (hd y hy)
theorem exists_actual_packet_local_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (n m k : ℕ) (ι : Type) [Fintype ι]
      (c : (Fin (n + 3) × Fin 3) ≃ Fin (m + 1))
      (b : (Fin (n + 2) × Fin 3) ≃ Fin (k + 1))
      (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h a : ℝ),
    0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
    (∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100) →
    ∀ (lam : ℝ), 0 < lam → ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ, PacketLocalSmooth (n + 1) a u →
    (∀ (j : Fin (n + 2)) x, u (x + physicalCellPeriod c R j) = u x) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef) →
    (∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re) →
    ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
    (∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (packetEnergy R h a κ cR cI v lam u (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) +
          4 * packetPropagationError c b R ε G) := by
  obtain ⟨C, hC, hc⟩ := exists_local_energy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro n m k ι inst c b R h a hh ha ha4 κ cR cI v hfreq lam hlam u hu hup hu0 hD hPDE
    ε G hε hG hboundary θ
  apply hc a ha ha4 (packetEnergy R h a κ cR cI v lam u)
    (contDiffOn_packetCombinedEnergy_local c R h a hh ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam hu hup)
    (packetPropagationError c b R ε G) (packetPropagationError_nonneg c b R hε hG) ?_ ?_ θ
  · intro η hη hηs hs hp
    have hw := packet_combined_energy_local_weak_bound c b R h a hh ha κ cR cI v hfreq hlam
      hu hup hD hPDE hε hG hboundary (hη.of_le (by norm_cast)) hηs hp hs
    simpa only [packetEnergy, packetPropagationError, mul_assoc] using hw
  · intro z hz
    exact packet_energy_nonneg_of_equation_local c R h a hh ha κ cR cI v hlam
      hu hup hu0 (fun x ht hr => (hboundary x ht hr).1) hD hPDE z hz
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Solution ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
public def packetFullCoordinates (n : ℕ) : (Fin (n + 3) × Fin 3) ≃ Fin ((3 * n + 8) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))
public def packetSpatialCoordinates (n : ℕ) : (Fin (n + 2) × Fin 3) ≃ Fin ((3 * n + 5) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))
public structure PhysicalPacketSolution {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ
  smooth : PacketLocalSmooth (n + 1) a u
  periodic : ∀ (j : Fin (n + 2)) x,
    u (x + physicalCellPeriod (packetFullCoordinates n) R j) = u x
  nonpositive : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0
  boundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
    ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0
  admissible : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef
  equation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ} {lam : ℝ}
theorem fiberEmbedding_mem_propagationDomain {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : z ∈ physicalEnergyAnnulus a) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a := by
  constructor
  · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
  · simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hy
theorem PhysicalPacketSolution.fiber_nonpositive
    (S : PhysicalPacketSolution R h a κ cR cI v lam)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0 := by
  rcases hy.lt_or_eq with hy | hy
  · exact S.nonpositive _ (fiberEmbedding_mem_propagationDomain hz hy)
  · rw [S.boundary _ (by simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2)
      (by simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hy)]
theorem PhysicalPacketSolution.fiber_boundary
    (S : PhysicalPacketSolution R h a κ cR cI v lam)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0) :
    S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0 :=
  S.boundary _ (by simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2)
    (by simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hy)
theorem PhysicalPacketSolution.fiber_admissible
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (ha : 0 < a)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
      lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
        S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y)).PosDef := by
  have hd := fiberEmbedding_mem_propagationDomain hz hy
  rw [packetPotential_spatial_hessian_at lam z y
    ((S.smooth.contDiffAt hd.1 hd.2.le).of_le (by norm_cast))
    (physicalNullHeight_ne_zero_on_domain ha hd)]
  exact S.admissible _ hd
theorem PhysicalPacketSolution.fiber_equation
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (ha : 0 < a)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3}
    (hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
      lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w +
        S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w)) y) =
          lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re := by
  have hd := fiberEmbedding_mem_propagationDomain hz hy
  rw [packetPotential_spatial_hessian_at lam z y
    ((S.smooth.contDiffAt hd.1 hd.2.le).of_le (by norm_cast))
    (physicalNullHeight_ne_zero_on_domain ha hd)]
  exact S.equation _ hd
theorem PhysicalPacketSolution.fiber_periodic
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) (packetSpatialBasis R)
      (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) :=
  latticePeriodic_fiber_of_cell_period (packetFullCoordinates n) R S.periodic z
theorem PhysicalPacketSolution.fiber_smooth
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z ∈ physicalEnergyAnnulus a) :
    ContDiffOn ℝ ∞ (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      {y | spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} := by
  intro y hy
  have ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)).1‖ ∧
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)).1‖ < 4 := by
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using And.intro hz.1 hz.2
  have hr : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using
      (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 from hy)
  exact ((S.smooth.contDiffAt ht hr).comp y
    ((OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (n + 2) 3 ∞).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt).contDiffWithinAt
theorem PhysicalPacketSolution.fiber_smooth_interior
    (S : PhysicalPacketSolution R h a κ cR cI v lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z ∈ physicalEnergyAnnulus a) :
    ContDiffOn ℝ ∞ (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      {y | spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} :=
  (S.fiber_smooth z hz).mono (fun y hy =>
    show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 from
      (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 from hy).le)
theorem PhysicalPacketSolution.energy_comparison
    (S : PhysicalPacketSolution R h a κ cR cI v lam)
    (hh : 0 < h) (ha : 0 < a) (hlam : 0 < lam)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : z ∈ physicalEnergyAnnulus a) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    0 ≤ packetEnergy R h a κ cR cI v lam S.u z ∧
      ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ packetEnergy R h a κ cR cI v lam S.u z ∧
      packetEnergy R h a κ cR cI v lam S.u z ≤ X₀ := by
  have hi (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    have hn := physicalLatticeEnergyCell_fiber_defining_neg R a z
      (y := y) (by rwa [physicalLatticeEnergyCell_fiber])
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hn
  exact actual_packet_energy_comparison_local (packetFullCoordinates n) R h a hh ha κ cR cI v
    lam hlam z hz.1 hz.2 S.smooth S.periodic
    (fun y hy => S.fiber_boundary hz hy)
    (fun y hy => S.fiber_nonpositive hz (hi y hy).le)
    (fun y hy => (S.fiber_admissible ha hz (hi y hy)).posSemidef)
    (fun y hy => S.fiber_equation ha hz (hi y hy))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.UniformBarrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise
theorem physical_defining_matrix_uniform_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q - c • 1)).PosSemidef := by
  obtain ⟨c, hc, hb⟩ := OAI.Analysis.Calculus.Current.physicalFiberHessian_uniform_lower d
  refine ⟨c / (d + 1), by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hH : (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).IsHermitian := by
    rw [OAI.Analysis.Calculus.Current.physicalFiberHessian_factorization _ _ _ _ hY]
    change ((4 : ℝ) • _)ᴴ = _
    simp [Matrix.conjTranspose_mul]
  simpa only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    complexify_shift_of_sup_norm_lower _ hH hc.le (hb a τ q ha ht ht' hr)
theorem spatial_defining_matrix_uniform_posDef (d : ℕ) (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    (OAI.LinearAlgebra.Moore.complexify (spatialDefiningMatrix d a τ q)).PosDef := by
  obtain ⟨c, hc, hb⟩ := physical_defining_matrix_uniform_lower d
  have hs := spatial_defining_shift d a τ q c (hb a τ q ha ht ht' hr)
  simpa only [sub_add_cancel] using OAI.LinearAlgebra.Moore.complexify_add_pos_identity _ hs hc
theorem spatial_uniform_barrier_posDef (d : ℕ) (a : ℝ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (hr : spatialDefiningFunction d a τ x ≤ 0) {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * spatialBackgroundFunction d τ y + b * spatialDefiningFunction d a τ y) x)).PosDef := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt d a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction d τ x hreg.1,
    quaternionHessian_spatialDefiningFunction d a τ x hreg]
  apply OAI.Analysis.PDE.Dirichlet.moore_barrier_matrix_posDef _ _ _
    (spatial_defining_matrix_uniform_posDef d a τ _ ha ht ht' hr) hb
  obtain ⟨v, hv⟩ := spatial_background_outer d τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) hreg.1
  rw [hv, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.LinearAlgebra.Moore.complexify_outer_posSemidef v).smul hlam
theorem spatial_uniform_barrier_determinant (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → spatialDefiningFunction (n + 1) a τ x ≤ 0 →
      ∀ (b lam : ℝ), 0 < b → 0 ≤ lam →
      lam * (b * c) ^ (n + 1) ≤ OAI.LinearAlgebra.Moore.mooreDet (n + 2)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * spatialBackgroundFunction (n + 1) τ y +
          b * spatialDefiningFunction (n + 1) a τ y) x) := by
  obtain ⟨c, hc, hb⟩ := physical_defining_matrix_uniform_lower (n + 1)
  refine ⟨c, hc, ?_⟩
  intro a τ x ha ht ht' hr b lam hbp hlam
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt (n + 1) a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction (n + 1) τ x hreg.1,
    quaternionHessian_spatialDefiningFunction (n + 1) a τ x hreg]
  simpa only [mul_one] using rank_one_barrier_determinant_lower n
    (spatialBackgroundMatrix (n + 1) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x))
    (spatialDefiningMatrix (n + 1) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x))
    (spatial_background_outer _ τ _ hreg.1) hc hbp hlam
    (spatial_defining_shift _ a τ _ c (hb a τ _ ha ht ht' hr))
    (spatial_background_trace_lower _ a τ _ hreg.1 hr)
theorem physical_spatial_uniform_comparison (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | spatialDefiningFunction d a τ x < 0})
    (hg : ContDiffOn ℝ 2 g {x | spatialDefiningFunction d a τ x < 0})
    (hfc : ContinuousOn f {x | spatialDefiningFunction d a τ x ≤ 0})
    (hgc : ContinuousOn g {x | spatialDefiningFunction d a τ x ≤ 0})
    (hfper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b f)
    (hgper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b g)
    (hfpos : ∀ x, spatialDefiningFunction d a τ x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x)).PosDef)
    (hdet : ∀ x, spatialDefiningFunction d a τ x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots g x) ≤
        OAI.LinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x))
    (hbd : ∀ x, spatialDefiningFunction d a τ x = 0 → f x ≤ g x) :
    ∀ x, spatialDefiningFunction d a τ x ≤ 0 → f x ≤ g x := by
  obtain ⟨R, V, hR, _, heq, hneg, hle⟩ := OAI.Analysis.PDE.Green.exists_physical_global_extensions (d := d) a τ ha ht
  let r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ := fun x => R (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff
  have hD : {x | r x < 0} = {x | spatialDefiningFunction d a τ x < 0} := by
    ext x; exact hneg _
  have hDc : {x | r x ≤ 0} = {x | spatialDefiningFunction d a τ x ≤ 0} := by
    ext x; exact hle _
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (((hle _).mp hx).trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      r =ᶠ[𝓝 x] spatialDefiningFunction d a τ :=
    ((heq _ ((hle _).mp hx)).1).comp_tendsto (OAI.Analysis.PDE.Green.physicalSpatialProjection d).continuous.continuousAt
  have hzero (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x = 0) :
      spatialDefiningFunction d a τ x = 0 := by
    rw [← (hgerm x hx.le).self_of_nhds]; exact hx
  have hresult := slots_dirichlet_comparison_lattice (by omega : 1 ≤ d + 1) OAI.Analysis.Calculus.Quaternion.threeSlots
    (physicalSpatialSplit d) b
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num))
    (hD.symm ▸ hf) (hD.symm ▸ hg) hr (hDc.symm ▸ hfc) (hDc.symm ▸ hgc)
    (fun x hx => by simpa only [physicalSpatialSplit_snd, Set.mem_ofPred_eq] using (hle _).mp hx)
    (transverse_latticePeriodic b R) hfper hgper
    (fun x hx => by
      rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots (hgerm x hx.le),
        quaternionHessian_spatialDefiningFunction d a τ x (hreg x hx.le)]
      exact spatial_defining_matrix_uniform_posDef d a τ _ ha ht ht' ((hle _).mp hx.le))
    (fun x hx => hfpos x ((hneg _).mp hx))
    (fun x hx => hdet x ((hneg _).mp hx))
    (fun x hx => hbd x (hzero x hx))
  intro x hx
  exact hresult x ((hle _).mpr hx)
theorem physical_uniform_solution_bound (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (b lam : ℝ),
      0 < b → 0 ≤ lam →
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) a τ x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ x, spatialDefiningFunction (n + 1) a τ x = 0 → u x = 0) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y) x) = lam * μ x) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 → μ x ≤ (b * c) ^ (n + 1)) →
      ∀ x, spatialDefiningFunction (n + 1) a τ x ≤ 0 →
        b * spatialDefiningFunction (n + 1) a τ x ≤ u x ∧ -u x ≤ b := by
  obtain ⟨c, hc, hbar⟩ := spatial_uniform_barrier_determinant n
  refine ⟨c, hc, ?_⟩
  intro a τ ha ht ht' basis u μ b lam hb hlam hu huc huper hubd hPDE hμ
  have hc2 (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hx : spatialDefiningFunction (n + 1) a τ x ≤ 0) :=
    spatial_functions_contDiffAt (n + 1) a τ x
      (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
        (hx.trans (show (0 : ℝ) ≤ 1 by norm_num)))
  have hr2 : ContDiffOn ℝ 2 (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).1.contDiffWithinAt
  have hB2 : ContDiffOn ℝ 2 (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).2.contDiffWithinAt
  have hrc : ContinuousOn (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).2.continuousAt.continuousWithinAt
  have hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialBackgroundFunction (n + 1) τ) :=
    transverse_latticePeriodic basis (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2)
  have hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialDefiningFunction (n + 1) a τ) :=
    transverse_latticePeriodic basis (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ)
  have hcmp := physical_spatial_uniform_comparison (n + 1) a τ ha ht ht' basis
    (f := fun y => lam * spatialBackgroundFunction (n + 1) τ y + b * spatialDefiningFunction (n + 1) a τ y)
    (g := fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y)
    ((contDiffOn_const.mul hB2).add (contDiffOn_const.mul hr2))
    ((contDiffOn_const.mul hB2).add hu)
    ((hBc.const_mul lam).add (hrc.const_mul b)) ((hBc.const_mul lam).add huc)
    (fun x l => by simp only [hBp x l, hrp x l])
    (fun x l => by simp only [hBp x l, huper x l])
    (fun x hx => spatial_uniform_barrier_posDef (n + 1) a τ x ha ht ht' hx.le hb hlam)
    (fun x hx => by
      rw [hPDE x hx]
      exact (mul_le_mul_of_nonneg_left (hμ x hx) hlam).trans
        (hbar a τ x ha ht ht' hx.le b lam hb hlam))
    (fun x hx => by rw [hx, hubd x hx]; simp)
  intro x hx
  have hbnd : b * spatialDefiningFunction (n + 1) a τ x ≤ u x := by
    have := hcmp x hx; linarith
  refine ⟨hbnd, ?_⟩
  have hrbound := OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ
    (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x)
  change -1 ≤ spatialDefiningFunction (n + 1) a τ x at hrbound
  nlinarith
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.UniformBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise
theorem packet_solution_uniform_barrier (n : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      {ι : Type} [Fintype ι] (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (lam : ℝ), 0 < h → h ≤ 1 → h ≤ a → 0 ≤ lam →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      ∀ S : PhysicalPacketSolution R h a κ cR cI v lam,
      ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
        (B / h ^ (5 * (n + 2))) * OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x ≤ S.u x := by
  obtain ⟨D, hD, hd⟩ := physical_packet_density_crude_bound (n + 1) N K C hN hK hC
  obtain ⟨c, hc, hb⟩ := physical_uniform_solution_bound n
  let B := (D + 1) / c
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro R ι inst h a κ cR cI v lam hh hh1 hha hlam hκ hcount hfreq hcoeff hv S x hx
  have ha : 0 < a := hh.trans_le hha
  obtain ⟨z, y, hxy⟩ : ∃ z y, x = OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y := by
    refine ⟨(OAI.Analysis.PDE.Green.timeSpaceEquiv (n + 2) 3 x).1, (OAI.Analysis.PDE.Green.timeSpaceEquiv (n + 2) 3 x).2, ?_⟩
    rw [← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply, MeasurableEquiv.symm_apply_apply]
  subst x
  have hz : z ∈ physicalEnergyAnnulus a := by
    change a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
  have hy : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hx.2
  have hdensity (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hw : spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) w < 0) :
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re ≤
        ((B / h ^ (5 * (n + 2))) * c) ^ (n + 1) := by
    have hdw := hd R h a κ cR cI v z w hh hh1 hha hz.1.le hκ hcount hfreq hcoeff hv hw.le
    have hp : 0 < h ^ (5 * (n + 2)) := pow_pos hh _
    have hp1 : h ^ (5 * (n + 2)) ≤ 1 := pow_le_one₀ hh.le hh1
    have he : B / h ^ (5 * (n + 2)) * c = (D + 1) / h ^ (5 * (n + 2)) := by
      dsimp only [B]
      field_simp
    rw [he]
    have hbase : 1 ≤ (D + 1) / h ^ (5 * (n + 2)) := (le_div_iff₀ hp).mpr (by linarith)
    have hpow : (D + 1) / h ^ (5 * (n + 2)) ≤
        ((D + 1) / h ^ (5 * (n + 2))) ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hbase)
    exact hdw.trans ((div_le_div_of_nonneg_right (by linarith : D ≤ D + 1) hp.le).trans hpow)
  have hhbound := (hb a (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hz.2.le (packetSpatialBasis R)
    (fun w => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w))
    (fun w => (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re)
    (B / h ^ (5 * (n + 2))) lam (by dsimp [B]; positivity) hlam
    ((S.fiber_smooth_interior z hz).of_le (by norm_cast)) (S.fiber_smooth z hz).continuousOn
    (S.fiber_periodic z) (fun w hw => S.fiber_boundary hz hw)
    (fun w hw => S.fiber_equation ha hz hw) hdensity y hy.le).1
  simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
    Function.comp_apply] using hhbound
theorem normalized_packet_uniform_barrier {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ {ι : Type} [Fintype ι] (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ) (lam : ℝ),
      0 < h → h ≤ 1 → h ≤ a → 0 ≤ lam → Function.Injective m → (∀ j, 0 < κ j) →
      (∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (m j i : ℝ) * (2 * Real.pi) / 100) →
      (∀ j, h • packetSpatialFrequency (κ j) (v j) ∈ K) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ S : PhysicalPacketSolution R h a κ cR cI v lam,
      ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
        (B / h ^ (5 * (n + 2))) * OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x ≤ S.u x := by
  obtain ⟨N, hN, hcount⟩ := compact_angular_frequency_count hK
  obtain ⟨F, hF, hfreq⟩ := compact_packet_frequency_bound hK
  obtain ⟨B, hB, hb⟩ := packet_solution_uniform_barrier n N F 1 hN.le hF.le (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro R hR ι inst h a κ cR cI v m lam hh hh1 hha hlam hinj hκ hm hf hnorm
  apply hb R h a κ cR cI v lam hh hh1 hha hlam hκ
  · apply (le_div_iff₀ (pow_pos hh (n + 2))).mpr
    exact hcount R hR h hh hh1 _ m hinj hf hm
  · intro j; exact hfreq (v j) hh (hκ j) (hf j)
  · exact packet_coefficient_le_one R κ cR cI v m hinj hm hnorm
  · intro j; exact packet_velocity_bound (v j) hh (hκ j) (hcap _ (hf j))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Gradient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise
theorem normalized_packet_boundary_gradient {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) :
    ∃ G : ℝ, 0 < G ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ {ι : Type} [Fintype ι] (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ) (lam : ℝ),
      0 < h → h ≤ 1 → h ≤ a → 0 ≤ lam → Function.Injective m → (∀ j, 0 < κ j) →
      (∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (m j i : ℝ) * (2 * Real.pi) / 100) →
      (∀ j, h • packetSpatialFrequency (κ j) (v j) ∈ K) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ S : PhysicalPacketSolution R h a κ cR cI v lam,
      ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) →
        OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 →
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ G / h ^ (5 * (n + 2) + 1) := by
  obtain ⟨B, hB, hb⟩ := normalized_packet_uniform_barrier hK hcap
  refine ⟨B * (40 * ((n : ℝ) + 2) ^ 2), by positivity, ?_⟩
  intro R hR ι inst h a κ cR cI v m lam hh hh1 hha hlam hinj hκ hm hf hnorm S x ht hr
  have hbar := hb R hR h a κ cR cI v m lam hh hh1 hha hlam hinj hκ hm hf hnorm S
  have hg := physical_boundary_gradient_of_local_barrier (hh.trans_le hha)
    (by positivity : 0 ≤ B / h ^ (5 * (n + 2)))
    (fun y hy hr => (S.smooth.contDiffAt hy hr).differentiableAt (by simp))
    (fun y hy => ⟨hbar y hy, S.nonpositive y hy⟩) S.boundary x ht hr
  calc
    _ ≤ (B / h ^ (5 * (n + 2))) * (40 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / a) := hg
    _ ≤ (B / h ^ (5 * (n + 2))) * (40 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hh hha
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Error ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise
public def packetFluxConstant (d : ℕ) : ℝ := 40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2
public def packetErrorConstant (n : ℕ) (G C : ℝ) : ℝ :=
  ((n : ℝ) + 3) * packetFluxConstant (n + 1) * G *
    OAI.Analysis.PDE.Green.physicalCutoffConstant (packetSpatialCoordinates n) * C
theorem packetErrorConstant_nonneg (n : ℕ) {G C : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) :
    0 ≤ packetErrorConstant n G C := by
  unfold packetErrorConstant packetFluxConstant
  exact mul_nonneg (mul_nonneg (by positivity) (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg _)) hC
theorem packet_propagation_error_absorb (n : ℕ)
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    {h L E G C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L)
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hlower : volume.real (physicalSpatialCell R) * h ^ (n + 2) ≤ C * E) :
    packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R
      (packetFluxConstant (n + 1) * h ^ (55 * (n + 2) + 1))
      (G / h ^ (5 * (n + 2) + 1)) ≤
    packetErrorConstant n G C *
      (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) * E) := by
  let D := ((n : ℝ) + 3) * packetFluxConstant (n + 1) * G *
    OAI.Analysis.PDE.Green.physicalCutoffConstant (packetSpatialCoordinates n)
  have hD : 0 ≤ D := mul_nonneg (by dsimp [packetFluxConstant]; positivity)
    (OAI.Analysis.PDE.Green.physicalCutoffConstant_nonneg _)
  have he : packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R
      (packetFluxConstant (n + 1) * h ^ (55 * (n + 2) + 1))
      (G / h ^ (5 * (n + 2) + 1)) =
      D * (volume.real (physicalSpatialCell R) * h ^ (50 * (n + 2))) := by
    unfold packetPropagationError
    rw [abs_det_physicalCellLatticeMap]
    rw [show 55 * (n + 2) + 1 = 50 * (n + 2) + (5 * (n + 2) + 1) by omega, pow_add]
    dsimp only [D]
    push_cast
    field_simp
    ring
  rw [he]
  have hb := input_regularization_absorb (n + 1) hh hh1 hL ENNReal.toReal_nonneg hE hC hlower
  have hpow : L ^ (n + 3) ≤
      L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast
    have hp : 0 ≤ (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1) := by positivity
    linarith
  have hb' : volume.real (physicalSpatialCell R) * h ^ (50 * (n + 2)) ≤
      C * (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) * E) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg h)) hE) hC)
  exact (mul_le_mul_of_nonneg_left hb' hD).trans_eq (by dsimp [D, packetErrorConstant]; ring)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.GreenCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
theorem packet_input_Green_X0 {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 → u y ≤ 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
          OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z),
          (-u y) * (physicalLatticeCurrent R h (h * L) κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) ≤
        C * h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := packet_input_X0_normalized hK hpos A hA
  refine ⟨C, hC, ?_⟩
  intro R hR h L hh hh1 hL ι _ κ cR cI v m hinj hκ hm hfreq hsector hnorm hnorm'
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL)
  rw [integral_physicalLatticeFiber R (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z)
    (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet
    (integrable_packet_weighted_physicalCell R h (h * L) hh ha κ cR cI v z ht huc)]
  exact hbound R hR h L hh hh1 hL κ cR cI v m hinj hκ hm hfreq hsector hnorm hnorm'
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.EnergyBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem packet_input_energy_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ (lam : ℝ), 0 < lam → ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v lam,
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, z ∈ physicalEnergyAnnulus (h * L) → z (0, 0) = 0 →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      packetEnergy R h (h * L) κ cR cI v lam S.u z ≤
        C * h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := packet_input_Green_X0 hK hpos A hA
  refine ⟨C, hC, ?_⟩
  intro R hR h L hh hh1 hL ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    lam hlam S z hz hz0 hzt
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL)
  apply (S.energy_comparison hh ha hlam hz).2.2.trans
  exact hc R hR h L hh hh1 hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    z hz0 hz.1.le hzt (packetSpatialBasis R) (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    lam hlam.le ((S.fiber_smooth_interior z hz).of_le (by norm_cast))
    (S.fiber_smooth z hz).continuousOn (S.fiber_periodic z)
    (fun y hy => S.fiber_boundary hz hy)
    (fun y hy => S.fiber_nonpositive hz hy.le)
    (fun y hy => S.fiber_equation ha hz hy)
theorem packet_output_energy_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c h₀ L₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, z ∈ physicalEnergyAnnulus (h * L) →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      packetEnergy R h (h * L) κ cR cI v (largeBackground (n + 1) h) S.u z := by
  obtain ⟨c, h₀, L₀, hc, hh₀, hh₀1, hL₀, hb⟩ := packet_output_X0_normalized hK hpos hcap A hA
  let β : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 3)
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β * c, h₀, L₀, mul_pos hβ hc, hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm S z hz hzt
  have hLp : 0 < L := by linarith
  have ha : 0 < h * L := mul_pos hh hLp
  have hout := hb R hR h L hh hsmall hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm
    z hz.1.le hzt (fun y => S.u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    ((S.fiber_smooth_interior z hz).of_le (by norm_cast))
    (S.fiber_smooth z hz).continuousOn
    (fun y hy => S.fiber_nonpositive hz hy)
    (fun y hy => (S.fiber_admissible ha hz hy).posSemidef)
    (fun y hy => S.fiber_equation ha hz hy)
  have he := (S.energy_comparison hh ha (largeBackground_pos (n + 1) hh) hz).2.1
  have hhout := (mul_le_mul_of_nonneg_left hout hβ.le).trans he
  simpa only [mul_assoc, β] using hhout
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WaveIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff
theorem norm_packetBaseWave_le {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ cR cI v x y‖ ≤ ∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖ := by
  have h := norm_finiteWave_le (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y
  simpa only [packetBaseWave, OAI.Analysis.Calculus.Current.phaseComplex_norm] using h
theorem continuous_packet_power {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ‖packetBaseWave κ cR cI v (physicalNullTime d z.1) z.2‖ ^ p) :=
  (contDiff_packetBaseWave_time_space κ cR cI v hκ).continuous.norm.rpow_const
    (fun _ => Or.inr hp)
theorem packet_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (t : ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖‖packetBaseWave κ cR cI v (physicalNullTime d t) y‖ ^ p‖ ≤
      (∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖) ^ p := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_packetBaseWave_le κ cR cI v _ _) hp
theorem continuous_setIntegral_of_uniform_bound {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    {S : Set E} (hS : μ S ≠ ⊤) {f : ℝ × E → ℝ} (hf : Continuous f)
    (B : ℝ) (hB : ∀ t y, ‖f (t, y)‖ ≤ B) :
    Continuous (fun t => ∫ y in S, f (t, y) ∂μ) := by
  apply continuous_of_dominated (bound := fun _ => B)
  · intro t
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (hB t)
  · exact integrableOn_const hS
  · exact Filter.Eventually.of_forall (fun y => hf.comp (continuous_id.prodMk continuous_const))
theorem continuous_packet_spatial_integral {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun t => ∫ y in physicalSpatialCell R,
      ‖packetBaseWave κ cR cI v (physicalNullTime d t) y‖ ^ p) := by
  have hc := continuous_setIntegral_of_uniform_bound
    (μ := (volume : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)))
    (isCompact_closedPhysicalSpatialCell R).measure_lt_top.ne
    (continuous_packet_power κ cR cI v hκ hp)
    ((∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖) ^ p) (packet_power_bound κ cR cI v hp)
  simpa only [integral_closedPhysicalSpatialCell] using hc
theorem cylinder_integral_lower_of_time_bound {F : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell 1 2 ρ ρ ⊆ U) {W : ℝ → ℝ} (hW : Continuous W) (d : ℝ)
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, d * W t ≤ F (cylinderPoint t ρ θ)) :
    (2 * Real.pi) * d * (∫ t in (1 : ℝ)..2, W t) ≤
      ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cylinderPoint t ρ θ) := by
  obtain ⟨G, hG, heG⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hF
  have he (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) (θ : ℝ) :
      G (cylinderPoint t ρ θ) = F (cylinderPoint t ρ θ) :=
    (heG _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).eq_of_nhds
  have hGc : Continuous (fun t => cylinderAngularAverage G t ρ) :=
    (contDiff_cylinderAngularAverage hG).continuous.comp (continuous_id.prodMk continuous_const)
  have hWc : Continuous (fun t => (2 * Real.pi) * (d * W t)) :=
    continuous_const.mul (continuous_const.mul hW)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWc.intervalIntegrable 1 2)
    (hGc.intervalIntegrable 1 2) (fun t ht => by
      have hc : Continuous (fun θ => G (cylinderPoint t ρ θ)) :=
        (contDiff_cylinder_time_angle hG ρ).continuous.comp (continuous_const.prodMk continuous_id)
      have hi := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ : ℝ => d * W t) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (continuous_const.intervalIntegrable 0 (2 * Real.pi))
        (hc.intervalIntegrable 0 (2 * Real.pi)) (fun θ hθ => by rw [he t ht θ]; exact hbound t ht θ)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, cylinderAngularAverage]
        using hi)
  have heint : (∫ t in (1 : ℝ)..2, cylinderAngularAverage G t ρ) =
      ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cylinderPoint t ρ θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he t (by simpa using ht) θ
  rw [heint] at hh
  simpa only [intervalIntegral.integral_const_mul, mul_assoc] using hh
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Restricted ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem cylinderEnergyPoint_time (t r θ : ℝ) :
    cylinderEnergyEquiv (cylinderPoint t r θ) (0, 0) = t := by
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]
theorem cylinderEnergyPoint_radius (t r θ : ℝ) (hr : 0 ≤ r) :
    ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint t r θ))‖ = r := by
  simp only [energyComplexTime_cylinderEnergyEquiv, cylinderComplexEquiv_point,
    Complex.norm_polarCoord_symm, abs_of_nonneg hr]
theorem packet_restricted_bound_from_solution {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c C h₀ L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L → 4 * (h * L) ≤ 1 →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ S : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      ∀ ε G : ℝ, 0 ≤ ε → 0 ≤ G →
      (∀ x, (h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
          ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0 →
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L)) x) ᵥ*
          physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤ ε) →
      (∀ x, (h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
          ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0 →
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ G) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + |Real.log (2 * (h * L))|) ^ 3 *
        (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) +
          packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R ε G) := by
  obtain ⟨Ci, hCi, hin⟩ := packet_input_energy_bound hK hpos A hA
  obtain ⟨co, h₀, L₀, hco, hh₀, hh₀1, hL₀, hout⟩ := packet_output_energy_bound hK hpos hcap A hA
  obtain ⟨Cc, hCc, hcyl⟩ := exists_actual_packet_local_energy_cylinder_constant
  refine ⟨(2 * Real.pi) * co, Cc * max Ci 4, h₀, L₀,
    by positivity, mul_pos hCc (lt_of_lt_of_le (by norm_num) (le_max_right Ci 4)),
    hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ha4 ι inst κ cR cI v m hm hκ hfreq hKmem hsector hnorm hnorm'
    S ε G hε hG hflux hgrad
  have hL1 : 1 ≤ L := by linarith
  have ha : 0 < h * L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL1)
  let F := packetEnergy R h (h * L) κ cR cI v (largeBackground (n + 1) h) S.u
  let W : ℝ → ℝ := fun t => ∫ y in physicalSpatialCell R,
    ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
      (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))
  let δ := packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n) R ε G
  let H := h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)
  have hδ : 0 ≤ δ := packetPropagationError_nonneg _ _ R hε hG
  have hH : 0 ≤ H := mul_nonneg (by positivity)
    (integral_nonneg (fun _ => sq_nonneg _))
  have hmem (t r φ : ℝ) (hlo : h * L < r) (hhi : r < 4) :
      cylinderEnergyEquiv (cylinderPoint t r φ) ∈ physicalEnergyAnnulus (h * L) := by
    change h * L < ‖OAI.Analysis.PDE.Green.energyComplexTime _‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime _‖ < 4
    rw [cylinderEnergyPoint_radius t r φ (ha.le.trans hlo.le)]
    exact ⟨hlo, hhi⟩
  have hi := hin R hR h L hh (hsmall.trans hh₀1) hL1 κ cR cI v m hm hκ hfreq hKmem
    hsector hnorm hnorm' (largeBackground (n + 1) h) (largeBackground_pos (n + 1) hh) S
    (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0))
    (hmem _ _ _ (by linarith) (by linarith))
    (cylinderEnergyPoint_time _ _ _) (by rw [cylinderEnergyPoint_radius _ _ _ (by positivity)])
  have hi' : F (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0)) ≤ Ci * H := by
    simpa only [F, H, mul_assoc] using hi
  have hFc : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus (h * L)) :=
    contDiffOn_packetCombinedEnergy_local (packetFullCoordinates n) R h (h * L) hh ha κ cR cI v
      OAI.Analysis.Calculus.Quaternion.threeSlots (largeBackground (n + 1) h) S.smooth S.periodic
  have hKU : cylinderShell 1 2 (2 * (h * L)) (2 * (h * L)) ⊆ cylinderAnnulus (h * L) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) (φ : ℝ) :
      (co * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ))) * W t ≤
      (F ∘ cylinderEnergyEquiv) (cylinderPoint t (2 * (h * L)) φ) := by
    have hb := hout R hR h L hh hsmall hL κ cR cI v m hm hκ hfreq hKmem hsector hnorm S
      (cylinderEnergyEquiv (cylinderPoint t (2 * (h * L)) φ))
      (hmem _ _ _ (by linarith) (by linarith))
      (by rw [cylinderEnergyPoint_radius _ _ _ (by positivity)]; linarith)
    simpa only [cylinderEnergyPoint_time, F, W, Function.comp_apply] using hb
  have hlo := cylinder_integral_lower_of_time_bound (isOpen_cylinderAnnulus (h * L))
    (contDiffOn_comp_cylinderEnergyEquiv hFc) (by positivity : 0 ≤ 2 * (h * L)) hKU
    (continuous_packet_spatial_integral R κ cR cI v (fun i => (hκ i).le) (by positivity))
    _ hpoint
  have hcy := hcyl n (3 * n + 8) (3 * n + 5) ι (packetFullCoordinates n) (packetSpatialCoordinates n)
    R h (h * L) hh ha ha4 κ cR cI v
    (fun i j => ⟨m i (finSuccEquiv (n + 1) j), hfreq i (finSuccEquiv (n + 1) j)⟩)
    (largeBackground (n + 1) h) (largeBackground_pos (n + 1) hh) S.u S.smooth S.periodic
    S.nonpositive S.admissible S.equation ε G hε hG
    (fun x ht hr => ⟨S.boundary x ht hr, hflux x ht hr, hgrad x ht hr⟩) 0
  have hlog : 0 ≤ Cc * (1 + |Real.log (2 * (h * L))|) ^ 3 := by positivity
  have hupper : (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * (h * L)) φ))) ≤
      (Cc * max Ci 4) * (1 + |Real.log (2 * (h * L))|) ^ 3 * (H + δ) := by
    have hinit : F (cylinderEnergyEquiv (cylinderPoint 0 (4 * (h * L)) 0)) + 4 * δ ≤
        Ci * H + 4 * δ := by linarith [hi']
    refine hcy.trans ((mul_le_mul_of_nonneg_left hinit hlog).trans ?_)
    have hb1 := mul_le_mul_of_nonneg_right (le_max_left Ci 4) hH
    have hb2 := mul_le_mul_of_nonneg_right (le_max_right Ci 4) hδ
    calc
      _ ≤ Cc * (1 + |Real.log (2 * (h * L))|) ^ 3 * (max Ci 4 * (H + δ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog
      _ = _ := by ring
  have hall := hlo.trans hupper
  simpa only [W, H, δ, Function.comp_apply, mul_assoc] using hall
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NormalizedPacket ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
theorem normalized_packet_concentration {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c C h₀ L₀ B : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧ 0 < B ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L → B * Real.log h⁻¹ ≤ L → 4 * (h * L) ≤ 1 →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ _ : PhysicalPacketSolution R h (h * L) κ cR cI v (largeBackground (n + 1) h),
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + |Real.log (2 * (h * L))|) ^ 3 *
        (h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)) := by
  obtain ⟨c, C, h₀, L₀, hc, hC, hh₀, hh₀1, hL₀, hmain⟩ :=
    packet_restricted_bound_from_solution hK hpos hcap A hA
  obtain ⟨G, hG, hgrad⟩ := normalized_packet_boundary_gradient hK hcap
  obtain ⟨h₁, B, hh₁, hh₁1, hB, hflux⟩ :=
    normalized_packet_boundary_flux hK hpos hcap (55 * (n + 2) + 1)
  obtain ⟨CN, hCN, hnormlower⟩ := compact_angular_energy_lower hK
  let D := packetErrorConstant n G CN
  have hD : 0 ≤ D := packetErrorConstant_nonneg n hG.le hCN.le
  refine ⟨c, C * (1 + D), min h₀ h₁, L₀, B, hc, by positivity,
    lt_min hh₀ hh₁, (min_le_left _ _).trans hh₀1, hL₀, hB, ?_⟩
  intro R hR h L hh hsmall hL hlog ha4 ι inst κ cR cI v m hinj hκ hm hf hs hnorm hnorm' S
  have hsmall₀ := hsmall.trans (min_le_left h₀ h₁)
  have hsmall₁ := hsmall.trans (min_le_right h₀ h₁)
  have hh1 := hsmall₀.trans hh₀1
  have hL1 : 1 ≤ L := by linarith
  have hha : h ≤ h * L := by nlinarith
  let ε := packetFluxConstant (n + 1) * h ^ (55 * (n + 2) + 1)
  let Γ := G / h ^ (5 * (n + 2) + 1)
  have hε : 0 ≤ ε := by dsimp [ε, packetFluxConstant]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hfg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3)
      (ht : h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0) :
      ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots S.u x‖ ≤ Γ :=
    hgrad R hR h (h * L) κ cR cI v m (largeBackground (n + 1) h) hh hh1 hha
      (largeBackground_pos (n + 1) hh).le hinj hκ hm hf hnorm S x ht hr
  have hff (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3)
      (ht : h * L < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L) x = 0) :
      ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) (h * L)) x) ᵥ*
        physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤ ε := by
    exact hflux R hR h L κ cR cI v m hh hsmall₁ hL1 hlog hinj hκ hm hf hnorm x ht.1.le hr
  have hestimate := hmain R hR h L hh hsmall₀ hL ha4 κ cR cI v m hinj hκ hm hf hs
    hnorm hnorm' S ε Γ hε hΓ hff hfg
  have hlower := hnormlower R hR h hh hh1 (fun i => packetSpatialFrequency (κ i) (v i)) m
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) 0)
    hinj hf hm hnorm'
  change volume.real (physicalSpatialCell R) * h ^ (n + 2) ≤
    CN * ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2 at hlower
  have herr := packet_propagation_error_absorb n R hh hh1 hL1
    (integral_nonneg fun _ => sq_nonneg _) hG.le hCN.le hlower
  let H := h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2)
  have herr' : packetPropagationError (packetFullCoordinates n) (packetSpatialCoordinates n)
      R ε Γ ≤ D * H := herr
  apply hestimate.trans
  calc
    _ ≤ C * (1 + |Real.log (2 * (h * L))|) ^ 3 * ((1 + D) * H) :=
      mul_le_mul_of_nonneg_left (by nlinarith [herr']) (by positivity)
    _ = _ := by dsimp only [H]; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LogarithmicScale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology
public def packetLogScale (D h : ℝ) : ℝ := D * (1 + Real.log h⁻¹)
theorem exists_packet_log_scale (L₀ B : ℝ) :
    ∃ D h₀ : ℝ, 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      L₀ ≤ packetLogScale D h ∧ B * Real.log h⁻¹ ≤ packetLogScale D h ∧
        4 * (h * packetLogScale D h) ≤ 1 := by
  let D := max 1 (max L₀ B)
  have hD : 1 ≤ D := le_max_left _ _
  have hDL : L₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDB : B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hc : Continuous (fun h : ℝ => 4 * D * (h - h * Real.log h)) :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hn : ∀ᶠ h : ℝ in 𝓝 0, 4 * D * (h - h * Real.log h) < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨D, min 1 (δ / 2), hD, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro h hh hsmall
  have hh1 : h ≤ 1 := hsmall.trans (min_le_left _ _)
  have hlog : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  have hT : 1 ≤ 1 + Real.log h⁻¹ := by linarith
  have hbase : D ≤ packetLogScale D h := by
    exact le_mul_of_one_le_right (zero_le_one.trans hD) hT
  refine ⟨hDL.trans hbase, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hDB hlog
    dsimp only [packetLogScale]
    nlinarith
  · have hnear : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]
      have hs := hsmall.trans (min_le_right 1 (δ / 2))
      linarith
    have hv := (hb hnear).le
    simpa only [packetLogScale, Real.log_inv, sub_eq_add_neg] using (show 4 * (h * (D * (1 - Real.log h))) ≤ 1 by
      nlinarith [hv])
theorem cylinder_log_le_scale_log {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (ha : 4 * (h * L) ≤ 1) :
    1 + |Real.log (2 * (h * L))| ≤ 1 + Real.log h⁻¹ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have harg : 0 < 2 * (h * L) := by positivity
  have hlog := Real.log_nonpos harg.le (by linarith : 2 * (h * L) ≤ 1)
  rw [abs_of_nonpos hlog, Real.log_inv]
  have hharg : h ≤ 2 * (h * L) := by nlinarith
  linarith [Real.log_le_log hh hharg]
theorem cancel_weighted_scales {c C Q h L u v W E : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hL : 0 < L)
    (hb : c * h ^ 2 * L ^ v * W ≤ C * Q * (h ^ 2 * L ^ u * E)) :
    W ≤ (C / c) * Q * L ^ (u - v) * E := by
  have hp : 0 < c * h ^ 2 * L ^ v := by positivity
  have he : C * Q * (h ^ 2 * L ^ u * E) =
      (c * h ^ 2 * L ^ v) * ((C / c) * Q * L ^ (u - v) * E) := by
    rw [Real.rpow_sub hL]
    field_simp
  rw [he] at hb
  nlinarith
theorem packet_scale_exponent (n : ℕ) :
    ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) -
      (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (gaussianDerivativeOrder (n + 1) : ℝ)) =
      3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1) := by
  unfold gaussianDerivativeOrder
  push_cast
  field_simp
  ring
theorem packet_log_exponent (n : ℕ) :
    3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1) + 3 =
      (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2) := by
  field_simp
  ring
theorem packet_log_scale_bound (n : ℕ) {c C D h W E : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (hh : 0 < h) (hh1 : h ≤ 1) (hE : 0 ≤ E)
    (ha : 4 * (h * packetLogScale D h) ≤ 1)
    (hb : c * h ^ 2 * (packetLogScale D h) ^
        (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (gaussianDerivativeOrder (n + 1) : ℝ)) * W ≤
      C * (1 + |Real.log (2 * (h * packetLogScale D h))|) ^ 3 *
        (h ^ 2 * (packetLogScale D h) ^
          ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) * E)) :
    W ≤ ((C / c) * D ^ (3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1))) *
      (1 + Real.log h⁻¹) ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) * E := by
  have hlog : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  have hT : 0 < 1 + Real.log h⁻¹ := by positivity
  have hL1 : 1 ≤ packetLogScale D h := hD.trans
    (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith))
  have hL : 0 < packetLogScale D h := zero_lt_one.trans_le hL1
  have hbound := cancel_weighted_scales hc hh hL hb
  rw [packet_scale_exponent] at hbound
  have hlog3 := pow_le_pow_left₀ (by positivity) (cylinder_log_le_scale_log hh hL1 ha) 3
  apply hbound.trans
  calc
    _ ≤ (C / c) * (1 + Real.log h⁻¹) ^ 3 *
        (packetLogScale D h) ^ (3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1)) * E := by
      apply mul_le_mul_of_nonneg_right _ hE
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
      exact mul_le_mul_of_nonneg_left hlog3 (div_nonneg hC hc.le)
    _ = _ := by
      rw [packetLogScale, Real.mul_rpow (zero_le_one.trans hD) hT.le]
      rw [← packet_log_exponent, Real.rpow_add hT]
      simp only [Real.rpow_ofNat]
      ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorScale ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped Topology
public def packetFrame {d : ℕ} (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) :
    OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).trans (R.trans (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm)
theorem scaled_orientedPeriodicFrequency_packetFrame {d : ℕ}
    (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) (h : ℝ) (k : Fin (d + 1) → ℤ) :
    h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency (packetFrame R) k =
      (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R (h • periodicFrequency k)) := by
  simp [OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency, packetFrame]
public def logarithmicSectorWidth (γ₀ L : ℝ) : ℝ := γ₀ / Real.sqrt L
theorem logarithmicSectorWidth_bounds {γ₀ L : ℝ} (hγ₀ : 0 < γ₀) (hL : 1 ≤ L) :
    0 < logarithmicSectorWidth γ₀ L ∧ logarithmicSectorWidth γ₀ L ≤ γ₀ := by
  have hs : 1 ≤ Real.sqrt L := (Real.one_le_sqrt).mpr hL
  refine ⟨div_pos hγ₀ (lt_of_lt_of_le zero_lt_one hs), ?_⟩
  exact div_le_self hγ₀.le hs
theorem logarithmicSectorWidth_cancel {γ₀ L : ℝ} (hL : 0 < L) :
    Real.sqrt L * logarithmicSectorWidth γ₀ L = γ₀ := by
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hL))
theorem logarithmicSectorWidth_count (d : ℕ) {γ₀ L : ℝ} (_ : 0 < γ₀) (hL : 0 < L) :
    ((logarithmicSectorWidth γ₀ L)⁻¹) ^ d = (γ₀⁻¹) ^ d * L ^ ((d : ℝ) / 2) := by
  rw [logarithmicSectorWidth, inv_div, div_eq_mul_inv, mul_pow, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1
  ring
theorem one_le_packetLogScale {D h : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (hh1 : h ≤ 1) :
    1 ≤ OAI.Analysis.PDE.Concentration.packetLogScale D h := by
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  exact hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith))
theorem exists_small_packetLogScale (D : ℝ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      h * OAI.Analysis.PDE.Concentration.packetLogScale D h ≤ 1 / 4 := by
  have hc : Continuous (fun h : ℝ => 4 * D * (h - h * Real.log h)) :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hn : ∀ᶠ h : ℝ in 𝓝 0, 4 * D * (h - h * Real.log h) < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro h hh hsmall
  have hnear : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh]
    have hs := hsmall.trans (min_le_right 1 (δ / 2))
    linarith
  have hv := hb hnear
  simp only [OAI.Analysis.PDE.Concentration.packetLogScale, Real.log_inv]
  nlinarith
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.LogarithmicFactors ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open scoped ENNReal
theorem sector_root_log_factor {c k p α x : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hp : 2 ≤ p) (hx : 0 < x) :
    (ENNReal.ofReal (c * x ^ (p * α)) * ENNReal.ofReal k ^ p *
      (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) =
    ENNReal.ofReal ((c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hreal : ((c * x ^ (p * α)) * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α := by
    rw [show c * x ^ (p * α) * k ^ p * (2 : ℝ) ^ (p - 2) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) * x ^ (p * α) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 1
    congr 1
    field_simp
  rw [ENNReal.ofReal_rpow_of_nonneg hk hp0.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
    hreal]
theorem assembled_log_factor (d : ℕ) {a b c k B D γ₀ p x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (_ : 0 ≤ B)
    (hD : 0 < D) (hγ₀ : 0 < γ₀) (hp : 2 ≤ p) (hx : 0 < x) :
    ENNReal.ofReal (a * (logarithmicSectorWidth γ₀ (D * x))⁻¹ ^ d) *
      ENNReal.ofReal (b * x) *
      ((ENNReal.ofReal (c * x ^ (p * (3 * ((d : ℝ) + 4) / 2))) *
        ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * ENNReal.ofReal B) =
      ENNReal.ofReal
        ((a * (γ₀⁻¹) ^ d * D ^ ((d : ℝ) / 2) * b *
          (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B) * x ^ (2 * d + 7)) := by
  rw [sector_root_log_factor hc hk hp hx, logarithmicSectorWidth_count d hγ₀ (mul_pos hD hx),
    Real.mul_rpow hD.le hx.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : (d : ℝ) / 2 + 1 + 3 * ((d : ℝ) + 4) / 2 = (2 * d + 7 : ℕ) := by
    push_cast
    ring
  rw [← Real.rpow_natCast x (2 * d + 7), ← hexp, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  ring
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SpectralPolynomial ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
local instance spectralPolynomialCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance spectralPolynomialCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance spectralPolynomialCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    C(UnitAddTorus (Fin n), ℂ) :=
  OAI.Analysis.PDE.Concentration.torusIndexedWave (fun k : s => k.val)
    (fun k => φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)
theorem periodicHalfWave_eq_finite_sum {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t f x =
      ∑ k : s, Complex.exp (-Complex.I * ((t * ‖periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x := by
  rw [Finset.sum_coe_sort s (fun k : Fin n → ℤ =>
    Complex.exp (-Complex.I * ((t * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
      (φ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourier k x)]
  unfold periodicHalfWave
  rw [tsum_eq_sum (s := s)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [periodicSymbol]
    ring
  · intro k hk
    simp [periodicSymbol, hs k hk]
theorem periodicHalfWave_zero_eq_spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h 0 f = spectralTorusPolynomial s φ h f := by
  funext x
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  simp [spectralTorusPolynomial, OAI.Analysis.PDE.Concentration.torusIndexedWave]
theorem periodicHalfWave_eq_evolve_spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t f x =
      periodicHalfWave (fun _ => 1) h t (spectralTorusPolynomial s φ h f) x := by
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  unfold spectralTorusPolynomial
  rw [periodicHalfWave_torusIndexedWave _ h t _ Subtype.val_injective]
  simp only [periodicSymbol, mul_one]
theorem exists_spectral_index_set {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    ∃ s : Finset (Fin n → ℤ),
      (∀ k ∈ s, φ (h • periodicFrequency k) ≠ 0) ∧
      (∀ k ∉ s, φ (h • periodicFrequency k) = 0) := by
  classical
  have hf : (Function.support (fun k => φ (h • periodicFrequency k))).Finite := by
    simpa only [periodicFrequency, smul_smul] using
      finite_support_lattice_sample hφ (show 0 < h * (2 * Real.pi / 100) by positivity)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro k hk
    exact hf.mem_toFinset.mp hk
  · intro k hk
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LogBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
theorem normalized_packet_logarithmic_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ _ : PhysicalPacketSolution R h (h * packetLogScale D h)
        κ cR cI v (largeBackground (n + 1) h),
      (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
        ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + Real.log h⁻¹) ^
        ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
        (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨c, C, h₀, L₀, B, hc, hC, hh₀, hh₀1, hL₀, hB, hmain⟩ :=
    normalized_packet_concentration hK hpos hcap A hA
  obtain ⟨D, h₁, hD, hh₁, hh₁1, hscale⟩ := exists_packet_log_scale L₀ B
  refine ⟨(C / c) * D ^ (3 * ((n : ℝ) + 3) ^ 2 / ((n : ℝ) + 1)), D,
    min h₀ h₁, by positivity, hD, lt_min hh₀ hh₁, (min_le_left _ _).trans hh₀1, ?_⟩
  intro R hR h hh hsmall ι inst κ cR cI v m hinj hκ hm hf hs hnorm hnorm' S
  have hh₀' := hsmall.trans (min_le_left h₀ h₁)
  obtain ⟨hL, hlog, ha⟩ := hscale h hh (hsmall.trans (min_le_right h₀ h₁))
  have hestimate := hmain R hR h (packetLogScale D h) hh hh₀' hL hlog ha κ cR cI v m
    hinj hκ hm hf hs hnorm hnorm' S
  exact packet_log_scale_bound n hc hC.le hD hh (hh₀'.trans hh₀1)
    (integral_nonneg fun _ => sq_nonneg _) ha hestimate
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Zero ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
theorem packet_zero_of_supNorm_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (hP : packetSupNorm κ cR cI v = 0) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ cR cI v x y = 0 := by
  have hz (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : packetBaseWave κ cR cI v 0 y = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm ((norm_packet_le_sup κ cR cI v y).trans_eq hP) (norm_nonneg _)
  have hE : (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) = 0 := by
    simp [hz]
  rw [integral_sq_packetBaseWave R κ cR cI v m hinj hm 0] at hE
  have hJ : 0 < |LinearMap.det (spatialCellMap R).toLinearMap| := by
    rw [← physicalSpatialCell_volume]
    exact physicalSpatialCell_volume_pos R
  have hsum : (∑ i, ‖(⟨cR i, cI i⟩ : ℂ)‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hE).resolve_left hJ.ne'
  have hc (i : ι) : ‖(⟨cR i, cI i⟩ : ℂ)‖ = 0 := by
    have hi := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖(⟨cR j, cI j⟩ : ℂ)‖) (Finset.mem_univ i)
    rw [hsum] at hi
    nlinarith [norm_nonneg (⟨cR i, cI i⟩ : ℂ)]
  unfold packetBaseWave finiteWave
  apply Finset.sum_eq_zero
  intro i hi
  have hp : OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x = 0 := by
    apply norm_eq_zero.mp
    rw [OAI.Analysis.Calculus.Current.phaseComplex_norm, hc]
  dsimp only
  rw [hp, zero_mul]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.MixedBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
theorem recover_homogeneous_estimate {P p C W E : ℝ} (hP : 0 < P)
    (hb : (P⁻¹) ^ p * W ≤ C * ((P⁻¹) ^ 2 * E)) :
    W ≤ C * P ^ (p - 2) * E := by
  have hp : 0 < (P⁻¹) ^ p := Real.rpow_pos_of_pos (inv_pos.mpr hP) p
  have he : (P⁻¹) ^ p * (C * P ^ (p - 2) * E) = C * ((P⁻¹) ^ 2 * E) := by
    rw [Real.rpow_sub hP, Real.inv_rpow hP.le, Real.rpow_two]
    field_simp
  rw [← he] at hb
  nlinarith
theorem packet_mixed_logarithmic_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ _ : PhysicalPacketSolution R h (h * packetLogScale D h) κ
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v (largeBackground (n + 1) h),
      (∫ t in (1 : ℝ)..2, ∫ y in physicalSpatialCell R,
        ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) t) y‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      C * (1 + Real.log h⁻¹) ^
        ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
        (packetSupNorm κ cR cI v) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
        (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    normalized_packet_logarithmic_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R hR h hh hsmall ι inst κ cR cI v m hinj hκ hm hf hs S
  by_cases hP : 0 < packetSupNorm κ cR cI v
  swap
  · have hP0 : packetSupNorm κ cR cI v = 0 :=
      le_antisymm (le_of_not_gt hP) (packetSupNorm_nonneg κ cR cI v)
    have hw := packet_zero_of_supNorm_zero R κ cR cI v m hinj hm hP0
    have hp : 0 < 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by positivity
    simp [hw, Real.zero_rpow hp.ne']
  have hb := hmain R hR h hh hsmall κ
    (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
    (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v m hinj hκ hm hf hs
    (normalized_packet_norm_le κ cR cI v hP)
    (fun b hb => normalized_packet_near_sup κ cR cI v hP hb) S
  simp_rw [integral_rpow_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)] at hb
  rw [intervalIntegral.integral_const_mul,
    integral_sq_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)] at hb
  exact recover_homogeneous_estimate hP hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.TorusCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets
local instance torusCoordinatesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusCoordinatesCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusCoordinatesCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem integral_torus_reindex {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (f : UnitAddTorus E → ℝ) :
    (∫ x : UnitAddTorus D, f (fun i => x (e.symm i))) = ∫ y, f y := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : E => UnitAddCircle) e
  have he (x : UnitAddTorus D) :
      MeasurableEquiv.piCongrLeft (fun _ : E => UnitAddCircle) e x =
        fun i => x (e.symm i) := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simpa only [he] using hm.integral_comp' f
theorem torusIndexedWave_reindex {D E ι : Type*} [Fintype D] [Fintype E] [Fintype ι]
    (e : D ≃ E) (m : ι → E → ℤ) (a : ι → ℂ) (x : UnitAddTorus D) :
    torusIndexedWave (fun j i => m j (e i)) a x =
      torusIndexedWave m a (fun i => x (e.symm i)) := by
  simp only [torusIndexedWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mFourier_reindex]
theorem integral_torusIndexedWave_reindex {D E ι : Type*} [Fintype D] [Fintype E] [Fintype ι]
    (e : D ≃ E) (m : ι → E → ℤ) (a : ι → ℂ) (F : ℂ → ℝ) :
    (∫ x, F (torusIndexedWave (fun j i => m j (e i)) a x)) =
      ∫ y, F (torusIndexedWave m a y) := by
  simp_rw [torusIndexedWave_reindex]
  exact integral_torus_reindex e (fun y => F (torusIndexedWave m a y))
theorem norm_torusIndexedWave_reindex {D E ι : Type*} [Fintype D] [Fintype E] [Fintype ι]
    (e : D ≃ E) (m : ι → E → ℤ) (a : ι → ℂ) :
    ‖torusIndexedWave (fun j i => m j (e i)) a‖ = ‖torusIndexedWave m a‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    rw [torusIndexedWave_reindex]
    exact ContinuousMap.norm_coe_le_norm _ _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    have hb := ContinuousMap.norm_coe_le_norm
      (torusIndexedWave (fun j i => m j (e i)) a) (fun i => y (e i))
    simpa only [torusIndexedWave_reindex, Equiv.apply_symm_apply] using hb
theorem torusPacket_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ) :
    torusPacket κ cR cI v m 0 = torusIndexedWave m (fun j => cR j + cI j * Complex.I) := by
  simp [torusPacket, phaseComplex_eq_exp, OAI.Analysis.Calculus.Current.phaseArgument]
theorem packetSupNorm_eq_fin_torus_norm {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) :
    packetSupNorm κ cR cI v =
      ‖torusIndexedWave (fun j i => m j (finSuccEquiv d i)) (fun j => cR j + cI j * Complex.I)‖ := by
  rw [packetSupNorm_eq_torus_norm R κ cR cI v m hm, torusPacket_zero,
    norm_torusIndexedWave_reindex]
theorem integral_packetBaseWave_zero_eq_fin_torus {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) (F : ℂ → ℝ) :
    (∫ y in physicalSpatialCell R, F (packetBaseWave κ cR cI v 0 y)) =
      |LinearMap.det (spatialCellMap R).toLinearMap| *
        ∫ x, F (torusIndexedWave (fun j i => m j (finSuccEquiv d i))
          (fun j => cR j + cI j * Complex.I) x) := by
  rw [integral_packetBaseWave_eq_torus R κ cR cI v m hm, torusPacket_zero,
    integral_torusIndexedWave_reindex]
theorem integral_packetBaseWave_eq_periodicHalfWave {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m) (hκ : ∀ i, 0 ≤ κ i)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (h t : ℝ)
    (hφ : ∀ j, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m j (finSuccEquiv d i))) = 1) (F : ℂ → ℝ) :
    (∫ y in physicalSpatialCell R.toContinuousLinearEquiv,
      F (packetBaseWave κ cR cI v (physicalNullTime d t) y)) =
      |LinearMap.det (spatialCellMap R.toContinuousLinearEquiv).toLinearMap| *
        ∫ x, F (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t
          (torusIndexedWave (fun j i => m j (finSuccEquiv d i)) (fun j => cR j + cI j * Complex.I)) x) := by
  rw [integral_packetBaseWave_eq_torus R.toContinuousLinearEquiv κ cR cI v m hm,
    ← integral_torus_reindex (finSuccEquiv d)]
  simp_rw [periodicHalfWave_eq_packet R κ cR cI v m hinj hκ hm φ h t hφ]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PeriodicMixed ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
local instance periodicMixedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicMixedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicMixedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodic_finite_packet_mixed_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ _ : PhysicalPacketSolution R.toContinuousLinearEquiv h (h * packetLogScale D h) κ
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
        (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v (largeBackground (n + 1) h),
      ∀ φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ,
      (∀ j, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m j (finSuccEquiv (n + 1) i))) = 1) →
      let f := torusIndexedWave (fun j i => m j (finSuccEquiv (n + 1) i))
        (fun j => cR j + cI j * Complex.I)
      (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
        C * (1 + Real.log h⁻¹) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
          ‖f‖ ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
          (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    packet_mixed_logarithmic_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall ι inst κ cR cI v m hinj hκ hm hf hs S φ hφ
  dsimp only
  have hR (i : Option (Fin (n + 1))) : ‖R.toContinuousLinearEquiv (EuclideanSpace.single i 1)‖ ≤ 1 := by
    change ‖R (EuclideanSpace.single i 1)‖ ≤ 1
    rw [R.norm_map]
    simp
  have hb := hmain R.toContinuousLinearEquiv hR h hh hsmall κ cR cI v m hinj hκ hm hf hs S
  simp_rw [integral_packetBaseWave_eq_periodicHalfWave R κ cR cI v m hinj
    (fun i => (hκ i).le) hm φ h _ hφ
      (fun z : ℂ => ‖z‖ ^ (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))))] at hb
  rw [intervalIntegral.integral_const_mul,
    integral_packetBaseWave_zero_eq_fin_torus R.toContinuousLinearEquiv κ cR cI v m hm
      (fun z : ℂ => ‖z‖ ^ 2),
    packetSupNorm_eq_fin_torus_norm R.toContinuousLinearEquiv κ cR cI v m hm] at hb
  have hJ : 0 < |LinearMap.det (spatialCellMap R.toContinuousLinearEquiv).toLinearMap| := by
    rw [← physicalSpatialCell_volume]
    exact physicalSpatialCell_volume_pos R.toContinuousLinearEquiv
  nlinarith [hb]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FiniteSector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
local instance finiteSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finiteSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance finiteSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodic_finite_sector_mixed_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {ι : Type} [Fintype ι] (m : ι → Fin (n + 2) → ℤ), Function.Injective m →
      ∀ a : ι → ℂ,
      (∀ j, h • orientedPeriodicFrequency R (m j) ∈ K) →
      (∀ j, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • orientedPeriodicFrequency R (m j))‖ ≤ A) →
      let κ := fun j => gaussianFrequencyK (orientedPeriodicFrequency R (m j))
      let v := fun j => realGaussianVelocity (orientedPeriodicFrequency R (m j))
      let P := packetSupNorm κ (fun j => (a j).re) (fun j => (a j).im) v
      ∀ _ : PhysicalPacketSolution R.toContinuousLinearEquiv h (h * packetLogScale D h) κ
        (fun j => P⁻¹ * (a j).re) (fun j => P⁻¹ * (a j).im) v (largeBackground (n + 1) h),
      (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave (fun _ => 1) h t (torusIndexedWave m a) x‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
        C * (1 + Real.log h⁻¹) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
          ‖torusIndexedWave m a‖ ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
          (∫ x, ‖torusIndexedWave m a x‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    periodic_finite_packet_mixed_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall ι inst m hinj a hf hs
  dsimp only
  intro S
  let κ := fun j => gaussianFrequencyK (orientedPeriodicFrequency R (m j))
  let v := fun j => realGaussianVelocity (orientedPeriodicFrequency R (m j))
  let mo := fun j i => m j ((finSuccEquiv (n + 1)).symm i)
  have hκ (j : ι) : 0 < κ j := by
    have hp := hpos _ (hf j)
    rw [gaussianFrequencyK_smul hh.le] at hp
    dsimp [κ]
    nlinarith
  have he (j : ι) : packetSpatialFrequency (κ j) (v j) = orientedPeriodicFrequency R (m j) :=
    packet_frequency_parameters _ (hκ j)
  have hm : Function.Injective mo := by
    intro i j hij
    apply hinj
    funext k
    have hk := congrFun hij (finSuccEquiv (n + 1) k)
    simpa only [mo, Equiv.symm_apply_apply] using hk
  have hq (j : ι) (i : Option (Fin (n + 1))) :
      inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (mo j i : ℝ) * (2 * Real.pi) / 100 := by
    rw [he]
    exact orientedPeriodicFrequency_quantized R (m j) i
  have hb := hmain R h hh hsmall κ (fun j => (a j).re) (fun j => (a j).im) v mo hm hκ hq
    (fun j => by rw [he]; exact hf j)
    (fun j => by rw [he]; exact hs j) S (fun _ => 1) (fun _ => rfl)
  simpa only [mo, Equiv.symm_apply_apply, Complex.re_add_im] using hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ProjectedSector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
local instance projectedSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance projectedSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance projectedSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public abbrev SectorPolynomialSolution {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h L : ℝ) (s : Finset (Fin (n + 2) → ℤ))
    (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ) (f : UnitAddTorus (Fin (n + 2)) → ℂ) :=
  let κ := fun j : s => gaussianFrequencyK (orientedPeriodicFrequency R j.val)
  let v := fun j : s => realGaussianVelocity (orientedPeriodicFrequency R j.val)
  let a := fun j : s => φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency j.val) * UnitAddTorus.mFourierCoeff f j.val
  let P := packetSupNorm κ (fun j => (a j).re) (fun j => (a j).im) v
  PhysicalPacketSolution R.toContinuousLinearEquiv h (h * L) κ
    (fun j => P⁻¹ * (a j).re) (fun j => P⁻¹ * (a j).im) v (largeBackground (n + 1) h)
theorem periodic_projected_sector_mixed_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ),
      (∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0) →
      (∀ k ∈ s, h • orientedPeriodicFrequency R k ∈ K) →
      (∀ k ∈ s, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • orientedPeriodicFrequency R k)‖ ≤ A) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
      ∀ _ : SectorPolynomialSolution R h (packetLogScale D h) s φ f,
      (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^
          (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
        C * (1 + Real.log h⁻¹) ^
          ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) * (3 * ((n : ℝ) + 5) / 2)) *
          ‖OAI.Analysis.Fourier.WavePackets.spectralTorusPolynomial s φ h f‖ ^ ((2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) - 2) *
          (∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f x‖ ^ 2) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    periodic_finite_sector_mixed_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall s φ hoff hf hs f S
  have hb := hmain R h hh hsmall (fun k : s => k.val) Subtype.val_injective
    (fun k => φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)
    (fun k => hf k.val k.property) (fun k => hs k.val k.property) S
  change (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave (fun _ => 1) h t
    (OAI.Analysis.Fourier.WavePackets.spectralTorusPolynomial s φ h f) x‖ ^ _) ≤ _ at hb
  simp_rw [← OAI.Analysis.Fourier.WavePackets.periodicHalfWave_eq_evolve_spectralTorusPolynomial s φ h hoff f] at hb
  rw [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero_eq_spectralTorusPolynomial s φ h hoff f]
  exact hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NormConversion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory
open scoped ENNReal
theorem continuousMap_eLpNorm_top {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (f : C(X, ℂ)) : eLpNorm f ⊤ μ = ENNReal.ofReal ‖f‖ := by
  have hu : eLpNorm f ⊤ μ ≤ ENNReal.ofReal ‖f‖ := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound
      (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
  have ht : eLpNorm f ⊤ μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have ha : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
    have hb := enorm_ae_le_eLpNormEssSup f μ
    rw [← eLpNorm_exponent_top] at hb
    filter_upwards [hb] with x hx
    simpa only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] using ENNReal.toReal_mono ht hx
  have hd := Measure.dense_of_ae ha
  have hc : IsClosed {x | ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal} :=
    isClosed_le f.continuous.norm continuous_const
  have he : {x | ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal} = univ := hc.closure_eq.symm.trans hd.closure_eq
  have hn : ‖f‖ ≤ (eLpNorm f ⊤ μ).toReal :=
    (ContinuousMap.norm_le f ENNReal.toReal_nonneg).mpr (Set.eq_univ_iff_forall.mp he)
  apply le_antisymm hu
  calc
    ENNReal.ofReal ‖f‖ ≤ ENNReal.ofReal (eLpNorm f ⊤ μ).toReal := ENNReal.ofReal_le_ofReal hn
    _ = _ := ENNReal.ofReal_toReal ht
theorem eLpNorm_power_eq_ofReal_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
    ENNReal.ofReal_ne_top hf]
  simp only [ENNReal.toReal_ofReal hp.le]
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hi _) hp.le,
    ← Real.rpow_mul hi, inv_mul_cancel₀ hp.ne', Real.rpow_one]
theorem continuousMap_eLpNorm_two_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℂ)) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hf : MemLp f (ENNReal.ofReal 2) μ := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] using
    eLpNorm_power_eq_ofReal_integral (by norm_num : (0 : ℝ) < 2) hf
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PeriodicNorm ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Fourier.WavePackets
open scoped ENNReal
local instance periodicNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem norm_periodicHalfWave_finite_le {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ≤
      ∑ k : s, ‖φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ := by
  rw [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_eq_finite_sum s φ h hs]
  calc
    _ ≤ ∑ k : s, ‖Complex.exp (-Complex.I * ((t * ‖OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [Complex.norm_exp, OAI.Analysis.Fourier.WavePackets.norm_mFourier_apply]
theorem memLp_periodicHalfWave_finite {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (p : ℝ≥0∞) :
    MemLp (fun q : ℝ × UnitAddTorus (Fin n) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2) p
      (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) := by
  let : IsFiniteMeasure (volume.restrict (Icc (1 : ℝ) 2)) := ⟨by simp⟩
  let : IsFiniteMeasure (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) := by
    unfold OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure
    infer_instance
  apply MemLp.of_bound (OAI.Analysis.Fourier.WavePackets.measurable_periodicHalfWave_spacetime φ h f).aestronglyMeasurable
    (∑ k : s, ‖φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖)
  exact Filter.Eventually.of_forall fun q => norm_periodicHalfWave_finite_le s φ h hs f q.1 q.2
theorem periodicHalfWave_eLpNorm_power {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2)
      (.ofReal p) (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) ^ p =
      ENNReal.ofReal (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^ p) := by
  have hf := memLp_periodicHalfWave_finite s φ h hs f (.ofReal p)
  rw [eLpNorm_power_eq_ofReal_integral hp hf]
  have hi : Integrable (fun q : ℝ × UnitAddTorus (Fin n) => ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2‖ ^ p)
      (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top
  rw [OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure, integral_prod _ hi,
    intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_Icc_eq_integral_Ioc]
theorem periodic_mixed_bound_ennreal {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R)
    (hb : (∫ t in (1 : ℝ)..2, ∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ^ p) ≤
      R * ‖OAI.Analysis.Fourier.WavePackets.spectralTorusPolynomial s φ h f‖ ^ (p - 2) *
        (∫ x, ‖OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f x‖ ^ 2)) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2)
      (.ofReal p) (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure n) ^ p ≤
      ENNReal.ofReal R * (eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) ⊤ volume ^ (p - 2) *
        eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) 2 volume ^ (2 : ℝ)) := by
  rw [periodicHalfWave_eLpNorm_power s φ h hs f (by linarith),
    OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero_eq_spectralTorusPolynomial s φ h hs f,
    continuousMap_eLpNorm_top, continuousMap_eLpNorm_two_sq,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul hR]
  apply ENNReal.ofReal_le_ofReal
  simpa only [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_zero_eq_spectralTorusPolynomial s φ h hs f, mul_assoc] using hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Bernstein ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal
local instance bernsteinCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance bernsteinCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance bernsteinCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def frequencyBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))
theorem card_frequencyBox (n M : ℕ) : (frequencyBox n M).card = (2 * M + 1) ^ n := by
  have he : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [frequencyBox, Fintype.card_piFinset, Int.card_Icc, he, Int.toNat_natCast]
  simp
theorem exists_uniform_frequency_count {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ s : Finset (Fin n → ℤ), (s.card : ℝ) ≤ C * (h⁻¹) ^ n ∧
        ∀ k ∉ s, φ (h • periodicFrequency k) = 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let c : ℝ := 2 * Real.pi / 100
  have hc0 : 0 < c := by dsimp [c]; positivity
  let R : ℝ := B / c
  have hR : 0 < R := div_pos hB hc0
  refine ⟨(2 * R + 3) ^ n, by positivity, ?_⟩
  intro h hh hh1
  let M := angularGridSize R h
  refine ⟨frequencyBox n M, ?_, ?_⟩
  · rw [card_frequencyBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have ht := angularGrid_card_bound n hR.le hh hh1
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, mul_pow, M] using ht
  · intro k hk
    by_contra hn
    have hnorm : h * c * ‖integerVector k‖ ≤ B := by
      have hb := hbound _ (subset_tsupport φ hn)
      simpa only [periodicFrequency, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
        abs_of_pos hc0, ← mul_assoc, c] using hb
    have hnorm' : ‖integerVector k‖ ≤ R / h := by
      apply (le_div_iff₀ hh).mpr
      dsimp [R]
      apply (le_div_iff₀ hc0).mpr
      nlinarith
    have hall (i : Fin n) : |((k i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hi : |((k i : ℤ) : ℝ)| ≤ ‖integerVector k‖ := by
        simpa only [integerVector, Real.norm_eq_abs] using PiLp.norm_apply_le (integerVector k) i
      exact hi.trans (hnorm'.trans (Nat.le_ceil _))
    apply hk
    simp only [frequencyBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    constructor
    · exact_mod_cast (abs_le.mp (hall i)).1
    · exact_mod_cast (abs_le.mp (hall i)).2
theorem norm_mFourierCoeff_le_integral {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ)
    (k : Fin n → ℤ) : ‖UnitAddTorus.mFourierCoeff f k‖ ≤ ∫ x, ‖f x‖ := by
  unfold UnitAddTorus.mFourierCoeff
  have ht := norm_integral_le_integral_norm (μ := volume)
    (fun x => UnitAddTorus.mFourier (-k) x • f x)
  simpa only [norm_smul, norm_mFourier_apply, one_mul] using ht
theorem periodic_coarse_bernstein {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin n) → ℂ, ∀ t x,
        ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by
  obtain ⟨C, hC, hcount⟩ := exists_uniform_frequency_count hc
  obtain ⟨B, hφB⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let D : ℝ := max 1 B
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφD (ξ : Space n) : ‖φ ξ‖ ≤ D := (hφB ⟨ξ, rfl⟩).trans (le_max_right _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro h hh hh1 f t x
  obtain ⟨s, hs, hoff⟩ := hcount h hh hh1
  have hfi : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  calc
    _ ≤ ∑ k : s, ‖φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ :=
      OAI.Analysis.PDE.Concentration.norm_periodicHalfWave_finite_le s φ h hoff f t x
    _ ≤ ∑ _k : s, D * ∫ y, ‖f y‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hφD _) (norm_mFourierCoeff_le_integral f k.val)
        (norm_nonneg _) hD.le
    _ = (s.card : ℝ) * (D * ∫ y, ‖f y‖) := by simp
    _ ≤ (C * (h⁻¹) ^ n) * (D * ∫ y, ‖f y‖) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg hD.le hfi)
    _ = (C * D) * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by ring
theorem periodic_coarse_bernstein_normalized {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
        Integrable f → eLpNorm f p volume ≤ 1 → ∀ t x,
          ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein hφ hc
  refine ⟨C, hC, ?_⟩
  intro h hh hh1 p hp f hf hfn t x
  have hL1 : ENNReal.ofReal (∫ y, ‖f y‖) ≤ 1 := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hf,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp hf.aestronglyMeasurable).trans hfn
  have hL1' : (∫ y, ‖f y‖) ≤ 1 := by exact_mod_cast hL1
  exact (hbound h hh hh1 f t x).trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL1'
      (show 0 ≤ C * (h⁻¹) ^ n by positivity)))
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AmplitudeCount ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
theorem exists_logarithmic_amplitude_count (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        C * (h⁻¹) ^ n < (2 : ℝ) ^ N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  let a := Real.log (C + 1) / Real.log 2
  let b := (n : ℝ) / Real.log 2
  have ha : 0 ≤ a := div_nonneg hlogC hlog2.le
  have hb : 0 ≤ b := div_nonneg (by positivity) hlog2.le
  refine ⟨a + b + 3, by linarith, ?_⟩
  intro h hh hh1
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  let x := (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) / Real.log 2
  have hx : 0 ≤ x := div_nonneg (by positivity) hlog2.le
  let N := ⌈x⌉₊ + 1
  have hround : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hxexpand : x = a + b * Real.log h⁻¹ := by dsimp [x, a, b]; ring
  refine ⟨N, ?_, ?_⟩
  · have hN : (N + 1 : ℝ) < x + 3 := by
      dsimp [N]
      push_cast
      linarith
    apply hN.le.trans
    rw [hxexpand]
    nlinarith [mul_nonneg ha hl, mul_nonneg hb hl]
  · have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hxmul : x * Real.log 2 = Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ :=
      div_mul_cancel₀ _ hlog2.ne'
    have hNlog : Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ < (N : ℝ) * Real.log 2 := by
      have ht := mul_le_mul_of_nonneg_right hceil hlog2.le
      rw [hxmul] at ht
      dsimp [N]
      push_cast
      nlinarith
    calc
      C * (h⁻¹) ^ n < (C + 1) * (h⁻¹) ^ n :=
        mul_lt_mul_of_pos_right (by linarith) (pow_pos hhi n)
      _ = Real.exp (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < C + 1),
          Real.exp_nat_mul, Real.exp_log hhi]
      _ < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hNlog
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
local instance amplitudeCountCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCountCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCountCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodic_projected_amplitude_count {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
          Integrable f → eLpNorm f p volume ≤ 1 →
          ∀ x, ‖periodicHalfWave φ h 0 f x‖ < (2 : ℝ) ^ N := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein_normalized hφ hc
  obtain ⟨D, hD, hcount⟩ := exists_logarithmic_amplitude_count n hC.le
  refine ⟨D, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hCN⟩ := hcount h hh hh1
  exact ⟨N, hN, fun p hp f hf hfn x => (hbound h hh hh1 p hp f hf hfn 0 x).trans_lt hCN⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Preprojection ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal FourierTransform ContDiff
local instance preprojectionCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance preprojectionCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance preprojectionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem mFourierCoeff_periodic_cutoff {n : ℕ} {ψ : Space n → ℂ}
    (hc : HasCompactSupport ψ) {h : ℝ} (hh : 0 < h)
    (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k =
      ψ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k := by
  classical
  obtain ⟨s, hs, hoff⟩ := exists_spectral_index_set hc hh
  rw [periodicHalfWave_zero_eq_spectralTorusPolynomial s ψ h hoff]
  unfold spectralTorusPolynomial
  by_cases hk : k ∈ s
  · exact mFourierCoeff_torusIndexedWave_at (fun j : s => j.val)
      Subtype.val_injective _ ⟨k, hk⟩
  · rw [mFourierCoeff_torusIndexedWave_off]
    · simp [hoff k hk]
    · simpa using hk
theorem periodicHalfWave_preproject {n : ℕ} {φ ψ : Space n → ℂ}
    (hψ : HasCompactSupport ψ) (hψφ : ∀ ξ ∈ tsupport φ, ψ ξ = 1)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  funext x
  change (∑' k, periodicSymbol φ h t k *
      UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k * UnitAddTorus.mFourier k x) =
    ∑' k, periodicSymbol φ h t k * UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x
  apply tsum_congr
  intro k
  rw [mFourierCoeff_periodic_cutoff hψ hh]
  by_cases hφk : φ (h • periodicFrequency k) = 0
  · simp [periodicSymbol, hφk]
  · rw [hψφ _ (subset_tsupport φ hφk), one_mul]
theorem exists_enlarged_annular_projection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ ψ : Space n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 ∉ tsupport ψ ∧ ∀ ξ ∈ tsupport φ, ψ ξ = 1 := by
  obtain ⟨ψ, hψ, hcψ, hsψ, heψ⟩ := OAI.Analysis.PDE.Concentration.exists_compact_complex_cutoff hc
    (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set (Space n))) (by
      intro ξ hξ
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (show ξ ≠ 0 from fun he => hz (he ▸ hξ)))
  refine ⟨ψ, hψ, hcψ, ?_, heψ⟩
  intro h0
  simpa using hsψ h0
theorem inverse_kernel_norm_lt_top {n : ℕ} {ψ : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    eLpNorm (𝓕⁻ ψ) 1 volume < ⊤ := by
  have he : ((𝓕⁻ (hcψ.toSchwartzMap hψ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ ψ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hcψ.toSchwartzMap hψ)).memLp 1 volume |>.eLpNorm_lt_top
theorem uniform_preprojection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ (ψ : Space n → ℂ) (B D : ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      (∀ ξ ∈ tsupport φ, ψ ξ = 1) ∧ 1 ≤ B ∧ 0 < D ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : UnitAddTorus (Fin n) → ℂ,
            Measurable f → Integrable f → eLpNorm f p volume ≤ 1 →
            eLpNorm (periodicHalfWave ψ h 0 f) p volume ≤ ENNReal.ofReal B ∧
            (∀ x, ‖periodicHalfWave ψ h 0 f x‖ < (2 : ℝ) ^ N) ∧
            ∀ t, periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  obtain ⟨ψ, hψ, hcψ, hzψ, heψ⟩ := exists_enlarged_annular_projection hc hz
  obtain ⟨D, hD, hcount⟩ := periodic_projected_amplitude_count hψ.continuous hcψ
  let B := (eLpNorm (𝓕⁻ ψ) 1 volume).toReal + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (𝓕⁻ ψ) 1 volume)]
  have hk : eLpNorm (𝓕⁻ ψ) 1 volume ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (inverse_kernel_norm_lt_top hψ hcψ).ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    linarith
  refine ⟨ψ, B, D, hψ, hcψ, hzψ, heψ, hB, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hNf⟩ := hcount h hh hh1
  refine ⟨N, hN, ?_⟩
  intro p hp hpt f hf hfi hfn
  refine ⟨?_, hNf p hp f hfi hfn, fun t => periodicHalfWave_preproject hcψ heψ hh t f⟩
  exact (periodic_cutoff_norm_bound hcψ hψ hzψ hh hf hfi hp hpt).trans
    (by simpa only [mul_one] using mul_le_mul' hk hfn)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Amplitude ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
public noncomputable def amplitudeTruncation {X : Type*} (a : ℝ) (f : X → ℂ) : X → ℂ :=
  {x | ‖f x‖ < a}.indicator f
public noncomputable def amplitudePiece {X : Type*} (j : ℕ) (f : X → ℂ) : X → ℂ :=
  {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)}.indicator f
theorem measurable_amplitudeTruncation {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (a : ℝ) : Measurable (amplitudeTruncation a f) :=
  hf.indicator (measurableSet_lt hf.norm measurable_const)
theorem measurable_amplitudePiece {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (j : ℕ) : Measurable (amplitudePiece j f) :=
  hf.indicator ((measurableSet_le measurable_const hf.norm).inter
    (measurableSet_lt hf.norm measurable_const))
theorem amplitudeTruncation_succ {X : Type*} (f : X → ℂ) (j : ℕ) :
    amplitudeTruncation ((2 : ℝ) ^ (j + 1)) f =
      amplitudeTruncation ((2 : ℝ) ^ j) f + amplitudePiece j f := by
  funext x
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
  by_cases h₀ : ‖f x‖ < (2 : ℝ) ^ j
  · have h₁ := lt_of_lt_of_le h₀ hpow
    simp [amplitudeTruncation, amplitudePiece, h₀, h₁, not_le.mpr h₀]
  · by_cases h₁ : ‖f x‖ < (2 : ℝ) ^ (j + 1)
    · simp [amplitudeTruncation, amplitudePiece, h₀, h₁, le_of_not_gt h₀]
    · simp [amplitudeTruncation, amplitudePiece, h₀, h₁]
theorem amplitude_decomposition {X : Type*} (f : X → ℂ) (N : ℕ)
    (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    f = amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
  have hsum : amplitudeTruncation ((2 : ℝ) ^ N) f =
      amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih => rw [amplitudeTruncation_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [← hsum]
  funext x
  simp [amplitudeTruncation, hN x]
theorem amplitude_decomposition_logarithmic_count {X : Type*} (f : X → ℂ)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L) (hf : ∀ x, ‖f x‖ ≤ Real.exp (a * L)) :
    ∃ N : ℕ, (N : ℝ) ≤ (a / Real.log 2 + 2) * L ∧
      f = amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
  let N : ℕ := ⌈a * L / Real.log 2⌉₊ + 1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ a * L / Real.log 2 := by positivity
  have hceil := Nat.ceil_lt_add_one hq
  have hlower := Nat.le_ceil (a * L / Real.log 2)
  have hNlower : a * L < (N : ℝ) * Real.log 2 := by
    have hlt : a * L / Real.log 2 < (N : ℝ) := by dsimp [N]; push_cast; linarith
    exact (div_lt_iff₀ hlog).mp hlt
  refine ⟨N, ?_, amplitude_decomposition f N (fun x => (hf x).trans_lt ?_)⟩
  · have hNupper : (N : ℝ) < a * L / Real.log 2 + 2 := by dsimp [N]; push_cast; linarith
    have heq : a * L / Real.log 2 + 2 * L = (a / Real.log 2 + 2) * L := by ring
    rw [← heq]
    linarith
  · calc
      Real.exp (a * L) < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hNlower
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
theorem amplitudeTruncation_one_enorm_le {X : Type*} (f : X → ℂ) (x : X) :
    ‖amplitudeTruncation 1 f x‖ₑ ≤ 1 := by
  by_cases hx : ‖f x‖ < 1
  · rw [amplitudeTruncation, Set.indicator_of_mem (show x ∈ {x | ‖f x‖ < 1} from hx),
      ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.le
  · simp [amplitudeTruncation, hx]
theorem amplitudeTruncation_one_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (amplitudeTruncation 1 f) p μ ≤ 1 := by
  simpa using eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := p)
    (Filter.Eventually.of_forall (amplitudeTruncation_one_enorm_le f))
theorem amplitudePiece_enorm_le {X : Type*} (f : X → ℂ) (j : ℕ) (x : X) :
    ‖amplitudePiece j f x‖ₑ ≤ (2 : ℝ≥0∞) ^ (j + 1) := by
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [amplitudePiece, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hx.2.le
  · simp [amplitudePiece, hx]
theorem amplitudePiece_mixed_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (∫⁻ x, ‖amplitudePiece j f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul _ ((measurable_amplitudePiece hf j).enorm.pow_const _)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [amplitudePiece, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    have ha : (2 : ℝ≥0∞) ^ j ≤ ‖f x‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hx.1
    calc
      _ ≤ ‖f x‖ₑ ^ (p - 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow ha (by linarith)) le_rfl
      _ = ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
        congr 1
        ring
  · simp [amplitudePiece, hx]
theorem amplitudePiece_mixed_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (amplitudePiece j f) 2 μ) ^ (2 : ℝ) ≤
      (eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
  have hp₀ : 0 < p := by linarith
  have htwo : (eLpNorm (amplitudePiece j f) 2 μ) ^ (2 : ℝ) =
      ∫⁻ x, ‖amplitudePiece j f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by simp)
      (measurable_amplitudePiece hf j).aestronglyMeasurable
  have hpow : (eLpNorm f (ENNReal.ofReal p) μ) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using eLpNorm_rpow_eq_lintegral
      (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [htwo, hpow]
  exact amplitudePiece_mixed_integral_le hf j hp
theorem integrable_amplitudePiece {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) (j : ℕ) :
    Integrable (amplitudePiece j f) μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_amplitudePiece hf j).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 1)
    (Filter.Eventually.of_forall (amplitudePiece_enorm_le f j)))
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
theorem integrable_amplitudeTruncation_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) :
    Integrable (amplitudeTruncation 1 f) μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_amplitudeTruncation hf 1).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 1)
    (Filter.Eventually.of_forall (amplitudeTruncation_one_enorm_le f)))
  simp
theorem mixed_product_bound {K X Y A : ℝ≥0∞} {p : ℝ} (hp : 2 ≤ p)
    (hY : Y ≤ K * (2 * A)) :
    Y ^ (p - 2) * (K * X) ^ (2 : ℝ) ≤
      K ^ p * (2 : ℝ≥0∞) ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ)) := by
  calc
    _ ≤ (K * (2 * A)) ^ (p - 2) * (K * X) ^ (2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hY (by linarith)) le_rfl
    _ = (K ^ (p - 2) * K ^ (2 : ℝ)) *
        (2 ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ))) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),
        sub_add_cancel]
      ac_rfl
section Periodic
noncomputable local instance amplitudeCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem projected_amplitudePiece_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (j : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) 2 volume) ^ (2 : ℝ) ≤
    (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
      (eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := integrable_amplitudePiece (μ := volume) hf j
  have htwo := periodic_cutoff_norm_bound hs hφ hz hh
    (measurable_amplitudePiece hf j) hi (p := 2) (by norm_num) (by simp)
  have htop := periodic_cutoff_top_norm_bound hs hφ hz hh
    (measurable_amplitudePiece hf j) hi (amplitudePiece_enorm_le f j)
  have htop' : eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume ≤
      K * (2 * (2 : ℝ≥0∞) ^ j) := by simpa [K, pow_succ, mul_comm] using htop
  calc
    _ ≤ (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume) ^ (p - 2) *
        (K * eLpNorm (amplitudePiece j f) 2 volume) ^ (2 : ℝ) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ ≤ K ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
        (((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (amplitudePiece j f) 2 volume) ^ (2 : ℝ)) :=
      mixed_product_bound hp htop'
    _ ≤ _ := mul_le_mul' le_rfl (amplitudePiece_mixed_norm_le hf j hp)
theorem projected_lowAmplitude_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) 2 volume) ^ (2 : ℝ) ≤
      (eLpNorm (𝓕⁻ φ) 1 volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := integrable_amplitudeTruncation_one (μ := volume) hf
  have ht : eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) ⊤ volume ≤ K := by
    simpa only [mul_one] using periodic_cutoff_top_norm_bound hs hφ hz hh
      (measurable_amplitudeTruncation hf 1) hi (amplitudeTruncation_one_enorm_le f)
  have htwo : eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) 2 volume ≤ K := by
    have hb := periodic_cutoff_norm_bound hs hφ hz hh
      (measurable_amplitudeTruncation hf 1) hi (p := 2) (by norm_num) (by simp)
    calc
      _ ≤ K * eLpNorm (amplitudeTruncation 1 f) 2 volume := hb
      _ ≤ K * 1 := mul_le_mul' le_rfl (amplitudeTruncation_one_norm_le (μ := volume) hf 2)
      _ = K := mul_one K
  calc
    _ ≤ K ^ (p - 2) * K ^ (2 : ℝ) := mul_le_mul'
      (ENNReal.rpow_le_rpow ht (by linarith)) (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]
end Periodic
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorAssembly ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform
noncomputable local instance assemblyCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance assemblyCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance assemblyCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodicHalfWave_finset_symbol_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave (∑ i ∈ s, φ i) h T f = ∑ i ∈ s, periodicHalfWave (φ i) h T f := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i hi => summable_periodicHalfWave (hs i hi) hh T f x)
  simpa only [periodicHalfWave, periodicSymbol, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_mul] using ht
theorem mFourierCoeff_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ i ∈ s, f i) k =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (f i) k := by
  simp only [UnitAddTorus.mFourierCoeff, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => integrable_mFourier_mul (hf i hi) (-k))
theorem periodicHalfWave_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : ι → UnitAddTorus (Fin n) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    periodicHalfWave φ h T (∑ i ∈ s, f i) = ∑ i ∈ s, periodicHalfWave φ h T (f i) := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i (_ : i ∈ s) => summable_periodicHalfWave hs hh T (f i) x)
  simpa only [periodicHalfWave, mFourierCoeff_finset_input_sum s f hf,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] using ht
theorem periodicHalfWave_add_input {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    periodicHalfWave φ h T (f + g) = periodicHalfWave φ h T f + periodicHalfWave φ h T g := by
  have hc (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
    simp only [UnitAddTorus.mFourierCoeff, Pi.add_apply, smul_eq_mul, mul_add]
    exact integral_add (integrable_mFourier_mul hf (-k)) (integrable_mFourier_mul hg (-k))
  funext x
  simp only [periodicHalfWave, hc, mul_add, add_mul, Pi.add_apply]
  exact (summable_periodicHalfWave hs hh T f x).tsum_add (summable_periodicHalfWave hs hh T g x)
theorem periodicHalfWave_amplitude_decomposition {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    periodicHalfWave φ h T f = periodicHalfWave φ h T (amplitudeTruncation 1 f) +
      ∑ j ∈ Finset.range N, periodicHalfWave φ h T (amplitudePiece j f) := by
  have hsum : Integrable (∑ j ∈ Finset.range N, amplitudePiece j f) := by
    have heq : (∑ j ∈ Finset.range N, amplitudePiece j f) =
        fun x => ∑ j ∈ Finset.range N, amplitudePiece j f x := funext fun _ => Finset.sum_apply _ _ _
    exact heq ▸ integrable_finsetSum (Finset.range N)
      (fun j _ => integrable_amplitudePiece (μ := volume) hf j)
  calc
    _ = periodicHalfWave φ h T (amplitudeTruncation 1 f +
        ∑ j ∈ Finset.range N, amplitudePiece j f) :=
      congrArg (periodicHalfWave φ h T) (amplitude_decomposition f N hN)
    _ = _ := by
      rw [periodicHalfWave_add_input hs hh T (integrable_amplitudeTruncation_one hf) hsum,
        periodicHalfWave_finset_input_sum _ hs hh T _ (fun j _ => integrable_amplitudePiece hf j)]
theorem periodic_amplitude_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤ D)
    (hhi : ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) p μ ≤
      (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) =
      (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) +
      ∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) := by
    funext q
    rw [periodicHalfWave_amplitude_decomposition hs hh q.1 hf N hN]
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    _ ≤ eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
          periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) p μ +
        eLpNorm (∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
          periodicHalfWave φ h q.1 (amplitudePiece j f) q.2)) p μ :=
      eLpNorm_add_le (measurable_periodicHalfWave_spacetime φ h (amplitudeTruncation 1 f)).aestronglyMeasurable
        (Finset.aestronglyMeasurable_sum _ fun j _ => (measurable_periodicHalfWave_spacetime φ h (amplitudePiece j f)).aestronglyMeasurable) hp
    _ ≤ D + ∑ _j ∈ Finset.range N, D := add_le_add hlo
      ((eLpNorm_sum_le (fun j _ => (measurable_periodicHalfWave_spacetime φ h (amplitudePiece j f)).aestronglyMeasurable) hp).trans
        (Finset.sum_le_sum (fun j hj => hhi j (Finset.mem_range.mp hj))))
    _ = _ := by simp [nsmul_eq_mul, add_mul, add_comm]
theorem periodic_sector_amplitude_norm_bound {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : ∀ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤ D)
    (hhi : ∀ i ∈ s, ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudePiece j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) p μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) =
      ∑ i ∈ s, (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave (φ i) h q.1 f q.2) := by
    funext q
    rw [periodicHalfWave_finset_symbol_sum s φ hs hh]
    simp only [Finset.sum_apply]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave (φ i) h q.1 f q.2) p μ :=
      eLpNorm_sum_le (fun i _ => (measurable_periodicHalfWave_spacetime (φ i) h f).aestronglyMeasurable) hp
    _ ≤ ∑ _i ∈ s, (N + 1 : ℝ≥0∞) * D := Finset.sum_le_sum fun i hi =>
      periodic_amplitude_norm_bound (hs i hi) hh hf N hN hp (hlo i hi) (hhi i hi)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]
theorem combined_logarithmic_loss {n : ℕ} (hn : 1 ≤ n) (L : ℝ≥0∞) :
    L ^ (((n : ℝ) - 1) / 2) * L ^ (1 : ℝ) * L ^ (3 * ((n : ℝ) + 3) / 2) =
      L ^ (2 * (n : ℝ) + 5) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),
    ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
  congr 1
  ring
theorem periodic_logarithmic_bound_of_piece_bounds {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (s : Finset ι) (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : ∀ i ∈ s, HasCompactSupport (φ i)) {h : ℝ} (hh : 0 < h)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p L C₀ C₁ C₂ F : ℝ≥0∞} (hp : 1 ≤ p)
    (hsectors : (s.card : ℝ≥0∞) ≤ C₁ * L ^ (((n : ℝ) - 1) / 2))
    (hlevels : (N + 1 : ℝ≥0∞) ≤ C₂ * L)
    (hlo : ∀ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤
        C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F)
    (hhi : ∀ i ∈ s, ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudePiece j f) q.2) p μ ≤
        C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) p μ ≤
      (C₁ * C₂ * C₀) * L ^ (2 * (n : ℝ) + 5) * F := by
  calc
    _ ≤ (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) *
        (C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F) :=
      periodic_sector_amplitude_norm_bound s φ hs hh hf N hN hp hlo hhi
    _ ≤ (C₁ * L ^ (((n : ℝ) - 1) / 2)) * (C₂ * L) *
        (C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F) :=
      mul_le_mul' (mul_le_mul' hsectors hlevels) le_rfl
    _ = (C₁ * C₂ * C₀) *
        (L ^ (((n : ℝ) - 1) / 2) * L ^ (1 : ℝ) * L ^ (3 * ((n : ℝ) + 3) / 2)) * F := by
      rw [ENNReal.rpow_one]
      ac_rfl
    _ = _ := by rw [combined_logarithmic_loss hn]
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.RestrictedSector ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
noncomputable local instance restrictedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance restrictedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance restrictedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem ennreal_le_root_mul_of_rpow_le {A R B : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : A ^ p ≤ R * B ^ p) : A ≤ R ^ (1 / p) * B := by
  have hh := ENNReal.rpow_le_rpow h (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using hh
theorem restricted_sector_amplitude_bounds {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) {R : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hr : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (periodicHalfWave φ h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (periodicHalfWave φ h 0 g) 2 volume) ^ (2 : ℝ))) :
    let D := (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
      max 1 (eLpNorm f (.ofReal p) volume)
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) (.ofReal p) μ ≤ D ∧
    ∀ j, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) (.ofReal p) μ ≤ D := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have h2 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (p - 2) := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (show 0 ≤ p - 2 by linarith)
  constructor
  · have hl := (hr _ (measurable_amplitudeTruncation hf 1)
      (integrable_amplitudeTruncation_one hf)).trans
      (mul_le_mul' le_rfl (projected_lowAmplitude_mixed_norm_le hs hφ hz hh hf hp))
    have hl' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) * 1 ^ p := by
      simpa only [ENNReal.one_rpow, mul_one] using hl.trans
        (show R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p ≤
            R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) from
          le_mul_of_one_le_right' h2)
    exact (ennreal_le_root_mul_of_rpow_le hp0 hl').trans
      (mul_le_mul' le_rfl (le_max_left _ _))
  · intro j
    have hj := (hr _ (measurable_amplitudePiece hf j) (integrable_amplitudePiece hf j)).trans
      (mul_le_mul' le_rfl (projected_amplitudePiece_mixed_norm_le hs hφ hz hh hf j hp))
    have hj' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) *
          (eLpNorm f (.ofReal p) volume) ^ p := by
      simpa only [mul_assoc] using hj
    exact (ennreal_le_root_mul_of_rpow_le hp0 hj').trans
      (mul_le_mul' le_rfl (le_max_right _ _))
theorem periodic_bound_of_restricted_sectors {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    (hφ : ∀ i ∈ s, ContDiff ℝ ∞ (φ i))
    (hz : ∀ i ∈ s, (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {p : ℝ} (hp : 2 ≤ p) {R K : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hK : ∀ i ∈ s, eLpNorm (𝓕⁻ (φ i)) 1 volume ≤ K)
    (hr : ∀ i ∈ s, ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave (φ i) h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (periodicHalfWave (φ i) h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (periodicHalfWave (φ i) h 0 g) 2 volume) ^ (2 : ℝ))) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) (.ofReal p) μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) *
        ((R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume)) := by
  have hp0 : 0 < p := by linarith
  have hpc : (1 : ℝ≥0∞) ≤ .ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hm (i : ι) (hi : i ∈ s) :
      (R * (eLpNorm (𝓕⁻ (φ i)) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) ≤
      (R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) := by
    exact mul_le_mul' (ENNReal.rpow_le_rpow
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hK i hi) hp0.le)) le_rfl)
      (one_div_nonneg.mpr hp0.le)) le_rfl
  apply periodic_sector_amplitude_norm_bound s φ hs hh hf N hN hpc
  · intro i hi
    exact (restricted_sector_amplitude_bounds (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).1.trans (hm i hi)
  · intro i hi j _
    exact ((restricted_sector_amplitude_bounds (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).2 j).trans (hm i hi)
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.PDE.Concentration.SectorNormBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
open scoped ENNReal
local instance sectorNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodic_sector_norm_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ),
      (∀ k ∉ s, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency k) = 0) →
      (∀ k ∈ s, h • orientedPeriodicFrequency R k ∈ K) →
      (∀ k ∈ s, Real.sqrt (packetLogScale D h) *
        ‖gaussianVelocity (h • orientedPeriodicFrequency R k)‖ ≤ A) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
      ∀ _ : SectorPolynomialSolution R h (packetLogScale D h) s φ f,
      let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h q.1 f q.2)
        (.ofReal p) (OAI.Analysis.Fourier.WavePackets.periodicSpacetimeMeasure (n + 2)) ^ p ≤
        ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
          (eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) ⊤ volume ^ (p - 2) *
            eLpNorm (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h 0 f) 2 volume ^ (2 : ℝ)) := by
  obtain ⟨C, D, h₀, hC, hD, hh₀, hh₀1, hmain⟩ :=
    periodic_projected_sector_mixed_bound hK hpos hcap A hA
  refine ⟨C, D, h₀, hC, hD, hh₀, hh₀1, ?_⟩
  intro R h hh hsmall s φ hoff hf hs f S
  dsimp only
  have hp : 2 ≤ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hq : 1 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  have hlog : 0 ≤ 1 + Real.log h⁻¹ := by
    have hl := Real.log_nonneg ((one_le_inv₀ hh).mpr (hsmall.trans hh₀1))
    linarith
  exact periodic_mixed_bound_ennreal s φ h hoff f hp
    (mul_nonneg hC.le (Real.rpow_nonneg hlog _))
    (hmain R h hh hsmall s φ hoff hf hs f S)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorFromPDE ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ENNReal
local instance sectorFromPDECircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorFromPDECircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorFromPDECircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def PositivePacketSolvability (n : ℕ) : Prop :=
  ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h L : ℝ),
    0 < h → 1 ≤ L → h * L ≤ 1 / 4 →
    ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : Space (n + 2) → ℂ),
      (∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
        Nonempty (OAI.Analysis.PDE.Concentration.SectorPolynomialSolution R h L s φ f)
theorem periodic_sector_bound_of_packet_solvability {n : ℕ}
    (hsolve : PositivePacketSolvability n) {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hKpos : ∀ η ∈ K, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)
    (hKvel : ∀ η ∈ K, ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∀ (R : Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)) (φ : Space (n + 2) → ℂ),
          HasCompactSupport φ →
          (∀ ξ ∈ tsupport φ, (OAI.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R ξ) ∈ K) →
          (∀ ξ ∈ tsupport φ, Real.sqrt (OAI.Analysis.PDE.Concentration.packetLogScale D h) *
            ‖OAI.Analysis.PDE.Concentration.gaussianVelocity ((OAI.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R ξ))‖ ≤ A) →
          ∀ g : UnitAddTorus (Fin (n + 2)) → ℂ,
            let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
            eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 g q.2)
              (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ^ p ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
              (eLpNorm (periodicHalfWave φ h 0 g) ⊤ volume ^ (p - 2) *
                eLpNorm (periodicHalfWave φ h 0 g) 2 volume ^ (2 : ℝ)) := by
  obtain ⟨C, D, hs, hC, hD, hhs, hhs1, hsector⟩ :=
    OAI.Analysis.PDE.Concentration.periodic_sector_norm_bound hK hKpos hKvel A hA
  obtain ⟨hg, hhg, hhg1, hgeom⟩ := exists_small_packetLogScale D
  refine ⟨C, D, min hs hg, hC, hD, lt_min hhs hhg,
    (min_le_left _ _).trans hhs1, ?_⟩
  intro h hh hsmall R φ hc hin hvel g
  dsimp only
  obtain ⟨s, hsamp, hoff⟩ := exists_spectral_index_set hc hh
  have hf (k : Fin (n + 2) → ℤ) (hk : k ∈ s) :
      h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency (packetFrame R) k ∈ K := by
    rw [scaled_orientedPeriodicFrequency_packetFrame]
    exact hin _ (subset_tsupport φ (hsamp k hk))
  have hv (k : Fin (n + 2) → ℤ) (hk : k ∈ s) :
      Real.sqrt (OAI.Analysis.PDE.Concentration.packetLogScale D h) *
        ‖OAI.Analysis.PDE.Concentration.gaussianVelocity (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency (packetFrame R) k)‖ ≤ A := by
    rw [scaled_orientedPeriodicFrequency_packetFrame]
    exact hvel _ (subset_tsupport φ (hsamp k hk))
  have hh1 : h ≤ 1 := (hsmall.trans (min_le_left _ _)).trans hhs1
  obtain ⟨S⟩ := hsolve (packetFrame R) h (OAI.Analysis.PDE.Concentration.packetLogScale D h) hh
    (one_le_packetLogScale hD hh hh1) (hgeom h hh (hsmall.trans (min_le_right _ _)))
    s φ (fun k hk => hKpos _ (hf k hk)) g
  exact hsector (packetFrame R) h hh (hsmall.trans (min_le_left _ _)) s φ hoff hf hv g S
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.NormalizedCritical ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ENNReal ContDiff
local instance normalizedCriticalCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance normalizedCriticalCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance normalizedCriticalCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem normalized_periodic_critical_of_packet_solvability {n : ℕ}
    (hsolve : PositivePacketSolvability n) {φ : Space (n + 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ, Measurable f → Integrable f →
          let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
          eLpNorm f (.ofReal p) volume ≤ 1 →
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
            (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ≤
              ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5)) := by
  let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
  have hp : 2 ≤ p := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hh : 1 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr (by linarith)
    dsimp [p]
    linarith
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨Cc, Ck, γ₀, K, hCc, hCk, hγ₀, hK, hKpos, hKvel, hpartition⟩ :=
    uniform_angular_partition hφ hc hz
  let A : ℝ := 4 * (n + 1 : ℕ) * γ₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨Cs, D, hs, hCs, hD, hhs, hhs1, hsector⟩ :=
    periodic_sector_bound_of_packet_solvability hsolve hK hKpos hKvel hA
  obtain ⟨ψ, B, Da, hψ, hcψ, hzψ, heψ, hB, hDa, hpre⟩ := uniform_preprojection hc hz
  let Craw : ℝ := Cc * (γ₀⁻¹) ^ (n + 1) * D ^ (((n + 1 : ℕ) : ℝ) / 2) * Da *
    (Cs * Ck ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B
  have hCraw : 0 ≤ Craw := by dsimp [Craw]; positivity
  refine ⟨Craw + 1, hs, by linarith, hhs, hhs1, ?_⟩
  intro h hh hsmall f hf hfi
  dsimp only
  intro hfn
  change eLpNorm f (.ofReal p) volume ≤ 1 at hfn
  change eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
    (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ≤ _
  have hh1 : h ≤ 1 := hsmall.trans hhs1
  let L := OAI.Analysis.PDE.Concentration.packetLogScale D h
  let γ := logarithmicSectorWidth γ₀ L
  have hL1 : 1 ≤ L := one_le_packetLogScale hD hh hh1
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hγ := logarithmicSectorWidth_bounds hγ₀ hL1
  obtain ⟨I, hI, χ, R, hcard, hsum, hχ⟩ := hpartition γ hγ.1 hγ.2
  let : Fintype I := hI
  obtain ⟨N, hN, hNF⟩ := hpre h hh hh1
  obtain ⟨hFp, hFamp, hFpre⟩ := hNF (.ofReal p) hpe ENNReal.ofReal_ne_top f hf hfi hfn
  let F := periodicHalfWave ψ h 0 f
  have hF : Measurable F := by
    unfold F periodicHalfWave
    apply Measurable.tsum
    intro k
    exact (continuous_const.mul (UnitAddTorus.mFourier k).continuous).measurable
  have hχzero (i : I) : (0 : Space (n + 2)) ∉ tsupport (χ i) :=
    fun h0 => hz ((hχ i).2.2.1 h0)
  have hmix (i : I) (g : UnitAddTorus (Fin (n + 2)) → ℂ) :
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave (χ i) h q.1 g q.2)
        (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ^ p ≤
      ENNReal.ofReal (Cs * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
        (eLpNorm (periodicHalfWave (χ i) h 0 g) ⊤ volume ^ (p - 2) *
          eLpNorm (periodicHalfWave (χ i) h 0 g) 2 volume ^ (2 : ℝ)) := by
    refine hsector h hh hsmall (R i) (χ i) (hχ i).2.1
      (fun ξ hξ => ((hχ i).2.2.2.2 ξ hξ).1) ?_ g
    intro ξ hξ
    have hv := ((hχ i).2.2.2.2 ξ hξ).2
    change Real.sqrt L * ‖OAI.Analysis.PDE.Concentration.gaussianVelocity ((OAI.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R i ξ))‖ ≤ A
    apply (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg L)).trans
    have hcancel := logarithmicSectorWidth_cancel (γ₀ := γ₀) hL
    change Real.sqrt L * γ = γ₀ at hcancel
    calc
      Real.sqrt L * (4 * ↑(n + 1) * γ) = (4 * ↑(n + 1)) * (Real.sqrt L * γ) := by ring
      _ = A := by rw [hcancel]
      _ ≤ A := le_rfl
  have hout := periodic_bound_of_restricted_sectors Finset.univ χ
    (fun i _ => (hχ i).2.1) (fun i _ => (hχ i).1) (fun i _ => hχzero i)
    hh hF N hFamp hp (fun i _ => (hχ i).2.2.2.1)
    (fun i _ g _ _ => hmix i g)
  have hsum' : (∑ i ∈ Finset.univ, χ i) = φ := by
    funext ξ
    simpa only [Finset.sum_apply] using congrFun hsum ξ
  rw [hsum'] at hout
  have houtput : (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 F q.2) =
      (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2) := by
    funext q
    exact congrFun (hFpre q.1) q.2
  rw [houtput] at hout
  have hcardE : ((Finset.univ : Finset I).card : ℝ≥0∞) ≤ ENNReal.ofReal (Cc * (γ⁻¹) ^ (n + 1)) := by
    simpa only [Finset.card_univ, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hNE : (N + 1 : ℝ≥0∞) ≤ ENNReal.ofReal (Da * (1 + Real.log h⁻¹)) := by
    simpa only [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hN
  have hFE : max 1 (eLpNorm F (.ofReal p) volume) ≤ ENNReal.ofReal B := by
    apply max_le _ hFp
    simpa using ENNReal.ofReal_le_ofReal hB
  apply hout.trans
  apply le_trans (mul_le_mul' (mul_le_mul' hcardE hNE) (mul_le_mul' le_rfl hFE))
  have hlog : 0 < 1 + Real.log h⁻¹ := by
    have := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
    linarith
  have hfactors := assembled_log_factor (n + 1) hCc.le hDa.le hCs.le hCk
    (zero_le_one.trans hB) (zero_lt_one.trans_le hD) hγ₀ hp hlog
  have hexp : 2 * (n + 1) + 7 = 2 * (n + 2) + 5 := by omega
  have halpha : 3 * (((n + 1 : ℕ) : ℝ) + 4) / 2 = 3 * ((n : ℝ) + 5) / 2 := by push_cast; ring
  simp only [halpha, hexp] at hfactors
  change ENNReal.ofReal (Cc * (logarithmicSectorWidth γ₀ (D * (1 + Real.log h⁻¹)))⁻¹ ^ (n + 1)) *
    ENNReal.ofReal (Da * (1 + Real.log h⁻¹)) * _ ≤ _
  rw [hfactors]
  apply ENNReal.ofReal_le_ofReal
  change Craw * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5) ≤ _
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlog.le _)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AllScales ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
local instance allScalesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance allScalesCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance allScalesCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodicSpacetimeMeasure_univ (n : ℕ) : periodicSpacetimeMeasure n Set.univ = 1 := by
  norm_num [periodicSpacetimeMeasure, Measure.prod_apply, Real.volume_Icc]
theorem normalized_periodic_all_scales_of_packet_solvability {n : ℕ}
    (hsolve : PositivePacketSolvability n) {φ : Space (n + 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ, Measurable f → Integrable f →
        eLpNorm f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) volume ≤ 1 →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
          (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) (periodicSpacetimeMeasure (n + 2)) ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5)) := by
  obtain ⟨Cs, h₀, hCs, hh₀, hh₀1, hsmall⟩ :=
    normalized_periodic_critical_of_packet_solvability hsolve hφ hc hz
  obtain ⟨Cb, hCb, hlarge⟩ := periodic_coarse_bernstein_normalized hφ.continuous hc
  let B := Cb * (h₀⁻¹) ^ (n + 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨Cs + B, by linarith, ?_⟩
  intro h hh hh1 f hf hfi hfn
  have hlog : 1 ≤ 1 + Real.log h⁻¹ := by
    have := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
    linarith
  have hpow : 1 ≤ (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5) := one_le_pow₀ hlog
  by_cases hhs : h ≤ h₀
  · have hp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2) = 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
      push_cast
      ring
    rw [hp] at hfn ⊢
    exact (hsmall h hh hhs f hf hfi hfn).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · have hp : (1 : ℝ≥0∞) ≤ .ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2)) := by
      simpa using ENNReal.ofReal_le_ofReal (one_le_criticalExponent (n := n + 2) (by omega))
    have hpoint (q : ℝ × UnitAddTorus (Fin (n + 2))) :
        ‖periodicHalfWave φ h q.1 f q.2‖ ≤ B := by
      apply (hlarge h hh hh1 _ hp f hfi hfn q.1 q.2).trans
      apply mul_le_mul_of_nonneg_left _ hCb.le
      exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hh hh₀).mpr (le_of_not_ge hhs)) _
    have hout := eLpNorm_le_of_ae_bound
      (p := ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2)))
      (μ := periodicSpacetimeMeasure (n + 2))
      (Filter.Eventually.of_forall hpoint)
    rw [periodicSpacetimeMeasure_univ, ENNReal.one_rpow, one_mul] at hout
    apply hout.trans (ENNReal.ofReal_le_ofReal _)
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
theorem periodic_critical_of_packet_solvability {n : ℕ}
    (hsolve : PositivePacketSolvability n) {φ : Space (n + 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ, Measurable f →
        MemLp f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
          (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) (periodicSpacetimeMeasure (n + 2)) ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5)) *
              eLpNorm f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) volume := by
  obtain ⟨C, hC, hbound⟩ := normalized_periodic_all_scales_of_packet_solvability hsolve hφ hc hz
  refine ⟨C, hC, ?_⟩
  intro h hh hh1 f hf hfp
  have hp : (1 : ℝ≥0∞) ≤ .ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2)) := by
    simpa using ENNReal.ofReal_le_ofReal (one_le_criticalExponent (n := n + 2) (by omega))
  exact periodic_bound_of_normalized φ h _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hp))
    (hbound h hh hh1) f hf (hfp.integrable hp) hfp
theorem periodicLogarithmicRefinement_of_packet_solvability
    (hsolve : ∀ n : ℕ, PositivePacketSolvability n) : PeriodicLogarithmicRefinement := by
  intro N hN φ hφ hc hz
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  simpa only [one_div] using periodic_critical_of_packet_solvability (hsolve n) hφ hc hz
theorem logarithmicRefinement_of_packet_solvability
    (hsolve : ∀ n : ℕ, PositivePacketSolvability n) : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement :=
  logarithmicRefinement_of_periodic (periodicLogarithmicRefinement_of_packet_solvability hsolve)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.QuaternionPadding ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology
public def dropFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 where
  toFun x := WithLp.toLp 2 (fun i => x (i.1, i.2.castSucc))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
public def dropFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 :=
  (dropFourthLinear m).toContinuousLinearMap
public def insertFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun x := WithLp.toLp 2 (fun i => Fin.lastCases 0 (fun a => x (i.1, a)) i.2)
  map_add' x y := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b) + y (i, b)) a =
      Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a +
        Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => y (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c x := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => c * x (i, b)) a =
      c * Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]
public def insertFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (insertFourthLinear m).toContinuousLinearMap
@[simp] theorem dropFourth_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) (a : Fin 3) :
    dropFourth m x (i, a) = x (i, a.castSucc) := rfl
@[simp] theorem insertFourth_castSucc (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) (a : Fin 3) :
    insertFourth m x (i, a.castSucc) = x (i, a) := by
  change Fin.lastCases 0 (fun a => x (i, a)) a.castSucc = x (i, a)
  exact Fin.lastCases_castSucc a
@[simp] theorem insertFourth_last (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) :
    insertFourth m x (i, Fin.last 3) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) 0 (fun a => x (i, a)) (Fin.last 3) = 0
  exact Fin.lastCases_last
@[simp] theorem dropFourth_insertFourth (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    dropFourth m (insertFourth m x) = x := by ext ⟨i, a⟩; simp
@[simp] theorem dropFourth_coordinate_castSucc (m : ℕ) (i : Fin m) (a : Fin 3) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a.castSucc)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a) := by
  ext ⟨j, b⟩
  simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
@[simp] theorem dropFourth_coordinate_last (m : ℕ) (i : Fin m) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, Fin.last 3)) = 0 := by
  ext ⟨j, b⟩
  simp only [dropFourth_apply, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply, Prod.mk.injEq,
    Fin.castSucc_ne_last, and_false, ite_false, PiLp.zero_apply]
@[simp] theorem fourSlots_castSucc (a : Fin 3) : OAI.Analysis.Calculus.Quaternion.fourSlots a.castSucc = OAI.Analysis.Calculus.Quaternion.threeSlots a := by
  fin_cases a <;> rfl
theorem quaternionHessian_dropFourth {m : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => f (dropFourth m y)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f (dropFourth m x) := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    OAI.Analysis.PDE.Green.second_fderiv_comp_linear (dropFourth m) hf]
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_smul, add_zero,
    dropFourth_coordinate_castSucc, fourSlots_castSucc]
theorem quaternionHessian_dropFourth_at {m : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4} (hf : ContDiffAt ℝ 2 f (dropFourth m x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => f (dropFourth m y)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f (dropFourth m x) := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have heq' := heq.comp_tendsto (dropFourth m).continuous.continuousAt
  change (fun y => g (dropFourth m y)) =ᶠ[𝓝 x] (fun y => f (dropFourth m y)) at heq'
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots heq', quaternionHessian_dropFourth hg,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots heq]
theorem quaternionHessian_insertFourth_of_independent {m : ℕ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} (hu : ContDiff ℝ 2 u)
    (hind : ∀ x, u x = u (insertFourth m (dropFourth m x))) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun z => u (insertFourth m z)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (insertFourth m y) := by
  have hf : ContDiff ℝ 2 (fun z => u (insertFourth m z)) := hu.comp (insertFourth m).contDiff
  have hfun : (fun x => u (insertFourth m (dropFourth m x))) = u :=
    funext (fun x => (hind x).symm)
  have he := quaternionHessian_dropFourth hf (insertFourth m y)
  simp only [dropFourth_insertFourth] at he
  rw [hfun] at he
  exact he.symm
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PaddingLattice ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration
public def fourthCoordinatesLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x (i, Fin.last 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def fourthCoordinates (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] (Fin m → ℝ) :=
  (fourthCoordinatesLinear m).toContinuousLinearMap
public def fourthInjectionLinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun d := WithLp.toLp 2 (fun i => Fin.lastCases (d i.1) (fun _ => 0) i.2)
  map_add' d e := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (d i + e i) (fun _ => 0) a =
      Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a +
        Fin.lastCases (motive := fun _ => ℝ) (e i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c d := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (c * d i) (fun _ => 0) a =
      c * Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]
public def fourthInjection (m : ℕ) : (Fin m → ℝ) →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (fourthInjectionLinear m).toContinuousLinearMap
@[simp] theorem fourthCoordinates_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) :
    fourthCoordinates m x i = x (i, Fin.last 3) := rfl
@[simp] theorem fourthInjection_last (m : ℕ) (d : Fin m → ℝ) (i : Fin m) :
    fourthInjection m d (i, Fin.last 3) = d i := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) (Fin.last 3) = d i
  exact Fin.lastCases_last
@[simp] theorem fourthInjection_castSucc (m : ℕ) (d : Fin m → ℝ) (i : Fin m) (a : Fin 3) :
    fourthInjection m d (i, a.castSucc) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a.castSucc = 0
  exact Fin.lastCases_castSucc a
@[simp] theorem dropFourth_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    dropFourth m (fourthInjection m d) = 0 := by ext ⟨i,a⟩; simp
@[simp] theorem fourthCoordinates_insertFourth (m : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    fourthCoordinates m (insertFourth m y) = 0 := by
  ext i
  exact insertFourth_last m y i
@[simp] theorem fourthCoordinates_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    fourthCoordinates m (fourthInjection m d) = d := by
  ext i
  exact fourthInjection_last m d i
theorem insertFourth_dropFourth_add (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    insertFourth m (dropFourth m x) + fourthInjection m (fourthCoordinates m x) = x := by
  ext ⟨i,a⟩
  refine Fin.lastCases ?_ (fun a => ?_) a <;>
    simp only [PiLp.add_apply, insertFourth_last, fourthInjection_last,
      fourthCoordinates_apply, zero_add, insertFourth_castSucc, fourthInjection_castSucc,
      dropFourth_apply, add_zero]
public def fourthSplit (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 × (Fin m → ℝ) where
  toFun x := (dropFourth m x, fourthCoordinates m x)
  invFun p := insertFourth m p.1 + fourthInjection m p.2
  left_inv := insertFourth_dropFourth_add m
  right_inv p := by
    apply Prod.ext
    · simp only [map_add, dropFourth_insertFourth, dropFourth_fourthInjection, add_zero]
    · simp only [map_add, fourthCoordinates_insertFourth, fourthCoordinates_fourthInjection, zero_add]
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := (dropFourth m).continuous.prodMk (fourthCoordinates m).continuous
  continuous_invFun := ((insertFourth m).continuous.comp continuous_fst).add
    ((fourthInjection m).continuous.comp continuous_snd)
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def paddedLatticeSplit (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] (P × (Fin m → ℝ)) × V :=
  (fourthSplit m).trans ((e.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ P V (Fin m → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ P).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ V (Fin m → ℝ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ P (Fin m → ℝ) V).symm)))
theorem paddedLatticeSplit_apply (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    paddedLatticeSplit e x = (((e (dropFourth m x)).1, fourthCoordinates m x),
      (e (dropFourth m x)).2) := rfl
theorem paddedLatticeSplit_symm (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (p : P) (d : Fin m → ℝ) (v : V) :
    (paddedLatticeSplit e).symm ((p,d),v) =
      insertFourth m (e.symm (p,v)) + fourthInjection m d := rfl
public def paddedLatticeBasis (b : Basis ι ℝ P) : Basis (ι ⊕ Fin m) ℝ (P × (Fin m → ℝ)) :=
  b.prod (Pi.basisFun ℝ (Fin m))
omit [Fintype ι] in
theorem latticePeriodic_dropFourth {W : Type*} (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (b : Basis ι ℝ P) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
      (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 => f (dropFourth m x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  rcases i with i | i
  · have hper := hf (dropFourth m x) ⟨b i, Submodule.subset_span (mem_range_self i)⟩
    have he : e.symm ((e (dropFourth m x)).1 + b i, (e (dropFourth m x)).2) =
        dropFourth m x + e.symm (b i, 0) := by
      apply e.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_add]
      apply Prod.ext <;> simp
    rw [he] at hper
    simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_insertFourth,
      dropFourth_fourthInjection, add_zero] using hper
  · simp only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_fourthInjection, add_zero, Prod.mk_zero_zero, map_zero]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.DummyIndependence ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
theorem latticePeriodic_translate {E P V W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (c : E) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (c + x)) := by
  intro x l
  have he : c + e.symm ((e x).1 + (l : P), (e x).2) =
      e.symm ((e (c + x)).1 + (l : P), (e (c + x)).2) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    apply Prod.ext <;> simp [add_assoc]
  simpa only [he] using hf (c + x) l
theorem dirichlet_translation_invariance {m : ℕ} (hm : 1 ≤ m)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r B F u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B)
    (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hupos : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x) = F x)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (c : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)
    (hrc : ∀ x, r (c + x) = r x) (hBc : ∀ x, B (c + x) = B x)
    (hFc : ∀ x, F (c + x) = F x) :
    ∀ x, r x ≤ 0 → u (c + x) = u x := by
  let v := fun x => B x + u x
  have hv : ContDiff ℝ 2 v := hB.add hu
  have hvc : ContDiff ℝ 2 (fun x => v (c + x)) := hv.comp (contDiff_const.add contDiff_id)
  have hpv : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b v := hBper.add huper
  have hpositive : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x)).PosDef := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation]
    exact hupos _ (by simpa only [hrc] using hx)
  have hdet : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x) =
        OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation, heq _ (by simpa only [hrc] using hx), heq _ hx, hFc]
  have hbd : ∀ x, r x = 0 → v (c + x) = v x := by
    intro x hx
    simp only [v, hBc, hzero x hx, hzero (c + x) (by simpa only [hrc] using hx)]
  have huniq := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice hm e b hC
    hvc.contDiffOn hv.contDiffOn hr hvc.continuous.continuousOn hv.continuous.continuousOn
    hbounded hrper (latticePeriodic_translate e b hpv c) hpv hrpos hpositive hupos hdet hbd
  intro x hx
  have he := huniq x hx
  simpa only [v, hBc, add_right_inj] using he
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PeriodicDirichlet ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
public structure PeriodicQuaternionicData {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  dimension : 1 ≤ m
  defining : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  background : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  density : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  transverse : Set V
  compact : IsCompact transverse
  bounded : ∀ x, defining x ≤ 0 → (e x).2 ∈ transverse
  defining_smooth : ContDiff ℝ ∞ defining
  background_smooth : ContDiff ℝ ∞ background
  density_smooth : ContDiff ℝ ∞ density
  defining_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b defining
  background_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b background
  density_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b density
  regular : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0
  defining_positive : ∀ x, defining x ≤ 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots defining x)).PosDef
  background_nonnegative : ∀ x, defining x ≤ 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x)).PosSemidef
  background_degenerate : ∀ x, defining x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x) = 0
  density_positive : ∀ x, defining x ≤ 0 → 0 < density x
public structure PeriodicQuaternionicSolution {m s : ℕ} {slots : Fin s → Quaternion ℝ}
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData slots e b) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  smooth : ContDiff ℝ ∞ u
  periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u
  boundary : ∀ x, D.defining x = 0 → u x = 0
  admissible : ∀ x, D.defining x < 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x)).PosDef
  equation : ∀ x, D.defining x < 0 →
    OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x) = D.density x
public def FourSlotDirichletExistence : Prop :=
  ∀ (m : ℕ) (P V ι : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b), Nonempty (PeriodicQuaternionicSolution D)
theorem PeriodicQuaternionicSolution.nonpositive {m : ℕ}
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b} (S : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 → S.u x ≤ 0 := by
  have hc := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_comparison_continuous_lattice D.dimension e b D.compact
    ((D.background_smooth.add S.smooth).of_le (by norm_cast)).contDiffOn
    (D.background_smooth.of_le (by norm_cast)).contDiffOn (D.defining_smooth.of_le (by norm_cast))
    (D.background_smooth.continuous.add S.smooth.continuous).continuousOn
    D.background_smooth.continuous.continuousOn D.bounded D.defining_periodic
    (D.background_periodic.add S.periodic) D.background_periodic
    (fun x hx => D.defining_positive x hx.le) S.admissible
    (fun x hx => by rw [S.equation x hx, D.background_degenerate x hx.le]; exact (D.density_positive x hx.le).le)
    (fun x hx => by simp only [S.boundary x hx, add_zero, le_refl])
  intro x hx
  have h := hc x hx
  linarith
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Padding ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder
variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
public def PeriodicQuaternionicData.padFourth (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    PeriodicQuaternionicData (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      OAI.Analysis.Calculus.Quaternion.fourSlots (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) where
  dimension := D.dimension
  defining x := D.defining (dropFourth m x)
  background x := D.background (dropFourth m x)
  density x := D.density (dropFourth m x)
  transverse := D.transverse
  compact := D.compact
  bounded x hx := D.bounded _ hx
  defining_smooth := D.defining_smooth.comp (dropFourth m).contDiff
  background_smooth := D.background_smooth.comp (dropFourth m).contDiff
  density_smooth := D.density_smooth.comp (dropFourth m).contDiff
  defining_periodic := latticePeriodic_dropFourth e b D.defining_periodic
  background_periodic := latticePeriodic_dropFourth e b D.background_periodic
  density_periodic := latticePeriodic_dropFourth e b D.density_periodic
  regular x hx hzero := by
    apply D.regular _ hx
    ext v
    have hz := congrArg (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] ℝ => L (insertFourth m v)) hzero
    have hd := fderiv_comp x (D.defining_smooth.differentiable (by simp) _)
      (dropFourth m).differentiableAt
    change fderiv ℝ (fun y => D.defining (dropFourth m y)) x = _ at hd
    rw [hd] at hz
    simpa only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      dropFourth_insertFourth, zero_apply] using hz
  defining_positive x hx := by
    rw [quaternionHessian_dropFourth (D.defining_smooth.of_le (by norm_cast))]
    exact D.defining_positive _ hx
  background_nonnegative x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by norm_cast))]
    exact D.background_nonnegative _ hx
  background_degenerate x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by norm_cast))]
    exact D.background_degenerate _ hx
  density_positive x hx := D.density_positive _ hx
theorem PeriodicQuaternionicSolution.dummy_translation
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (d : Fin m → ℝ) : ∀ x, D.defining (dropFourth m x) ≤ 0 →
      S.u (fourthInjection m d + x) = S.u x := by
  apply dirichlet_translation_invariance (m := m) (P := P × (Fin m → ℝ))
    (V := V) (ι := ι ⊕ Fin m) D.dimension
    (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) D.compact
    (D.padFourth.defining_smooth.of_le (by norm_cast))
    (D.padFourth.background_smooth.of_le (by norm_cast)) (S.smooth.of_le (by norm_cast))
    D.padFourth.bounded D.padFourth.defining_periodic D.padFourth.background_periodic S.periodic
    (fun x hx => D.padFourth.defining_positive x hx.le) S.admissible S.equation S.boundary
  all_goals intro x; simp only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, map_add,
    dropFourth_fourthInjection, zero_add]
theorem PeriodicQuaternionicSolution.independent_fourth
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hx : D.defining (dropFourth m x) ≤ 0) :
    S.u x = S.u (insertFourth m (dropFourth m x)) := by
  have he := S.dummy_translation D (fourthCoordinates m x) (insertFourth m (dropFourth m x))
    (by simpa only [dropFourth_insertFourth] using hx)
  rw [add_comm, insertFourth_dropFourth_add] at he
  exact he
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Descent ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder
variable {m : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
theorem latticePeriodic_basis_add {E P V ι W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (i : ι) (x : E) : f (x + e.symm (b i,0)) = f x := by
  have h := hf x ⟨b i, Submodule.subset_span (mem_range_self i)⟩
  have he : e.symm ((e x).1 + b i, (e x).2) = x + e.symm (b i,0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  simpa only [he] using h
theorem latticePeriodic_insertFourth {W : Type} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b) f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun y => f (insertFourth m y)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i y
  have h := latticePeriodic_basis_add (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
    (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
    hf (Sum.inl i) (insertFourth m y)
  simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, paddedLatticeSplit_symm, map_zero, add_zero, ← map_add] using h
theorem PeriodicQuaternionicSolution.descended_potential_hessian
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (hy : D.defining y < 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun z => D.background z + S.u (insertFourth m z)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun x => D.padFourth.background x + S.u x) (insertFourth m y) := by
  have hf : ContDiff ℝ 2 (fun z => D.background z + S.u (insertFourth m z)) :=
    (D.background_smooth.add (S.smooth.comp (insertFourth m).contDiff)).of_le (by norm_cast)
  have he := quaternionHessian_dropFourth hf (insertFourth m y)
  have hmem : {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 | D.defining (dropFourth m x) < 0} ∈ 𝓝 (insertFourth m y) :=
    (isOpen_lt (D.defining_smooth.continuous.comp (dropFourth m).continuous) continuous_const).mem_nhds
      (by change D.defining (dropFourth m (insertFourth m y)) < 0
          simpa only [dropFourth_insertFourth] using hy)
  have hg : (fun x => D.background (dropFourth m x) + S.u (insertFourth m (dropFourth m x))) =ᶠ[𝓝 (insertFourth m y)]
      (fun x => D.padFourth.background x + S.u x) := by
    filter_upwards [hmem] with x hx
    exact congrArg (fun t => D.background (dropFourth m x) + t)
      (S.independent_fourth D x hx.le).symm
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hg, dropFourth_insertFourth] at he
  exact he.symm
public def PeriodicQuaternionicSolution.descend
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth) :
    PeriodicQuaternionicSolution D where
  u y := S.u (insertFourth m y)
  smooth := S.smooth.comp (insertFourth m).contDiff
  periodic := latticePeriodic_insertFourth S.periodic
  boundary y hy := S.boundary _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  admissible y hy := by
    rw [S.descended_potential_hessian D y hy]
    exact S.admissible _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  equation y hy := by
    rw [S.descended_potential_hessian D y hy]
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using
      S.equation (insertFourth m y) (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
theorem threeSlotDirichlet_of_fourSlot [Nontrivial V] (hsolve : FourSlotDirichletExistence)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) : Nonempty (PeriodicQuaternionicSolution D) := by
  obtain ⟨S⟩ := hsolve m (P × (Fin m → ℝ)) V (ι ⊕ Fin m)
    (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) D.padFourth
  exact ⟨S.descend D⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PhysicalFixedGeometry ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder
theorem exists_smooth_physical_defining {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    ∃ r : (Option (Fin d) → ℂ) → ℝ, ContDiff ℝ ∞ r ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        r =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) ∧
      (∀ q, r q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, r q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  exact OAI.Analysis.PDE.Green.exists_global_sublevel_extension (k := ⊤) (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ)
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).of_le (by norm_cast))
    (show (0 : ℝ) ≤ 1 by norm_num)
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 1 le_rfl)
    (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht)
theorem physicalSpatialProjection_surjective (d : ℕ) :
    Function.Surjective (OAI.Analysis.PDE.Green.physicalSpatialProjection d) := by
  intro q
  exact ⟨OAI.Analysis.PDE.Green.physicalSpatialEmbedding d 0 q, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding d 0 q⟩
theorem spatialDefiningFunction_fderiv_ne_zero (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x = 0) :
    fderiv ℝ (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ) x ≠ 0 := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ≤ 1
      from hx.le.trans (by norm_num))
  have hf := ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).contDiffAt
    ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ).mem_nhds hreg)).differentiableAt (by simp)
  apply OAI.Analysis.PDE.Green.fderiv_comp_surjective_ne_zero (OAI.Analysis.PDE.Green.physicalSpatialProjection d)
    (physicalSpatialProjection_surjective d) hf
  intro hz
  have hn := OAI.Analysis.Calculus.Current.physicalFiberDefining_fderiv_norm_lower a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
    ha ht ht' hx.le (by
      change -(1 / 2 : ℝ) ≤ OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x
      rw [hx]
      norm_num)
  rw [hz, norm_zero] at hn
  norm_num at hn
theorem exists_physical_dirichlet_geometry {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ)) :
    ∃ r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ,
      ContDiff ℝ ∞ r ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b r ∧
      (∀ x, OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x ≤ 0 → r =ᶠ[𝓝 x] OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ) ∧
      (∀ x, r x < 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x < 0) ∧
      (∀ x, r x ≤ 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x ≤ 0) ∧
      (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots r x)).PosDef) := by
  obtain ⟨r, hr, hg, hn, hl⟩ := exists_smooth_physical_defining (d := d) a τ ha ht
  let r' := r ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d
  have hg' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ x ≤ 0) :
      r' =ᶠ[𝓝 x] OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ :=
    (hg _ hx).comp_tendsto (OAI.Analysis.PDE.Green.physicalSpatialProjection d).continuous.continuousAt
  refine ⟨r', hr.comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff,
    OAI.Analysis.PDE.Concentration.transverse_latticePeriodic b r, hg', (fun x => hn _), (fun x => hl _), ?_, ?_⟩
  · intro x hx
    have hle := (hl _).mp hx.le
    have he := hg' x hle
    rw [he.fderiv_eq]
    apply spatialDefiningFunction_fderiv_ne_zero d a τ ha ht ht' x
    rw [← he.eq_of_nhds]
    exact hx
  · intro x hx
    have hle := (hl _).mp hx
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (hle.trans (show (0 : ℝ) ≤ 1 by norm_num))
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots (hg' x hle),
      OAI.Analysis.PDE.Concentration.quaternionHessian_spatialDefiningFunction d a τ x hreg]
    exact OAI.Analysis.PDE.Concentration.spatial_defining_matrix_uniform_posDef d a τ _ ha ht ht' hle
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FixedData ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
theorem exists_packet_fixed_data_exact {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots
        (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R),
      (∀ y, D.defining y < 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) ∧
      (∀ y, D.defining y ≤ 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        D.defining =ᶠ[𝓝 y] OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ∧
        D.background =ᶠ[𝓝 y] (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w) ∧
        D.density y = lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) ∧
      D.background = (fun y => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) ∧
      D.density = (fun y => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v
        (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  let emb := fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y
  have hemb : ContDiff ℝ ∞ emb :=
    (OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (n + 2) 3 ∞).comp (contDiff_const.prodMk contDiff_id)
  let B := fun y => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (emb y)
  let F := fun y => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (emb y) 0 0).re
  have hB : ContDiff ℝ ∞ B :=
    contDiff_const.mul ((OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalBackground (n + 1) a ha).comp hemb)
  have hF : ContDiff ℝ ∞ F := by
    have hA : ContDiff ℝ ∞ (fun y =>
        (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (emb y) :
          Fin (n + 3) → Fin (n + 3) → Quaternion ℝ)) :=
      (OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).comp hemb
    exact contDiff_const.mul ((OAI.Analysis.PDE.Green.contDiff_quaternion_real ∞).comp
      ((contDiff_apply_apply ℝ (Quaternion ℝ) 0 0).comp hA))
  have hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) B := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
      (u := fun x => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha x) (z := z)
    intro j x
    rw [OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R a ha j x]
  have hFp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) F := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
      (u := fun x => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v x 0 0).re) (z := z)
    intro j x
    rw [OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R h a ha κ cR cI v j
      (fun i => hfreq i j) x]
  have hfields (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      B =ᶠ[𝓝 y] (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w) ∧
      F y = lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (emb y) 0 0).re := by
    have htime : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) (emb y)).1‖ := by
      simpa only [emb, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
    have hdom : OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a (emb y) ≤ 0 := by
      simpa only [emb, OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hy
    obtain ⟨hA, hBg⟩ := OAI.Analysis.PDE.Concentration.extendedPhysical_fields_eq_near R h a ha κ cR cI v (emb y) htime hdom
    constructor
    · have hg := hBg.comp_tendsto hemb.continuous.continuousAt
      filter_upwards [hg] with w hw
      dsimp only [Function.comp_apply] at hw
      dsimp only [B]
      rw [hw]
      exact congrArg (fun q : ℝ => lam * q) (OAI.Analysis.PDE.Concentration.physicalBackground_fiber (n + 1) z w)
    · exact congrArg (fun A : Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ) => lam * (A 0 0).re)
        hA.eq_of_nhds
  have hFpos (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) : 0 < F y := by
    rw [(hfields y hy).2]
    apply mul_pos hlam
    apply OAI.Analysis.PDE.Concentration.physicalLatticeCurrent_time_pos R h a hh ha.ne' κ cR cI v
    · rw [OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint_fiber_imaginary]
      exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
        (hy.trans (show (0 : ℝ) ≤ 1 by norm_num))).1
    · rw [OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint_fiber_imaginary]
      exact hy
  obtain ⟨r, hr, hrp, hrg, hrn, hrl, hrr, hrpos⟩ :=
    exists_physical_dirichlet_geometry a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
  let D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) := {
    dimension := by omega
    defining := r
    background := B
    density := F
    transverse := {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0}
    compact := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht 0 (by norm_num)
    bounded := fun x hx => by
      simpa only [OAI.Analysis.PDE.Concentration.physicalSpatialSplit_snd, OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply,
        Set.mem_ofPred_eq] using (hrl x).mp hx
    defining_smooth := hr
    background_smooth := hB
    density_smooth := hF
    defining_periodic := hrp
    background_periodic := hBp
    density_periodic := hFp
    regular := hrr
    defining_positive := hrpos
    background_nonnegative := fun y hy => by
      obtain ⟨w, hw⟩ := OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y ((hrl y).mp hy)
      change (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B y)).PosSemidef
      rw [hw]
      exact OAI.LinearAlgebra.Moore.complexify_outer_posSemidef w
    background_degenerate := fun y hy => by
      obtain ⟨w, hw⟩ := OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y ((hrl y).mp hy)
      change OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B y) = 0
      rw [hw]
      exact OAI.LinearAlgebra.Moore.mooreDet_outer_zero n w
    density_positive := fun y hy => hFpos y ((hrl y).mp hy) }
  exact ⟨D, hrn, hrl, (fun y hy => ⟨hrg y hy, hfields y hy⟩), rfl, rfl⟩
theorem exists_packet_fixed_data {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots
        (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R),
      (∀ y, D.defining y < 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) ∧
      (∀ y, D.defining y ≤ 0 ↔ OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        D.defining =ᶠ[𝓝 y] OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ∧
        D.background =ᶠ[𝓝 y] (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w) ∧
        D.density y = lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨D,hn,hl,hg,_,_⟩ := exists_packet_fixed_data_exact R h a hh ha κ cR cI v hfreq lam hlam z ht ht'
  exact ⟨D,hn,hl,hg⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FixedSolution ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder
theorem packet_fixed_fiber_of_fourSlot (hsolve : FourSlotDirichletExistence)
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiff ℝ ∞ u ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) u ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 → u y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y)).PosDef) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨D, hn, hl, hg⟩ := exists_packet_fixed_data R h a hh ha κ cR cI v hfreq lam hlam z ht ht'
  obtain ⟨S4⟩ := hsolve (n + 2) ((Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ))
    (Option (Fin (n + 1)) → ℂ) (Fin (n + 2) ⊕ Fin (n + 2))
    (paddedLatticeSplit (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.padFourth
  let S := S4.descend D
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w => D.background w + S.u w) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + S.u w) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [(hg y hy).2.1] with w hw
    rw [hw]
  refine ⟨S.u, S.smooth, S.periodic, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply S.boundary
    exact (hg y hy.le).1.eq_of_nhds.trans hy
  · intro y hy
    change S4.u (insertFourth (n + 2) y) ≤ 0
    apply S4.nonpositive
    change D.defining (dropFourth (n + 2) (insertFourth (n + 2) y)) ≤ 0
    rw [dropFourth_insertFourth]
    exact (hl y).mpr hy
  · intro y hy
    rw [← hH y hy.le]
    exact S.admissible y ((hn y).mpr hy)
  · intro y hy
    rw [← hH y hy.le, S.equation y ((hn y).mpr hy)]
    exact (hg y hy.le).2.2
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DataGradient ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem exists_compact_norm_bound {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] {f : X → V} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (by linarith [le_max_left C 0])
theorem sublevel_boundary_zero {X : Type*} [TopologicalSpace X]
    {r : X → ℝ} (hr : Continuous r) {x : X} (hx : r x ≤ 0)
    (hxi : x ∉ interior {y | r y ≤ 0}) : r x = 0 := by
  by_contra hn
  have hlt : r x < 0 := lt_of_le_of_ne hx hn
  apply hxi
  apply mem_interior.mpr
  refine ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, ?_, hlt⟩
  exact isOpen_lt hr continuous_const
theorem uniform_gradient_bound_from_barriers {n : ℕ} (hn : 1 ≤ n)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact {x | r x ≤ 0}) (hKne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q))).PosSemidef) :
    ∃ G : ℝ, 0 < G ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF.continuous.continuousOn
  have hm := hFpos y hy
  obtain ⟨U, hU, hFU⟩ := exists_compact_norm_bound hF.continuous hK
  obtain ⟨L, hL, hFL⟩ := exists_compact_norm_bound
    (hF.fderiv_right (m := 0) (by norm_num)).continuous hK
  obtain ⟨D₀, hD₀, hBD⟩ := exists_compact_norm_bound
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous hK
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_compact_norm_bound
    (hr.fderiv_right (m := 0) (by norm_num)).continuous hK
  obtain ⟨R, hR, hrR⟩ := exists_compact_norm_bound hr.continuous hK
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (F y / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro u hu huz hub hup hueq x hx
  have hbd : ∀ z ∈ {z | r z ≤ 0}, z ∉ interior {z | r z ≤ 0} → r z = 0 :=
    fun _ hz hzi ↦ sublevel_boundary_zero hr.continuous hz hzi
  have hgrad := quaternionic_gradient_norm_estimate hn hK (hB₀.add hu) hr
    (hF.differentiable (by norm_num)).differentiableOn hup hueq hm hr₀ hL.le hA
    (fun z hz ↦ ⟨hmin (interior_subset hz), (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hFU z (interior_subset hz))⟩)
    hconvex (fun z hz ↦ hFL z (interior_subset hz))
    (by
      intro z hz hzi
      have hzr := hbd z hz hzi
      exact (boundary_gradient_norm_add_of_barriers
        (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
        (hr.differentiable (by norm_num) z) (huz z hzr) hzr (hreg z hzr)
        hb hbB hub (Eventually.of_forall (fun _ ht ↦ ht.le))).trans
          (add_le_add (hBD z hz) (mul_le_mul_of_nonneg_left (hrD z hz) hB))) hbd
    (fun _ hz ↦ hz) x hx
  change ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x at hgrad
  have hrx : -r x ≤ R := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hsplit : fderiv ℝ u x = fderiv ℝ (fun z ↦ B₀ z + u z) x - fderiv ℝ B₀ x := by
    change fderiv ℝ u x = fderiv ℝ (B₀ + u) x - fderiv ℝ B₀ x
    rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
    abel
  rw [hsplit]
  have hnorm := (norm_sub_le (fderiv ℝ (fun z ↦ B₀ z + u z) x) (fderiv ℝ B₀ x)).trans
    (add_le_add hgrad (hBD x hx))
  nlinarith [mul_le_mul_of_nonneg_left hrx hc]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AdaptedBasis ===
section
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def normalShearRow {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Fin n → Q :=
  fun j ↦ if j = k then 0 else star (ν j)
public def normalShearNilpotent {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Matrix.vecMulVec (Pi.single k 1) (normalShearRow ν k)
theorem normalShearNilpotent_sq {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    normalShearNilpotent ν k * normalShearNilpotent ν k = 0 := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k
  · subst i
    simp [normalShearNilpotent, normalShearRow, Matrix.mul_apply, Matrix.vecMulVec,
      Pi.single_apply, mul_ite, ite_mul]
  · simp [normalShearNilpotent, Matrix.mul_apply, Matrix.vecMulVec, Pi.single_apply, hi]
public def adaptedNormalBasis {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  OAI.LinearAlgebra.Moore.columnExtension ν k * (1 - normalShearNilpotent ν k)
theorem adaptedNormalBasis_eq {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    adaptedNormalBasis ν k = OAI.LinearAlgebra.Moore.columnExtension ν k - Matrix.vecMulVec ν (normalShearRow ν k) := by
  unfold adaptedNormalBasis normalShearNilpotent
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, OAI.LinearAlgebra.Moore.columnExtension_column]
theorem adaptedNormalBasis_apply {n : ℕ} (ν : Fin n → Q) (k i j : Fin n) :
    adaptedNormalBasis ν k i j =
      if j = k then ν i else (if i = j then 1 else 0) - ν i * star (ν j) := by
  rw [adaptedNormalBasis_eq]
  by_cases hj : j = k
  · subst j
    by_cases hi : i = k <;> simp [OAI.LinearAlgebra.Moore.columnExtension, normalShearRow, Matrix.vecMulVec,
      Pi.single_apply, hi]
  · simp [OAI.LinearAlgebra.Moore.columnExtension, normalShearRow, Matrix.vecMulVec, Pi.single_apply,
      Matrix.one_apply, hj]
theorem adaptedNormalBasis_column {n : ℕ} (ν : Fin n → Q) (k : Fin n) :
    (fun i ↦ adaptedNormalBasis ν k i k) = ν := by
  funext i
  simp [adaptedNormalBasis_apply]
theorem adaptedNormalBasis_tangent {n : ℕ} (ν : Fin n → Q) (k j : Fin n)
    (hν : quaternionPairing ν ν = 1) (hj : j ≠ k) :
    quaternionPairing ν (fun i ↦ adaptedNormalBasis ν k i j) = 0 := by
  simp only [quaternionPairing, adaptedNormalBasis_apply, if_neg hj, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← mul_assoc, ← Finset.sum_mul]
  change star (ν j) - quaternionPairing ν ν * star (ν j) = 0
  rw [hν, one_mul, sub_self]
theorem adaptedNormalBasis_mulVec_injective {n : ℕ} (ν : Fin n → Q) (k : Fin n)
    (hk : ν k ≠ 0) : Function.Injective (Matrix.mulVec (adaptedNormalBasis ν k)) := by
  intro x y hxy
  have hS : (1 + normalShearNilpotent ν k) * (1 - normalShearNilpotent ν k) = 1 := by
    calc
      _ = 1 - normalShearNilpotent ν k * normalShearNilpotent ν k := by noncomm_ring
      _ = 1 := by rw [normalShearNilpotent_sq, sub_zero]
  have heq : (1 - normalShearNilpotent ν k) *ᵥ x =
      (1 - normalShearNilpotent ν k) *ᵥ y := by
    apply OAI.LinearAlgebra.Moore.columnExtension_mulVec_injective ν k hk
    simpa only [adaptedNormalBasis, Matrix.mulVec_mulVec] using hxy
  have h := congrArg (Matrix.mulVec (1 + normalShearNilpotent ν k)) heq
  simpa only [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec] using h
theorem adaptedNormalBasis_right_inverse {n : ℕ} (ν : Fin n → Q) (k : Fin n)
    (hk : ν k ≠ 0) : ∃ C : Matrix (Fin n) (Fin n) Q, adaptedNormalBasis ν k * C = 1 := by
  obtain ⟨C, hC⟩ := OAI.LinearAlgebra.Moore.exists_right_inverse_of_mulVec_injective (OAI.LinearAlgebra.Moore.columnExtension ν k)
    (OAI.LinearAlgebra.Moore.columnExtension_mulVec_injective ν k hk)
  let N := normalShearNilpotent ν k
  have hN : N * N = 0 := normalShearNilpotent_sq ν k
  have hS : (1 - N) * (1 + N) = 1 := by
    calc
      _ = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN, sub_zero]
  refine ⟨(1 + N) * C, ?_⟩
  change (OAI.LinearAlgebra.Moore.columnExtension ν k * (1 - N)) * ((1 + N) * C) = 1
  calc
    _ = OAI.LinearAlgebra.Moore.columnExtension ν k * ((1 - N) * (1 + N)) * C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hS, Matrix.mul_one, hC]
theorem quaternionForm_congruence {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q)
    (z : Fin n → Q) : quaternionForm (Bᴴ * A * B) z = quaternionForm A (B *ᵥ z) := by
  simp only [OAI.LinearAlgebra.Moore.quaternionForm_eq_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]
theorem quaternionPairing_mulVec {n : ℕ} (ν : Fin n → Q)
    (B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    quaternionPairing ν (B *ᵥ z) = ∑ j, quaternionPairing ν (fun i ↦ B i j) * z j := by
  simp only [quaternionPairing, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem exists_normal_tangent_basis {n : ℕ} (ν : Fin (n + 1) → Q)
    (hν : quaternionPairing ν ν = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q,
      (fun i ↦ B i 0) = ν ∧ Function.Injective B.mulVec ∧
      (∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0) := by
  have hk : ∃ k, ν k ≠ 0 := by
    by_contra he
    push Not at he
    have hz : ν = 0 := funext he
    simp [hz, quaternionPairing] at hν
  obtain ⟨k, hk⟩ := hk
  obtain ⟨C, hC⟩ := adaptedNormalBasis_right_inverse ν k hk
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let B := (adaptedNormalBasis ν k).submatrix id σ
  let D := C.submatrix σ id
  have hBD : B * D = 1 := by
    dsimp only [B, D]
    rw [Matrix.submatrix_mul_equiv, hC]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B, Matrix.submatrix_apply, id_eq, σ, Equiv.swap_apply_left] using
      adaptedNormalBasis_column ν k
  · apply (LinearMap.injective_iff_surjective (f := OAI.LinearAlgebra.Moore.quaternionMulVecLinear B)).mpr
    intro y
    refine ⟨D *ᵥ y, ?_⟩
    change B *ᵥ (D *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hBD, Matrix.one_mulVec]
  · intro j
    apply adaptedNormalBasis_tangent ν k (σ j.succ) hν
    have hs : σ 0 = k := Equiv.swap_apply_left _ _
    intro he
    have : j.succ = 0 := σ.injective (he.trans hs.symm)
    exact Fin.succ_ne_zero j this
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalEntry ===
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem trailingBlock_posDef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    (OAI.LinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosDef := by
  apply (OAI.LinearAlgebra.Moore.complexify_posDef_iff (hA.submatrix Fin.succ)).mpr
  intro z hz
  let w : Fin (n + 1) → Q := Fin.cases 0 z
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext i
    exact congrFun he i.succ
  have hp := hT w hw rfl
  simpa only [quaternionForm, Fin.sum_univ_succ, w, Fin.cases_zero, Fin.cases_succ,
    star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Matrix.submatrix_apply] using hp
theorem normal_cofactor_pos_of_tangent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    0 < (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1) A 0 0).re := by
  have hD := trailingBlock_posDef A hA hT
  conv_rhs => rw [OAI.LinearAlgebra.Moore.hermitianBlock_reconstruct A hA]
  rw [OAI.LinearAlgebra.Moore.mooreCofactor_hermitianBlock_normal _ _ _ hD]
  exact OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ hD
theorem normal_entry_of_tangent {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 → 0 < (quaternionForm A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) Q,
      A.submatrix Fin.succ Fin.succ * C = 1 ∧
      C * A.submatrix Fin.succ Fin.succ = 1 ∧
      (A 0 0).re = OAI.LinearAlgebra.Moore.mooreDet (n + 1) A / OAI.LinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) +
        (quaternionForm C (fun i ↦ A i.succ 0)).re := by
  have hD := trailingBlock_posDef A hA hT
  obtain ⟨C, hDC, hCD⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef _ hD
  refine ⟨C, hDC, hCD, ?_⟩
  have h := OAI.LinearAlgebra.Moore.hermitianBlock_normal_entry (A 0 0).re (fun i ↦ A i.succ 0) _ C hD hDC hCD
  rwa [← OAI.LinearAlgebra.Moore.hermitianBlock_reconstruct A hA] at h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalCoefficient ===
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem normal_basis_pairing {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : quaternionPairing ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0)
    (z : Fin (n + 1) → Q) : quaternionPairing ν (B *ᵥ z) = z 0 := by
  rw [quaternionPairing_mulVec, Fin.sum_univ_succ, hcol, hν]
  simp only [ht, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
theorem normal_basis_dual {n : ℕ} (ν : Fin (n + 1) → Q)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
    (hν : quaternionPairing ν ν = 1) (hcol : (fun i ↦ B i 0) = ν)
    (ht : ∀ j : Fin n, quaternionPairing ν (fun i ↦ B i j.succ) = 0) :
    Bᴴ *ᵥ ν = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change quaternionPairing (fun i ↦ B i 0) ν = _
    rw [hcol, hν]
    simp
  · change quaternionPairing (fun i ↦ B i j.succ) ν = _
    rw [← star_quaternionPairing, ht, star_zero]
    simp [Fin.succ_ne_zero]
theorem complexify_det_adjoint_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) Q) :
    0 ≤ (OAI.LinearAlgebra.Moore.complexify Bᴴ).det.re := by
  rw [← OAI.LinearAlgebra.Moore.mooreDet_gram]
  apply OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef
  simp only [Matrix.conjTranspose_conjTranspose, OAI.LinearAlgebra.Moore.complexify_mul, OAI.LinearAlgebra.Moore.complexify_star]
  exact Matrix.posSemidef_conjTranspose_mul_self _
theorem moore_normal_coefficient_pos {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) (hA : A.IsHermitian)
    (ν : Fin (n + 1) → Q) (hν : quaternionPairing ν ν = 1)
    (hT : ∀ z : Fin (n + 1) → Q, z ≠ 0 → quaternionPairing ν z = 0 →
      0 < (quaternionForm A z).re) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential (n + 1) A (OAI.Analysis.Calculus.Quaternion.outer ν) := by
  obtain ⟨B, hcol, hBi, ht⟩ := exists_normal_tangent_basis ν hν
  have hH : (Bᴴ * A * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul B hA
  have hTB : ∀ z : Fin (n + 1) → Q, z ≠ 0 → z 0 = 0 →
      0 < (quaternionForm (Bᴴ * A * B) z).re := by
    intro z hz hz0
    rw [quaternionForm_congruence]
    apply hT _ ?_ ((normal_basis_pairing ν B hν hcol ht z).trans hz0)
    intro he
    apply hz
    apply hBi
    simpa using he
  have hpos := normal_cofactor_pos_of_tangent (Bᴴ * A * B) hH hTB
  have hout : Bᴴ * OAI.Analysis.Calculus.Quaternion.outer ν * B = OAI.LinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
    have ho := OAI.LinearAlgebra.Moore.outer_congruence Bᴴ ν
    simpa only [Matrix.conjTranspose_conjTranspose,
      normal_basis_dual ν B hν hcol ht, OAI.LinearAlgebra.Moore.coordinateProjector_eq_outer] using ho
  have hsum : Bᴴ * (A + OAI.Analysis.Calculus.Quaternion.outer ν) * B = Bᴴ * A * B + OAI.LinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hout]
  have hdet (D : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) :
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (Bᴴ * D * B) = (OAI.LinearAlgebra.Moore.complexify Bᴴ).det.re * OAI.LinearAlgebra.Moore.mooreDet (n + 1) D := by
    simpa only [Matrix.conjTranspose_conjTranspose] using OAI.LinearAlgebra.Moore.mooreDet_congruence (n + 1) D Bᴴ
  rw [OAI.LinearAlgebra.Moore.mooreCofactor_diag, ← hsum, hdet, hdet] at hpos
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_outer]
  have hnonneg := complexify_det_adjoint_nonneg B
  by_contra h
  have hdiff : OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A + OAI.Analysis.Calculus.Quaternion.outer ν) - OAI.LinearAlgebra.Moore.mooreDet (n + 1) A ≤ 0 := le_of_not_gt h
  have hm := mul_nonpos_of_nonneg_of_nonpos hnonneg hdiff
  nlinarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalCompact ===
section
open Set
open scoped Matrix ComplexOrder MatrixOrder Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem continuous_outer_map {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν : X → Fin n → Q} (hν : Continuous ν) : Continuous (fun x ↦ OAI.Analysis.Calculus.Quaternion.outer (ν x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_apply i).comp hν).mul (((continuous_apply j).comp hν).star)
theorem normal_parameter_bound_on_compact {X : Type*} [TopologicalSpace X] {n : ℕ}
    {S : Set X} (hS : IsCompact S)
    {A : X → Matrix (Fin (n + 1)) (Fin (n + 1)) Q} {ν : X → Fin (n + 1) → Q}
    (hA : Continuous A) (hν : Continuous ν)
    (hAH : ∀ x ∈ S, (A x).IsHermitian)
    (hunit : ∀ x ∈ S, quaternionPairing (ν x) (ν x) = 1)
    (ht : ∀ x ∈ S, ∀ z : Fin (n + 1) → Q, z ≠ 0 → quaternionPairing (ν x) z = 0 →
      0 < (quaternionForm (A x) z).re) (F : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ a : ℝ,
      |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x))| ≤ F → |a| ≤ C := by
  by_cases hne : S.Nonempty
  · let c : X → ℝ := fun x ↦ OAI.LinearAlgebra.Moore.mooreDifferential (n + 1) (A x) (OAI.Analysis.Calculus.Quaternion.outer (ν x))
    have hp : Continuous (fun x ↦ (A x, OAI.Analysis.Calculus.Quaternion.outer (ν x))) :=
      hA.prodMk (continuous_outer_map hν)
    have hc : Continuous c := (OAI.LinearAlgebra.Moore.continuous_mooreDifferential (n + 1)).comp
      (f := fun x ↦ (A x, OAI.Analysis.Calculus.Quaternion.outer (ν x))) hp
    have hcpos : ∀ x ∈ S, 0 < c x := fun x hx ↦
      moore_normal_coefficient_pos (A x) (hAH x hx) (ν x) (hunit x hx) (ht x hx)
    obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
    have hc₀ : 0 < c x₀ := hcpos x₀ hx₀
    obtain ⟨K, hK⟩ := hS.bddAbove_image (((OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp hA).abs.continuousOn)
    let C := (|F| + max K 0 + 1) / c x₀
    have hC : 0 < C := div_pos (by positivity) hc₀
    refine ⟨C, hC, ?_⟩
    intro x hx a hdet
    have hkx : |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x)| ≤ max K 0 :=
      (hK (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    have hcx : c x₀ ≤ c x := hmin hx
    have heq : a * c x = OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x)) - OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x) := by
      rw [OAI.LinearAlgebra.Moore.mooreDet_add_outer_differential]
      dsimp only [c]
      ring
    have hprod : |a| * c x ≤ |F| + max K 0 := by
      calc
        _ = |a * c x| := by rw [abs_mul, abs_of_pos (hcpos x hx)]
        _ = |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x)) - OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x)| := congrArg abs heq
        _ ≤ |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x + a • OAI.Analysis.Calculus.Quaternion.outer (ν x))| + |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A x)| := abs_sub _ _
        _ ≤ |F| + max K 0 := add_le_add (hdet.trans (le_abs_self F)) hkx
    apply (le_div_iff₀ hc₀).mpr
    exact (mul_le_mul_of_nonneg_left hcx (abs_nonneg a)).trans (hprod.trans (by linarith))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalBounded ===
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def quaternionTangentProjection {n : ℕ} (ν z : Fin n → Q) : Fin n → Q :=
  fun i ↦ z i - ν i * quaternionPairing ν z
theorem quaternionTangentProjection_tangent {n : ℕ} (ν z : Fin n → Q)
    (hν : quaternionPairing ν ν = 1) :
    quaternionPairing ν (quaternionTangentProjection ν z) = 0 := by
  simp only [quaternionTangentProjection, quaternionPairing, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  change quaternionPairing ν z - quaternionPairing ν ν * quaternionPairing ν z = 0
  rw [hν, one_mul, sub_self]
theorem quaternionTangentProjection_of_tangent {n : ℕ} (ν z : Fin n → Q)
    (h : quaternionPairing ν z = 0) : quaternionTangentProjection ν z = z := by
  funext i
  simp [quaternionTangentProjection, h]
theorem continuous_quaternionPairing {X : Type*} [TopologicalSpace X] {n : ℕ}
    {u v : X → Fin n → Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ quaternionPairing (u x) (v x)) := by
  unfold quaternionPairing
  fun_prop
theorem continuous_quaternionForm_re {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (quaternionForm (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold quaternionForm
  fun_prop
theorem continuous_quaternionTangentProjection {X : Type*} [TopologicalSpace X] {n : ℕ}
    {ν z : X → Fin n → Q} (hν : Continuous ν) (hz : Continuous z) :
    Continuous (fun x ↦ quaternionTangentProjection (ν x) (z x)) := by
  have hp := continuous_quaternionPairing hν hz
  unfold quaternionTangentProjection
  fun_prop
public def boundedNormalData (n : ℕ) (K L c : ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q)) :=
  {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ L ∧ p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
    ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
      (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}
theorem isCompact_boundedNormalData (n : ℕ) (K L c : ℝ) :
    IsCompact (boundedNormalData n K L c) := by
  apply ((isCompact_closedBall (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q) K).prod
    (isCompact_closedBall (0 : Fin (n + 1) → Q) L)).of_isClosed_subset
  · refine (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter (?_ : IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
          ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
            (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}))
    refine (isClosed_eq (by fun_prop) continuous_fst).inter
      ((isClosed_eq (continuous_quaternionPairing continuous_snd continuous_snd) continuous_const).inter ?_)
    have hf : ∀ z : Fin (n + 1) → Q, IsClosed {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re} := by
      intro z
      have hp : Continuous (fun p : Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) ↦
          quaternionTangentProjection p.2 z) :=
        continuous_quaternionTangentProjection continuous_snd continuous_const
      exact isClosed_le (continuous_const.mul (continuous_quaternionForm_re continuous_const hp))
        (continuous_quaternionForm_re continuous_fst hp)
    have heq : (⋂ z : Fin (n + 1) → Q, {p :
        Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q) |
        c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}) =
        (fun p ↦ ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
          (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re) := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    exact heq ▸ isClosed_iInter hf
  · intro p hp
    exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩
theorem normal_parameter_bound_of_bounded_data (n : ℕ) (K L c F : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)
      (ν : Fin (n + 1) → Q) (a : ℝ),
      ‖A‖ ≤ K → ‖ν‖ ≤ L → A.IsHermitian → quaternionPairing ν ν = 1 →
      (∀ z, quaternionPairing ν z = 0 → c * (quaternionForm 1 z).re ≤ (quaternionForm A z).re) →
      |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (A + a • OAI.Analysis.Calculus.Quaternion.outer ν)| ≤ F → |a| ≤ C := by
  have hpos : ∀ p ∈ boundedNormalData n K L c, ∀ z : Fin (n + 1) → Q,
      z ≠ 0 → quaternionPairing p.2 z = 0 → 0 < (quaternionForm p.1 z).re := by
    intro p hp z hz ht
    have h := hp.2.2.2.2 z
    rw [quaternionTangentProjection_of_tangent _ _ ht] at h
    have hi : (OAI.LinearAlgebra.Moore.complexify (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q)).PosDef := by
      rw [OAI.LinearAlgebra.Moore.complexify_one]
      exact Matrix.PosDef.one
    have hzpos := (OAI.LinearAlgebra.Moore.complexify_posDef_iff Matrix.isHermitian_one).mp hi z hz
    exact (mul_pos hc hzpos).trans_le h
  obtain ⟨C, hC, hbound⟩ := normal_parameter_bound_on_compact
    (isCompact_boundedNormalData n K L c) continuous_fst continuous_snd
    (fun p hp ↦ hp.2.2.1) (fun p hp ↦ hp.2.2.2.1) hpos F
  refine ⟨C, hC, ?_⟩
  intro A ν a hA hν hAH hunit ht hdet
  apply hbound (A, ν) ?_ a hdet
  refine ⟨hA, hν, hAH, hunit, ?_⟩
  intro z
  exact ht _ (quaternionTangentProjection_tangent ν z hunit)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SublevelClosure ===
section
open Set Filter
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mem_interior_sublevel_of_neg {E : Type*} [TopologicalSpace E]
    {r : E → ℝ} (hr : Continuous r) {x : E} (hx : r x < 0) :
    x ∈ interior {y | r y ≤ 0} := by
  apply mem_interior.mpr
  exact ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, isOpen_lt hr continuous_const, hx⟩
theorem sublevel_subset_closure_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    {x | r x ≤ 0} ⊆ closure (interior {x | r x ≤ 0}) := by
  intro x hx
  by_cases hz : r x = 0
  · obtain ⟨v, hv⟩ := linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by
      simpa using hr.differentiable (by norm_num) x
    have hslope : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ r x v)) := by
      simpa [hz, div_eq_inv_mul] using
        (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
    have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior {x | r x ≤ 0} := by
      filter_upwards [hslope.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht htp
      apply mem_interior_sublevel_of_neg hr.continuous
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    exact mem_closure_of_tendsto hpoint hnear
  · exact subset_closure (mem_interior_sublevel_of_neg hr.continuous (lt_of_le_of_ne hx hz))
theorem equality_on_regular_sublevel_of_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r f g : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ interior {x | r x ≤ 0}, f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  exact closure_minimal heq (isClosed_eq hf hg) (sublevel_subset_closure_interior hr hreg hx)
theorem quaternionHessian_posSemidef_on_regular_sublevel {n : ℕ}
    {r ψ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef := by
  intro x hx
  apply (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) z).re) :=
    continuous_quaternionForm_re (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) z).re} := by
    intro y hy
    exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp
      (hpos y hy).posSemidef z
  exact closure_minimal hsub (isClosed_le continuous_const hc)
    (sublevel_subset_closure_interior hr hreg hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Domain ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem neg_of_mem_interior_regular_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {x : E}
    (hx : x ∈ interior {y | r y ≤ 0}) : r x < 0 := by
  have hle : r x ≤ 0 := interior_subset (s := {y | r y ≤ 0}) hx
  by_contra hn
  have hz : r x = 0 := le_antisymm hle (le_of_not_gt hn)
  have hmax : IsLocalMax r x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hz] using hy
  exact hreg x hz hmax.fderiv_eq_zero
theorem interior_regular_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hr : Continuous r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    interior {y | r y ≤ 0} = {y | r y < 0} := by
  ext x
  exact ⟨neg_of_mem_interior_regular_sublevel hreg, mem_interior_sublevel_of_neg hr⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.EllipticData ===
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def boundedPositiveData (n : ℕ) (R m : ℝ) : Set (Matrix (Fin n) (Fin n) Q) :=
  {A | ‖A‖ ≤ R ∧ A.IsHermitian ∧ (∀ z, 0 ≤ (quaternionForm A z).re) ∧ m ≤ OAI.LinearAlgebra.Moore.mooreDet n A}
theorem isCompact_boundedPositiveData (n : ℕ) (R m : ℝ) :
    IsCompact (boundedPositiveData n R m) := by
  apply (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) Q) R).of_isClosed_subset
  · have hHerm : IsClosed {A : Matrix (Fin n) (Fin n) Q | A.IsHermitian} :=
      isClosed_eq (by fun_prop) continuous_id
    have hq : IsClosed {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (quaternionForm A z).re} := by
      have heq : {A : Matrix (Fin n) (Fin n) Q | ∀ z, 0 ≤ (quaternionForm A z).re} =
          ⋂ z : Fin n → Q, {A | 0 ≤ (quaternionForm A z).re} := by
        ext A
        simp
      rw [heq]
      exact isClosed_iInter (fun z ↦ isClosed_le continuous_const
        (continuous_quaternionForm_re continuous_id continuous_const))
    exact (isClosed_le continuous_norm continuous_const).inter
      (hHerm.inter (hq.inter (isClosed_le continuous_const (OAI.LinearAlgebra.Moore.continuous_mooreDet n))))
  · intro A hA
    simpa only [mem_closedBall, dist_zero_right] using hA.1
theorem boundedPositiveData_posDef {n : ℕ} {R m : ℝ} (hm : 0 < m)
    {A : Matrix (Fin n) (Fin n) Q} (hA : A ∈ boundedPositiveData n R m) :
    (OAI.LinearAlgebra.Moore.complexify A).PosDef := by
  exact complexify_posDef_of_posSemidef_mooreDet_pos A
    ((OAI.LinearAlgebra.Moore.complexify_posSemidef_iff hA.2.1).mpr hA.2.2.1) (hm.trans_le hA.2.2.2)
theorem outer_real_smul {n : ℕ} (a : ℝ) (g : Fin n → Q) :
    OAI.Analysis.Calculus.Quaternion.outer (a • g) = a ^ 2 • OAI.Analysis.Calculus.Quaternion.outer g := by
  apply Matrix.ext
  intro i j
  simp [OAI.Analysis.Calculus.Quaternion.outer, Pi.smul_apply, smul_smul, pow_two]
public def logPrincipalSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) / OAI.LinearAlgebra.Moore.mooreDet n A
theorem logPrincipalSymbol_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (a : ℝ) (v : CoordinateSpace n 4) :
    logPrincipalSymbol A (a • v) = a ^ 2 * logPrincipalSymbol A v := by
  unfold logPrincipalSymbol
  rw [gradientMap_real_smul, outer_real_smul, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
  ring
theorem logPrincipalSymbol_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) (hv : v ≠ 0) :
    0 < logPrincipalSymbol A v := by
  have hd := OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply div_pos _ hd
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hd
  intro hz
  have hzero : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (0 : Fin n × Fin 4 → ℝ) = 0 := by
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective (hz.trans hzero.symm)
  apply hv
  ext i
  exact congrFun heq i
theorem continuousOn_logPrincipalSymbol {n : ℕ} {R m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      logPrincipalSymbol p.1 p.2) (boundedPositiveData n R m ×ˢ sphere 0 1) := by
  have hg : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2) := by
    unfold OAI.Analysis.Calculus.Quaternion.gradientMap
    fun_prop
  have ho : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2)) :=
    continuous_outer_map (n := n) (ν := fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2) hg
  have hp : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      (p.1, OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2))) := continuous_fst.prodMk ho
  have hn : Continuous (fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
      OAI.LinearAlgebra.Moore.mooreDifferential n p.1 (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2))) :=
    (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp
      (f := fun p : Matrix (Fin n) (Fin n) Q × CoordinateSpace n 4 ↦
        (p.1, OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots p.2))) hp
  exact hn.continuousOn.div ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp continuous_fst).continuousOn
    (fun p hp ↦ (hm.trans_le hp.1.2.2.2).ne')
theorem logPrincipalSymbol_uniform_of_bounded_data {n : ℕ} (hn : 1 ≤ n)
    (R m : ℝ) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A ∈ boundedPositiveData n R m,
      ∀ v : CoordinateSpace n 4, c * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧
        logPrincipalSymbol A v ≤ C * ‖v‖ ^ 2 := by
  by_cases hne : (boundedPositiveData n R m).Nonempty
  · have hK := isCompact_boundedPositiveData n R m
    have hq := continuousOn_logPrincipalSymbol (n := n) (R := R) hm
    have hs : ∀ A ∈ boundedPositiveData n R m, ∀ (a : ℝ) v,
        logPrincipalSymbol A (a • v) = a ^ 2 * logPrincipalSymbol A v :=
      fun A _ a v ↦ logPrincipalSymbol_smul A a v
    obtain ⟨c, hc, hlo⟩ := uniform_positive_quadratic_lower hK hne
      (fourSlot_unitSphere_nonempty hn) logPrincipalSymbol hq
      (fun A hA v hv ↦ logPrincipalSymbol_pos A (boundedPositiveData_posDef hm hA) v hv) hs
    obtain ⟨C, hC, hhi⟩ := uniform_quadratic_upper hK hne
      (fourSlot_unitSphere_nonempty hn) logPrincipalSymbol hq hs
    exact ⟨c, C, hc, hC, fun A hA v ↦ ⟨hlo A hA v, hhi A hA v⟩⟩
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun A hA ↦ (hne ⟨A, hA⟩).elim⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Concavity ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology
theorem hasDerivAt_complexMatrix_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) : HasDerivAt M N t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℂ))))
  convert! hd using 1
  · funext s
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  · ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
theorem hasDerivAt_complexMatrix_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * N * (M t)⁻¹)) t := by
  have hu : IsUnit (M t) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hu
  have hui : (↑(u⁻¹) : Matrix I I ℂ) = (M t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [hu] at hd
  have hh := hd.comp_hasDerivAt t hM
  change HasDerivAt (fun s ↦ Ring.inverse (M s))
    (-((↑(u⁻¹) : Matrix I I ℂ) * N * (↑(u⁻¹) : Matrix I I ℂ))) t at hh
  rw [hui] at hh
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hh
public def complexMatrixTraceRealLinear (I : Type*) [Fintype I] : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp
  map_smul' r A := by simp
public def complexMatrixTraceRealCLM (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ := (complexMatrixTraceRealLinear I).toContinuousLinearMap
theorem hasDerivAt_complexInverseTrace {I : Type*} [Fintype I] [DecidableEq I]
    (M D : ℝ → Matrix I I ℂ) (N E : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0) (hM : HasDerivAt M N t) (hD : HasDerivAt D E t) :
    HasDerivAt (fun s ↦ ((M s)⁻¹ * D s).trace.re / 2)
      (((M t)⁻¹ * E).trace.re / 2 -
        ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2) t := by
  have hd := (hasDerivAt_complexMatrix_inverse M N t hdet hM).mul hD
  have ht := (complexMatrixTraceRealCLM I).hasFDerivAt.comp_hasDerivAt t hd
  have hh := ht.div_const 2
  convert! hh using 1
  change ((M t)⁻¹ * E).trace.re / 2 -
    ((M t)⁻¹ * N * (M t)⁻¹ * D t).trace.re / 2 =
    (-((M t)⁻¹ * N * (M t)⁻¹) * D t + (M t)⁻¹ * E).trace.re / 2
  simp only [Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
  ring
theorem complex_inverse_trace_square_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A D : Matrix I I ℂ) (hA : A.PosDef) (hD : D.IsHermitian) :
    0 ≤ (A⁻¹ * D * A⁻¹ * D).trace.re := by
  have hp : (D * A⁻¹ * D).PosSemidef := by
    have hDe : Dᴴ = D := hD
    simpa only [hDe] using hA.inv.posSemidef.mul_mul_conjTranspose_same D
  simpa only [Matrix.mul_assoc] using complex_trace_mul_nonneg hA.inv.posSemidef hp
public def quaternionMatrixEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := quaternionMatrix q a b
  map_add' p q := by rw [quaternionMatrix_add]; rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) (quaternionMatrix_real_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
public def quaternionMatrixEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (quaternionMatrixEntryLinear a b).toContinuousLinearMap
theorem hasDerivAt_complexify_of_entries {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ complexify (A s)) (complexify D) t := by
  apply hasDerivAt_complexMatrix_of_entries
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact (quaternionMatrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)
theorem hasDerivAt_log_mooreDet_complexTrace {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hA : (complexify (A t)).PosDef) (hD : D.IsHermitian)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t) :
    HasDerivAt (fun s ↦ Real.log (mooreDet n (A s)))
      (((complexify (A t))⁻¹ * complexify D).trace.re / 2) t := by
  have hm := mooreDet_pos_of_complexify_posDef (A t) hA
  convert! (hasDerivAt_mooreDet_path n A D t h).log hm.ne' using 1
  rw [mooreDifferential_eq_complex_inverse (A t) D hA hD]
  field_simp
theorem hasDerivAt_mooreLogSlope {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t) :
    HasDerivAt (fun s ↦ ((complexify (A s))⁻¹ * complexify (D s)).trace.re / 2)
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  exact hasDerivAt_complexInverseTrace (fun s ↦ complexify (A s))
    (fun s ↦ complexify (D s)) (complexify (D t)) (complexify E) t hpos.det_pos.ne'
    (hasDerivAt_complexify_of_entries A (D t) t hA)
    (hasDerivAt_complexify_of_entries D E t hD)
theorem hasDerivAt_deriv_log_mooreDet_path {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A s))))
      (((complexify (A t))⁻¹ * complexify E).trace.re / 2 -
        ((complexify (A t))⁻¹ * complexify (D t) *
          (complexify (A t))⁻¹ * complexify (D t)).trace.re / 2) t := by
  apply (hasDerivAt_mooreLogSlope A D E t hpos hA hD).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  exact (hasDerivAt_log_mooreDet_complexTrace A (D s) s hs.1 hs.2.1 hs.2.2).deriv
theorem deriv_deriv_log_mooreDet_le {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      ((complexify (A t))⁻¹ * complexify E).trace.re / 2 := by
  rw [(hasDerivAt_deriv_log_mooreDet_path A D E t hpos hA hD hlocal).deriv]
  exact sub_le_self _ (div_nonneg
    (complex_inverse_trace_square_nonneg _ _ hpos (complexify_isHermitian hHerm))
    (by norm_num))
theorem mooreDifferential_second_derivative_bound {n : ℕ}
    (A D : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (hpos : (complexify (A t)).PosDef) (hHerm : (D t).IsHermitian) (hE : E.IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D t i j) t)
    (hD : ∀ i j, HasDerivAt (fun s ↦ D s i j) (E i j) t)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A s)).PosDef ∧ (D s).IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ A u i j) (D s i j) s) :
    mooreDet n (A t) * deriv (deriv (fun s ↦ Real.log (mooreDet n (A s)))) t ≤
      mooreDifferential n (A t) E := by
  rw [mooreDifferential_eq_complex_inverse (A t) E hpos hE]
  exact mul_le_mul_of_nonneg_left
    (deriv_deriv_log_mooreDet_le A D E t hpos hHerm hA hD hlocal)
    (mooreDet_pos_of_complexify_posDef (A t) hpos).le
theorem hasDerivAt_deriv_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) (hD : D.IsHermitian)
    (hpos : (complexify (A + t • D)).PosDef)
    (hlocal : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef) :
    HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
      (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
  have hentry (s : ℝ) (i j : Fin n) :
      HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    convert! (hasDerivAt_const s (A i j)).add ((hasDerivAt_id s).smul_const (D i j)) using 1
    simp
  have hevent : ∀ᶠ s in 𝓝 t, (complexify (A + s • D)).PosDef ∧ D.IsHermitian ∧
      ∀ i j, HasDerivAt (fun u ↦ (A + u • D) i j) (D i j) s := by
    filter_upwards [hlocal] with s hs
    exact ⟨hs, hD, hentry s⟩
  simpa only [complexify_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
    zero_div, zero_sub, neg_div] using
    hasDerivAt_deriv_log_mooreDet_path (fun s ↦ A + s • D) (fun _ ↦ D) 0 t
      hpos (hentry t) (fun i j ↦ hasDerivAt_const t (D i j)) hevent
theorem concaveOn_log_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ)
    (hD : D.IsHermitian)
    (hpos : ∀ t ∈ Set.Icc a b, (complexify (A + t • D)).PosDef) :
    ConcaveOn ℝ (Set.Icc a b) (fun t ↦ Real.log (mooreDet n (A + t • D))) := by
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s ↦ Real.log (mooreDet n (A + s • D)))
        (((complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_log_mooreDet_complexTrace (fun s ↦ A + s • D) D t (hpos t ht) hD
    intro i j
    convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
    simp
  have hsecond (t : ℝ) (ht : t ∈ interior (Set.Icc a b)) :
      HasDerivAt (deriv (fun s ↦ Real.log (mooreDet n (A + s • D))))
        (-((complexify (A + t • D))⁻¹ * complexify D *
          (complexify (A + t • D))⁻¹ * complexify D).trace.re / 2) t := by
    apply hasDerivAt_deriv_log_mooreDet_affine A D t hD (hpos t (interior_subset ht))
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hpos s (interior_subset hs)
  apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (fun t ht ↦ (hfirst t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hfirst t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hsecond t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  change deriv (deriv (fun s ↦ Real.log (mooreDet n (A + s • D)))) t ≤ 0
  rw [(hsecond t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (complex_inverse_trace_square_nonneg _ _
      (hpos t (interior_subset ht)) (complexify_isHermitian hD))) (by norm_num)
theorem convex_complexify_posDef (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (complexify A).PosDef} := by
  intro A hA B hB a b ha hb hab
  change (complexify A).PosDef at hA
  change (complexify B).PosDef at hB
  change (complexify (a • A + b • B)).PosDef
  rw [complexify_add, complexify_real_smul, complexify_real_smul]
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hB
  · exact (hA.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef (hB.posSemidef.smul hb)
theorem concaveOn_log_mooreDet (n : ℕ) :
    ConcaveOn ℝ {A : Matrix (Fin n) (Fin n) (Quaternion ℝ) | (complexify A).PosDef}
      (fun A ↦ Real.log (mooreDet n A)) := by
  refine ⟨convex_complexify_posDef n, ?_⟩
  intro A hA B hB a b ha hb hab
  have hD : (B - A).IsHermitian :=
    (isHermitian_of_complexify hB.isHermitian).sub (isHermitian_of_complexify hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (complexify (A + t • (B - A))).PosDef := by
    have hh := convex_complexify_posDef n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := concaveOn_log_mooreDet_affine A (B - A) 0 1 hD hpos
  have hh := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) ha hb hab
  have he : A + b • (B - A) = a • A + b • B := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]
    abel
  have hAB : A + (B - A) = B := by abel
  simpa only [zero_smul, add_zero, one_smul, hAB,
    smul_eq_mul, mul_zero, mul_one, zero_add, he] using hh
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SecondDerivative ===
section
open Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mooreLinearization_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hA : ∀ x ∈ Ω, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hv2 : ContDiff ℝ 2 (directionalDerivative ψ v) := hv3.of_le (by norm_num)
  have hvv2 : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := ht.eventually (hΩ.mem_nhds hx)
  have hpos : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + (0 : ℝ) • v))).PosDef := by
    simpa only [zero_smul, add_zero] using hA x hx
  have hD (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v)
        (x + t • v) i j)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x i j) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hv3 x v 0 i j
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))).PosDef ∧
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v)).IsHermitian ∧
      ∀ i j, HasDerivAt (fun s : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + s • v) i j)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v) i j) t := by
    filter_upwards [hnear] with t ht
    exact ⟨hA _ ht, quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hv2.contDiffAt,
      hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hψ3 x v t⟩
  have hb := OAI.LinearAlgebra.Moore.mooreDifferential_second_derivative_bound
    (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))
    (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v))
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x) 0
    hpos (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hv2.contDiffAt)
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hvv2.contDiffAt)
    (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hψ3 x v 0) hD hlocal
  have hlog : (fun t : ℝ ↦ Real.log (OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ Real.log (F (x + t • v))) := by
    filter_upwards [hnear] with t ht
    rw [heq _ ht]
  rw [hlog.deriv.deriv_eq] at hb
  simpa only [zero_smul, add_zero, heq x hx, mooreLinearization] using hb
theorem quaternionic_second_directional_estimate_of_barrier_coercivity {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {κ L B : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hcoercive : ∀ x ∈ interior K, κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x)
    (hdata : ∀ x ∈ interior K,
      -L ≤ F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, directionalDerivative (directionalDerivative ψ v) v x ≤ B - (L / κ) * r x := by
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvv2 : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  apply moore_linearized_upper_estimate hn hK hvv2 hr hA ?_ hboundary hrbd
  intro x hx
  have hb := (hdata x hx).trans (mooreLinearization_second_directional_ge hψ isOpen_interior hA heq v hx)
  have hc := mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
  rw [div_mul_cancel₀ _ hκ.ne'] at hc
  linarith
theorem quaternionic_second_directional_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
        r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x ∈ interior K,
      -L ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, directionalDerivative (directionalDerivative ψ v) v x ≤
      B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  apply quaternionic_second_directional_estimate_of_barrier_coercivity
    hn hK hψ hr hA heq v (by positivity) (mul_nonneg hL hM) ?_ ?_ hboundary hrbd
  · intro x hx
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]
      exact (hdataBounds x hx).1
    · rw [heq x hx]
      exact (hdataBounds x hx).2
    · exact hconvex x hx
  · intro x hx
    have hFx : 0 ≤ F x := (hm.trans_le (hdataBounds x hx).1).le
    have hprod := mul_le_mul_of_nonneg_left (hdata x hx) hFx
    have hLM := mul_le_mul_of_nonneg_left (hdataBounds x hx).2 hL
    nlinarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HessianBounds ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem realHessian_trace_nonneg_of_quaternion {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef) :
    0 ≤ (realHessian ψ x).trace := by
  have hc := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  rw [OAI.LinearAlgebra.Moore.complexify_trace_real] at hc
  have ht := congrArg (fun q : Quaternion ℝ ↦ q.re)
    (quaternionHessian_trace OAI.Analysis.Calculus.Quaternion.fourSlots OAI.Analysis.Calculus.Quaternion.fourSlots_orthonormal hψ)
  simp [Matrix.trace] at ht
  have hre (t : Finset (Fin n)) :
      (∑ i ∈ t, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x i i).re =
        ∑ i ∈ t, (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x i i).re := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, ih]
  rw [hre] at ht
  rw [realHessian_trace]
  linarith
theorem norm_coordinateVector {m s : ℕ} (i : Fin m × Fin s) :
    ‖coordinateVector i‖ = 1 := by
  simp [coordinateVector]
theorem realHessian_entry_abs_le {m s : ℕ} {ψ : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hψ : ContDiffAt ℝ 2 ψ x) {C : ℝ} (hC : 0 ≤ C)
    (htrace : 0 ≤ (realHessian ψ x).trace)
    (hupper : ∀ v : CoordinateSpace m s,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2)
    (i j : Fin m × Fin s) :
    |realHessian ψ x i j| ≤ ((Fintype.card (Fin m × Fin s) : ℝ) + 2) * C := by
  classical
  let H := realHessian ψ x
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hdiag (k : Fin m × Fin s) : H k k ≤ C := by
    simpa only [H, realHessian, norm_coordinateVector, one_pow, mul_one] using hupper (coordinateVector k)
  have hlower (k : Fin m × Fin s) : -d * C ≤ H k k := by
    have hs : ∑ a ∈ Finset.univ.erase k, H a a ≤ d * C := by
      calc
        ∑ a ∈ Finset.univ.erase k, H a a ≤ ∑ _a ∈ Finset.univ.erase k, C :=
          Finset.sum_le_sum fun a _ ↦ hdiag a
        _ ≤ ∑ _a : Fin m × Fin s, C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ) (fun _ _ _ ↦ hC)
        _ = d * C := by simp [d]
    have he : (∑ a ∈ Finset.univ.erase k, H a a) + H k k = H.trace := by
      exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
    change 0 ≤ H.trace at htrace
    linarith
  have hnormp : ‖coordinateVector i + coordinateVector j‖ ≤ 2 := by
    simpa only [norm_coordinateVector, one_add_one_eq_two] using norm_add_le (coordinateVector i) (coordinateVector j)
  have hnormm : ‖coordinateVector i - coordinateVector j‖ ≤ 2 := by
    simpa only [norm_coordinateVector, one_add_one_eq_two] using norm_sub_le (coordinateVector i) (coordinateVector j)
  have hp := hupper (coordinateVector i + coordinateVector j)
  have hm := hupper (coordinateVector i - coordinateVector j)
  have hp' : C * ‖coordinateVector i + coordinateVector j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖coordinateVector i + coordinateVector j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (coordinateVector i + coordinateVector j)]
    nlinarith
  have hm' : C * ‖coordinateVector i - coordinateVector j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖coordinateVector i - coordinateVector j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (coordinateVector i - coordinateVector j)]
    nlinarith
  have hsym : H j i = H i j := by
    exact (hψ.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)
  simp only [map_add, map_sub, add_apply, sub_apply] at hp hm
  change H i i + H j i + (H i j + H j j) ≤ _ at hp
  change H i i - H j i - (H i j - H j j) ≤ _ at hm
  rw [hsym] at hp hm
  have hi := hlower i
  have hj := hlower j
  change |H i j| ≤ (d + 2) * C
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
theorem hessian_norm_le_of_entry_bound {m s : ℕ} (ψ : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) {C : ℝ} (hC : 0 ≤ C)
    (hentry : ∀ i j, |realHessian ψ x i j| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin m × Fin s) : ℝ) ^ 2 * C := by
  classical
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hcoord (v : CoordinateSpace m s) (i : Fin m × Fin s) : |v i| ≤ ‖v‖ := by
    simpa [coordinateVector, EuclideanSpace.inner_single_left] using
      abs_real_inner_le_norm (coordinateVector i) v
  have hbound (v w : CoordinateSpace m s) :
      |(fderiv ℝ (fderiv ℝ ψ) x v) w| ≤ (d ^ 2 * C * ‖v‖) * ‖w‖ := by
    rw [← realHessian_bilinear ψ x v w]
    calc
      |∑ i, ∑ j, v i * realHessian ψ x i j * w j| ≤
          ∑ i, ∑ j, |v i * realHessian ψ x i j * w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m × Fin s, ∑ _j : Fin m × Fin s, ‖v‖ * C * ‖w‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcoord v i) (hentry i j) (abs_nonneg _) (norm_nonneg _))
          (hcoord w j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hC)
      _ = (d ^ 2 * C * ‖v‖) * ‖w‖ := by simp [d]; ring
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hC)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact hbound v w
theorem hessian_norm_le_of_quaternion_and_upper {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ v : CoordinateSpace n 4,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin n × Fin 4) : ℝ) ^ 2 *
      (((Fintype.card (Fin n × Fin 4) : ℝ) + 2) * C) := by
  apply hessian_norm_le_of_entry_bound ψ x (by positivity)
  exact realHessian_entry_abs_le hψ hC (realHessian_trace_nonneg_of_quaternion hψ hA) hupper
theorem quaternionic_hessian_norm_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    {m M r₀ L B : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
        r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ v : CoordinateSpace n 4, ∀ x ∈ interior K,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ v : CoordinateSpace n 4, ∀ x ∈ K, x ∉ interior K →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B * ‖v‖ ^ 2)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0)
    (hrneg : ∀ x ∈ K, r x ≤ 0) :
    ∀ x ∈ interior K, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤
      (Fintype.card (Fin n × Fin 4) : ℝ) ^ 2 *
        (((Fintype.card (Fin n × Fin 4) : ℝ) + 2) *
          (B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x)) := by
  intro x hx
  have hxK := interior_subset hx
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoef : 0 ≤ (L * M) / κ := div_nonneg (mul_nonneg hL hM) hκ.le
  have hC : 0 ≤ B - ((L * M) / κ) * r x := by
    have := mul_nonpos_of_nonneg_of_nonpos hcoef (hrneg x hxK)
    linarith
  apply hessian_norm_le_of_quaternion_and_upper (hψ.of_le (by norm_num)).contDiffAt
    (hA x hx).posSemidef hC
  intro v
  have hd : ∀ y ∈ interior K,
      -(L * ‖v‖ ^ 2) ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (y + t • v)))) 0 := by
    simpa only [neg_mul] using hdata v
  have hv := quaternionic_second_directional_estimate hn hK hψ hr hA heq v hm hM hr₀
    (mul_nonneg hL (sq_nonneg _)) hdataBounds hconvex hd (hboundary v) hrbd x hxK
  rw [directionalDerivative_twice (hψ.of_le (by norm_num))] at hv
  convert hv using 1 ; dsimp [κ] ; ring
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.QuaternionCoordinates ===
section
open scoped Matrix RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
theorem realRepresentation_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realRepresentation Aᴴ = (realRepresentation A)ᵀ := by
  ext i j
  change (star (OAI.Analysis.Calculus.Quaternion.fourSlots i.2) * star (A j.1 i.1) * OAI.Analysis.Calculus.Quaternion.fourSlots j.2).re =
    (star (OAI.Analysis.Calculus.Quaternion.fourSlots j.2) * A j.1 i.1 * OAI.Analysis.Calculus.Quaternion.fourSlots i.2).re
  rw [← Quaternion.re_star (star (OAI.Analysis.Calculus.Quaternion.fourSlots j.2) * A j.1 i.1 * OAI.Analysis.Calculus.Quaternion.fourSlots i.2)]
  simp only [star_mul, star_star, mul_assoc]
theorem realRepresentation_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realRepresentation (-A) = -realRepresentation A := by
  ext i j
  simp [realRepresentation]
theorem realRepresentation_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) Q}
    (hA : Aᴴ = -A) : (realRepresentation A)ᵀ = -realRepresentation A := by
  rw [← realRepresentation_conjTranspose, hA, realRepresentation_neg]
theorem slotMatrix_mul_realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots * realLift (realRepresentation A) =
      A * slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots := by
  have h := congrArg Matrix.conjTranspose (realRepresentation_mul_starSlot Aᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← realLift_transpose,
    realRepresentation_conjTranspose, Matrix.transpose_transpose] at h
  exact h
public def realVectorLift {ι : Type*} (x : ι → ℝ) : ι → Q := fun i ↦ algebraMap ℝ Q (x i)
theorem gradientMap_eq_slot_action {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x = slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots *ᵥ realVectorLift x := by
  funext i
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap, slotMatrix, realVectorLift, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  change x (i, α) • OAI.Analysis.Calculus.Quaternion.fourSlots α = OAI.Analysis.Calculus.Quaternion.fourSlots α * algebraMap ℝ Q (x (i, α))
  rw [Algebra.smul_def]
  exact Algebra.commutes (x (i, α)) (OAI.Analysis.Calculus.Quaternion.fourSlots α)
theorem realVectorLift_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    realVectorLift (realMatrixAction B x) = realLift B *ᵥ realVectorLift x := by
  funext i
  have hi := congrFun (Matrix.ofLp_toEuclideanCLM B x) i
  change algebraMap ℝ Q ((realMatrixAction B x) i) = _
  rw [show (realMatrixAction B x) i = (B *ᵥ x) i from hi]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, realLift, Matrix.map_apply,
    realVectorLift]
theorem gradientMap_realMatrixAction {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (x : CoordinateSpace n 4) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (realMatrixAction (realRepresentation A) x) =
      A *ᵥ OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x := by
  rw [gradientMap_eq_slot_action, realVectorLift_action,
    Matrix.mulVec_mulVec, slotMatrix_mul_realRepresentation,
    ← Matrix.mulVec_mulVec, ← gradientMap_eq_slot_action]
theorem quaternionPairing_gradient_re {n : ℕ} (x y : CoordinateSpace n 4) :
    (quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots y)).re =
      ⟪x, y⟫ := by
  rw [quaternionPairing, quaternion_re_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  apply Finset.sum_congr rfl
  intro i _
  have hre (a b : Quaternion ℝ) :
      (star a * b).re = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
    rw [_root_.Quaternion.re_mul]
    simp only [_root_.Quaternion.re_star, _root_.Quaternion.imI_star,
      _root_.Quaternion.imJ_star, _root_.Quaternion.imK_star]; ring
  rw [hre]
  simp only [OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots]
  ring
theorem quaternionPairing_gradient_self {n : ℕ} (x : CoordinateSpace n 4) :
    quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) =
      ‖x‖ ^ 2 • (1 : Q) := by
  let q := quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots x)
  have hs : star q = q := star_quaternionPairing _ _
  have hI : q.imI = 0 := by
    have h := congrArg (fun a : Q ↦ a.imI) hs
    change -q.imI = q.imI at h
    linarith
  have hJ : q.imJ = 0 := by
    have h := congrArg (fun a : Q ↦ a.imJ) hs
    change -q.imJ = q.imJ at h
    linarith
  have hK : q.imK = 0 := by
    have h := congrArg (fun a : Q ↦ a.imK) hs
    change -q.imK = q.imK at h
    linarith
  have hR : q.re = ‖x‖ ^ 2 := by
    dsimp only [q]
    rw [quaternionPairing_gradient_re, real_inner_self_eq_norm_sq]
  change q = _
  ext <;> simp [hR, hI, hJ, hK]
theorem realMatrixAction_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (x y : EuclideanSpace ℝ ι) :
    ⟪x, realMatrixAction B y⟫ = -⟪realMatrixAction B x, y⟫ := by
  have hswap : ⟪realMatrixAction B x, y⟫ = ⟪y, realMatrixAction B x⟫ := real_inner_comm _ _
  rw [hswap]
  simp only [realMatrixAction, Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun hB i) j
  change B j i = -B i j at hij
  rw [hij]
  ring
theorem exists_quaternionic_rotation {n : ℕ} (ν v : CoordinateSpace n 4)
    (hν : ‖ν‖ = 1) (hv : ⟪ν, v⟫ = 0) :
    ∃ A : Matrix (Fin n) (Fin n) Q, Aᴴ = -A ∧
      realMatrixAction (realRepresentation A) ν = v := by
  let qν := OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν
  let qv := OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v
  have ht : (quaternionPairing qν qv).re = 0 := by
    dsimp only [qν, qv]
    rw [quaternionPairing_gradient_re, hv]
  have hu : quaternionPairing qν qν = 1 := by
    dsimp only [qν]
    rw [quaternionPairing_gradient_self, hν]
    simp
  refine ⟨rigidMotionMatrix qν qv, rigidMotionMatrix_skew qν qv ht, ?_⟩
  have hh : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots
      (realMatrixAction (realRepresentation (rigidMotionMatrix qν qv)) ν) =
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v := by
    rw [gradientMap_realMatrixAction, rigidMotionMatrix_normal qν qv hu ht]
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective hh
  ext i
  exact congrFun heq i
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalRemainder ===
section
open scoped InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def realTangentProjection (ν v : E) : E := v - ⟪ν, v⟫_ℝ • ν
theorem realTangentProjection_tangent {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ⟪ν, realTangentProjection ν v⟫_ℝ = 0 := by
  simp [realTangentProjection, inner_sub_right, real_inner_smul_right,
    hν]
theorem realTangentProjection_norm {ν v : E} (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖realTangentProjection ν v‖ ≤ 2 := by
  have hi : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  calc
    _ ≤ ‖v‖ + ‖⟪ν, v⟫_ℝ • ν‖ := norm_sub_le _ _
    _ = ‖v‖ + |⟪ν, v⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    _ ≤ 2 := by linarith
theorem normal_remainder_abs_bound (H : E →L[ℝ] E →L[ℝ] ℝ) {ν v w : E}
    (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hH : ∀ x y, H x y = H y x) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ x y, ⟪ν, x⟫_ℝ = 0 → ⟪ν, y⟫_ℝ = 0 → |H x y| ≤ T * ‖x‖ * ‖y‖)
    (hm : ∀ x, ⟪ν, x⟫_ℝ = 0 → |H ν x| ≤ M * ‖x‖) :
    |H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ| ≤ 4 * T + 4 * M := by
  let x := realTangentProjection ν v
  let y := realTangentProjection ν w
  have hx : ‖x‖ ≤ 2 := realTangentProjection_norm hν hv
  have hy : ‖y‖ ≤ 2 := realTangentProjection_norm hν hw
  have hx0 : ⟪ν, x⟫_ℝ = 0 := realTangentProjection_tangent hν v
  have hy0 : ⟪ν, y⟫_ℝ = 0 := realTangentProjection_tangent hν w
  have hav : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  have haw : |⟪ν, w⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν w).trans (by simpa [hν] using hw)
  have hxy : |H x y| ≤ 4 * T := by
    have hprod : ‖x‖ * ‖y‖ ≤ 4 := by
      calc
        _ ≤ 2 * 2 := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    calc
      _ ≤ T * ‖x‖ * ‖y‖ := ht x y hx0 hy0
      _ = T * (‖x‖ * ‖y‖) := mul_assoc _ _ _
      _ ≤ T * 4 := mul_le_mul_of_nonneg_left hprod hT
      _ = 4 * T := mul_comm _ _
  have hmx : |H ν x| ≤ 2 * M := (hm x hx0).trans (by nlinarith)
  have hmy : |H ν y| ≤ 2 * M := (hm y hy0).trans (by nlinarith)
  have hxterm : |⟪ν, w⟫_ℝ * H ν x| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right haw (abs_nonneg _)).trans (by simpa using hmx)
  have hyterm : |⟪ν, v⟫_ℝ * H ν y| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hav (abs_nonneg _)).trans (by simpa using hmy)
  have heq : H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ =
      H x y + ⟪ν, v⟫_ℝ * H ν y + ⟪ν, w⟫_ℝ * H ν x := by
    simp only [x, y, realTangentProjection, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [hH v ν]
    ring
  rw [heq]
  calc
    _ ≤ |H x y + ⟪ν, v⟫_ℝ * H ν y| + |⟪ν, w⟫_ℝ * H ν x| := abs_add_le _ _
    _ ≤ (|H x y| + |⟪ν, v⟫_ℝ * H ν y|) + |⟪ν, w⟫_ℝ * H ν x| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * T + 4 * M := by linarith
end Inner
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HessianMapNorm ===
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
local instance hessianMatrixOperatorNorm {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
public def hessianMatrixLinear {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := OAI.Analysis.Calculus.Quaternion.hessianMap e
  map_add' := OAI.Analysis.Calculus.Quaternion.hessianMap_add e
  map_smul' c A := OAI.Analysis.Calculus.Quaternion.hessianMap_smul e A c
public def hessianMatrixCLM {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := hessianMatrixLinear e
  cont := (hessianMatrixLinear e).continuous_of_finiteDimensional
public def hessianMapBound {n s : ℕ} (e : Fin s → Q) : ℝ := ‖hessianMatrixCLM (n := n) e‖
theorem hessianMapBound_nonneg {n s : ℕ} (e : Fin s → Q) : 0 ≤ hessianMapBound (n := n) e :=
  ContinuousLinearMap.opNorm_nonneg _
theorem hessianMap_norm_le {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    ‖OAI.Analysis.Calculus.Quaternion.hessianMap e H‖ ≤ hessianMapBound (n := n) e * ‖H‖ :=
  (hessianMatrixCLM e).le_opNorm H
public def gradientCoordinateLinear {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →ₗ[ℝ] (Fin n → Q) where
  toFun := fun x ↦ OAI.Analysis.Calculus.Quaternion.gradientMap e x
  map_add' := by
    intro x y
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.smul_apply, Finset.smul_sum, smul_smul]
public def gradientCoordinateCLM {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →L[ℝ] (Fin n → Q) where
  toLinearMap := gradientCoordinateLinear e
  cont := (gradientCoordinateLinear e).continuous_of_finiteDimensional
theorem gradientMap_norm_le {n s : ℕ} (e : Fin s → Q) (v : CoordinateSpace n s) :
    ‖OAI.Analysis.Calculus.Quaternion.gradientMap e v‖ ≤ ‖gradientCoordinateCLM (n := n) e‖ * ‖v‖ :=
  (gradientCoordinateCLM e).le_opNorm v
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TraceDual ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def traceRight (H : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E (T.comp H).toLinearMap
  map_add' T U := by
    change LinearMap.trace ℝ E
      (T.toLinearMap.comp H.toLinearMap + U.toLinearMap.comp H.toLinearMap) = _
    exact map_add _ _ _
  map_smul' c T := by
    change LinearMap.trace ℝ E (c • T.toLinearMap.comp H.toLinearMap) = _
    exact map_smul _ _ _
theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]
public def symmetricTraceDual {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))
omit [FiniteDimensional ℝ E] in
theorem symmetricTraceDual_isSymmetric {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (symmetricTraceDual b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (symmetricTraceDual b L x) y =
    inner ℝ x (symmetricTraceDual b L y)
  simp only [symmetricTraceDual, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring
theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring
theorem symmetricTraceDual_symbol {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) :
    inner ℝ v (symmetricTraceDual b L v) = L (rankOne ℝ v v) := by
  have hr : (rankOne ℝ v v).toLinearMap.IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_comm x v]
    ring
  have h := symmetricTraceDual_represents b L (rankOne ℝ v v) hr
  have hc : traceRight (rankOne ℝ v v) (symmetricTraceDual b L) =
      traceRight (symmetricTraceDual b L) (rankOne ℝ v v) := by
    change LinearMap.trace ℝ E
      ((symmetricTraceDual b L).toLinearMap * (rankOne ℝ v v).toLinearMap) =
      LinearMap.trace ℝ E
        ((rankOne ℝ v v).toLinearMap * (symmetricTraceDual b L).toLinearMap)
    rw [LinearMap.trace_mul_comm]
  rw [hc, traceRight_rankOne] at h
  exact h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RealOperator ===
section
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
public def operatorCoordinateMatrix {n s : ℕ} :
    (CoordinateSpace n s →L[ℝ] CoordinateSpace n s) →ₗ[ℝ]
      Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ where
  toFun H i j := inner ℝ (H (coordinateVector i)) (coordinateVector j)
  map_add' H K := by
    ext i j
    change inner ℝ ((H + K) (coordinateVector i)) (coordinateVector j) =
      inner ℝ (H (coordinateVector i)) (coordinateVector j) +
        inner ℝ (K (coordinateVector i)) (coordinateVector j)
    simp only [add_apply, inner_add_left]
  map_smul' c H := by
    ext i j
    change inner ℝ ((c • H) (coordinateVector i)) (coordinateVector j) =
      c * inner ℝ (H (coordinateVector i)) (coordinateVector j)
    simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
theorem operatorCoordinateMatrix_fderiv_gradient {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) :
    operatorCoordinateMatrix (fderiv ℝ (gradient f) x) = realHessian f x := by
  ext i j
  exact OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (coordinateVector i) (coordinateVector j)
theorem operatorCoordinateMatrix_rankOne {n s : ℕ} (v : CoordinateSpace n s) :
    operatorCoordinateMatrix (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (coordinateVector i)) (coordinateVector j) = v i * v j
  simp [rankOne_apply, coordinateVector,
    EuclideanSpace.inner_single_right]
public def logOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ • (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)
theorem logOperatorFunctional_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) :
    logOperatorFunctional A H =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) /
        OAI.LinearAlgebra.Moore.mooreDet n A := by
  change (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ *
    OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) = _
  ring
public def logRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (logOperatorFunctional A)
theorem logRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (logRealOperator A).toLinearMap.IsSymmetric :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _
theorem logRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (logRealOperator A v) = logPrincipalSymbol A v := by
  rw [logRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol, logOperatorFunctional_apply,
    operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
  rfl
theorem logRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ logRealOperator (A y)) f x =
      mooreLinearization A f x / OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (logOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x),
    logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hf]
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameSums ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem rankOne_quarter_pair (u v : E) (eps a : ℝ) :
    ((eps + a) / 4) • rankOne ℝ (u + v) (u + v) +
      ((eps - a) / 4) • rankOne ℝ (u - v) (u - v) =
    (eps / 2) • rankOne ℝ u u + (eps / 2) • rankOne ℝ v v +
      (1 / 2 : ℝ) • (a • rankOne ℝ u v) + (1 / 2 : ℝ) • (a • rankOne ℝ v u) := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module
omit [FiniteDimensional ℝ E] in
theorem symmetric_rankOne_sum_transpose {I : Type*} [Fintype I]
    (b : I → E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) :
    (∑ j, ∑ i, a i j • rankOne ℝ (b j) (b i)) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ha j i]
omit [FiniteDimensional ℝ E] in
theorem signed_pair_sum_eq {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i)
    (eps : ℝ) :
    (∑ j, ∑ i, (((eps + a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
      ((eps - a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      (eps * Fintype.card I) • ContinuousLinearMap.id ℝ E +
        ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hdiag1 : (∑ _j : I, ∑ i : I, rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      b.sum_rankOne_eq_id]
  have hdiag2 : (∑ j : I, ∑ _i : I, rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, b.sum_rankOne_eq_id]
  simp_rw [rankOne_quarter_pair, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hdiag1, hdiag2, symmetric_rankOne_sum_transpose b a ha]
  module
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameDecomposition ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]
public def offDiagonal (a : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else a i j
omit [Fintype I] in
theorem offDiagonal_symmetric {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) :
    ∀ i j, offDiagonal a i j = offDiagonal a j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [offDiagonal, h, Ne.symm h, ite_false, ha i j]
omit [FiniteDimensional ℝ E] in
theorem diagonal_offDiagonal_sum (b : I → E) (a : I → I → ℝ) :
    (∑ j, a j j • rankOne ℝ (b j) (b j)) +
      ∑ j, ∑ i, offDiagonal a i j • rankOne ℝ (b i) (b j) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  have hsplit (i j : I) : a i j • rankOne ℝ (b i) (b j) =
      (if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
        offDiagonal a i j • rankOne ℝ (b i) (b j) := by
    by_cases h : i = j
    · subst j; simp [offDiagonal]
    · simp [offDiagonal, h]
  symm
  calc
    (∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j)) =
        ∑ j, ∑ i, ((if i = j then a j j • rankOne ℝ (b j) (b j) else 0) +
          offDiagonal a i j • rankOne ℝ (b i) (b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact hsplit i j
    _ = _ := by simp [Finset.sum_add_distrib]
omit [FiniteDimensional ℝ E] in
theorem signed_frame_decomposition (b : OrthonormalBasis I ℝ E)
    (a : I → I → ℝ) (ha : ∀ i j, a i j = a j i) (eps : ℝ) :
    (∑ j, (a j j - eps * Fintype.card I) • rankOne ℝ (b j) (b j)) +
      (∑ j, ∑ i,
        (((eps + offDiagonal a i j) / 4) • rankOne ℝ (b i + b j) (b i + b j) +
        ((eps - offDiagonal a i j) / 4) • rankOne ℝ (b i - b j) (b i - b j))) =
      ∑ j, ∑ i, a i j • rankOne ℝ (b i) (b j) := by
  rw [signed_pair_sum_eq b (offDiagonal a) (offDiagonal_symmetric ha) eps]
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, b.sum_rankOne_eq_id,
    ← diagonal_offDiagonal_sum b a]
  abel
theorem frame_coefficients_lower {a : I → I → ℝ} {lam eps : ℝ}
    (hdiag : ∀ i, lam ≤ a i i) (hsmall : ∀ i j, |offDiagonal a i j| ≤ eps / 2)
    (hsize : eps * Fintype.card I ≤ lam / 2) :
    (∀ i, lam / 2 ≤ a i i - eps * Fintype.card I) ∧
      (∀ i j, eps / 8 ≤ (eps + offDiagonal a i j) / 4 ∧
        eps / 8 ≤ (eps - offDiagonal a i j) / 4) := by
  constructor
  · intro i; linarith [hdiag i]
  · intro i j
    have h := abs_le.mp (hsmall i j)
    constructor <;> linarith [h.1, h.2]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FiniteBasisCover ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : Set (E →L[ℝ] E) :=
  {A | ∀ i j, i ≠ j → |inner ℝ (b i) (A (b j))| < eps}
omit [FiniteDimensional ℝ E] in
theorem isOpen_frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : IsOpen (frameNeighborhood b eps) := by
  have heq : frameNeighborhood b eps =
      ⋂ i, ⋂ j, {A : E →L[ℝ] E | i ≠ j → |inner ℝ (b i) (A (b j))| < eps} := by
    ext A
    simp [frameNeighborhood]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hc : Continuous (fun A : E →L[ℝ] E ↦ inner ℝ (b i) (A (b j))) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    simpa only [ne_eq, hij, not_false_eq_true, true_implies] using
      isOpen_lt hc.abs (continuous_const : Continuous (fun _ : E →L[ℝ] E ↦ eps))
theorem exists_frameNeighborhood (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, A ∈ frameNeighborhood b eps := by
  let b := hA.eigenvectorBasis rfl
  refine ⟨b, ?_⟩
  intro i j hij
  change |inner ℝ (b i) (A.toLinearMap (b j))| < eps
  have he : A.toLinearMap (b j) = (hA.eigenvalues rfl j : ℝ) • b j :=
    hA.apply_eigenvectorBasis rfl j
  rw [he, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, abs_zero]
  exact heps
theorem finite_basis_cover {K : Set (E →L[ℝ] E)} (hK : IsCompact K)
    (hself : ∀ A ∈ K, A.toLinearMap.IsSymmetric) {eps : ℝ} (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A ∈ K, ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  classical
  obtain ⟨bs, hbs⟩ := hK.elim_finite_subcover (fun b ↦ frameNeighborhood b eps)
    (fun b ↦ isOpen_frameNeighborhood b eps) (by
      intro A hAK
      obtain ⟨b, hb⟩ := exists_frameNeighborhood A (hself A hAK) heps
      exact mem_iUnion.mpr ⟨b, hb⟩)
  refine ⟨bs, ?_⟩
  intro A hAK
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hbs hAK)
  obtain ⟨hb, hAb⟩ := mem_iUnion.mp hb
  exact ⟨b, hb, hAb⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CompactOperators ===
section
open Set InnerProductSpace Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem norm_le_of_nonneg_quadratic (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) {L : ℝ} (hL : 0 ≤ L)
    (hlo : ∀ x, 0 ≤ inner ℝ x (A x))
    (hhi : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) : ‖A‖ ≤ L := by
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hL
  have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  change |inner ℝ (A x) x / ‖x‖ ^ 2| ≤ L
  rw [← real_inner_comm (A x) x, abs_of_nonneg (div_nonneg (hlo x) (sq_nonneg _))]
  exact (div_le_iff₀ hx0).mpr (hhi x)
omit [FiniteDimensional ℝ E] in
theorem isClosed_symmetric_operators :
    IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
  change IsClosed {A : E →L[ℝ] E | ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_eq ((continuous_id.clm_apply continuous_const).inner continuous_const)
    (continuous_const.inner (continuous_id.clm_apply continuous_const))
theorem isCompact_symmetric_norm_ball (L : ℝ) :
    IsCompact (closedBall (0 : E →L[ℝ] E) L ∩
      {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric}) :=
  (isCompact_closedBall _ _).inter_right isClosed_symmetric_operators
theorem finite_basis_uniform_quadratic {L eps : ℝ} (hL : 0 ≤ L) (heps : 0 < eps) :
    ∃ bs : Finset (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ A : E →L[ℝ] E, A.toLinearMap.IsSymmetric →
        (∀ x, 0 ≤ inner ℝ x (A x)) →
        (∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2) →
        ∃ b ∈ bs, A ∈ frameNeighborhood b eps := by
  obtain ⟨bs, hbs⟩ := finite_basis_cover (isCompact_symmetric_norm_ball (E := E) L)
    (fun _ h ↦ h.2) heps
  refine ⟨bs, ?_⟩
  intro A hA hlo hhi
  apply hbs A
  exact ⟨by simpa using norm_le_of_nonneg_quadratic A hA hL hlo hhi, hA⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.Admissible ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionHessian_posDef_on_regular_sublevel {n : ℕ}
    {r ψ F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) :
    ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef := by
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr hreg hψ
    (fun x hx ↦ hpos x (neg_of_mem_interior_regular_sublevel hreg hx))
  have hclosed := equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) hF
    (fun x hx ↦ heq x (neg_of_mem_interior_regular_sublevel hreg hx))
  intro x hx
  apply complexify_posDef_of_posSemidef_mooreDet_pos _ (hpsd x hx)
  rw [hclosed x hx]
  exact hFpos x hx
theorem logRealOperator_norm_le_of_symbol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ v : CoordinateSpace n 4,
      c * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ C * ‖v‖ ^ 2) :
    ‖logRealOperator A‖ ≤ C := by
  apply OAI.Analysis.PDE.Elliptic.norm_le_of_nonneg_quadratic _ (logRealOperator_isSymmetric A) hC
  · intro v
    rw [logRealOperator_symbol]
    exact (mul_nonneg hc (sq_nonneg _)).trans (h v).1
  · intro v
    rw [logRealOperator_symbol]
    exact (h v).2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
public abbrev DistinctPairs (X : Type*) := {p : X × X // p.1 ≠ p.2}
variable (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
public def holderGraph (α : ℝ) : Submodule ℝ ((X →ᵇ F) × (DistinctPairs X →ᵇ F)) where
  carrier := {p | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  zero_mem' := by simp
  add_mem' := by
    intro p r hp hr q
    change (dist q.val.1 q.val.2) ^ α • (p.2 q + r.2 q) =
      (p.1 q.val.1 + r.1 q.val.1) - (p.1 q.val.2 + r.1 q.val.2)
    rw [smul_add, hp q, hr q]
    abel
  smul_mem' := by
    intro c p hp q
    change (dist q.val.1 q.val.2) ^ α • (c • p.2 q) =
      c • p.1 q.val.1 - c • p.1 q.val.2
    rw [smul_comm, hp q, smul_sub]
public abbrev HolderMap (α : ℝ) : Type _ := ↥(holderGraph X F α)
variable {X F}
public def boundedEvaluation (x : X) : (X →ᵇ F) →L[ℝ] F :=
  BoundedContinuousFunction.evalCLM ℝ x
theorem isClosed_holderGraph (α : ℝ) :
    IsClosed (holderGraph X F α : Set ((X →ᵇ F) × (DistinctPairs X →ᵇ F))) := by
  change IsClosed {p : (X →ᵇ F) × (DistinctPairs X →ᵇ F) | ∀ q : DistinctPairs X,
    (dist q.val.1 q.val.2) ^ α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    (((boundedEvaluation q).continuous.comp continuous_snd).const_smul _)
    (((boundedEvaluation q.val.1).continuous.comp continuous_fst).sub
      ((boundedEvaluation q.val.2).continuous.comp continuous_fst))
public instance {α : ℝ} [CompleteSpace F] : CompleteSpace (HolderMap X F α) :=
  (isClosed_holderGraph (X := X) (F := F) α).isComplete.completeSpace_coe
namespace HolderMap
variable {α : ℝ}
public def value (f : HolderMap X F α) : X →ᵇ F := f.val.1
theorem value_norm_le (f : HolderMap X F α) : ‖HolderMap.value f‖ ≤ ‖f‖ :=
  le_max_left _ _
theorem norm_value_le (f : HolderMap X F α) (x : X) : ‖HolderMap.value f x‖ ≤ ‖f‖ :=
  ((HolderMap.value f).norm_coe_le_norm x).trans (HolderMap.value_norm_le f)
theorem norm_sub_le (f : HolderMap X F α) (x y : X) :
    ‖HolderMap.value f x - HolderMap.value f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  let q : DistinctPairs X := ⟨(x, y), hxy⟩
  have hq : (dist x y) ^ α • f.val.2 q = f.val.1 x - f.val.1 y := f.property q
  have hweight : 0 ≤ (dist x y) ^ α := Real.rpow_nonneg dist_nonneg _
  change ‖f.val.1 x - f.val.1 y‖ ≤ _
  rw [← hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  have hbound : ‖f.val.2 q‖ ≤ ‖f‖ :=
    (f.val.2.norm_coe_le_norm q).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hbound hweight).trans_eq (mul_comm _ _)
end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Construct ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
public def differenceQuotient (α : ℝ) (f : X → F) (q : DistinctPairs X) : F :=
  ((dist q.val.1 q.val.2) ^ α)⁻¹ • (f q.val.1 - f q.val.2)
theorem continuous_differenceQuotient {α : ℝ} (hα : 0 ≤ α) {f : X → F}
    (hf : Continuous f) : Continuous (differenceQuotient α f) := by
  have hd : Continuous (fun q : DistinctPairs X ↦ dist q.val.1 q.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hw : Continuous (fun q : DistinctPairs X ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹) :=
    ((Real.continuous_rpow_const hα).comp hd).inv₀
      (fun q ↦ (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne')
  exact hw.smul ((hf.comp continuous_subtype_val.fst).sub
    (hf.comp continuous_subtype_val.snd))
theorem norm_differenceQuotient_le {α C : ℝ} {f : X → F}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) (q : DistinctPairs X) :
    ‖differenceQuotient α f q‖ ≤ C := by
  have hw : 0 < (dist q.val.1 q.val.2) ^ α :=
    Real.rpow_pos_of_pos (dist_pos.mpr q.property) α
  unfold differenceQuotient
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    _ ≤ ((dist q.val.1 q.val.2) ^ α)⁻¹ * (C * (dist q.val.1 q.val.2) ^ α) :=
      mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr hw.le)
    _ = C := by field_simp
namespace HolderMap
public def ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : HolderMap X F α := by
  let q : DistinctPairs X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)
  refine ⟨(f, q), ?_⟩
  intro p
  change (dist p.val.1 p.val.2) ^ α •
      (((dist p.val.1 p.val.2) ^ α)⁻¹ • (f p.val.1 - f p.val.2)) = _
  rw [smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos (dist_pos.mpr p.property) α).ne', one_smul]
theorem value_ofBounded {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    HolderMap.value (HolderMap.ofBounded hα f hf) = f := rfl
theorem norm_ofBounded_le {α : ℝ} (hα : 0 ≤ α) (f : X →ᵇ F) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) :
    ‖HolderMap.ofBounded hα f hf‖ ≤ max ‖f‖ C := by
  change max ‖f‖ ‖BoundedContinuousFunction.ofNormedAddCommGroup
    (differenceQuotient α f) (continuous_differenceQuotient hα f.continuous) C
    (norm_differenceQuotient_le hf)‖ ≤ max ‖f‖ C
  apply max_le_max le_rfl
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC
    (norm_differenceQuotient_le hf)
theorem value_injective {α : ℝ} : Function.Injective (HolderMap.value (X := X) (F := F) (α := α)) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · exact hfg
  · apply BoundedContinuousFunction.ext
    intro q
    have heval (x) : f.val.1 x = g.val.1 x := congrArg (fun h : X →ᵇ F ↦ h x) hfg
    have h : (dist q.val.1 q.val.2) ^ α • f.val.2 q =
        (dist q.val.1 q.val.2) ^ α • g.val.2 q := by
      rw [f.property q, g.property q, heval, heval]
    have hw : (dist q.val.1 q.val.2) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne'
    have hi := congrArg (fun z : F ↦ ((dist q.val.1 q.val.2) ^ α)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi
end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Norm ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
theorem norm_le_of_bounds {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : HolderMap X F α)
    (hv : ∀ x, ‖HolderMap.value f x‖ ≤ C)
    (hh : ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = HolderMap.ofBounded hα (HolderMap.value f) hh := HolderMap.value_injective rfl
  have hb := HolderMap.norm_ofBounded_le hα (HolderMap.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Maps ===
section
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
@[simp] theorem value_zero : HolderMap.value (0 : HolderMap X F α) = 0 := rfl
@[simp] theorem value_add (f g : HolderMap X F α) : HolderMap.value (f + g) = HolderMap.value f + HolderMap.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : HolderMap X F α) : HolderMap.value (c • f) = c • HolderMap.value f := rfl
public def valueLinear : HolderMap X F α →ₗ[ℝ] (X →ᵇ F) where
  toFun := HolderMap.value
  map_add' := HolderMap.value_add
  map_smul' := HolderMap.value_smul
public def valueCLM : HolderMap X F α →L[ℝ] (X →ᵇ F) :=
  (HolderMap.valueLinear (X := X) (F := F) (α := α)).mkContinuous 1 (by
    intro f
    change ‖HolderMap.value f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using HolderMap.value_norm_le f)
@[simp] theorem valueCLM_apply (f : HolderMap X F α) : HolderMap.valueCLM f = HolderMap.value f := rfl
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DerivativeLimit ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem second_fderiv_of_locally_uniform_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ v x = G x ∧ fderiv ℝ (fderiv ℝ v) x = H x := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ ↦ ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hG' (x) (hx : x ∈ Ω) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hH
      (fun k x _ ↦ (((hu k).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x).hasFDerivAt) (fun x hx ↦ hG.tendsto_at hx) hx
  intro x hx
  refine ⟨(hv' x hx).fderiv, ?_⟩
  have he : fderiv ℝ v =ᶠ[𝓝 x] G :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy ↦ (hv' y hy).fderiv)
  exact he.fderiv_eq.trans (hG' x hx).fderiv
theorem contDiffOn_two_of_locally_uniform_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) H atTop Ω) :
    ContDiffOn ℝ 2 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ ↦ ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hG' (x) (hx : x ∈ Ω) : HasFDerivAt G (H x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hH
      (fun k x _ ↦ (((hu k).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) x).hasFDerivAt) (fun x hx ↦ hG.tendsto_at hx) hx
  have hHcont : ContinuousOn H Ω := hH.continuousOn (Frequently.of_forall (fun k ↦
    ((((hu k).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous).continuousOn))
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hHcont.congr (fun x hx ↦ (hG' x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv' x hx).fderiv)⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidEquation ===
section
open Filter Set
open scoped Matrix Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem complexify_trace_eq_zero_of_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : (OAI.LinearAlgebra.Moore.complexify A).trace.re = 0 := by
  have hdiag (i : Fin n) : (A i i).re = 0 := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) Q ↦ (B i i).re) hA
    simp at h
    linarith
  rw [OAI.LinearAlgebra.Moore.complexify_trace_real]
  simp only [hdiag, Finset.sum_const_zero, mul_zero]
theorem mooreDifferential_skew_congruence {n : ℕ} (H A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) : OAI.LinearAlgebra.Moore.mooreDifferential n H (Aᴴ * H + H * A) = 0 := by
  have hAt : (Aᴴ)ᴴ = -(Aᴴ) := by
    rw [Matrix.conjTranspose_conjTranspose, hA, neg_neg]
  have h := OAI.LinearAlgebra.Moore.mooreDifferential_congruence n H Aᴴ
  rw [complexify_trace_eq_zero_of_skew Aᴴ hAt] at h
  simpa only [Matrix.conjTranspose_conjTranspose, zero_mul] using h
theorem mooreLinearization_rigid_eq {n : ℕ} {ψ F : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (e : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q)
    (hA : Aᴴ = -A) {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (affineDerivative ψ e (realMatrixAction (realRepresentation A))) x =
      affineDerivative F e (realMatrixAction (realRepresentation A)) x := by
  have hc : OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x * A + Aᴴ * quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = 0 := by
    simpa only [add_comm] using mooreDifferential_skew_congruence (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) A hA
  unfold mooreLinearization
  rw [quaternionHessian_affineDerivative hψ, add_assoc, OAI.LinearAlgebra.Moore.mooreDifferential_add, hc, add_zero]
  exact mooreLinearization_directional_eq hψ
    (e + realMatrixAction (realRepresentation A) x) hF heq
theorem mooreLinearization_rigid_eq_on_open {n : ℕ} {ψ F : CoordinateSpace n 4 → ℝ}
    (hψ : ContDiff ℝ 3 ψ) {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℝ F Ω)
    (heq : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (e : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q) (hA : Aᴴ = -A)
    {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (affineDerivative ψ e (realMatrixAction (realRepresentation A))) x =
      affineDerivative F e (realMatrixAction (realRepresentation A)) x := by
  apply mooreLinearization_rigid_eq hψ e A hA ((hF x hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidBounds ===
section
open Filter Set
open scoped Topology ComplexOrder Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem affineDerivative_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) (A : E →L[ℝ] E) :
    affineDerivative (fun y ↦ f y + g y) e A =
      fun y ↦ affineDerivative f e A y + affineDerivative g e A y := by
  funext x
  have hd : fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  unfold affineDerivative
  rw [hd]
  rfl
theorem mooreDifferential_abs_le_identity {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (C : ℝ)
    (hplus : (OAI.LinearAlgebra.Moore.complexify (D + C • 1)).PosSemidef)
    (hminus : (OAI.LinearAlgebra.Moore.complexify ((-1 : ℝ) • D + C • 1)).PosSemidef) :
    |OAI.LinearAlgebra.Moore.mooreDifferential n A D| ≤ C * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := by
  have hp := OAI.LinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A (D + C • 1) hA hplus
  have hm := OAI.LinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A ((-1 : ℝ) • D + C • 1) hA hminus
  simp only [OAI.LinearAlgebra.Moore.mooreDifferential_add, OAI.LinearAlgebra.Moore.mooreDifferential_smul] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem mooreLinearization_rigid_remainder {n : ℕ}
    {B₀ u F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
      (affineDerivative u e (realMatrixAction (realRepresentation R))) x =
      affineDerivative F e (realMatrixAction (realRepresentation R)) x -
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x := by
  have hid := mooreLinearization_rigid_eq (hB₀.add hu) e R hR hF heq
  rw [affineDerivative_add (hB₀.differentiable (by norm_num))
    (hu.differentiable (by norm_num))] at hid
  have hb : ContDiff ℝ 2 (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  have hh : ContDiff ℝ 2 (affineDerivative u e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hu (by norm_num) _ _
  have hadd := mooreLinearization_add_smul
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z)) hb hh 1 x
  simp only [one_smul, one_mul] at hadd
  rw [hadd] at hid
  linarith
theorem mooreLinearization_rigid_forcing {n : ℕ}
    {B₀ u F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) {κ L K : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hA : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef)
    (htrace : κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1)
    (hFbound : |affineDerivative F e (realMatrixAction (realRepresentation R)) x| ≤ L)
    (hplus : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x + K • 1)).PosSemidef)
    (hminus : (OAI.LinearAlgebra.Moore.complexify ((-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x + K • 1)).PosSemidef) :
    |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
      (affineDerivative u e (realMatrixAction (realRepresentation R))) x| ≤
      (L / κ + K) * OAI.LinearAlgebra.Moore.mooreDifferential n
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x
  let D := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
    (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x
  have hDb : |OAI.LinearAlgebra.Moore.mooreDifferential n A D| ≤ K * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 :=
    mooreDifferential_abs_le_identity A D hA K hplus hminus
  have hLb : L ≤ (L / κ) * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := by
    have h := mul_le_mul_of_nonneg_left htrace (div_nonneg hL hκ.le)
    rwa [div_mul_cancel₀ _ hκ.ne'] at h
  rw [mooreLinearization_rigid_remainder hB₀ hu e R hR hF heq]
  calc
    _ ≤ |affineDerivative F e (realMatrixAction (realRepresentation R)) x| +
        |OAI.LinearAlgebra.Moore.mooreDifferential n A D| := by
      simpa only [A, D, mooreLinearization, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (affineDerivative F e (realMatrixAction (realRepresentation R)) x)
          0 (OAI.LinearAlgebra.Moore.mooreDifferential n A D))
    _ ≤ L + K * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := add_le_add hFbound hDb
    _ ≤ (L / κ) * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 + K * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 :=
      add_le_add hLb le_rfl
    _ = _ := by ring
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.FixedData ===
section
open Set Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
private theorem continuous_complex_pair {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x ↦ (⟨f x, g x⟩ : ℂ)) =
      (fun x ↦ (f x : ℂ) + (g x : ℂ) * Complex.I) := by
    funext x
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)
theorem continuous_complexify_map {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : Continuous A) :
    Continuous (fun x ↦ OAI.LinearAlgebra.Moore.complexify (A x)) := by
  apply continuous_pi
  rintro ⟨i, α⟩
  apply continuous_pi
  rintro ⟨j, β⟩
  have ha : Continuous (fun x ↦ A x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  fin_cases α <;> fin_cases β
  · exact continuous_complex_pair (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_imJ.comp ha) (Quaternion.continuous_imK.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_imJ.comp ha).neg (Quaternion.continuous_imK.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha).neg
theorem complexify_shift_posSemidef {n : ℕ} (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) {K : ℝ} (hK : ‖OAI.LinearAlgebra.Moore.complexify D‖ ≤ K) :
    (OAI.LinearAlgebra.Moore.complexify (D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef ∧
    (OAI.LinearAlgebra.Moore.complexify (-D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef := by
  have hself : IsSelfAdjoint (OAI.LinearAlgebra.Moore.complexify D) := OAI.LinearAlgebra.Moore.complexify_isHermitian hD
  have hupper : OAI.LinearAlgebra.Moore.complexify D ≤ ‖OAI.LinearAlgebra.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.le_algebraMap_norm_self
  have hlower : -(‖OAI.LinearAlgebra.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)) ≤ OAI.LinearAlgebra.Moore.complexify D := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.neg_algebraMap_norm_le_self
  have hm : ‖OAI.LinearAlgebra.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) ≤ K • 1 :=
    smul_le_smul_of_nonneg_right hK (Matrix.PosSemidef.one.nonneg)
  have hneg : OAI.LinearAlgebra.Moore.complexify (-D) = -OAI.LinearAlgebra.Moore.complexify D := by
    simpa only [neg_one_smul] using OAI.LinearAlgebra.Moore.complexify_real_smul (-1 : ℝ) D
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
    have h := sub_nonneg.mpr ((neg_le_neg hm).trans hlower)
    simpa only [sub_neg_eq_add] using h
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [OAI.LinearAlgebra.Moore.complexify_add, hneg, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
    have h := sub_nonneg.mpr (hupper.trans hm)
    simpa only [sub_eq_add_neg, add_comm] using h
theorem exists_fixed_hessian_bound {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x +
        K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef ∧
      (OAI.LinearAlgebra.Moore.complexify (-quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x +
        K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef := by
  have hc : Continuous (fun x ↦ ‖OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hf)).norm
  obtain ⟨C, hC⟩ := hS.bddAbove_image hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  apply complexify_shift_posSemidef _ (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hf.contDiffAt)
  have h := hC (mem_image_of_mem _ hx)
  have hmax : C ≤ max C 0 := le_max_left _ _
  linarith
theorem exists_uniform_rigid_forcing {n : ℕ} {B₀ F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hR : Rᴴ = -R) {S : Set (CoordinateSpace n 4)} (hS : IsCompact S)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u e (realMatrixAction (realRepresentation R))) x| ≤
        C * OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨K, hK, hKH⟩ := exists_fixed_hessian_bound hXB hS
  have hXF : ContDiff ℝ 0 (affineDerivative F e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hF (by norm_num) _ _
  obtain ⟨L₀, hL₀⟩ := hS.bddAbove_image hXF.continuous.abs.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLF : ∀ x ∈ S, |affineDerivative F e (realMatrixAction (realRepresentation R)) x| ≤ L := by
    intro x hx
    have h := hL₀ (mem_image_of_mem _ hx)
    have hm : L₀ ≤ max L₀ 0 := le_max_left _ _
    dsimp [L]
    linarith
  refine ⟨L / κ + K, by positivity, ?_⟩
  intro u hu x hx hA htrace heq
  obtain ⟨hp, hm⟩ := hKH x hx
  exact mooreLinearization_rigid_forcing hB₀ hu e R hR
    ((hF.differentiable (by norm_num)) x) heq hκ hL.le hA htrace (hLF x hx) hp
    (by simpa only [neg_one_smul] using hm)
end OAI.Analysis.PDE.Dirichlet
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m9 : Prop := ∀ n M : ℕ, (OAI.Analysis.Fourier.WavePackets.frequencyBox n M).card = (2 * M + 1) ^ n
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m9
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 => h a0 a1 a2 a3 a4 a5 a6 a7 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
