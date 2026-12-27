import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Energy.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Energy
open Matrix Set _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder
theorem continuous_integrableOn_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {S : Set E} (hb : Bornology.IsBounded S)
    {f : E → ℝ} (hf : Continuous f) : IntegrableOn f S := by
  have hk : IsCompact (closure S) := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hb.closure
  exact (hf.continuousOn.integrableOn_compact hk).mono_set subset_closure
public def determinantMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)
public def determinantSegmentEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
    OAI.LinearAlgebra.Moore.mooreDet n (t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
      (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)
public def cofactorBackgroundMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)
section HessianContinuity
open scoped Matrix.Norms.Elementwise
theorem continuous_quaternionHessian_three {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) :=
  (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ).continuous
end HessianContinuity
theorem continuous_mass_integrand {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) (hu : Continuous u) :
    Continuous (fun x ↦ (-u x) * OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
  hu.neg.mul ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian_three e hψ))
theorem continuous_background_integrand {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (fun x ↦ (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hAc : Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)) :=
    continuous_quaternionHessian_three e (hB.add hu)
  have hDc : Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B) :=
    continuous_quaternionHessian_three e hB
  have hpair : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ↦
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) :=
    hAc.prodMk hDc
  have hd : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ↦ OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp hpair
  exact hu.continuous.neg.mul hd
theorem hessian_sum {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [one_smul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu 1 x
theorem hessian_segment {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x =
      t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
        (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x := by
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu, hessian_sum e hB hu]
  rw [smul_add, sub_smul, one_smul]; abel
theorem determinantSegmentEnergy_eq_potential_integral {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) :
    determinantSegmentEnergy e S B u =
      ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x) := by
  simp_rw [hessian_segment e hB hu]
  rfl
theorem cofactor_background_bound {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (hpos : ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x)).PosSemidef) :
    cofactorBackgroundMass e S B u ≤
      (n : ℝ) * determinantMass e S (fun y ↦ B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.LinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
          (n : ℝ) * OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.LinearAlgebra.Moore.mooreDifferential_add,
        ← hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.LinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := OAI.Analysis.PDE.Green.moore_cofactor_energy_bounded_nonneg e hS hb hnull (hB.add hu)
    (hu.of_le (by norm_num)) hz hpos
  change 0 ≤ ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg
theorem determinant_segment_energy_formula {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) :
    determinantSegmentEnergy e S B u =
      -(determinantMass e S (fun y ↦ B y + u y) u / ((n : ℝ) + 3) +
        cofactorBackgroundMass e S B u / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y)
  let D := OAI.Analysis.PDE.Dirichlet.quaternionHessian e B
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have he : determinantSegmentEnergy e S B u =
      ∫ x in S, -(((-u x) * OAI.LinearAlgebra.Moore.mooreDet (n + 2) (A x)) / ((n : ℝ) + 3) +
        ((-u x) * OAI.LinearAlgebra.Moore.mooreDifferential (n + 2) (A x) (D x)) /
          (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
    apply setIntegral_congr_fun hS
    intro x hx
    dsimp only
    obtain ⟨w,hw⟩ := hrank x hx
    change u x * (∫ t in (0 : ℝ)..1, OAI.LinearAlgebra.Moore.mooreDet (n + 2) (t • A x + (1-t) • D x)) = _
    have hw' : D x = OAI.Analysis.Calculus.Quaternion.outer w := hw
    rw [hw', OAI.LinearAlgebra.Moore.integral_mooreDet_outer_segment]
    ring
  rw [he, integral_neg, integral_add (hXi.div_const _) (hYi.div_const _),
    integral_div, integral_div]
  rfl
theorem determinant_energy_comparison {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x ∈ frontier S, u x = 0) (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) :
    ((n : ℝ) + 1) / ((n : ℝ) + 3) *
        determinantMass e S (fun y ↦ B y + u y) u ≤
      determinantMass e S (fun y ↦ B y + u y) u + determinantSegmentEnergy e S B u ∧
      determinantMass e S (fun y ↦ B y + u y) u + determinantSegmentEnergy e S B u ≤
        determinantMass e S (fun y ↦ B y + u y) u := by
  let X := determinantMass e S (fun y ↦ B y + u y) u
  let Y := cofactorBackgroundMass e S B u
  have hX : 0 ≤ X := by
    apply setIntegral_nonneg hS.measurableSet
    intro x hx
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos x hx))
  have hY : 0 ≤ Y := by
    apply setIntegral_nonneg hS.measurableSet
    intro x hx
    obtain ⟨w,hw⟩ := hrank x hx
    rw [hw]
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.LinearAlgebra.Moore.mooreDifferential_outer_nonneg _ w (hpos x hx))
  have hYX : Y ≤ ((n : ℝ) + 2) * X := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      cofactor_background_bound e hS hb hnull hB hu hz hpos
  have hdim : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hc := segment_energy_comparison (n + 1) hX hY (by rw [hdim]; exact hYX)
  dsimp only at hc
  rw [integral_segment] at hc
  have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hn] at hc
  change _ ≤ X + determinantSegmentEnergy e S B u ∧
    X + determinantSegmentEnergy e S B u ≤ X
  rw [determinant_segment_energy_formula e hS.measurableSet hb hB hu hrank]
  have hn3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  have hn2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hn3, hn2] at hc
  simpa only [X, Y] using hc
theorem determinantMass_of_equation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : MeasurableSet S)
    (ψ u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (lam : ℝ)
    (heq : ∀ x ∈ S, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) = lam * μ x) :
    determinantMass e S ψ u = lam * ∫ x in S, (-u x) * μ x := by
  rw [determinantMass, ← integral_const_mul]
  apply setIntegral_congr_fun hS
  intro x hx
  dsimp only
  rw [heq x hx]
  ring
theorem scaled_energy_comparison {a X R lam : ℝ} (hlam : 0 < lam)
    (h : a * (lam * X) ≤ lam * X + R ∧ lam * X + R ≤ lam * X) :
    a * X ≤ X + R / lam ∧ X + R / lam ≤ X := by
  have he : lam * (R / lam) = R := by field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hlam).mp
    nlinarith [h.1]
  · apply (mul_le_mul_iff_left₀ hlam).mp
    nlinarith [h.2]
theorem normalized_determinant_energy_comparison {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {B u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x ∈ frontier S, u x = 0) (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w) {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ S,
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) = lam * μ x) :
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have h := determinant_energy_comparison e hS hb hnull hB hu hz hu0 hpos hrank
  rw [determinantMass_of_equation e hS.measurableSet _ _ _ lam heq] at h
  exact scaled_energy_comparison hlam h
end OAI.Analysis.PDE.Energy
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Square ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem hasDerivAt_complexDet_invertible {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * N).trace) t := by
  let F : ℝ → Matrix I I ℂ := fun s ↦ (M t)⁻¹ * M s
  have hF : F t = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hdF (i j : I) : HasDerivAt (fun s ↦ F s i j) (((M t)⁻¹ * N) i j) t := by
    simpa only [F, Matrix.mul_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ (h k j).const_mul ((M t)⁻¹ i k))
  have hd := (hasDerivAt_complexDet_identity F _ t hF hdF).const_mul (M t).det
  have he (s : ℝ) : (M t).det * (F s).det = (M s).det := by
    rw [← Matrix.det_mul]
    simp only [F, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [he] using hd
theorem mooreDet_sq_eq_complexify_det_of_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    mooreDet n A ^ 2 = (complexify A).det.re := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (isHermitian_of_complexify hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : complexify (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • complexify A := by
    simp only [B, D, complexify_add, complexify_real_smul, complexify_sub, complexify_one,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (B t)).PosDef := by
    rw [hBform]
    exact complex_posDef_segment_identity hA ht
  let f : ℝ → ℝ := fun t ↦ mooreDet n (B t) ^ 2 / (complexify (B t)).det.re
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hm : HasDerivAt (fun s ↦ mooreDet n (B s))
        (mooreDet n (B t) * (((complexify (B t))⁻¹ * complexify D).trace.re / 2)) t := by
      convert! hasDerivAt_mooreDet_affine 1 D t using 1
      exact (mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD).symm
    have he (i j : Fin n × Fin 2) :
        HasDerivAt (fun s ↦ complexify (B s) i j) (complexify D i j) t := by
      simp only [B, complexify_add, complexify_real_smul, Matrix.add_apply, Matrix.smul_apply]
      convert! (hasDerivAt_const t (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (complexify D i j)) using 1
      simp
    have hc := hasDerivAt_complexDet_invertible (fun s ↦ complexify (B s))
      (complexify D) t (hBpos t ht).det_pos.ne' he
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s ↦ (complexify (B s)).det.re)
      ((complexify (B t)).det * ((complexify (B t))⁻¹ * complexify D).trace).re t at hr
    rw [Complex.mul_re, complexify_det_real, zero_mul, sub_zero] at hr
    have hden : (complexify (B t)).det.re ≠ 0 := (hBpos t ht).det_pos.1.ne'
    change HasDerivAt (fun s ↦ mooreDet n (B s) ^ 2 / (complexify (B s)).det.re) 0 t
    convert! (hm.pow 2).div hr hden using 1
    simp only [Pi.pow_apply]
    field_simp
    ; ring
  have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (C := 0) (fun _ _ ↦ by simp) (by simp) (by simp)
  have h10 : f 1 = f 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hnorm) (norm_nonneg _)))
  have hratio : mooreDet n A ^ 2 / (complexify A).det.re = 1 := by
    simpa [f, B, D, mooreDet_identity, complexify_one] using h10
  exact (div_eq_one_iff_eq (hA.det_pos.1.ne')).mp hratio
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Blocks ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder
public def normalSplit (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv := by intro i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv := by rintro (a | i); cases a; rfl; rfl
public def complexNormalSplit (n : ℕ) :
    Fin (n + 1) × Fin 2 ≃ (Unit × Fin 2) ⊕ (Fin n × Fin 2) :=
  (Equiv.prodCongr (normalSplit n) (Equiv.refl (Fin 2))).trans
    (Equiv.sumProdDistrib Unit (Fin n) (Fin 2))
public def normalBlock {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  (Matrix.fromBlocks A B C D).submatrix (normalSplit n) (normalSplit n)
@[simp] theorem normalBlock_zero_zero {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : normalBlock A B C D 0 0 = A () () := rfl
@[simp] theorem normalBlock_zero_succ {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (j : Fin n) :
    normalBlock A B C D 0 j.succ = B () j := rfl
@[simp] theorem normalBlock_succ_zero {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i : Fin n) :
    normalBlock A B C D i.succ 0 = C i () := rfl
@[simp] theorem normalBlock_succ_succ {n : ℕ} (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (i j : Fin n) :
    normalBlock A B C D i.succ j.succ = D i j := rfl
theorem complexify_one_generic {I : Type*} [DecidableEq I] :
    complexify (1 : Matrix I I (Quaternion ℝ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]
theorem normalBlock_mul {n : ℕ}
    (A E : Matrix Unit Unit (Quaternion ℝ))
    (B F : Matrix Unit (Fin n) (Quaternion ℝ))
    (C G : Matrix (Fin n) Unit (Quaternion ℝ))
    (D H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalBlock A B C D * normalBlock E F G H =
      normalBlock (A * E + B * G) (A * F + B * H)
        (C * E + D * G) (C * F + D * H) := by
  unfold normalBlock
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
theorem normalBlock_star {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (normalBlock A B C D)ᴴ = normalBlock Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [normalBlock, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
theorem normalBlock_one (n : ℕ) :
    normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) 0 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  simp [normalBlock, Matrix.fromBlocks_one]
theorem complexify_normalBlock {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify (normalBlock A B C D) =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).submatrix
        (complexNormalSplit n) (complexNormalSplit n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl
theorem complexify_normalBlock_det {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock A B C D)).det =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).det := by
  rw [complexify_normalBlock, Matrix.det_submatrix_equiv_self]
theorem complexify_normalBlock_upper_det {n : ℕ}
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).det = 1 := by
  rw [complexify_normalBlock_det, complexify_one_generic, complexify_one_generic,
    complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp
public def normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (s • (1 : Matrix Unit Unit (Quaternion ℝ))) 0 0 D
theorem normalDiagonal_isHermitian {n : ℕ} (s : ℝ)
    {D : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hD : D.IsHermitian) :
    (normalDiagonal s D).IsHermitian := by
  rw [Matrix.IsHermitian, normalDiagonal, normalBlock_star]
  simp only [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  rw [hD]
theorem normalDiagonal_quaternionForm {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin (n + 1) → Quaternion ℝ) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (normalDiagonal s D) z).re =
      s * Quaternion.normSq (z 0) + (OAI.Analysis.PDE.Dirichlet.quaternionForm D (fun i ↦ z i.succ)).re := by
  have h : OAI.Analysis.PDE.Dirichlet.quaternionForm (normalDiagonal s D) z =
      star (z 0) * (s • (1 : Quaternion ℝ)) * z 0 +
        OAI.Analysis.PDE.Dirichlet.quaternionForm D (fun i ↦ z i.succ) := by
    simp [OAI.Analysis.PDE.Dirichlet.quaternionForm, Fin.sum_univ_succ, normalDiagonal]
  rw [h]
  change (star (z 0) * (s • (1 : Quaternion ℝ)) * z 0).re + _ = _
  congr 1
  simp [Quaternion.star_mul_self]
theorem complexify_normalDiagonal_posDef {n : ℕ} {s : ℝ}
    (hs : 0 < s) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) : (complexify (normalDiagonal s D)).PosDef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posDef_iff (normalDiagonal_isHermitian s hDH)).mpr
  intro z hz
  rw [normalDiagonal_quaternionForm]
  have hn : 0 ≤ s * Quaternion.normSq (z 0) := mul_nonneg hs.le Quaternion.normSq_nonneg
  have ht := (complexify_posSemidef_iff hDH).mp hD.posSemidef (fun i ↦ z i.succ)
  by_cases htail : (fun i : Fin n ↦ z i.succ) = 0
  · have hz0 : z 0 ≠ 0 := by
      intro he
      apply hz
      funext i
      refine Fin.cases he (fun j ↦ ?_) i
      exact congrFun htail j
    have hp : 0 < Quaternion.normSq (z 0) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hz0))
    exact add_pos_of_pos_of_nonneg (mul_pos hs hp) ht
  · exact add_pos_of_nonneg_of_pos hn ((complexify_posDef_iff hDH).mp hD _ htail)
theorem complexify_normalDiagonal_one_det {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalDiagonal 1 D)).det = (complexify D).det := by
  unfold normalDiagonal
  rw [one_smul, complexify_normalBlock_det, complexify_one_generic,
    complexify_zero, complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp
theorem mooreDet_normalDiagonal_one {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal 1 D) = mooreDet n D := by
  have hp := complexify_normalDiagonal_posDef (by norm_num : (0 : ℝ) < 1) D hD
  have hsq := mooreDet_sq_eq_complexify_det_of_posDef (normalDiagonal 1 D) hp
  rw [complexify_normalDiagonal_one_det] at hsq
  have hsqD := mooreDet_sq_eq_complexify_det_of_posDef D hD
  have ha := mooreDet_pos_of_complexify_posDef (normalDiagonal 1 D) hp
  have hb := mooreDet_pos_of_complexify_posDef D hD
  nlinarith
theorem normalDiagonal_add_coordinate {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalDiagonal s D = normalDiagonal 0 D + s • coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [normalDiagonal, coordinateProjector]
theorem mooreDet_normalDiagonal_zero {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    mooreDet (n + 1) (normalDiagonal 0 D) = 0 := by
  apply mooreDet_zero_of_normalized_kernel (n + 1) (normalDiagonal 0 D)
    (normalDiagonal_isHermitian 0 hD) (Pi.single 0 1) 0 (by simp)
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, normalDiagonal]
theorem mooreDet_normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal s D) = s * mooreDet n D := by
  have h0 := mooreDet_normalDiagonal_zero D (isHermitian_of_complexify hD.isHermitian)
  have h1 : normalDiagonal 0 D + coordinateProjector (n + 1) 0 = normalDiagonal 1 D := by
    simpa using (normalDiagonal_add_coordinate 1 D).symm
  rw [normalDiagonal_add_coordinate, mooreDet_add_coordinate, h0, h1,
    mooreDet_normalDiagonal_one D hD]
  ring
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Schur ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder
public def quaternionColumn {n : ℕ} (c : Fin n → Quaternion ℝ) :
    Matrix (Fin n) Unit (Quaternion ℝ) := fun i _ ↦ c i
public def hermitianBlock {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (ell • (1 : Matrix Unit Unit (Quaternion ℝ)))
    (quaternionColumn c)ᴴ (quaternionColumn c) D
public def normalShear {n : ℕ} (B : Matrix Unit (Fin n) (Quaternion ℝ)) :=
  normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
    (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))
theorem hermitianBlock_reconstruct {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A = hermitianBlock (A 0 0).re (fun i ↦ A i.succ 0) (A.submatrix Fin.succ Fin.succ) := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · change A 0 0 = (A 0 0).re • (1 : Quaternion ℝ)
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
    exact Quaternion.star_eq_self.mp (congrFun (congrFun hA 0) 0)
  · change A 0 j.succ = star (A j.succ 0)
    exact (congrFun (congrFun hA 0) j.succ).symm
  · rfl
  · rfl
theorem normalShear_congruence {n : ℕ} (s : ℝ)
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalShear B * normalDiagonal s D * (normalShear B)ᴴ =
      normalBlock (s • 1 + B * D * Bᴴ) (B * D) (D * Bᴴ) D := by
  simp only [normalShear, normalDiagonal, normalBlock_star, normalBlock_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
theorem quaternionColumn_pairing {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c : Fin n → Quaternion ℝ) :
    ((quaternionColumn c)ᴴ * C * quaternionColumn c) () () = OAI.Analysis.PDE.Dirichlet.quaternionForm C c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quaternionColumn,
    OAI.Analysis.PDE.Dirichlet.quaternionForm, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem singleton_hermitian_eq_real (A : Matrix Unit Unit (Quaternion ℝ))
    (hA : A.IsHermitian) : A = (A () ()).re • 1 := by
  have hs : star (A () ()) = A () () := congrFun (congrFun hA ()) ()
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  change A () () = (A () ()).re • (1 : Quaternion ℝ)
  rw [← Quaternion.coe_mul_eq_smul, mul_one]
  exact Quaternion.star_eq_self.mp hs
theorem quaternionColumn_pairing_real {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (c : Fin n → Quaternion ℝ) :
    (quaternionColumn c)ᴴ * C * quaternionColumn c = (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re • 1 := by
  rw [← quaternionColumn_pairing]
  apply singleton_hermitian_eq_real
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC, Matrix.mul_assoc]
theorem hermitianBlock_schur_congruence {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hC : C.IsHermitian) (hDC : D * C = 1) (hCD : C * D = 1) :
    normalShear ((quaternionColumn c)ᴴ * C) *
      normalDiagonal (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) D *
        (normalShear ((quaternionColumn c)ᴴ * C))ᴴ = hermitianBlock ell c D := by
  rw [normalShear_congruence]
  have hr : ((quaternionColumn c)ᴴ * C) * D = (quaternionColumn c)ᴴ := by
    rw [Matrix.mul_assoc, hCD, Matrix.mul_one]
  have hl : D * ((quaternionColumn c)ᴴ * C)ᴴ = quaternionColumn c := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
      ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  rw [hr, hl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
    ← Matrix.mul_assoc, quaternionColumn_pairing_real C hC c]
  rw [← add_smul, sub_add_cancel]
  rfl
theorem mooreDet_hermitianBlock {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    mooreDet (n + 1) (hermitianBlock ell c D) =
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) * mooreDet n D := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have h := mooreDet_congruence (n + 1)
    (normalDiagonal (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) D)
    (normalShear ((quaternionColumn c)ᴴ * C))
  rw [hermitianBlock_schur_congruence ell c D C hC hDC hCD] at h
  rw [normalShear, complexify_normalBlock_upper_det, Complex.one_re, one_mul,
    mooreDet_normalDiagonal _ D hD] at h
  exact h
theorem hermitianBlock_normal_entry {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    ell = mooreDet (n + 1) (hermitianBlock ell c D) / mooreDet n D +
      (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re := by
  rw [mooreDet_hermitianBlock ell c D C hD hDC hCD]
  have hm : mooreDet n D ≠ 0 := (mooreDet_pos_of_complexify_posDef D hD).ne'
  field_simp
  ring
theorem hermitianBlock_add_coordinate {n : ℕ} (ell t : ℝ)
    (c : Fin n → Quaternion ℝ) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    hermitianBlock ell c D + t • coordinateProjector (n + 1) 0 =
      hermitianBlock (ell + t) c D := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [hermitianBlock, coordinateProjector, add_smul]
theorem mooreCofactor_hermitianBlock_normal {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  rw [mooreCofactor_diag]
  have he := hermitianBlock_add_coordinate ell 1 c D
  simp only [one_smul] at he
  rw [he, mooreDet_hermitianBlock _ _ D C hD hDC hCD,
    mooreDet_hermitianBlock _ _ D C hD hDC hCD]
  ring
theorem complexify_normalDiagonal_zero_posSemidef {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosSemidef) :
    (complexify (normalDiagonal 0 D)).PosSemidef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posSemidef_iff (normalDiagonal_isHermitian 0 hDH)).mpr
  intro z
  rw [normalDiagonal_quaternionForm, zero_mul, zero_add]
  exact (complexify_posSemidef_iff hDH).mp hD _
theorem complexify_schur_remainder_posSemidef {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    (complexify (hermitianBlock ell c D -
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) • coordinateProjector (n + 1) 0)).PosSemidef := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have he : hermitianBlock ell c D -
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) • coordinateProjector (n + 1) 0 =
        hermitianBlock (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re c D := by
    rw [sub_eq_add_neg, ← neg_smul, hermitianBlock_add_coordinate]
    congr 1
    ring
  rw [he, ← hermitianBlock_schur_congruence _ c D C hC hDC hCD, sub_self,
    complexify_mul, complexify_mul, complexify_star]
  exact (complexify_normalDiagonal_zero_posSemidef D hD.posSemidef).mul_mul_conjTranspose_same _
theorem realTrace_mul_nonneg {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hB : (complexify B).PosSemidef) :
    0 ≤ realTrace (A * B) := by
  have h := complex_trace_mul_nonneg hA hB
  rw [← complexify_mul, complexify_trace_real] at h
  change 0 ≤ (∑ i, (A * B) i i).re
  simpa only [quaternion_re_sum] using (show 0 ≤ ∑ i, ((A * B) i i).re by linarith)
theorem realTrace_mul_coordinate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    realTrace (A * coordinateProjector n k) = (A k k).re := by
  rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]
theorem schur_trace_inequality {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) * (A 0 0).re ≤
      realTrace (A * hermitianBlock ell c D) := by
  have hp := realTrace_mul_nonneg A _ hA
    (complexify_schur_remainder_posSemidef ell c D C hD hDC hCD)
  rw [Matrix.mul_sub, realTrace_sub, Matrix.mul_smul, realTrace_smul,
    realTrace_mul_coordinate] at hp
  linarith
theorem schur_determinant_energy_inequality {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef)
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hdet : mooreDet n D = lambda * (A 0 0).re) :
    mooreDet (n + 1) (hermitianBlock ell c D) ≤
      lambda * realTrace (A * hermitianBlock ell c D) := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  have hp := mul_le_mul_of_nonneg_left
    (schur_trace_inequality A hA ell c D C hD hDC hCD) hlambda
  rw [mooreDet_hermitianBlock ell c D C hD hDC hCD, hdet]
  nlinarith
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Energy.CurrentInequality ===
section
noncomputable section
namespace OAI.Analysis.PDE.Energy
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem current_hessian_energy_inequality {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hD : (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ)).PosDef)
    {lam : ℝ} (hlam : 0 < lam)
    (hdet : OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ) = lam * (A 0 0).re)
    (hann : OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0) :
    lam⁻¹ * OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) ≤
      OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  let Q := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x
  have hQ : Q.IsHermitian := OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add hu).contDiffAt
  have hs := OAI.LinearAlgebra.Moore.schur_determinant_energy_inequality A hA (Q 0 0).re (fun i => Q i.succ 0)
    (Q.submatrix Fin.succ Fin.succ) hD lam hlam.le hdet
  rw [← OAI.LinearAlgebra.Moore.hermitianBlock_reconstruct Q hQ] at hs
  change OAI.LinearAlgebra.Moore.mooreDet (n + 1) Q ≤ lam * OAI.LinearAlgebra.Moore.realTrace (A * Q) at hs
  have hpair : OAI.LinearAlgebra.Moore.realTrace (A * Q) = OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
    dsimp only [Q]
    rw [hessian_sum e hB hu, Matrix.mul_add, OAI.LinearAlgebra.Moore.realTrace_add, hann, zero_add]
  rw [hpair] at hs
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hlam).mpr (by simpa only [mul_comm] using hs)
end OAI.Analysis.PDE.Energy
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.MatrixBounds ===
section
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem complex_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    A.det.re ≤ A.trace.re ^ Fintype.card ι := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  have ht : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  rw [hd, ht]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤ ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j :=
      Finset.prod_le_prod (fun i _ ↦ hA.eigenvalues_nonneg i)
        (fun i _ ↦ Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i))
    _ = (∑ i, hA.isHermitian.eigenvalues i) ^ Fintype.card ι := by simp
theorem complex_inverse_trace_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) (hAB : A * B = 1)
    {M : ℝ} (hM : A.det.re ≤ M) : 1 / (M + 1) ≤ B.trace.re := by
  have ha : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have hS : 0 < B.trace.re := (Complex.pos_iff.mp hB.trace_pos).1
  have hm : 0 < M := ha.trans_le hM
  have hdet : A.det.re * B.det.re = 1 := by
    have h := congrArg Complex.re (congrArg Matrix.det hAB)
    have hai : A.det.im = 0 := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    simpa only [Matrix.det_mul, Matrix.det_one, Complex.mul_re, hai, zero_mul,
      sub_zero, Complex.one_re] using h
  by_contra hnot
  have hlt : B.trace.re < 1 / (M + 1) := lt_of_not_ge hnot
  have hS1 : B.trace.re ≤ 1 := hlt.le.trans ((div_le_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith))
  have hp1 (k : ℕ) : B.trace.re ^ k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hk hS.le).trans (by simpa using hS1)
  have hp : B.trace.re ^ Fintype.card ι ≤ B.trace.re := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
    rw [hk, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp1 k) hS.le
  have hdb : B.det.re ≤ B.trace.re := (complex_det_le_trace_pow B hB.posSemidef).trans hp
  have hle : 1 ≤ M * B.trace.re := by
    calc
      1 = A.det.re * B.det.re := hdet.symm
      _ ≤ A.det.re * B.trace.re := mul_le_mul_of_nonneg_left hdb ha.le
      _ ≤ M * B.trace.re := mul_le_mul_of_nonneg_right hM hS.le
  have hlt' := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hlt
  nlinarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Gradient ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionic_gradient_estimate_of_barrier_coercivity {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F (interior K))
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {κ L B : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hcoercive : ∀ x ∈ interior K, κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x)
    (hdata : ∀ x ∈ interior K, |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x ∈ K, x ∉ interior K → |directionalDerivative ψ v x| ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, |directionalDerivative ψ v x| ≤ B - (L / κ) * r x := by
  apply moore_linearized_barrier_estimate hn hK
    (contDiff_directionalDerivative hψ (by norm_num) v) hr hA ?_ hboundary hrbd
  intro x hx
  rw [mooreLinearization_directional_eq_on_open hψ isOpen_interior hF heq v hx]
  calc
    |directionalDerivative F v x| ≤ L := hdata x hx
    _ = (L / κ) * κ := (div_mul_cancel₀ L hκ.ne').symm
    _ ≤ (L / κ) * mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x :=
      mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CoerciveData ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mooreDifferential_one_lower {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef)
    {M : ℝ} (hM : OAI.LinearAlgebra.Moore.mooreDet n A ≤ M) :
    OAI.LinearAlgebra.Moore.mooreDet n A / (2 * (M ^ 2 + 1)) ≤ OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  have hC := OAI.LinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have hac : OAI.LinearAlgebra.Moore.complexify A * OAI.LinearAlgebra.Moore.complexify C = 1 := by
    rw [← OAI.LinearAlgebra.Moore.complexify_mul, hAC, OAI.LinearAlgebra.Moore.complexify_one]
  have hpos := OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  have hmb : (OAI.LinearAlgebra.Moore.complexify A).det.re ≤ M ^ 2 := by
    rw [← OAI.LinearAlgebra.Moore.mooreDet_sq_eq_complexify_det_of_posDef A hA]
    nlinarith
  have ht := complex_inverse_trace_lower (OAI.LinearAlgebra.Moore.complexify A) (OAI.LinearAlgebra.Moore.complexify C) hA hC hac hmb
  rw [OAI.LinearAlgebra.Moore.complexify_trace_real] at ht
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_inverse n A 1 C (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  have hden : 0 < M ^ 2 + 1 := by positivity
  have ht' := (div_le_iff₀ hden).mp ht
  have hm := mul_le_mul_of_nonneg_left ht' hpos.le
  apply (div_le_iff₀ (by positivity : 0 < 2 * (M ^ 2 + 1))).mpr
  nlinarith
theorem mooreDifferential_defining_lower {n : ℕ} (hn : 1 ≤ n)
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef)
    {m M r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : m ≤ OAI.LinearAlgebra.Moore.mooreDet n A) (hmax : OAI.LinearAlgebra.Moore.mooreDet n A ≤ M)
    (hR : (OAI.LinearAlgebra.Moore.complexify (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * (m / (2 * (M ^ 2 + 1))) ≤ OAI.LinearAlgebra.Moore.mooreDifferential n A R := by
  have hI := mooreDifferential_one_lower hn A hA hmax
  have hquot : m / (2 * (M ^ 2 + 1)) ≤ OAI.LinearAlgebra.Moore.mooreDet n A / (2 * (M ^ 2 + 1)) :=
    div_le_div_of_nonneg_right hmin (by positivity)
  have hbound := mul_le_mul_of_nonneg_left (hquot.trans hI) hr₀.le
  have hdiff := OAI.LinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A (R - r₀ • 1) hA hR
  have hsplit : OAI.LinearAlgebra.Moore.mooreDifferential n A R =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (R - r₀ • 1) + r₀ * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := by
    calc
      OAI.LinearAlgebra.Moore.mooreDifferential n A R = OAI.LinearAlgebra.Moore.mooreDifferential n A ((R - r₀ • 1) + r₀ • 1) := by
        rw [sub_add_cancel]
      _ = _ := by rw [OAI.LinearAlgebra.Moore.mooreDifferential_add, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
  rw [hsplit]
  linarith
theorem quaternionic_gradient_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F (interior K))
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x ∈ interior K, |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x ∈ K, x ∉ interior K → |directionalDerivative ψ v x| ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, |directionalDerivative ψ v x| ≤
      B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  apply quaternionic_gradient_estimate_of_barrier_coercivity hn hK hψ hr hF hA heq v
    (by positivity) hL ?_ hdata hboundary hrbd
  intro x hx
  apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
  · rw [heq x hx]
    exact (hdataBounds x hx).1
  · rw [heq x hx]
    exact (hdataBounds x hx).2
  · exact hconvex x hx
theorem quaternionic_gradient_norm_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F (interior K))
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x ∈ interior K, ‖fderiv ℝ F x‖ ≤ L)
    (hboundary : ∀ x ∈ K, x ∉ interior K → ‖fderiv ℝ ψ x‖ ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0)
    (hrnonpos : ∀ x ∈ K, r x ≤ 0) :
    ∀ x ∈ K, ‖fderiv ℝ ψ x‖ ≤ B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ : ℝ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  intro x hx
  change ‖fderiv ℝ ψ x‖ ≤ B - (L / κ) * r x
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have : (L / κ) * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hL hκ.le) (hrnonpos x hx)
    linarith)
  intro v
  have hd : ∀ y ∈ interior K, |directionalDerivative F v y| ≤ L * ‖v‖ := by
    intro y hy
    calc
      |directionalDerivative F v y| ≤ ‖fderiv ℝ F y‖ * ‖v‖ := by
        simpa only [directionalDerivative, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ F y) v
      _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hdata y hy) (norm_nonneg v)
  have hb : ∀ y ∈ K, y ∉ interior K → |directionalDerivative ψ v y| ≤ B * ‖v‖ := by
    intro y hy hyi
    calc
      |directionalDerivative ψ v y| ≤ ‖fderiv ℝ ψ y‖ * ‖v‖ := by
        simpa only [directionalDerivative, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ ψ y) v
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hboundary y hy hyi) (norm_nonneg v)
  have hv := quaternionic_gradient_estimate hn hK hψ hr hF hA heq v hm hr₀
    (mul_nonneg hL (norm_nonneg v)) hdataBounds hconvex hd hb hrbd x hx
  change |directionalDerivative ψ v x| ≤ B * ‖v‖ - ((L * ‖v‖) / κ) * r x at hv
  rw [show B * ‖v‖ - ((L * ‖v‖) / κ) * r x = (B - (L / κ) * r x) * ‖v‖ by ring] at hv
  simpa only [directionalDerivative, Real.norm_eq_abs] using hv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Gradient ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inward_derivative_bound {u r : E → ℝ} {x v : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|)
    (hinward : fderiv ℝ r x v < 0) :
    |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hu' : DifferentiableAt ℝ u (x + (0 : ℝ) • v) := by simpa using hu
  have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by simpa using hr
  have hDu := hu'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDr := hr'.hasFDerivAt.comp_hasDerivAt 0 hline
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u x v)) := by
    simpa [hux, div_eq_inv_mul] using hDu.tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ r x v)) := by
    simpa [hrx, div_eq_inv_mul] using hDr.tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |u (x + t • v) / t| ≤ C * |r (x + t • v) / t| := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa using (div_lt_iff₀ htpos).mp hn
    have hb := div_le_div_of_nonneg_right (hc hrneg) htpos.le
    simpa only [abs_div, abs_of_pos htpos, mul_div_assoc] using hb
  exact le_of_tendsto_of_tendsto htu.abs (tendsto_const_nhds.mul htr.abs) hle
theorem linear_form_bound_of_halfspace (f g : E →L[ℝ] ℝ) (hg : g ≠ 0) (C : ℝ)
    (hbound : ∀ v, g v < 0 → |f v| ≤ C * |g v|) :
    ∀ v, |f v| ≤ C * |g v| := by
  have hw : ∃ w, g w < 0 := by
    have he : ∃ w, g w ≠ 0 := by
      by_contra h
      push Not at h
      apply hg
      ext w
      exact h w
    obtain ⟨w, hw⟩ := he
    by_cases hn : g w < 0
    · exact ⟨w, hn⟩
    · refine ⟨-w, ?_⟩
      simp only [map_neg]
      exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
  obtain ⟨w, hw⟩ := hw
  intro v
  by_cases hn : g v < 0
  · exact hbound v hn
  by_cases hp : 0 < g v
  · simpa only [map_neg, abs_neg] using hbound (-v) (by simpa using neg_neg_of_pos hp)
  have hz : g v = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, |f (v + ε • w)| ≤ C * |g (v + ε • w)| := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply hbound
    simp only [map_add, map_smul, smul_eq_mul, hz, zero_add]
    exact mul_neg_of_pos_of_neg hε hw
  have hfT : Tendsto (fun ε : ℝ ↦ |f (v + ε • w)|) (𝓝[>] 0) (𝓝 |f v|) := by
    have hc : Continuous (fun ε : ℝ ↦ |f (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hgT : Tendsto (fun ε : ℝ ↦ C * |g (v + ε • w)|) (𝓝[>] 0) (𝓝 (C * |g v|)) := by
    have hc : Continuous (fun ε : ℝ ↦ C * |g (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hfT hgT hε
theorem boundary_derivative_bound {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ∀ v, |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  apply linear_form_bound_of_halfspace _ _ hrne C
  intro v hv
  exact inward_derivative_bound hu hr hux hrx hcontrol hv
theorem boundary_gradient_norm_bound {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0) (hC : 0 ≤ C)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ‖fderiv ℝ u x‖ ≤ C * ‖fderiv ℝ r x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro v
  calc
    ‖fderiv ℝ u x v‖ ≤ C * ‖fderiv ℝ r x v‖ := by
      simpa only [Real.norm_eq_abs] using boundary_derivative_bound hu hr hux hrx hrne hcontrol v
    _ ≤ C * (‖fderiv ℝ r x‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC
    _ = _ := by ring
theorem boundary_gradient_norm_of_barriers {u r : E → ℝ} {K : Set E} {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ u x‖ ≤ B * ‖fderiv ℝ r x‖ := by
  apply boundary_gradient_norm_bound hu hr hux hrx hrne (hb.trans hbB)
  filter_upwards [hnear] with y hy
  intro hry
  obtain ⟨hl, hu⟩ := hbarriers y (hy hry)
  have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
  rw [abs_of_nonpos hnonpos, abs_of_neg hry]
  nlinarith
theorem boundary_gradient_norm_add_of_barriers {f u r : E → ℝ}
    {K : Set E} {x : E} {b B : ℝ}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ (fun y ↦ f y + u y) x‖ ≤ ‖fderiv ℝ f x‖ + B * ‖fderiv ℝ r x‖ := by
  have hd : fderiv ℝ (fun y ↦ f y + u y) x = fderiv ℝ f x + fderiv ℝ u x :=
    (hf.hasFDerivAt.add hu.hasFDerivAt).fderiv
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (boundary_gradient_norm_of_barriers hu hr hux hrx hrne hb hbB hbarriers hnear))
end NormedSpace
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Normal ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inward_barrier_derivatives {u r : E → ℝ} {x v : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y)
    (hinward : fderiv ℝ r x v < 0) :
    B * fderiv ℝ r x v ≤ fderiv ℝ u x v ∧
      fderiv ℝ u x v ≤ b * fderiv ℝ r x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hu' : DifferentiableAt ℝ u (x + (0 : ℝ) • v) := by simpa using hu
  have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by simpa using hr
  have hDu := hu'.hasFDerivAt.comp_hasDerivAt 0 hline
  have hDr := hr'.hasFDerivAt.comp_hasDerivAt 0 hline
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ u x v)) := by
    simpa [hux, div_eq_inv_mul] using hDu.tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ r x v)) := by
    simpa [hrx, div_eq_inv_mul] using hDr.tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      B * (r (x + t • v) / t) ≤ u (x + t • v) / t ∧
      u (x + t • v) / t ≤ b * (r (x + t • v) / t) := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa using (div_lt_iff₀ htpos).mp hn
    constructor
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).1 htpos.le
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).2 htpos.le
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul htr) htu (hle.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto htu (tendsto_const_nhds.mul htr) (hle.mono fun _ h ↦ h.2)⟩
theorem linear_form_factor_of_kernel (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring
theorem linear_form_exists_negative (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w, g w < 0 := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  by_cases hn : g w < 0
  · exact ⟨w, hn⟩
  · refine ⟨-w, ?_⟩
    simp only [map_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
theorem boundary_gradient_factor_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (_ : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ∃ a : ℝ, b ≤ a ∧ a ≤ B ∧ fderiv ℝ u x = a • fderiv ℝ r x := by
  have hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y := by
    filter_upwards [hnear] with y hy
    exact fun h ↦ hbarriers y (hy h)
  have habs : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ B * |r y| := by
    filter_upwards [hcontrol] with y hy
    intro hry
    obtain ⟨hl, hu⟩ := hy hry
    have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
    rw [abs_of_nonpos hnonpos, abs_of_neg hry]
    nlinarith
  have hbound := boundary_derivative_bound hu hr hux hrx hrne habs
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel (fderiv ℝ u x) (fderiv ℝ r x) hrne
    (fun v hv ↦ by simpa only [hv, abs_zero, mul_zero, abs_nonpos_iff] using hbound v)
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hineq := inward_barrier_derivatives hu hr hux hrx hcontrol hw
  simp only [ha, smul_apply, smul_eq_mul] at hineq
  exact ⟨a, (mul_le_mul_right_of_neg hw).mp hineq.2,
    (mul_le_mul_right_of_neg hw).mp hineq.1, ha⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LevelSet ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval
theorem level_set_gradient_factor [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply linear_form_factor_of_kernel _ _ hrne
  intro v hv
  exact level_set_derivative_zero hr hrne hu.hasFDerivAt hzero hv
theorem level_set_tangent_hessian [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (directionalDerivative r q) :=
    contDiff_directionalDerivative hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (directionalDerivative u q) :=
    contDiff_directionalDerivative hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, directionalDerivative r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      directionalDerivative r w y * directionalDerivative u z y -
        directionalDerivative u w y * directionalDerivative r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [directionalDerivative, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [directionalDerivative, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (directionalDerivative r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := directionalDerivative_twice hr p q x
  have huu (p q : E) : fderiv ℝ (directionalDerivative u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := directionalDerivative_twice hu p q x
  have huz : directionalDerivative u z x = 0 := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : directionalDerivative u w x = a * fderiv ℝ r x w := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [directionalDerivative, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Green.Cutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def transitionSlope (t : ℝ) : ℝ := t * deriv Real.smoothTransition t
theorem transition_deriv_zero_left {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq, deriv_const]
theorem transition_deriv_zero_right {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]
theorem transitionSlope_zero_nonpos {t : ℝ} (ht : t ≤ 0) : transitionSlope t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [transitionSlope]
  · simp [transitionSlope, transition_deriv_zero_left ht]
theorem transitionSlope_zero_right {t : ℝ} (ht : 1 < t) : transitionSlope t = 0 := by
  simp [transitionSlope, transition_deriv_zero_right ht]
theorem continuous_transitionSlope : Continuous transitionSlope := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  exact continuous_id.mul hd
theorem exists_transitionSlope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖transitionSlope t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image continuous_transitionSlope).isBounded.exists_norm_le
  have h0 : 0 ≤ C := by
    have h := hC _ (mem_image_of_mem transitionSlope (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    simpa [transitionSlope] using h
  refine ⟨C,h0,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hC _ (mem_image_of_mem transitionSlope ht)
  · rcases not_and_or.mp ht with hleft | hright
    · rw [transitionSlope_zero_nonpos (le_of_lt (lt_of_not_ge hleft)), norm_zero]
      exact h0
    · rw [transitionSlope_zero_right (lt_of_not_ge hright), norm_zero]
      exact h0
public def boundaryCutoff (r : ℝ) (k : ℕ) : ℝ := Real.smoothTransition (-((k : ℝ) + 1) * r)
theorem eventually_cutoff_argument_gt_one {r : ℝ} (hr : r < 0) :
    ∀ᶠ k : ℕ in atTop, 1 < -((k : ℝ) + 1) * r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (-r))
  have hn : 1 < (N : ℝ) * (-r) := (div_lt_iff₀ (neg_pos.mpr hr)).mp hN
  filter_upwards [eventually_ge_atTop N] with k hk
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (neg_nonneg.mpr hr.le)
  nlinarith
theorem boundaryCutoff_tendsto {r : ℝ} (hr : r < 0) :
    Tendsto (boundaryCutoff r) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
  exact (Real.smoothTransition.one_of_one_le hk.le).symm
theorem transitionSlope_cutoff_tendsto (r : ℝ) :
    Tendsto (fun k : ℕ ↦ transitionSlope (-((k : ℝ) + 1) * r)) atTop (𝓝 0) := by
  by_cases hr : r < 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
    exact (transitionSlope_zero_right hk).symm
  · have hz (k : ℕ) : transitionSlope (-((k : ℝ) + 1) * r) = 0 := by
      apply transitionSlope_zero_nonpos
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_not_gt hr)
    simp only [hz]
    exact tendsto_const_nhds
theorem boundaryCutoff_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : boundaryCutoff r k = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hr
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CutoffIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {S : Set E}
theorem integral_boundaryCutoff_tendsto {r f : E → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hfi : IntegrableOn f S μ)
    (hneg : ∀ x ∈ S, r x < 0) (hS : MeasurableSet S) :
    Tendsto (fun k : ℕ ↦ ∫ x in S, boundaryCutoff (r x) k * f x ∂μ)
      atTop (𝓝 (∫ x in S, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
  · intro k
    exact ((Real.smoothTransition.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
  · exact hfi.norm
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    have hc : ‖boundaryCutoff (r x) k‖ ≤ 1 := by
      unfold boundaryCutoff
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (f x))
  · filter_upwards [ae_restrict_mem hS] with x hx
    simpa only [one_mul] using (boundaryCutoff_tendsto (hneg x hx)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f x) atTop (𝓝 (f x)))
theorem integral_transitionSlope_tendsto_zero {r b : E → ℝ}
    (hr : Continuous r) (hbi : IntegrableOn b S μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC0,hC⟩ := exists_transitionSlope_bound
  have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict S)
    (F := fun k x ↦ transitionSlope (-((k : ℝ) + 1) * r x) * b x)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ C * ‖b x‖) ?_ ?_ ?_ ?_
  · simpa only [integral_zero] using h
  · intro k
    exact (continuous_transitionSlope.comp (continuous_const.mul hr)).aestronglyMeasurable.mul
      hbi.aestronglyMeasurable
  · exact hbi.norm.const_mul C
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg (b x))
  · apply Filter.Eventually.of_forall
    intro x
    simpa only [zero_mul] using (transitionSlope_cutoff_tendsto (r x)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b x) atTop (𝓝 (b x)))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.TangentialFlux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory Measure
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiff_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r) (k : ℕ) :
    ContDiff ℝ 1 (fun x ↦ boundaryCutoff (r x) k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul hr)
theorem fderiv_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (k : ℕ) (x v : E) :
    fderiv ℝ (fun y ↦ boundaryCutoff (r y) k) x v =
      (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) *
        fderiv ℝ r x v := by
  have hi := ((hr.differentiable (by norm_num)) x).hasFDerivAt.const_mul (-((k : ℝ) + 1))
  have ho := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (-((k : ℝ) + 1) * r x)).hasDerivAt
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (ho.comp_hasFDerivAt x hi).fderiv
  simpa only [boundaryCutoff, Function.comp_def, _root_.smul_apply,
    smul_eq_mul, mul_assoc, mul_left_comm]
    using he
theorem hasCompactSupport_boundaryCutoff [FiniteDimensional ℝ E]
    {r : E → ℝ} (hb : Bornology.IsBounded {x | r x < 0}) (k : ℕ) :
    HasCompactSupport (fun x ↦ boundaryCutoff (r x) k) := by
  have hs : Function.support (fun x ↦ boundaryCutoff (r x) k) ⊆ {x | r x < 0} := by
    intro x hx
    by_contra hn
    exact hx (boundaryCutoff_zero (le_of_not_gt hn) k)
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hs).closure
theorem integral_divergence_zero_of_normal_factor [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {r b : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hbi : IntegrableOn b {x | r x < 0})
    (hfactor : ∀ x, (∑ i, fderiv ℝ r x (d i) * F i x) = r x * b x) :
    (∫ x in {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (d i)) = 0 := by
  let S := {x : E | r x < 0}
  have hS : MeasurableSet S := isOpen_lt hr.continuous continuous_const |>.measurableSet
  let divF := fun x ↦ ∑ i, fderiv ℝ (F i) x (d i)
  have hdc : Continuous divF := continuous_finsetSum _ (fun i _ ↦ continuous_directional (hF i) (d i))
  have hdi : IntegrableOn divF S := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb hdc
  have hpath (k : ℕ) :
      (∫ x in S, boundaryCutoff (r x) k * divF x) =
        -(∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x) := by
    have hg := integral_divergence_by_parts (μ := volume) (contDiff_boundaryCutoff hr k)
      (hasCompactSupport_boundaryCutoff hb k) d F hF
    have hflux (x : E) :
        (∑ i, fderiv ℝ (fun y ↦ boundaryCutoff (r y) k) x (d i) * F i x) =
          transitionSlope (-((k : ℝ) + 1) * r x) * b x := by
      simp_rw [fderiv_boundaryCutoff hr]
      calc
        _ = (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) *
            (∑ i, fderiv ℝ r x (d i) * F i x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hfactor]; unfold transitionSlope; ring
    simp_rw [hflux] at hg
    have hleft : (∫ x, boundaryCutoff (r x) k * divF x) =
        ∫ x in S, boundaryCutoff (r x) k * divF x := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · have hrx : 0 ≤ r x := le_of_not_gt hx
        simp [hx, boundaryCutoff_zero hrx k]
    have hright : (∫ x, transitionSlope (-((k : ℝ) + 1) * r x) * b x) =
        ∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · have hrx : 0 ≤ r x := le_of_not_gt hx
        have ht : -((k : ℝ) + 1) * r x ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hrx
        simp only [Set.indicator_of_notMem hx, transitionSlope_zero_nonpos ht, zero_mul]
    change (∫ x, boundaryCutoff (r x) k * divF x) = _ at hg
    rw [hleft, hright] at hg
    exact hg
  have hlimit := integral_boundaryCutoff_tendsto hr.continuous hdc hdi (fun _ hx ↦ hx) hS
  have hzero := (integral_transitionSlope_tendsto_zero hr.continuous hbi).neg
  have ht : Tendsto (fun k : ℕ ↦ ∫ x in S, boundaryCutoff (r x) k * divF x) atTop (𝓝 0) := by
    simpa only [hpath, neg_zero] using hzero
  exact tendsto_nhds_unique hlimit ht
theorem integrableOn_div_of_bound [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {S : Set E} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r q : E → ℝ} (hr : Continuous r) (hq : Continuous q) (C : ℝ)
    (hrne : ∀ x ∈ S, r x ≠ 0) (hbound : ∀ x ∈ S, ‖q x‖ ≤ C * ‖r x‖) :
    IntegrableOn (fun x ↦ q x / r x) S := by
  have hsc : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hsc.measure_lt_top⟩
  apply (integrable_const C).mono' (hq.measurable.div hr.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with x hx
  change ‖q x / r x‖ ≤ C
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hrne x hx))).mpr (hbound x hx)
theorem integral_divergence_zero_of_normal_bound [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hb : Bornology.IsBounded {x | r x < 0}) (C : ℝ)
    (hzero : ∀ x, r x = 0 → (∑ i, fderiv ℝ r x (d i) * F i x) = 0)
    (hbound : ∀ x, r x < 0 → ‖∑ i, fderiv ℝ r x (d i) * F i x‖ ≤ C * ‖r x‖) :
    (∫ x in {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (d i)) = 0 := by
  let q := fun x ↦ ∑ i, fderiv ℝ r x (d i) * F i x
  have hq : Continuous q := continuous_finsetSum _ (fun i _ ↦
    (continuous_directional hr (d i)).mul (hF i).continuous)
  have hS : MeasurableSet {x | r x < 0} :=
    (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbi := integrableOn_div_of_bound hS hb hr.continuous hq C
    (fun _ hx ↦ ne_of_lt hx) hbound
  apply integral_divergence_zero_of_normal_factor d F hF hr hb hbi
  intro x
  change q x = r x * (q x / r x)
  by_cases hx : r x = 0
  · simp only [hx, zero_mul]
    exact hzero x hx
  · field_simp
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.RegularBoundary ===
section
noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology NNReal
namespace OAI.Analysis.PDE.Green
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem implicit_zero_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, hbase]
      using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : q (R y) = 0 := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  calc
    ‖q y‖ = dist (q y) (q (R y)) := by rw [hqR, dist_zero_right]
    _ ≤ (L : ℝ) * dist y (R y) := hLV.dist_le_mul _ hy _ hRy
    _ ≤ (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
      mul_le_mul_of_nonneg_left hdist L.coe_nonneg
    _ = _ := by ring
theorem regular_zero_local_bound {r q : E → ℝ} {x : E}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0 := by
    apply Filter.Eventually.of_forall
    intro y hy
    apply hz y
    change r y = r x at hy
    exact hy.trans hrx
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_zero_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem nonzero_local_bound {r q : E → ℝ} {x : E}
    (hr : Continuous r) (hq : Continuous q) (hrx : r x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let C := ‖q x / r x‖ + 1
  have hc : ContinuousAt (fun y => ‖q y / r y‖) x :=
    ((hq.continuousAt).div hr.continuousAt hrx).norm
  have he : ∀ᶠ y in 𝓝 x, ‖q y / r y‖ < C :=
    hc.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  have hn : ∀ᶠ y in 𝓝 x, r y ≠ 0 := hr.continuousAt.eventually_ne hrx
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [he, hn] with y hy hyn
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hyn)] at hy
  exact hy.le
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem compact_local_bound {K : Set E} (hK : IsCompact K) {q r : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property)
      (fun z _ => hC z z.property) hx
  exact hxy.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
theorem regular_zero_compact_bound {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  apply compact_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · exact regular_zero_local_bound hr hq (hrne x hx hrx) hrx hz
  · exact nonzero_local_bound hr.continuous hq.continuous hrx
theorem integral_divergence_zero_of_tangent [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {r : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → (∑ i, fderiv ℝ r x (d i) * F i x) = 0) :
    (∫ x in {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (d i)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (d i) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hc : IsCompact (closure {x | r x < 0}) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨C, _, hC⟩ := regular_zero_compact_bound hc (hr.of_le (by norm_num)) hq hrne hzero
  exact integral_divergence_zero_of_normal_bound d F hF (hr.of_le (by norm_num)) hb C
    hzero (fun x hx => hC x (subset_closure hx))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoxGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem integral_divergence_box_zero {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  have hc : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable (by norm_num) x).hasFDerivAt)
    hc.integrableOn_Icc]
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_congr_fun measurableSet_Icc (hface i), sub_self]
theorem product_divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    (∑ i, fderiv ℝ (fun y => φ y * F i y) x (d i)) =
      φ x * (∑ i, fderiv ℝ (F i) x (d i)) +
        ∑ i, fderiv ℝ φ x (d i) * F i x := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (φ * F i) x) (d i) = _
  rw [fderiv_mul (hφ.differentiable (by norm_num) x)
    ((hF i).differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
theorem integral_product_divergence_box {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y) =
        φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      -(∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) := by
  have hz := integral_divergence_box_zero a b hab (fun i y => φ y * F i y)
    (fun i => hφ.mul (hF i)) hface
  simp_rw [product_divergence (fun i => Pi.single i 1) F hF hφ] at hz
  have hleft : Continuous (fun x => φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    hφ.continuous.mul (continuous_finsetSum _
      (fun i _ => continuous_directional (hF i) (Pi.single i 1)))
  have hright : Continuous (fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_directional hφ (Pi.single i 1)).mul (hF i).continuous)
  rw [integral_add hleft.integrableOn_Icc hright.integrableOn_Icc] at hz
  linarith
theorem integral_boundaryCutoff_inter_tendsto
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : Set E} {r f : E → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hfi : IntegrableOn f K μ) :
    Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K ∩ {x | r x < 0}, f x ∂μ)) := by
  have hN : MeasurableSet {x | r x < 0} := (isOpen_lt hr continuous_const).measurableSet
  have ht : Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K, {x | r x < 0}.indicator f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · intro k
      exact ((Real.smoothTransition.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
    · exact hfi.norm
    · intro k
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      have hc : ‖boundaryCutoff (r x) k‖ ≤ 1 := by
        unfold boundaryCutoff
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (f x))
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hx : r x < 0
      · rw [Set.indicator_of_mem (show x ∈ {x | r x < 0} from hx)]
        simpa only [one_mul] using (boundaryCutoff_tendsto hx).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
      · rw [Set.indicator_of_notMem (show x ∉ {x | r x < 0} from hx)]
        simpa only [boundaryCutoff_zero (le_of_not_gt hx), zero_mul]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simpa only [integral_indicator hN, Measure.restrict_restrict hN, Set.inter_comm] using ht
theorem integral_divergence_cell_sublevel_zero {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
        F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
      (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
      (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let β := fun x => q x / r x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  obtain ⟨C, hC0, hC⟩ := regular_zero_compact_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq hrne hzero
  have hβ : IntegrableOn β (Icc a b) := by
    change Integrable (q / r) (volume.restrict (Icc a b))
    apply (show IntegrableOn (fun _ : Fin (m + 1) → ℝ => C) (Icc a b) volume from
      continuous_const.integrableOn_Icc).mono'
      (hq.continuous.measurable.div hr.continuous.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change ‖q x / r x‖ ≤ C
    by_cases hrx : r x = 0
    · simpa [hrx] using hC0
    · rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hrx)).mpr (hC x hx)
  have hfactor (x) : q x = r x * β x := by
    dsimp [β]
    by_cases hx : r x = 0
    · simpa only [hx, zero_mul] using hzero x hx
    · field_simp
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hpath (k : ℕ) : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
      -(∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * β x) := by
    have hg := integral_product_divergence_box a b hab F hF
      (contDiff_boundaryCutoff (hr.of_le (by norm_num)) k) (by
        intro i y hy
        rcases hface i y hy with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [h1,h2]
        · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
          simp
        · rw [h1,h2]
          simp)
    have hflux (x : Fin (m + 1) → ℝ) :
        (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
          transitionSlope (-((k : ℝ) + 1) * r x) * β x := by
      simp_rw [fderiv_boundaryCutoff (hr.of_le (by norm_num))]
      calc
        _ = (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) * q x := by
          dsimp [q]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hfactor]; unfold transitionSlope; ring
    simpa only [hflux] using hg
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hz := (integral_transitionSlope_tendsto_zero hr.continuous hβ).neg
  have hz' : Tendsto (fun k : ℕ => ∫ x in Icc a b, boundaryCutoff (r x) k * divF x)
      atTop (𝓝 0) := by
    simpa only [hpath, neg_zero] using hz
  exact tendsto_nhds_unique ht hz'
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SecondGreen ===
section
noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology
namespace OAI.Analysis.PDE.Green
section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
public def secondGreenFlux (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ)
    (i : I) (x : E) : ℝ := u x * realFlux d K v i x - v x * realFlux d K u i x
theorem contDiff_secondGreenFlux (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (secondGreenFlux d K u v i) :=
  ((hu.of_le (by norm_num)).mul (contDiff_realFlux d K hK hv i)).sub
    ((hv.of_le (by norm_num)).mul (contDiff_realFlux d K hK hu i))
theorem weightedFlux_divergence (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    (∑ i, fderiv ℝ (fun y => u y * F i y) x (d i)) =
      (∑ i, fderiv ℝ u x (d i) * F i x) + u x * (∑ i, fderiv ℝ (F i) x (d i)) := by
  simp_rw [fderiv_fun_mul (hu.differentiable (by norm_num) x)
    ((hF _).differentiable (by norm_num) x), _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem secondGreenFlux_divergence (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hKs : ∀ i j x, K i j x = K j i x) (x : E) :
    (∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)) =
      u x * (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) -
      v x * (∑ i, fderiv ℝ (realFlux d K u i) x (d i)) := by
  have hcross : (∑ i, fderiv ℝ u x (d i) * realFlux d K v i x) =
      ∑ i, fderiv ℝ v x (d i) * realFlux d K u i x := by
    simp only [realFlux, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hKs j i x]
    ring
  unfold secondGreenFlux
  simp_rw [fderiv_fun_sub
    (((hu.of_le (by norm_num)).mul (contDiff_realFlux d K hK hv _)).differentiable (by norm_num) x)
    (((hv.of_le (by norm_num)).mul (contDiff_realFlux d K hK hu _)).differentiable (by norm_num) x),
    _root_.sub_apply]
  rw [Finset.sum_sub_distrib,
    weightedFlux_divergence d _ (contDiff_realFlux d K hK hv) (hu.of_le (by norm_num)),
    weightedFlux_divergence d _ (contDiff_realFlux d K hK hu) (hv.of_le (by norm_num)), hcross]
  ring
end Differential
section Boundary
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype I]
theorem secondGreenFlux_tangent (d : I → E) (K : I → I → E → ℝ)
    {r u v : E → ℝ} (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0)
    (x : E) (hx : r x = 0) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · simp only [hd, _root_.zero_apply, zero_mul, Finset.sum_const_zero]
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (hr.hasStrictFDerivAt (by norm_num)) hd (hu.differentiable (by norm_num) x)
    (Filter.Eventually.of_forall (fun y hy => huz y (hy.trans hx)))
  have hflux (i : I) : secondGreenFlux d K u v i x =
      -v x * (∑ j, K i j x * (a * fderiv ℝ r x (d j))) := by
    unfold secondGreenFlux
    rw [huz x hx, zero_mul, zero_sub]
    simp only [realFlux, ha, _root_.smul_apply, smul_eq_mul]
    ring
  calc
    _ = -(v x * a) * (∑ i, ∑ j, K i j x *
        (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) := by
      simp only [hflux, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hnormal x hx]; ring
end Boundary
section Integral
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)] [Fintype I]
theorem real_operator_second_green (d : I → E) (K : I → I → E → ℝ)
    {r u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0) :
    (∫ x in {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j))) =
    ∫ x in {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j)) := by
  have hvF := contDiff_realFlux d K hK hv
  have huF := contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x *
      (∑ i, fderiv ℝ (realFlux d K v i) x (d i))) {x | r x < 0} :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x *
      (∑ i, fderiv ℝ (realFlux d K u i) x (d i))) {x | r x < 0} :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (huF i) (d i))))
  have he := integral_divergence_zero_of_tangent d (secondGreenFlux d K u v)
    (contDiff_secondGreenFlux d K hK hu hv) hr hb hrne
    (secondGreenFlux_tangent d K hr hu huz hnormal)
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using heq
end Integral
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem fderiv_comp_linear_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 1 f) (x v : E) :
    fderiv ℝ (fun y => f (L y)) x v = fderiv ℝ f (L x) (L v) := by
  simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q v)
    (fderiv_comp x (hf.differentiable (by norm_num) (L x)) L.differentiableAt)
theorem integral_divergence_coordinate_cell_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ e ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (e.symm (i.insertNth (b i) y)) = r (e.symm (i.insertNth (a i) y)) ∧
        F i (e.symm (i.insertNth (b i) y)) = F i (e.symm (i.insertNth (a i) y))) ∨
      (0 ≤ r (e.symm (i.insertNth (b i) y)) ∧ 0 ≤ r (e.symm (i.insertNth (a i) y))) ∨
      (F i (e.symm (i.insertNth (b i) y)) = 0 ∧ F i (e.symm (i.insertNth (a i) y)) = 0)) :
    (∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))) = 0 := by
  have hc : ContDiff ℝ 2 (fun y => r (e.symm y)) := hr.comp e.symm.contDiff
  have hfc : ∀ i, ContDiff ℝ 1 (fun y => F i (e.symm y)) :=
    fun i => (hF i).comp e.symm.contDiff
  have hdr (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => r (e.symm z)) y v = fderiv ℝ r (e.symm y) (e.symm v) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap
      (hr.of_le (by norm_num)) y v
  have hdf (i) (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => F i (e.symm z)) y v =
        fderiv ℝ (F i) (e.symm y) (e.symm v) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF i) y v
  have hreg : ∀ y ∈ Icc a b, r (e.symm y) = 0 →
      fderiv ℝ (fun z => r (e.symm z)) y ≠ 0 := by
    intro y hy hyr hz
    apply hrne (e.symm y) (by simpa using hy) hyr
    ext v
    have hh := congrArg (fun Q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => Q (e v)) hz
    simpa only [hdr, e.symm_apply_apply, zero_apply] using hh
  have htang : ∀ y, r (e.symm y) = 0 →
      ∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y) = 0 := by
    intro y hy
    simpa only [hdr] using hzero (e.symm y) hy
  have hz := integral_divergence_cell_sublevel_zero a b hab
    (fun i y => F i (e.symm y)) hfc hc hreg htang hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply, hz] using hm
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.EuclideanCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1)) :
    EuclideanSpace ℝ ι ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + 1) => ℝ) c)
theorem measurePreserving_euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) : MeasurePreserving (euclideanCoordinates c) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) c).comp
    (PiLp.volume_preserving_ofLp ι)
  simpa only [euclideanCoordinates] using! h
theorem euclideanCoordinates_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    (euclideanCoordinates c).symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 := by
  ext j
  change ((Pi.single i (1 : ℝ)) : Fin (m + 1) → ℝ) (c j) =
    ((Pi.single (c.symm i) (1 : ℝ)) : ι → ℝ) j
  by_cases hj : j = c.symm i
  · subst j
    simp
  · have hcj : c j ≠ i := by
      intro hh
      apply hj
      exact c.injective (hh.trans (c.apply_symm_apply i).symm)
    simp [hj, hcj]
theorem integral_divergence_euclidean_cell_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
          r ((euclideanCoordinates c).symm (i.insertNth (a i) y)) ∧
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
          F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
      (0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
        0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
      (F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  have hzero' : ∀ x, r x = 0 → ∑ i : Fin (m + 1),
      fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x = 0 := by
    intro x hx
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hzero x hx
  have hz := integral_divergence_coordinate_cell_zero (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hrne hzero' hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz
public def CompatibleCellFaces {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        r ((euclideanCoordinates c).symm (i.insertNth (a i) y)) ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)
theorem isBounded_euclidean_cell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) :
    Bornology.IsBounded (euclideanCoordinates c ⁻¹' Icc a b) := by
  apply (isCompact_Icc.image (euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨euclideanCoordinates c x, hx, (euclideanCoordinates c).symm_apply_apply x⟩
theorem real_operator_second_green_cell
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (EuclideanSpace.single i 1) *
        fderiv ℝ r x (EuclideanSpace.single j 1))) = 0)
    (hface : CompatibleCellFaces c a b r
      (secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hvF := contDiff_realFlux d K hK hv
  have huF := contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (huF i) (d i))))
  have he := integral_divergence_euclidean_cell_zero c a b hab (secondGreenFlux d K u v)
    (contDiff_secondGreenFlux d K hK hu hv) hr hrne
    (secondGreenFlux_tangent d K hr hu huz hnormal) hface
  change (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using heq
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Hessian ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem bilinear_hyperplane_decomposition (H : E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hsymm : ∀ v w, H v w = H w v)
    (htan : ∀ v w, g v = 0 → g w = 0 → H v w = 0) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w, H v w = g v * l w + l v * g w := by
  obtain ⟨e₀, he₀⟩ := linear_form_exists_negative g hg
  let e := (g e₀)⁻¹ • e₀
  have he : g e = 1 := by simp [e, he₀.ne]
  refine ⟨H e - (H e e / 2) • g, ?_⟩
  intro v w
  have h := htan (v - g v • e) (w - g w • e) (by simp [he]) (by simp [he])
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h ⊢
  rw [hsymm e v]
  nlinarith [h]
theorem boundary_hessian_decomposition [CompleteSpace E]
    {r u : E → ℝ} {x : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w,
      fderiv ℝ (fderiv ℝ u) x v w = a * fderiv ℝ (fderiv ℝ r) x v w +
        fderiv ℝ r x v * l w + l v * fderiv ℝ r x w := by
  let H := fderiv ℝ (fderiv ℝ u) x - a • fderiv ℝ (fderiv ℝ r) x
  have hs : ∀ v w, H v w = H w v := by
    intro v w
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [(hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w,
      (hr.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w]
  have ht : ∀ v w, fderiv ℝ r x v = 0 → fderiv ℝ r x w = 0 → H v w = 0 := by
    intro v w hv hw
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
    ring
  obtain ⟨l, hl⟩ := bilinear_hyperplane_decomposition H (fderiv ℝ r x) hrne hs ht
  refine ⟨l, fun v w ↦ ?_⟩
  have h := hl v w
  simp only [H, sub_apply, smul_apply, smul_eq_mul] at h
  linarith
end Normed
theorem boundary_realHessian_decomposition {n s : ℕ}
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n × Fin s → ℝ, realHessian u x = a • realHessian r x +
      Matrix.of (fun i j ↦ realGradient r x i * l j) +
      Matrix.of (fun i j ↦ l i * realGradient r x j) := by
  obtain ⟨l, hl⟩ := boundary_hessian_decomposition hr hu hrne hzero hfactor
  refine ⟨fun i ↦ l (coordinateVector i), ?_⟩
  ext i j
  exact hl (coordinateVector i) (coordinateVector j)
theorem boundary_quaternionHessian_decomposition {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n → Quaternion ℝ, quaternionHessian e u x = a • quaternionHessian e r x +
      Matrix.of (fun i j ↦ quaternionGradient e r x i * star (l j)) +
      Matrix.of (fun i j ↦ l i * star (quaternionGradient e r x j)) := by
  obtain ⟨l, hl⟩ := boundary_realHessian_decomposition hr hu hrne hzero hfactor
  refine ⟨OAI.Analysis.Calculus.Quaternion.gradientMap e l, ?_⟩
  simp only [quaternionHessian, quaternionGradient, hl, OAI.Analysis.Calculus.Quaternion.hessianMap_add,
    OAI.Analysis.Calculus.Quaternion.hessianMap_smul, OAI.Analysis.Calculus.Quaternion.hessianMap_tensor]
theorem quaternionForm_smul_matrix {n : ℕ} (a : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    quaternionForm (a • A) z = a • quaternionForm A z := by
  simp [quaternionForm, Finset.smul_sum]
theorem quaternionForm_tensor {n : ℕ} (g l z : Fin n → Quaternion ℝ) :
    quaternionForm (Matrix.of (fun i j ↦ g i * star (l j))) z =
      (∑ i, star (z i) * g i) * (∑ j, star (l j) * z j) := by
  simp only [quaternionForm, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem boundary_quaternionHessian_tangent {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (z : Fin n → Quaternion ℝ)
    (hz : ∑ i, star (quaternionGradient e r x i) * z i = 0) :
    quaternionForm (quaternionHessian e u x) z =
      a • quaternionForm (quaternionHessian e r x) z := by
  obtain ⟨l, hl⟩ := boundary_quaternionHessian_decomposition e hr hu hrne hzero hfactor
  have hz' : ∑ i, star (z i) * quaternionGradient e r x i = 0 := by
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star hz
  rw [hl, quaternionForm_add, quaternionForm_add, quaternionForm_smul_matrix,
    quaternionForm_tensor, quaternionForm_tensor, hz', hz]
  simp
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Normal ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
theorem mulVec_right_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) (q : Quaternion ℝ) :
    A *ᵥ (fun i ↦ v i * q) = fun i ↦ (A *ᵥ v) i * q := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
theorem dotProduct_right_mul {n : ℕ} (u v : Fin n → Quaternion ℝ)
    (q : Quaternion ℝ) :
    u ⬝ᵥ (fun i ↦ v i * q) = (u ⬝ᵥ v) * q := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]
theorem outer_mulVec_orthogonal {n : ℕ} (ν v : Fin n → Quaternion ℝ)
    (hv : star ν ⬝ᵥ v = 0) : OAI.Analysis.Calculus.Quaternion.outer ν *ᵥ v = 0 := by
  funext i
  change (∑ j, (ν i * star (ν j)) * v j) = 0
  simp only [mul_assoc, ← Finset.mul_sum]
  change ν i * (star ν ⬝ᵥ v) = 0
  rw [hv, mul_zero]
theorem mooreCofactor_normal_zero_of_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (ν v : Fin n → Quaternion ℝ) (hv : v ≠ 0)
    (hAv : A *ᵥ v = 0) (horth : star ν ⬝ᵥ v = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (mooreCofactor n A) ν).re = 0 := by
  have hzero (t : ℝ) : mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer ν) = 0 := by
    apply mooreDet_zero_of_kernel n _ _ v _ hv
    · change (A + t • OAI.Analysis.Calculus.Quaternion.outer ν)ᴴ = A + t • OAI.Analysis.Calculus.Quaternion.outer ν
      rw [Matrix.conjTranspose_add, quaternionMatrix_conjTranspose_real_smul,
        hA, OAI.Analysis.Calculus.Quaternion.outer_isHermitian]
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hAv,
        outer_mulVec_orthogonal ν v horth, smul_zero, add_zero]
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer ν) 0
  have hc : HasDerivAt (fun t : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer ν)) 0 0 := by
    simpa only [hzero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have he := hd.unique hc
  simp only [zero_smul, add_zero] at he
  rw [← mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer ν) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian ν),
    realTrace_mul_outer] at he
  exact he
theorem mooreCofactor_normal_zero_of_tangential_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (ν v : Fin n → Quaternion ℝ) (hv : v ≠ 0)
    (horth : star ν ⬝ᵥ v = 0) (q : Quaternion ℝ)
    (hAv : A *ᵥ v = fun i ↦ ν i * q) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (mooreCofactor n A) ν).re = 0 := by
  by_cases hq : q = 0
  · apply mooreCofactor_normal_zero_of_kernel A hA ν v hv _ horth
    simpa only [hq, mul_zero, Pi.zero_def] using hAv
  · have hCV : (fun i ↦ (mooreCofactor n A *ᵥ ν) i * q) = mooreDet n A • v := by
      rw [← mulVec_right_mul, ← hAv, Matrix.mulVec_mulVec, mooreCofactor_mul A hA]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hd := congrArg (fun w ↦ star ν ⬝ᵥ w) hCV
    rw [dotProduct_right_mul] at hd
    have hr : star ν ⬝ᵥ (mooreDet n A • v) = 0 := by
      change (∑ i, star (ν i) * (mooreDet n A • v i)) = 0
      simp only [mul_smul_comm, ← Finset.smul_sum]
      change mooreDet n A • (star ν ⬝ᵥ v) = 0
      rw [horth, smul_zero]
    rw [hr, ← quaternionForm_eq_dotProduct] at hd
    have hz := (mul_eq_zero.mp hd).resolve_right hq
    rw [hz]
    rfl
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Green.SecondGreenQuaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem quaternion_current_second_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0) :
    (∫ x in {x | r x < 0}, u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      ∫ x in {x | r x < 0}, v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        (fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) * fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector q))) = 0 := by
    rw [realCoefficients_quadratic]
    exact hnormal x hx
  have h := real_operator_second_green OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hb hrne huz hn
  have he (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [he u hu, he v hv, OAI.Analysis.PDE.Dirichlet.realHessian] using h
theorem moore_cofactor_second_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm
      (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0) :
    (∫ x in {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green e hA (fun _ => OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x b => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b)
    hu hv hr hb hrne huz hnormal
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h
theorem moore_cofactor_second_green_of_tangential_kernel {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hkernel : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0 ∧ ∃ a : Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x *ᵥ w = fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a) :
    (∫ x in {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green e hψ hu hv hr hb hrne huz
  intro x hx
  obtain ⟨w, hw, horth, a, ha⟩ := hkernel x hx
  exact OAI.LinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hψ.of_le (by norm_num)).contDiffAt)
    _ w hw horth a ha
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.PencilBoundary ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise
theorem quaternion_tensor_mulVec {n : ℕ} (p q v : Fin n → Quaternion ℝ) :
    (Matrix.of (fun i j => p i * star (q j))) *ᵥ v = fun i => p i * (star q ⬝ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, Finset.mul_sum, Pi.star_apply]
theorem quaternionHessian_add_mul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [smul_eq_mul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu t x
theorem boundary_pencil_tangential_kernel {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hrne : fderiv ℝ r x ≠ 0) (hx : r x = 0)
    (huz : ∀ y, r y = 0 → u y = 0) (v : Fin n → Quaternion ℝ)
    (hRv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0)
    (hBv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0)
    (horth : star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    ∃ a : Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x *ᵥ v =
      fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a := by
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    Filter.Eventually.of_forall (fun y hy => huz y (hy.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
    hrne (hu.differentiable (by norm_num) x) hz
  obtain ⟨l, hl⟩ := OAI.Analysis.PDE.Dirichlet.boundary_quaternionHessian_decomposition e hr hu hrne hz ha
  refine ⟨t • (star l ⬝ᵥ v), ?_⟩
  rw [quaternionHessian_add_mul e hB hu t x, hl]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hBv, hRv,
    quaternion_tensor_mulVec, horth, mul_zero, smul_zero, zero_add]
  funext i
  change t • (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (star l ⬝ᵥ v) + 0) =
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (t • (star l ⬝ᵥ v))
  rw [add_zero]
  exact (mul_smul_comm t (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i) (star l ⬝ᵥ v)).symm
theorem boundary_pencil_normal_cofactor_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ v : Fin n → Quaternion ℝ, v ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x))
      (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · have hg : OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x = 0 := by
      funext i
      simp [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd]
    simp [hg, OAI.Analysis.PDE.Dirichlet.quaternionForm]
  obtain ⟨v, hv, hRv, hBv, horth⟩ := hcommon x hx
  obtain ⟨a, ha⟩ := boundary_pencil_tangential_kernel e hr hu hB t x hd hx huz v hRv hBv horth
  exact OAI.LinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add (contDiff_const.mul hu)).contDiffAt)
    _ v hv horth a ha
theorem pencil_second_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) :
    (∫ x in {x | r x < 0}, u x * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  exact moore_cofactor_second_green e (hB.add (contDiff_const.mul hu))
    (hu.of_le (by norm_num)) hv hr hb hrne huz
    (boundary_pencil_normal_cofactor_zero e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t huz hcommon)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Variation ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem continuous_hermitianBlock {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ) :
    Continuous (fun D : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ hermitianBlock ell c D) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply i)
theorem mooreCofactor_hermitianBlock_normal_posSemidef {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosSemidef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  let f : ℝ → ℝ := fun t ↦
    mooreDet (n + 1) (hermitianBlock ell c (D + t • 1) + coordinateProjector (n + 1) 0) -
      mooreDet (n + 1) (hermitianBlock ell c (D + t • 1)) - mooreDet n (D + t • 1)
  have hp : Continuous (fun t : ℝ ↦ D + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hb := (continuous_hermitianBlock ell c).comp hp
  have hf : Continuous f :=
    (((continuous_mooreDet (n + 1)).comp (hb.add continuous_const)).sub
      ((continuous_mooreDet (n + 1)).comp hb)).sub ((continuous_mooreDet n).comp hp)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := mooreCofactor_hermitianBlock_normal ell c (D + t • 1)
      (complexify_add_pos_identity D hD ht)
    rw [mooreCofactor_diag] at h
    exact sub_eq_zero.mpr h
  have htzero : Tendsto f (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr' (by
      filter_upwards [he] with t h
      exact h.symm)
  have hz : f 0 = 0 := tendsto_nhds_unique ht htzero
  rw [mooreCofactor_diag]
  simpa only [f, zero_smul, add_zero, sub_eq_zero] using hz
theorem integral_mooreDifferential_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ) :
    (∫ t in a..b, mooreDifferential n (A + t • D) D) =
      mooreDet n (A + b • D) - mooreDet n (A + a • D) := by
  have hp : Continuous (fun t : ℝ ↦ (A + t • D, D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc := (continuous_mooreDifferential n).comp hp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_mooreDet_affine A D t) (hc.intervalIntegrable a b)
theorem integral_mooreCofactor_pairing {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) (a b : ℝ) :
    (∫ t in a..b, realTrace (mooreCofactor n (A + t • D) * D)) =
      mooreDet n (A + b • D) - mooreDet n (A + a • D) := by
  simp_rw [mooreCofactor_pairing n _ D hD]
  exact integral_mooreDifferential_affine A D a b
theorem integral_mooreCofactor_segment {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    (∫ t in (0 : ℝ)..1, realTrace (mooreCofactor n (A + t • D) * D)) =
      mooreDet n (A + D) - mooreDet n A := by
  simpa using integral_mooreCofactor_pairing A D hD 0 1
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Green.PencilIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory Measure OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
section Fubini
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]
theorem integral_interval_swap_bounded {S : Set E} (hb : Bornology.IsBounded S)
    {f : ℝ × E → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, ∫ x in S, f (t, x)) =
      ∫ x in S, ∫ t in (0 : ℝ)..1, f (t, x) := by
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hbI : Bornology.IsBounded (Ioc (0 : ℝ) 1) :=
    isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  exact OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (hbI.prod hb) hf
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem continuous_pencil_density {n : ℕ} {w : E → ℝ}
    {A D V : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hw : Continuous w) (hA : Continuous A) (hD : Continuous D) (hV : Continuous V) :
    Continuous (fun p : ℝ × E => w p.2 * OAI.LinearAlgebra.Moore.mooreDifferential n
      (A p.2 + p.1 • D p.2) (V p.2)) := by
  have hmat : Continuous (fun p : ℝ × E => A p.2 + p.1 • D p.2) :=
    (hA.comp continuous_snd).add (continuous_fst.smul (hD.comp continuous_snd))
  have hp : Continuous (fun p : ℝ × E =>
      (A p.2 + p.1 • D p.2, V p.2)) := hmat.prodMk (hV.comp continuous_snd)
  have hd : Continuous (fun p : ℝ × E =>
      OAI.LinearAlgebra.Moore.mooreDifferential n (A p.2 + p.1 • D p.2) (V p.2)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp hp
  exact (hw.comp continuous_snd).mul hd
theorem integrate_pencil_green {n : ℕ} {S : Set E} (hb : Bornology.IsBounded S)
    {u v : E → ℝ} {A D V : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hu : Continuous u) (hv : Continuous v)
    (hA : Continuous A) (hD : Continuous D) (hV : Continuous V)
    (hgreen : ∀ t : ℝ,
      (∫ x in S, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (V x)) =
      ∫ x in S, v x * OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (D x)) :
    (∫ x in S, ∫ t in (0 : ℝ)..1, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (V x)) =
      ∫ x in S, v x * (OAI.LinearAlgebra.Moore.mooreDet n (A x + D x) - OAI.LinearAlgebra.Moore.mooreDet n (A x)) := by
  rw [← integral_interval_swap_bounded hb (continuous_pencil_density hu hA hD hV)]
  simp_rw [hgreen]
  rw [integral_interval_swap_bounded hb (continuous_pencil_density hv hA hD hD)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [intervalIntegral.integral_const_mul, OAI.LinearAlgebra.Moore.integral_mooreDifferential_affine]
  simp
end Fubini
theorem determinant_pencil_energy_variation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) :
    (∫ x in {x | r x < 0}, ∫ t in (0 : ℝ)..1, u x * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in {x | r x < 0}, v x *
      (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hgreen (t : ℝ) := pencil_second_green e hr hu hB (hv.of_le (by norm_num)) t
    hb hrne huz hcommon
  simp_rw [quaternionHessian_add_mul e (hB.of_le (by norm_num)) (hu.of_le (by norm_num))] at hgreen ⊢
  have he := integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num))] using he
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellQuaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem quaternion_current_second_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        (fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) * fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector q))) = 0 := by
    rw [realCoefficients_quadratic]
    exact hnormal x hx
  have h := real_operator_second_green_cell c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hrne huz hn hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem moore_cofactor_second_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm
      (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_cell e c a b hab hA
    (fun _ => OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hnormal hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h
theorem pencil_second_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_cell e c a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hrne huz
    (boundary_pencil_normal_cofactor_zero e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t huz hcommon) hface
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.TimeTest ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem second_fderiv_comp_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (L y))) x a b =
      fderiv ℝ (fderiv ℝ f) (L x) (L a) (L b) := by
  have hfL : ContDiff ℝ 2 (fun y => f (L y)) := hf.comp L.contDiff
  have hfirst : (fun y => fderiv ℝ (fun z => f (L z)) y b) =
      fun y => fderiv ℝ f (L y) (L b) := by
    funext y
    have h := congrArg (fun Q : E →L[ℝ] ℝ => Q b)
      (fderiv_comp y (hf.differentiable (by norm_num) (L y)) L.differentiableAt)
    simpa [Function.comp_def] using h
  have hg : ContDiff ℝ 1 (fun z => fderiv ℝ f z (L b)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  calc
    _ = fderiv ℝ (fun y => fderiv ℝ (fun z => f (L z)) y b) x a :=
      (directional_twice hfL a b x).symm
    _ = fderiv ℝ (fun y => fderiv ℝ f (L y) (L b)) x a := by rw [hfirst]
    _ = fderiv ℝ (fun z => fderiv ℝ f z (L b)) (L x) (L a) := by
      simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q a)
        (fderiv_comp x (hg.differentiable (by norm_num) (L x)) L.differentiableAt)
    _ = _ := directional_twice hf (L a) (L b) (L x)
public def timeProjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s where
  toFun x := WithLp.toLp 2 (fun p => x (0, p.2))
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl
public def timeProjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s :=
  (timeProjectionLinear n s).toContinuousLinearMap
theorem timeProjection_coordinate_zero (n s : ℕ) (α : Fin s) :
    timeProjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (0, α)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (0, α) := by
  ext p
  obtain ⟨p, β⟩ := p
  have hp : p = 0 := Fin.eq_zero p
  subst p
  simp [timeProjection, timeProjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
theorem timeProjection_coordinate_succ (n s : ℕ) (i : Fin n) (α : Fin s) :
    timeProjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (i.succ, α)) = 0 := by
  ext p
  simp [timeProjection, timeProjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector]
theorem quaternionHessian_time_zero_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x 0 0 =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e η (timeProjection n s x) 0 0 := by
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_zero]
theorem quaternionHessian_time_succ_row {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (j : Fin (n + 1)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x i.succ j = 0 := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_succ]
theorem quaternionHessian_time_succ_col {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin (n + 1)) (j : Fin n) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x i j.succ = 0 := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_succ]
theorem quaternionHessian_time_only {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x =
      Laplacian.laplacian η (timeProjection n s x) • OAI.LinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [quaternionHessian_time_zero_zero e hη]
      have ht := OAI.Analysis.PDE.Dirichlet.quaternionHessian_trace e he hη.contDiffAt (x := timeProjection n s x)
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one] at ht
      rw [ht]
      ext <;> simp [OAI.LinearAlgebra.Moore.coordinateProjector]
    · rw [quaternionHessian_time_succ_col e hη]
      simp [OAI.LinearAlgebra.Moore.coordinateProjector]
  · rw [quaternionHessian_time_succ_row e hη]
    simp [OAI.LinearAlgebra.Moore.coordinateProjector]
theorem realTrace_mul_time_test {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
      Laplacian.laplacian η (timeProjection n s x) * (A 0 0).re := by
  rw [quaternionHessian_time_only e he hη, Matrix.mul_smul,
    OAI.LinearAlgebra.Moore.realTrace_smul, OAI.LinearAlgebra.Moore.realTrace_mul_coordinate]
theorem mooreCofactor_normal_of_spatial_posSemidef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hD : (OAI.LinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosSemidef) :
    (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1) A 0 0).re = OAI.LinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) := by
  have h := OAI.LinearAlgebra.Moore.mooreCofactor_hermitianBlock_normal_posSemidef (A 0 0).re
    (fun i => A i.succ 0) (A.submatrix Fin.succ Fin.succ) hD
  rw [← OAI.LinearAlgebra.Moore.hermitianBlock_reconstruct A hA] at h
  exact h
theorem mooreDifferential_time_test {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hD : (OAI.LinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosSemidef)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.LinearAlgebra.Moore.mooreDifferential (n + 1) A
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
      Laplacian.laplacian η (timeProjection n s x) *
        OAI.LinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) := by
  have ht : ContDiff ℝ 2 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  rw [← OAI.LinearAlgebra.Moore.mooreCofactor_pairing (n + 1) A _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e ht.contDiffAt),
    realTrace_mul_time_test e he hη, mooreCofactor_normal_of_spatial_posSemidef A hA hD]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeakLaplacian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
public def spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  u x * ∫ t in (0 : ℝ)..1, OAI.LinearAlgebra.Moore.mooreDet n
    ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix Fin.succ Fin.succ)
theorem determinant_energy_weak_time_laplacian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η) (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x, r x < 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef) :
    (∫ x in {x | r x < 0}, Laplacian.laplacian η (timeProjection n s x) *
      spatialPencilEnergyDensity e B u x) =
    ∫ x in {x | r x < 0}, η (timeProjection n s x) *
      (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  have hv := determinant_pencil_energy_variation e hr hu hB htest hb hrne huz hcommon
  rw [← hv]
  apply setIntegral_congr_fun (isOpen_lt hr.continuous continuous_const).measurableSet
  intro x hx
  dsimp only
  unfold spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  rw [mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx t ht')]
  ring
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellPencil ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem determinant_pencil_energy_variation_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∫ t in (0 : ℝ)..1, u x * OAI.LinearAlgebra.Moore.mooreDifferential n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hgreen (t : ℝ) := pencil_second_green_cell e c a b hab hr hu hB
    (hv.of_le (by norm_num)) t hrne huz hcommon (hface t)
  simp_rw [quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he
theorem determinant_energy_weak_time_laplacian_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * spatialPencilEnergyDensity e B u x) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) *
      (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  have hv := determinant_pencil_energy_variation_cell e c a b hab hr hu hB htest
    hrne huz hcommon hface
  rw [← hv]
  apply setIntegral_congr_fun ((isClosed_Icc.preimage
    (euclideanCoordinates c).continuous).measurableSet.inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  dsimp only
  unfold spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  rw [mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx t ht')]
  ring
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
public def timeSpaceIndexEquiv (n s : ℕ) :
    (Fin 1 × Fin s) ⊕ (Fin n × Fin s) ≃ Fin (n + 1) × Fin s where
  toFun := Sum.elim (fun p => (0, p.2)) (fun p => (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl (0, p.2)) (fun i => Sum.inr (i, p.2)) p.1
  left_inv p := by
    rcases p with ⟨i, α⟩ | ⟨i, α⟩
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
public def timeSpaceEquiv (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ᵐ
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s :=
  (MeasurableEquiv.toLp 2 ((Fin (n + 1) × Fin s) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.toLp 2 ((Fin 1 × Fin s) → ℝ)).prodCongr
      (MeasurableEquiv.toLp 2 ((Fin n × Fin s) → ℝ)))
theorem measurePreserving_timeSpaceEquiv (n s : ℕ) :
    MeasurePreserving (timeSpaceEquiv n s) := by
  exact (((PiLp.volume_preserving_ofLp (Fin (n + 1) × Fin s)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((PiLp.volume_preserving_toLp (Fin 1 × Fin s)).prod
      (PiLp.volume_preserving_toLp (Fin n × Fin s)))
theorem timeSpaceEquiv_fst (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    (timeSpaceEquiv n s x).1 = timeProjection n s x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (0, α)) = x (0, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
theorem timeSpaceEquiv_snd_apply (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (α : Fin s) :
    (timeSpaceEquiv n s x).2 (i, α) = x (i.succ, α) := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (i.succ, α)) = x (i.succ, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
public def spatialInjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun x := WithLp.toLp 2 (fun p => Fin.cases 0 (fun i => x (i, p.2)) p.1)
  map_add' x y := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c x := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
public def spatialInjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  (spatialInjectionLinear n s).toContinuousLinearMap
public def timeInjection (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  WithLp.toLp 2 (fun p => Fin.cases (z (0, p.2)) (fun _ => 0) p.1)
public def fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s := timeInjection n s z + spatialInjection n s y
theorem timeSpaceEquiv_symm_apply (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpaceEquiv n s).symm (z, y) = fiberEmbedding n s z y := by
  apply (timeSpaceEquiv n s).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [timeSpaceEquiv_fst]
    ext ⟨i, α⟩
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [timeProjection, timeProjectionLinear, fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]
  · ext ⟨i, α⟩
    rw [timeSpaceEquiv_snd_apply]
    simp [fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]
theorem timeProjection_fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : timeProjection n s (fiberEmbedding n s z y) = z := by
  rw [← timeSpaceEquiv_fst, ← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]
theorem continuous_fiberEmbedding (n s : ℕ) :
    Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => fiberEmbedding n s p.1 p.2) := by
  have ht : Continuous (timeInjection n s) := by
    unfold timeInjection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) × Fin s => ℝ)).comp
    apply continuous_pi
    intro p
    refine Fin.cases ?_ (fun i => ?_) p.1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 1 × Fin s => ℝ) (0, p.2)
    · exact continuous_const
  exact (ht.comp continuous_fst).add ((spatialInjection n s).continuous.comp continuous_snd)
theorem integral_fiberEmbedding {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : Integrable f) :
    (∫ x, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
      f (fiberEmbedding n s z y) := by
  have hmp := (measurePreserving_timeSpaceEquiv n s).symm
  have hi : Integrable (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      f ((timeSpaceEquiv n s).symm p)) := hmp.integrable_comp_of_integrable hf
  calc
    _ = ∫ p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s, f ((timeSpaceEquiv n s).symm p) :=
      (hmp.integral_comp (timeSpaceEquiv n s).symm.measurableEmbedding f).symm
    _ = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
        f ((timeSpaceEquiv n s).symm (z, y)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod _ hi
    _ = _ := by simp only [timeSpaceEquiv_symm_apply]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem integral_sublevel_fibers {n s : ℕ} {r f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hr : Continuous r) (hf : IntegrableOn f {x | r x < 0}) :
    (∫ x in {x | r x < 0}, f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y in {y | r (fiberEmbedding n s z y) < 0},
        f (fiberEmbedding n s z y) := by
  have hS : MeasurableSet {x | r x < 0} := (isOpen_lt hr continuous_const).measurableSet
  rw [← integral_indicator hS,
    integral_fiberEmbedding ((integrable_indicator_iff hS).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : Continuous (fun y => fiberEmbedding n s z y) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have hSz : MeasurableSet {y | r (fiberEmbedding n s z y) < 0} :=
    (isOpen_lt (hr.comp hz) continuous_const).measurableSet
  rw [← integral_indicator hSz]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Set.indicator, Set.mem_ofPred_eq]
theorem integral_sublevel_time_weight {n s : ℕ} {r f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hr : Continuous r) (ρ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (hf : IntegrableOn (fun x => ρ (timeProjection n s x) * f x) {x | r x < 0}) :
    (∫ x in {x | r x < 0}, ρ (timeProjection n s x) * f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ρ z *
        ∫ y in {y | r (fiberEmbedding n s z y) < 0}, f (fiberEmbedding n s z y) := by
  rw [integral_sublevel_fibers hr hf]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeProjection_fiberEmbedding]
  rw [integral_const_mul]
theorem continuous_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (spatialPencilEnergyDensity e B u) := by
  have hBH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB
  have huH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  have hmat : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp continuous_fst).add (continuous_snd.smul (huH.comp continuous_fst))
  have hsub : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply j.succ).comp ((continuous_apply i.succ).comp hmat)))
  have hdet : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hsub
  have hp : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + p.2 * u y) p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only [quaternionHessian_add_mul e (hB.of_le (by norm_num))
      (hu.of_le (by norm_num))] using hdet
  exact hu.continuous.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp 0 1)
public def fiberDeterminantEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in {y | r (fiberEmbedding n s z y) < 0},
    spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)
public def fiberDeterminantDifference {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in {y | r (fiberEmbedding n s z y) < 0},
    OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => B x + u x) (fiberEmbedding n s z y)) -
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B (fiberEmbedding n s z y))
theorem continuous_time_laplacian {s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 3 η) :
    Continuous (Laplacian.laplacian η) := by
  have hc := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hη
  refine (Quaternion.continuous_re.comp
    ((continuous_apply 0).comp ((continuous_apply 0).comp hc))).congr ?_
  intro z
  have ht := OAI.Analysis.PDE.Dirichlet.quaternionHessian_trace e he (hη.of_le (by norm_num)).contDiffAt (x := z)
  simpa only [Function.comp_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_one, Quaternion.re_coe] using!
    congrArg (fun q : Quaternion ℝ => q.re) ht
theorem fiberDeterminantEnergy_weak_laplacian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η) (hb : Bornology.IsBounded {x | r x < 0})
    (hrne : ∀ x ∈ closure {x | r x < 0}, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x, r x < 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef) :
    (∫ z, Laplacian.laplacian η z * fiberDeterminantEnergy e r B u z) =
      ∫ z, η z * fiberDeterminantDifference e r B u z := by
  have hden := continuous_spatialPencilEnergyDensity e hB hu
  have hΔ := continuous_time_laplacian e he hη
  have hd1 : Continuous (fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1)
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hd0 : Continuous (fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
  have hi1 := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
    ((hΔ.comp (timeProjection n s).continuous).mul hden)
  have hi2 : IntegrableOn (fun x => η (timeProjection n s x) *
      (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x))) {x | r x < 0} :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
    ((hη.continuous.comp (timeProjection n s).continuous).mul (hd1.sub hd0))
  unfold fiberDeterminantEnergy fiberDeterminantDifference
  rw [← integral_sublevel_time_weight hr.continuous _ hi1,
    ← integral_sublevel_time_weight hr.continuous _ hi2]
  exact determinant_energy_weak_time_laplacian e he hr hu hB hη hb hrne huz hcommon hspatial
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellFiber ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem integral_set_fibers {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : IntegrableOn f S) :
    (∫ x in S, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s,
      ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [← integral_indicator hS,
    integral_fiberEmbedding ((integrable_indicator_iff hS).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : Continuous (fun y => fiberEmbedding n s z y) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  rw [← integral_indicator (hS.preimage hz.measurable)]
  apply integral_congr_ae
  filter_upwards [] with y
  rfl
theorem integral_set_time_weight {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (ρ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (hf : IntegrableOn (fun x => ρ (timeProjection n s x) * f x) S) :
    (∫ x in S, ρ (timeProjection n s x) * f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ρ z *
        ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [integral_set_fibers hS hf]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeProjection_fiberEmbedding]
  rw [integral_const_mul]
public def setFiberDeterminantEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)
public def setFiberDeterminantDifference {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => B x + u x) (fiberEmbedding n s z y)) -
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B (fiberEmbedding n s z y))
theorem cellFiberDeterminantEnergy_weak_laplacian {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ y, r y = 0 → u y = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * setFiberDeterminantEnergy e
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) B u z) =
    ∫ z, η z * setFiberDeterminantDifference e
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) B u z := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hden := continuous_spatialPencilEnergyDensity e hB hu
  have hΔ := continuous_time_laplacian e he hη
  have hd1 : Continuous (fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1)
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hd0 : Continuous (fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
  have hi1 := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
    ((hΔ.comp (timeProjection n s).continuous).mul hden)
  have hi2 : IntegrableOn (fun x => η (timeProjection n s x) *
      (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hη.continuous.comp (timeProjection n s).continuous).mul (hd1.sub hd0))
  unfold setFiberDeterminantEnergy setFiberDeterminantDifference
  rw [← integral_set_time_weight hS _ hi1, ← integral_set_time_weight hS _ hi2]
  exact determinant_energy_weak_time_laplacian_cell e he c a b hab hr hu hB hη
    hrne huz hcommon hspatial hface
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CombinedDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
public def combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  -u x * (A x 0 0).re + lam⁻¹ * spatialPencilEnergyDensity e B u x
public def setFiberCombinedEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S, combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)
theorem continuous_quaternion_real : Continuous (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional
theorem continuous_current_mass {n s : ℕ}
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) : Continuous (fun x => (A x 0 0).re) := by
  apply continuous_quaternion_real.comp
  exact (continuous_apply 0).comp ((continuous_apply 0).comp hA)
theorem continuous_current_pairing {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : Continuous A) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 3 u) :
    Continuous (fun x => OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) := by
  have hH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  change Continuous (fun x => (∑ i, ∑ j, A x i j * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x j i).re)
  apply continuous_quaternion_real.comp
  fun_prop
theorem continuous_combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (combinedEnergyDensity e lam A B u) :=
  (hu.continuous.neg.mul (continuous_current_mass hA)).add
    (continuous_const.mul (continuous_spatialPencilEnergyDensity e hB hu))
theorem spatial_hessian_segment_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (h0 : (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (h1 : (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ)).PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
      Fin.succ Fin.succ)).PosSemidef := by
  have h := OAI.Analysis.PDE.Energy.hessian_segment e hB hu t x
  simp only [smul_eq_mul] at h
  rw [h]
  change (OAI.LinearAlgebra.Moore.complexify (t • (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
    Fin.succ Fin.succ + (1 - t) • (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef
  rw [OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact (h1.smul ht.1).add (h0.smul (sub_nonneg.mpr ht.2))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ParametricIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped ContDiff Topology
universe u v
variable {E A F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
public def partialFirstDerivative (f : E × A → F) (p : E × A) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E A)
omit [ProperSpace E] [CompleteSpace F] in
theorem contDiffOn_partialFirstDerivative {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (partialFirstDerivative f) Ω := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf).2.clm_comp contDiffOn_const
omit [ProperSpace E] [CompleteSpace F] in
theorem hasFDerivAt_first_section {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    {f : E × A → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (x : E) (a : A) (hxa : (x, a) ∈ Ω) :
    HasFDerivAt (fun y => f (y, a)) (partialFirstDerivative f (x, a)) x := by
  have hpair : HasFDerivAt (fun y : E => (y, a)) (ContinuousLinearMap.inl ℝ E A) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E A).hasFDerivAt (x := x)).add_const ((0 : E), a)
  exact ((hf.differentiableOn (by simp) _ hxa).differentiableAt
    (hΩ.mem_nhds hxa)).hasFDerivAt.comp x hpair
omit [CompleteSpace F] in
theorem hasFDerivAt_compact_parametric_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (f : E × A → F)
    (hf : ContDiffOn ℝ ∞ f Ω) (s : α → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, f (y, s t) ∂μ)
      (∫ t, partialFirstDerivative f (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × α => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : Set.MapsTo (fun p : E × α => (p.1, s p.2)) (U ×ˢ Set.univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × α => f (p.1, s p.2)) (U ×ˢ Set.univ) :=
    hf.continuousOn.comp hmap.continuousOn hmaps
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun y => f (y, s p.2)) p.1) (U ×ˢ Set.univ) := by
    apply ((contDiffOn_partialFirstDerivative hΩ hf).continuousOn.comp
      hmap.continuousOn hmaps).congr
    intro p hp
    exact (hasFDerivAt_first_section hΩ hf p.1 (s p.2) (hdom p.1 hp.1 p.2)).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => f (y, s t)) hx hcont hdcont
    (fun y hy t => (hasFDerivAt_first_section hΩ hf y (s t) (hdom y hy t)).differentiableAt)
    (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y, s t)) x) =
      (fun t => partialFirstDerivative f (x, s t)) := funext fun t =>
    (hasFDerivAt_first_section hΩ hf x (s t) (hdom x hx t)).fderiv
  rw [he] at h
  exact h
theorem contDiffOn_compact_parametric_integral_nat (n : ℕ)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (partialFirstDerivative f) (contDiffOn_partialFirstDerivative hΩ hf)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_compact_parametric_integral hU hΩ f hf s hs hdom hx).fderiv
theorem contDiffOn_compact_parametric_integral
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (s : α → A) (hs : Continuous s) (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_compact_parametric_integral_nat n hU hΩ f hf s hs hdom
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ParametricSet ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory
open scoped ContDiff Topology
universe u
variable {E A F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem contDiffOn_compact_setIntegral (μ : Measure A) {K S : Set A}
    (hK : IsCompact K) (_ : MeasurableSet S) (hSK : S ⊆ K) (hμK : μ K < ⊤)
    {U : Set E} (hU : IsOpen U) {Ω : Set (E × A)} (hΩ : IsOpen Ω)
    (f : E × A → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hdom : ∀ x ∈ U, ∀ t ∈ K, (x, t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in S, f (x, t) ∂μ) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (μ.restrict S) := ⟨by
    simpa only [Measure.restrict_apply_univ] using (measure_mono hSK).trans_lt hμK⟩
  let ν : Measure K := (μ.restrict S).comap Subtype.val
  have hh := contDiffOn_compact_parametric_integral (μ := ν) hU hΩ f hf
    (fun t : K => (t : A)) continuous_subtype_val (fun x hx t => hdom x hx t t.property)
  have he : (fun x => ∫ t : K, f (x, (t : A)) ∂ν) =
      (fun x => ∫ t in S, f (x, t) ∂μ) := by
    funext x
    have h := integral_subtype_comap (μ := μ.restrict S) hK.isClosed.measurableSet
      (fun t : A => f (x, t))
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet,
      inter_eq_right.mpr hSK] using! h
  rw [he] at hh
  exact hh
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.DensitySmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise
theorem contDiff_quaternionHessian_infty {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH : ContDiff ℝ ∞ (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH
theorem contDiff_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (spatialPencilEnergyDensity e B u) := by
  have hBH := contDiff_quaternionHessian_infty e hB
  have huH := contDiff_quaternionHessian_infty e hu
  have hmat : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp contDiff_fst).add (contDiff_snd.smul (huH.comp contDiff_fst))
  have hsub : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_apply_apply ℝ (Quaternion ℝ) i.succ j.succ).comp hmat
  let f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ → ℝ := fun p =>
    OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
      Fin.succ Fin.succ)
  have hf : ContDiff ℝ ∞ f := by
    simpa only [f] using! (OAI.LinearAlgebra.Moore.contDiff_mooreDet n ∞).comp hsub
  have hI : ContDiff ℝ ∞ (fun x => ∫ t in Ioc (0 : ℝ) 1, f (x, t)) := by
    apply contDiffOn_univ.mp
    exact contDiffOn_compact_setIntegral volume isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self isCompact_Icc.measure_lt_top isOpen_univ isOpen_univ
      f hf.contDiffOn (by intros; trivial)
  have he : spatialPencilEnergyDensity e B u =
      (fun x => u x * ∫ t in Ioc (0 : ℝ) 1, f (x, t)) := by
    funext x
    simp only [spatialPencilEnergyDensity, f,
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    dsimp only
    rw [quaternionHessian_add_mul e (hB.of_le (by norm_cast)) (hu.of_le (by norm_cast))]
  rw [he]
  exact hu.mul hI
theorem contDiff_quaternion_real (k : ℕ∞ω) :
    ContDiff ℝ k (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff
theorem contDiff_combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (combinedEnergyDensity e lam A B u) := by
  have hmass : ContDiff ℝ ∞ (fun x => (A x 0 0).re) :=
    (contDiff_quaternion_real ∞).comp ((contDiff_apply_apply ℝ (Quaternion ℝ) 0 0).comp hA)
  exact (hu.neg.mul hmass).add (contDiff_const.mul (contDiff_spatialPencilEnergyDensity e hB hu))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Height ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def imaginaryTime {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (z none - z (some none)) / (Real.sqrt 2 : ℂ)
theorem fiberDenominator_mul_height {d : ℕ} (z : Index d → ℂ) :
    fiberDenominator (ratio z) * z none = z none - z (some none) + phi z := by
  by_cases hY : z none = 0
  · simp [fiberDenominator, fiberQuadratic, ratio, phi, hY]
  · simp only [fiberDenominator, fiberQuadratic, ratio, phi]
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    field_simp
    ring
theorem fiber_phase_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : ‖phi z‖ ≤ a / 10 := by
  have hf := fiberMap_coordinate_norm_le_one (1 / 10) a z hr none
  have hf' : 10 * ‖phi z‖ / a ≤ 1 := by
    simpa [fiberMap, norm_div, norm_mul, abs_of_pos ha] using hf
  have := (div_le_iff₀ ha).mp hf'
  linarith
theorem fiberDenominator_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberDenominator (ratio z)‖ ≤ 201 / 200 := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖fiberQuadratic (ratio z) / 2‖ := norm_add_le _ _
    _ ≤ _ := by simp only [norm_one, norm_div]; norm_num; linarith
theorem fiber_time_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none - z (some none)‖ ≤ (201 / 200) * ‖z none‖ + a / 10 := by
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    rw [fiberDenominator_mul_height]
    ring
  rw [he]
  calc
    _ ≤ ‖fiberDenominator (ratio z) * z none‖ + ‖phi z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (fiberDenominator_norm_le a z hr)
        (norm_nonneg _)) (fiber_phase_norm_le a ha z hr)
theorem fiber_height_lower_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : (6 / 5) * a ≤ ‖z none - z (some none)‖) : a ≤ ‖z none‖ := by
  have hu := fiber_time_norm_le a ha z hr
  nlinarith [norm_nonneg (z none)]
theorem fiber_height_ge_scale {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : a ≤ ‖z none‖ := by
  apply fiber_height_lower_of_null_time a ha z hr
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs' : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht' : a ≤ ‖z none - z (some none)‖ / Real.sqrt 2 := by
    simpa [imaginaryTime, norm_div, abs_of_pos hs] using ht
  have hmul := (le_div_iff₀ hs).mp ht'
  nlinarith [mul_le_mul_of_nonneg_right hs' ha.le]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.TimeBounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem fiberDenominator_norm_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    (199 / 200 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hd : ‖(1 : ℂ) - fiberDenominator (ratio z)‖ ≤ (1 / 200 : ℝ) := by
    have he : (1 : ℂ) - fiberDenominator (ratio z) = - (fiberQuadratic (ratio z) / 2) := by
      unfold fiberDenominator
      ring
    rw [he, norm_neg, norm_div]
    norm_num
    linarith
  have hn := norm_sub_norm_le (1 : ℂ) (fiberDenominator (ratio z))
  norm_num at hn
  linarith
theorem fiber_height_upper_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖z none - z (some none)‖) :
    ‖z none‖ ≤ 2 * ‖z none - z (some none)‖ := by
  have he := congrArg norm (fiberDenominator_mul_height z)
  rw [norm_mul] at he
  have hb := norm_add_le (z none - z (some none)) (phi z)
  rw [← he] at hb
  have hl := mul_le_mul_of_nonneg_right (fiberDenominator_norm_lower a z hr) (norm_nonneg (z none))
  have hf := fiber_phase_norm_le a ha z hr
  nlinarith [norm_nonneg (z none - z (some none))]
theorem imaginaryTime_norm {d : ℕ} (z : Index d → ℂ) :
    ‖z none - z (some none)‖ = ‖imaginaryTime z‖ * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [imaginaryTime, abs_of_nonneg (Real.sqrt_nonneg _), hs]
theorem fiber_height_le_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hs₁ : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hs₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have ht' : a ≤ ‖z none - z (some none)‖ := by
    rw [imaginaryTime_norm]
    exact ht.trans (le_mul_of_one_le_right (norm_nonneg _) hs₁)
  have hy := fiber_height_upper_of_null_time a ha z hr ht'
  rw [imaginaryTime_norm] at hy
  nlinarith [mul_le_mul_of_nonneg_left hs₂ (norm_nonneg (imaginaryTime z))]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Transverse ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def radialHeight {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (phi z - z none * fiberQuadratic (ratio z)) / fiberDenominator (ratio z)
public def fiberRadialField {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => radialHeight z
  | some none => radialHeight z
  | some (some i) => ratio z i * (z none + radialHeight z)
theorem fiberRadialField_time_zero {d : ℕ} (z : Index d → ℂ) :
    fiberRadialField z none - fiberRadialField z (some none) = 0 := sub_self _
theorem ratioRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    ∑ b, ratioRow z i b * fiberRadialField z b = ratio z i := by
  simp [ratioRow, fiberRadialField, Fintype.sum_option]
  field_simp
  ring
theorem phaseRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hD : fiberDenominator (ratio z) ≠ 0) :
    ∑ b, phaseRow (ratio z) b * fiberRadialField z b = phi z := by
  simp only [Fintype.sum_option, phaseRow, fiberRadialField, one_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change -(fiberQuadratic (ratio z)) / 2 * radialHeight z +
    (radialHeight z + fiberQuadratic (ratio z) * (z none + radialHeight z)) = _
  unfold radialHeight
  have he : fiberDenominator (ratio z) = 1 + fiberQuadratic (ratio z) / 2 := rfl
  rw [he] at hD ⊢
  have h₂ : 2 + fiberQuadratic (ratio z) ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h₂]
  ring
theorem fiberJacobian_fiberRadialField {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fiberJacobian w a z *ᵥ fiberRadialField z = fiberMap w a z := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      phaseRow_fiberRadialField z hD, fiberMap]
    ring
  | some i =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      ratioRow_fiberRadialField z hY i, fiberMap]
    ring
theorem fderiv_fiberDefining_radial {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberDefining w a) z (fiberRadialField z) = 2 * (fiberDefining w a z + 1) := by
  have hf (i : Option (Fin d)) :=
    (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hd (i : Option (Fin d)) :
      fderiv ℝ (fun q => ‖fiberMap w a q i‖ ^ 2) z (fiberRadialField z) =
        2 * ‖fiberMap w a z i‖ ^ 2 := by
    rw [(hf i |>.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul]
    change inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) +
      inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) = _
    rw [fderiv_fiberMap w a z _ hY i, congrFun (fiberJacobian_fiberRadialField w a z hY hD) i]
    simp [] ; ring
  unfold fiberDefining
  rw [fderiv_sub_const, fderiv_fun_sum]
  · simp only [sum_apply, hd, ← Finset.mul_sum]
    ring
  · intro i _
    exact ((hf i).restrictScalars ℝ).norm_sq ℂ
theorem radial_transverse_coefficient {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    1 ≤ fderiv ℝ (fiberDefining (1 / 10) a) z (fiberRadialField z) +
      (fiberDefining (1 / 10) a z) ^ 2 := by
  rw [fderiv_fiberDefining_radial _ _ _ hY (fiberDenominator_ne_zero_on_fiber a z hr)]
  nlinarith [sq_nonneg (fiberDefining (1 / 10) a z + 1)]
theorem contDiffAt_radialHeight {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (radialHeight : (Index d → ℂ) → ℂ) z := by
  have hQ : ContDiffAt ℝ ⊤ (fun q => fiberQuadratic (ratio q)) z := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_ratio z hY i).mul (contDiffAt_ratio z hY i)
  have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
  have hDf : ContDiffAt ℝ ⊤ (fun q => fiberDenominator (ratio q)) z := by
    exact contDiffAt_const.add (hQ.div_const 2)
  have hN : ContDiffAt ℝ ⊤ (fun q => phi q - q none * fiberQuadratic (ratio q)) z :=
    (contDiffAt_phi_real z hY).sub (hYf.mul hQ)
  simpa only [radialHeight, div_eq_mul_inv, Pi.inv_apply] using! hN.mul (hDf.inv hD)
theorem contDiffAt_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none => exact contDiffAt_radialHeight z hY hD
  | some i =>
    cases i with
    | none => exact contDiffAt_radialHeight z hY hD
    | some i =>
      have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
      exact (contDiffAt_ratio z hY i).mul (hYf.add (contDiffAt_radialHeight z hY hD))
theorem radialHeight_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖radialHeight z‖ ≤ ‖z none‖ := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hD := fiberDenominator_norm_lower a z hr
  have hDpos : 0 < ‖fiberDenominator (ratio z)‖ := by linarith
  unfold radialHeight
  rw [norm_div, div_le_iff₀ hDpos]
  calc
    ‖phi z - z none * fiberQuadratic (ratio z)‖ ≤
        ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ := by
      simpa only [norm_mul] using norm_sub_le (phi z) (z none * fiberQuadratic (ratio z))
    _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 :=
      add_le_add hP (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ ‖z none‖ * ‖fiberDenominator (ratio z)‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hD (norm_nonneg (z none))]
theorem fiberRadialField_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberRadialField z‖ ≤ 2 * ‖z none‖ := by
  have hH := radialHeight_norm_le a z ha hay hr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖z none‖)).mpr
  intro i
  cases i with
  | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
  | some i =>
    cases i with
    | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
    | some i =>
      change ‖ratio z i * (z none + radialHeight z)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ 1 * (‖z none‖ + ‖radialHeight z‖) :=
          mul_le_mul (fiber_ratio_coordinate_le_one a z hr i) (norm_add_le _ _)
            (norm_nonneg _) (by norm_num)
        _ ≤ _ := by linarith
theorem fiberRadialField_norm_le_on_time_strip {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) (ht' : ‖imaginaryTime z‖ ≤ 4) :
    ‖fiberRadialField z‖ ≤ 24 := by
  have hb := fiberRadialField_norm_le a z ha (fiber_height_ge_scale a ha z hr ht) hr
  have hy := fiber_height_le_time a ha z hr ht
  linarith
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.RadialBounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem ratio_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    ratio (c • z) = ratio z := by
  funext i
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp [ratio, Complex.real_smul, mul_div_mul_left _ _ hc']
theorem phi_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    phi (c • z) = c • phi z := by
  have h := fiberDenominator_mul_height (c • z)
  rw [ratio_smul_real c hc z] at h
  have h' := fiberDenominator_mul_height z
  simp only [Pi.smul_apply, Complex.real_smul] at h ⊢
  linear_combination -h + (c : ℂ) * h'
theorem radialHeight_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    radialHeight (c • z) = c • radialHeight z := by
  unfold radialHeight
  rw [ratio_smul_real c hc z, phi_smul_real c hc z]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring
theorem fiberRadialField_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    fiberRadialField (c • z) = c • fiberRadialField z := by
  funext i
  cases i with
  | none => exact radialHeight_smul_real c hc z
  | some i =>
    cases i with
    | none => exact radialHeight_smul_real c hc z
    | some i =>
      simp only [fiberRadialField, ratio_smul_real c hc z,
        radialHeight_smul_real c hc z, Pi.smul_apply, Complex.real_smul]
      ring
theorem homogeneous_one_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : ℝ) (hc : c ≠ 0) (x : E)
    (hhom : ∀ q, f (c • q) = c • f q)
    (hf : DifferentiableAt ℝ f x) (hfc : DifferentiableAt ℝ f (c • x)) :
    fderiv ℝ f (c • x) = fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun q => f (c • q)) (c • fderiv ℝ f x) x := by
    simpa only [hhom, Pi.smul_def] using! hf.hasFDerivAt.const_smul c
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] F => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hev
  have := congrArg (fun w : F => c⁻¹ • w) hev
  simpa only [inv_smul_smul₀ hc] using this
theorem fiberRadialField_fderiv_smul {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) (c • z) =
      fderiv ℝ fiberRadialField z := by
  apply homogeneous_one_fderiv _ c hc z (fiberRadialField_smul_real c hc)
  · exact (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
  · apply (contDiffAt_fiberRadialField (c • z) _ _).differentiableAt (by norm_num)
    · intro hz
      have hh := congrArg norm hz
      simp only [Pi.smul_apply, norm_smul, norm_zero] at hh
      exact (mul_ne_zero (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hY)) hh
    · simpa only [ratio_smul_real c hc z] using hD
theorem fiber_norm_eq_height {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z‖ = ‖z none‖ := by
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (ha.trans_le hay))
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hS : z (some none) = phi z - z none * fiberQuadratic (ratio z) / 2 := by
    have h := fiberDenominator_mul_height z
    unfold fiberDenominator at h
    linear_combination h
  apply le_antisymm _ (norm_le_pi_norm z none)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  cases i with
  | none => exact le_rfl
  | some i =>
    cases i with
    | none =>
      rw [hS]
      calc
        _ ≤ ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ / 2 := by
          convert norm_sub_le (phi z) (z none * fiberQuadratic (ratio z) / 2) using 1 ;
            simp []
        _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 / 2 := by
          gcongr
        _ ≤ ‖z none‖ := by nlinarith [norm_nonneg (z none)]
    | some i =>
      have he : z (some (some i)) = ratio z i * z none := by simp [ratio, hY]
      rw [he, norm_mul]
      exact (mul_le_mul_of_nonneg_right (fiber_ratio_coordinate_le_one a z hr i)
        (norm_nonneg _)).trans_eq (one_mul _)
public def normalizedRadialSet (d : ℕ) : Set (Index d → ℂ) :=
  {z | ‖z‖ ≤ 1 ∧ ‖z none‖ = 1 ∧ (∑ i : Fin d, ‖z (some (some i))‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}
theorem isCompact_normalizedRadialSet (d : ℕ) : IsCompact (normalizedRadialSet d) := by
  have hp : Continuous (fun z : Index d → ℂ => ∑ i : Fin d, ‖z (some (some i))‖ ^ 2) := by fun_prop
  have hc : IsClosed (normalizedRadialSet d) := by
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    exact (isClosed_eq (continuous_apply none |>.norm) continuous_const).inter
      (isClosed_le hp continuous_const)
  apply (isCompact_closedBall (0 : Index d → ℂ) 1).of_isClosed_subset hc
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
theorem normalizedRadialSet_domain {d : ℕ} {z : Index d → ℂ}
    (hz : z ∈ normalizedRadialSet d) : z none ≠ 0 ∧ fiberDenominator (ratio z) ≠ 0 := by
  have hY : z none ≠ 0 := by
    intro h
    have := hz.2.1
    simp [h] at this
  refine ⟨hY, fiberDenominator_ne_zero _ ?_⟩
  have hs : (∑ i : Fin d, ‖ratio z i‖ ^ 2) = ∑ i : Fin d, ‖z (some (some i))‖ ^ 2 := by
    simp [ratio, hz.2.1]
  rw [hs]
  exact lt_of_le_of_lt hz.2.2 (by norm_num)
theorem normalize_mem_radialSet {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none‖⁻¹ • z ∈ normalizedRadialSet d := by
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hc : ‖z none‖⁻¹ ≠ 0 := inv_ne_zero hy.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [norm_smul, fiber_norm_eq_height a z ha hay hr, hy.ne']
  · simp [Pi.smul_apply, hy.ne']
  · have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
    have hi (i : Fin d) : ‖(‖z none‖⁻¹ • z) (some (some i))‖ = ‖ratio z i‖ := by
      simp [Pi.smul_apply, ratio, div_eq_mul_inv, mul_comm]
    simpa only [hi] using hb
theorem fiberRadialField_fderiv_uniform_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : Index d → ℂ),
      0 < a → a ≤ ‖z none‖ → fiberDefining (1 / 10) a z ≤ 0 →
      ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖ ≤ C := by
  have hcont : ContinuousOn
      (fun z => ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖)
      (normalizedRadialSet d) := by
    intro z hz
    obtain ⟨hY, hD⟩ := normalizedRadialSet_domain hz
    exact ((contDiffAt_fiberRadialField z hY hD).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_normalizedRadialSet d).exists_bound_of_continuousOn hcont
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro a z ha hay hr
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hY := norm_ne_zero_iff.mp hy.ne'
  have hz := normalize_mem_radialSet a z ha hay hr
  have hb := hB _ hz
  rw [fiberRadialField_fderiv_smul _ (inv_ne_zero hy.ne') z hY
    (fiberDenominator_ne_zero_on_fiber a z hr)] at hb
  exact (le_abs_self _).trans (hb.trans (by linarith [le_abs_self B]))
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Fiber ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def physicalLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℝ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)
public def physicalProjection (d : ℕ) : (Index d → ℂ) →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => Real.sqrt 2 • ContinuousLinearMap.proj none
    | some i => ContinuousLinearMap.proj (some (some i))
public def physicalTimeOffset {d : ℕ} (τ : ℂ) : Index d → ℂ
  | none => (Real.sqrt 2)⁻¹ • τ
  | some none => -(Real.sqrt 2)⁻¹ • τ
  | some (some _) => 0
public def physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Index d → ℂ :=
  physicalLift d q + physicalTimeOffset τ
public def physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) : ℝ :=
  fiberDefining w a (physicalEmbedding τ q)
public def physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Option (Fin d) → ℂ :=
  physicalProjection d (fiberRadialField (physicalEmbedding τ q))
theorem imaginaryTime_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    imaginaryTime (physicalEmbedding τ q) = τ := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [imaginaryTime, physicalEmbedding, physicalLift, physicalTimeOffset,
    ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg]
  field_simp
  linear_combination -τ * hs
theorem hasFDerivAt_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    HasFDerivAt (physicalEmbedding τ) (physicalLift d) q :=
  (physicalLift d).hasFDerivAt.add_const _
theorem contDiff_physicalEmbedding {d : ℕ} (τ : ℂ) :
    ContDiff ℝ ⊤ (physicalEmbedding (d := d) τ) :=
  (physicalLift d).contDiff.add contDiff_const
theorem physicalLift_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    physicalLift d (physicalRadialField τ q) = fiberRadialField (physicalEmbedding τ q) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none => simp [physicalLift, physicalProjection, physicalRadialField, hs]
  | some b =>
    cases b with
    | none => simp [physicalLift, physicalProjection, physicalRadialField, fiberRadialField, hs]
    | some i => rfl
theorem fderiv_physicalFiberDefining_radial {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    fderiv ℝ (physicalFiberDefining w a τ) q (physicalRadialField τ q) =
      2 * (physicalFiberDefining w a τ q + 1) := by
  have hr := (contDiffAt_fiberDefining w a (physicalEmbedding τ q) hY).differentiableAt (by norm_num)
  have he := hasFDerivAt_physicalEmbedding τ q
  have hh := hr.hasFDerivAt.comp q he
  rw [show physicalFiberDefining w a τ = fiberDefining w a ∘ physicalEmbedding τ from rfl,
    hh.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, physicalLift_physicalRadialField,
    Function.comp_apply] using fderiv_fiberDefining_radial w a (physicalEmbedding τ q) hY hD
theorem physical_radial_transverse_coefficient {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q (physicalRadialField τ q) +
      (physicalFiberDefining (1 / 10) a τ q) ^ 2 := by
  rw [fderiv_physicalFiberDefining_radial _ _ _ _ hY
    (fiberDenominator_ne_zero_on_fiber _ _ hr)]
  nlinarith [sq_nonneg (physicalFiberDefining (1 / 10) a τ q + 1)]
theorem contDiffAt_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalRadialField τ) q :=
  (physicalProjection d).contDiff.contDiffAt.comp q
    ((contDiffAt_fiberRadialField _ hY hD).comp q (contDiff_physicalEmbedding τ).contDiffAt)
theorem contDiffAt_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalFiberDefining w a τ) q :=
  (contDiffAt_fiberDefining w a _ hY).comp q (contDiff_physicalEmbedding τ).contDiffAt
theorem physicalFiberDefining_ge_neg_one {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) : -1 ≤ physicalFiberDefining w a τ q := by
  have : 0 ≤ ∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change -1 ≤ (∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2) - 1
  linarith
theorem physicalFiberDefining_regular_boundary {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q = 0) :
    fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q ≠ 0 := by
  have hd := fderiv_physicalFiberDefining_radial (1 / 10) a τ q hY
    (fiberDenominator_ne_zero_on_fiber a (physicalEmbedding τ q) hr.le)
  intro hz
  rw [hz, zero_apply, hr] at hd
  norm_num at hd
theorem physicalLift_norm_le (d : ℕ) : ‖physicalLift d‖ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  have h0 : ‖(Real.sqrt 2)⁻¹ • v none‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc
      _ ≤ 1 * ‖v none‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (norm_nonneg _)
      _ ≤ ‖v‖ := by simpa only [one_mul] using norm_le_pi_norm v none
  cases b with
  | none => exact h0
  | some b =>
    cases b with
    | none => exact h0
    | some i => exact norm_le_pi_norm v (some i)
theorem physicalProjection_norm_le (d : ℕ) : ‖physicalProjection d‖ ≤ 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    change ‖Real.sqrt 2 • v none‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (norm_le_pi_norm v none) (norm_nonneg _) (by norm_num)
  | some i =>
    exact (norm_le_pi_norm v (some (some i))).trans (by nlinarith [norm_nonneg v])
theorem physicalRadialField_uniform_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ‖physicalRadialField τ q‖ ≤ 48 ∧ ‖fderiv ℝ (physicalRadialField τ) q‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := fiberRadialField_fderiv_uniform_bound d
  refine ⟨2 * B, by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  have hay : a ≤ ‖z none‖ := fiber_height_ge_scale a ha z hr (by simpa only [htime] using ht)
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hD := fiberDenominator_ne_zero_on_fiber a z hr
  have hnorm : ‖fiberRadialField z‖ ≤ 24 := fiberRadialField_norm_le_on_time_strip a z ha hr
    (by simpa only [htime] using ht) (by simpa only [htime] using ht')
  constructor
  · exact ((physicalProjection d).le_opNorm _).trans
      ((mul_le_mul (physicalProjection_norm_le d) hnorm (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  · have hv := (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
    have hh := (physicalProjection d).hasFDerivAt.comp q
      (hv.hasFDerivAt.comp q (hasFDerivAt_physicalEmbedding τ q))
    change ‖fderiv ℝ (physicalProjection d ∘ fiberRadialField ∘ physicalEmbedding τ) q‖ ≤ 2 * B
    rw [hh.fderiv]
    calc
      _ ≤ ‖physicalProjection d‖ * (‖fderiv ℝ fiberRadialField z‖ * ‖physicalLift d‖) :=
        ((physicalProjection d).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * (B * 1) := by
        gcongr
        · exact physicalProjection_norm_le d
        · exact hb a z ha hay hr
        · exact physicalLift_norm_le d
      _ = _ := by ring
theorem physicalFiberDefining_fderiv_norm_lower {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (hr' : -(1 / 2 : ℝ) ≤ physicalFiberDefining (1 / 10) a τ q) :
    (1 / 48 : ℝ) ≤ ‖fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q‖ := by
  have hy := fiber_height_ge_scale a ha (physicalEmbedding τ q) hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
  have hY : physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hd := fderiv_physicalFiberDefining_radial (1 / 10) a τ q hY
    (fiberDenominator_ne_zero_on_fiber a _ hr)
  obtain ⟨C, hC, hb⟩ := physicalRadialField_uniform_bounds d
  have hv := (hb a τ q ha ht ht' hr).1
  have hn := (fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q).le_opNorm (physicalRadialField τ q)
  rw [hd, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hn
  have hm := mul_le_mul_of_nonneg_left hv
    (norm_nonneg (fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q))
  nlinarith
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Compact ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem fiber_collar_ratio_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ (1 / 50 : ℝ) := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  norm_num at hr
  linarith
theorem fiber_collar_phase_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (hr : fiberDefining (1 / 10) a z ≤ 1) : ‖phi z‖ ≤ a / 5 := by
  rw [fiberDefining_formula] at hr
  have hW : 0 ≤ (∑ i, ‖ratio z i‖ ^ 2) / (1 / 10 : ℝ) ^ 2 := by positivity
  have hp : 100 * ‖phi z‖ ^ 2 / a ^ 2 ≤ 2 := by linarith
  have hp' := (div_le_iff₀ (sq_pos_of_pos ha)).mp hp
  nlinarith [norm_nonneg (phi z)]
theorem fiber_collar_denominator_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ ∧
      ‖fiberDenominator (ratio z)‖ ≤ (101 / 100 : ℝ) := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_collar_ratio_bound a z hr)
  have hq : ‖fiberQuadratic (ratio z) / 2‖ ≤ (1 / 100 : ℝ) := by
    rw [norm_div]
    norm_num
    linarith
  have hu := norm_add_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  have hl := norm_sub_norm_le (1 : ℂ) (-(fiberQuadratic (ratio z) / 2))
  simp only [norm_one, norm_neg, sub_neg_eq_add] at hu hl
  change (99 / 100 : ℝ) ≤ ‖1 + fiberQuadratic (ratio z) / 2‖ ∧
    ‖1 + fiberQuadratic (ratio z) / 2‖ ≤ (101 / 100 : ℝ)
  constructor <;> linarith
theorem fiber_collar_height_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (ht : a ≤ ‖imaginaryTime z‖) (hr : fiberDefining (1 / 10) a z ≤ 1) :
    a ≤ ‖z none‖ ∧ ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hP := fiber_collar_phase_bound a z ha hr
  obtain ⟨hDl, hDu⟩ := fiber_collar_denominator_bounds a z hr
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    linear_combination -(fiberDenominator_mul_height z)
  have hT : ‖z none - z (some none)‖ ≤ ‖fiberDenominator (ratio z)‖ * ‖z none‖ + ‖phi z‖ := by
    rw [he]
    simpa only [norm_mul] using norm_sub_le (fiberDenominator (ratio z) * z none) (phi z)
  have hY : ‖fiberDenominator (ratio z)‖ * ‖z none‖ ≤ ‖z none - z (some none)‖ + ‖phi z‖ := by
    rw [← norm_mul, fiberDenominator_mul_height]
    exact norm_add_le _ _
  rw [imaginaryTime_norm] at hT hY
  have hsl : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hTlower := mul_le_mul_of_nonneg_left hsl (norm_nonneg (imaginaryTime z))
  have hTupper := mul_le_mul_of_nonneg_left hsu (norm_nonneg (imaginaryTime z))
  have hDlower := mul_le_mul_of_nonneg_right hDl (norm_nonneg (z none))
  have hDupper := mul_le_mul_of_nonneg_right hDu (norm_nonneg (z none))
  constructor <;> nlinarith
theorem physicalEmbedding_first {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Real.sqrt 2 • physicalEmbedding τ q none - τ = q none := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp [physicalEmbedding, physicalLift, physicalTimeOffset, smul_add, hs]
theorem physical_fiber_collar_norm_bound {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) : ‖q‖ ≤ 7 * ‖τ‖ := by
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  obtain ⟨hyl, hyu⟩ := fiber_collar_height_bounds a z ha (by simpa only [htime] using ht) hr
  rw [htime] at hyu
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hyl).ne'
  have hW := fiber_collar_ratio_bound a z hr
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    rw [← physicalEmbedding_first τ q]
    calc
      _ ≤ ‖Real.sqrt 2 • z none‖ + ‖τ‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z none‖ + ‖τ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
      _ ≤ _ := by linarith
  | some i =>
    have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
    have hi' : ‖ratio z i‖ ≤ 1 := by nlinarith [norm_nonneg (ratio z i)]
    have he : q (some i) = ratio z i * z none := by
      calc
        q (some i) = z (some (some i)) := by
          simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]
        _ = ratio z i * z none := by simp [ratio, hY]
    rw [he, norm_mul]
    have hb := mul_le_mul_of_nonneg_right hi' (norm_nonneg (z none))
    nlinarith [norm_nonneg τ]
theorem isClosed_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsClosed {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  let S : Set (Option (Fin d) → ℂ) := {q | a ≤ ‖physicalEmbedding τ q none‖}
  have hS : IsClosed S := isClosed_le continuous_const
    (((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).norm)
  have hc : ContinuousOn (physicalFiberDefining (1 / 10) a τ) S := by
    intro q hq
    exact (contDiffAt_physicalFiberDefining (1 / 10) a τ q
      (norm_ne_zero_iff.mp (ha.trans_le hq).ne')).continuousAt.continuousWithinAt
  have he : {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} =
      {q ∈ S | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
    ext q
    constructor
    · intro hq
      refine ⟨?_, hq⟩
      exact (fiber_collar_height_bounds a (physicalEmbedding τ q) ha
        (by simpa only [imaginaryTime_physicalEmbedding] using ht) (hq.trans hb)).1
    · exact fun hq => hq.2
  rw [he]
  exact hS.isClosed_le hc continuousOn_const
theorem isCompact_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsCompact {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) (7 * ‖τ‖)).of_isClosed_subset
    (isClosed_physical_fiber_sublevel a τ ha ht b hb)
  intro q hq
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    physical_fiber_collar_norm_bound a τ q ha ht (hq.trans hb)
theorem physical_fiber_collar_separation {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (q : Option (Fin d) → ℂ)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) :
    a ≤ ‖physicalEmbedding τ q none‖ ∧
      (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ :=
  ⟨(fiber_collar_height_bounds a (physicalEmbedding τ q) ha
      (by simpa only [imaginaryTime_physicalEmbedding] using ht) hr).1,
    (fiber_collar_denominator_bounds a (physicalEmbedding τ q) hr).1⟩
public def physicalRegularDomain {d : ℕ} (τ : ℂ) : Set (Option (Fin d) → ℂ) :=
  {q | physicalEmbedding τ q none ≠ 0 ∧ fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0}
theorem isOpen_physicalRegularDomain {d : ℕ} (τ : ℂ) :
    IsOpen (physicalRegularDomain (d := d) τ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hY : ContinuousAt (fun p => physicalEmbedding τ p none) q :=
    ((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).continuousAt
  have hQ : ContinuousAt (fun z : Index d → ℂ => fiberDenominator (ratio z))
      (physicalEmbedding τ q) := by
    have hp : ContDiffAt ℝ ⊤ (fun z : Index d → ℂ => fiberQuadratic (ratio z))
        (physicalEmbedding τ q) := by
      apply ContDiffAt.sum
      intro i _
      exact (contDiffAt_ratio _ hq.1 i).mul (contDiffAt_ratio _ hq.1 i)
    exact (contDiffAt_const.add (hp.div_const 2)).continuousAt
  have hD := hQ.comp (contDiff_physicalEmbedding τ).continuous.continuousAt
  exact Filter.inter_mem (hY.eventually_ne hq.1) (hD.eventually_ne hq.2)
theorem physical_fiber_collar_subset_regular {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ 1} ⊆
      physicalRegularDomain τ := by
  intro q hq
  obtain ⟨hy, hd⟩ := physical_fiber_collar_separation a τ ha ht q hq
  exact ⟨norm_ne_zero_iff.mp (ha.trans_le hy).ne',
    norm_ne_zero_iff.mp (show 0 < ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ by linarith).ne'⟩
theorem contDiffOn_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalFiberDefining (d := d) w a τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalFiberDefining w a τ q hq.1).contDiffWithinAt
theorem contDiffOn_physicalRadialField {d : ℕ} (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalRadialField (d := d) τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalRadialField τ q hq.1 hq.2).contDiffWithinAt
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Symbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem quaternion_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring
theorem quaternionRealTrace_outer {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ) :
    (∑ i, ((C * OAI.Analysis.Calculus.Quaternion.outer g) i i).re) = (quaternionForm C g).re := by
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternionForm, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * g j) (star (g i))
theorem mooreDifferential_outer_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (g : Fin n → Quaternion ℝ)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) (hg : g ≠ 0) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer g) := by
  have hC := OAI.LinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have hq := (OAI.LinearAlgebra.Moore.complexify_posDef_iff (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC g hg
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_inverse n A (OAI.Analysis.Calculus.Quaternion.outer g) C (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (OAI.Analysis.Calculus.Quaternion.outer_isHermitian g) hAC hCA, quaternionRealTrace_outer]
  exact mul_pos hdet hq
theorem moore_principalSymbol_pos {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (OAI.Analysis.Calculus.Quaternion.gradientMap (m := Fin n) e))
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) (ξ : Fin n × Fin s → ℝ) (hξ : ξ ≠ 0) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ ξ i * ξ j)) := by
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
  apply mooreDifferential_outer_pos A C _ hA hAC hCA hdet
  intro hg
  apply hξ
  apply he
  rw [hg]
  funext a
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
theorem moore_fourSlot_principalSymbol_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) (ξ : Fin n × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) :=
  moore_principalSymbol_pos OAI.Analysis.Calculus.Quaternion.fourSlots OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective A C hA hAC hCA hdet ξ hξ
theorem moore_threeSlot_principalSymbol_pos {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) (ξ : Fin n × Fin 3 → ℝ) (hξ : ξ ≠ 0) :
    0 < OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.threeSlots (fun i j ↦ ξ i * ξ j)) :=
  moore_principalSymbol_pos OAI.Analysis.Calculus.Quaternion.threeSlots OAI.Analysis.Calculus.Quaternion.gradientMap_threeSlots_injective A C hA hAC hCA hdet ξ hξ
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Coercivity ===
section
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem uniform_positive_quadratic_lower
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ q x v := by
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod hsphere) hq
  have hpnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hpne : p.2 ≠ 0 := by intro h; simp [h] at hpnorm
  refine ⟨q p.1 p.2, hpos p.1 hp.1 p.2 hpne, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.ge
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q p.1 p.2 ≤ q x u :=
      hmin (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)
    calc
      q p.1 p.2 * ‖v‖ ^ 2 ≤ q x u * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hqu (sq_nonneg _)
      _ = q x (‖v‖ • u) := (mul_comm _ _).trans (hscale x hx ‖v‖ u).symm
      _ = q x v := by rw [hvu]
theorem uniform_quadratic_upper
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsphere : (sphere (0 : E) 1).Nonempty) (q : X → E → ℝ)
    (hq : ContinuousOn (fun p : X × E ↦ q p.1 p.2) (K ×ˢ sphere 0 1))
    (hscale : ∀ x ∈ K, ∀ (r : ℝ) v, q x (r • v) = r ^ 2 * q x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v, q x v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMaxOn
    (hKne.prod hsphere) hq
  refine ⟨|q p.1 p.2| + 1, by positivity, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    have hz := hscale x hx 0 (0 : E)
    simpa using hz.le
  · let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvu : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqu : q x u ≤ |q p.1 p.2| + 1 :=
      (hmax (show (x, u) ∈ K ×ˢ sphere 0 1 from
        ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hu⟩)).trans
        ((le_abs_self _).trans (by linarith))
    calc
      q x v = q x (‖v‖ • u) := by rw [hvu]
      _ = ‖v‖ ^ 2 * q x u := hscale x hx ‖v‖ u
      _ ≤ ‖v‖ ^ 2 * (|q p.1 p.2| + 1) := mul_le_mul_of_nonneg_left hqu (sq_nonneg _)
      _ = (|q p.1 p.2| + 1) * ‖v‖ ^ 2 := mul_comm _ _
public def inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) : ℝ :=
  (quaternionForm C (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re
theorem gradientMap_real_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r : ℝ) (ξ : CoordinateSpace n s) :
    OAI.Analysis.Calculus.Quaternion.gradientMap e (r • ξ) = r • OAI.Analysis.Calculus.Quaternion.gradientMap e ξ := by
  funext a
  simp [OAI.Analysis.Calculus.Quaternion.gradientMap, Finset.smul_sum, smul_smul, PiLp.smul_apply]
theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]
theorem inversePrincipalSymbol_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (r : ℝ) (ξ : CoordinateSpace n s) :
    inversePrincipalSymbol e C (r • ξ) = r ^ 2 * inversePrincipalSymbol e C ξ := by
  simp only [inversePrincipalSymbol, gradientMap_real_smul, quaternionForm_smul_vector]
  rfl
theorem continuous_inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) × CoordinateSpace n s ↦
      inversePrincipalSymbol e p.1 p.2) := by
  unfold inversePrincipalSymbol quaternionForm OAI.Analysis.Calculus.Quaternion.gradientMap
  apply Quaternion.continuous_re.comp
  fun_prop
theorem inversePrincipalSymbol_pos {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : Function.Injective (OAI.Analysis.Calculus.Quaternion.gradientMap (m := Fin n) e))
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : (OAI.LinearAlgebra.Moore.complexify C).PosDef)
    (ξ : CoordinateSpace n s) (hξ : ξ ≠ 0) : 0 < inversePrincipalSymbol e C ξ := by
  apply (OAI.LinearAlgebra.Moore.complexify_posDef_iff (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hC.isHermitian)).mp hC
  intro hg
  have hzero : OAI.Analysis.Calculus.Quaternion.gradientMap e (0 : Fin n × Fin s → ℝ) = 0 := by
    funext a
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap]
  have hfun : (ξ : Fin n × Fin s → ℝ) = 0 := he (hg.trans hzero.symm)
  exact hξ (by ext i; exact congrFun hfun i)
theorem inversePrincipalSymbol_eq_trace {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) :
    inversePrincipalSymbol e C ξ =
      ∑ i, ((C * OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ ξ i * ξ j)) i i).re := by
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne, quaternionRealTrace_outer]
  rfl
theorem fourSlot_unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (sphere (0 : CoordinateSpace n 4) 1).Nonempty := by
  let i : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  refine ⟨coordinateVector i, ?_⟩
  simp [coordinateVector]
theorem continuous_inversePrincipalSymbol_field {X : Type*} [TopologicalSpace X]
    {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C) :
    Continuous (fun p : X × CoordinateSpace n s ↦ inversePrincipalSymbol e (C p.1) p.2) := by
  unfold inversePrincipalSymbol quaternionForm OAI.Analysis.Calculus.Quaternion.gradientMap
  apply Quaternion.continuous_re.comp
  fun_prop
theorem inversePrincipalSymbol_uniform_bound {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (C x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      c * ‖ξ‖ ^ 2 ≤ inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ := by
  let q : X → CoordinateSpace n 4 → ℝ := fun x ξ ↦ inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ
  have hq : ContinuousOn (fun p : X × CoordinateSpace n 4 ↦ q p.1 p.2)
      (K ×ˢ sphere 0 1) := (continuous_inversePrincipalSymbol_field OAI.Analysis.Calculus.Quaternion.fourSlots C hC).continuousOn
  have hp : ∀ x ∈ K, ∀ ξ ≠ 0, 0 < q x ξ := by
    intro x hx ξ hξ
    exact inversePrincipalSymbol_pos OAI.Analysis.Calculus.Quaternion.fourSlots OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective (C x) (hpos x hx) ξ hξ
  have hs : ∀ x ∈ K, ∀ (r : ℝ) ξ, q x (r • ξ) = r ^ 2 * q x ξ := by
    intro x hx r ξ
    exact inversePrincipalSymbol_smul OAI.Analysis.Calculus.Quaternion.fourSlots (C x) r ξ
  exact uniform_positive_quadratic_lower hK hKne (fourSlot_unitSphere_nonempty hn) q hq hp hs
theorem inversePrincipalSymbol_uniform_upper_bound {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ ≤ b * ‖ξ‖ ^ 2 := by
  let q : X → CoordinateSpace n 4 → ℝ := fun x ξ ↦ inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ
  have hq : ContinuousOn (fun p : X × CoordinateSpace n 4 ↦ q p.1 p.2)
      (K ×ˢ sphere 0 1) := (continuous_inversePrincipalSymbol_field OAI.Analysis.Calculus.Quaternion.fourSlots C hC).continuousOn
  have hs : ∀ x ∈ K, ∀ (r : ℝ) ξ, q x (r • ξ) = r ^ 2 * q x ξ := by
    intro x hx r ξ
    exact inversePrincipalSymbol_smul OAI.Analysis.Calculus.Quaternion.fourSlots (C x) r ξ
  exact uniform_quadratic_upper hK hKne (fourSlot_unitSphere_nonempty hn) q hq hs
theorem inversePrincipalSymbol_uniform_lower {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (C x)).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      c * ‖ξ‖ ^ 2 ≤ ∑ i, ((C x * OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) i i).re := by
  obtain ⟨c, hcpos, hc⟩ := inversePrincipalSymbol_uniform_bound hn hK hKne C hC hpos
  refine ⟨c, hcpos, ?_⟩
  intro x hx ξ
  simpa only [inversePrincipalSymbol_eq_trace] using hc x hx ξ
theorem inversePrincipalSymbol_uniform_elliptic {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (C : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : Continuous C)
    (hpos : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (C x)).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, ∀ ξ : CoordinateSpace n 4,
      a * ‖ξ‖ ^ 2 ≤ ∑ i, ((C x * OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) i i).re ∧
      (∑ i, ((C x * OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦ ξ i * ξ j)) i i).re) ≤ b * ‖ξ‖ ^ 2 := by
  obtain ⟨a, ha, hal⟩ := inversePrincipalSymbol_uniform_bound hn hK hKne C hC hpos
  obtain ⟨b, hb, hbu⟩ := inversePrincipalSymbol_uniform_upper_bound hn hK hKne C hC
  refine ⟨a, b, ha, hb, ?_⟩
  intro x hx ξ
  simpa only [inversePrincipalSymbol_eq_trace] using And.intro (hal x hx ξ) (hbu x hx ξ)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Coercivity ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion Set Metric
open scoped Matrix Matrix.Norms.Elementwise
public def admissibleRatios (d : ℕ) : Set (Fin d → ℂ) :=
  {W | (∑ i, ‖W i‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}
theorem isCompact_admissibleRatios (d : ℕ) : IsCompact (admissibleRatios d) := by
  have hc : IsClosed (admissibleRatios d) := isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset hc
  intro W hW
  simp only [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi : ‖W i‖ ^ 2 ≤ ∑ j, ‖W j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖W j‖) (Finset.mem_univ i)
  change (∑ j, ‖W j‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2 at hW
  nlinarith [norm_nonneg (W i)]
theorem admissibleRatios_nonempty (d : ℕ) : (admissibleRatios d).Nonempty := by
  exact ⟨0, by simp [admissibleRatios]⟩
public def modelFiberPoint {d : ℕ} (W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => 0
  | some (some i) => W i
theorem ratio_modelFiberPoint {d : ℕ} (W : Fin d → ℂ) : ratio (modelFiberPoint W) = W := by
  funext i
  simp [ratio, modelFiberPoint]
public def baseFiberJacobian {d : ℕ} (W : Fin d → ℂ) : Matrix (Option (Fin d)) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  quaternionFiberJacobian 1 10 (modelFiberPoint W)
public def fiberSpatialLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q
  | none => v none
  | some none => v none
  | some (some i) => v (some i)
theorem fiberSpatialLift_injective (d : ℕ) : Function.Injective (fiberSpatialLift (d := d)) := by
  intro v w h
  funext i
  cases i with
  | none => exact congrFun h none
  | some i => exact congrFun h (some (some i))
theorem fiberSpatialLift_smul {d : ℕ} (r : ℝ) (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    fiberSpatialLift (r • v) = r • fiberSpatialLift v := by
  funext b
  cases b with
  | none => rfl
  | some b => cases b <;> rfl
theorem continuous_fiberSpatialLift (d : ℕ) : Continuous (fiberSpatialLift (d := d)) := by
  apply continuous_pi
  intro b
  cases b with
  | none => exact continuous_apply none
  | some b => cases b <;> exact continuous_apply _
theorem continuous_baseFiberJacobian (d : ℕ) : Continuous (baseFiberJacobian (d := d)) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro b
  apply contDiff_complexK.continuous.comp
  cases i with
  | none =>
    cases b with
    | none => simp [fiberJacobian,
        phaseRow, ratio_modelFiberPoint]; fun_prop
    | some b => cases b <;>
        simp [fiberJacobian,
          phaseRow, ratio_modelFiberPoint] <;> fun_prop
  | some i =>
    cases b with
    | none => simp [fiberJacobian,
        ratioRow, ratio_modelFiberPoint, modelFiberPoint]; fun_prop
    | some b => cases b <;>
        simp [fiberJacobian,
          ratioRow, modelFiberPoint] <;> fun_prop
theorem baseFiberJacobian_spatial_injective {d : ℕ} (W : Fin d → ℂ)
    (hW : W ∈ admissibleRatios d) (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q)
    (hv : baseFiberJacobian W *ᵥ fiberSpatialLift v = 0) : v = 0 := by
  have hD : fiberDenominator W ≠ 0 := fiberDenominator_ne_zero W (by
    change (∑ i, ‖W i‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2 at hW
    linarith)
  have hz := quaternionFiberJacobian_spatial_injective 1 10 (modelFiberPoint W)
    (fiberSpatialLift v) (by norm_num) (by norm_num) (by simp [modelFiberPoint])
    (by simpa [ratio_modelFiberPoint] using hD) rfl hv
  apply fiberSpatialLift_injective d
  have hzero : fiberSpatialLift (0 : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) = 0 := by
    funext b
    cases b with
    | none => rfl
    | some b => cases b <;> rfl
  rw [hzero]
  exact hz
theorem baseFiberJacobian_uniform_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ W ∈ admissibleRatios d, ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
      c * ‖v‖ ^ 2 ≤ ‖baseFiberJacobian W *ᵥ fiberSpatialLift v‖ ^ 2 := by
  have hs : (sphere (0 : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) 1).Nonempty :=
    ⟨fun _ => 1, by simp []⟩
  apply OAI.Analysis.PDE.Dirichlet.uniform_positive_quadratic_lower
    (isCompact_admissibleRatios d) (admissibleRatios_nonempty d) hs
    (fun W v => ‖baseFiberJacobian W *ᵥ fiberSpatialLift v‖ ^ 2)
  · have hJ := continuous_baseFiberJacobian d
    have hv := continuous_fiberSpatialLift d
    apply Continuous.continuousOn
    fun_prop
  · intro W hW v hv
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    exact fun h => hv (baseFiberJacobian_spatial_injective W hW v h)
  · intro W hW r v
    simp [fiberSpatialLift_smul, Matrix.mulVec_smul, norm_smul, mul_pow]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Rescale ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def fiberRowScale {d : ℕ} (a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (a : ℂ) / 10
  | some _ => z none / 10
theorem baseFiberJacobian_entry {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (i : Option (Fin d)) (b : Index d) :
    baseFiberJacobian (ratio z) i b = complexK (fiberRowScale a z i) *
      quaternionFiberJacobian (1 / 10) a z i b := by
  classical
  change complexK (fiberJacobian 1 10 (modelFiberPoint (ratio z)) i b) =
    complexK (fiberRowScale a z i) * complexK (fiberJacobian (1 / 10) a z i b)
  rw [← map_mul]
  congr 1
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  cases i with
  | none => simp [fiberJacobian, fiberRowScale, ratio_modelFiberPoint]; field_simp
  | some i =>
    cases b with
    | none => simp [fiberJacobian, fiberRowScale, ratioRow, ratio_modelFiberPoint, modelFiberPoint]; field_simp
    | some b =>
      cases b with
      | none => simp [fiberJacobian, fiberRowScale, ratioRow]
      | some j => by_cases hji : j = i <;>
          simp [fiberJacobian, fiberRowScale, ratioRow, modelFiberPoint, hji] ; field_simp
theorem baseFiberJacobian_mulVec {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    baseFiberJacobian (ratio z) *ᵥ v = fun i => complexK (fiberRowScale a z i) *
      (quaternionFiberJacobian (1 / 10) a z *ᵥ v) i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, baseFiberJacobian_entry a ha z hY]
  simp only [Finset.mul_sum, mul_assoc]
theorem baseFiberJacobian_mulVec_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖baseFiberJacobian (ratio z) *ᵥ v‖ ≤ (‖z none‖ / 10) *
      ‖quaternionFiberJacobian (1 / 10) a z *ᵥ v‖ := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  rw [baseFiberJacobian_mulVec a ha.ne' z hY]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [norm_mul, complexK_norm]
  have hs : ‖fiberRowScale a z i‖ ≤ ‖z none‖ / 10 := by
    cases i with
    | none => simpa [fiberRowScale, norm_div, abs_of_pos ha] using
        div_le_div_of_nonneg_right hay (by norm_num : (0 : ℝ) ≤ 10)
    | some i => simp [fiberRowScale]
  exact mul_le_mul hs (norm_le_pi_norm _ i) (norm_nonneg _) (by positivity)
theorem pi_norm_sq_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (v : ι → E) : ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ‖v‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (∑ i, ‖v i‖ ^ 2), norm_nonneg (v i)]
  nlinarith [Real.sq_sqrt hs, norm_nonneg v]
theorem fiberHessian_form_lower_jacobian {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    4 * ‖quaternionFiberJacobian (1 / 10) a z *ᵥ v‖ ^ 2 ≤
      (star v ⬝ᵥ (fiberHessian (1 / 10) a z *ᵥ v)).re := by
  rw [fiberHessian_factorization _ _ _ hY, Matrix.smul_mulVec, dotProduct_smul,
    Quaternion.re_smul, smul_eq_mul, OAI.Analysis.Calculus.Quaternion.quaternionGram_quadratic]
  have h := pi_norm_sq_le_sum (quaternionFiberJacobian (1 / 10) a z *ᵥ v)
  simp only [Quaternion.normSq_eq_norm_mul_self, ← pow_two]
  linarith
theorem fiberHessian_uniform_weighted_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a → a ≤ ‖z none‖ →
      fiberDefining (1 / 10) a z ≤ 0 → ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
      c * ‖v‖ ^ 2 ≤ ‖z none‖ ^ 2 *
        (star (fiberSpatialLift v) ⬝ᵥ (fiberHessian (1 / 10) a z *ᵥ fiberSpatialLift v)).re := by
  obtain ⟨c, hc, hbase⟩ := baseFiberJacobian_uniform_lower d
  refine ⟨400 * c, by positivity, ?_⟩
  intro a z ha hay hr v
  have hW : ratio z ∈ admissibleRatios d := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have h₁ := hbase (ratio z) hW v
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (baseFiberJacobian_mulVec_norm_le a ha z hay (fiberSpatialLift v)) 2
  have h₃ := fiberHessian_form_lower_jacobian a z (norm_pos_iff.mp (ha.trans_le hay)) (fiberSpatialLift v)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖z none‖)
  nlinarith
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Ellipticity ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def fiberSpatialForm {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : ℝ :=
  (star (fiberSpatialLift v) ⬝ᵥ
    (fiberHessian (1 / 10) a z *ᵥ fiberSpatialLift v)).re
theorem fiberHessian_uniform_spatial_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a →
      fiberDefining (1 / 10) a z ≤ 0 → a ≤ ‖imaginaryTime z‖ → ‖imaginaryTime z‖ ≤ 4 →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q, c * ‖v‖ ^ 2 ≤ fiberSpatialForm a z v := by
  obtain ⟨c, hc, hbound⟩ := fiberHessian_uniform_weighted_lower d
  refine ⟨c / 144, by positivity, ?_⟩
  intro a z ha hr ht ht4 v
  have hay := fiber_height_ge_scale a ha z hr ht
  have hy : ‖z none‖ ≤ 12 := (fiber_height_le_time a ha z hr ht).trans (by linarith)
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hn := fiberHessian_nonneg (1 / 10) a z hY (fiberSpatialLift v)
  have hw := hbound a z ha hay hr v
  have hs : ‖z none‖ ^ 2 ≤ 144 := by nlinarith [norm_nonneg (z none)]
  have hm := mul_le_mul_of_nonneg_right hs hn
  change c / 144 * ‖v‖ ^ 2 ≤ _
  dsimp [fiberSpatialForm]
  nlinarith
theorem fiberHessian_small_time_spatial_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a →
      fiberDefining (1 / 10) a z ≤ 0 → a ≤ ‖imaginaryTime z‖ → ‖imaginaryTime z‖ ≤ 4 * a →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q, (c / a ^ 2) * ‖v‖ ^ 2 ≤ fiberSpatialForm a z v := by
  obtain ⟨c, hc, hbound⟩ := fiberHessian_uniform_weighted_lower d
  refine ⟨c / 144, by positivity, ?_⟩
  intro a z ha hr ht ht4 v
  have hay := fiber_height_ge_scale a ha z hr ht
  have hy : ‖z none‖ ≤ 12 * a := (fiber_height_le_time a ha z hr ht).trans (by linarith)
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hn := fiberHessian_nonneg (1 / 10) a z hY (fiberSpatialLift v)
  have hw := hbound a z ha hay hr v
  have hs : ‖z none‖ ^ 2 ≤ 144 * a ^ 2 := by nlinarith [norm_nonneg (z none)]
  have hm := mul_le_mul_of_nonneg_right hs hn
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  dsimp [fiberSpatialForm]
  nlinarith
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Hessian ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def physicalComplexLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℂ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)
theorem physicalComplexLift_apply {d : ℕ} (v : Option (Fin d) → ℂ) :
    physicalComplexLift d v = physicalLift d v := by
  funext b
  cases b with
  | none => simp [physicalComplexLift, physicalLift, Complex.real_smul]
  | some b => cases b <;> simp [physicalComplexLift, physicalLift, Complex.real_smul]
theorem hasFDerivAt_physicalEmbedding_complex {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    HasFDerivAt (physicalEmbedding τ) (physicalComplexLift d) q := by
  simpa only [physicalComplexLift_apply, physicalEmbedding] using!
    (physicalComplexLift d).hasFDerivAt.add_const (physicalTimeOffset τ)
theorem contDiff_physicalEmbedding_complex {d : ℕ} (τ : ℂ) :
    ContDiff ℂ 2 (physicalEmbedding (d := d) τ) := by
  simpa only [physicalComplexLift_apply, physicalEmbedding] using!
    (physicalComplexLift d).contDiff.add (contDiff_const (c := physicalTimeOffset τ))
public def physicalFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ := fun i b => match b with
  | none => (Real.sqrt 2)⁻¹ • (fiberJacobian w a z i none + fiberJacobian w a z i (some none))
  | some j => fiberJacobian w a z i (some (some j))
theorem fderiv_physicalFiberMap_single {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (i b : Option (Fin d)) :
    fderiv ℂ (fun p => fiberMap w a (physicalEmbedding τ p) i) q (Pi.single b 1) =
      physicalFiberJacobian w a (physicalEmbedding τ q) i b := by
  have hf := (contDiffAt_fiberMap_complex w a (physicalEmbedding τ q) hY i).differentiableAt (by norm_num)
  have he := hasFDerivAt_physicalEmbedding_complex τ q
  have hh := hf.hasFDerivAt.comp q he
  change fderiv ℂ ((fun z => fiberMap w a z i) ∘ physicalEmbedding τ) q (Pi.single b 1) = _
  rw [hh.fderiv, ContinuousLinearMap.comp_apply, fderiv_fiberMap w a _ _ hY i]
  cases b with
  | none =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, physicalComplexLift,
      physicalFiberJacobian, Complex.real_smul]
    ring
  | some b =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, physicalComplexLift,
      physicalFiberJacobian, Pi.single_apply]
public def physicalQuaternionJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := fun i b => complexK (physicalFiberJacobian w a z i b)
public def physicalFiberHessian {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := OAI.Analysis.Calculus.Quaternion.imaginaryHessian (physicalFiberDefining w a τ) q
theorem physicalFiberHessian_factorization {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    physicalFiberHessian w a τ q = (4 : ℝ) •
      ((physicalQuaternionJacobian w a (physicalEmbedding τ q))ᴴ *
        physicalQuaternionJacobian w a (physicalEmbedding τ q)) := by
  change OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun p => (∑ i, ‖fiberMap w a (physicalEmbedding τ p) i‖ ^ 2) - 1) q = _
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryHessian_sub_const]
  have hh := OAI.Analysis.Calculus.Quaternion.imaginaryHessian_holomorphic_squares
    (fun i p => fiberMap w a (physicalEmbedding τ p) i)
    (fun i => (contDiffAt_fiberMap_complex w a (physicalEmbedding τ q) hY i).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt)
  simpa only [fderiv_physicalFiberMap_single w a τ q hY, physicalQuaternionJacobian,
    Matrix.of_apply] using! hh
public def physicalQuaternionScale {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q
  | none => (Real.sqrt 2)⁻¹ • v none
  | some i => v (some i)
public def physicalQuaternionLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q :=
  fiberSpatialLift (physicalQuaternionScale v)
theorem complexK_smul_real (c : ℝ) (z : ℂ) : complexK (c • z) = c • complexK z := by
  simpa only [complexKCLM_apply] using complexKCLM.map_smul c z
theorem physicalQuaternionJacobian_mulVec {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    physicalQuaternionJacobian w a z *ᵥ v = quaternionFiberJacobian w a z *ᵥ physicalQuaternionLift v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, physicalQuaternionJacobian,
    physicalFiberJacobian, physicalQuaternionLift, fiberSpatialLift, physicalQuaternionScale,
    quaternionFiberJacobian, complexK_smul_real, map_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, add_assoc]
theorem physicalFiberHessian_quadratic {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    (star v ⬝ᵥ (physicalFiberHessian w a τ q *ᵥ v)).re =
      (star (physicalQuaternionLift v) ⬝ᵥ
        (fiberHessian w a (physicalEmbedding τ q) *ᵥ physicalQuaternionLift v)).re := by
  rw [physicalFiberHessian_factorization w a τ q hY,
    fiberHessian_factorization w a (physicalEmbedding τ q) hY]
  simp only [Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul, smul_eq_mul,
    OAI.Analysis.Calculus.Quaternion.quaternionGram_quadratic, physicalQuaternionJacobian_mulVec]
theorem physicalQuaternionScale_norm_lower {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖v‖ ≤ 2 * ‖physicalQuaternionScale v‖ := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    have he : v none = Real.sqrt 2 • physicalQuaternionScale v none := by
      simp [physicalQuaternionScale, smul_smul, hs0]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (norm_le_pi_norm _ none) (norm_nonneg _) (by norm_num)
  | some i =>
    have hi : ‖v (some i)‖ ≤ ‖physicalQuaternionScale v‖ :=
      norm_le_pi_norm (physicalQuaternionScale v) (some i)
    nlinarith [norm_nonneg (physicalQuaternionScale v)]
theorem physicalFiberHessian_uniform_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
        c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (physicalFiberHessian (1 / 10) a τ q *ᵥ v)).re := by
  obtain ⟨c, hc, hb⟩ := fiberHessian_uniform_spatial_lower d
  refine ⟨c / 4, by positivity, ?_⟩
  intro a τ q ha ht ht' hr v
  have hay := fiber_height_ge_scale a ha (physicalEmbedding τ q) hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
  have hY : physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hh := hb a (physicalEmbedding τ q) ha hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
    (by simpa only [imaginaryTime_physicalEmbedding] using ht') (physicalQuaternionScale v)
  rw [physicalFiberHessian_quadratic _ _ _ _ hY]
  change c / 4 * ‖v‖ ^ 2 ≤ fiberSpatialForm a (physicalEmbedding τ q) (physicalQuaternionScale v)
  have hn := physicalQuaternionScale_norm_lower v
  have hs : ‖v‖ ^ 2 ≤ 4 * ‖physicalQuaternionScale v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (physicalQuaternionScale v)]
  nlinarith
theorem physicalFiberHessian_small_time_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
        (c / a ^ 2) * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (physicalFiberHessian (1 / 10) a τ q *ᵥ v)).re := by
  obtain ⟨c, hc, hb⟩ := fiberHessian_small_time_spatial_lower d
  refine ⟨c / 4, by positivity, ?_⟩
  intro a τ q ha ht ht' hr v
  have hay := fiber_height_ge_scale a ha (physicalEmbedding τ q) hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
  have hY : physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hh := hb a (physicalEmbedding τ q) ha hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
    (by simpa only [imaginaryTime_physicalEmbedding] using ht') (physicalQuaternionScale v)
  rw [physicalFiberHessian_quadratic _ _ _ _ hY]
  change c / 4 / a ^ 2 * ‖v‖ ^ 2 ≤ fiberSpatialForm a (physicalEmbedding τ q) (physicalQuaternionScale v)
  have hn := physicalQuaternionScale_norm_lower v
  have hs : ‖v‖ ^ 2 ≤ 4 * ‖physicalQuaternionScale v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (physicalQuaternionScale v)]
  have hp : 0 < c / a ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hp.le
  have he : c / 4 / a ^ 2 = (c / a ^ 2) / 4 := by ring
  rw [he]
  nlinarith
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Inverse ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => phi (physicalEmbedding τ q) / a
  | some i => ratio (physicalEmbedding τ q) i
public def inverseHeight {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℂ :=
  (Real.sqrt 2 • τ + a • u none) / fiberDenominator (fun i => u (some i))
public def physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => Real.sqrt 2 • inverseHeight a τ u - τ
  | some i => u (some i) * inverseHeight a τ u
theorem physicalEmbedding_inverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    physicalEmbedding τ (physicalFiberInverse a τ u) =
      fiberInverse (Real.sqrt 2 • τ) (fun i => u (some i)) (a • u none) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none =>
    simp [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
      inverseHeight, fiberInverse, Complex.real_smul, mul_sub, hs0]
  | some b =>
    cases b with
    | none =>
      simp only [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
        inverseHeight, fiberInverse, Pi.add_apply, ContinuousLinearMap.pi_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_neg]
      field_simp
      linear_combination τ * hs
    | some i => simp [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
        inverseHeight, fiberInverse]
theorem physicalCoordinates_right_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalFiberCoordinates a τ (physicalFiberInverse a τ u) = u := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  funext b
  cases b with
  | none =>
    simp only [physicalFiberCoordinates, physicalEmbedding_inverse]
    rw [phi_fiberInverse (Real.sqrt 2 • τ) (a • u none) (fun i => u (some i)) hN hD]
    simp only [Complex.real_smul]
    exact mul_div_cancel_left₀ _ ha'
  | some i =>
    simp only [physicalFiberCoordinates, physicalEmbedding_inverse,
      ratio_fiberInverse _ _ _ hN hD]
theorem physicalCoordinates_left_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    physicalFiberInverse a τ (physicalFiberCoordinates a τ q) = q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let z := physicalEmbedding τ q
  have hYz : z none ≠ 0 := hY
  have ht : Real.sqrt 2 • τ = z none - z (some none) := by
    have h := imaginaryTime_physicalEmbedding τ q
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    change (z none - z (some none)) / (Real.sqrt 2 : ℂ) = τ at h
    rw [div_eq_iff hs] at h
    simpa only [Complex.real_smul, mul_comm] using h.symm
  have hH : inverseHeight a τ (physicalFiberCoordinates a τ q) = z none := by
    simp only [inverseHeight, physicalFiberCoordinates, Complex.real_smul, mul_div_cancel₀ _ ha']
    change (Real.sqrt 2 * τ + phi z) / fiberDenominator (ratio z) = z none
    rw [show (Real.sqrt 2 : ℂ) * τ = z none - z (some none) from ht,
      ← fiberDenominator_mul_height z]
    exact mul_div_cancel_left₀ _ hD
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, hH]
    exact physicalEmbedding_first τ q
  | some i =>
    simp only [physicalFiberInverse, physicalFiberCoordinates, hH]
    change ratio z i * z none = q (some i)
    rw [show ratio z i * z none = z (some (some i)) by simp [ratio, hYz]]
    simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]
theorem contDiffAt_physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (physicalFiberInverse a τ) u := by
  have hH : ContDiffAt ℂ ⊤ (inverseHeight a τ) u := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun v => Real.sqrt 2 • inverseHeight a τ v - τ) u
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_const
  | some i =>
    change ContDiffAt ℂ ⊤ (fun v => v (some i) * inverseHeight a τ v) u
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun v : Option (Fin d) → ℂ => v (some i)) u).mul hH
theorem physicalFiberInverse_scale {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    physicalFiberInverse a (a • τ) u = a • physicalFiberInverse 1 τ u := by
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, inverseHeight, Pi.smul_apply, Complex.real_smul, one_smul]
    ring
  | some i =>
    simp only [physicalFiberInverse, inverseHeight, Pi.smul_apply, Complex.real_smul, one_smul]
    ring
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Jacobian ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open scoped Topology
theorem contDiffAt_physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℂ 2 (physicalFiberCoordinates a τ) q := by
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
        (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
    have hh := (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY none).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
    dsimp only [Function.comp_def] at hh
    rw [he] at hh
    exact hh.div_const a
  | some i =>
    have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) (some i)) =
        (fun p => ratio (physicalEmbedding τ p) i) := by funext p; simp [fiberMap]
    have hh := (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY (some i)).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
    dsimp only [Function.comp_def] at hh
    rw [he] at hh
    exact hh
public def physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℝ :=
  (fderiv ℝ (physicalFiberInverse a τ) u).det
theorem physicalInverseJacobian_ne_zero {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalInverseJacobian a τ u ≠ 0 := by
  have hY : physicalEmbedding τ (physicalFiberInverse a τ u) none ≠ 0 := by
    rw [physicalEmbedding_inverse]
    exact fiberInverse_Y_ne_zero _ _ _ hN hD
  have hf := ((contDiffAt_physicalFiberCoordinates a τ _ hY).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hg := ((contDiffAt_physicalFiberInverse a τ u hD).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hNcont : ContinuousAt (fun v : Option (Fin d) → ℂ => Real.sqrt 2 • τ + a • v none) u :=
    continuousAt_const.add ((continuous_apply none).continuousAt.const_smul a)
  have hDcont : ContinuousAt (fun v : Option (Fin d) → ℂ => fiberDenominator (fun i => v (some i))) u := by
    unfold fiberDenominator fiberQuadratic
    fun_prop
  have heq : (physicalFiberCoordinates a τ ∘ physicalFiberInverse a τ) =ᶠ[𝓝 u] id := by
    filter_upwards [hNcont.eventually_ne hN, hDcont.eventually_ne hD] with v hvN hvD
    exact physicalCoordinates_right_inverse a τ v ha hvN hvD
  have hchain := hf.hasFDerivAt.comp u hg.hasFDerivAt
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [hchain.fderiv, fderiv_id] at hd
  have hdet := congrArg (fun L : (Option (Fin d) → ℂ) →L[ℝ] (Option (Fin d) → ℂ) => L.det) hd
  change (LinearMap.comp
      (fderiv ℝ (physicalFiberCoordinates a τ) (physicalFiberInverse a τ u)).toLinearMap
      (fderiv ℝ (physicalFiberInverse a τ) u).toLinearMap).det = (LinearMap.id).det at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hz
  change (fderiv ℝ (physicalFiberInverse a τ) u).toLinearMap.det = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet
theorem physicalFiberInverse_fderiv_scale {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    fderiv ℝ (physicalFiberInverse a (a • τ)) u = a • fderiv ℝ (physicalFiberInverse 1 τ) u := by
  have hg := ((contDiffAt_physicalFiberInverse 1 τ u hD).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hh : HasFDerivAt (physicalFiberInverse a (a • τ))
      (a • fderiv ℝ (physicalFiberInverse 1 τ) u) u := by
    have he : physicalFiberInverse (d := d) a (a • τ) = a • physicalFiberInverse 1 τ :=
      funext (physicalFiberInverse_scale a τ)
    rw [he]
    exact hg.hasFDerivAt.const_smul a
  exact hh.fderiv
theorem physicalInverseJacobian_scale {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalInverseJacobian a (a • τ) u = a ^ (2 * (d + 1)) * physicalInverseJacobian 1 τ u := by
  unfold physicalInverseJacobian
  rw [physicalFiberInverse_fderiv_scale a τ u hD]
  change LinearMap.det (a • (fderiv ℝ (physicalFiberInverse 1 τ) u).toLinearMap) = _
  rw [LinearMap.det_smul]
  congr 2
  simp [Module.finrank_pi_fintype, Nat.mul_comm]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Parameters ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def fiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)}
theorem fiberParameterBall_coordinate {d : ℕ} {u : Option (Fin d) → ℂ}
    (hu : u ∈ fiberParameterBall d) (i : Option (Fin d)) : ‖u i‖ ≤ (1 / 10 : ℝ) := by
  have hi : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  change (∑ j, ‖u j‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
  nlinarith [norm_nonneg (u i)]
theorem fiberParameterBall_denominator {d : ℕ} {u : Option (Fin d) → ℂ}
    (hu : u ∈ fiberParameterBall d) : fiberDenominator (fun i => u (some i)) ≠ 0 := by
  apply fiberDenominator_ne_zero
  change (∑ j, ‖u j‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
  rw [Fintype.sum_option] at hu
  nlinarith [sq_nonneg ‖u none‖]
theorem fiberParameterBall_numerator {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) {u : Option (Fin d) → ℂ} (hu : u ∈ fiberParameterBall d) :
    Real.sqrt 2 • τ + a • u none ≠ 0 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  intro hz
  have he : Real.sqrt 2 • τ = -(a • u none) := eq_neg_of_add_eq_zero_left hz
  have hn := congrArg norm he
  rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ha] at hn
  have hc := fiberParameterBall_coordinate hu none
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg τ)]
theorem isCompact_fiberParameterBall (d : ℕ) : IsCompact (fiberParameterBall d) := by
  have hp : Continuous (fun u : Option (Fin d) → ℂ => ∑ i, ‖u i‖ ^ 2) := by fun_prop
  have hc : IsClosed (fiberParameterBall d) := isClosed_le hp continuous_const
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) 1).of_isClosed_subset hc
  intro u hu
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => (fiberParameterBall_coordinate hu i).trans (by norm_num)
theorem fiberParameterBall_nonempty (d : ℕ) : (fiberParameterBall d).Nonempty :=
  ⟨0, by simp [fiberParameterBall]⟩
theorem physical_inverse_defining {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalFiberDefining (1 / 10) a τ (physicalFiberInverse a τ u) =
      100 * (∑ i, ‖u i‖ ^ 2) - 1 := by
  have he := physicalCoordinates_right_inverse a τ u ha hN hD
  have h0 := congrFun he none
  have hW (i : Fin d) := congrFun he (some i)
  change phi (physicalEmbedding τ (physicalFiberInverse a τ u)) / (a : ℂ) = u none at h0
  change ∀ i : Fin d, ratio (physicalEmbedding τ (physicalFiberInverse a τ u)) i = u (some i) at hW
  unfold physicalFiberDefining fiberDefining
  simp only [Fintype.sum_option, fiberMap, hW]
  have hc : 10 * phi (physicalEmbedding τ (physicalFiberInverse a τ u)) / (a : ℂ) = 10 * u none := by
    rw [mul_div_assoc, h0]
  rw [hc]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow]
  norm_num
  rw [← Finset.sum_div]
  ring
theorem contDiffAt_physicalFiberInverse_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberInverse a p.1 p.2) (τ, u) := by
  have hH : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => inverseHeight a p.1 p.2) (τ, u) := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => Real.sqrt 2 • inverseHeight a p.1 p.2 - p.1) (τ, u)
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_fst
  | some i =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i) * inverseHeight a p.1 p.2) (τ, u)
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i)) (τ, u)).mul hH
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Change ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
public def openFiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ)}
theorem isOpen_openFiberParameterBall (d : ℕ) : IsOpen (openFiberParameterBall d) :=
  isOpen_lt (by fun_prop) continuous_const
theorem openFiberParameterBall_subset (d : ℕ) :
    openFiberParameterBall d ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d := by
  intro u hu
  change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)
  exact (show (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ) from hu).le
theorem physical_defining_coordinates {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q =
      100 * (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) - 1 := by
  unfold OAI.Analysis.Calculus.Current.physicalFiberDefining OAI.Analysis.Calculus.Current.fiberDefining
  simp only [Fintype.sum_option, OAI.Analysis.Calculus.Current.fiberMap, OAI.Analysis.Calculus.Current.physicalFiberCoordinates]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow]
  norm_num
  rw [← Finset.sum_div]
  ring
theorem physicalFiberInverse_injOn_parameter_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    InjOn (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) (OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
  intro u hu v hv huv
  have hu' := OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ u ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)
  have hv' := OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ v ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hv) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hv)
  rw [← hu', ← hv', huv]
theorem physicalFiberInverse_image_open_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' openFiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := openFiberParameterBall_subset d hu
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu') (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu')]
    change (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.le.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) < (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
    linarith
theorem physicalFiberInverse_image_closed_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' OAI.Analysis.Calculus.Current.fiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
    change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) ≤ (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 at hq
    linarith
theorem physical_fiber_integral_change {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (f : (Option (Fin d) → ℂ) → ℝ) :
    (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}, f q) =
      ∫ u in openFiberParameterBall d,
        |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u| * f (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u) := by
  rw [← physicalFiberInverse_image_open_ball a τ ha ht]
  have hd : ∀ u ∈ openFiberParameterBall d,
      HasFDerivWithinAt (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ)
        (fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) u) (openFiberParameterBall d) u := by
    intro u hu
    have hh := (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (openFiberParameterBall_subset d hu))).restrict_scalars ℝ
    exact (hh.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  simpa only [OAI.Analysis.Calculus.Current.physicalInverseJacobian, smul_eq_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_openFiberParameterBall d).measurableSet hd
      ((physicalFiberInverse_injOn_parameter_ball a τ ha ht).mono (openFiberParameterBall_subset d)) f)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.JacobianSmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise
theorem contDiff_continuousLinearMap_det (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    ContDiff ℝ k (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have he (L : E →L[ℝ] E) : L.det = (T L).det := by
    exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  simp_rw [he, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (contDiff_apply_apply ℝ ℝ (σ i) i).comp T.contDiff
theorem contDiffAt_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.physicalInverseJacobian a p.1 p.2) (τ, u) := by
  let E := Option (Fin d) → ℂ
  let P := ℂ × E
  have hj := (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ u hD).restrict_scalars ℝ
  have hf : ContDiffAt ℝ ⊤
      (Function.uncurry (fun (p : P) (v : E) => OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 v)) ((τ, u), u) := by
    have hg : ContDiffAt ℝ ⊤ (fun v : P × E => (v.1.1, v.2)) ((τ, u), u) := by
      dsimp only [P, E]
      fun_prop
    simpa only [Function.comp_def, Function.uncurry] using! hj.comp ((τ, u), u) hg
  have hp : ContDiffAt ℝ ∞
      (fun p : P => fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1) p.2) (τ, u) :=
    hf.fderiv contDiffAt_snd (by simp)
  exact (contDiff_continuousLinearMap_det E ∞).contDiffAt.comp (τ, u) hp
theorem contDiffAt_abs_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      |OAI.Analysis.Calculus.Current.physicalInverseJacobian a p.1 p.2|) (τ, u) := by
  exact (contDiffAt_physicalInverseJacobian a τ u hD).abs
    (OAI.Analysis.Calculus.Current.physicalInverseJacobian_ne_zero a τ u ha hN hD)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.MovingFiberSmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff Topology
public def physicalParameterDomain (d : ℕ) (a : ℝ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | Real.sqrt 2 • p.1 + a • p.2 none ≠ 0 ∧
    OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0}
theorem isOpen_physicalParameterDomain (d : ℕ) (a : ℝ) :
    IsOpen (physicalParameterDomain d a) := by
  have hN : Continuous (fun p : ℂ × (Option (Fin d) → ℂ) =>
      Real.sqrt 2 • p.1 + a • p.2 none) := by fun_prop
  have hD : Continuous (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i))) := by
    unfold OAI.Analysis.Calculus.Current.fiberDenominator OAI.Analysis.Calculus.Current.fiberQuadratic
    fun_prop
  exact (isOpen_ne.preimage hN).inter (isOpen_ne.preimage hD)
theorem contDiffOn_physical_fiber_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : E × (Option (Fin d) → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞
      (fun x => ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ x) q < 0}, f (x, q))
      {x | a < ‖τ x‖} := by
  let T : E × (Option (Fin d) → ℂ) → ℂ × (Option (Fin d) → ℂ) :=
    fun p => (τ p.1, p.2)
  have hT : ContDiff ℝ ∞ T := (hτ.comp contDiff_fst).prodMk contDiff_snd
  let Ω := T ⁻¹' physicalParameterDomain d a
  have hΩ : IsOpen Ω := (isOpen_physicalParameterDomain d a).preimage hT.continuous
  have hU : IsOpen {x | a < ‖τ x‖} := isOpen_lt continuous_const hτ.continuous.norm
  let g : E × (Option (Fin d) → ℂ) → ℝ := fun p =>
    |OAI.Analysis.Calculus.Current.physicalInverseJacobian a (τ p.1) p.2| * f (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (τ p.1) p.2)
  have hg : ContDiffOn ℝ ∞ g Ω := by
    intro p hp
    have hp' : Real.sqrt 2 • τ p.1 + a • p.2 none ≠ 0 ∧
        OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0 := hp
    have hJ := (contDiffAt_abs_physicalInverseJacobian a (τ p.1) p.2 ha.ne'
      hp'.1 hp'.2).comp p hT.contDiffAt
    have hI : ContDiffAt ℝ ∞
        (fun z : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberInverse a z.1 z.2)
        (τ p.1, p.2) :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (τ p.1) p.2 hp'.2).restrict_scalars ℝ).of_le (by simp)
    have hI' := hI.comp p hT.contDiffAt
    have hF := hf.contDiffAt.comp p (contDiffAt_fst.prodMk hI')
    exact (hJ.mul hF).contDiffWithinAt
  have hdom : ∀ x ∈ {x | a < ‖τ x‖}, ∀ u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d, (x, u) ∈ Ω := by
    intro x hx u hu
    exact ⟨OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a (τ x) ha (le_of_lt hx) hu,
      OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu⟩
  have hfixed := contDiffOn_compact_setIntegral volume (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)
    (isOpen_openFiberParameterBall d).measurableSet (openFiberParameterBall_subset d)
    (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).measure_lt_top hU hΩ g hg hdom
  apply hfixed.congr
  intro x hx
  exact physical_fiber_integral_change a (τ x) ha (le_of_lt hx) (fun q => f (x, q))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Periodic ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise
public def periodicPhysicalFiberIntegral {E : Type} {d k : ℕ}
    (a : ℝ) (τ : E → ℂ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (z : E) : ℝ :=
  ∫ x in Icc (0 : Fin k → ℝ) 1,
    ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ z) q < 0}, f ((z, x), q)
theorem contDiffOn_periodicPhysicalFiberIntegral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d k : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (periodicPhysicalFiberIntegral a τ f) {z | a < ‖τ z‖} := by
  have hinner := contDiffOn_physical_fiber_integral a ha
    (fun p : E × (Fin k → ℝ) => τ p.1) (hτ.comp contDiff_fst) f hf
  exact contDiffOn_compact_setIntegral volume isCompact_Icc measurableSet_Icc
    (Subset.rfl) isCompact_Icc.measure_lt_top
    (isOpen_lt continuous_const hτ.continuous.norm)
    (isOpen_lt continuous_const (hτ.continuous.comp continuous_fst).norm)
    _ hinner (by intros; assumption)
theorem contDiffOn_periodicPhysicalCombinedEnergy {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d k n s : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (L : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hL : ContDiff ℝ ∞ L) (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞
      (periodicPhysicalFiberIntegral a τ (fun p => combinedEnergyDensity e lam A B u (L p)))
      {z | a < ‖τ z‖} :=
  contDiffOn_periodicPhysicalFiberIntegral a ha τ hτ _
    ((contDiff_combinedEnergyDensity e lam hA hB hu).comp hL)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ProductVolume ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory
open scoped ContDiff
theorem volume_preserving_uncurry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm := by
  let e := (MeasurableEquiv.curry ι κ ℝ).symm
  refine ⟨e.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' Set.pi univ s = Set.pi univ (fun i => Set.pi univ (fun j => s (i, j))) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩
  rw [he, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_prod_type]
theorem volume_preserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) :=
  (volume_preserving_uncurry ι κ).symm
public def complexRealCoordinates (ι : Type*) : (ι → ℂ) ≃ᵐ (ι × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)).trans
    (MeasurableEquiv.curry ι (Fin 2) ℝ).symm
theorem measurePreserving_complexRealCoordinates (ι : Type*) [Fintype ι] :
    MeasurePreserving (complexRealCoordinates ι) := by
  have h : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)) :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_pi)
  exact h.trans (volume_preserving_uncurry ι (Fin 2))
public def spatialRealComplexIndex (ι : Type*) : (ι ⊕ (ι × Fin 2)) ≃ (ι × Fin 3) where
  toFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases ?_ (fun j => ?_) j <;> rfl
public def spatialRealComplexEquiv (ι : Type*) :
    EuclideanSpace ℝ (ι × Fin 3) ≃ᵐ ((ι → ℝ) × (ι → ℂ)) :=
  (MeasurableEquiv.toLp 2 ((ι × Fin 3) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.refl (ι → ℝ)).prodCongr (complexRealCoordinates ι).symm)
theorem measurePreserving_spatialRealComplexEquiv (ι : Type*) [Fintype ι] :
    MeasurePreserving (spatialRealComplexEquiv ι) := by
  exact (((PiLp.volume_preserving_ofLp (ι × Fin 3)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((MeasurePreserving.id volume).prod (measurePreserving_complexRealCoordinates ι).symm)
public def spatialRealComplexEmbedding (ι : Type*) (x : ι → ℝ) (q : ι → ℂ) :
    EuclideanSpace ℝ (ι × Fin 3) := (spatialRealComplexEquiv ι).symm (x, q)
theorem spatialRealComplexEmbedding_apply (ι : Type*) (x : ι → ℝ) (q : ι → ℂ)
    (i : ι) (j : Fin 3) :
    spatialRealComplexEmbedding ι x q (i, j) = ![x i, (q i).re, (q i).im] j := by
  fin_cases j <;> rfl
public def spatialRealComplexEmbeddingLinear (ι : Type*) [Fintype ι] :
    ((ι → ℝ) × (ι → ℂ)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 3) where
  toFun p := spatialRealComplexEmbedding ι p.1 p.2
  map_add' p q := by
    ext ⟨i, j⟩
    simp only [PiLp.add_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> rfl
  map_smul' c p := by
    ext ⟨i, j⟩
    simp only [PiLp.smul_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> simp
theorem contDiff_spatialRealComplexEmbedding (ι : Type*) [Fintype ι] (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : (ι → ℝ) × (ι → ℂ) => spatialRealComplexEmbedding ι p.1 p.2) :=
  (spatialRealComplexEmbeddingLinear ι).toContinuousLinearMap.contDiff
theorem integral_realComplex_fibers {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} {D : Set (ι → ℂ)} (hK : MeasurableSet K) (hD : MeasurableSet D)
    {f : EuclideanSpace ℝ (ι × Fin 3) → ℝ}
    (hf : IntegrableOn f ((spatialRealComplexEquiv ι) ⁻¹' (K ×ˢ D))) :
    (∫ y in (spatialRealComplexEquiv ι) ⁻¹' (K ×ˢ D), f y) =
      ∫ x in K, ∫ q in D, f (spatialRealComplexEmbedding ι x q) := by
  classical
  let e := spatialRealComplexEquiv ι
  have hKD := hK.prod hD
  have hS : MeasurableSet (e ⁻¹' (K ×ˢ D)) := hKD.preimage e.measurable
  have hmp := (measurePreserving_spatialRealComplexEquiv ι).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hS).2 hf)
  have he : (fun p => ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p)) =
      (K ×ˢ D).indicator (fun p => f (e.symm p)) := by
    funext p
    have hp : e.symm p ∈ e ⁻¹' (K ×ˢ D) ↔ p ∈ K ×ˢ D := by
      change e (e.symm p) ∈ K ×ˢ D ↔ p ∈ K ×ˢ D
      rw [e.apply_symm_apply]
    simp only [indicator, hp]
  have hp : IntegrableOn (fun p => f (e.symm p)) (K ×ˢ D) :=
    (integrable_indicator_iff hKD).1 (he ▸ hi)
  rw [← integral_indicator hS]
  calc
    _ = ∫ p, ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p) :=
      (hmp.integral_comp e.symm.measurableEmbedding _).symm
    _ = ∫ p in K ×ˢ D, f (e.symm p) := by rw [he, integral_indicator hKD]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hp ⊢
      exact setIntegral_prod _ hp
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Fubini ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff
public def physicalSpatialEquiv (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  (spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))
theorem measurePreserving_physicalSpatialEquiv (d : ℕ) :
    MeasurePreserving (physicalSpatialEquiv d) :=
  (measurePreserving_spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurePreserving.id volume).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))
public def physicalSpatialEmbedding (d : ℕ) (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 := (physicalSpatialEquiv d).symm (x, q)
theorem physicalSpatialEmbedding_eq (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialEmbedding d x q =
      spatialRealComplexEmbedding (Fin (d + 1)) x (fun i => q (finSuccEquiv d i)) := rfl
theorem contDiff_physicalSpatialEmbedding (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : (Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ) =>
      physicalSpatialEmbedding d p.1 p.2) := by
  simp only [physicalSpatialEmbedding_eq]
  have hq : ContDiff ℝ k
      (fun p : (Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ) =>
        fun i => p.2 (finSuccEquiv d i)) := by fun_prop
  exact (contDiff_spatialRealComplexEmbedding (Fin (d + 1)) k).comp
    (contDiff_fst.prodMk hq)
public def physicalSpatialFiber (d : ℕ) (a : ℝ) (τ : ℂ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :=
  (physicalSpatialEquiv d) ⁻¹'
    (Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
theorem isOpen_physical_fiber {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsOpen {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  apply (OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).continuousOn.isOpen_preimage
    (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ) ?_ isOpen_Iio
  intro q hq
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
  exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (by change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1; linarith)
theorem physicalSpatialFiber_integral {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f (physicalSpatialFiber d a τ)) :
    (∫ y in physicalSpatialFiber d a τ, f y) =
      ∫ x in Icc (0 : Fin (d + 1) → ℝ) 1,
        ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0},
          f (physicalSpatialEmbedding d x q) := by
  classical
  let e := physicalSpatialEquiv d
  let K := Icc (0 : Fin (d + 1) → ℝ) 1
  let D := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
  have hKD : MeasurableSet (K ×ˢ D) := measurableSet_Icc.prod
    (isOpen_physical_fiber a τ ha ht).measurableSet
  have hS : MeasurableSet (e ⁻¹' (K ×ˢ D)) := hKD.preimage e.measurable
  have hmp := (measurePreserving_physicalSpatialEquiv d).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hS).2 hf)
  have he : (fun p => ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p)) =
      (K ×ˢ D).indicator (fun p => f (e.symm p)) := by
    funext p
    have hp : e.symm p ∈ e ⁻¹' (K ×ˢ D) ↔ p ∈ K ×ˢ D := by
      change e (e.symm p) ∈ K ×ˢ D ↔ p ∈ K ×ˢ D
      rw [e.apply_symm_apply]
    simp only [indicator, hp]
  have hp : IntegrableOn (fun p => f (e.symm p)) (K ×ˢ D) :=
    (integrable_indicator_iff hKD).1 (he ▸ hi)
  change (∫ y in e ⁻¹' (K ×ˢ D), f y) = _
  rw [← integral_indicator hS]
  calc
    _ = ∫ p, ((e ⁻¹' (K ×ˢ D)).indicator f) (e.symm p) :=
      (hmp.integral_comp e.symm.measurableEmbedding _).symm
    _ = ∫ p in K ×ˢ D, f (e.symm p) := by rw [he, integral_indicator hKD]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hp ⊢
      exact setIntegral_prod _ hp
theorem physicalSpatialFiber_bounded (d : ℕ) (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) : Bornology.IsBounded (physicalSpatialFiber d a τ) := by
  have hK := isCompact_Icc (α := Fin (d + 1) → ℝ)
    (a := 0) (b := 1)
  have hD := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num)
  have hc := (hK.prod hD).image (contDiff_physicalSpatialEmbedding d 0).continuous
  apply hc.isBounded.subset
  intro y hy
  refine ⟨physicalSpatialEquiv d y, ⟨hy.1, ?_⟩, (physicalSpatialEquiv d).symm_apply_apply y⟩
  exact (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ((physicalSpatialEquiv d y).2) < 0 from hy.2).le
theorem contDiffOn_real_physical_fiber_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : E × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞
      (fun z => ∫ y in physicalSpatialFiber d a (τ z), f (z, y))
      {z | a < ‖τ z‖} := by
  have hL : ContDiff ℝ ∞
      (fun p : (E × (Fin (d + 1) → ℝ)) × (Option (Fin d) → ℂ) =>
        (p.1.1, physicalSpatialEmbedding d p.1.2 p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_physicalSpatialEmbedding d ∞).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hphys := contDiffOn_periodicPhysicalFiberIntegral a ha τ hτ _ (hf.comp hL)
  apply hphys.congr
  intro z hz
  exact physicalSpatialFiber_integral a (τ z) ha (le_of_lt hz)
    (OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (physicalSpatialFiber_bounded d a (τ z) ha (le_of_lt hz))
      (hf.continuous.comp (continuous_const.prodMk continuous_id)))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ActualSmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise
public def energyTimeInjectionLinear (n s : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun := timeInjection n s
  map_add' x y := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]
  map_smul' c x := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]
theorem contDiff_fiberEmbedding (n s : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      fiberEmbedding n s p.1 p.2) :=
  ((energyTimeInjectionLinear n s).toContinuousLinearMap.contDiff.comp contDiff_fst).add
    ((spatialInjection n s).contDiff.comp contDiff_snd)
public def energyComplexTime (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) : ℂ :=
  (z (0, 1) : ℂ) + Complex.I * (z (0, 2) : ℂ)
theorem contDiff_energyComplexTime (k : ℕ∞ω) : ContDiff ℝ k energyComplexTime := by
  have h₁ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 1)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))
public def physicalEnergyCell (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {v | (timeSpaceEquiv (d + 1) 3 v).2 ∈
    physicalSpatialFiber d a (energyComplexTime (timeSpaceEquiv (d + 1) 3 v).1)}
theorem physicalEnergyCell_fiber (d : ℕ) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹' physicalEnergyCell d a =
      physicalSpatialFiber d a (energyComplexTime z) := by
  ext y
  change (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).2 ∈
      physicalSpatialFiber d a
        (energyComplexTime (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).1) ↔ _
  rw [← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]
theorem contDiffOn_physicalCombinedEnergy {d : ℕ} (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞
      (setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u)
      {z | a < ‖energyComplexTime z‖} := by
  have h := contDiffOn_real_physical_fiber_integral a ha energyComplexTime
    (contDiff_energyComplexTime ∞)
    (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 =>
      combinedEnergyDensity e lam A B u (fiberEmbedding (d + 1) 3 p.1 p.2))
    ((contDiff_combinedEnergyDensity e lam hA hB hu).comp
      (contDiff_fiberEmbedding (d + 1) 3 ∞))
  have he : setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u =
      (fun z => ∫ y in physicalSpatialFiber d a (energyComplexTime z),
        combinedEnergyDensity e lam A B u (fiberEmbedding (d + 1) 3 z y)) := by
    funext z
    unfold setFiberCombinedEnergy
    rw [physicalEnergyCell_fiber]
  rw [he]
  exact h
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Periodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
theorem fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ f (x + w) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right w]
  congr 1
  exact funext h
theorem second_fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ (fderiv ℝ f) (x + w) = fderiv ℝ (fderiv ℝ f) x :=
  fderiv_periodic_add (fderiv ℝ f) w (fderiv_periodic_add f w h) x
theorem quaternionHessian_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (h : ∀ x, f (x + w) = f x) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (x + w) = OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [second_fderiv_periodic_add f w h]
theorem secondGreenFlux_periodic_add
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (w : E)
    (hK : ∀ i j x, K i j (x + w) = K i j x)
    (hu : ∀ x, u (x + w) = u x) (hv : ∀ x, v (x + w) = v x)
    (i : I) (x : E) :
    secondGreenFlux d K u v i (x + w) = secondGreenFlux d K u v i x := by
  simp only [secondGreenFlux, realFlux, hu, hv, hK,
    fderiv_periodic_add u w hu, fderiv_periodic_add v w hv]
theorem secondGreenFlux_zero_of_test_jet
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (x : E)
    (hv : v x = 0) (hdv : fderiv ℝ v x = 0) (i : I) :
    secondGreenFlux d K u v i x = 0 := by
  simp [secondGreenFlux, realFlux, hv, hdv]
theorem cofactor_secondGreenFlux_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hψ : ∀ x, ψ (x + w) = ψ x)
    (hu : ∀ x, u (x + w) = u x) (hv : ∀ x, v (x + w) = v x)
    (i : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
      u v i (x + w) =
    secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
      u v i x := by
  apply secondGreenFlux_periodic_add _ _ _ _ w _ hu hv
  intro p q y
  rw [quaternionHessian_periodic_add e ψ w hψ]
theorem insertNth_eq_add_single {m : ℕ} (i : Fin (m + 1)) (a b : ℝ) (y : Fin m → ℝ) :
    i.insertNth b y = i.insertNth a y + (Pi.single i (b - a) : Fin (m + 1) → ℝ) := by
  ext j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    simp
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FluxEstimate ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem continuous_insertNth_fixed {m : ℕ} (i : Fin (m + 1)) (t : ℝ) :
    Continuous (fun y : Fin m → ℝ => (i.insertNth t y : Fin (m + 1) → ℝ)) := by
  apply continuous_pi
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => t))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simpa using (continuous_apply k : Continuous (fun x : Fin m → ℝ => x k))
public def boxBoundaryNorm {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
  ∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ‖F i (i.insertNth (b i) y)‖) +
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ‖F i (i.insertNth (a i) y)‖)
theorem norm_integral_mul_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f φ : E → ℝ} (hf : Integrable f μ) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x, φ x * f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  apply norm_integral_le_of_norm_le hf.norm
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg (f x))
theorem box_boundary_product_norm_le {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (hF : ∀ i, Continuous (F i)) {φ : (Fin (m + 1) → ℝ) → ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y)) -
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y))‖ ≤ boxBoundaryNorm a b F := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sub_le _ _).trans
  exact add_le_add
    (norm_integral_mul_le ((hF i).comp (continuous_insertNth_fixed i (b i))).integrableOn_Icc
      (fun y => hφ _))
    (norm_integral_mul_le ((hF i).comp (continuous_insertNth_fixed i (a i))).integrableOn_Icc
      (fun y => hφ _))
theorem integral_normal_derivative_box_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφnorm : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x‖ ≤
      boxBoundaryNorm a b F + ∫ x in Icc a b, ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ := by
  have hdiv : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hnormal : Continuous (fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_directional hφ (Pi.single i 1)).mul (hF i).continuous)
  have hleft : Continuous (fun x => φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    hφ.continuous.mul hdiv
  have hp (i : Fin (m + 1)) : ContDiff ℝ 1 (fun x => φ x * F i x) := hφ.mul (hF i)
  have hdp : Continuous (fun x => ∑ i,
      fderiv ℝ (fun y => φ y * F i y) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hp i) (Pi.single i 1))
  have he := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => φ x * F i x) (fun i => fderiv ℝ (fun x => φ x * F i x))
    ∅ Set.countable_empty (fun i => (hp i).continuous.continuousOn)
    (fun x _ i => ((hp i).differentiable (by norm_num) x).hasFDerivAt)
    hdp.integrableOn_Icc
  simp_rw [product_divergence (fun i => Pi.single i 1) F hF hφ] at he
  rw [integral_add hleft.integrableOn_Icc hnormal.integrableOn_Icc] at he
  have hbnd := box_boundary_product_norm_le a b F (fun i => (hF i).continuous) hφnorm
  have hbulk := norm_integral_mul_le (μ := volume.restrict (Icc a b))
    hdiv.integrableOn_Icc hφnorm
  have hsum : (∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) =
      (∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y))) -
      ∫ x in Icc a b, φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1) := by linarith
  rw [hsum]
  exact (norm_sub_le _ _).trans (add_le_add hbnd hbulk)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.NormalCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def normalCutoffWeight (r : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r)
theorem normalCutoffWeight_nonneg (r : ℝ) (k : ℕ) : 0 ≤ normalCutoffWeight r k :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
theorem continuous_normalCutoffWeight (k : ℕ) : Continuous (fun r => normalCutoffWeight r k) :=
  continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
    (by norm_num)).comp (continuous_const.mul continuous_id))
theorem normalCutoffWeight_mul (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r = -transitionSlope (-((k : ℝ) + 1) * r) := by
  unfold normalCutoffWeight transitionSlope
  ring
theorem transitionSlope_nonneg (t : ℝ) : 0 ≤ transitionSlope t := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg ht Real.smoothTransition.monotone.deriv_nonneg
  · rw [transitionSlope_zero_nonpos (le_of_not_ge ht)]
theorem normalCutoffWeight_mul_norm (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * ‖r‖ = transitionSlope (-((k : ℝ) + 1) * r) := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ := by
      rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg r k)]
    _ = _ := by
      rw [normalCutoffWeight_mul, norm_neg, Real.norm_of_nonneg (transitionSlope_nonneg _)]
theorem normalCutoffWeight_square_bound {C : ℝ}
    (hC : ∀ t, ‖transitionSlope t‖ ≤ C) (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r ^ 2 ≤ C * ‖r‖ := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ * ‖r‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalCutoffWeight_nonneg r k)]
      rw [mul_assoc, ← pow_two, sq_abs]
    _ = ‖transitionSlope (-((k : ℝ) + 1) * r)‖ * ‖r‖ := by
      rw [normalCutoffWeight_mul, norm_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg r)
theorem normalCutoffWeight_integral_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hmin : ∀ x ∈ Icc a b, c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      (boxBoundaryNorm a b F + (∫ x in Icc a b,
        ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖) + C * ∫ x in Icc a b, ‖r x‖) / c := by
  let g := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_directional hr (Pi.single i 1)).mul (hF i).continuous)
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr.continuous
  have hwg : Continuous (fun x => normalCutoffWeight (r x) k * g x) := hw.mul hg
  have hwr : Continuous (fun x => normalCutoffWeight (r x) k * r x ^ 2) :=
    hw.mul (hr.continuous.pow 2)
  have hchi : ∀ x, ‖boundaryCutoff (r x) k‖ ≤ 1 := by
    intro x
    rw [boundaryCutoff, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hbnd := integral_normal_derivative_box_bound a b hab F hF
    (contDiff_boundaryCutoff hr k) hchi
  have hnormal (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
        -(normalCutoffWeight (r x) k * g x) := by
    simp_rw [fderiv_boundaryCutoff hr]
    unfold normalCutoffWeight g
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hnormal] at hbnd
  rw [integral_neg, norm_neg] at hbnd
  have hgb : (∫ x in Icc a b, normalCutoffWeight (r x) k * g x) ≤
      boxBoundaryNorm a b F + ∫ x in Icc a b,
        ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ :=
    (le_abs_self _).trans hbnd
  have hrb : (∫ x in Icc a b, normalCutoffWeight (r x) k * r x ^ 2) ≤
      C * ∫ x in Icc a b, ‖r x‖ := by
    rw [← integral_const_mul]
    apply integral_mono (hw.mul (hr.continuous.pow 2)).integrableOn_Icc
      (continuous_const.mul hr.continuous.norm).integrableOn_Icc
    exact fun x => normalCutoffWeight_square_bound hC (r x) k
  have hmain : (∫ x in Icc a b, c * normalCutoffWeight (r x) k) ≤
      ∫ x in Icc a b,
        normalCutoffWeight (r x) k * g x + normalCutoffWeight (r x) k * r x ^ 2 := by
    apply setIntegral_mono_on (continuous_const.mul hw).integrableOn_Icc
      ((hw.mul hg).add (hw.mul (hr.continuous.pow 2))).integrableOn_Icc measurableSet_Icc
    intro x hx
    have hh := mul_le_mul_of_nonneg_left (hmin x hx) (normalCutoffWeight_nonneg (r x) k)
    change c * normalCutoffWeight (r x) k ≤
      normalCutoffWeight (r x) k * g x + normalCutoffWeight (r x) k * r x ^ 2
    change normalCutoffWeight (r x) k * c ≤ normalCutoffWeight (r x) k * (g x + r x ^ 2) at hh
    nlinarith
  rw [integral_const_mul, integral_add hwg.integrableOn_Icc hwr.integrableOn_Icc] at hmain
  apply (le_div_iff₀ hc).2
  nlinarith
theorem linearForm_nonzero_coordinate {m : ℕ}
    (L : (Fin m → ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ i, L (Pi.single i 1) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply hL
  ext x
  change L x = 0
  have hx : x = ∑ i : Fin m, (x i) • (Pi.single i 1 : Fin m → ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx, map_sum]
  simp [hn]
theorem linearForm_sum_square_pos {m : ℕ}
    (L : (Fin m → ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    0 < ∑ i, (L (Pi.single i 1)) ^ 2 := by
  obtain ⟨i, hi⟩ := linearForm_nonzero_coordinate L hL
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (L (Pi.single j 1))) (Finset.mem_univ i))
theorem exists_uniform_normalCutoffWeight_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤ M := by
  let F := fun (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) =>
    fderiv ℝ r x (Pi.single i 1)
  have hF (i : Fin (m + 1)) : ContDiff ℝ 1 (F i) :=
    (hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hg : Continuous (fun x => (∑ i, F i x ^ 2) + r x ^ 2) :=
    (continuous_finsetSum _ (fun i _ => (hF i).continuous.pow 2)).add (hr.continuous.pow 2)
  have hpos : ∀ x ∈ Icc a b, 0 < (∑ i, F i x ^ 2) + r x ^ 2 := by
    intro x hx
    have hn : 0 ≤ ∑ i, F i x ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    by_cases hz : r x = 0
    · have hp := linearForm_sum_square_pos (fderiv ℝ r x) (hrne x hx hz)
      dsimp only [F] at *
      nlinarith [sq_nonneg (r x)]
    · nlinarith [sq_pos_of_ne_zero hz]
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_forall_le' hg.continuousOn hpos
  obtain ⟨C, _, hC⟩ := exists_transitionSlope_bound
  let M := (boxBoundaryNorm a b F + (∫ x in Icc a b,
      ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖) + C * ∫ x in Icc a b, ‖r x‖) / c
  refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
  apply le_trans (normalCutoffWeight_integral_bound a b hab F hF
    (hr.of_le (by norm_num)) hc hC (fun x hx => ?_) k) (le_max_left _ _)
  simpa only [F, pow_two] using hmin x hx
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.QuantitativeCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
public def boxVolume {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∫ _x in Icc a b, (1 : ℝ)
public def boxBoundaryVolume {m : ℕ} (a b : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), (boxVolume (a ∘ i.succAbove) (b ∘ i.succAbove) +
    boxVolume (a ∘ i.succAbove) (b ∘ i.succAbove))
theorem integral_norm_le_boxVolume {m : ℕ} (a b : Fin m → ℝ)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) {L : ℝ}
    (hL : ∀ x ∈ Icc a b, ‖f x‖ ≤ L) :
    (∫ x in Icc a b, ‖f x‖) ≤ L * boxVolume a b := by
  unfold boxVolume
  rw [← integral_const_mul]
  apply setIntegral_mono_on hf.norm.integrableOn_Icc
    (continuous_const : Continuous (fun _ : Fin m → ℝ => L * 1)).integrableOn_Icc measurableSet_Icc
  intro x hx
  simpa only [mul_one] using hL x hx
theorem boxBoundaryNorm_le_boxBoundaryVolume {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, Continuous (F i))
    {L : ℝ} (hL : ∀ i x, x ∈ Icc a b → ‖F i x‖ ≤ L) :
    boxBoundaryNorm a b F ≤ L * boxBoundaryVolume a b := by
  unfold boxBoundaryNorm boxBoundaryVolume
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_add]
  apply add_le_add
  · apply integral_norm_le_boxVolume _ _ ((hF i).comp (continuous_insertNth_fixed i (b i)))
    intro y hy
    apply hL
    exact Fin.insertNth_mem_Icc.2 ⟨⟨hab i, le_rfl⟩, hy⟩
  · apply integral_norm_le_boxVolume _ _ ((hF i).comp (continuous_insertNth_fixed i (a i)))
    intro y hy
    apply hL
    exact Fin.insertNth_mem_Icc.2 ⟨⟨le_rfl, hab i⟩, hy⟩
theorem normalCutoffWeight_integral_bound_explicit {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C L D R : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hmin : ∀ x ∈ Icc a b, c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (hL : ∀ i x, x ∈ Icc a b → ‖F i x‖ ≤ L)
    (hD : ∀ x ∈ Icc a b, ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ D)
    (hR : ∀ x ∈ Icc a b, ‖r x‖ ≤ R) (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      (L * boxBoundaryVolume a b + D * boxVolume a b + C * R * boxVolume a b) / c := by
  have hC0 : 0 ≤ C := (norm_nonneg (transitionSlope 0)).trans (hC 0)
  have hfield := boxBoundaryNorm_le_boxBoundaryVolume a b hab F
    (fun i => (hF i).continuous) hL
  have hdiv := integral_norm_le_boxVolume a b
    (continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))) hD
  have hdef := integral_norm_le_boxVolume a b hr.continuous hR
  apply (normalCutoffWeight_integral_bound a b hab F hF hr hc hC hmin k).trans
  apply div_le_div_of_nonneg_right _ hc.le
  nlinarith [mul_le_mul_of_nonneg_left hdef hC0]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoundaryBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem implicit_boundary_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ} {B : ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ B + C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair,
      ImplicitFunctionData.prodFun_apply, hbase] using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : ‖q (R y)‖ ≤ B := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  have hqdiff : dist (q y) (q (R y)) ≤
      (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
    (hLV.dist_le_mul _ hy _ hRy).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  have htri : ‖q y‖ ≤ dist (q y) (q (R y)) + ‖q (R y)‖ := by
    simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (q y - q (R y)) (q (R y))
  nlinarith
theorem regular_boundary_local_bound {r q : E → ℝ} {x : E} {B : ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ y, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B := by
    apply Filter.Eventually.of_forall
    intro y hy
    apply hz y
    change r y = r x at hy
    exact hy.trans hrx
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_boundary_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem compact_boundary_local_bound {K : Set E} (hK : IsCompact K) {q r : E → ℝ} {B : ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ B + C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ B + C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property)
      (fun z _ => hC z z.property) hx
  exact hxy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))
theorem regular_boundary_compact_bound {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    (hz : ∀ y, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ B + C * ‖r y‖ := by
  apply compact_boundary_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · exact regular_boundary_local_bound hr hq (hrne x hx hrx) hrx hz
  · obtain ⟨C, hC, hc⟩ := nonzero_local_bound hr.continuous hq.continuous hrx
    refine ⟨C, hC, hc.mono (fun y hy => ?_)⟩
    linarith
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SmallFlux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def CompatibleBoxFaces {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (r : (Fin (m + 1) → ℝ) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
    (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
    (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)
theorem cutoff_divergence_formula {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, boundaryCutoff (r x) k * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      ∫ x in Icc a b, normalCutoffWeight (r x) k *
        ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x := by
  have hg := integral_product_divergence_box a b hab F hF (contDiff_boundaryCutoff hr k) (by
    intro i y hy
    rcases hface i y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
      simp
    · rw [h1, h2]
      simp)
  have hflux (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
        -(normalCutoffWeight (r x) k * ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) := by
    simp_rw [fderiv_boundaryCutoff hr]
    unfold normalCutoffWeight
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hflux, integral_neg, neg_neg] using hg
theorem normalCutoffWeight_flux_bound {m : ℕ} (a b : Fin (m + 1) → ℝ)
    {r q : (Fin (m + 1) → ℝ) → ℝ} (hr : Continuous r)
    {ε C M : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ x ∈ Icc a b, ‖q x‖ ≤ ε + C * ‖r x‖)
    (hM : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤ M) (k : ℕ) :
    ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ε * M + ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C := by
  have hw : Continuous (fun x => ε * normalCutoffWeight (r x) k) :=
    continuous_const.mul ((continuous_normalCutoffWeight k).comp hr)
  have hs : Continuous (fun x => transitionSlope (-((k : ℝ) + 1) * r x) * C) :=
    (continuous_transitionSlope.comp (continuous_const.mul hr)).mul continuous_const
  have hbound : ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ∫ x in Icc a b, ε * normalCutoffWeight (r x) k +
        transitionSlope (-((k : ℝ) + 1) * r x) * C := by
    apply norm_integral_le_of_norm_le (hw.add hs).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg (r x) k)]
    calc
      _ ≤ normalCutoffWeight (r x) k * (ε + C * ‖r x‖) :=
        mul_le_mul_of_nonneg_left (hq x hx) (normalCutoffWeight_nonneg (r x) k)
      _ = _ := by
        dsimp only [Pi.add_apply]
        rw [← normalCutoffWeight_mul_norm]
        ring
  rw [integral_add hw.integrableOn_Icc hs.integrableOn_Icc, integral_const_mul] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (hM k) hε) le_rfl)
theorem exists_small_normal_divergence_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ),
      (∀ i, ContDiff ℝ 1 (F i)) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ x, r x = 0 → ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤ ε) →
      CompatibleBoxFaces a b r F →
      ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * M := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_normalCutoffWeight_bound a b hab hr hrne
  refine ⟨M, hM0, ?_⟩
  intro F hF ε hε hnormal hface
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  obtain ⟨C, _, hC⟩ := regular_boundary_compact_bound isCompact_Icc hε
    (hr.of_le (by norm_num)) hq hrne hnormal
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hnorm : Tendsto (fun k : ℕ => ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖)
      atTop (𝓝 ‖∫ x in (Icc a b) ∩ {x | r x < 0}, divF x‖) := by
    simpa only [divF, cutoff_divergence_formula a b hab F hF
      (hr.of_le (by norm_num)) hface] using ht.norm
  have hres := integral_transitionSlope_tendsto_zero (μ := volume) (S := Icc a b)
    hr.continuous (continuous_const : Continuous (fun _ : Fin (m + 1) → ℝ => C)).integrableOn_Icc
  have hright : Tendsto (fun k : ℕ => ε * M +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * M)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  exact le_of_tendsto_of_tendsto' hnorm hright
    (fun k => normalCutoffWeight_flux_bound a b hr.continuous hε hC hM k)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.InteriorCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem transition_deriv_zero_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · have hm : IsLocalMin Real.smoothTransition 0 := by
      filter_upwards [] with x
      simpa only [Real.smoothTransition.zero_of_nonpos le_rfl] using Real.smoothTransition.nonneg x
    exact hm.deriv_eq_zero
  · exact transition_deriv_zero_left ht
theorem normalCutoffWeight_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    normalCutoffWeight r k = 0 := by
  unfold normalCutoffWeight
  have ht : -((k : ℝ) + 1) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr
  rw [transition_deriv_zero_nonpos ht, mul_zero]
theorem normalCutoffWeight_integral_bound_on_sublevel {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C D R : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hD0 : 0 ≤ D) (hR0 : 0 ≤ R)
    (hmin : ∀ x ∈ Icc a b, r x < 0 →
      c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (hD : ∀ x ∈ Icc a b, r x < 0 →
      ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ D)
    (hR : ∀ x ∈ Icc a b, r x < 0 → ‖r x‖ ≤ R)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      ((D + C * R) * boxVolume a b) / c := by
  let g := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hC0 : 0 ≤ C := (norm_nonneg (transitionSlope 0)).trans (hC 0)
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_directional hr (Pi.single i 1)).mul (hF i).continuous)
  have hd : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr.continuous
  have hwg : Continuous (fun x => normalCutoffWeight (r x) k * g x) := hw.mul hg
  have hright : Continuous (fun x => normalCutoffWeight (r x) k * g x + C * R) :=
    hwg.add continuous_const
  have hmain : (∫ x in Icc a b, c * normalCutoffWeight (r x) k) ≤
      ∫ x in Icc a b, normalCutoffWeight (r x) k * g x + C * R := by
    apply setIntegral_mono_on (continuous_const.mul hw).integrableOn_Icc hright.integrableOn_Icc
      measurableSet_Icc
    intro x hx
    change c * normalCutoffWeight (r x) k ≤ normalCutoffWeight (r x) k * g x + C * R
    by_cases hneg : r x < 0
    · have hh := mul_le_mul_of_nonneg_left (hmin x hx hneg) (normalCutoffWeight_nonneg (r x) k)
      have hs := (normalCutoffWeight_square_bound hC (r x) k).trans
        (mul_le_mul_of_nonneg_left (hR x hx hneg) hC0)
      change normalCutoffWeight (r x) k * c ≤ normalCutoffWeight (r x) k * (g x + r x ^ 2) at hh
      nlinarith
    · rw [normalCutoffWeight_zero (le_of_not_gt hneg), mul_zero, zero_mul, zero_add]
      exact mul_nonneg hC0 hR0
  have hchi : Continuous (fun x => boundaryCutoff (r x) k) := (contDiff_boundaryCutoff hr k).continuous
  have hchiD : Continuous (fun x => boundaryCutoff (r x) k * divF x) := hchi.mul hd
  have hdiv : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤ D * boxVolume a b := by
    change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤
      D * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    apply setIntegral_mono_on hchiD.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc
    intro x hx
    change boundaryCutoff (r x) k * divF x ≤ D * 1
    rw [mul_one]
    by_cases hneg : r x < 0
    · have hchi0 : 0 ≤ boundaryCutoff (r x) k := Real.smoothTransition.nonneg _
      have hchi1 : boundaryCutoff (r x) k ≤ 1 := Real.smoothTransition.le_one _
      have hnorm : ‖boundaryCutoff (r x) k * divF x‖ ≤ D := by
        rw [norm_mul, Real.norm_of_nonneg hchi0]
        calc
          _ ≤ boundaryCutoff (r x) k * D := mul_le_mul_of_nonneg_left (hD x hx hneg) hchi0
          _ ≤ 1 * D := mul_le_mul_of_nonneg_right hchi1 hD0
          _ = D := one_mul D
      exact (le_abs_self _).trans hnorm
    · rw [boundaryCutoff_zero (le_of_not_gt hneg), zero_mul]
      exact hD0
  have hconst : (∫ x in Icc a b, C * R) = C * R * boxVolume a b := by
    change _ = C * R * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    simp only [mul_one]
  rw [integral_const_mul, integral_add hwg.integrableOn_Icc continuous_const.integrableOn_Icc,
    hconst] at hmain
  have hformula := cutoff_divergence_formula a b hab F hF hr hface k
  change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
    ∫ x in Icc a b, normalCutoffWeight (r x) k * g x at hformula
  rw [← hformula] at hmain
  apply (le_div_iff₀ hc).mpr
  nlinarith
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.LocalExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter
open scoped Topology Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_smooth_cutoff_near_compact {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {k : ℕ∞} :
    ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0)) := by
  have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun x hx hk => hx (hKU hk))
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E)) hU.isClosed_compl hK.isClosed hd (n := k)
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · intro x hx
    exact hf1.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    exact hf0.filter_mono (nhds_le_nhdsSet hx)
omit [FiniteDimensional ℝ E] in
theorem contDiff_cutoff_smul {U : Set E} (hU : IsOpen U) {k : ℕ∞}
    {χ : E → ℝ} (hχ : ContDiff ℝ k χ)
    (hzero : ∀ x ∉ U, χ =ᶠ[𝓝 x] (fun _ => 0))
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ContDiff ℝ k (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
    filter_upwards [hzero x hx] with y hy
    simp only [hy, zero_smul]
theorem exists_global_sublevel_extension {U : Set E} (hU : IsOpen U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hK : IsCompact {x | r x ≤ δ})
    (hKU : {x | r x ≤ δ} ⊆ U) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x, R x < 0 ↔ r x < 0) ∧ (∀ x, R x ≤ 0 ↔ r x ≤ 0) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ := exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R := by
    exact (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hx.trans hδ)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_⟩
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hx).le)
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hx))) hx
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Extension ===
section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Green
open OAI.Analysis.Calculus.Current
theorem exists_physical_global_extensions {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  let K : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1}
  have hK : IsCompact K := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 1 le_rfl
  have hU := OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain (d := d) τ
  have hKU : K ⊆ OAI.Analysis.Calculus.Current.physicalRegularDomain τ := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
  obtain ⟨R, hR, hReq, hRneg, hRnonpos⟩ :=
    exists_global_sublevel_extension (k := (3 : ℕ∞)) hU
      ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).of_le (by norm_num))
      (show (0 : ℝ) ≤ 1 by norm_num) hK hKU
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact (k := (3 : ℕ∞)) hK hU hKU
  let V := fun q => χ q • OAI.Analysis.Calculus.Current.physicalRadialField (d := d) τ q
  have hV : ContDiff ℝ 3 V := contDiff_cutoff_smul hU hχ hχzero
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalRadialField (d := d) τ).of_le (by norm_num))
  refine ⟨R, V, hR, hV, ?_, hRneg, hRnonpos⟩
  intro q hq
  refine ⟨hReq q hq, ?_⟩
  have hqK : q ∈ K := hq.trans (by norm_num)
  filter_upwards [hχone q hqK] with p hp
  simp only [V, hp, one_smul]
theorem exists_physical_bounded_extensions (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ q, R q ≤ 0 →
        1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
        ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28) := by
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.Calculus.Current.physicalRadialField_uniform_bounds d
  refine ⟨C, hC, ?_⟩
  intro a τ ha ht ht'
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos⟩ :=
    exists_physical_global_extensions (d := d) a τ ha ht
  refine ⟨R, V, hR, hV, heq, hneg, hnonpos, ?_⟩
  intro q hq
  have hq' := (hnonpos q).mp hq
  obtain ⟨heR, heV⟩ := heq q hq'
  have hRq := heR.eq_of_nhds
  have hVq := heV.eq_of_nhds
  have hdR : fderiv ℝ R q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q := heR.fderiv_eq
  have hdV : fderiv ℝ V q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalRadialField τ) q := heV.fderiv_eq
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq'.trans (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdR, hRq, hVq]
    exact OAI.Analysis.Calculus.Current.physical_radial_transverse_coefficient a τ q hreg.1 hq'
  · rw [hdV]
    exact (hbound a τ q ha ht ht' hq').2
  · rw [hRq, Real.norm_eq_abs]
    exact abs_le.mpr ⟨OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ q,
      hq'.trans (by norm_num)⟩
  · have hb := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ q ha ht
      (hq'.trans (show (0 : ℝ) ≤ 1 by norm_num))
    linarith
end OAI.Analysis.PDE.Green
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
public def complexSpatialProjection (c : (ι × Fin 3) ≃ Fin N) :
    (Fin N → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 1))) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 2)))
public def realSpatialLift (c : (ι × Fin 3) ≃ Fin N) :
    (ι → ℂ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if (c.symm j).2 = 1 then Complex.reCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else if (c.symm j).2 = 2 then Complex.imCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else 0
omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_apply (c : (ι × Fin 3) ≃ Fin N) (x : Fin N → ℝ) (i : ι) :
    complexSpatialProjection c x i = (x (c (i, 1)) : ℂ) + Complex.I * x (c (i, 2)) := rfl
omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_realSpatialLift (c : (ι × Fin 3) ≃ Fin N) (v : ι → ℂ) :
    complexSpatialProjection c (realSpatialLift c v) = v := by
  ext i
  simp [complexSpatialProjection, realSpatialLift, Complex.ext_iff]
omit [DecidableEq ι] in
theorem complexSpatialProjection_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖complexSpatialProjection c‖ ≤ 2 := by
  apply (complexSpatialProjection c).opNorm_le_bound (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [complexSpatialProjection_apply]
  calc
    _ ≤ ‖(x (c (i, 1)) : ℂ)‖ + ‖Complex.I * x (c (i, 2))‖ := norm_add_le _ _
    _ = ‖x (c (i, 1))‖ + ‖x (c (i, 2))‖ := by simp
    _ ≤ 2 * ‖x‖ := by linarith [norm_le_pi_norm x (c (i, 1)), norm_le_pi_norm x (c (i, 2))]
omit [DecidableEq ι] in
theorem realSpatialLift_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖realSpatialLift c‖ ≤ 1 := by
  apply (realSpatialLift c).opNorm_le_bound (by norm_num)
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  simp only [realSpatialLift, ContinuousLinearMap.pi_apply]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm v _)
  · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v _)
  · simp
theorem sum_coordinate_derivative (L : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    (∑ i, L (Pi.single i 1) * v i) = L v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i, L (v i • Pi.single i (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = L (∑ i, v i • Pi.single i (1 : ℝ)) := (map_sum L _ _).symm
    _ = L v := congrArg L hv
omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_update_real (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (t : ℝ) (hj : (c.symm j).2 = 0) :
    complexSpatialProjection c (Function.update x j t) = complexSpatialProjection c x := by
  ext i
  have hn (k : Fin 3) (hk : k ≠ 0) : c (i, k) ≠ j := by
    intro he
    have h := congrArg (fun z => (c.symm z).2) he
    exact hk (by simpa [hj] using h)
  simp [complexSpatialProjection_apply, Function.update_of_ne (hn 1 (by decide)),
    Function.update_of_ne (hn 2 (by decide))]
public def liftedSpatialField (c : (ι × Fin 3) ≃ Fin N) (V : (ι → ℂ) → (ι → ℂ)) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  fun x => realSpatialLift c (V (complexSpatialProjection c x))
omit [DecidableEq ι] in
theorem contDiff_liftedSpatialField (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} {k : WithTop ℕ∞} (hV : ContDiff ℝ k V) :
    ContDiff ℝ k (liftedSpatialField c V) :=
  (realSpatialLift c).contDiff.comp (hV.comp (complexSpatialProjection c).contDiff)
omit [DecidableEq ι] in
theorem liftedSpatialField_fderiv (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x)) :
    fderiv ℝ (liftedSpatialField c V) x = (realSpatialLift c).comp
      ((fderiv ℝ V (complexSpatialProjection c x)).comp (complexSpatialProjection c)) :=
  ((realSpatialLift c).hasFDerivAt.comp x
    (hV.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt)).fderiv
omit [DecidableEq ι] in
theorem liftedSpatialField_derivative_norm_le (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x))
    {C : ℝ} (hC : ‖fderiv ℝ V (complexSpatialProjection c x)‖ ≤ C) :
    ‖fderiv ℝ (liftedSpatialField c V) x‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [liftedSpatialField_fderiv c x hV]
  calc
    _ ≤ ‖realSpatialLift c‖ *
        (‖fderiv ℝ V (complexSpatialProjection c x)‖ * ‖complexSpatialProjection c‖) :=
      ((realSpatialLift c).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (C * 2) := by
      gcongr
      · exact realSpatialLift_norm_le c
      · exact complexSpatialProjection_norm_le c
    _ = 2 * C := by ring
omit [DecidableEq ι] in
theorem liftedSpatialField_transverse (c : (ι × Fin 3) ≃ Fin N)
    {R : (ι → ℂ) → ℝ} (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ)
    (hR : DifferentiableAt ℝ R (complexSpatialProjection c x)) :
    (∑ i, fderiv ℝ (R ∘ complexSpatialProjection c) x (Pi.single i 1) *
      liftedSpatialField c V x i) =
      fderiv ℝ R (complexSpatialProjection c x) (V (complexSpatialProjection c x)) := by
  rw [sum_coordinate_derivative,
    (hR.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, liftedSpatialField,
    complexSpatialProjection_realSpatialLift]
theorem vectorField_divergence_norm_le {W : (Fin N → ℝ) → (Fin N → ℝ)}
    {x : Fin N → ℝ} (hW : DifferentiableAt ℝ W x)
    {C : ℝ} (hC : ‖fderiv ℝ W x‖ ≤ C) :
    ‖∑ i, fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ ≤ (N : ℝ) * C := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ :=
      norm_sum_le Finset.univ (fun i : Fin N =>
        (fderiv ℝ (fun y => W y i) x) (Pi.single i (1 : ℝ)))
    _ ≤ ∑ _i : Fin N, C := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hW.hasFDerivAt
      change ‖fderiv ℝ ((ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ) ∘ W) x
        (Pi.single i 1)‖ ≤ C
      rw [hi.fderiv]
      change ‖(fderiv ℝ W x (Pi.single i 1)) i‖ ≤ C
      have hsingle : ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
        intro j
        by_cases hj : i = j <;> simp [hj]
      calc
        _ ≤ ‖fderiv ℝ W x (Pi.single i 1)‖ := norm_le_pi_norm _ _
        _ ≤ ‖fderiv ℝ W x‖ * ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ :=
          (fderiv ℝ W x).le_opNorm _
        _ ≤ ‖fderiv ℝ W x‖ * 1 := by
          exact mul_le_mul_of_nonneg_left hsingle (norm_nonneg _)
        _ ≤ C := by simpa only [mul_one] using hC
    _ = (N : ℝ) * C := by simp
omit [DecidableEq ι] in
theorem abs_coordinate_le_complexProjection_norm (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (hj : (c.symm j).2 ≠ 0) :
    ‖x j‖ ≤ ‖complexSpatialProjection c x‖ := by
  rcases c.surjective j with ⟨⟨i, k⟩, rfl⟩
  simp only [Equiv.symm_apply_apply] at hj
  fin_cases k
  · exact False.elim (hj rfl)
  · have h := Complex.abs_re_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)
  · have h := Complex.abs_im_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)
omit [Fintype ι] [DecidableEq ι] in
theorem liftedSpatialField_zero_real (c : (ι × Fin 3) ≃ Fin N)
    (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ) (j : Fin N)
    (hj : (c.symm j).2 = 0) : liftedSpatialField c V x j = 0 := by
  simp [liftedSpatialField, realSpatialLift, hj]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Cutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
public def physicalBoxLower (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 0 else -29
public def physicalBoxUpper (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 1 else 29
omit [Fintype ι] [DecidableEq ι] in
theorem physicalBoxLower_le_upper (c : (ι × Fin 3) ≃ Fin (m + 1)) :
    physicalBoxLower c ≤ physicalBoxUpper c := by
  intro j
  simp only [physicalBoxLower, physicalBoxUpper]
  split_ifs <;> norm_num
omit [DecidableEq ι] in
theorem physicalBox_compatible_faces (c : (ι × Fin 3) ≃ Fin (m + 1))
    (R : (ι → ℂ) → ℝ) (V : (ι → ℂ) → (ι → ℂ))
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28) :
    CompatibleBoxFaces (physicalBoxLower c) (physicalBoxUpper c)
      (R ∘ complexSpatialProjection c) (fun i x => liftedSpatialField c V x i) := by
  intro i y hy
  by_cases hi : (c.symm i).2 = 0
  · exact Or.inr (Or.inr ⟨liftedSpatialField_zero_real c V _ i hi,
      liftedSpatialField_zero_real c V _ i hi⟩)
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxUpper c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxUpper, if_neg hi, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, if_neg hi] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxLower c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxLower, if_neg hi, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, if_neg hi] at hb
      linarith
omit [DecidableEq ι] in
theorem physical_extension_cutoff_bound (c : (ι × Fin 3) ≃ Fin (m + 1))
    {R : (ι → ℂ) → ℝ} {V : (ι → ℂ) → (ι → ℂ)}
    (hR : ContDiff ℝ 3 R) (hV : ContDiff ℝ 3 V)
    {C S : ℝ} (hC : 0 ≤ C) (hS : ∀ t, ‖transitionSlope t‖ ≤ S)
    (hgeom : ∀ q, R q ≤ 0 →
      1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
      ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28)
    (k : ℕ) :
    (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
      normalCutoffWeight (R (complexSpatialProjection c x)) k) ≤
      ((m + 1 : ℝ) * (2 * C) + S) *
        boxVolume (physicalBoxLower c) (physicalBoxUpper c) := by
  have hW := contDiff_liftedSpatialField c hV
  have hR' : ContDiff ℝ 1 (R ∘ complexSpatialProjection c) :=
    (hR.of_le (by norm_num)).comp (complexSpatialProjection c).contDiff
  have hF : ∀ i, ContDiff ℝ 1 (fun x => liftedSpatialField c V x i) := fun i =>
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp
      (hW.of_le (by norm_num))
  have hbound := normalCutoffWeight_integral_bound_on_sublevel
    (physicalBoxLower c) (physicalBoxUpper c) (physicalBoxLower_le_upper c)
    (fun i x => liftedSpatialField c V x i) hF hR'
    (c := 1) (C := S) (D := (m + 1 : ℝ) * (2 * C)) (R := 1)
    (by norm_num) hS (by positivity) (by norm_num) ?_ ?_ ?_
    (physicalBox_compatible_faces c R V (fun q hq => (hgeom q hq).2.2.2)) k
  · simpa only [mul_one, div_one, Function.comp_apply] using hbound
  · intro x hx hneg
    rw [liftedSpatialField_transverse c V x (hR.differentiable (by norm_num) _)]
    exact (hgeom _ (le_of_lt hneg)).1
  · intro x hx hneg
    have hd := vectorField_divergence_norm_le (hW.differentiable (by norm_num) x)
      (liftedSpatialField_derivative_norm_le c x (hV.differentiable (by norm_num) _)
        (hgeom _ (le_of_lt hneg)).2.1)
    simpa only [Nat.cast_add, Nat.cast_one] using hd
  · intro x hx hneg
    exact (hgeom _ (le_of_lt hneg)).2.2.1
theorem exists_uniform_physical_cutoff_bound (d : ℕ)
    (c : (Option (Fin d) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (complexSpatialProjection c x)) k) ≤ M := by
  obtain ⟨C, hC, hCbound⟩ := exists_physical_bounded_extensions d
  obtain ⟨S, hS0, hS⟩ := exists_transitionSlope_bound
  let M := ((m + 1 : ℝ) * (2 * C) + S) * boxVolume (physicalBoxLower c) (physicalBoxUpper c)
  have hvol : 0 ≤ boxVolume (physicalBoxLower c) (physicalBoxUpper c) :=
    integral_nonneg (fun _ => by norm_num)
  refine ⟨M, mul_nonneg (by positivity) hvol, ?_⟩
  intro a τ ha ht ht' k
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hgeom⟩ := hCbound a τ ha ht ht'
  have hw (q : Option (Fin d) → ℂ) :
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q) k =
        normalCutoffWeight (R q) k := by
    by_cases hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0
    · rw [((heq q (le_of_lt hq)).1).eq_of_nhds]
    · rw [normalCutoffWeight_zero (le_of_not_gt hq), normalCutoffWeight_zero
        (le_of_not_gt (fun h => hq ((hneg q).mp h)))]
  calc
    _ = ∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (R (complexSpatialProjection c x)) k :=
      setIntegral_congr_fun measurableSet_Icc (fun x _ => hw _)
    _ ≤ M := physical_extension_cutoff_bound c hR hV hC.le hS hgeom k
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.CellGeometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff
public def physicalSpatialProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj ((finSuccEquiv d).symm i, 1)) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj ((finSuccEquiv d).symm i, 2))
theorem physicalSpatialProjection_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Option (Fin d)) :
    physicalSpatialProjection d y i =
      (y ((finSuccEquiv d).symm i, 1) : ℂ) +
        Complex.I * (y ((finSuccEquiv d).symm i, 2) : ℂ) := rfl
theorem physicalSpatialProjection_embedding (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialProjection d (physicalSpatialEmbedding d x q) = q := by
  ext i
  simp [physicalSpatialProjection_apply, physicalSpatialEmbedding_eq,
    spatialRealComplexEmbedding_apply, Complex.ext_iff]
theorem physicalSpatialProjection_eq (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialProjection d y = (physicalSpatialEquiv d y).2 := by
  have h := physicalSpatialProjection_embedding d (physicalSpatialEquiv d y).1
    (physicalSpatialEquiv d y).2
  simpa only [physicalSpatialEmbedding, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h
theorem physicalSpatialEquiv_fst (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Fin (d + 1)) : (physicalSpatialEquiv d y).1 i = y (i, 0) := by
  have h : physicalSpatialEmbedding d (physicalSpatialEquiv d y).1
      (physicalSpatialEquiv d y).2 = y :=
    (physicalSpatialEquiv d).symm_apply_apply y
  have hi := congrArg (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 => z (i, 0)) h
  simpa only [physicalSpatialEmbedding_eq, spatialRealComplexEmbedding_apply,
    Matrix.cons_val_zero] using hi
public def physicalOptionCoordinates {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    (Option (Fin d) × Fin 3) ≃ Fin (m + 1) :=
  (Equiv.prodCongr (finSuccEquiv d).symm (Equiv.refl (Fin 3))).trans c
theorem physical_euclideanCoordinates_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (j : Fin (m + 1)) :
    euclideanCoordinates c x j = x (c.symm j) := by
  obtain ⟨i, rfl⟩ := c.surjective j
  simp [euclideanCoordinates, ContinuousLinearEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
theorem complexSpatialProjection_euclidean {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    complexSpatialProjection (physicalOptionCoordinates c) (euclideanCoordinates c x) =
      physicalSpatialProjection d x := by
  ext i
  simp [complexSpatialProjection_apply, physicalSpatialProjection_apply,
    physicalOptionCoordinates, physical_euclideanCoordinates_apply]
theorem physicalOptionCoordinates_slot {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) :
    ((physicalOptionCoordinates c).symm j).2 = (c.symm j).2 := rfl
theorem physicalSpatialFiber_eq_cell {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    {R : (Option (Fin d) → ℂ) → ℝ}
    (hneg : ∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) :
    physicalSpatialFiber d a τ =
      (euclideanCoordinates c ⁻¹'
        Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) ∩
        {y | R (physicalSpatialProjection d y) < 0} := by
  ext y
  change ((physicalSpatialEquiv d y).1 ∈ Icc 0 1 ∧
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (physicalSpatialEquiv d y).2 < 0) ↔ _
  rw [← physicalSpatialProjection_eq]
  constructor
  · rintro ⟨hX, hq⟩
    refine ⟨?_, (hneg _).mpr hq⟩
    have hb : ‖physicalSpatialProjection d y‖ ≤ 28 := by
      have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ (physicalSpatialProjection d y)
        ha ht (hq.le.trans (by norm_num))
      linarith
    constructor
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxLower, physicalOptionCoordinates_slot, hj, ite_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.zero_apply] using hX.1 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).1
        simpa [physicalBoxLower, physicalOptionCoordinates_slot, hj] using
          (show (-29 : ℝ) ≤ euclideanCoordinates c y j by linarith)
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hj, ite_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.one_apply] using hX.2 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).2
        simpa [physicalBoxUpper, physicalOptionCoordinates_slot, hj] using
          (show euclideanCoordinates c y j ≤ (29 : ℝ) by linarith)
  · rintro ⟨hbox, hr⟩
    refine ⟨⟨?_, ?_⟩, (hneg _).mp hr⟩
    · intro i
      have h := hbox.1 (c (i, 0))
      simpa [physicalBoxLower, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h
    · intro i
      have h := hbox.2 (c (i, 0))
      simpa [physicalBoxUpper, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h
theorem exists_physical_spatial_defining (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4) :
    ∃ R : (Option (Fin d) → ℂ) → ℝ,
      ContDiff ℝ 3 R ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q = 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q = 0) ∧
      (∀ q, R q ≤ 0 → ‖q‖ ≤ 28) ∧
      (∀ y, R (physicalSpatialProjection d y) = 0 →
        fderiv ℝ (fun v => R (physicalSpatialProjection d v)) y ≠ 0) := by
  obtain ⟨C, hC, hgeom⟩ := exists_physical_bounded_extensions d
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hbound⟩ := hgeom a τ ha ht ht'
  refine ⟨R, hR, hneg, ?_, fun q hq => (hbound q hq).2.2.2, ?_⟩
  · intro q
    constructor
    · intro hq
      have hq' := (hnonpos q).mp hq.le
      exact (heq q hq').1.eq_of_nhds.symm.trans hq
    · intro hq
      exact (heq q hq.le).1.eq_of_nhds.trans hq
  · intro y hy hz
    let q := physicalSpatialProjection d y
    have htrans := (hbound q hy.le).1
    have hd : fderiv ℝ (fun v => R (physicalSpatialProjection d v)) y =
        (fderiv ℝ R q).comp (physicalSpatialProjection d) :=
      (((hR.differentiable (by norm_num) q).hasFDerivAt).comp y
        (physicalSpatialProjection d).hasFDerivAt).fderiv
    have h := congrArg
      (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] ℝ =>
        L (physicalSpatialEmbedding d 0 (V q))) (hd.symm.trans hz)
    simp only [ContinuousLinearMap.comp_apply, physicalSpatialProjection_embedding,
      zero_apply] at h
    change 1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 at htrans
    change R q = 0 at hy
    rw [h, hy] at htrans
    norm_num at htrans
theorem physical_cell_compatible_faces {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (R : (Option (Fin d) → ℂ) → ℝ)
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28)
    (F : (Fin (d + 1) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ)
    (hperiod : ∀ p j x, F p (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) = F p x) :
    CompatibleCellFaces c (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c))
      (fun x => R (physicalSpatialProjection d x)) F := by
  intro i y hy
  let e := euclideanCoordinates c
  let cp := physicalOptionCoordinates c
  by_cases hi : (c.symm i).2 = 0
  · apply Or.inl
    constructor
    · simp only [← complexSpatialProjection_euclidean c, ContinuousLinearEquiv.apply_symm_apply]
      apply congrArg R
      simpa only [Fin.update_insertNth] using
        complexSpatialProjection_update_real cp
          (i.insertNth (physicalBoxLower cp i) y) i (physicalBoxUpper cp i) hi
    · have hdiff : physicalBoxUpper cp i - physicalBoxLower cp i = 1 := by
        simp [cp, physicalBoxUpper, physicalBoxLower, physicalOptionCoordinates_slot, hi]
      have hci : c.symm i = ((c.symm i).1, 0) := Prod.ext rfl hi
      rw [insertNth_eq_add_single, hdiff, map_add, euclideanCoordinates_symm_single, hci]
      exact hperiod _ _ _
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm cp
        (i.insertNth (physicalBoxUpper cp i) y) i hi
      have hp := complexSpatialProjection_euclidean c
        (e.symm (i.insertNth (physicalBoxUpper cp i) y))
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hp
      rw [hp] at hc
      simp only [Fin.insertNth_apply_same, cp, physicalBoxUpper,
        physicalOptionCoordinates_slot, hi, ite_false, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hi, ite_false] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm cp
        (i.insertNth (physicalBoxLower cp i) y) i hi
      have hp := complexSpatialProjection_euclidean c
        (e.symm (i.insertNth (physicalBoxLower cp i) y))
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hp
      rw [hp] at hc
      simp only [Fin.insertNth_apply_same, cp, physicalBoxLower,
        physicalOptionCoordinates_slot, hi, ite_false, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, physicalOptionCoordinates_slot, hi, ite_false] at hb
      linarith
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ParameterExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter
open scoped Topology
theorem exists_active_sublevel_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    (hcover : ∀ x ∈ S, r x ≤ 0 → x ∈ K) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x ∈ S, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x ∈ S, R x < 0 ↔ r x < 0) ∧
      (∀ x ∈ S, R x ≤ 0 ↔ r x ≤ 0) ∧
      (∀ x, 0 < r x → 0 < R x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R :=
    (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : x ∈ S) (hrx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hcover x hx hrx)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_, hpos⟩
  · intro x hx
    by_cases hrx : r x ≤ 0
    · rw [(hsame x hx hrx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hrx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hrx).le)
  · intro x hx
    by_cases hrx : r x ≤ 0
    · rw [(hsame x hx hrx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hrx))) hrx
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.JointExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter OAI.Analysis.Calculus.Current
open scoped Topology ContDiff
theorem contDiff_physicalEmbedding_joint (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
  apply ContDiff.add ((OAI.Analysis.Calculus.Current.physicalLift d).contDiff.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => (Real.sqrt 2)⁻¹ • p.1)
    exact contDiff_fst.const_smul _
  | some b =>
    cases b with
    | none =>
      change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => -(Real.sqrt 2)⁻¹ • p.1)
      exact contDiff_fst.const_smul _
    | some i => exact contDiff_const
public def physicalJointSublevel {d : ℕ} (a : ℝ) (T : Set ℂ) :
    Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2 ≤ 0}
theorem isCompact_physicalJointSublevel {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    IsCompact (physicalJointSublevel (d := d) a T) := by
  let f : (ℂ × (Option (Fin d) → ℂ)) → (ℂ × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    exact (continuousAt_fst.prodMk
      (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a p.1 p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = physicalJointSublevel a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a q.1 q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a q.1 '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [physicalFiberInverse_image_closed_ball a q.1 ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [physicalFiberInverse_image_closed_ball a p.1 ha (ht p.1 hp)]
        exact hq
      obtain ⟨u, hu, he⟩ := hm
      exact ⟨(p.1, u), ⟨hp, hu⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf
public def physicalJointRegularDomain (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2 none ≠ 0}
theorem isOpen_physicalJointRegularDomain (d : ℕ) :
    IsOpen (physicalJointRegularDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp (contDiff_physicalEmbedding_joint d 0).continuous)
theorem contDiffOn_physicalJointDefining (d : ℕ) (a : ℝ) :
    ContDiffOn ℝ 3
      (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)
      (physicalJointRegularDomain d) := by
  intro p hp
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hp).of_le (by norm_num)).comp p
    (contDiff_physicalEmbedding_joint d 3).contDiffAt).contDiffWithinAt
theorem physicalJointDefining_regular_boundary {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q = 0) :
    fderiv ℝ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2) (τ, q) ≠ 0 := by
  have hd := (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hY).of_le (by norm_num) :
      ContDiffAt ℝ 1 (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)).comp (τ, q)
        (contDiff_physicalEmbedding_joint d 1).contDiffAt).differentiableAt (by norm_num)
  have hi : HasFDerivAt (fun p : Option (Fin d) → ℂ => (τ, p))
      ((0 : (Option (Fin d) → ℂ) →L[ℝ] ℂ).prod
        (ContinuousLinearMap.id ℝ (Option (Fin d) → ℂ))) q :=
    (hasFDerivAt_const τ q).prodMk (hasFDerivAt_id q)
  have hcomp := hd.hasFDerivAt.comp q hi
  intro hz
  apply OAI.Analysis.Calculus.Current.physicalFiberDefining_regular_boundary a τ q hY hr
  have heq : fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q =
      (fderiv ℝ (fun p : ℂ × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2) (τ, q)).comp
        ((0 : (Option (Fin d) → ℂ) →L[ℝ] ℂ).prod
          (ContinuousLinearMap.id ℝ (Option (Fin d) → ℂ))) := hcomp.fderiv
  simpa only [hz, ContinuousLinearMap.zero_comp] using heq
theorem exists_physical_joint_extension {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    ∃ R : (ℂ × (Option (Fin d) → ℂ)) → ℝ, ContDiff ℝ 3 R ∧
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  have hKU : physicalJointSublevel (d := d) a T ⊆ physicalJointRegularDomain d := by
    intro p hp
    exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a p.1 ha (ht p.1 hp.1)
      (hp.2.trans (by norm_num))).1
  obtain ⟨R, hR, hg, hn, hnn, _⟩ := exists_active_sublevel_extension
    (S := {p : ℂ × (Option (Fin d) → ℂ) | p.1 ∈ T})
    (isCompact_physicalJointSublevel a ha hT ht)
    (isOpen_physicalJointRegularDomain d) hKU (contDiffOn_physicalJointDefining d a)
    (fun p hp hq => ⟨hp, hq⟩)
  exact ⟨R, hR, fun τ hτ q hq => hg (τ, q) hτ hq,
    fun τ hτ q => hn (τ, q) hτ, fun τ hτ q => hnn (τ, q) hτ⟩
theorem exists_physical_joint_regular_extension {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    ∃ R : (ℂ × (Option (Fin d) → ℂ)) → ℝ, ContDiff ℝ 3 R ∧
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) = 0 → fderiv ℝ R (τ, q) ≠ 0) := by
  obtain ⟨R, hR, hg, hn, hnn⟩ := exists_physical_joint_extension (d := d) a ha hT ht
  refine ⟨R, hR, hg, hn, hnn, ?_⟩
  intro τ hτ q hq
  have hraw := (hnn τ hτ q).mp hq.le
  have heq := hg τ hτ q hraw
  rw [heq.fderiv_eq]
  exact physicalJointDefining_regular_boundary a τ q
    (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha (ht τ hτ)
      (hraw.trans (by norm_num))).1 (heq.eq_of_nhds.symm.trans hq)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.FullProjection ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology
public def fullPhysicalProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (ℂ × (Option (Fin d) → ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj ((0 : Fin (d + 2)), (1 : Fin 3))) +
    Complex.I • Complex.ofRealCLM.comp
      (EuclideanSpace.proj ((0 : Fin (d + 2)), (2 : Fin 3)))).prod
  (ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (1 : Fin 3))) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (2 : Fin 3))))
theorem fullPhysicalProjection_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y) =
      (energyComplexTime z, physicalSpatialProjection d y) := by
  apply Prod.ext
  · change ((fiberEmbedding (d + 1) 3 z y (0, 1) : ℂ) +
        Complex.I * (fiberEmbedding (d + 1) 3 z y (0, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      energyComplexTime]
  · ext i
    change ((fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      physicalSpatialProjection_apply]
theorem fullPhysicalProjection_eq (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    fullPhysicalProjection d x =
      (energyComplexTime (timeSpaceEquiv (d + 1) 3 x).1,
        physicalSpatialProjection d (timeSpaceEquiv (d + 1) 3 x).2) := by
  have h := fullPhysicalProjection_fiber d (timeSpaceEquiv (d + 1) 3 x).1
    (timeSpaceEquiv (d + 1) 3 x).2
  simpa only [← timeSpaceEquiv_symm_apply, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h
theorem fullPhysicalProjection_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalProjection d x).1 = energyComplexTime (timeProjection (d + 1) 3 x) := by
  rw [fullPhysicalProjection_eq, timeSpaceEquiv_fst]
theorem fullPhysicalProjection_real_translation (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : Fin (d + 2)) :
    fullPhysicalProjection d (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (i, 0)) = fullPhysicalProjection d x := by
  rw [map_add]
  have hz : fullPhysicalProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, 0)) = 0 := by
    apply Prod.ext
    · simp [fullPhysicalProjection, OAI.Analysis.PDE.Dirichlet.coordinateVector]
    · ext j
      simp [fullPhysicalProjection, OAI.Analysis.PDE.Dirichlet.coordinateVector]
  rw [hz, add_zero]
theorem fullPhysicalProjection_surjective (d : ℕ) :
    Function.Surjective (fullPhysicalProjection d) := by
  rintro ⟨τ, q⟩
  let z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 := WithLp.toLp 2 (fun p => ![(0 : ℝ), τ.re, τ.im] p.2)
  refine ⟨fiberEmbedding (d + 1) 3 z (physicalSpatialEmbedding d 0 q), ?_⟩
  rw [fullPhysicalProjection_fiber, physicalSpatialProjection_embedding]
  apply Prod.ext
  · change (τ.re : ℂ) + Complex.I * (τ.im : ℂ) = τ
    apply Complex.ext <;> simp
  · rfl
theorem fderiv_comp_surjective_ne_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Surjective L) {f : F → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (L x)) (hne : fderiv ℝ f (L x) ≠ 0) :
    fderiv ℝ (fun y => f (L y)) x ≠ 0 := by
  intro hz
  apply hne
  ext v
  obtain ⟨w, rfl⟩ := hL v
  have h := congrArg (fun D : E →L[ℝ] ℝ => D w)
    ((hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv.symm.trans hz)
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h
theorem fullPhysical_extension_regular {d : ℕ}
    {R : (ℂ × (Option (Fin d) → ℂ)) → ℝ} (hR : ContDiff ℝ 1 R)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hne : fderiv ℝ R (fullPhysicalProjection d x) ≠ 0) :
    fderiv ℝ (fun y => R (fullPhysicalProjection d y)) x ≠ 0 :=
  fderiv_comp_surjective_ne_zero (fullPhysicalProjection d)
    (fullPhysicalProjection_surjective d) (hR.differentiable (by norm_num) _) hne
theorem time_test_eventually_zero_of_notMem {d : ℕ}
    {T : Set ℂ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hs : energyComplexTime '' tsupport η ⊆ T)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : (fullPhysicalProjection d x).1 ∉ T) :
    (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  have ht : timeProjection (d + 1) 3 x ∉ tsupport η := by
    intro h
    apply hx
    rw [fullPhysicalProjection_fst]
    exact hs (mem_image_of_mem energyComplexTime h)
  have hzero : η =ᶠ[𝓝 (timeProjection (d + 1) 3 x)] (fun _ => 0) := by
    have hU : IsOpen ((tsupport η)ᶜ) := isClosed_closure.isOpen_compl
    filter_upwards [hU.mem_nhds ht] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hzero.comp_tendsto ((timeProjection (d + 1) 3).continuous.tendsto x)
theorem fullPhysical_extension_regular_or_test_zero {d : ℕ}
    {R : (ℂ × (Option (Fin d) → ℂ)) → ℝ} (hR : ContDiff ℝ 1 R)
    {T : Set ℂ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hs : energyComplexTime '' tsupport η ⊆ T)
    (hreg : ∀ τ ∈ T, ∀ q, R (τ, q) = 0 → fderiv ℝ R (τ, q) ≠ 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : R (fullPhysicalProjection d x) = 0) :
    fderiv ℝ (fun y => R (fullPhysicalProjection d y)) x ≠ 0 ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases ht : (fullPhysicalProjection d x).1 ∈ T
  · exact Or.inl (fullPhysical_extension_regular hR
      (hreg _ ht (fullPhysicalProjection d x).2 hx))
  · exact Or.inr (time_test_eventually_zero_of_notMem hs ht)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
@[simp] theorem nullIndexEquiv_symm_none (d : ℕ) :
    (nullIndexEquiv d).symm none = 0 :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_zero d).symm
@[simp] theorem nullIndexEquiv_symm_some_none (d : ℕ) :
    (nullIndexEquiv d).symm (some none) = 1 :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_one d).symm
@[simp] theorem nullIndexEquiv_symm_some_some (d : ℕ) (i : Fin d) :
    (nullIndexEquiv d).symm (some (some i)) = i.succ.succ :=
  (nullIndexEquiv d).symm_apply_eq.mpr (nullIndexEquiv_transverse d i).symm
theorem physicalToNullCurrentPoint_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalToNullCurrentPoint d x).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)).2 i = _
  rw [nullCoordinateProjection_imaginary]
  cases i with
  | none =>
    simp only [nullIndexEquiv_symm_none, nullRotation_action_time]
    apply Complex.ext <;>
      simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
        Complex.real_smul, div_eq_mul_inv] <;> ring
  | some i =>
    cases i with
    | none =>
      simp only [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
      apply Complex.ext <;>
        simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
          Complex.real_smul, div_eq_mul_inv] <;> ring
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse,
        OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection]
theorem imaginaryTime_physicalToNullCurrentPoint (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.Calculus.Current.imaginaryTime (physicalToNullCurrentPoint d x).2 = (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Matrix ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
public def physicalMatrix {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)
theorem physicalMatrix_eq {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix M = matrixConjugationCLM (nullRotation d) (nullMatrixReindex d M) := rfl
theorem physicalMatrix_mul {d : ℕ} (M N : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix M * physicalMatrix N = physicalMatrix (M * N) := by
  have hR := realLift_orthogonal (nullRotation_orthogonal d)
  unfold physicalMatrix
  calc
    _ = (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
        (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) * (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ) *
        N.submatrix (nullIndexEquiv d) (nullIndexEquiv d) * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) := by
      simp only [Matrix.mul_assoc]
    _ = (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *
        (M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
          N.submatrix (nullIndexEquiv d) (nullIndexEquiv d)) * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) := by
      rw [hR, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.submatrix_mul_equiv]
@[simp] theorem physicalMatrix_zero (d : ℕ) :
    physicalMatrix (0 : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) = 0 := by
  simp [physicalMatrix]
theorem physicalMatrix_mul_zero {d : ℕ} {M N : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)}
    (hMN : M * N = 0) : physicalMatrix M * physicalMatrix N = 0 := by
  rw [physicalMatrix_mul, hMN, physicalMatrix_zero]
theorem physicalPacketCurrent_eq_physicalMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalPacketCurrent h a κ cR cI v x =
      physicalMatrix (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) := rfl
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Background ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ContDiff
public def physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  ‖OAI.Analysis.Calculus.Current.phi (physicalToNullCurrentPoint d x).2‖ ^ 2
theorem physicalBackground_hessian (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.backgroundHessian (physicalToNullCurrentPoint d x).2) := by
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => ‖OAI.Analysis.Calculus.Current.phi z‖ ^ 2) {z | z none ≠ 0} := by
    intro z hz
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real z hz).norm_sq ℂ).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx
theorem physicalBackground_mul_current_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *
      physicalPacketCurrent h a κ cR cI v x = 0 := by
  rw [physicalBackground_hessian d x hx, physicalPacketCurrent_eq_physicalMatrix]
  apply physicalMatrix_mul_zero
  exact OAI.Analysis.Calculus.Current.regularizedCurrent_background_mul _ _ h a κ cR cI v
    (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2 ha hx
    (OAI.Analysis.Calculus.Current.integrable_sourceWave_translates h hh κ cR cI v _ _ hx)
theorem physicalCurrent_background_pairing_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.LinearAlgebra.Moore.realTrace (physicalPacketCurrent h a κ cR cI v x *
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x) = 0 := by
  rw [OAI.LinearAlgebra.Moore.realTrace_mul_comm, physicalBackground_mul_current_zero h a hh ha κ cR cI v x hx]
  simp [OAI.LinearAlgebra.Moore.realTrace]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.RankOne ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix
public def physicalVector {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) : Fin (d + 2) → Quaternion ℝ :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ (v ∘ nullIndexEquiv d)
theorem physicalMatrix_smul {d : ℕ} (c : ℝ) (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix (c • M) = c • physicalMatrix M := by
  simp [physicalMatrix, Matrix.submatrix_smul]
theorem physicalMatrix_outer {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix (OAI.Analysis.Calculus.Quaternion.outer v) = OAI.Analysis.Calculus.Quaternion.outer (physicalVector v) := by
  change (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * OAI.Analysis.Calculus.Quaternion.outer (v ∘ nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) = _
  simpa only [Matrix.conjTranspose_conjTranspose, physicalVector] using!
    OAI.LinearAlgebra.Moore.outer_congruence (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ (v ∘ nullIndexEquiv d)
theorem physicalBackground_hessian_rank_one (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (physicalVector (fun b =>
        OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.phaseRow (OAI.Analysis.Calculus.Current.ratio (physicalToNullCurrentPoint d x).2) b)))) := by
  rw [physicalBackground_hessian d x hx, OAI.Analysis.Calculus.Current.backgroundHessian_formula _ hx,
    physicalMatrix_smul, physicalMatrix_outer]
theorem physicalBackground_mooreDet_zero (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x) = 0 := by
  rw [physicalBackground_hessian_rank_one d x hx, OAI.LinearAlgebra.Moore.mooreDet_smul, OAI.LinearAlgebra.Moore.mooreDet_outer_zero]
  simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Vector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
@[simp] theorem physicalVector_zero (d : ℕ) :
    physicalVector (0 : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) = 0 := by
  simp [physicalVector]
theorem physicalVector_injective (d : ℕ) :
    Function.Injective (physicalVector : (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) → _) := by
  intro v w h
  have hh := congrArg (fun y => OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) *ᵥ y) h
  simp only [physicalVector, Matrix.mulVec_mulVec,
    realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec] at hh
  funext i
  have hi := congrFun hh ((nullIndexEquiv d).symm i)
  simpa using hi
theorem physicalMatrix_mulVec {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ))
    (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix M *ᵥ physicalVector v = physicalVector (M *ᵥ v) := by
  unfold physicalMatrix physicalVector
  have hc (u : Fin (d + 2) → Quaternion ℝ) :
      OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) *ᵥ ((OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [hc, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]
theorem physicalVector_dot {d : ℕ} (v w : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    star (physicalVector v) ⬝ᵥ physicalVector w = star v ⬝ᵥ w := by
  unfold physicalVector
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec]
  exact (nullIndexEquiv d).sum_comp (fun i => star (v i) * w i)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NullGradient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix
theorem quaternionGradient_slot_comp {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hf : DifferentiableAt ℝ f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ *ᵥ OAI.Analysis.PDE.Dirichlet.quaternionGradient e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) := by
  have hd := (hf.hasFDerivAt.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd,
    ContinuousLinearMap.comp_apply, slot_action_coordinateVector, map_sum, map_smul,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply]
  simp only [smul_eq_mul, Finset.sum_smul,
    Quaternion.star_smul, star_one, smul_mul_assoc, one_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
theorem quaternionGradient_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hf : DifferentiableAt ℝ f (nullImaginaryProjection d x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      OAI.Analysis.Calculus.Quaternion.imaginaryGradient f (nullImaginaryProjection d x) ∘ nullIndexEquiv d := by
  have hd := (hf.hasFDerivAt.comp x (nullImaginaryProjection d).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd,
    ContinuousLinearMap.comp_apply, nullImaginaryProjection_coordinateVector,
    Function.comp_apply, OAI.Analysis.Calculus.Quaternion.imaginaryGradient]
theorem quaternionGradient_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hf : DifferentiableAt ℝ f (physicalToNullCurrentPoint d x).2) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      physicalVector (OAI.Analysis.Calculus.Quaternion.imaginaryGradient f (physicalToNullCurrentPoint d x).2) := by
  change OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  have hf' : DifferentiableAt ℝ f
      (nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) := hf
  have hc : DifferentiableAt ℝ (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x) :=
    hf'.comp _ (nullImaginaryProjection d).differentiableAt
  rw [quaternionGradient_slot_comp OAI.Analysis.Calculus.Quaternion.threeSlots _ _ hc,
    quaternionGradient_nullImaginary _ hf']
  rfl
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.BoundaryTransfer ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology Matrix.Norms.Elementwise
public def physicalFullDefining (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (fullPhysicalProjection d x).1 (fullPhysicalProjection d x).2
theorem quaternionGradient_congr_nhds {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : f =ᶠ[𝓝 x] g) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e f x = OAI.Analysis.PDE.Dirichlet.quaternionGradient e g x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionGradient
  rw [realGradient_congr_nhds h]
theorem physical_extension_boundary_germ {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0) :
    (fun y => R (fullPhysicalProjection d y)) =ᶠ[𝓝 x] physicalFullDefining d a := by
  have hraw := (hnonpos _ hxT _).mp hx.le
  exact (heq _ hxT _ hraw).comp_tendsto ((fullPhysicalProjection d).continuous.tendsto x)
theorem physical_extension_local_boundary_data {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (hT : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4)
    (e : Fin 3 → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (ε G : ℝ)
    (hdata : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0) :
    ∀ᶠ y in 𝓝 x, R (fullPhysicalProjection d y) = 0 → u y = 0 ∧
      ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun z => R (fullPhysicalProjection d z)) y) ᵥ* A y‖ ≤ ε ∧
      ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G := by
  have hg := physical_extension_boundary_germ a R heq hnonpos hxT hx
  have hg' := eventually_eventually_nhds.mpr hg
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (fullPhysicalProjection d).continuous).norm
  have hann : ∀ᶠ y in 𝓝 x,
      a < ‖(fullPhysicalProjection d y).1‖ ∧ ‖(fullPhysicalProjection d y).1‖ < 4 :=
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).mem_nhds (hT _ hxT)
  filter_upwards [hg', hann] with y hy hya hyr
  change (fun z => R (fullPhysicalProjection d z)) =ᶠ[𝓝 y] physicalFullDefining d a at hy
  have hd := hdata y hya (hy.eq_of_nhds.symm.trans hyr)
  rw [quaternionGradient_congr_nhds e hy]
  exact hd
theorem physical_extension_common_kernel {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (e : Fin 3 → Quaternion ℝ) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0)
    (hker : ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (physicalFullDefining d a) x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ⬝ᵥ w = 0) :
    ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => R (fullPhysicalProjection d y)) x *ᵥ w = 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun y => R (fullPhysicalProjection d y)) x) ⬝ᵥ w = 0 := by
  have hg := physical_extension_boundary_germ a R heq hnonpos hxT hx
  rw [quaternionHessian_congr_nhds e hg, quaternionGradient_congr_nhds e hg]
  exact hker
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Geometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix
theorem physicalFullDefining_eq_null (d : ℕ) (a : ℝ) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a =
      fun x => OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 := by
  funext x
  rw [physicalToNullCurrentPoint_imaginary]
  rfl
theorem physicalFullDefining_hessian (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.fiberHessian (1 / 10) a (physicalToNullCurrentPoint d x).2) := by
  rw [physicalFullDefining_eq_null]
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a) {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} := by
    intro z hz
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a z hz).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx
theorem physicalFullDefining_gradient (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x =
      physicalVector (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) := by
  rw [physicalFullDefining_eq_null]
  exact quaternionGradient_physical_null x
    ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hx).differentiableAt (by norm_num))
theorem physicalFullDefining_common_kernel (d : ℕ) (a : ℝ) (ha : a ≠ 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
  let z := (physicalToNullCurrentPoint d x).2
  let v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ := fun b => OAI.Analysis.Calculus.Current.complexK (OAI.Analysis.Calculus.Current.fiberKernelVector z b)
  have hv : v ≠ 0 := by
    intro he
    have hn := congrFun he none
    norm_num [v, OAI.Analysis.Calculus.Current.fiberKernelVector, OAI.Analysis.Calculus.Current.complexK] at hn
    have hr := congrArg (fun q : Quaternion ℝ => q.re) hn
    norm_num at hr
  have hH : OAI.Analysis.Calculus.Current.fiberHessian (1 / 10) a z *ᵥ v = 0 := OAI.Analysis.Calculus.Current.fiberHessian_kernel _ _ _ hx
  refine ⟨physicalVector v, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hv ((physicalVector_injective d) (he.trans (physicalVector_zero d).symm))
  · rw [physicalFullDefining_hessian d a x hx, physicalMatrix_mulVec, hH, physicalVector_zero]
  · rw [physicalBackground_hessian d x hx, physicalMatrix_mulVec,
      OAI.Analysis.Calculus.Current.fiberHessian_kernel_background (1 / 10) a z v ha hx hH, physicalVector_zero]
  · rw [physicalFullDefining_gradient d a x hx, physicalVector_dot]
    exact OAI.Analysis.Calculus.Current.fiberHessian_kernel_orthogonal_gradient (1 / 10) a z hx v hH
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Positivity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
theorem nullMatrixReindex_isHermitian {d : ℕ}
    {M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} (hM : Matrix.IsHermitian M) :
    Matrix.IsHermitian (nullMatrixReindex d M) :=
  hM.submatrix (nullIndexEquiv d)
theorem nullMatrixReindex_posSemidef {d : ℕ}
    {M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} (hM : (OAI.LinearAlgebra.Moore.complexify M).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (nullMatrixReindex d M)).PosSemidef :=
  hM.submatrix (fun p : Fin (d + 2) × Fin 2 => (nullIndexEquiv d p.1, p.2))
theorem matrixConjugationCLM_isHermitian {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hM : Matrix.IsHermitian M) :
    Matrix.IsHermitian (matrixConjugationCLM R M) :=
  Matrix.isHermitian_conjTranspose_mul_mul (OAI.Analysis.PDE.Dirichlet.realLift R) hM
theorem matrixConjugationCLM_posSemidef {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hM : (OAI.LinearAlgebra.Moore.complexify M).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (matrixConjugationCLM R M)).PosSemidef := by
  change (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R)).PosSemidef
  rw [OAI.LinearAlgebra.Moore.complexify_mul, OAI.LinearAlgebra.Moore.complexify_mul, OAI.LinearAlgebra.Moore.complexify_star]
  exact hM.conjTranspose_mul_mul_same _
theorem physicalPacketCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    Matrix.IsHermitian (physicalPacketCurrent h a κ cR cI v x) := by
  apply matrixConjugationCLM_isHermitian
  apply nullMatrixReindex_isHermitian
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_isHermitian h a hh κ cR cI v _ _ hx
theorem physicalPacketCurrent_posSemidef {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (physicalPacketCurrent h a κ cR cI v x)).PosSemidef := by
  apply matrixConjugationCLM_posSemidef
  apply nullMatrixReindex_posSemidef
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_posSemidef h a hh κ cR cI v _ _ hx
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise
private theorem fin_cases_one_Flux {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl
theorem nullRotation_column_abs_le (d : ℕ) (i : Fin (d + 2)) :
    ∑ j, |nullRotation d j i| ≤ 2 := by
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hq := inv_le_one_of_one_le₀ hs
  have hq0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  all_goals simp [nullRotation, Fin.sum_univ_succ, fin_cases_one_Flux, abs_of_nonneg hq0, apply_ite]
  all_goals linarith
theorem norm_physicalVector_le {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    ‖physicalVector v‖ ≤ 2 * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, star (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) j i) * v (nullIndexEquiv d j)‖ ≤ _
  calc
    _ ≤ ∑ j, ‖star (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) j i) * v (nullIndexEquiv d j)‖ := norm_sum_le _ _
    _ = ∑ j, |nullRotation d j i| * ‖v (nullIndexEquiv d j)‖ := by
      simp [OAI.Analysis.PDE.Dirichlet.realLift_apply, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |nullRotation d j i| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (abs_nonneg _)
    _ = (∑ j, |nullRotation d j i|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right (nullRotation_column_abs_le d i) (norm_nonneg _)
theorem physicalMatrix_normal_row_bound {d : ℕ}
    {M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)} (hM : M.IsHermitian)
    (g : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    ‖star (physicalVector g) ᵥ* physicalMatrix M‖ ≤ 2 * ‖star g ᵥ* M‖ := by
  have hP : (physicalMatrix M).IsHermitian :=
    matrixConjugationCLM_isHermitian _ (nullMatrixReindex_isHermitian hM)
  rw [← hP, ← Matrix.star_mulVec, norm_star, physicalMatrix_mulVec]
  have h := norm_physicalVector_le (M *ᵥ g)
  rwa [← norm_star (M *ᵥ g), Matrix.star_mulVec, hM] at h
theorem physicalPacketCurrent_normal_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
      physicalPacketCurrent h a κ cR cI v x‖ ≤
        2 * ‖star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) ᵥ*
          OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
            (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2‖ := by
  rw [physicalFullDefining_gradient d a x hx, physicalPacketCurrent_eq_physicalMatrix]
  exact physicalMatrix_normal_row_bound
    (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_isHermitian h a hh κ cR cI v _ _ hx) _
theorem physicalPacketCurrent_lateral_power_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k b M : ℝ) (hh : 0 < h) (hha : h ≤ a)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hay : a ≤ ‖(physicalToNullCurrentPoint d x).2 none‖)
    (hR : ∀ j, κ j / ‖(physicalToNullCurrentPoint d x).2 none‖ ≤ R)
    (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖(physicalToNullCurrentPoint d x).2 none‖ / 3200) :
    ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
      physicalPacketCurrent h a κ cR cI v x‖ ≤
        (40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1) := by
  have hY : (physicalToNullCurrentPoint d x).2 none ≠ 0 :=
    norm_pos_iff.mp ((hh.trans_le hha).trans_le hay)
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 = 0 :=
    (congrFun (physicalFullDefining_eq_null d a) x).symm.trans hr
  have hb := OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_lateral_power_flux_bound h a R C k b M hh hha hR0 hC0
    κ cR cI v hκ hk (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2
    hay hR hC hv hr' hpoly hlog
  calc
    _ ≤ 2 * ‖star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) ᵥ*
        OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
          (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2‖ :=
      physicalPacketCurrent_normal_flux_bound h a hh κ cR cI v x hY
    _ ≤ 2 * ((20 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Time ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
private theorem fin_cases_one_Time {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl
theorem nullRotation_time_entry {d : ℕ} (M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    (matrixConjugationCLM (nullRotation d) (nullMatrixReindex d M) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent M := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let N : Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) := nullMatrixReindex d M
  change (((OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * N * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)) 0 0).re = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [
    nullRotation, Fin.sum_univ_succ, OAI.Analysis.PDE.Dirichlet.realLift_apply,
    N, nullMatrixReindex_apply, OAI.Analysis.Calculus.Current.timeComponent]
  simp only [← mul_assoc, ← pow_two, hs]
  ring
theorem physicalPacketCurrent_time_entry {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalPacketCurrent h a κ cR cI v x 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) :=
  nullRotation_time_entry _
theorem physicalPacketCurrent_time_pos {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 ≤ 0) :
    0 < (physicalPacketCurrent h a κ cR cI v x 0 0).re := by
  rw [physicalPacketCurrent_time_entry]
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_time_pos h a hh ha κ cR cI v _ _ hx hr
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeCurrent ===
section
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  rotatedCurrent (nullRotation d) (nullIndexedCurrent
    (fun q => latticeRegularizedCurrent R h a κ cR cI v q.1 q.2))
theorem physicalLatticeCurrent_eq_physicalMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v x = physicalMatrix
      (latticeRegularizedCurrent R h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) := rfl
theorem contDiffAt_physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (physicalLatticeCurrent R h a κ cR cI v) x := by
  apply contDiffAt_rotatedCurrent
  apply contDiffAt_nullIndexedCurrent
  exact latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx
theorem physicalLatticeCurrent_strongDivergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (physicalLatticeCurrent R h a κ cR cI v) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have hA : ContDiffAt ℝ ∞ (fun q : OAI.Analysis.Calculus.Current.CurrentSpace d =>
      (latticeRegularizedCurrent R h a κ cR cI v q.1 q.2 : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
      (physicalToNullCurrentPoint d x) :=
    latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx
  apply rotatedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (nullRotation_orthogonal d)
    ((contDiffAt_nullIndexedCurrent hA).differentiableAt (by simp))
  intro j
  apply nullIndexedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (hA.differentiableAt (by simp))
  intro k
  exact latticeRegularizedCurrent_divergence_zero R h a hh κ cR cI v _ hx k
theorem physicalLatticeCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    Matrix.IsHermitian (physicalLatticeCurrent R h a κ cR cI v x) := by
  apply matrixConjugationCLM_isHermitian
  apply nullMatrixReindex_isHermitian
  exact latticeRegularizedCurrent_isHermitian R h a hh κ cR cI v _ _ hx
theorem physicalLatticeCurrent_posSemidef {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (physicalLatticeCurrent R h a κ cR cI v x)).PosSemidef := by
  apply matrixConjugationCLM_posSemidef
  apply nullMatrixReindex_posSemidef
  exact latticeRegularizedCurrent_posSemidef R h a hh κ cR cI v _ _ hx
theorem physicalLatticeCurrent_time_entry {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalLatticeCurrent R h a κ cR cI v x 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) :=
  nullRotation_time_entry _
theorem physicalLatticeCurrent_time_pos {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 ≤ 0) :
    0 < (physicalLatticeCurrent R h a κ cR cI v x 0 0).re := by
  rw [physicalLatticeCurrent_time_entry]
  exact latticeRegularizedCurrent_time_pos R h a hh ha κ cR cI v _ _ hx hr
theorem physicalBackground_mul_latticeCurrent_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *
      physicalLatticeCurrent R h a κ cR cI v x = 0 := by
  rw [physicalBackground_hessian d x hx, physicalLatticeCurrent_eq_physicalMatrix]
  apply physicalMatrix_mul_zero
  exact latticeRegularizedCurrent_background_mul R h a hh ha κ cR cI v _ _ hx
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Periodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
public def physicalSpatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm
    (fun p => if p.2 = 0 then Fin.cases 0 (fun j => -y (finSuccEquiv d j)) p.1 else 0)
@[simp] theorem physicalSpatialTranslate_time {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialTranslate y (0, 0) = 0 := rfl
@[simp] theorem physicalSpatialTranslate_spatial {d : ℕ}
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalSpatialTranslate y (j.succ, 0) = -y (finSuccEquiv d j) := rfl
@[simp] theorem physicalSpatialTranslate_imaginary {d : ℕ}
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    physicalSpatialTranslate y (i, α) = 0 := by
  change (if α = 0 then _ else 0) = 0
  simp [hα]
theorem physicalToNullCurrentPoint_add {d : ℕ} (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalToNullCurrentPoint d (x + y) = physicalToNullCurrentPoint d x +
      physicalToNullCurrentPoint d y := by
  simp only [physicalToNullCurrentPoint, map_add]
theorem physicalToNullCurrentPoint_spatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalToNullCurrentPoint d (physicalSpatialTranslate y) = (nullSpatialShift y, 0) := by
  apply Prod.ext
  · funext i
    change (nullCoordinateProjection d
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (physicalSpatialTranslate y))).1 i = _
    rw [nullCoordinateProjection_real]
    cases i with
    | none =>
      rw [nullIndexEquiv_symm_none, nullRotation_action_time]
      change (0 + -y none) / Real.sqrt 2 = -y none / Real.sqrt 2
      rw [zero_add]
    | some i =>
      cases i with
      | none =>
        rw [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
        change (-y none - 0) / Real.sqrt 2 = -y none / Real.sqrt 2
        rw [sub_zero]
      | some i =>
        rw [nullIndexEquiv_symm_some_some, nullRotation_action_transverse]
        simp [physicalSpatialTranslate, nullSpatialShift]
  · funext i
    change (nullCoordinateProjection d
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (physicalSpatialTranslate y))).2 i = 0
    rw [nullCoordinateProjection_imaginary]
    cases i with
    | none => simp [nullRotation_action_time]
    | some i => cases i <;> simp [nullRotation_action_longitudinal, nullRotation_action_transverse]
theorem physicalLatticeCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hy : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) (nullSpatialShift y) =
      (k : ℝ) * (2 * Real.pi)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v (x + physicalSpatialTranslate y) =
      physicalLatticeCurrent R h a κ cR cI v x := by
  simp only [physicalLatticeCurrent_eq_physicalMatrix, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.fst_add, Prod.snd_add, add_zero]
  rw [latticeRegularizedCurrent_periodic R h a κ cR cI v _ hy]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Frequency ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
public def packetSpatialFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm
    (fun i => Option.casesOn i (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2)
      (fun j => κ * v j))
theorem packetSpatialFrequency_phase {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (nullSpatialShift y) =
      -inner ℝ (packetSpatialFrequency κ v) y := by
  have hi : inner ℝ (packetSpatialFrequency κ v) y =
      y none * (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2) +
        ∑ j, y (some j) * (κ * v j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, y i * packetSpatialFrequency κ v i) = _
    rw [Fintype.sum_option]
    rfl
  rw [hi]
  simp only [OAI.Analysis.Calculus.Current.phaseArgument, OAI.Analysis.Calculus.Current.modeCovector, Fintype.sum_option, nullSpatialShift, OAI.Analysis.Calculus.Current.realPhaseRow]
  have hs : (∑ i, κ * v i * -y (some i)) = -(∑ i, y (some i) * (κ * v i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring
theorem physicalLatticeCurrent_periodic_of_dual_lattice {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (i : Option (Fin d))
    (hfreq : ∀ j, ∃ k : ℤ, inner ℝ (packetSpatialFrequency (κ j) (v j))
      (R (EuclideanSpace.single i 1)) = (k : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v
      (x + physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single i 1))) =
        physicalLatticeCurrent R h a κ cR cI v x := by
  apply physicalLatticeCurrent_periodic
  intro j
  obtain ⟨k, hk⟩ := hfreq j
  refine ⟨-k, ?_⟩
  rw [packetSpatialFrequency_phase, inner_smul_right, hk]
  push_cast
  ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Phase ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public def packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (2 * Real.pi)⁻¹ • packetSpatialFrequency κ v
theorem phaseComplex_eq_exp {d : ℕ} (cR cI : ℝ) (L x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI L x = (cR + cI * Complex.I) *
      Complex.exp ((OAI.Analysis.Calculus.Current.phaseArgument L x : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [OAI.Analysis.Calculus.Current.phaseComplex, OAI.Analysis.Calculus.Current.phaseF, OAI.Analysis.Calculus.Current.phaseG, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
theorem phaseComplex_translate_packet {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) (x - nullSpatialShift y) =
      OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) x * planeWave (packetCycleFrequency κ v) y := by
  have ha : OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (x - nullSpatialShift y) =
      OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) x + inner ℝ y (packetSpatialFrequency κ v) := by
    simp only [OAI.Analysis.Calculus.Current.phaseArgument, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    change OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) x -
      OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (nullSpatialShift y) = _
    rw [packetSpatialFrequency_phase, real_inner_comm]
    unfold OAI.Analysis.Calculus.Current.phaseArgument
    ring
  have hb : 2 * Real.pi * inner ℝ y (packetCycleFrequency κ v) =
      inner ℝ y (packetSpatialFrequency κ v) := by
    rw [packetCycleFrequency, inner_smul_right]
    field_simp
  rw [phaseComplex_eq_exp, ha, Complex.ofReal_add, phaseComplex_eq_exp, planeWave, hb]
  simp only [add_mul, Complex.exp_add]
  ring
theorem scaled_packetCycleFrequency {d : ℕ} (h κ : ℝ) (v : Fin d → ℝ) :
    (2 * Real.pi * h) • packetCycleFrequency κ v = h • packetSpatialFrequency κ v := by
  rw [packetCycleFrequency, smul_smul]
  congr 1
  field_simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FourierPeriodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
theorem planeWave_periodic_integer {d : ℕ} (ξ w : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : ℤ)
    (hw : inner ℝ w ξ = (k : ℝ)) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    planeWave ξ (x + w) = planeWave ξ x := by
  have he : Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I k using 1 ; push_cast ; ring_nf
  unfold planeWave
  rw [inner_add_left, hw, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, he, mul_one]
theorem finiteWave_periodic_integer {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (w : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hw : ∀ i, ∃ k : ℤ, inner ℝ w (ξ i) = (k : ℝ)) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    finiteWave ξ a (x + w) = finiteWave ξ a x := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨k, hk⟩ := hw i
  rw [planeWave_periodic_integer (ξ i) w k hk]
theorem latticeIntegerVector_eq_sum {d : ℕ} (k : Option (Fin d) → ℤ) :
    latticeIntegerVector k = ∑ i, (k i : ℝ) • EuclideanSpace.single i 1 := by
  ext j
  cases j with
  | none => simp [latticeIntegerVector]
  | some j => simp [latticeIntegerVector, Pi.single_apply]
theorem inner_lattice_integer {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ ξ (R (EuclideanSpace.single i 1)) = (m i : ℝ) * (2 * Real.pi) / 100)
    (k : Option (Fin d) → ℤ) :
    inner ℝ ξ ((100 : ℝ) • R (latticeIntegerVector k)) =
      ((∑ i, k i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
  rw [inner_smul_right, latticeIntegerVector_eq_sum, map_sum, inner_sum]
  simp only [map_smul, inner_smul_right, hm]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem packetCycleFrequency_lattice_integer {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ : ℝ) (v : Fin d → ℝ)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ (packetSpatialFrequency κ v) (R (EuclideanSpace.single i 1)) =
      (m i : ℝ) * (2 * Real.pi) / 100)
    (k : Option (Fin d) → ℤ) :
    inner ℝ ((100 : ℝ) • R (latticeIntegerVector k)) (packetCycleFrequency κ v) =
      ((∑ i, k i * m i : ℤ) : ℝ) := by
  rw [packetCycleFrequency, inner_smul_right, real_inner_comm,
    inner_lattice_integer R _ m hm k]
  field_simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianJets ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory FourierTransform Real
open scoped FourierTransform ContDiff
theorem pow_mul_exp_neg_sq_bound (r : ℝ) (n : ℕ) :
    r ^ n * Real.exp (-(r ^ 2)) ≤ 1 + (n.factorial : ℝ) := by
  have hpow : r ^ n ≤ 1 + (r ^ 2) ^ n := by
    have he : (r ^ 2) ^ n = (r ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    rw [he]
    nlinarith [sq_nonneg (r ^ n - 1 / 2)]
  have ht := Real.pow_div_factorial_le_exp (r ^ 2) (sq_nonneg r) n
  have hn : (0 : ℝ) < n.factorial := by positivity
  have ht' : (r ^ 2) ^ n ≤ Real.exp (r ^ 2) * (n.factorial : ℝ) :=
    (div_le_iff₀ hn).mp ht
  have hb := mul_le_mul_of_nonneg_right ht' (Real.exp_nonneg (-(r ^ 2)))
  have hc : Real.exp (r ^ 2) * Real.exp (-(r ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have he : Real.exp (-(r ^ 2)) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg r))
  have ha := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-(r ^ 2)))
  calc
    _ ≤ (1 + (r ^ 2) ^ n) * Real.exp (-(r ^ 2)) := ha
    _ = Real.exp (-(r ^ 2)) + (r ^ 2) ^ n * Real.exp (-(r ^ 2)) := by ring
    _ ≤ 1 + (n.factorial : ℝ) := by
      have hh : (r ^ 2) ^ n * Real.exp (-(r ^ 2)) ≤ (n.factorial : ℝ) := by
        calc
          _ ≤ Real.exp (r ^ 2) * (n.factorial : ℝ) * Real.exp (-(r ^ 2)) := hb
          _ = (n.factorial : ℝ) := by rw [mul_right_comm, hc, one_mul]
      exact add_le_add he hh
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
public def standardGaussian (x : E) : ℂ := Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_standardGaussian (x : E) :
    ‖standardGaussian x‖ = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  simp [standardGaussian, Complex.norm_exp, ← Complex.ofReal_pow]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_standardGaussian : ContDiff ℝ ∞ (standardGaussian : E → ℂ) := by
  unfold standardGaussian
  have hnorm : ContDiff ℝ ∞ (fun x : E => (‖x‖ ^ 2 : ℝ)) := contDiff_norm_sq ℝ
  have h : ContDiff ℝ ∞ (fun x : E => Complex.exp (-(Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (c := -(Real.pi : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp hnorm))
  simpa only [Complex.ofReal_pow] using h
theorem integrable_gaussian_moment (n : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ n * ‖standardGaussian x‖) := by
  have hp : 0 < Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := ((Real.pi - 1 : ℝ) : ℂ)) (by simpa using hp) 0 (0 : E)
  have hg' : Integrable (fun x : E => Real.exp (-(Real.pi - 1) * ‖x‖ ^ 2)) := by
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hg.norm
  apply (hg'.const_mul (1 + (n.factorial : ℝ))).mono'
    ((continuous_norm.pow n).mul contDiff_standardGaussian.continuous.norm).aestronglyMeasurable
  filter_upwards [] with x
  change ‖‖x‖ ^ n * ‖standardGaussian x‖‖ ≤ _
  rw [norm_standardGaussian, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))]
  have he : Real.exp (-Real.pi * ‖x‖ ^ 2) =
      Real.exp (-(‖x‖ ^ 2)) * Real.exp (-(Real.pi - 1) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_sq_bound ‖x‖ n) (Real.exp_nonneg _)
theorem fourier_standardGaussian : 𝓕 (standardGaussian : E → ℂ) = standardGaussian := by
  funext x
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh := fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) x
  change 𝓕 (standardGaussian : E → ℂ) x = _ at hh
  rw [div_self hp, Complex.one_cpow, one_mul] at hh
  have he : -(Real.pi : ℂ) ^ 2 * ‖x‖ ^ 2 / Real.pi = -(Real.pi : ℂ) * ‖x‖ ^ 2 := by
    field_simp
  rw [he] at hh
  exact hh
theorem standardGaussian_bounded_jets (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ x : E,
      ‖iteratedFDeriv ℝ n (standardGaussian : E → ℂ) x‖ ≤ C := by
  let c : ℕ → ℝ := fun n => ∫ y : E,
    ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (standardGaussian : E → ℂ) y n‖
  have hc (n : ℕ) : 0 ≤ c n := integral_nonneg fun _ => norm_nonneg _
  refine ⟨∑ n ∈ Finset.range (N + 1), c n, Finset.sum_nonneg (fun n _ => hc n), ?_⟩
  intro n hn x
  have hd := iteratedFDeriv_fourier (N := (⊤ : ℕ∞))
    (fun n _ => integrable_gaussian_moment (E := E) n)
    contDiff_standardGaussian.continuous.aestronglyMeasurable (n := n) (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))
  rw [fourier_standardGaussian] at hd
  rw [hd]
  have hb : ‖𝓕 (fun y : E => VectorFourier.fourierPowSMulRight (innerSL ℝ)
      (standardGaussian : E → ℂ) y n) x‖ ≤ c n :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  exact hb.trans (Finset.single_le_sum (fun i _ => hc i)
    (Finset.mem_range.mpr (by omega)))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianScaling ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
theorem gaussian_scaled_composition_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E → F, ContDiff ℝ ∞ ψ → ∀ B : ℝ, 1 ≤ B →
      ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N, ∀ x : E,
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => standardGaussian (scale • ψ y)) x‖ ≤
        (n.factorial : ℝ) * C * B ^ n * scale ^ n := by
  obtain ⟨C, hC, hc⟩ := standardGaussian_bounded_jets (E := F) N
  refine ⟨C, hC, ?_⟩
  intro ψ hψ B hB scale hscale n hn x hx
  have hs : ContDiff ℝ ∞ (fun y => scale • ψ y) := hψ.const_smul scale
  have hb := norm_iteratedFDeriv_comp_le (contDiff_standardGaussian (E := F)) hs (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞))) x
    (fun j hj => hc j (hj.trans hn) _)
    (D := B * scale) (fun j hj hjn => ?_)
  · simpa only [Function.comp_def, mul_pow, mul_assoc] using hb
  · change ‖iteratedFDeriv ℝ j (scale • ψ) x‖ ≤ (B * scale) ^ j
    rw [iteratedFDeriv_const_smul_apply (hψ.of_le (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))).contDiffAt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scale)]
    have hBj : B ≤ B ^ j := le_self_pow₀ hB (by omega)
    have hscalej : scale ≤ scale ^ j := le_self_pow₀ hscale (by omega)
    calc
      scale * ‖iteratedFDeriv ℝ j ψ x‖ ≤ scale * B :=
        mul_le_mul_of_nonneg_left (hx j hj hjn) (by linarith)
      _ ≤ scale ^ j * B ^ j := mul_le_mul hscalej hBj (by linarith) (by positivity)
      _ = (B * scale) ^ j := by rw [mul_pow]; ring
theorem sqrt_pow_eq_half_rpow {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    Real.sqrt L ^ n = L ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  ring
theorem gaussian_logarithmic_composition_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E → F, ContDiff ℝ ∞ ψ → ∀ B : ℝ, 1 ≤ B →
      ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N, ∀ x : E,
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => standardGaussian (Real.sqrt L • ψ y)) x‖ ≤
        (n.factorial : ℝ) * C * B ^ n * L ^ ((n : ℝ) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussian_scaled_composition_bound (E := E) (F := F) N
  refine ⟨C, hC, ?_⟩
  intro ψ hψ B hB L hL n hn x hx
  have hs : 1 ≤ Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hb := hc ψ hψ B hB (Real.sqrt L) hs n hn x hx
  rwa [sqrt_pow_eq_half_rpow (by linarith : 0 ≤ L)] at hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.InverseGaussian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric
open scoped ContDiff
theorem compact_smooth_jets_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have hb (n : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))).continuousOn
  choose A hA using hb
  refine ⟨∑ n ∈ Finset.range (N + 1), max 0 (A n),
    Finset.sum_nonneg (fun n _ => le_max_left _ _), ?_⟩
  intro n hn x hx
  exact ((hA n x hx).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun i _ => le_max_left _ _) (Finset.mem_range.mpr (by omega)))
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
public def inverseStandardGaussian (x : F) : ℂ := Complex.exp ((Real.pi : ℂ) * ‖x‖ ^ 2)
omit [FiniteDimensional ℝ F] in
theorem contDiff_inverseStandardGaussian : ContDiff ℝ ∞ (inverseStandardGaussian : F → ℂ) := by
  unfold inverseStandardGaussian
  have hnorm : ContDiff ℝ ∞ (fun x : F => (‖x‖ ^ 2 : ℝ)) := contDiff_norm_sq ℝ
  have h : ContDiff ℝ ∞ (fun x : F => Complex.exp ((Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (c := (Real.pi : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp hnorm))
  simpa only [Complex.ofReal_pow] using h
omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem gaussian_mul_inverse (x : F) : standardGaussian x * inverseStandardGaussian x = 1 := by
  rw [standardGaussian, inverseStandardGaussian, ← Complex.exp_add]
  simp
theorem inverse_gaussian_scaled_composition_bound (N : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : E → F, ContDiff ℝ ∞ ψ → ∀ B : ℝ, 1 ≤ B →
      ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N, ∀ x : E, ‖scale • ψ x‖ ≤ R →
      (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => inverseStandardGaussian (scale • ψ y)) x‖ ≤
        (n.factorial : ℝ) * C * B ^ n * scale ^ n := by
  obtain ⟨C, hC, hc⟩ := compact_smooth_jets_bound
    (contDiff_inverseStandardGaussian (F := F)) (isCompact_closedBall (0 : F) R) N
  refine ⟨C, hC, ?_⟩
  intro ψ hψ B hB scale hscale n hn x hR hx
  have hs : ContDiff ℝ ∞ (fun y => scale • ψ y) := hψ.const_smul scale
  have hb := norm_iteratedFDeriv_comp_le contDiff_inverseStandardGaussian hs (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞))) x
    (fun j hj => hc j (hj.trans hn) _ (by simpa only [mem_closedBall, dist_zero_right] using hR))
    (D := B * scale) (fun j hj hjn => ?_)
  · simpa only [Function.comp_def, mul_pow, mul_assoc] using hb
  · change ‖iteratedFDeriv ℝ j (scale • ψ) x‖ ≤ (B * scale) ^ j
    rw [iteratedFDeriv_const_smul_apply (hψ.of_le (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))).contDiffAt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scale)]
    have hBj : B ≤ B ^ j := le_self_pow₀ hB (by omega)
    have hscalej : scale ≤ scale ^ j := le_self_pow₀ hscale (by omega)
    calc
      scale * ‖iteratedFDeriv ℝ j ψ x‖ ≤ scale * B :=
        mul_le_mul_of_nonneg_left (hx j hj hjn) (by linarith)
      _ ≤ scale ^ j * B ^ j := mul_le_mul hscalej hBj (by linarith) (by positivity)
      _ = (B * scale) ^ j := by rw [mul_pow]; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactJets ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set
open scoped ContDiff
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_iteratedFDeriv_partial_le {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    (p : P) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (p, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (p, x)‖ := by
  let L : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  have ht : ContDiff ℝ ∞ (fun y : P × E => f ((p, 0) + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he : (fun y => f (p, y)) = (fun y : P × E => f ((p, 0) + y)) ∘ L := by
    ext y
    simp [L]
  rw [he, L.iteratedFDeriv_comp_right ht x (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞))), iteratedFDeriv_comp_add_left]
  have hb := (iteratedFDeriv ℝ n f ((p, 0) + L x)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  have hn : ‖L‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inr_le_one ℝ P E)
  have hh := hb.trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  simpa [L] using hh
theorem compact_family_spatial_jets {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    {K : Set P} {S : Set E} (hK : IsCompact K) (hS : IsCompact S) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ K, ∀ x ∈ S, ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => f (p, y)) x‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := compact_smooth_jets_bound hf (hK.prod hS) N
  refine ⟨C + 1, by linarith, ?_⟩
  intro p hp x hx n hn
  exact (norm_iteratedFDeriv_partial_le hf p x n).trans ((hc n hn _ ⟨hp, hx⟩).trans (by linarith))
end OAI.Analysis.PDE.Concentration
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m5 : Prop := Continuous OAI.Analysis.PDE.Green.transitionSlope
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m5
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 => h a0 a1 a2 a3 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
end
